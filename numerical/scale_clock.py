"""G0 clock variance for deterministic covariance sigma^2 exp(-s) I.

Run as python3 -m numerical.scale_clock > numerical/scale_clock.csv.
Each level uses the limiting backward equation. There are no finite-N draws.
"""
import csv
import math
import sys

import numpy as np

from numerical.clock_excess_quadrature import radial_cells


def holding_bounds(s, sigma):
    """Peak MH rejection and a uniform lower bound, both for one attempt.

    At the prior mode, integrate the proposal times exp(-radius^2/2)
    over the live disk. A proposal longer than the disk diameter must
    be rejected from every seed. At s=0 that diameter is infinite.
    """
    if not math.isfinite(sigma) or sigma <= 0 or not math.isfinite(s) or s < 0:
        raise ValueError("expected a positive finite sigma and finite s>=0")
    r = math.exp(-s)
    variance = sigma**2 * r
    if s == 0:
        return variance / (1 + variance), 0.
    log_tail = math.log1p(-r)
    return ((variance + math.exp((1 + 1/variance) * log_tail)) / (1 + variance),
            math.exp(4 * log_tail / variance))


def clock_variances(sigma, resolution, levels=(2, 4, 8, 12, 16), attempts=(1, 4, 16)):
    """Solve all terminal levels together on a common prior-mass grid.

    Use resolution cells per unit log mass, then resolution equal mass
    cells below the smallest terminal mass. Every terminal level must be
    a grid knot. At a mask change, previously inactive cells enter at zero.
    """
    if not np.isfinite(sigma) or sigma <= 0 or not isinstance(resolution, int) or resolution < 2:
        raise ValueError("expected a positive finite sigma and integer resolution>=2")
    if not len(attempts) or any(not isinstance(t, int) or t < 0 for t in attempts):
        raise ValueError("specify nonnegative integer attempt counts")
    b = np.asarray(levels, dtype=float)
    if (b.ndim != 1 or b.size == 0 or not np.isfinite(b).all() or np.any(b <= 0)
            or np.any(b * resolution != np.rint(b * resolution))):
        raise ValueError("levels must be positive finite grid knots")
    terminal = np.rint(b * resolution).astype(int)
    a = np.exp(-b)
    steps = terminal.max()
    edges = np.r_[np.linspace(0, a.min(), resolution, endpoint=False),
                  np.exp(-np.arange(steps, -1, -1) / resolution)]
    # g(s,b) = exp(s-b) w_s. Its integral against the prior is always exp(-b).
    g = np.zeros((len(attempts), len(edges)-1, len(b)))
    births = np.zeros((len(attempts), len(b)))
    excess = np.zeros_like(births)
    mean_error = np.zeros_like(births)
    min_stay = np.ones_like(b)

    for j in range(steps, -1, -1):
        k = len(edges) - j - 1
        r = edges[k]
        widths, accepted = radial_cells(edges[:k+1], proposal_variance=sigma**2 * r)
        # A return to the same cell contributes to the diagonal even on acceptance.
        stay = 1 - accepted.sum(axis=1)
        min_stay[terminal >= j] = np.minimum(min_stay[terminal >= j], stay.min())
        accepted[np.diag_indices(k)] = stay

        # Reverse time u=b-s. Freeze the kernel at the log knot, handling
        # the first and last half intervals separately for each horizon.
        half = .5 / resolution
        left = np.where(terminal > j, half, 0.)
        right = np.where((terminal >= j) & (j > 0), half, 0.)
        dt = left + right
        factor = r * (np.expm1(right) - np.expm1(-left)) / a**2
        for i, t in enumerate(attempts):
            live = g[i, :k]
            live[:, terminal == j] = 1.

            def replace(values):
                for _ in range(t):
                    values = accepted @ values
                return values

            # Explicit midpoint evolution by (P_s - I)g.
            mid = live + (.5 * dt) * (replace(live) - live)
            child = replace(mid)
            # Var_mu(w) = exp(-s) pi(g^2) / a^2 - 1. Integrate the scalar
            # exponential exactly, and use the same rule for the E1 product.
            births[i] += factor * (widths @ (mid * mid)) - dt
            excess[i] += 2 * (factor * (widths @ (mid * child)) - dt)
            live += dt * (child - mid)
            defect = np.abs((widths @ live) / a - (terminal >= j))
            mean_error[i] = np.maximum(mean_error[i], defect)

    rows = []
    for i, t in enumerate(attempts):
        initial = widths @ (g[i] * g[i]) / a**2 - 1
        variance = initial + births[i]
        for h, level in enumerate(b):
            peak, floor = holding_bounds(level, sigma)
            rows.append(dict(sigma=sigma, T=t, b=level, resolution=resolution,
                             initial=initial[h], births=births[i, h], variance=variance[h],
                             variance_per_b=variance[h]/level, parent_child_excess=excess[i, h],
                             relative_identity_error=(variance[h]-level-excess[i, h])/variance[h],
                             max_mean_error=mean_error[i, h], min_cell_stay=min_stay[h],
                             peak_rejection=peak, rejection_floor=floor,
                             peak_all_reject=peak**t, all_reject_floor=floor**t))
    return rows


if __name__ == "__main__":
    writer = None
    for grid in (24, 48, 96):
        # Extra refinement where the T=16 excess is hardest to resolve.
        for scale in ((.5, 1.) if grid == 96 else (.5, 1., 2., 4., 12.)):
            results = clock_variances(scale, grid)
            if writer is None:
                writer = csv.DictWriter(sys.stdout, fieldnames=list(results[0]), lineterminator="\n")
                writer.writeheader()
            writer.writerows(results)
            sys.stdout.flush()
