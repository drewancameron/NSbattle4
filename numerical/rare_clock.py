"""G0 check of E2 by the scalar formula and a separate backward response solve."""

import csv
from math import exp
import sys

import numpy as np
from scipy.integrate import solve_ivp

from numerical.clock_excess_quadrature import radial_cells


def coefficient(attempts):
    """Integrate the peak loss and decay in mass, from zero up to one."""
    def rhs(r, y):
        # Acceptance at the peak is 8/9 times 1-(1-r)^9.
        if r == 0:
            loss = 8*attempts
        elif r == 1:
            loss = 1-(1/9)**attempts
        else:
            accept = -(8/9)*np.expm1(9*np.log1p(-r))
            loss = -np.expm1(attempts*np.log1p(-accept))/r
        return loss, exp(-2*y[0])

    sol = solve_ivp(rhs, (0, 1), (0, 0), rtol=1e-11, atol=1e-13, method="DOP853")
    if not sol.success:
        raise RuntimeError(sol.message)
    return exp(-2*sol.y[0, -1]), sol.y[1, -1]


def scaled_variance(b, attempts, resolution):
    """Approximate a times the initial and integrated variances from the full walk.

    Store g = exp(s-b) w_s. In increasing lag b-s, g evolves by (P_s-I)g.
    A new cell enters at the midpoint in log mass with initial response zero.
    On each constant mask the normalized evolution preserves sum(width*g)=a.
    """
    if b <= 0 or resolution < 2 or attempts < 0:
        raise ValueError("expected b>0, resolution>=2 and attempts>=0")
    a = exp(-b)
    steps = round(b*resolution)
    if steps < 1:
        raise ValueError("the log grid needs at least one step")
    edges = np.r_[np.linspace(0, a, resolution, endpoint=False), np.exp(np.linspace(-b, 0, steps+1))]
    widths, accepted = radial_cells(edges)
    prefix = np.cumsum(accepted, axis=1)
    g = np.r_[np.ones(resolution), np.zeros(steps)]
    births, defect = 0., 0.
    for j in range(steps+1):
        k = resolution + j
        live = g[:k]
        hold = 1 - prefix[:k, k-1]
        inside = accepted[:k, :k]

        def drift(values):
            f = values
            for _ in range(attempts):
                f = hold*f + np.einsum("ij,j->i", inside, f)
            return f - values

        left, right = max(0, j-.5)*b/steps, min(steps, j+.5)*b/steps
        dt = right-left
        midpoint = live + .5*dt*drift(live)
        # a Var_{mu_s}(w_s) = exp(b-s) pi(g^2) - a.
        births += (exp(right)-exp(left)) * (widths[:k] @ midpoint**2) - a*dt
        live += dt*drift(midpoint)
        defect = max(defect, abs((widths[:k] @ live)/a - 1))
    return widths @ g**2/a - a, births, defect


if __name__ == "__main__":
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(("T", "b", "resolution", "initial", "births", "scaled", "initial_limit",
                  "birth_limit", "coefficient", "max_mean_error"))
    for t in (1, 4, 16):
        d0, integral = coefficient(t)
        for level in (4, 8, 12, 16):
            for grid in (32, 64):
                u, v, error = scaled_variance(level, t, grid)
                out.writerow((t, level, grid, u, v, u+v, d0, integral, d0+integral, error))
