"""Evaluate both clock-variance formulas for G0 at log-mass time 1 and T=4."""

import argparse
import math

import numpy as np
from scipy.special import i0e


def radial_cells(edges, proposal_variance=1 / 8):
    """G0 cell widths and one-attempt probabilities of moving to other cells."""
    if not np.isfinite(proposal_variance) or proposal_variance <= 0:
        raise ValueError("proposal_variance must be positive and finite")
    widths = np.diff(edges)
    mass = (edges[:-1] + edges[1:]) / 2
    radius = np.sqrt(-2 * np.log1p(-mass))

    # Angular integration of the isotropic Gaussian proposal, times the MH
    # acceptance probability, expressed as a density in destination prior mass.
    bessel_arg = radius[:, None] * radius[None, :] / proposal_variance
    radial_gap = radius[:, None] - radius[None, :]
    density = i0e(bessel_arg) * np.exp(-radial_gap**2 / (2 * proposal_variance))
    density /= proposal_variance * np.maximum(1 - mass[:, None], 1 - mass[None, :])
    accepted = density * widths[None, :]
    # A proposal within the same cell leaves every grid test unchanged.
    # Include it in the holding term. On coarse grids near mass 1 the
    # midpoint estimate of that diagonal integral can be too large.
    np.fill_diagonal(accepted, 0.)
    if np.any(accepted.sum(axis=1) > 1):
        raise ValueError("refine the mass grid to get nonnegative holding probabilities")
    return widths, accepted


def clock_excess(cells):
    if cells < 2:
        raise ValueError("The grid needs cells on both sides of the terminal mass")
    horizon = 1.0
    terminal_mass = math.exp(-horizon)
    inside = max(1, min(cells - 1, round(cells * terminal_mass)))
    edges = np.concatenate((
        np.linspace(0, terminal_mass, inside + 1),
        np.linspace(terminal_mass, 1, cells - inside + 1)[1:],
    ))
    widths, accepted = radial_cells(edges)
    acceptance_prefix = np.cumsum(accepted, axis=1)

    response = (np.arange(cells) < inside).astype(float)
    innovation_variance = 0.0
    parent_child_excess = 0.0
    maximum_mean_error = 0.0
    for index in range(inside, cells):
        # In reverse time the cut expands. Admit one additional mass cell.
        count = index + 1
        upper_mass = edges[count]
        step = math.log(upper_mass / edges[index])
        live_weights = widths[:count] / upper_mass
        live = response[:count]
        to_live = accepted[:count, :count]
        hold = 1 - acceptance_prefix[:count, index]

        def replace(values):
            for _ in range(4):
                values = hold * values + np.einsum("ij,j->i", to_live, values)
            return values

        midpoint = live + 0.5 * step * replace(live)
        child = replace(midpoint)
        centered = midpoint - live_weights @ midpoint
        innovation_variance += step * (live_weights @ centered**2)
        parent_child_excess += 2 * step * (live_weights @ (centered * (child - live_weights @ child)))
        live += step * child
        maximum_mean_error = max(maximum_mean_error, abs(live_weights @ live - 1))

    initial_variance = widths @ (response - widths @ response)**2
    return initial_variance + innovation_variance - horizon, parent_child_excess, maximum_mean_error


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cells", nargs="*", type=int, default=[256, 512, 1024, 2048])
    print("cells,original_variance_minus_one,parent_child_excess,max_mean_error")
    for size in parser.parse_args().cells:
        direct, excess, mean_error = clock_excess(size)
        print(f"{size},{direct:.7f},{excess:.7f},{mean_error:.3g}")
