"""Check the proposed mesh law on the original four-dimensional Gaussian row.

From the project root run
    PYTHONPATH=. python3 -B research/particle-landscape/endpoint_pilot.py
No files are written. See endpoint-plan.md for the conjecture and limitations.
"""

from math import exp, log, sqrt

import numpy as np
from scipy.integrate import solve_ivp
from scipy.special import gammainc, gammaincinv

from numerical.evidence import GaussianModel, simulate


def predictions():
    """Use r = exp(-s) and integrate from the peak to the full prior."""
    def rhs(r, y):
        # Given rank r at the cutoff, one proposal from 0 is accepted
        # with probability P(2, 2*P^{-1}(2, r))/4, where P is the gamma CDF.
        loss_over_r = 1.0 if r == 0 else gammainc(2, 2*gammaincinv(2, r)) / (4*r)
        decay = exp(-y[0])
        c = r*decay
        return (loss_over_r, loss_over_r*decay/(1+c), 2*loss_over_r*decay/(1+2*c),
                loss_over_r*decay, 2*loss_over_r*r*decay**2, decay**2)

    sol = solve_ivp(rhs, (0, 1), np.zeros(6), method="DOP853", rtol=1e-11, atol=1e-13)
    if not sol.success:
        raise RuntimeError(sol.message)
    loss, integral1, integral2, first, second, e2_births = sol.y[:, -1]
    c0 = exp(-loss)
    psi1 = c0/(1+c0) + integral1
    psi2 = 2*c0/(1+2*c0) + integral2
    np.testing.assert_allclose([c0+first, 2*c0**2+second], [1, c0**2+e2_births], rtol=1e-9)
    return exp(-psi1), exp(-psi1-psi2), float(c0**2+e2_births)


def observe(model, n, rng):
    """Use the same trajectory for the deterministic index and the strict hit."""
    delta = 4/n
    centre = -log(gammainc(2, gammaincinv(2, delta/(1+delta))/2))
    j = int(n*log(n))
    run = simulate(model, n, 1, rng, fixed_k=j, delta=delta)
    k = run.stop_index
    # Replay slot updates, preserving every copy, including the last replacement.
    energy = model.potential(run.initial)/2
    deleted = np.empty(k)
    for i, (label, birth) in enumerate(zip(run.victims, model.potential(run.births)/2), 1):
        if i <= k:
            deleted[i-1] = energy[label]
        energy[label] = birth
        if i == j:
            rank_moment = np.sqrt(n*gammainc(2, energy)).mean()
        if i == k:
            at_hit = energy.copy()

    v = exp(-k/n)
    weights = np.exp(-np.arange(k)/n) * -np.expm1(-1/n)
    dead_rank = n*gammainc(2, deleted)
    live_rank = n*gammainc(2, at_hit)
    totals = []
    for a in (1, 2):
        fraction = (live_rank < a).mean()
        total = weights @ (dead_rank < a) + v*fraction
        if abs(fraction - min(1, total/v)) > 1e-11:
            raise AssertionError("strict cut and completed total disagree")
        totals.append(n*total)
    first, both = totals
    normalized = (1+delta)*v*np.exp(-at_hit).mean()/delta
    evidence_term = sqrt(n)*(normalized/model.evidence - 1)
    error = sqrt(n)*(centre-k/n) - evidence_term - sqrt(2)*(rank_moment-2/3)
    return exp(-first), exp(-first-2*(both-first)), abs(error), evidence_term


def main():
    eye = np.eye(4)
    model = GaussianModel(np.zeros(4), eye, np.zeros(4), eye, eye)
    print("candidate E exp(-W1), E exp(-W1-2(W2-W1)), E2 coefficient", predictions())
    print("N   repeats   first (SE)   joint (SE)   median |error|   corr(first, evidence term)")
    # The last row is a separate replication of the largest population.
    for n, repeats, seed in [(n, 1024, [20261224, n]) for n in (32, 128, 512)] + [
        (512, 2048, [20261224, 512, 1])
    ]:
        rng = np.random.default_rng(seed)
        x, y, residual, evidence = np.array([observe(model, n, rng) for _ in range(repeats)]).T
        print(n, repeats, *(f"{v.mean():.5f} ({v.std(ddof=1)/sqrt(repeats):.5f})" for v in (x, y)),
              f"{np.median(residual):.5f}", f"{np.corrcoef(x, evidence)[0, 1]:.5f}", flush=True)


if __name__ == "__main__":
    main()
