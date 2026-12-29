"""Small deterministic checks of the algebra in proof-review.md.

From the project root run
    PYTHONPATH=. python3 -B research/particle-landscape/check_review.py
These checks use artificial examples. They do not simulate rare-event probabilities.
"""

from fractions import Fraction
from itertools import combinations_with_replacement
from math import exp

import numpy as np

from numerical.evidence import GaussianModel, Run
from numerical.genealogy import posterior_scores


def mark(rank):
    """A rank mark with Lipschitz constant eight on [0, 4]."""
    return 16 - rank**2


def check_history(live, dead, depth):
    """Enumerate birth ranks up to the victim rank, including all boundary ties."""
    n = len(live)
    q = max(live)
    # Rational weights make equality at strict clearance directly testable.
    ratio = Fraction(3, 4)
    volume = ratio ** len(dead)
    history = live + dead
    mean = Fraction(sum(map(mark, live)), n)
    checks = 0
    for a in range(5):
        fraction = Fraction(sum(x < a for x in live), n)
        deleted = sum((1 - ratio) * ratio**i for i, x in enumerate(dead) if x < a)
        total = deleted + volume * fraction
        assert fraction == min(1, total / volume)
        assert (q < a) == (total >= volume)
        # Test both directions of band_compare with the same level.
        # Varying it separately gives any pair of inner and outer levels.
        for mask in range(16):
            absent = all(not (mask >> x) & 1 for x in live)
            avoided = all(x >= a or not (mask >> x) & 1 for x in history)
            assert avoided - (q >= a) <= absent <= avoided + (q < a)
        # The deterministic positive-part error after multiplying by the width.
        for centre in (volume / 2, volume, 2 * volume):
            difference = centre * (1 - fraction) - max(0, centre - total)
            assert abs(difference) <= 2 * abs(volume - centre)
            edge_error = centre * (1 - fraction) - max(0, q - a)
            deficit_error = (a - total) - (q - centre)
            assert abs(edge_error) <= 2 * abs(volume - centre) + abs(deficit_error)
        record = Fraction(sum(mark(x) for x in history if x < a), n)
        unit = Fraction(sum(x < a for x in history), n)
        error = abs(mean - record - mark(a) * (1 - unit))
        assert error <= 8 * abs(q - a) * abs(1 - unit)
        checks += 1
    if depth:
        rest = list(live)
        rest.remove(q)
        for birth in range(q + 1):
            checks += check_history(rest + [birth], dead + [q], depth - 1)
    return checks


def check_projections():
    """Compare the minimum kernel with exact integrals of squared step functions."""
    def variance(cuts, weights):
        terms = list(zip(cuts, weights, strict=True))
        points = sorted({0, 1, *cuts})
        integral = sum(
            (right - left) * sum(w for u, w in terms if left < u) ** 2
            for left, right in zip(points, points[1:])
        )
        kernel = sum(w * z * min(u, v) for u, w in terms for v, z in terms)
        assert kernel == integral
        return kernel

    half = Fraction(1, 2)
    assert variance([], []) == 0
    assert variance([1, 1], [1, -1]) == 0
    assert variance([1, half], [1, -1]) == half
    assert variance([half, 1], [1, 1]) == 2 + half
    checks = 4
    for k in (2, 3, 4, 8):
        p = Fraction(1, k)
        limit = 2 * p**2 / ((1 + p) * (1 + 2 * p))
        for m in (2, 4, 8, 32, 128):
            cuts = [Fraction(i, m) ** k for i in range(1, m)]
            v = variance(cuts, [Fraction(1, m)] * (m - 1))
            assert 0 <= limit - v <= Fraction(2, m)
            checks += 1
    return checks


def check_shift_separation():
    """Test the translated grid bound on monotone totals with jumps at strict cuts."""
    checks = 0
    for k in (1, 2, 3, 4):
        # Powered rank y corresponds to rank y**k. Use cap R = 1.
        d = Fraction(1, k * 2 ** (k - 1))
        for m in (2, 5):
            h = Fraction(1, m + 2)
            for u in (Fraction(1, 3), Fraction(3, 2)):
                c = u * d / 8
                for split in (2, Fraction(7, 2)):
                    w = d * h / split
                    # Beyond powered rank one every translated summand vanishes.
                    levels = [(i * w) ** k for i in range(1, int(1 / w) + 2)]
                    for edge in (m * h, (m + 1) * h):
                        def total(a):
                            return c * h * min(1, a / (m * h)) + 2 * u * (a > edge)

                        assert total(m * h) <= c * h and total(1) >= 2 * u
                        values = []
                        for i in range(m):
                            start = i * h
                            initial = total(start)
                            values.append(sum(
                                w * max(0, 1 - (total(start + level) - initial) / u)
                                for level in levels
                            ))
                        for i, left in enumerate(values):
                            for right in values[i + 1:]:
                                assert left - right >= d * h / 8
                                checks += 1
    return checks


def check_grid_bracket():
    """Check one-sided rounding and strict/closed tail cuts on tied live ranks."""
    checks = 0
    for j in range(4):
        width = Fraction(1, j + 1)
        size = (j + 1) ** 2
        cap = Fraction(j + 1)
        # Powered ranks include the cap, equality at width and a value above it.
        for ranks in combinations_with_replacement(
                (0, width / 2, width, cap, cap + 2 * width), 4):
            mean = sum(ranks, Fraction()) / len(ranks)
            grid = sum(width * (1 - Fraction(sum(x < i * width for x in ranks), len(ranks)))
                       for i in range(1, size + 1))
            assert grid <= mean
            assert max(ranks) > cap or mean <= grid + width
            for y in (grid - width, grid, grid + width, mean, mean - width / 2):
                assert (grid > y) <= (mean > y)
                assert (mean > y) <= ((grid >= y - width) or max(ranks) >= cap)
                checks += 1
    return checks


def check_time_weights():
    """Match the two submesh normalizations without forming tiny tolerances.

    For p = 1/k take N = b**(2*k) and R = r**k, with N*delta = exp(1-R).
    Here Z = 1. The peak and Gaussian coordinates are arbitrary signed inputs.
    """
    checks = 0
    for k in (2, 3, 4, 8):
        for b in (2, 3, 5, 11):
            scale = b ** (k - 2)  # N**(1/2-p)
            for r in (b, 2 * scale, b * scale, b ** (2 * k)):
                j = Fraction(scale, r)
                denom = Fraction(1, r) + Fraction(1, scale)
                w = j / (1 + j)
                assert 0 < w < 1 and w == Fraction(1, r) / denom
                if r == 2 * scale:
                    assert w == Fraction(1, 3)
                for peak, noise in ((0, 1), (1, 0), (3, -2), (2, 7)):
                    raw = Fraction(peak, r) + Fraction(noise, scale)
                    assert raw / denom == w * peak + (1 - w) * noise
                    assert raw * scale == j * peak + noise
                    assert raw * r == peak + noise / j
                    checks += 1
    return checks


def check_time_interval():
    """Invert a continuous survival function with a flat interval at 1/2.

    A uniform mixture on [-2,-1] and [1,2] has the full interval [-1,1]
    at level 1/2. Include the endpoints of both accepted probability cuts.
    """
    checks = 0
    levels = [Fraction(i, 40) for i in (1, 8, 20, 29, 39)]
    grid = [Fraction(i, 20) for i in range(-60, 61)]
    for alpha in levels:
        for beta in levels:
            if alpha > beta:
                continue
            left = -2 * beta if beta >= Fraction(1, 2) else 2 - 2 * beta
            right = -2 * alpha if alpha > Fraction(1, 2) else 2 - 2 * alpha
            assert left <= right and left in grid and right in grid
            for s in grid:
                tail = sum(min(1, max(0, x - s)) for x in (-1, 2)) * Fraction(1, 2)
                assert (left <= s) == (tail <= beta)
                assert (right >= s) == (tail >= alpha)
                assert (left <= s <= right) == (alpha <= tail <= beta)
                checks += 1
    return checks


def check_drift():
    """Test the smallest allowed copy probability, including the last step."""
    checks = 0
    for n in range(3, 129):
        for count in range(2, n):
            for loss in (0, 0.1, 0.5, 0.99, 1, 2, 5):
                p = count * max(1 - loss, 0) / (n - 1)
                after = (count - 1) / count if count + 1 < n else 0
                assert 1 - p + p * after <= exp(-(1 - loss) / n) + 1e-15
                checks += 1
    return checks


def check_blocks():
    """Check the joint count and avoidance bound with state-dependent probabilities.

    Stage m absorbs further successes. Missing probability mass represents a visit
    to the forbidden set or failure of the original prefix event.
    """
    checks = 0
    for m in (1, 2, 3, 5):
        for length in (1, 2, 5, 8):
            for s in (Fraction(0), Fraction(1, 2), Fraction(7, 8), Fraction(1)):
                for beta in (Fraction(0), s / 10, s / 2, s):
                    for prefix in (Fraction(1), Fraction(1, 19)):
                        mass = [prefix] + [Fraction(0)] * m
                        for step in range(1, m * length + 4):
                            after = [Fraction(0)] * (m + 1)
                            for count, weight in enumerate(mass):
                                avoid = s + (1 - s) * Fraction((count + step) % 4, 4)
                                advance = beta + (avoid - beta) * Fraction((count * step) % 3, 3)
                                after[count] += weight * (avoid - advance)
                                after[min(count + 1, m)] += weight * advance
                            mass = after
                            if step >= m * length:
                                lower = prefix * s**step * (1 - (1 - beta)**length)**m
                                assert lower <= mass[m] <= sum(mass) <= prefix
                                checks += 1
    return checks


def check_fine_hazard():
    """Test partial-walk invariance and the entrance error with exact weights.

    The first m sites have total prior mass q. Site m is a possible
    surviving parent tied at the strict boundary. Each step integrates a
    symmetric density on the first m sites and rejects the remaining mass.
    """
    checks = 0
    c = Fraction(3, 2)
    for m in range(2, 8):
        for denom in (32, 64, 128, 256):
            q = Fraction(m, denom)
            eta = q / 2
            for j in range(1, m + 1):
                t = Fraction(j, denom)
                f = [Fraction(i < j) for i in range(m + 1)]
                for step in range(1, 6):
                    assert sum(f[:m]) / denom == t
                    g = []
                    for i in range(m + 1):
                        inc = sum(
                            (c + eta * ((i + k) % 3 - 1)) * (f[k] - f[i])
                            for k in range(m)
                        ) / denom
                        if i >= j:
                            assert abs(inc - c * t) <= eta * t + (c + eta) * q * f[i]
                            error = step * eta * t + (step * (step - 1) // 2) * (c + eta)**2 * q * t
                            assert abs(f[i] + inc - step * c * t) <= error
                            checks += 1
                        g.append(f[i] + inc)
                    assert sum(g[:m]) / denom == t
                    assert all(0 <= value <= 1 for value in g)
                    f = g
    return checks


def check_posterior():
    """Force a tied low cloud, one high label and rejection copies.

    Only likelihood evaluation and score replay are used. The prior in the
    proposed counterexample differs from the Gaussian simulator's prior.
    """
    model = GaussianModel(np.zeros(2), np.eye(2), np.zeros(2), np.eye(2), np.eye(2))
    checks = 0
    for n in (4, 7, 32):
        for radius in (3, 5, 8, 12):
            low = exp(-radius**2 / 2)
            initial = np.array([[radius, 0.0]] * (n - 1) + [[0.0, 0.0]])
            mean = (1 + (n - 1) * low) / n
            for delta in (0.001, 0.3, 1.0, 5.0):
                k = 1
                while exp(-k / n) * mean >= delta * (1 - exp(-k / n)) * low:
                    k += 1
                run = Run(
                    model, 1, initial, np.zeros(k, dtype=int), np.repeat(initial[:1], k, axis=0),
                    delta=delta, stop_index=k, parents=np.ones(k, dtype=int),
                )
                (z, theta), scores = posterior_scores(
                    run, k, lambda x: np.clip(2 - np.linalg.norm(x, axis=1), 0, 1)[:, None]
                )
                assert z <= (1 + delta) * low and theta < delta / (1 + delta)
                np.testing.assert_allclose(scores[:, 1].mean(), (theta * mean - 1 / n) / z, rtol=1e-10)
                checks += 1
    return checks


if __name__ == "__main__":
    histories = sum(
        check_history(list(x), [], 3)
        for n in (2, 3, 4, 5)
        for x in combinations_with_replacement(range(4), n)
    )
    print("Exact comparisons of counts and the live projection", histories)
    print("Historical and live absence comparisons", 16 * histories)
    print("Scaled fraction comparisons", 3 * histories)
    print("Layer and observed edge comparisons", 3 * histories)
    print("Exact projection variance checks", check_projections())
    print("Exact translated grid comparisons", check_shift_separation())
    print("Exact finite grid bracket checks", check_grid_bracket())
    print("Exact submesh weight checks", check_time_weights())
    print("Exact interval comparisons", check_time_interval())
    print("Reciprocal drift checks", check_drift())
    print("Joint count and avoidance checks", check_blocks())
    print("Partial-walk hazard checks", check_fine_hazard())
    print("G3 posterior replay checks", check_posterior())
