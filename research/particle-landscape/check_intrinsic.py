"""Rational checks for the two orientations, labelled births and ratio bounds."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import product
from math import prod


def cuts():
    """Integrate the affine score by midpoint cells at each grid cut."""
    checks = 0
    for size in range(2, 41):
        ranks = [F(2 * j + 1, 2 * size) for j in range(size)]
        for z in ranks:
            x = (1 - z) / z
            assert 1 / (1 + x) == z
            assert x * z == 1 - z
            assert x * (1 - z) == x**2 * z
            checks += 3
        for n in range(1, size):
            a = F(n, size)
            delta = a * (2 - a) / (1 - a)**2
            for order in (ranks, ranks[::-1]):
                live = [z for z in order if z < a]
                assert sum(live) / len(live) == a / 2
                assert (1 + delta) * sum(1 - z for z in live) / size == delta / 2
                checks += 2
    return checks


def attempt(law, p, level, mass):
    """Enumerate branch coins, the rank pass and the target cylinder.

    The two rank inputs represent the full passing and failing cells.
    Equality is the chosen representative of the failure cell.
    """
    out = defaultdict(F)
    for old, prob in law.items():
        for full, coin in ((True, p), (False, 1 - p)):
            for rank, draw in ((level / 2, level), (level, 1 - level)):
                for pattern, weight in ((True, mass), (False, 1 - mass)):
                    candidate = pattern if full else old
                    result = candidate if rank < level else old
                    out[result] += prob * coin * draw * weight
    assert sum(out.values()) == 1
    return out


def births():
    """Remove each possible tied victim and retain copies as separate votes."""
    checks = 0
    grid = (F(1, 8), F(1, 2), F(3, 4), F(1))
    for ranks in product(grid, repeat=3):
        level = max(ranks)
        for victim, z in enumerate(ranks):
            if z != level:
                continue
            survivors = [j for j in range(3) if j != victim]
            p = sum(ranks[j] for j in survivors) / 2
            for length in range(5):
                mass = F(1, 2**length)
                laws = {old: {old: F(1)} for old in (True, False)}
                for count in range(1, 5):
                    laws = {old: attempt(law, p, level, mass) for old, law in laws.items()}
                    for labels in product((True, False), repeat=3):
                        actual = sum(laws[labels[j]][True] for j in survivors) / 2
                        mean = F(sum(labels[j] for j in survivors), 2)
                        predicted = mass + (1 - p * level)**count * (mean - mass)
                        assert actual == predicted
                        if mean == 0:
                            assert actual == mass * (1 - (1 - p * level)**count) > 0
                            checks += 1
                        checks += 1
    return checks


def rare():
    checks = 0
    for b, n, m in product(range(1, 31), range(2, 14), range(1, 10)):
        a = F(1, 1 + b)
        p = sum(F(1, 1 + b + j) for j in range(1, n)) / (n - 1)
        assert 0 < (1 - (1 - p * a)**m) / 2 <= m * a / 2
        assert 0 < (a / 2)**n == prod(F(1, 2 * (1 + b)) for _ in range(n))
        checks += 2
    return checks


def lower():
    """A rational decay factor with width exactly the new remaining mass / N.

    This tests the limiting case in the deterministic width inequality.
    The exponential weights of the Lean sampler have larger widths.
    """
    checks = 0
    for n in range(2, 5):
        ratio = F(n, n + 1)
        for cloud in product((F(0), F(1, 7), F(1)), repeat=n):
            initial = sum(cloud) / n
            for victims in product(range(n), repeat=3):
                live = list(cloud)
                dead = F(0)
                for event, label in enumerate(victims, 1):
                    remaining = ratio**event
                    dead += (ratio**(event - 1) - remaining) * live[label]
                    live[label] = F(0)
                    assert remaining * initial <= dead + remaining * sum(live) / n
                    checks += 1
    return checks


def inverse():
    """Cancel the square roots using even exponents."""
    checks = 0
    for n in range(16, 129):
        assert (1 - F(8, n))**(-n) <= (1 + F(16, n))**n
        checks += 1
    for n, j, z in product(range(2, 19), range(1, 4), (F(1, 2), F(1), F(3))):
        k = max((2 / z)**4, (2 / z)**(8*j))
        for initial, x in product((F(1), F(1, 4), F(1, n)), (F(0), F(1, 9), F(1), F(-3), F(n))):
            for denominator in (initial / n**j, max(initial / n**j, z / 2), z, z * 2):
                assert denominator * n**j >= initial
                assert (x / denominator)**4 <= k * (
                    1 + x**16 + (n * (denominator - z)**2)**(16*j) + initial**(-8))
                checks += 2
    return checks


def prefix():
    """Check the horizon-free denominator bound with rational weights.

    Enumerate the strict attempts of a single full radial draw per birth,
    including proposals equal to the victim and duplicate survivors.
    The final two reports can occur after the prefix used in the bound.
    """
    checks = 0
    grid = (F(1, 7), F(1, 2), F(1))
    for n in range(2, 4):
        ratio = F(n, n + 1)
        for initial in product(grid, repeat=n):
            for draws in product(grid, repeat=n + 2):
                live = list(initial)
                deleted, births = [], []
                reports = [sum(live) / n]
                dead = F(0)
                for j, score in enumerate(draws, 1):
                    i = live.index(min(live))
                    old = live[i]
                    seed = live[(i + j % (n - 1) + 1) % n]
                    new = score if old < score else seed
                    assert new >= score
                    live[i] = new
                    deleted.append(old)
                    births.append(new)
                    assert prod(deleted) * prod(live) == prod(initial) * prod(births)
                    dead += old * (ratio**(j - 1) - ratio**j)
                    reports.append(dead + ratio**j * sum(live) / n)
                    checks += 2
                floor_power = (ratio**n)**n * prod(initial) * prod(births[:n])
                for report in reports:
                    assert report**n >= floor_power
                    checks += 1
    return checks


if __name__ == "__main__":
    total = 0
    for test in (cuts, births, rare, lower, inverse, prefix):
        count = test()
        print(test.__name__, count)
        total += count
    print(total, "exact comparisons passed")
