"""Exact finite checks of the centred radial tail and the labelled energy bound."""

from collections import defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod


# Strict passing mass is a at each possible cut a >= FLOOR. Both cuts
# carry atoms, so accepting equality would change the birth law.
FLOOR = F(1, 2)
RADIAL = {F(1, 257): F(1, 512), F(1, 17): F(255, 512),
          FLOOR: F(1, 4), F(3, 4): F(1, 4)}
PRIOR = {(r, s): w / 2 for r, w in RADIAL.items() for s in (-1, 1)}


def tail(k):
    """On the strict floor cut the two positions are 4^4 and 2^4."""
    discarded = {}
    for root in (4, 2):
        r = F(1, 1 + root**4)
        raw = (1 - r) * root
        if raw > k:
            discarded[r] = raw
    shift = sum((RADIAL[r] * x for r, x in discarded.items()), F(0)) / FLOOR
    return {r: discarded.get(r, 0) - shift if r < FLOOR else F(0) for r in RADIAL}


RESIDUAL = tail(2)
I = sum(w * RESIDUAL[r]**2 for r, w in RADIAL.items())


def trims():
    checks = 0
    for a in RADIAL:
        if a >= FLOOR:
            assert sum(w for r, w in RADIAL.items() if r < a) == a
            checks += 1
    for k in range(6):
        f = tail(k)
        assert sum(w * f[r] for r, w in RADIAL.items()) == 0
        assert all(f[r] == 0 for r in RADIAL if r >= FLOOR)
        assert (sum(w * f[r]**2 for r, w in RADIAL.items()) == 0) == (k >= 4)
        checks += 3
    return checks


def mark(x):
    """Unequal magnitudes make the second moment sensitive to refreshment."""
    r, s = x
    return RESIDUAL[r] * (1 if s == 1 else F(-1, 2))


def victims(cloud):
    a = max(r for r, _ in cloud)
    return [i for i, (r, _) in enumerate(cloud) if r == a]


@lru_cache(None)
def birth(survivors, a, m):
    """Enumerate every parent slot and iterate the strict attempts."""
    p = sum(r for r, _ in survivors) / len(survivors)
    law = defaultdict(F)
    for x in survivors:
        law[x] += F(1, len(survivors))
    for _ in range(m):
        out = defaultdict(F)
        for old, mass in law.items():
            for (r, sign), weight in PRIOR.items():
                for new, coin in ((sign, p), (old[1], 1 - p)):
                    result = (r, new) if r < a else old
                    out[result] += mass * weight * coin
        law = out
    return law


def energy(cloud, m):
    return sum(map(mark, cloud))**2 + sum(mark(x)**2 for x in cloud) + len(cloud) * m * I


def births():
    checks = 0
    for n in (2, 3):
        for cloud in product(PRIOR, repeat=n):
            for i in victims(cloud):
                a = cloud[i][0]
                if a < FLOOR:
                    continue
                live = cloud[:i] + cloud[i+1:]
                p = sum(r for r, _ in live) / (n - 1)
                q = sum(mark(x)**2 for x in cloud) / (n - 1)
                second = q
                aux = sum(F(1) if s == 1 else F(1, 4) for _, s in live) / (n - 1)
                for m in (1, 2, 3):
                    law = birth(live, a, m)
                    # A full passing proposal redraws the sign, whose
                    # squared factor has prior mean (1 + 1/4) / 2.
                    second = (1 - a) * second + I * (p * F(5, 8) + (1 - p) * aux)
                    aux += p * a * (F(5, 8) - aux)
                    avg = sum(w * mark(x) for x, w in law.items())
                    sq = sum(w * mark(x)**2 for x, w in law.items())
                    after = sum(w * energy(live + (x,), m) for x, w in law.items())
                    assert sum(law.values()) == 1
                    assert avg == (1 - a)**m * sum(map(mark, cloud)) / (n - 1)
                    assert sq == second
                    assert sq <= q + m * I
                    assert after <= (1 + F(2, n - 1)) * energy(cloud, m)
                    checks += 5
    return checks


def paths():
    """Propagate exact labelled laws, freezing on exit or energy crossing.

    Check the initial cloud and each new cloud before checking for exit.
    The first crossing probability is bounded by the frozen energy mean.
    """
    checks = 0
    for n, m in product((2, 3), (1, 2)):
        initial = {xs: prod(PRIOR[x] for x in xs) for xs in product(PRIOR, repeat=n)}
        start = sum(w * energy(xs, m) for xs, w in initial.items())
        assert start == n * (2 * F(5, 8) + m) * I
        assert start <= n * (2 + m) * I
        checks += 2
        for threshold in (n, 4 * n):
            law = initial
            for k in range(4):
                mean = hit = F(0)
                out = defaultdict(F)
                for xs, w in law.items():
                    e = energy(xs, m)
                    mean += w * e
                    tied = victims(xs)
                    a = xs[tied[0]][0]
                    if e >= threshold:
                        hit += w
                    if e >= threshold or a < FLOOR or k == 3:
                        out[xs] += w
                        continue
                    for i in tied:
                        live = xs[:i] + xs[i+1:]
                        for x, mass in birth(live, a, m).items():
                            out[xs[:i] + (x,) + xs[i+1:]] += w * mass / len(tied)
                assert sum(out.values()) == 1
                assert hit * threshold <= mean
                assert mean <= (1 + F(2, n - 1))**k * start
                checks += 3
                law = out
    return checks


if __name__ == "__main__":
    total = 0
    for test in (trims, births, paths):
        count = test()
        print(test.__name__, count)
        total += count
    print(total, "exact comparisons passed")
