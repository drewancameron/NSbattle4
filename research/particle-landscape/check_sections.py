"""Exact checks for the shared-section grid, survivor masks and fluid recursion.

Run python3 -B research/particle-landscape/check_sections.py from the project root.
Finite rank atoms here stress deterministic identities only. Concentration on
random rows uses the uniform rank law and the maximal bound proved in Lean.
"""
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product

from check_growing import POINTS, PRIOR, RANK, auxiliaries, section


def average(p, f):
    return sum(a * b for a, b in zip(p, f, strict=True))


def exact(seed, cut):
    rows = [(weight, section(row, seed, cut)[1]) for weight, row in auxiliaries(seed)]
    return tuple(sum(w * q[y] for w, q in rows) for y in POINTS)


def check_cells():
    cuts = [-1, 0, Q(1, 2), 1, Q(3, 2), 2]
    kernel = {(x, a): exact(x, a) for x in POINTS for a in cuts}
    checks = 0
    for a, u, v, b in combinations_with_replacement(cuts, 4):
        strip = tuple(int(a <= r < b) for r in RANK)
        weights = []
        for x in POINTS:
            cost = average(kernel[x, b], strip)
            weight = (strip[x] + int(RANK[x] < b) * cost) / 2
            weights.append(weight)
            assert 0 <= weight <= 1
            checks += 1
            # Vertices of the signed unit ball include all sign choices.
            for f in product((-1, 1), repeat=len(RANK)):
                lo = average(kernel[x, u], f)
                hi = average(kernel[x, v], f)
                assert abs(hi - lo) <= 2 * cost
                assert abs((RANK[x] < v) * hi - (RANK[x] < u) * lo) <= 4 * weight
                checks += 2
        assert average(PRIOR, weights) == average(PRIOR, strip)
        checks += 1
    return checks


def check_masks():
    checks = 0
    for n in (2, 3, 4):
        for live in product(POINTS, repeat=n):
            a = max(RANK[x] for x in live)
            for deaths in combinations_with_replacement([x for x in POINTS if RANK[x] >= a], 2):
                record = deaths + live
                for f in product((-1, 1), repeat=len(RANK)):
                    for c in (0, Q(1, 2), 1, 2):
                        strict = [x for x in record if RANK[x] < c]
                        assert abs(sum(f[x] for x in live) - sum(f[x] for x in strict)) <= abs(n - len(strict))
                        checks += 1
                    g = [average(exact(x, a), f) for x in POINTS]
                    masked = sum(g[x] for x in record if RANK[x] < a)
                    for i, victim in enumerate(live):
                        if RANK[victim] != a:
                            continue
                        survivors = live[:i] + live[i + 1:]
                        ties = [x for x in survivors if RANK[x] == a]
                        prediction = sum(g[x] for x in survivors) / (n - 1)
                        assert (n - 1) * prediction == masked + sum(g[x] for x in ties)
                        assert abs(n * prediction - masked) <= 1 + len(ties)
                        checks += 2
    return checks


def check_fluid():
    # Integrate a piecewise constant signed mark under an exact uniform rank.
    checks = 0
    for n in (2, 3, 4, 17, 257):
        radii = [Q(n, n + 1)**i for i in range(13)]
        for j, r in enumerate(radii):
            for cut in (Q(0), r / 2, r, (1 + r) / 2, Q(1)):
                def count(c):
                    return n * c + sum(min(c, x) / x for x in radii[:j])

                assert count(r) == n
                assert n * abs(cut - r) <= abs(count(cut) - n)
                checks += 2
                for s in (Q(1, 4), Q(1, 2), Q(7, 8)):
                    def mass(c):
                        return 2 * min(c, s) - c

                    val = n * mass(cut) + sum(mass(min(cut, x)) / x for x in radii[:j])
                    if cut <= r:
                        assert val == n / r * mass(cut)
                        checks += 1
                    else:
                        assert abs(val - n / r * mass(cut)) <= n / r * (cut - r)
                        checks += 1
    for delta in (Q(1, 100), Q(1, 2), Q(1), Q(3), Q(999)):
        r = delta / (2 * (1 + delta))

        def gap(c):
            return (1 + delta) * min(c, Q(1, 2)) - delta / 2

        assert gap(r) == 0 and gap(r / 2) < 0 < gap((1 + r) / 2)
        checks += 1
    return checks


if __name__ == "__main__":
    cells, masks, fluid = check_cells(), check_masks(), check_fluid()
    print(f"{cells} cell checks, {masks} labelled mask checks, {fluid} fluid checks")
    print(f"{cells + masks + fluid} exact comparisons passed")
