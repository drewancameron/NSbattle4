"""Exact finite checks of a growing pool with a shared random auxiliary.

Run python3 -B research/particle-landscape/check_growing.py from the project root.
These finite identities test ties, conditional laws and prefix comparisons.
"""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product
from math import factorial, prod


# Points 1 and 2 tie. At cut 1 the first section has tiny positive mass,
# the second section is null, and the third has substantial mass.
RANK = (0, 1, 1)
POINTS = range(len(RANK))
TINY = Q(1, 10**9)
SECTIONS = (
    (TINY, 1 - TINY, Q(0)),
    (Q(0), Q(1, 3), Q(2, 3)),
    (Q(1, 2), Q(1, 4), Q(1, 4)),
)
WEIGHTS = (Q(1, 4), Q(1, 4), Q(1, 2))
PRIOR = tuple(sum(w * row[x] for w, row in zip(WEIGHTS, SECTIONS)) for x in POINTS)


def auxiliaries(seed):
    """Bayes reverse of the section draw, given the actual parent."""
    for weight, row in zip(WEIGHTS, SECTIONS):
        if row[seed]:
            yield weight * row[seed] / PRIOR[seed], row


def section(row, seed, cut):
    q = sum((row[x] for x in POINTS if RANK[x] < cut), Q(0))
    return q, tuple(row[x] / q if q and RANK[x] < cut else Q(not q and x == seed)
                    for x in POINTS)


def enumerate_votes(row, seed, cut, m):
    """Enumerate indices explicitly, recording a seed win even at repeats."""
    _, exact = section(row, seed, cut)
    joint = Counter()
    seed_wins = Q(0)
    for block in product(POINTS, repeat=m):
        passing = [i for i, x in enumerate(block) if RANK[x] < cut]
        mass = prod((row[x] for x in block), start=Q(1)) / (1 + len(passing))
        if not mass:
            continue
        seed_wins += mass
        for i in passing:
            joint[block[i], block[i]] += mass
        for x in POINTS:
            if exact[x]:
                joint[x, seed] += mass * exact[x]
    return joint, seed_wins


def hold(q, m):
    return (1 - (1 - q)**(m + 1)) / ((m + 1) * q) if q else Q(1)


@lru_cache(None)
def birth(seed, cut, m):
    """Compare direct index enumeration with both marginal formulas."""
    joint = Counter()
    exact, pool = Counter(), Counter()
    for weight, row in auxiliaries(seed):
        q, redraw = section(row, seed, cut)
        p = hold(q, m)
        votes, _ = enumerate_votes(row, seed, cut, m)
        for pair, mass in votes.items():
            joint[pair] += weight * mass
        for x in POINTS:
            exact[x] += weight * redraw[x]
            pool[x] += weight * (p * (x == seed) + (1 - p) * redraw[x])
    return joint, exact, pool


def check_sections():
    checks = 0
    for row, seed, cut, m in product(SECTIONS, POINTS, range(3), range(6)):
        q, redraw = section(row, seed, cut)
        joint, wins = enumerate_votes(row, seed, cut, m)
        assert wins == hold(q, m)
        assert q * wins <= Q(1, m + 1)
        assert sum(joint.values()) == 1
        assert sum(p for (x, y), p in joint.items() if x != y) == wins * (1 - redraw[seed])
        checks += 4
        for x, y in product(POINTS, repeat=2):
            assert joint[x, y] == redraw[x] * (wins * (y == seed) + (1 - wins) * (x == y))
            checks += 1
    for seed, cut, m in product(POINTS, range(3), range(6)):
        joint, exact, pool = birth(seed, cut, m)
        for x in POINTS:
            assert sum(joint[x, y] for y in POINTS) == exact[x]
            assert sum(joint[y, x] for y in POINTS) == pool[x]
            checks += 2
            if RANK[x] < cut and RANK[seed] < cut:
                _, back_exact, back_pool = birth(x, cut, m)
                assert PRIOR[seed] * exact[x] == PRIOR[x] * back_exact[seed]
                assert PRIOR[seed] * pool[x] == PRIOR[x] * back_pool[seed]
                checks += 2
    # At a boundary seed the tiny section causes almost certain disagreement,
    # whereas a null section always returns the seed on both sides.
    assert enumerate_votes(SECTIONS[0], 1, 1, 5)[0][0, 1] > Q(999, 1000)
    assert enumerate_votes(SECTIONS[1], 1, 1, 5)[0][1, 1] == 1
    # Redrawing the auxiliary for each candidate would use the mixed proposal.
    mixed = tuple(sum(w * row[x] for w, row in auxiliaries(1)) for x in POINTS)
    independent = enumerate_votes(mixed, 1, 1, 2)[0]
    assert independent[0, 0] != birth(1, 1, 2)[0][0, 0]
    return checks + 3


def extend(cloud, victim, x):
    return cloud[:victim] + (x,) + cloud[victim + 1:]


def histories(initial, m, steps):
    """Propagate both marginal paths and the sublaw of agreement so far.

    Each recorded transition includes the whole fresh order and survivor slot.
    Once paths disagree no later coincidence restores prefix agreement.
    """
    n = len(initial)
    laws = [Counter({(initial,): Q(1)}) for _ in range(3)]
    checks = 0
    charge = Q(0)
    first_split = Q(0)
    for _ in range(steps):
        new = [Counter() for _ in laws]
        for path in set(laws[0]) | set(laws[1]):
            cloud = path[-1]
            for order, slot in product(permutations(range(n)), range(n - 1)):
                # Menu.victimRank takes the first minimiser of 1-rank in the order.
                victim = max(order, key=lambda i: RANK[cloud[i]])
                scores = tuple(1 - RANK[cloud[i]] for i in order)
                assert victim == order[scores.index(min(scores))]
                seed = cloud[slot + (slot >= victim)]
                joint, exact, pool = birth(seed, RANK[cloud[victim]], m)
                weights = [Q(law[path], factorial(n) * (n - 1)) for law in laws]
                split = sum(p for (x, y), p in joint.items() if x != y)
                charge += weights[0] * split
                first_split += weights[2] * split
                for x in POINTS:
                    tail = path + (order, slot, extend(cloud, victim, x))
                    for j, p in enumerate((exact[x], pool[x], joint[x, x])):
                        if weights[j] and p:
                            new[j][tail] += weights[j] * p
        laws = new
        assert sum(laws[0].values()) == sum(laws[1].values()) == 1
        failed = 1 - sum(laws[2].values())
        assert failed == first_split
        assert failed <= charge
        paths = set(laws[0]) | set(laws[1])
        assert sum(abs(laws[0][p] - laws[1][p]) for p in paths) <= 2 * failed
        checks += 4
        for p in paths:
            assert laws[2][p] <= min(laws[0][p], laws[1][p])
            checks += 1
    return laws, checks


def check_histories():
    checks = 0
    for initial, steps in [(cloud, 3) for cloud in product(POINTS, repeat=2)] + [
            ((0, 1, 2), 2), ((2, 2, 1), 2)]:
        reference = None
        for m in (0, 1, 2, 4):
            laws, count = histories(initial, m, steps)
            checks += count
            if reference is not None:
                assert laws[0] == reference
                checks += 1
            reference = laws[0]
    return checks


if __name__ == "__main__":
    print(check_sections(), "exact shared auxiliary and tiny/null section checks")
    print(check_histories(), "labelled history and prefix disagreement checks")
