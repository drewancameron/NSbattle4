"""Finite checks for the coarsening argument in weighted-moment-review.md.

Use the six equally likely ranks below in units of 1/12. Half the draws
are hidden. The decay N/(N+1) is a rational surrogate for exp(-1/N).
Only the path identities, conditional count and bounds are tested here.
"""

from itertools import permutations, product

RANKS = (1, 3, 5, 6, 8, 10)
FLOOR = 6
RESIDUAL = {1: -3, 3: 1, 5: 2, 6: 0, 8: 0, 10: 0}


def replay(n, attempts, controls, draws):
    cloud = list(draws[:n])
    marks = [RESIDUAL[r] * (-1 if i % 2 else 1) for i, r in enumerate(cloud)]
    dead_score = dead_lower = dead_mark = 0
    exit_index = first_hit = None
    low_total = False
    for j in range(len(controls) + 1):
        end = n + attempts * j
        # The score and its lower bound are in twelfths. The common
        # denominator of all three weighted sums is n * (n+1)**j.
        live_weight = n**j
        score = n * dead_score + live_weight * sum(12 - r for r in cloud)
        lower = n * dead_lower + live_weight * sum(12 - max(FLOOR, r) for r in cloud)
        mark = n * dead_mark + live_weight * sum(marks)
        largest = max(abs(RESIDUAL[r]) for r in draws[:end])
        assert score > 0 and 6 * abs(mark) <= largest * score
        assert abs(mark) <= largest * n * (n + 1)**j
        cut = max(cloud)
        if exit_index is None:
            assert dead_mark == 0
            low_total |= lower < 4 * n * (n + 1)**j  # test at 1/3
            if cut < FLOOR:
                exit_index = j
        if j and first_hit is None and score - n * dead_score < n * dead_score:
            first_hit = j  # strict test at tolerance one
        if j == len(controls):
            break
        order, slot = controls[j]
        victim = next(i for i in order if cloud[i] == cut)
        parent = slot + (slot >= victim)
        dead_score = (n + 1) * dead_score + live_weight * (12 - cut)
        dead_lower = (n + 1) * dead_lower + live_weight * (12 - max(FLOOR, cut))
        dead_mark = (n + 1) * dead_mark + live_weight * marks[victim]
        new, value = cloud[parent], marks[parent]
        # Stress the deterministic bound with a sign that reads hidden ranks.
        sign = 1 if (sum(cloud) - cut) % 3 else -1
        for r in draws[end:end + attempts]:
            if r < cut:
                new, value = r, sign * RESIDUAL[r]
        cloud[victim], marks[victim] = new, value
    return (exit_index, low_total), first_hit


def check(n, attempts, steps=2):
    paths = classes = varying_hits = 0
    events = tuple(product(permutations(range(n)), range(n - 1)))
    for controls in product(events, repeat=steps):
        groups = {}
        for draws in product(RANKS, repeat=n + attempts * steps):
            mask = tuple(r if r >= FLOOR else 0 for r in draws)
            result, hit = replay(n, attempts, controls, draws)
            if mask not in groups:
                groups[mask] = (result, 0, 0, set())
            previous, count, squares, hits = groups[mask]
            assert previous == result
            hits.add(hit)
            groups[mask] = (result, count + 1, squares + sum(RESIDUAL[r]**2 for r in draws), hits)
            paths += 1
        for mask, (_, count, squares, hits) in groups.items():
            # Each hidden draw has conditional mean square (9+1+4)/3.
            assert 3 * squares == 14 * mask.count(0) * count
            classes += 1
            varying_hits += len(hits) > 1
    return paths, classes, varying_hits


if __name__ == "__main__":
    rows = [check(2, 2), check(3, 1)]
    paths, classes, varying_hits = map(sum, zip(*rows))
    assert varying_hits > 0
    print(f"{paths:,} paths, {classes:,} coarsened classes, {varying_hits:,} with varying hits")
