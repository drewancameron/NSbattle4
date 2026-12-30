"""Exact finite checks for the extension review and its two companion notes.

Run python3 -B research/particle-landscape/check_extension_review.py
from the project root. These check finite identities only.
"""

from collections import Counter
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from math import prod


STATES = range(5)


def check_deletions():
    """Allow ties between distinct states as well as copies of a state."""
    rank = (0, 0, 1, 1, 2)

    def possible(cloud, common):
        worst = max(rank[i] for i in cloud)
        for i in cloud:
            if rank[i] == worst:
                if common[i]:
                    yield i, True
                if cloud[i] > common[i]:
                    yield i, False

    checks = 0
    for n in range(2, 6):
        clouds = list(map(Counter, combinations_with_replacement(STATES, n)))
        for left, right in product(clouds, repeat=2):
            common = left & right
            deficit = sum((left - right).values())
            victims = product(possible(left, common), possible(right, common))
            for (i, shared_i), (j, shared_j) in victims:
                # If both victims were paired, common priorities select the same pair.
                if shared_i and shared_j and i != j:
                    continue
                after_left = left - Counter([i])
                after_right = right - Counter([j])
                assert sum((after_left - after_right).values()) <= deficit
                checks += 1
    return checks


def check_coverage():
    """Test the pathwise bound with the smallest guaranteed covered region."""
    cells = [{0, 2}, {1, 4}, {3}]

    def mass(points):
        # Common denominator cancels in the comparison.
        return sum(i + 1 for i in points)

    checks = 0
    for rank in permutations(STATES):
        for initial in combinations_with_replacement(STATES, 4):
            bound = 0
            for cell in cells:
                best = min((rank[i] for i in initial if i in cell), default=5)
                bound += mass(j for j in cell if rank[j] < best)
            for cutoff in range(6):
                cut = {x for x in STATES if rank[x] < cutoff}
                protected = cut.intersection(initial)
                covered = set().union(*(cell for cell in cells if cell & protected))
                assert mass(cut - covered) <= bound
                checks += 1
    return checks


def check_pools():
    """Test balance, domination and the cutoff bound for conditional laws Q_w."""
    checks = 0
    for weights in [(1, 2, 4, 3, 2), (1, 0, 5, 2, 0), (0, 1, 0, 4, 5)]:
        p = [Fraction(w, sum(weights)) for w in weights]
        for m in (1, 2, 3):
            kernels = []
            for a in range(6):
                transition = [[Fraction(0) for _ in STATES] for _ in STATES]
                for i in STATES:
                    for points in product(STATES, repeat=m):
                        prob = prod(p[x] for x in points)
                        # Include the seed even at equality. Retain repeated indices.
                        pool = [i] + [x for x in points if x < a]
                        for j in pool:
                            transition[i][j] += prob / len(pool)
                    assert sum(transition[i]) == 1
                    assert all(transition[i][j] <= (i == j) + m * p[j] for j in STATES)
                for i, j in product(range(a), repeat=2):
                    assert p[i] * transition[i][j] == p[j] * transition[j][i]
                    checks += 1
                kernels.append(transition)
            for a, b in product(range(6), repeat=2):
                if b <= a:
                    continue
                for i in STATES:
                    rows = zip(kernels[a][i], kernels[b][i])
                    assert sum(abs(x - y) for x, y in rows) <= 2 * m * sum(p[a:b])
                    checks += 1
    return checks


def check_pool_laws():
    """Compare iid selection, repeated attempts and the exact conditional law."""
    checks = 0
    ranks = (0, 1, 1, 3)
    states = range(len(ranks))
    for weights in [(1, 3, 2, 5), (0, 1, 1, 4), (2, 0, 0, 0), (1, 0, 8, 2)]:
        prior = [Fraction(w, sum(weights)) for w in weights]
        for m in range(5):
            pools = [(ys, prod((prior[j] for j in ys), start=Fraction(1)))
                     for ys in product(states, repeat=m)]
            sections = []
            for a in range(5):
                accepted = [p if r < a else Fraction(0) for p, r in zip(prior, ranks)]
                q = sum(accepted)
                hold = sum((1-q)**j for j in range(m+1))/(m+1)
                rate = sum((m-j)*(1-q)**j for j in range(m))/(m+1) if m else Fraction(0)
                assert hold+rate*q == 1 and q*hold <= Fraction(1, m+1)
                exact, errors, rows = [], [], []
                for x in states:
                    row = [Fraction(0)] * len(ranks)
                    for ys, probability in pools:
                        votes = [x] + [y for y in ys if ranks[y] < a]
                        for y in votes:
                            row[y] += probability/len(votes)
                    identity = [Fraction(x == y) for y in states]
                    redraw = [p/q for p in accepted] if q else identity
                    exact.append(redraw)
                    rows.append(row)
                    errors.append(sum(abs(p-r) for p, r in zip(row, redraw)))
                    # Average of 0,...,m strict redraws, computed by recursion.
                    law = identity
                    averaged = identity.copy()
                    for _ in range(m):
                        law = [p + (1-q)*v for p, v in zip(accepted, law)]
                        averaged = [u+v for u, v in zip(averaged, law)]
                    for j in states:
                        assert row[j] == hold*identity[j] + rate*accepted[j]
                        assert row[j] == averaged[j]/(m+1)
                        assert row[j]-redraw[j] == hold*(identity[j]-redraw[j])
                        # Common localized bound on each singleton, also for absent sections.
                        floor = q if q else Fraction(1)
                        assert max(row[j], redraw[j]) <= identity[j] + prior[j]/floor
                        checks += 4
                for x, y in product(states, repeat=2):
                    assert accepted[x]*rows[x][y] == accepted[y]*rows[y][x]
                    checks += 1
                assert sum(p*e for p, e in zip(accepted, errors)) <= Fraction(2, m+1)
                sections.append((q, exact, rows, rate))
                checks += 2
            for a, b in combinations_with_replacement(range(5), 2):
                q, left, small, _ = sections[a]
                r, right, large, rate = sections[b]
                gap = 1-q/r if r else 0
                for x in states:
                    tv = sum(abs(p-v) for p, v in zip(left[x], right[x]))/2
                    assert tv <= gap and (not q or tv == gap)
                    assert q*tv <= r-q
                    finite_tv = sum(abs(p-v) for p, v in zip(small[x], large[x]))/2
                    assert finite_tv <= rate*(r-q)
                    assert q*finite_tv <= r-q
                    checks += 4
    # Redraw one common fair coordinate of a binary pair. The two coordinate
    # choices give different sections. A common draw and two separate draws
    # can give different laws under a strict test on the first coordinate.
    bits = list(product(range(2), repeat=2))
    for x in bits:
        rows = []
        for shared in (True, False):
            row = Counter()
            for i, j, u, v in product(range(2), repeat=4):
                y = (x[0], u) if i else (u, x[1])
                z = (x[0], v) if (i if shared else j) else (v, x[1])
                eligible = [x] + [w for w in (y, z) if w[0] == 0]
                for w in eligible:
                    row[w] += Fraction(1, 16*len(eligible))
            assert sum(row.values()) == 1
            rows.append(row)
            checks += 1
        if x[0] == 0:
            assert rows[0] != rows[1]
            checks += 1
    # Rational points on (1-pq)^2 = 1-q+q²/3. Use two fresh coins.
    for i in range(423, 501):
        p = Fraction(i, 1000)
        q = (1-2*p)/(Fraction(1, 3)-p*p)
        assert 0 <= q <= 1
        for seed in range(3):
            law = [Fraction(seed == j) for j in range(3)]
            candidates = [q/3, 2*q/3, Fraction(0)]
            for _ in range(2):
                law = [(1-p*q)*x+p*y for x, y in zip(law, candidates)]
            for j in range(3):
                assert law[j] == (1-q+q*q/3)*(seed == j) + (1-q/3)*candidates[j]
                checks += 1
    # Folded square. Offset x by half a cell to avoid diagonal ties.
    for n in (4, 10, 32, 64):
        marginal = Counter()
        for x in range(n+1):
            folded = [min(y, n-1-y) if y < x else max(y, n-1-y) for y in range(n)]
            assert sum(z < n//2 for z in folded) == x
            assert max(Counter(folded).values()) <= 2
            marginal.update(folded)
            checks += 2
        assert marginal == Counter({y: n+1 for y in range(n)})
        checks += 1
    return checks


def check_selection():
    """Couple the adaptive bit flip with pure copying over every small history.

    Use a longer fraction of the row than the asymptotic example, protecting
    the best n - horizon ranks. This allows tied victims in just two events.
    """
    n, horizon = 4, 3
    protected = n - horizon

    def visit(initial, cloud, touched, flips, steps):
        # The oracle bit at each rank is always the initial bit at that rank.
        assert all(bit >= initial[r] for r, bit in cloud)
        gains = sum(bit - initial[r] for r, bit in cloud if r < protected)
        assert gains >= flips
        if not steps:
            return 1
        worst = max(r for r, _ in cloud)
        assert worst >= protected
        count = 0
        for i, (rank, _) in enumerate(cloud):
            if rank != worst:
                continue
            survivors = cloud[:i] + cloud[i + 1:]
            sizes = Counter(r for r, _ in survivors)
            for r, bit in survivors:
                selected = r < worst and sizes[r] == 1 and bit == 0
                untouched = r < protected and r not in touched and initial[r] == 0
                assert not untouched or selected
                for flip in range(1 + int(selected)):
                    birth = (r, bit + flip)
                    count += visit(initial, survivors + (birth,), touched | {r},
                                   flips + flip * untouched, steps - 1)
        return count

    return sum(visit(bits, tuple(enumerate(bits)), set(), 0, horizon)
               for bits in product(range(2), repeat=n))


def check_menu():
    """Use rational arithmetic for the two gates, proposals and ratio bound."""
    checks = 0
    for pieces, expected in [
        ([(0, 8)], Fraction(1, 12)),
        ([(0, 4), (5, 7)], Fraction(41, 576)),
        ([(1, 3)], Fraction(1, 192)),
    ]:
        intervals = [(Fraction(a, 8), Fraction(b, 8)) for a, b in pieces]

        def moment(k):
            return sum((b ** (k + 1) - a ** (k + 1)) / (k + 1)
                       for a, b in intervals)

        assert moment(2) / moment(0) - (moment(1) / moment(0)) ** 2 == expected
        checks += 1

    # The two steps preserve a cell-centred uniform lattice. At level four
    # compare one-step flux between the components from both peak cores.
    for size in (16, 32, 64):
        points = [Fraction(2 * j + 1, 2 * size) for j in range(size)]

        def component(x):
            if 0 < x < Fraction(1, 2):
                return 1
            if Fraction(5, 8) < x < Fraction(7, 8):
                return 2
            return 0

        for h in (Fraction(1, 2), Fraction(1, 16)):
            flux = Counter()
            for x in points:
                for y in (x - h, x + h):
                    flux[x, y if 0 < y < 1 else x] += 1
            for (x, y), weight in flux.items():
                assert weight == flux[y, x]
                checks += 1
            for x in points:
                if Fraction(1, 8) < x < Fraction(3, 8) or component(x) == 2:
                    other = 3 - component(x)
                    jumps = sum(flux[x, y] for y in points if component(y) == other)
                    assert jumps == int(h == Fraction(1, 2))
                    checks += 1

    # q is the limiting fraction inside the curved band. Its variance
    # meets the threshold at 15/16 on the accessible range [1/8, 1].
    for j in range(32, 257):
        q = Fraction(j, 256)
        assert (q * (1 - q) > Fraction(15, 256)) == (q < Fraction(15, 16))
        checks += 1

    # Weighted reports with signed marks, including empty positive support
    # in the observed cloud. The right side uses only the true denominator.
    for scores in product((0, 1, 4), repeat=3):
        z = Fraction(sum(scores), 3)
        if not z:
            continue
        for marks in product((-2, 0, 1), repeat=3):
            a = Fraction(sum(x * y for x, y in zip(scores, marks)), 3)
            for weights in product(range(4), repeat=3):
                if sum(weights) != 3:
                    continue
                den = Fraction(sum(w * x for w, x in zip(weights, scores)), 3)
                num = Fraction(sum(w * x * y for w, x, y in zip(weights, scores, marks)), 3)
                ratio = num / den if den else 0
                assert ratio * den == num and abs(ratio) <= 2
                assert z * abs(ratio - a / z) <= abs(num - a) + 2 * abs(den - z)
                checks += 1
    return checks


def check_mixtures():
    """Enumerate all common coins, strict walks and moment fits on small rows."""
    checks = 0
    ranks = (0, 0, 1, 1, 2)
    # Distinct reversible involutions at each attempt. A failed strict
    # test keeps the previous state, including a seed at the cutoff.
    moves = (
        ((1, 0, 2, 4, 3), (3, 2, 1, 0, 4)),
        ((0, 3, 4, 1, 2), (4, 1, 3, 2, 0)),
        ((2, 1, 0, 3, 4), (1, 0, 4, 3, 2)),
    )
    for pair in moves:
        assert all(move[move[x]] == x for x in STATES for move in pair)
    resolution = 6
    thresholds = range(resolution + 1)
    rolls = list(product(range(resolution), repeat=len(moves)))
    for cut, seed in product(range(4), STATES):
        envelope = Counter([seed])
        for pair in moves:
            updated = envelope.copy()
            for x, mass in envelope.items():
                for move in pair:
                    updated[move[x]] += mass
            envelope = updated
        assert sum(envelope.values()) == 3 ** len(moves)

        def walk(coins, threshold):
            x = seed
            for coin, pair in zip(coins, moves):
                proposed = pair[coin < threshold][x]
                if ranks[proposed] < cut:
                    x = proposed
            return x

        ends = [[walk(coins, t) for coins in rolls] for t in thresholds]
        counts = [Counter(row) for row in ends]
        for t in thresholds:
            # Compare coin enumeration with the composed mixture kernels.
            law = Counter([seed])
            for pair in moves:
                updated = Counter()
                for x, mass in law.items():
                    for move, weight in zip(pair, (resolution - t, t)):
                        y = move[x]
                        updated[y if ranks[y] < cut else x] += mass * weight
                law = updated
            assert counts[t] == law
            for x in STATES:
                assert counts[t][x] <= envelope[x] * len(rolls)
                checks += 1
        for lo, hi in combinations_with_replacement(thresholds, 2):
            # A whole interval of weights uses one common block.
            changed = sum(any(lo <= coin < hi for coin in row) for row in rolls)
            disagreement = sum(len({ends[t][j] for t in range(lo, hi + 1)}) > 1
                               for j in range(len(rolls)))
            assert changed == len(rolls) - (resolution - hi + lo) ** len(moves)
            assert disagreement <= changed
            dual = sum(abs(counts[lo][x] - counts[hi][x]) for x in STATES)
            assert dual <= 2 * disagreement
            assert Fraction(dual, len(rolls)) <= 2 * len(moves) * Fraction(hi - lo, resolution)
            checks += 1

    # Compare raw sums with centred products. Repeated states, collinear
    # features, and a single survivor all occur in these rows.
    points = list(product((-1, 0, 1), repeat=2))
    for count in range(1, 6):
        for cloud in combinations_with_replacement(points, count):
            mx, my = (Fraction(sum(col), count) for col in zip(*cloud))
            cov = Fraction(sum(x*y for x, y in cloud), count) - mx*my
            trace = Fraction(sum(x*x + y*y for x, y in cloud), count) - mx*mx - my*my
            plus = sum((x - mx + y - my)**2 for x, y in cloud) / count
            minus = sum((x - mx - y + my)**2 for x, y in cloud) / count
            assert (plus + minus, plus - minus) == (2*trace, 4*cov)
            assert 2*abs(cov) <= trace
            for ridge in (0, Fraction(1, 16), 1):
                if trace + ridge:
                    weight = Fraction(1, 2) + cov / (trace + ridge)
                    assert weight == (plus + ridge) / (plus + minus + 2*ridge)
                else:
                    assert len(set(cloud)) == 1
                    weight = Fraction(1, 2)
                assert 0 <= weight <= 1
                assert not ridge or 0 < weight < 1
                if all(x == y for x, y in cloud) and not ridge:
                    assert weight == (1 if trace else Fraction(1, 2))
                checks += 1
    return checks


def check_matrix_walks():
    """Exact checks for physical filters with ties, flat fits and moving supports."""
    checks = 0
    points = tuple(product((0, 1), repeat=2))
    ranks = (0, 1, 1, 2)
    # Each attempt is reversible. The second and third do not commute.
    moves = ((3, 2, 1, 0), (1, 0, 2, 3), (0, 2, 1, 3))
    assert all(move[move[a]] == a for move in moves for a in range(4))
    half = Fraction(1, 2)

    def shape(cloud, ridge):
        n = len(cloud)
        mx, my = (Fraction(sum(col), n) for col in zip(*cloud))
        a = sum((x-mx)**2 for x, y in cloud) / n
        b = sum((y-my)**2 for x, y in cloud) / n
        c = sum((x-mx)*(y-my) for x, y in cloud) / n
        assert c*c <= a*b
        den = ridge + a + b
        if not den:
            assert len(set(cloud)) == 1
            return (0, 0, half)
        return a/den, b/den, half + c/den

    def gate(p, u, v, ball):
        a, b, c = p
        r2 = u*u + v*v
        form = (1+a)*u*u + (1+b)*v*v + 2*(c-half)*u*v
        assert r2 <= form <= 2*r2
        q = Fraction(1, 4) + form / (4*(1+r2))
        assert Fraction(1, 4) <= q < Fraction(7, 8)
        taper = max(0, Fraction(3, 8)-q)
        assert (taper > 0) == (r2 + 2*(form-r2) < 1)
        return taper if ball else q

    shapes = set()
    for n in (2, 3, 4):
        for cloud in combinations_with_replacement(range(4), n):
            for i in range(n):
                if ranks[cloud[i]] != max(ranks[a] for a in cloud):
                    continue
                survivors = [points[a] for j, a in enumerate(cloud) if j != i]
                for ridge in (0, half):
                    p = shape(survivors, ridge)
                    shapes.add(p)
                    assert all(0 <= x <= 1 for x in p)
                    checks += 1

    # Half-scale coordinates include both interior and exterior jumps.
    for ball in (False, True):
        trials = {}
        for p in shapes:
            rates = {}
            for a, b in product(range(4), repeat=2):
                u, v = (half*(x-y) for x, y in zip(points[a], points[b]))
                rates[a, b] = gate(p, u, v, ball)
                assert rates[a, b] == gate(p, -u, -v, ball)
                checks += 1
            trials[p] = rates
        for cut, start in product(range(4), repeat=2):
            laws = {}
            for p in shapes:
                law, env = Counter([start]), Counter([start])
                for move in moves:
                    after = Counter()
                    for a, mass in law.items():
                        b = move[a]
                        prob = trials[p][a, b] if ranks[b] < cut else 0
                        after[b] += mass*prob
                        after[a] += mass*(1-prob)
                    env += Counter({move[a]: v for a, v in env.items()})
                    law = after
                assert sum(law.values()) == 1 and sum(env.values()) == 2**len(moves)
                assert all(law[a] <= env[a] for a in range(4))
                laws[p] = law
                checks += 1
            for p, q in combinations_with_replacement(shapes, 2):
                e = max(abs(trials[p][ab]-trials[q][ab]) for ab in trials[p])
                dist = max(abs(a-b) for a, b in zip(p, q))
                tv = half*sum(abs(laws[p][a]-laws[q][a]) for a in range(4))
                assert e <= half*dist and tv <= 1-(1-e)**len(moves)
                checks += 1

    # Exact support test at the moving boundary, including equality.
    for j in range(1, 65):
        a = Fraction(j, 256)
        u = 2*(a+half)**2 - 2*a*a
        p = (1/u**2-1)*half
        if 0 < p < 1:
            assert gate((p, 0, half), u, 0, True) == 0
            assert gate((p/2, 0, half), u, 0, True) > 0
            assert gate(((p+1)/2, 0, half), u, 0, True) == 0
            checks += 3
    return checks


def check_hard_ellipsoids():
    """Rational checks of geometry, atom jumps and strict transition laws."""
    checks = 0
    ridge = Fraction(99, 448)

    def fitted(dx, dy, tau=ridge):
        # Two survivors, divisor two. The increment is C/(tau + trace C).
        den = 4*tau + dx*dx + dy*dy
        return (dx*dx/den, dy*dy/den, dx*dy/den) if den else (0, 0, 0)

    def level(p, u, v):
        a, b, c = p
        return u*u + v*v + 2*(a*u*u + b*v*v + 2*c*u*v)

    def passes(p, u, v):
        return abs(u) <= 1 and abs(v) <= 1 and level(p, u, v) < 1

    jump = Fraction(3, 4)
    boundary = fitted(jump, 0)
    assert level(boundary, jump, 0) == 1 and not passes(boundary, jump, 0)
    for k in range(1, 41):
        p = fitted(jump*(1-Fraction(1, 2**k)), 0)
        assert passes(p, jump, 0)
        assert 2**k * abs(p[0] - boundary[0]) < 1
        checks += 1

    delta = tuple(Fraction(i, 8) for i in range(-8, 9))
    for u, v in product(delta, repeat=2):
        p = fitted(u, v)
        assert level(p, 1, 1) == 2 + 2*(u+v)**2/(4*ridge + u*u + v*v)
        assert level(p, u, v) == level(p, -u, -v)
        checks += 1

    # The radial argument also covers singular quadratic forms at grid vertices.
    cube = tuple(product((0, 1), (0, 1), (Fraction(-1, 2), Fraction(1, 2))))
    for p, u, v in product(cube, delta, delta):
        value = level(p, u, v)
        for eta in (Fraction(1, 64), Fraction(1, 4), Fraction(3, 4)):
            t = 1 - eta
            assert level(p, t*u, t*v) == t*t*value
            if value <= 1 + eta:
                assert level(p, t*u, t*v) < 1 - eta
            checks += 1

    # At the reference jump every interior point of the rectangle passes.
    seed = (Fraction(7, 8), Fraction(3, 4))
    for i, j in product(range(1, 16), repeat=2):
        x, y = Fraction(1, 4)+Fraction(i, 128), Fraction(1, 8)+Fraction(j, 256)
        u, v = x-seed[0], y-seed[1]
        assert abs(y-x*x) < Fraction(1, 8)
        assert not passes(fitted(1, 1, 0), u, v) and passes(fitted(0, 0, 0), u, v)
        checks += 1

    # Far from the square, a clipped pair can have zero covariance while
    # the physical displacement still forces rejection. Exercise both axes.
    for radius in (Fraction(1, 8), Fraction(1), Fraction(32)):
        for k, sx, sy in product(range(1, 41), (-1, 1), (-1, 1)):
            far = radius + 2**k
            a = sx*far, sy*far
            for u, v in ((sx*jump, 0), (0, sy), (sx*jump, sy*jump)):
                b = a[0]+u, a[1]+v
                ca, cb = [tuple(max(-radius, min(radius, z)) for z in point)
                          for point in (a, b)]
                assert ca == cb
                for tau in (ridge, 0):
                    p = fitted(ca[0]-cb[0], ca[1]-cb[1], tau)
                    assert p == (0, 0, 0)
                    assert passes(p, b[0]-a[0], b[1]-a[1]) == (u*u+v*v < 1)
                    checks += 1

    # A finite redraw can have boundary atoms. Use its actual mean discrepancy.
    # On this grid there is no assumption of a density or continuous variation.
    points = tuple(product((Fraction(1, 8), Fraction(1, 2), Fraction(7, 8)), repeat=2))
    ranks = tuple(abs(y-x*x) for x, y in points)
    shapes = [boundary, fitted(0, 0), fitted(0, jump), fitted(jump, jump),
              fitted(jump, -jump), fitted(jump*Fraction(99, 100), 0)]
    indices = range(len(points))
    masks = []
    for p in shapes:
        mask = [[passes(p, x-a, y-b) for x, y in points] for a, b in points]
        assert all(mask[i][j] == mask[j][i] for i, j in product(indices, repeat=2))
        masks.append(mask)

    for cut in set(ranks) | {Fraction(1)}:
        for start in indices:
            laws = []
            for mask in masks:
                law = Counter([start])
                for _ in range(3):
                    after = Counter()
                    for i, count in law.items():
                        for j in indices:
                            after[j if mask[i][j] and ranks[j] < cut else i] += count
                    law = after
                assert sum(law.values()) == len(points)**3
                assert all(j == start or ranks[j] < cut for j in law)
                laws.append(law)
                checks += 1
            for p, q in combinations_with_replacement(range(len(masks)), 2):
                mismatch = max(sum(masks[p][i][j] != masks[q][i][j] for j in indices)
                               for i in indices)
                e = Fraction(mismatch, len(points))
                tv = Fraction(sum(abs(laws[p][j]-laws[q][j]) for j in indices), 2*len(points)**3)
                assert tv <= 1-(1-e)**3 <= 3*e
                checks += 1
    return checks


def check_location_walks():
    """Disc geometry and exact finite analogues of the two strict updates."""
    checks = 0
    half = Fraction(1, 2)
    quarter = half**2

    def apply(p, v):
        a, b, c = p
        x, y = v
        return a*x+c*y, c*x+b*y

    def det(p):
        a, b, c = p
        return a*b-c*c

    def adj(p):
        a, b, c = p
        return b, a, -c

    def inverse(p, z):
        return tuple(t/det(p) for t in apply(adj(p), z))

    def level(p, z):
        return sum(t*t for t in apply(p, z))

    def dist(p, q):
        return max(abs(v-w) for v, w in zip(p, q, strict=True))

    grid = [Fraction(i, 2) for i in range(3)]
    shapes = [(1+a, 1+b, c-half) for a, b, c in product(grid, repeat=3)]
    tests = list(product([Fraction(i, 4) for i in range(-4, 5)], repeat=2))
    values = {p: [level(p, v) for v in tests] for p in shapes}
    for p in shapes:
        assert 3*quarter <= det(p) == det(adj(p)) <= 4
        for v in tests:
            assert inverse(p, apply(p, v)) == v
            assert apply(p, inverse(p, v)) == v
            assert inverse(adj(p), v) == tuple(t/det(p) for t in apply(p, v))
            assert level(p, inverse(p, v)) == sum(t*t for t in v)
            checks += 1
    changes = 0
    for p, q in combinations_with_replacement(shapes, 2):
        delta = dist(p, q)
        assert dist(adj(p), adj(q)) == delta
        assert abs(det(p)-det(q)) <= 5*delta
        for a, b in zip(values[p], values[q], strict=True):
            assert abs(a-b) <= 20*delta
            if (a < quarter) != (b < quarter):
                assert abs(4*a-1) <= 80*delta
                changes += 1
            checks += 1
    assert changes > 0

    # A two-survivor covariance has divisor two. The aligned transform
    # fixes their difference and contracts its orthogonal complement.
    for (x, y), tau in product(tests, (0, Fraction(1, 64), quarter)):
        s = x*x+y*y
        d = 4*tau+s
        t = 1/d if d else 0
        p = 1+t*x*x, 1+t*y*y, t*x*y
        k = 1+s*t
        assert det(p) == k and 1 <= k <= 2
        assert inverse(adj(p), (x, y)) == (x, y)
        assert inverse(adj(p), (-y, x)) == (-y/k, x/k)
        assert level(p, (1, 1)) == 2+(x+y)**2*(8*tau+3*s)*t*t
        checks += 1

    # Each half-step lies strictly inside the unit disc scaled by 1/2.
    # Moving to the same endpoint with the narrower ellipse is impossible.
    for i in range(9, 17):
        t = Fraction(i, 24)
        assert level((1, 1, 0), (t/2, t/2)) < quarter
        assert level((2, 2, 0), (t, t)) > 1
        for seed in (Fraction(1, 32), Fraction(1, 24)):
            for r in (t/2, t):
                z = seed+r
                assert 0 < z < 1 and abs(z-z*z) < Fraction(3, 8)
            checks += 1

    # Symmetric finite jump densities can exceed one. Residual mass
    # holds the entire old pair. A proposal within the same physical
    # site can renew its tie. Only a strict destination rank passes.
    states = list(product(range(3), range(2)))
    ranks = [0, 1, 2, 3, 2, 3]
    laws = [(2, half), (1, half), (1, 1), (half, 0)]
    size = len(states)
    indices = range(size)

    def moving(law, i, j):
        same, other = law
        return Fraction(same if states[i][0] == states[j][0] else other, size)

    def strict(law, i, cut):
        row = [moving(law, i, j) if ranks[j] < cut else 0 for j in indices]
        row[i] += 1-sum(row)
        assert sum(row) == 1 and min(row) >= 0
        return row

    for law in laws:
        for i in indices:
            assert sum(moving(law, i, j) for j in indices) <= 1
            assert all(moving(law, i, j) == moving(law, j, i) for j in indices)
            assert strict(law, i, ranks[i ^ 1])[i ^ 1] == 0
            assert strict(law, i, 4)[i ^ 1] == moving(law, i, i ^ 1)
            checks += 1
    for p, q in combinations_with_replacement(laws, 2):
        e = min(1, max(sum(abs(moving(p, i, j)-moving(q, i, j)) for j in indices)
                       for i in indices))
        for cut in range(5):
            runs = []
            for law in (p, q):
                rows = [strict(law, i, cut) for i in indices]
                runs.append([[sum(rows[i][j]*rows[j][k] for j in indices)
                              for k in indices] for i in indices])
            for i in indices:
                left, right = runs[0][i], runs[1][i]
                tv = sum(abs(a-b) for a, b in zip(left, right, strict=True))/2
                assert tv <= 1-(1-e)**2 <= 2*e
                assert all(k == i or ranks[k] < cut or left[k] == right[k] == 0
                           for k in indices)
                checks += 1
    return checks


def check_exact_redraws():
    """Strict three-stage redraws, including massless seeds exactly on a cut."""
    checks = 0

    def check_list(rank, quantile, cut, floors):
        # Start a row at every point and at one additional boundary seed.
        # No proposal ever draws the extra seed.
        n = len(rank)
        passed = [j for j, x in enumerate(rank) if x < cut]
        u = Fraction(len(passed), n)
        assert min(floors) <= u
        q = quantile + (u,)
        # Apply to all singleton tests by backward recursion. A rejected
        # destination adds its probability to the current row.
        matrix = [[Fraction(i == j) for j in range(n+1)] for i in range(n+1)]
        for c in reversed(floors):
            low = [i for i, x in enumerate(quantile) if x < c]
            high = [i for i, x in enumerate(quantile) if c <= x <= 2*c]
            assert len(low) == len(high) == n*c
            d = Fraction(sum(j in passed for j in high), len(high))
            for inner, prob in [(False, 1/(1+d)), (True, 1), (False, 1)]:
                updated = []
                for i, x in enumerate(q):
                    destinations = (low if inner else high) if x < c else (
                        low if x <= 2*c and not inner else [])
                    if not destinations:
                        updated.append(matrix[i])
                        continue
                    step = Fraction(prob, len(destinations))
                    row = matrix[i].copy()
                    for j in destinations:
                        if j in passed:
                            for k in range(n+1):
                                row[k] += step*(matrix[j][k]-matrix[i][k])
                    updated.append(row)
                matrix = updated
        target = [Fraction(j in passed, len(passed)) for j in range(n+1)]
        count = 0
        for x, row in zip(rank + (cut,), matrix, strict=True):
            if x <= cut:
                assert row == target
                count += len(row)
        return count

    for n in (8, 16):
        rank = tuple(Fraction(2*j+1, 2*n) for j in range(n))
        floors = [Fraction(1, 2**k) for k in range(1, n.bit_length())]
        for j in range(2, 2*n+1):
            cut = Fraction(j, 2*n)
            for c in floors:
                if c <= cut <= 2*c:
                    checks += check_list(rank, rank, cut, [c])
            for order in (floors, floors[::-1]):
                checks += check_list(rank, rank, cut, order)

        # The two conditional CDFs have plateaus. Split each rank atom
        # over its mass interval, with cuts at the interval endpoints.
        pairs = [(min(y, 1-y), max(y, 1-y)) if y < Fraction(3, 4) else (y, 1-y)
                 for y in rank]
        assert sorted(x for pair in pairs for x in pair) == sorted(rank*2)
        for flag, values in enumerate(zip(*pairs, strict=True)):
            assert sum(y < Fraction(1, 2) for y in values) == n*(3-2*flag)//4
            order = sorted(range(n), key=values.__getitem__)
            quantile = tuple(rank[order.index(j)] for j in range(n))
            for j in range(2, 2*n+1):
                checks += check_list(values, quantile, Fraction(j, 2*n), floors)

    # Charge up to the first positive deletion. Check the drift for
    # every slot and order, also for repeated labels and boundary seeds.
    for n in (2, 3, 4):
        for cloud in combinations_with_replacement(range(4), n):
            a = max(cloud)
            for q in range(1, 5):
                for v, x in enumerate(cloud):
                    if x != a:
                        continue
                    initial = sum(y < q for y in cloud)
                    for j, seed in enumerate(cloud):
                        if j == v:
                            continue
                        for m in (1, 2, 3):
                            drift = Fraction()
                            for candidates in product(range(4), repeat=m):
                                eligible = [seed] + [y for y in candidates if y < a]
                                drift += (n+1-initial if x < q else
                                          Fraction(sum(y < q for y in eligible), len(eligible)))
                            assert drift / 4**m >= Fraction(m*q, 4*(m+1))
                            checks += 1
    return checks


if __name__ == "__main__":
    print(check_exact_redraws(), "strict redraws, conditional CDFs and positive-deletion drift")
    print(check_deletions(), "paired deletions")
    print(check_coverage(), "coverage bounds")
    print(check_pools(), "conditional pool balance and strip comparisons")
    print(check_pool_laws(), "pool formulas, strict walks, exact sections and folded ranks")
    print(check_selection(), "paired bit-flip histories")
    print(check_menu(), "physical menu and posterior checks")
    print(check_mixtures(), "continuous mixture and covariance checks")
    print(check_matrix_walks(), "matrix fits, strict products and support boundaries")
    print(check_hard_ellipsoids(), "hard ellipsoids, clipping, boundary atoms and strict walks")
    print(check_location_walks(), "location matrices, moving boundaries, ties and two-step laws")
