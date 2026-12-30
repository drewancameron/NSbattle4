"""Exact checks of the shared-section estimates, covariances and higher moments."""

from fractions import Fraction as F
from itertools import product
from math import comb


def dyadic():
    checks = 0
    for n in range(2, 27):
        depth = (n * n - 1).bit_length()
        for i in range(n * n + 1):
            x = F(i, n * n)
            prev = x // 1
            for level in range(1, depth + 1):
                index = x * 2**level // 1
                rounded = F(index, 2**level)
                assert F(index // 2, 2**(level - 1)) == prev
                assert 0 <= rounded - prev <= F(1, 2**level)
                prev = rounded
                checks += 1
            assert 0 <= x - prev < F(1, 2**depth)
            checks += 1
    return checks


def primitives(x):
    """A unit sign that changes at 1/3 and 3/4 and the constant one."""
    return x - 2 * max(0, min(x, F(3, 4)) - F(1, 3)), x


def fluid():
    checks = 0
    for n in range(2, 15):
        radii = [F(n, n + 1)**i for i in range(2 * n + 1)]
        points = set(radii) | {F(j, 12) for j in range(13)}
        for a in points:
            f = list(primitives(a))
            val = [n * x for x in f]
            for i, r in enumerate(radii):
                for u, v in zip(val, f):
                    gap = abs(u - n * v / r)
                    assert gap <= n * ((a - r) / r)**2
                    if a <= r:
                        assert gap == 0
                    checks += 1
                val = [u + v / r for u, v in zip(val, primitives(min(a, r)))]
            for width in (F(0), F(1, n * n), F(1, n), F(1, 2)):
                count = sum(abs(a - r) <= width for r in radii[:-1])
                assert count <= 2 + 2 * n * width / radii[-1]
                checks += 1
    return checks


def discount():
    """Use arbitrary rational volumes to check the exact algebra before bounding."""
    checks = 0
    for n in range(2, 7):
        for start in product((-1, 1), repeat=n):
            for births in product((-1, 1), repeat=4):
                row = list(start)
                initial = F(sum(row), n)
                dead = noise = drift = corr = F(0)
                v = F(1)
                for i, y in enumerate(births):
                    next_v = v * F(n * n, n * n + n + 1)
                    # Exercise a uniform draw from the other labels, including repeats.
                    slot = (2 * i + 1) % n
                    mean = F(sum(row), n)
                    victim = row[slot]
                    pred = F(sum(row) - victim, n - 1)
                    dead += (v - next_v) * victim
                    survivors = row[:slot] + row[slot + 1:]
                    innovation = next_v * (y - pred)
                    correction = next_v * (pred - mean)
                    # Check each term before they cancel in the total.
                    assert sum(x - pred for x in survivors) == 0
                    assert (n - 1) * innovation == next_v * sum(y - x for x in survivors)
                    assert (n - 1) * correction == next_v * (mean - victim)
                    noise += innovation
                    drift += correction
                    corr += (n * (v - next_v) - next_v) * (victim - mean)
                    row[slot] = y
                    v = next_v
                    total = dead + v * F(sum(row), n)
                    assert n * (total - initial) == noise + drift + corr
                    checks += 1
    return checks


def backward():
    """Step functions with a partial terminal cell and a right-endpoint primitive."""
    checks = 0
    for n in range(2, 14):
        for k in range(0, 2 * n + 1):
            for end in (F(0), F(1, 3), F(1, 2)):
                widths = [F(1, n)] * k + [end / n]
                marks = [F((7 * i + n) % 11 - 5, 5) for i in range(k + 1)]
                initial = F(n - k, n)
                increments = [F((3 * i + k) % 7 - 3, 3) for i in range(k)]
                left = sum(w * m * (initial + sum(increments[:i]))
                           for i, (w, m) in enumerate(zip(widths, marks)))
                primitive = [sum(w * m for w, m in zip(widths[i:], marks[i:]))
                             for i in range(k + 1)]
                right = initial * primitive[0] + sum(
                    inc * primitive[i + 1] for i, inc in enumerate(increments)
                )
                assert left == right
                checks += 1
    return checks


def shell():
    """Exact refreshed-sign primitive on the positive sign fibre.

    Write b for the time-s radius, q for the terminal radius, r for the
    geometric radius and a for the realised cut. Integrate over ranks
    before and after changing variables from time to radius.
    """
    checks = 0
    for den in range(1, 14):
        grid = [F(i, den) for i in range(den + 1)]
        for j, b in enumerate(grid[1:], 1):
            for q in grid[1:j+1]:
                def integral(a):
                    # P_s(z,+1) = -(b-max(z,q))_+ on the unit interval.
                    x = min(a, b)
                    by_rank = -(b-q)*min(x, q) - max(0, x-q)*(2*b-x-q)/2
                    # Exchange integration over z<a with the radius integral.
                    y = min(b, max(q, a))
                    by_radius = -(y*y-q*q)/2 - a*(b-y)
                    assert by_rank == by_radius
                    return by_rank

                at_cut = [integral(a) for a in grid]
                # A full-prior redraw averages the two sign fibres at b.
                # The negative fibre has the opposite primitive at every rank.
                # The grid contains both kinks so the trapezoidal rule is exact.
                def minus_sign(z):
                    return max(0, b - max(z, q))

                negative = sum((y-x) * (minus_sign(x) + minus_sign(y)) / 2
                               for x, y in zip(grid[:j], grid[1:j+1]))
                assert (at_cut[j] + negative) / (2 * b) == 0
                for r in grid[j:]:
                    baseline = integral(r)
                    assert baseline == at_cut[j]
                    for a, value in zip(grid, at_cut):
                        loss = value - baseline
                        # Integrating the linear edge gives the sharp factor 1/2.
                        assert 0 <= loss <= (a-r)**2 / 2
                        if a >= b:
                            assert loss == 0
                        if q <= a <= b:
                            assert loss == (a-b)**2 / 2
                        checks += 1
    return checks


def signs():
    checks = 0
    for den in range(1, 31):
        for num in range(1, den + 1):
            q = F(num, den)
            # Rank integration first. G=f*max(z,q) on the strict prior.
            initial = q**3 + (1 - q**3) / 3
            # Integrate I_r(G²) dr/r from q to 1.
            innovations = (1 - q**2) / 6 + 2 * q**3 * (1 / q - 1) / 3
            refreshed = initial + innovations
            # Integrate squared dead weights, then add the live contribution.
            deleted = (1 - q**2) / 2
            assert refreshed == deleted + q**2
            retained = 1 + deleted
            assert retained - refreshed == 1 - q**2
            if 2 * q == 1:
                assert (retained, refreshed) == (F(11, 8), F(5, 8))
            checks += 1
    return checks


def joint_signs():
    """One retained sign R and one refreshed sign F on the same run.

    G for aR+bF at radius r is arR+b*max(z,q)F on the strict prior.
    Integrate the two pieces in rank separately, then integrate in time.
    """
    checks = 0
    marks = [(1, 2), (-1, 1), (0, 0), (-2, -4), (1, 0), (0, 1)]
    for den in range(1, 13):
        for num in range(1, den + 1):
            q = F(num, den)
            retained, refreshed = (3-q*q)/2, (1+q*q)/2

            def cov(f, g):
                return f[0]*g[0]*retained + f[1]*g[1]*refreshed

            def rank_cov(f, g, r):
                # Integrate a quadratic over [q,r] by Simpson's rule.
                def pair(z):
                    return sum((f[0]*r*i + f[1]*z*j)*(g[0]*r*i + g[1]*z*j)
                               for i, j in product((-1, 1), repeat=2)) / 4
                return (q*pair(q) + (r-q)*(pair(q)+4*pair((r+q)/2)+pair(r))/6) / r

            for f, g in product(marks, repeat=2):
                initial = rank_cov(f, g, F(1))
                cross = cov(f, g)
                # The instantaneous covariance is A*r²+B/r.
                a = f[0]*g[0] + F(f[1]*g[1], 3)
                b = 2*q**3*f[1]*g[1]/3
                for r in (q, (q+1)/2, F(1)):
                    assert rank_cov(f, g, r) == a*r*r + b/r
                assert initial + a*(1-q*q)/2 + b*(1/q-1) == cross
                assert cross**2 <= cov(f, f)*cov(g, g)
                for x, y in product(range(-2, 3), repeat=2):
                    h = tuple(x*u+y*v for u, v in zip(f, g))
                    assert cov(h, h) == x*x*cov(f, f)+2*x*y*cross+y*y*cov(g, g)
                    checks += 1
            if 2*q == 1:
                f, g = marks[:2]
                assert (cov(f, f), cov(f, g), cov(g, g)) == (F(31, 8), F(-1, 8), 2)
    return checks


def ratio_error():
    """Zero fallback and the relative denominator error, including the boundary."""
    checks = 0
    for n in range(2, 14):
        for k in range(1, n+1):
            d = F(k, n)
            for j in range(n+1):
                t = F(j, n)
                for u, b in product((F(-1), F(0), F(1)), repeat=2):
                    posterior = u if t else 0
                    contrast = t*(u-b)/d
                    residual = posterior-b-contrast
                    if t:
                        assert residual == contrast*(d/t-1)
                    else:
                        assert posterior == contrast == 0 and residual == -b
                    for delta in (F(1), F(1, 2), F(1, 4)):
                        if abs(t-d) < delta*d/2:
                            assert t > 0 and abs(residual) <= delta*abs(contrast)
                        else:
                            assert abs(residual) <= 2+2/d
                        checks += 1
    return checks


def posterior_majorant():
    """Test the bound before multiplying both sides by the root population."""
    checks = 0
    for n in range(2, 14):
        for k, j in product(range(1, n+1), range(n+1)):
            d, t = F(k, n), F(j, n)
            for u, b in product((F(-1), F(-1, 3), F(0), F(1)), repeat=2):
                report = (u if t else 0) - b
                effective = t*(u-b)/d
                bound = 2*abs(effective) + (1+abs(b))*2/d*abs(t-d)
                assert abs(report) <= bound
                for p in (1, 2, 4, 7):
                    assert abs(report)**p <= bound**p
                    checks += 1
    return checks


def initial_products():
    """At horizon zero use X = 2S+T, Y = S-3T for independent fair signs."""
    checks = 0
    for n in range(2, 21):
        # Count pairs of initial sign sums without floating point scaling.
        law = [(2*i-n, comb(n, i)) for i in range(n+1)]
        row = [(2*s+t, s-3*t, a*b) for (s, a), (t, b) in product(law, repeat=2)]
        signed = [1, 0, 1, 0, 3-F(2, n), 0, 15-F(30, n)+F(16, n*n)]
        for degree in range(7):
            for i in range(degree+1):
                j = degree-i
                raw = sum(w*x**i*y**j for x, y, w in row)
                if degree % 2:
                    assert raw == 0
                else:
                    actual = F(raw, 4**n * n**(degree//2))
                    expanded = sum(comb(i, a)*comb(j, b)*2**a*(-3)**(j-b)
                                   * signed[a+b]*signed[degree-a-b]
                                   for a in range(i+1) for b in range(j+1))
                    assert actual == expanded
                    if i == j == 2:
                        # Gaussian pairings give 5*10 + 2*(-1)**2.
                        assert actual == 52-F(26, n)
                checks += 1
    return checks


def comparison_degree():
    """Two-point laws with one rare disagreement in a bounded raw report."""
    checks = 0
    for n in range(2, 50):
        # Error 1/N² is o(1/N) but leaves a unit fourth-moment gap.
        rare = F(1, n*n)
        assert n*rare == F(1, n) and n*n*rare == 1
        for d in range(5):
            prob = F(1, n**(d+1))
            for k in range(2*d+1):
                for a, b in product(range(-2, 3), repeat=2):
                    # Square the scaled difference to avoid irrational roots.
                    gap_sq = n**k * (prob*(a**k-b**k))**2
                    assert gap_sq <= (2*2**k*n**d*prob)**2
                    checks += 1
    return checks


if __name__ == "__main__":
    total = 0
    for test in (dyadic, fluid, discount, backward, shell, signs, joint_signs, ratio_error,
                 posterior_majorant, initial_products, comparison_degree):
        result = test()
        total += result
        print(test.__name__, result)
    print(total, "exact checks passed")
