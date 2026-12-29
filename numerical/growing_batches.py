"""Paired frozen-pool experiment for splitting.md, section C.

Use G0 in two dimensions, where mass is 1 - exp(-|x|²/2). Every method
starts from the same prior cloud for each (population, replicate). All
subsequent random streams are independent across methods and widths.
"""

import argparse
import csv
import math
from pathlib import Path
import time

import numpy as np

CUTS = np.array([0.5, 0.25])
METHODS = ("ideal", "redraw", "G0")
H = math.log(4.0)


def widths(n):
    # Integer cube root of N squared, including exact cubes.
    k = round(n ** (2 / 3))
    return (1, 2, math.isqrt(n), k - int(k ** 3 > n * n), n // 2)


def energy(x):
    return (x[..., 0] ** 2 + x[..., 1] ** 2) / 2


def mass(x):
    return -np.expm1(-energy(x))


def partition(z, k, rng):
    """Sort decreasing ranks stably after a fresh uniform tie order per row."""
    n = z.shape[1]
    order = rng.permuted(np.broadcast_to(np.arange(n), z.shape), axis=1)
    permuted = np.take_along_axis(z, order, axis=1)
    idx = np.take_along_axis(order, np.argsort(-permuted, axis=1, kind="stable"), axis=1)
    return idx[:, :k], idx[:, k:]


def biggest_tie(sorted_z):
    start = np.ones_like(sorted_z, dtype=bool)
    start[:, 1:] = sorted_z[:, 1:] != sorted_z[:, :-1]
    i = np.arange(sorted_z.shape[1])
    latest = np.maximum.accumulate(np.where(start, i, 0), axis=1)
    return (i - latest).max(axis=1) + 1


def walk(x, cut, method, rng):
    """Draw independent children conditional on the frozen seeds and cut."""
    if method == "ideal":
        u = rng.random(x.shape[:2]) * cut
        radius = np.sqrt(-2 * np.log1p(-u))
        angle = rng.uniform(0, 2 * math.pi, u.shape)
        return np.stack((radius * np.cos(angle), radius * np.sin(angle)), axis=-1)
    if method == "redraw":
        y = rng.standard_normal(x.shape)
        return np.where((mass(y) < cut)[..., None], y, x)
    if method != "G0":
        raise ValueError(method)
    for _ in range(4):
        y = x + rng.standard_normal(x.shape) / math.sqrt(8)
        accept = (mass(y) < cut) & (rng.random(x.shape[:2]) < np.exp(energy(x) - energy(y)))
        x = np.where(accept[..., None], y, x)
    return x


def run(initial, k, method, rng, horizon=H):
    """Use completed logarithmic batches, including the last cut and all its births."""
    reps, n, d = initial.shape
    if not 1 <= k < n or d != 2:
        raise ValueError("require two dimensions and 1 <= K < N")
    p = k / n
    step = -math.log1p(-p)
    j = math.floor(horizon / step)
    if not j:
        raise ValueError("the horizon must include at least one batch")
    x = initial.copy()
    z = mass(x)
    counts = (z[..., None] < CUTS).sum(axis=1)
    ties = np.zeros(reps, dtype=int)
    rows = np.arange(reps)[:, None]
    for _ in range(j):
        dead, pool = partition(z, k, rng)
        ordered = np.concatenate((dead, pool), axis=1)
        ties = np.maximum(ties, biggest_tie(z[rows, ordered]))
        cut = z[rows, dead[:, -1:]]
        parent = pool[rows, rng.integers(n - k, size=(reps, k))]
        y = walk(x[rows, parent], cut, method, rng)
        new_z = mass(y)
        x[rows, dead] = y
        z[rows, dead] = new_z
        counts += (new_z[..., None] < CUTS).sum(axis=1)
    ties = np.maximum(ties, biggest_tie(np.sort(z, axis=1)))
    t = np.arange(1, j + 1) * step
    center = CUTS + p * np.minimum(1, np.exp(t[:, None]) * CUTS).sum(axis=0)
    return j, -np.log(cut[:, 0]), math.sqrt(n) * (counts / n - center), ties / n


def summarize(initial, k, method, rng):
    reps, n, _ = initial.shape
    start = time.perf_counter()
    j, clock, records, ties = run(initial, k, method, rng)
    elapsed = time.perf_counter() - start
    # Each attempt costs one potential evaluation. Count the initial evaluations once.
    calls = reps * (n + j * k * (4 if method == "G0" else 1))
    step = -math.log1p(-k / n)
    sequential = j * k / n
    harmonic = j * math.fsum(1 / (n - i) for i in range(k))
    cov = np.cov(records.T, ddof=1)
    return dict(method=method, N=n, K=k, reps=reps, batches=j, log_time=j * step,
                sequential_time=sequential, mean_log_cut=clock.mean(),
                shift_log=math.sqrt(n) * (clock.mean() - j * step),
                shift_sequential=math.sqrt(n) * (clock.mean() - sequential),
                shift_se=clock.std(ddof=1) * math.sqrt(n / reps),
                ideal_shift_log=math.sqrt(n) * (harmonic - j * step),
                mean_half=records[:, 0].mean(), mean_quarter=records[:, 1].mean(),
                var_half=cov[0, 0], cov_half_quarter=cov[0, 1], var_quarter=cov[1, 1],
                mean_max_tie=ties.mean(), max_tie=ties.max(), calls=calls,
                microseconds_per_call=1e6 * elapsed / calls)


def study(populations, reps, seed):
    for n in populations:
        initial = np.random.default_rng([seed, n]).standard_normal((reps, n, 2))
        for k in dict.fromkeys(widths(n)):
            for i, method in enumerate(METHODS):
                yield summarize(initial, k, method, np.random.default_rng([seed, n, k, i]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reps", type=int, default=512)
    parser.add_argument("--seed", type=int, default=22072026)
    parser.add_argument("--populations", type=int, nargs="+", default=[64, 256, 1024])
    parser.add_argument("--output", type=Path, default=Path(__file__).with_suffix(".csv"))
    args = parser.parse_args()
    if args.reps < 2 or min(args.populations) < 4:
        parser.error("require at least two replicates and four particles")
    with args.output.open("w", newline="") as out:
        writer = None
        for result in study(args.populations, args.reps, args.seed):
            if writer is None:
                writer = csv.DictWriter(out, fieldnames=result, lineterminator="\n")
                writer.writeheader()
            writer.writerow(result)
            out.flush()
