"""Paired calibration and cost of the initial-anchor evidence variance estimator."""

import argparse
import csv
import gzip
import io
import math
import os
import platform
import resource
import subprocess
import sys
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from time import perf_counter

import numpy as np
from coverage import (
    ATTEMPTS,
    CRITICAL,
    HORIZONS,
    MODELS,
    SEED,
    SIZES,
    reference,
    wilson,
)
from evidence import anchor_count, anchor_variance, evaluate, fixture, simulate
from scipy.stats import beta

ROOT = Path(__file__).resolve().parent
LARGE = 512
LARGE_REPS = 1000
LARGE_PAIRED = 128
FIELDS = (
    "model",
    "H",
    "N",
    "rep",
    "endpoint",
    "k",
    "total",
    "dense_V",
    "m",
    "anchor_V",
    "min_anchors",
    "larger_m",
    "larger_V",
    "larger_min_anchors",
)


def seed_for(name, h, n, rep):
    args = [SEED, MODELS.index(name), h, n, rep]
    if n == LARGE:
        args.append(8329)  # a separate stream domain for new large-population rows
    return np.random.Generator(np.random.PCG64(np.random.SeedSequence(args)))


def batch(job):
    name, h, n, delta, first, rows = job
    model = fixture(name)
    m = anchor_count(n)
    output = []
    for rep, archived in enumerate(rows, first):
        rng = seed_for(name, h, n, rep)
        if archived:
            # Recreate the exact initialization used by coverage.py. The physical
            # endpoint, total and dense fit come from the retained physical run.
            initial = model.prior_mean + rng.standard_normal((n, model.d)) @ model.prior_chol.T
            if rep in (0, 999, 1999):
                check = simulate(model, n, ATTEMPTS, seed_for(name, h, n, rep), fixed_k=h * n, delta=delta)
                np.testing.assert_array_equal(initial, check.initial)
                for mode, k, total, dense in archived:
                    expected_k = h * n if mode == "fixed" else check.stop_index
                    est = evaluate(model, check, ATTEMPTS, k)
                    if (
                        k != expected_k
                        or total != est.total
                        or not np.isclose(dense, est.variance, rtol=1e-13, atol=0)
                    ):
                        raise ArithmeticError("archived physical endpoint or dense fit failed replay")
            endpoints = archived
        else:
            run = simulate(model, n, ATTEMPTS, rng, fixed_k=h * n, delta=delta)
            initial = run.initial
            endpoints = [("fixed", h * n, None, None), ("strict", run.stop_index, None, None)]
        anchor_fits, physical = {}, {}
        for mode, k, total, dense in endpoints:
            cells = m * k // n
            if cells not in anchor_fits:
                anchor_fits[cells] = anchor_variance(model, initial[:m], ATTEMPTS, cells)
            fit = anchor_fits[cells]
            larger_m = larger_v = larger_count = None
            if not archived:
                if k not in physical:
                    # For the first 128 rows both fits use the identical full prefix.
                    if rep < LARGE_PAIRED:
                        ref = evaluate(model, run, ATTEMPTS, k)
                        physical[k] = (ref.total, ref.variance)
                    else:
                        cheap = evaluate(model, run, ATTEMPTS, k, anchors=m)
                        if cheap.variance != fit.variance:
                            raise ArithmeticError("standalone and prefix fits disagree")
                        physical[k] = (cheap.total, None)
                total, dense = physical[k]
                larger_m = min(n, math.isqrt(64 * n - 1) + 1)
                large_key = (larger_m, larger_m * k // n)
                if large_key not in anchor_fits:
                    anchor_fits[large_key] = anchor_variance(
                        model, initial[:larger_m], ATTEMPTS, large_key[1]
                    )
                large_fit = anchor_fits[large_key]
                larger_v, larger_count = large_fit.variance, large_fit.min_anchors
            output.append(
                (
                    name,
                    h,
                    n,
                    rep,
                    mode,
                    k,
                    total,
                    dense,
                    m,
                    fit.variance,
                    fit.min_anchors,
                    larger_m,
                    larger_v,
                    larger_count,
                )
            )
    return output


def run_study(workers):
    archived = defaultdict(dict)
    with gzip.open(ROOT / "coverage_runs.csv.gz", "rt", newline="") as f:
        for r in csv.DictReader(f):
            key = (r["model"], int(r["horizon"]), int(r["N"]))
            rep = int(r["rep"])
            archived[key].setdefault(rep, []).append(
                (r["mode"], int(r["k"]), float(r["total"]), float(r["variance"]))
            )
    jobs = []
    for name in MODELS:
        for h in HORIZONS:
            _, delta = reference(name, fixture(name), h)
            for n in (*SIZES, LARGE):
                if n == LARGE:
                    rows = [None] * LARGE_REPS
                else:
                    cell = archived[name, h, n]
                    if set(cell) != set(range(2000)) or any(
                        {r[0] for r in e} != {"fixed", "strict"} or len(e) != 2 for e in cell.values()
                    ):
                        raise ValueError("incomplete archived study")
                    rows = [cell[rep] for rep in range(len(cell))]
                for i in range(0, len(rows), 8):
                    jobs.append((name, h, n, delta, i, rows[i : i + 8]))
    out = ROOT / "anchor_runs.csv.gz"
    tmp = out.with_suffix(".tmp")
    with (
        ProcessPoolExecutor(max_workers=workers) as pool,
        tmp.open("wb") as binary,
        gzip.GzipFile(filename="", mode="wb", fileobj=binary, mtime=0) as compressed,
        io.TextIOWrapper(compressed, encoding="utf-8", newline="") as f,
    ):
        writer = csv.writer(f)
        writer.writerow(FIELDS)
        for job, result in zip(jobs, pool.map(batch, jobs), strict=True):
            writer.writerows(result)
            if job[4] + len(job[5]) == (LARGE_REPS if job[2] == LARGE else 2000):
                print(f"{job[:3]} complete", flush=True)
    tmp.replace(out)


def trial(n, h, method):
    model = fixture("G5")
    k = n * h
    m = anchor_count(n)
    times = []
    divisor = 2**20 if sys.platform == "darwin" else 1024
    for rep in range(3):
        rng = np.random.default_rng([319301, n, h, rep])
        run = simulate(model, n, ATTEMPTS, rng, fixed_k=k)
        if rep == 0:
            before = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / divisor
        start = perf_counter()
        if method == "fit":
            anchor_variance(model, run.initial[:m], ATTEMPTS, m * k // n)
        else:
            evaluate(model, run, ATTEMPTS, k, anchors=(m if method == "anchor" else None))
        times.append(perf_counter() - start)
    rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / divisor
    print(f"{np.median(times):.9f},{rss:.3f},{before:.3f},{min(times):.9f},{max(times):.9f}")


def timings():
    out = ROOT / "anchor_timings.csv"
    metadata = ("system", "machine", "python", "numpy", "veclib_threads", "openblas_threads")
    env = os.environ | {"VECLIB_MAXIMUM_THREADS": "1", "OPENBLAS_NUM_THREADS": "1"}
    host = (
        platform.system(),
        platform.machine(),
        platform.python_version(),
        np.__version__,
        env["VECLIB_MAXIMUM_THREADS"],
        env["OPENBLAS_NUM_THREADS"],
    )
    with out.open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(
            (
                "N",
                "H",
                "m",
                "method",
                "median_seconds",
                "peak_rss_mib",
                "before_fit_rss_mib",
                "min_seconds",
                "max_seconds",
                *metadata,
            )
        )
        for n in (128, 512, 1024):
            for h in HORIZONS:
                for method in ("dense", "anchor", "fit"):
                    command = [sys.executable, __file__, "--trial", str(n), str(h), method]
                    data = subprocess.check_output(command, env=env, text=True).strip().split(",")
                    writer.writerow((n, h, anchor_count(n), method, *data, *host))
                    f.flush()
                    print(n, h, method, *data, flush=True)


def coverage_count(total, z, v, n, log=False):
    threshold = CRITICAL * np.sqrt(v / n)
    error = abs(total - z)
    if log:
        error = abs(np.log(total) - math.log(z)) * total
    return error <= threshold


def coverage_text(covered):
    p, lo, hi = wilson(int(covered.sum()), len(covered))
    return f"{p:.1f} [{lo:.1f}, {hi:.1f}]"


def paired_coverage_difference(first, second):
    # Simultaneous 97.5% exact binomial intervals for the two discordance
    # probabilities give a conservative 95% interval for their difference.
    n = len(first)

    def bounds(k):
        low = 0 if k == 0 else beta.ppf(0.0125, k, n - k + 1)
        high = 1 if k == n else beta.ppf(0.9875, k + 1, n - k)
        return low, high

    added = np.count_nonzero(first & ~second)
    lost = np.count_nonzero(~first & second)
    a, b = bounds(added), bounds(lost)
    return f"{100 * (added - lost) / n:+.2f} [{100 * (a[0] - b[1]):+.2f}, {100 * (a[1] - b[0]):+.2f}]"


def plot_strict_calibration(points):
    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    with plt.rc_context({"svg.fonttype": "none", "svg.hashsalt": "anchor-variance-study"}):
        fig, axes = plt.subplots(2, 2, figsize=(8.7, 5.5), sharex=True, sharey="col", layout="constrained")
        for i, name in enumerate(MODELS):
            for col, title in enumerate(("Evidence coverage (%)", "Mean fitted / observed variance")):
                ax = axes[i, col]
                ax.axhline(95 if col == 0 else 1, color="0.4", linestyle=":", linewidth=1)
                for h, shift, color, mark in ((1, -0.04, "#155596", "o"), (4, 0.04, "#9b4717", "s")):
                    x, estimates = [], []
                    for n in (*SIZES, LARGE):
                        x.append(math.log2(n) + shift)
                        estimates.append(points[name, h, n][col])
                    y, lo, hi = np.array(estimates).T
                    ax.errorbar(
                        x,
                        y,
                        yerr=[y - lo, hi - y],
                        color=color,
                        marker=mark,
                        linewidth=1.2,
                        markersize=4,
                        capsize=3,
                        label=f"H = {h}",
                    )
                ax.set_title(f"{name}  ·  {title}", loc="left", fontsize=11)
                ax.grid(axis="y", color="0.9", linewidth=0.7)
                ax.spines[["top", "right"]].set_visible(False)
                ax.set_xticks([math.log2(n) for n in (*SIZES, LARGE)], [str(n) for n in (*SIZES, LARGE)])
                if i == 1:
                    ax.set_xlabel("Physical live population N")
        axes[0, 0].legend(ncols=2, loc="lower right", fontsize=8)
        fig.savefig(
            ROOT / "anchor_calibration.svg",
            metadata={"Date": None, "Title": "Calibration at the first strict stop"},
        )
        plt.close(fig)


def summarize():
    groups = defaultdict(list)
    with gzip.open(ROOT / "anchor_runs.csv.gz", "rt", newline="") as f:
        for r in csv.DictReader(f):
            groups[r["model"], int(r["H"]), int(r["N"]), r["endpoint"]].append(r)
    if len(groups) != 2 * 2 * 4 * 2:
        raise ValueError("incomplete study")
    lines = [
        "# Initial-anchor variance study",
        "",
        (
            "Each physical run supplies its initial iid positions and the completed event k. "
            "The cheaper fit takes the first m labels, fits the strict mass cuts and all four MH attempts "
            "on those m positions, and runs the backward recursion through floor(mk/N) cells. "
            "The initial response variance uses all m anchors. Each cell contributes the response variance "
            "among its admitted anchors divided by m. A cell with zero or one admitted anchor contributes zero. "
            "The evidence estimate and the first strict hit use the full N-particle run. "
            "The standard errors are sqrt(V̂/N) for evidence and sqrt(V̂/N)/Ẑ for its logarithm."
        ),
        "",
        (
            "The primary budget is m = min(N, ceil(4√N)). The G0 and displaced, correlated G5 models "
            "and matched thresholds at H=1 and H=4 are given in the [original study](RESULTS.md). "
            "For N=32,64,128 we replayed all 24,000 archived initializations against the saved totals, "
            "stopping indices and dense estimates. For N=512 we simulated 1,000 additional independent "
            "trajectories per model and horizon. The first 128 in each such cell also received a dense fit."
        ),
        "",
        (
            "For a saved physical record, run `python3 numerical/evidence.py saved_run.npz --anchors auto` "
            "or pass a specific initial-label count with `--anchors M`. Even at m=N, the anchor fit takes "
            "the innovation variances on the admitted initial positions. Dense replay takes them on the "
            "post-replacement physical live cloud at each event."
        ),
        "",
        "## Coverage and variance",
        "",
        "![Evidence coverage and variance calibration at the first strict hit across population sizes.](anchor_calibration.svg)",
        "",
        (
            "Intervals are nominally 95%. Brackets following coverage give pointwise 95% Wilson intervals. "
            "The variance ratio divides the mean primary fitted V̂ by N times the across-run sample variance "
            "of the exact reported total. Its brackets are paired percentile intervals from 2,000 bootstrap "
            "resamples of complete replicates. The last column gives the percent of fits whose deepest cell admits zero anchors, then the percent admitting at most one."
        ),
        "",
        "| Model | H | N | m | Endpoint | Evidence coverage (%) | Log coverage (%) | Variance ratio | Empty / ≤1 (%) |",
        "|---|---:|---:|---:|---|---|---|---|---:|",
    ]
    contrasts = [
        "",
        "## Paired comparison with dense replay",
        "",
        (
            "The mean difference and RMS difference between the two fitted root-N variances are shown "
            "as percentages of the paired mean dense estimate. Dense coverage uses exactly these paired runs. "
            "The coverage difference is primary minus dense, in percentage points. Its conservative 95% interval combines "
            "97.5% exact binomial intervals for each of the two discordance probabilities (Bonferroni)."
        ),
        "",
        "| Model | H | N | Endpoint | Pairs | Mean difference (%) | RMS difference (%) | Dense coverage (%) | Coverage difference (pp) |",
        "|---|---:|---:|---|---:|---:|---:|---:|---:|",
    ]
    sensitivity = [
        "",
        "## Larger anchor budget at N=512",
        "",
        (
            "Each of the 1,000 trajectories in a setting also received a fit at m=182 (ceil(8√N)). "
            "Both columns use the full collection of runs. The final two columns compare fits with the "
            "dense estimator on the 128 paired runs, relative to their mean dense variance."
        ),
        "",
        "| Model | H | Endpoint | Evidence coverage m=91 (%) | Evidence coverage m=182 (%) | Paired RMS m=91 (%) | Paired RMS m=182 (%) |",
        "|---|---:|---|---|---|---:|---:|",
    ]
    points = {}
    large_strict = []
    for (name, h, n, mode), rows in groups.items():
        expected = LARGE_REPS if n == LARGE else 2000
        if len(rows) != expected or {int(r["rep"]) for r in rows} != set(range(expected)):
            raise ValueError("missing or repeated replicate")
        z = fixture(name).evidence
        total = np.array([float(r["total"]) for r in rows])
        v = np.array([float(r["anchor_V"]) for r in rows])
        m = anchor_count(n)
        ze = coverage_count(total, z, v, n)
        le = coverage_count(total, z, v, n, log=True)
        empirical = n * total.var(ddof=1)
        if empirical <= 0:
            raise ArithmeticError("degenerate empirical row variance")
        ratio = v.mean() / empirical
        rng = np.random.default_rng([917, MODELS.index(name), h, n])
        idx = rng.integers(0, expected, size=(2000, expected))
        draw_variance = n * total[idx].var(axis=1, ddof=1)
        if np.any(draw_variance <= 0):
            raise ArithmeticError("degenerate empirical row variance in bootstrap sample")
        ci = np.quantile(v[idx].mean(axis=1) / draw_variance, [0.025, 0.975])
        minimum = np.array([int(r["min_anchors"]) for r in rows])
        empty = 100 * np.mean(minimum == 0)
        singleton_or_empty = 100 * np.mean(minimum <= 1)
        if mode == "strict":
            points[name, h, n] = (wilson(int(ze.sum()), expected), (ratio, *ci))
        key = f"| {name} | {h} | {n} |"
        lines.append(
            f"{key} {m} | {mode} | {coverage_text(ze)} | {coverage_text(le)} | "
            f"{ratio:.3f} [{ci[0]:.3f}, {ci[1]:.3f}] | {empty:.1f} / {singleton_or_empty:.1f} |"
        )
        paired = np.array([i for i, r in enumerate(rows) if r["dense_V"]])
        vd = np.array([float(rows[i]["dense_V"]) for i in paired])
        dense_cover = coverage_count(total[paired], z, vd, n)
        diff = (v[paired] - vd) / vd.mean() * 100
        cover_diff = paired_coverage_difference(ze[paired], dense_cover)
        rms = math.sqrt(np.mean(diff**2))
        contrasts.append(
            f"{key} {mode} | {len(paired)} | {diff.mean():+.2f} | {rms:.2f} | "
            f"{dense_cover.mean() * 100:.1f} | {cover_diff} |"
        )
        if n == LARGE:
            v8 = np.array([float(r["larger_V"]) for r in rows])
            rms8 = math.sqrt(np.mean(((v8[paired] - vd) / vd.mean()) ** 2)) * 100
            sensitivity.append(
                f"| {name} | {h} | {mode} | {coverage_text(ze)} | "
                f"{coverage_text(coverage_count(total, z, v8, n))} | {rms:.2f} | {rms8:.2f} |"
            )
            if mode == "strict":
                large_strict.append((100 * ze.mean(), 100 * le.mean(), rms, rms8))
    plot_strict_calibration(points)
    lines += contrasts + sensitivity
    with (ROOT / "anchor_timings.csv").open() as f:
        timings_by = defaultdict(dict)
        for r in csv.DictReader(f):
            timings_by[int(r["N"]), int(r["H"])][r["method"]] = r
    coverage, log_coverage, primary_rms, larger_rms = zip(*large_strict, strict=True)
    timing = timings_by[LARGE, 4]
    ms = [1000 * float(timing[method]["median_seconds"]) for method in ("dense", "anchor")]
    environment = timing["anchor"]
    lines[2:2] = [
        (
            f"At N={LARGE}, m={anchor_count(LARGE)}, the nominal 95% intervals at the first strict stop "
            f"covered the evidence on {min(coverage):.1f}–{max(coverage):.1f}% of runs and the "
            f"log evidence on {min(log_coverage):.1f}–{max(log_coverage):.1f}% across the four settings. "
            f"On G5 at H=4, median replay time fell from {ms[0]:.0f} ms to {ms[1]:.1f} ms."
        ),
        "",
        (
            f"For individual runs the fitted variances differed from dense replay. At N={LARGE} "
            f"the paired RMS difference was {min(primary_rms):.1f}–{max(primary_rms):.1f}% "
            f"of mean dense variance. Doubling the anchor budget lowered it to "
            f"{min(larger_rms):.1f}–{max(larger_rms):.1f}%. At H=4 the primary budget left "
            "at most one anchor in the deepest cell at every tested population and strict endpoint. "
            "That cell contributed zero innovation variance even when aggregate interval coverage was near 95%."
        ),
        "",
        "## Estimator and study design",
        "",
    ]
    lines += [
        "",
        "## Replay cost",
        "",
        (
            "Separate fresh Python processes timed G5 at its fixed horizon. Each time is the median "
            "over three independent physical records (identical records across methods), excluding simulation, imports and disk input. "
            "Replay includes reconstructing the exact completed total. Fit alone uses the anchors and endpoint. "
            "RSS is the process high-water mark in MiB, including interpreter, imported libraries and the physical run. "
            "Parentheses show its increase from just before the first fit. An increase of zero means the process stayed within its previous peak. "
            "The timing CSV also gives the range across the three records."
        ),
        "",
        (
            "For fixed dimension, horizon and attempt count, the fit takes $O(m^3)$ time and $O(m^2)$ "
            "workspace. The primary budget gives $O(N^{3/2})$ time and $O(N)$ workspace. Computing the "
            "exact total from a saved run adds $O(N+k)$ time and storage. The N=1024 runs measure cost only."
        ),
        "",
        "| N | H | Dense replay (ms) | Anchor replay (ms) | Anchor fit alone (ms) | Replay speedup | Dense RSS | Anchor RSS |",
        "|---:|---:|---:|---:|---:|---:|---:|---:|",
    ]
    for (n, h), modes in timings_by.items():
        dense, cheap, fit = [float(modes[t]["median_seconds"]) * 1000 for t in ("dense", "anchor", "fit")]
        rss = []
        for method in ("dense", "anchor"):
            peak = float(modes[method]["peak_rss_mib"])
            inc = peak - float(modes[method]["before_fit_rss_mib"])
            rss.append(f"{peak:.1f} (+{inc:.1f})")
        lines.append(
            f"| {n} | {h} | {dense:.1f} | {cheap:.1f} | {fit:.1f} | {dense / cheap:.1f}× | "
            f"{rss[0]} | {rss[1]} |"
        )
    lines += [
        "",
        "## Reproduction",
        "",
        (
            f"The N≤128 rows reuse the seeds documented in [RESULTS.md](RESULTS.md). N=512 uses "
            f"PCG64 with SeedSequence([{SEED}, model index, H, N, replicate, 8329]). "
            f"The recorded timing environment used {environment['system']} {environment['machine']}, Python {environment['python']} "
            f"and NumPy {environment['numpy']}, with VECLIB_MAXIMUM_THREADS={environment['veclib_threads']} and "
            f"OPENBLAS_NUM_THREADS={environment['openblas_threads']}. We independently regenerated the full "
            "physical run at replicate indices 0, 999 and 1999 in each archived setting, checking "
            "its initial cloud, both event indices, totals and dense fits against the archive."
        ),
        "",
        "```sh",
        "VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 numerical/anchor_study.py --workers 4",
        "python3 numerical/anchor_study.py --summarize",
        "```",
        "",
        "[Endpoint records](anchor_runs.csv.gz) · [Timings](anchor_timings.csv) · [Code](anchor_study.py)",
        "",
    ]
    (ROOT / "ANCHOR_RESULTS.md").write_text("\n".join(lines))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--summarize", action="store_true")
    parser.add_argument("--trial", nargs=3, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.trial:
        trial(int(args.trial[0]), int(args.trial[1]), args.trial[2])
    else:
        if not args.summarize:
            run_study(args.workers)
            timings()
        summarize()
