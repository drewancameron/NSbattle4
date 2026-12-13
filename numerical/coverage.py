"""Reproduce the matched Gaussian fixed-horizon and first-hit coverage study."""

import argparse
import csv
import gzip
import io
import math
import platform
from collections import defaultdict
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np
import scipy
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import ndtr, ndtri


ROOT = Path(__file__).resolve().parent
MODELS = ("G0", "G5")
HORIZONS = (1, 4)
SIZES = (32, 64, 128)
ATTEMPTS = 4
REPLICATES = 2000
SEED = 20261213
CRITICAL = float(ndtri(0.975))
COLUMNS = ("model", "horizon", "N", "rep", "mode", "k", "total", "variance",
           "initial_variance", "innovation_variance", "min_anchors")


def disk_probability(mean, covariance, radius):
    """Probability that a bivariate normal lies in a disk centred at zero."""
    sd_x = math.sqrt(covariance[0, 0])
    slope = covariance[1, 0] / covariance[0, 0]
    sd_y = math.sqrt(covariance[1, 1] - slope * covariance[0, 1])

    def integrand(angle):
        x = radius * math.sin(angle)
        bound = radius * math.cos(angle)
        cond_mean = mean[1] + slope * (x - mean[0])
        p_y = ndtr((bound - cond_mean) / sd_y) - ndtr((-bound - cond_mean) / sd_y)
        p_x = math.exp(-0.5 * ((x - mean[0]) / sd_x)**2) / (sd_x * math.sqrt(2 * math.pi))
        return p_x * p_y * bound

    return quad(integrand, -math.pi/2, math.pi/2, epsabs=2e-13, epsrel=2e-13)[0]


def crossing_reference(name, model, horizon):
    """Peak-one evidence, threshold crossing at H, and boundary likelihood."""
    mass = math.exp(-horizon)
    transform = np.linalg.inv(np.linalg.cholesky(model.likelihood_cov))
    mean = transform @ (model.prior_mean - model.likelihood_mean)
    cov = transform @ model.prior_cov @ transform.T
    # In these coordinates L(y) = exp(-||y||²/2).
    identity = np.eye(2)
    evidence = math.exp(-0.5 * mean @ np.linalg.solve(cov + identity, mean))
    evidence /= math.sqrt(np.linalg.det(cov + identity))
    if not math.isclose(model.evidence, evidence, rel_tol=5e-14):
        raise ValueError("Gaussian evidence formulas disagree")

    radius_upper = 1.0
    while disk_probability(mean, cov, radius_upper) < mass:
        radius_upper *= 2
    radius = brentq(lambda u: disk_probability(mean, cov, u) - mass, 0, radius_upper)
    posterior_cov = np.linalg.inv(np.linalg.inv(cov) + identity)
    posterior_mean = np.linalg.solve(identity + cov, mean)
    remainder_fraction = disk_probability(posterior_mean, posterior_cov, radius)
    delta = remainder_fraction / (1 - remainder_fraction)
    if name == "G0":
        exact_delta = (2 * mass - mass**2) / (1 - mass)**2
        if not math.isclose(exact_delta, delta, rel_tol=5e-12):
            raise ValueError("G0 analytic and quadrature crossings disagree")
        delta = exact_delta
    return evidence, delta, math.exp(-radius**2 / 2)


def reference(name, model, horizon):
    evidence, delta, _ = crossing_reference(name, model, horizon)
    return evidence, delta


def batch(job):
    from evidence import evaluate, fixture, simulate

    name, horizon, size, delta, first, last = job
    model = fixture(name)
    output = []
    for replicate in range(first, last):
        seed = np.random.SeedSequence([SEED, MODELS.index(name), horizon, size, replicate])
        rng = np.random.Generator(np.random.PCG64(seed))
        fixed_k = size * horizon
        run = simulate(model, size, ATTEMPTS, rng, fixed_k=fixed_k, delta=delta)
        saved = {}
        for mode, k in (("fixed", fixed_k), ("strict", run.stop_index)):
            if k not in saved:
                saved[k] = evaluate(model, run, ATTEMPTS, k)
            est = saved[k]
            if not (0 < est.total <= 1 + 1e-14 and math.isfinite(est.variance)
                    and est.variance >= 0 and 0 <= est.min_anchors <= size):
                raise ArithmeticError(f"Invalid estimate in {name} H={horizon} N={size} rep={replicate}")
            output.append((name, horizon, size, replicate, mode, k, est.total, est.variance,
                           est.initial_variance, est.innovation_variance, est.min_anchors))
    return output


def study(references, replicates, workers, output):
    jobs = [(name, horizon, size, references[name, horizon][1], first, min(first + 8, replicates))
            for name in MODELS for horizon in HORIZONS for size in SIZES
            for first in range(0, replicates, 8)]
    # Scheduling changes do not affect replicate seeds, CSV ordering or gzip timestamps.
    temporary = output.with_name(output.name + ".partial")
    with (ProcessPoolExecutor(max_workers=workers) as pool, temporary.open("wb") as binary,
          gzip.GzipFile(filename="", mode="wb", fileobj=binary, mtime=0) as compressed,
          io.TextIOWrapper(compressed, encoding="utf-8", newline="") as handle):
        writer = csv.writer(handle)
        writer.writerow(COLUMNS)
        for job, rows in zip(jobs, pool.map(batch, jobs), strict=True):
            writer.writerows(rows)
            if job[-1] == replicates:
                print(f"{job[0]} H={job[1]} N={job[2]} completed {replicates} paired rows", flush=True)
    temporary.replace(output)


def wilson(count, n):
    p = count / n
    z2 = CRITICAL**2
    denom = 1 + z2 / n
    mid = (p + z2 / (2*n)) / denom
    err = CRITICAL * math.sqrt(p*(1-p)/n + z2/(4*n*n)) / denom
    return 100 * p, 100 * (mid - err), 100 * (mid + err)


def format_interval(values, digits):
    point, low, high = values
    if not math.isfinite(point):
        return "undefined"
    if not math.isfinite(low) or not math.isfinite(high):
        return f"{point:.{digits}f} [unavailable]"
    return f"{point:.{digits}f} [{low:.{digits}f}, {high:.{digits}f}]"


def plot_results(points, replicates, path):
    import matplotlib
    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    plt.rcParams.update({"font.size": 10.5, "svg.fonttype": "none", "svg.hashsalt": "nsbattle4"})
    fig, axes = plt.subplots(3, 4, figsize=(12.2, 7.4), sharex=True, sharey="row")
    fig.subplots_adjust(left=0.11, right=0.985, bottom=0.145, top=0.79, hspace=0.29, wspace=0.16)
    fig.suptitle("Single-run variance and 95% interval coverage", x=0.11, y=0.98,
                 ha="left", fontsize=19, fontweight="bold")
    fig.text(0.11, 0.908, f"{replicates:,} independent runs per cell. Fixed and strict endpoints "
             "are paired within each run.", color="#374151")
    labels = ("Evidence\ncoverage (%)", "Log-evidence\ncoverage (%)", "Mean fitted /\nrow variance")
    for col, (name, horizon) in enumerate((m, h) for m in MODELS for h in HORIZONS):
        axes[0, col].set_title(f"{name}    H = {horizon}", fontsize=12.5, pad=10)
        for row, label in enumerate(labels):
            ax = axes[row, col]
            ax.axhline(95 if row < 2 else 1, ls=(0, (3, 3)), lw=1.15, color="#626B76")
            for mode, color, marker, offset in (("fixed", "#25649B", "o", -0.085),
                                                 ("strict", "#A34222", "D", 0.085)):
                vals = np.array([points[name, horizon, size, mode][row] for size in SIZES])
                ax.errorbar(np.arange(len(SIZES)) + offset, vals[:, 0],
                            yerr=[vals[:, 0] - vals[:, 1], vals[:, 2] - vals[:, 0]],
                            fmt=marker, color=color, mfc="white" if mode == "fixed" else color,
                            markersize=5, lw=1.2, capsize=2.6,
                            label="Fixed horizon" if mode == "fixed" else "First strict hit")
            ax.spines[["top", "right"]].set_visible(False)
            ax.spines[["bottom", "left"]].set_color("#C2C9CF")
            ax.tick_params(length=3, color="#A0A9B1")
            ax.grid(axis="y", linewidth=0.5, color="#E6E9ED")
            ax.set_axisbelow(True)
            if not col:
                ax.set_ylabel(label, fontsize=11)
            ax.set_xlim(-0.45, len(SIZES) - 0.55)
            ax.set_xticks(np.arange(len(SIZES)), [str(size) for size in SIZES])
    handles, legend_labels = axes[0, 0].get_legend_handles_labels()
    fig.legend(handles, legend_labels, ncol=2, frameon=False, loc="upper left",
               bbox_to_anchor=(0.103, 0.891), borderpad=0, handletextpad=0.3)
    fig.text(0.55, 0.076, "Live population N", ha="center", fontsize=12)
    fig.text(0.11, 0.023, "Bars show pointwise 95% Wilson intervals for coverage and paired "
             "bootstrap intervals for the variance ratio.", color="#374151")
    fig.savefig(path, metadata={"Date": None, "Title": "Single-run variance and interval coverage"})
    plt.close(fig)


def summarize(output, references, report):
    groups = defaultdict(list)
    with gzip.open(output, "rt", newline="") as handle:
        for row in csv.DictReader(handle):
            key = (row["model"], int(row["horizon"]), int(row["N"]), row["mode"])
            groups[key].append(row)

    counts = {len(group) for group in groups.values()}
    if len(counts) != 1 or len(groups) != len(MODELS)*len(HORIZONS)*len(SIZES)*2:
        raise ValueError("Incomplete study")
    reps = counts.pop()
    for rows in groups.values():
        if {int(row["rep"]) for row in rows} != set(range(reps)):
            raise ValueError("Duplicate or missing replicate numbers")

    lines = ["# Within-run evidence interval coverage", "",
             f"{len(groups)*reps//2:,} independent physical sampler runs produced {reps:,} paired "
             "fixed and strict-stop observations per model, horizon and population size. "
             "Each interval uses the variance fitted from its own recorded prefix. "
             "The same trajectory supplies the two endpoints in each pair.", "",
             "## Gaussian references", "",
             "Both likelihoods have peak one. G0 has identity prior and likelihood covariances "
             "and coincident centres. G5 uses a centred prior with covariance diag(1, 4), a "
             "likelihood centred at (1, 0) with covariance [[2, 1], [1, 2]], and the same "
             "Gaussian random-walk proposal covariance I/8 as G0. Every replacement uses four attempts.", "",
             "| Model | H | Exact Gaussian Z | Matched δ |", "|---|---:|---:|---:|"]
    for (name, horizon), (z, delta) in references.items():
        lines.append(f"| {name} | {horizon} | {z:.12g} | {delta:.12g} |")
    lines += ["", "At prior mass a = exp(−H), the matched δ is R(H)/(Z−R(H)). "
              "The G0 remainder fraction R(H)/Z equals 2a−a². For G5, whitening by the likelihood "
              "covariance turns the cut into a disk. The code inverts its bivariate Gaussian prior "
              "probability and evaluates its posterior probability R(H)/Z by one-dimensional "
              "quadrature. This computation also checks the analytic G0 crossing. The fitted "
              "variance uses recorded initial anchors and each realized live cloud. The threshold "
              "is fixed before sampling. Equality continues the run, and a hit may occur beyond H.", "",
              "## Results", "",
              "![Fixed and stopped evidence and log-evidence coverage and variance calibration by fixture, horizon and live population.](coverage.svg)", "",
              "V̂ is the mean fitted root-N variance. Vrows is N times the across-run sample variance "
              "of the completed total (divisor replicates−1). The ratio interval uses 2,000 percentile "
              "bootstrap resamples of independent runs within each cell, retaining the fit and total "
              "together. A bootstrap interval is unavailable if any resample has zero empirical variance. "
              "Coverage is in percent, with pointwise 95% Wilson intervals. The nominal "
              "intervals are centred at the reported estimate on the evidence or log-evidence scale, "
              "with standard errors sqrt(V̂run/N) and sqrt(V̂run/N)/Ẑ. Each replicate receives equal weight.", "",
              "| Model | H | N | Endpoint | Mean k/N | Evidence coverage [95%] | Log coverage [95%] |",
              "|---|---:|---:|---|---:|---:|---:|"]
    variance_lines = ["", "## Variance and fitted anchors", "",
                      "| Model | H | N | Endpoint | Mean V̂ | Vrows | V̂/Vrows [95%] | Mean min. anchors | Zero anchors (%) |",
                      "|---|---:|---:|---|---:|---:|---:|---:|---:|"]
    points = {}
    for (name, horizon, size, mode), rows in groups.items():
        z = references[name, horizon][0]
        total = np.array([float(r["total"]) for r in rows])
        fitted = np.array([float(r["variance"]) for r in rows])
        event = np.array([int(r["k"]) for r in rows])
        anchors = np.array([int(r["min_anchors"]) for r in rows])
        se = np.sqrt(fitted / size)
        cov_z = int(np.count_nonzero(abs(total-z) <= CRITICAL*se))
        cov_log = int(np.count_nonzero(abs(np.log(total)-math.log(z)) <= CRITICAL*se/total))
        var_emp = size * np.var(total, ddof=1)
        ratio = float(np.mean(fitted) / var_emp) if var_emp > 0 else math.nan
        rng = np.random.default_rng([SEED, 999, MODELS.index(name), horizon, size])
        draw = rng.integers(0, reps, size=(2000, reps))
        empirical_draw = size * total[draw].var(axis=1, ddof=1)
        if np.all(empirical_draw > 0):
            ratios = fitted[draw].mean(axis=1) / empirical_draw
            lo, hi = np.quantile(ratios, [0.025, 0.975])
        else:
            # A resample of one distinct total has an undefined variance ratio.
            lo = hi = math.nan
        z_interval, log_interval = wilson(cov_z, reps), wilson(cov_log, reps)
        ratio_interval = (ratio, lo, hi)
        points[name, horizon, size, mode] = (z_interval, log_interval, ratio_interval)
        lines.append(f"| {name} | {horizon} | {size} | {mode} | {event.mean()/size:.3f} | "
                     f"{format_interval(z_interval, 1)} | {format_interval(log_interval, 1)} |")
        variance_lines.append(f"| {name} | {horizon} | {size} | {mode} | {fitted.mean():.5f} | "
                              f"{var_emp:.5f} | {format_interval(ratio_interval, 2)} | "
                              f"{anchors.mean():.2f} | {100*np.mean(anchors == 0):.1f} |")
    strict = [value for key, value in points.items() if key[3] == "strict"]
    evidence_range = [v[0][0] for v in strict]
    log_range = [v[1][0] for v in strict]
    g5_ratio = points["G5", 1, max(SIZES), "strict"][2]
    summary = (f"Across the {len(strict)} strict-stop settings, the nominal 95% evidence "
               f"intervals covered in {min(evidence_range):.1f}–{max(evidence_range):.1f}% "
               f"of runs and the log-evidence intervals covered in "
               f"{min(log_range):.1f}–{max(log_range):.1f}%. For displaced G5 at H=1 "
               f"and N={max(SIZES)}, the mean fitted variance divided by the across-run "
               f"variance on the same scale was {format_interval(g5_ratio, 2)}.")
    offset = lines.index("## Results") + 2
    lines[offset:offset] = [summary, ""]
    lines.extend(variance_lines)
    plot_results(points, reps, report.parent / "coverage.svg")

    lines += ["", "The anchor count is the minimum over fitted cells j=0,…,k−1. The cell at j=0 "
              "admits all initial anchors. At j>0 the empirical fraction of initial potentials at or below "
              "an anchor must be strictly less than exp(−j/N). Once N exp(−j/N) ≤ 1, every fitted "
              "move has weight zero. The physical sampler continues to use its survivor and Gaussian "
              "proposals throughout.", "",
              "## Reproduction", "",
              f"The master seed is {SEED}. Each PCG64 stream uses a NumPy SeedSequence with "
              "entropy [master seed, model index (G0=0, G5=1), integer H, N, zero-based replicate]. "
              "The compressed CSV retains one row per endpoint, including variance components, event and "
              "minimum anchor count. The auxiliary C1 estimator uses a different sampling scheme. "
              "All coverage figures here concern the within-run estimator.", "",
              f"Recorded analysis environment used Python {platform.python_version()}, "
              f"NumPy {np.__version__} and SciPy {scipy.__version__}. "
              f"At 95% coverage, {reps} independent runs give a Monte Carlo standard error of "
              f"{100*math.sqrt(.95*.05/reps):.2f} percentage points per endpoint.", "",
              "```sh", f"python3 numerical/coverage.py --replicates {reps} --workers 4",
              "python3 numerical/coverage.py --summarize", "```", ""]
    report.write_text("\n".join(lines))


def main():
    from evidence import fixture

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replicates", type=int, default=REPLICATES)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--output", type=Path, default=ROOT / "coverage_runs.csv.gz")
    parser.add_argument("--report", type=Path, default=ROOT / "RESULTS.md")
    parser.add_argument("--summarize", action="store_true", help="Regenerate the report from existing CSV")
    args = parser.parse_args()
    if args.workers <= 0 or args.replicates < 2:
        parser.error("workers must be positive and at least two replicates are required")
    refs = {(name, h): reference(name, fixture(name), h) for name in MODELS for h in HORIZONS}
    if not args.summarize:
        study(refs, args.replicates, args.workers, args.output)
    summarize(args.output, refs, args.report)


if __name__ == "__main__":
    main()
