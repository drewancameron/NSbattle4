"""Reproduce the matched joint stopping-time and posterior calibration.

Every archive row identifies one seed by (model, H, N, rep). K is the first
strict event, boundary is the likelihood at prior mass exp(-H). observed_t,
observed_e and predicted_t, predicted_e are the two root-N pairs. At each
endpoint error_* is estimate minus exact posterior mean, and var_* and
cov_sin_cos are entries of the estimated covariance of those unscaled errors.

Summary columns *_pct, *_lo and *_hi are coverage and pointwise Wilson 95%
limits in percent. The sin_minus_cos contrast uses the full 2 by 2 matrix.
Each *_var_ratio is mean fitted variance divided by the observed error sample
variance (ddof=1). diff_tt, diff_te, diff_ee give observed minus predicted
sample covariances. Their *_lo and *_hi fields are pointwise percentile
limits from bootstrap_draws paired resamples within each setting. *_bias and
*_mse are the mean and mean square of the unscaled errors. *_mse_ratio
divides the mean fitted variance by MSE. *_var_ratio_lo and *_var_ratio_hi
use the same bootstrap indices as the covariance differences. Constant-error
resamples have undefined ratios and are omitted for that contrast only.
*_var_ratio_draws counts retained ratios. Bounds are blank for fewer than two.
"""

import argparse
import csv
import gzip
import io
import math
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

if __package__:
    from .coverage import ATTEMPTS, CRITICAL, MODELS, SEED, crossing_reference, wilson
    from .evidence import anchor_count, fixture, simulate
    from .posterior import evaluate_posterior
else:
    from coverage import ATTEMPTS, CRITICAL, MODELS, SEED, crossing_reference, wilson
    from evidence import anchor_count, fixture, simulate
    from posterior import evaluate_posterior


DIRECTION = np.array([1.0, 0.3])


def marks(sites):
    phase = sites @ DIRECTION
    return np.column_stack([np.sin(phase), np.cos(phase)])


def posterior_truth(model):
    prior = np.linalg.inv(model.prior_cov)
    likelihood = np.linalg.inv(model.likelihood_cov)
    cov = np.linalg.inv(prior + likelihood)
    mean = cov @ (prior @ model.prior_mean + likelihood @ model.likelihood_mean)
    phase = DIRECTION @ mean
    return math.exp(-0.5 * DIRECTION @ cov @ DIRECTION) * np.array([math.sin(phase), math.cos(phase)])


def batch(job):
    name, h, n, start, end, delta, boundary = job
    model = fixture(name)
    theta = posterior_truth(model)
    mass = math.exp(-h)
    centre = model.evidence * delta / ((1 + delta) * mass)
    c = (1 + delta) * mass * boundary
    scale = math.sqrt(n)
    rows = []
    for rep in range(start, end):
        seed = np.random.SeedSequence([SEED, MODELS.index(name), h, n, rep])
        run = simulate(model, n, ATTEMPTS, np.random.Generator(np.random.PCG64(seed)), fixed_k=n*h, delta=delta)
        fixed = evaluate_posterior(run, h*n, marks)
        strict = fixed if run.stop_index == h*n else evaluate_posterior(run, run.stop_index, marks)
        e = scale * (fixed.evidence - model.evidence)
        v = scale * (fixed.live_likelihood - centre)
        observed = [scale * (run.stop_index / n - h), scale * (strict.evidence - model.evidence)]
        predicted = [((1 + delta) * mass * v - delta * e) / c, e]
        row = [name, h, n, rep, anchor_count(n), run.stop_index, delta, boundary,
               *observed, *predicted]
        for fit in (fixed, strict):
            cov = fit.covariance
            row.extend([*(fit.means - theta), cov[0, 0], cov[0, 1], cov[1, 1]])
        rows.append(row)
    return rows


ENDPOINTS = ("fixed", "strict")
CONTRASTS = {"sin": [1, 0], "cos": [0, 1], "sin_minus_cos": [1, -1]}
RUN_FIELDS = ["model", "H", "N", "rep", "anchors", "K", "delta", "boundary",
              "observed_t", "observed_e", "predicted_t", "predicted_e"]
RUN_FIELDS += [f"{endpoint}_{stat}" for endpoint in ENDPOINTS for stat in
               ("error_sin", "error_cos", "var_sin", "cov_sin_cos", "var_cos")]
SETTINGS = [(name, h, n) for name in MODELS for h in (1, 4) for n in (32, 128, 512)]


def study(replicates, workers, runs):
    refs = {(name, h): crossing_reference(name, fixture(name), h)[1:]
            for name in MODELS for h in (1, 4)}
    partial = runs.with_name(runs.name + ".partial")
    with (ProcessPoolExecutor(max_workers=workers) as pool, partial.open("wb") as binary,
          gzip.GzipFile(filename="", mode="wb", fileobj=binary, mtime=0) as compressed,
          io.TextIOWrapper(compressed, encoding="utf-8", newline="") as stream):
        writer = csv.writer(stream)
        writer.writerow(RUN_FIELDS)
        for name, h, n in SETTINGS:
            jobs = [(name, h, n, start, min(start + 12, replicates), *refs[name, h])
                    for start in range(0, replicates, 12)]
            for rows in pool.map(batch, jobs):
                writer.writerows(rows)
            stream.flush()
            print(name, h, n, replicates, flush=True)
    partial.replace(runs)


def covariance_entries(sample):
    """Unbiased tt, te, ee sample covariance entries on the penultimate axis."""
    centered = sample - sample.mean(axis=-2, keepdims=True)
    t, e = centered[..., 0], centered[..., 1]
    return np.stack([(t*t).sum(axis=-1), (t*e).sum(axis=-1), (e*e).sum(axis=-1)],
                    axis=-1) / (sample.shape[-2] - 1)


def paired_intervals(realized, predicted, contrasts, setting, draws):
    """Row bootstrap for Cov(realized) − Cov(predicted), preserving each pair."""
    model, h, n = setting
    seed = np.random.SeedSequence([SEED, MODELS.index(model), h, n, 0, 1])
    rng = np.random.Generator(np.random.PCG64(seed))
    diffs = []
    samples = {prefix: [] for prefix in contrasts}
    for offset in range(0, draws, 100):
        indices = rng.integers(len(realized), size=(min(100, draws-offset), len(realized)))
        diffs.append(covariance_entries(realized[indices]) - covariance_entries(predicted[indices]))
        for prefix, (error, variance) in contrasts.items():
            residuals = error[indices]
            # A constant non-binary float can give a tiny positive variance by roundoff.
            empirical = residuals.var(axis=1, ddof=1)
            keep = (np.ptp(residuals, axis=1) > 0) & (empirical > 0)
            samples[prefix].append(variance[indices].mean(axis=1)[keep] / empirical[keep])
    return (np.quantile(np.concatenate(diffs), [0.025, 0.975], axis=0),
            {prefix: np.concatenate(values) for prefix, values in samples.items()})


def summarize(rows, setting, draws):
    """Use unscaled posterior errors, including the fitted off-diagonal term."""
    data = np.array([[float(row[key]) for key in RUN_FIELDS[8:]] for row in rows])
    if len(data) < 2 or not np.isfinite(data).all():
        raise ValueError(f"invalid paired sample for {setting}")
    realized, predicted = data[:, :2], data[:, 2:4]
    rms = np.sqrt(np.mean((realized - predicted)**2, axis=0))
    m_obs = np.cov(realized, rowvar=False)[np.triu_indices(2)]
    m_pred = np.cov(predicted, rowvar=False)[np.triu_indices(2)]
    result = dict(zip(("model", "H", "N"), setting))
    result.update(replicates=len(data), rms_time=rms[0], rms_evidence=rms[1])
    entries = ("tt", "te", "ee")
    for prefix, values in (("observed", m_obs), ("predicted", m_pred)):
        for entry, value in zip(entries, values):
            result[f"{prefix}_{entry}"] = value

    coverage, ratios, contrasts = {}, {}, {}
    for idx, endpoint in enumerate(ENDPOINTS):
        start = 4 + idx*5
        errors, estimates = data[:, start:start+2], data[:, start+2:start+5]
        for mark, (a, b) in CONTRASTS.items():
            prefix = f"{endpoint}_{mark}"
            error = errors @ [a, b]
            variance = estimates @ [a*a, 2*a*b, b*b]
            if (variance <= 0).any():
                raise ArithmeticError(f"degenerate fitted {prefix} in {setting}")
            covered = np.abs(error) <= CRITICAL * np.sqrt(variance)
            coverage[prefix] = wilson(int(covered.sum()), len(data))
            empirical = error.var(ddof=1)
            if np.ptp(error) == 0 or empirical <= 0:
                raise ArithmeticError(f"zero empirical variance for {prefix} in {setting}")
            ratios[prefix] = variance.mean() / empirical
            contrasts[prefix] = (error, variance)

    # Preserve all original columns and their order before appending diagnostics.
    for names in (("sin", "cos"), ("sin_minus_cos",)):
        for endpoint in ENDPOINTS:
            for mark in names:
                prefix = f"{endpoint}_{mark}"
                for stat, value in zip(("pct", "lo", "hi"), coverage[prefix]):
                    result[f"{prefix}_{stat}"] = value
    for prefix, value in ratios.items():
        result[f"{prefix}_var_ratio"] = value
    result["bootstrap_draws"] = draws
    (lower, upper), samples = paired_intervals(realized, predicted, contrasts, setting, draws)
    for entry, diff, lo, hi in zip(entries, m_obs-m_pred, lower, upper):
        result[f"diff_{entry}"] = diff
        result[f"diff_{entry}_lo"] = lo
        result[f"diff_{entry}_hi"] = hi
    for prefix, (error, variance) in contrasts.items():
        mse = np.mean(error**2)
        values = samples[prefix]
        lo, hi = np.quantile(values, [0.025, 0.975]) if len(values) >= 2 else (None, None)
        result[f"{prefix}_bias"] = error.mean()
        result[f"{prefix}_mse"] = mse
        result[f"{prefix}_mse_ratio"] = variance.mean() / mse
        result[f"{prefix}_var_ratio_lo"] = lo
        result[f"{prefix}_var_ratio_hi"] = hi
        result[f"{prefix}_var_ratio_draws"] = len(values)
    return result


def summarize_archive(runs, output, draws):
    groups = {setting: [] for setting in SETTINGS}
    with gzip.open(runs, "rt", encoding="utf-8", newline="") as stream:
        reader = csv.DictReader(stream)
        if reader.fieldnames != RUN_FIELDS:
            raise ValueError("unexpected posterior run columns")
        for row in reader:
            setting = row["model"], int(row["H"]), int(row["N"])
            if int(row["rep"]) != len(groups[setting]):
                raise ValueError(f"missing or repeated replicate for {setting}")
            groups[setting].append(row)
    if len({len(rows) for rows in groups.values()}) != 1:
        raise ValueError("incomplete posterior study")
    summaries = [summarize(groups[key], key, draws) for key in SETTINGS]
    partial = output.with_name(output.name + ".partial")
    with partial.open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=list(summaries[0]))
        writer.writeheader()
        writer.writerows(summaries)
    partial.replace(output)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replicates", type=int, default=500)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--bootstrap", type=int, default=2000, help="paired resamples per cell")
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("posterior_calibration.csv"))
    parser.add_argument("--runs", type=Path, help="trajectory archive, defaults to posterior_runs.csv.gz")
    parser.add_argument("--summarize", action="store_true", help="reuse the trajectory archive")
    args = parser.parse_args()
    if args.replicates < 2 or args.workers < 1 or args.bootstrap < 2:
        parser.error("need at least two replicates, two bootstrap draws and one worker")
    stem = args.output.stem.removesuffix("_calibration")
    runs = args.runs or args.output.with_name(f"{stem}_runs.csv.gz")
    if runs.resolve() == args.output.resolve():
        parser.error("runs and output must have separate paths")
    if not args.summarize:
        study(args.replicates, args.workers, runs)
    summarize_archive(runs, args.output, args.bootstrap)


if __name__ == "__main__":
    main()
