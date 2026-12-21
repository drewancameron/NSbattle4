"""Paired validation on the seeds of posterior_study, plus three independent stresses.

From the project root run python3 -m numerical.genealogy_study.
"""

import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from time import process_time_ns

import numpy as np

from .coverage import MODELS, SEED, crossing_reference
from .evidence import fixture, simulate
from .genealogy import concentration, diagnostics, posterior_scores, threshold
from .posterior import evaluate_posterior
from .posterior_study import marks, posterior_truth, SETTINGS

HERE = Path(__file__).parent
CONTRASTS = np.array([[1, 0, 0], [0, 1, 0], [0, 0, 1], [0, 1, -1]])
SCENARIOS = ("base", "biased", "short", "depleted")


def biased_draw(n):
    """With probability .05 force a parent from the largest surviving family."""
    family = np.arange(n)
    count = np.ones(n, dtype=int)

    def draw(v, seed, rng, _potential):
        count[family[v]] -= 1
        if rng.random() < .05:
            labels = np.flatnonzero(family == count.argmax())
            seed = int(rng.choice(labels[labels != v]))
        family[v] = family[seed]
        count[family[v]] += 1
        return seed

    return draw


def endpoint(run, k, truth, first):
    def g3():
        t = process_time_ns()
        value, scores = posterior_scores(run, k, marks)
        cov = scores.T @ scores / len(scores)
        return value, scores, cov, process_time_ns() - t

    def anchors():
        t = process_time_ns()
        fit = evaluate_posterior(run, k, marks)
        jac = np.eye(3)
        jac[1:, 0] = -fit.means
        jac[1:] /= fit.evidence
        cov = jac @ fit.marked_covariance @ jac.T
        return np.r_[fit.evidence, fit.means], cov, process_time_ns() - t

    if first:
        value, scores, cov, ns = g3()
        ref, anchor, ans = anchors()
    else:
        ref, anchor, ans = anchors()
        value, scores, cov, ns = g3()
    np.testing.assert_allclose(value, ref, atol=2e-13, rtol=2e-13)
    share, effective, zero = concentration(scores @ CONTRASTS.T)
    return dict(k=k, error=ref-truth, g3=cov, anchor=anchor, g3_ns=ns, anchor_ns=ans,
                share=share, effective=effective, zero=zero, **diagnostics(run, k))


def batch(job):
    name, h, n, scenario, delta, level, start, end = job
    model = fixture(name)
    theta = np.r_[model.evidence, posterior_truth(model)]
    result = []
    for rep in range(start, end):
        seed = [SEED, MODELS.index(name), h, n, rep]
        if scenario != "base":
            seed.append(SCENARIOS.index(scenario))
        rng = np.random.Generator(np.random.PCG64(np.random.SeedSequence(seed)))
        run = simulate(model, n, 1 if scenario == "short" else 4, rng, fixed_k=n*h,
                       delta=delta, _stress_parent=biased_draw(n) if scenario == "biased" else None)
        fixed = endpoint(run, n*h, theta, rep % 2)
        strict = endpoint(run, run.stop_index, theta, (rep+1) % 2)
        row = dict(model=name, H=h, N=n, scenario=scenario, rep=rep, delta=delta, level=level)
        for key in fixed:
            row[key] = [fixed[key], strict[key]]
        j, ok, value, g2, scores = threshold(run, n, level, lambda x: np.exp(-model.potential(x)/2))
        row.update(hit=j, success=ok, hit_value=value, hit_g2=g2, hit_g3=scores.T @ scores/n)
        result.append(row)
    return result


def run_study(output, workers, reps, stresses):
    cases = [(*setting, "base", reps) for setting in SETTINGS]
    cases += [(name, 8 if stress == "depleted" else 4, 128, stress, stresses)
              for name in MODELS for stress in SCENARIOS[1:]]
    jobs = []
    for name, h, n, scenario, count in cases:
        model = fixture(name)
        delta = crossing_reference(name, model, h)[1]
        level = crossing_reference(name, model, .5)[2]
        jobs.extend((name, h, n, scenario, delta, level, i, min(count, i+10))
                    for i in range(0, count, 10))
    rows = []
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for job, group in zip(jobs, pool.map(batch, jobs)):
            if job[-2] == 0:
                print(*job[:4], flush=True)
            rows.extend(group)
    partial = output.with_suffix(".partial")
    with partial.open("wb") as f:
        np.savez_compressed(f, **{key: np.asarray([r[key] for r in rows]) for key in rows[0]})
    partial.replace(output)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=4)
    parser.add_argument("--reps", type=int, default=500)
    parser.add_argument("--stresses", type=int, default=250)
    parser.add_argument("--output", type=Path, default=HERE/"genealogy_runs.npz")
    args = parser.parse_args()
    if min(args.workers, args.reps, args.stresses) < 1:
        parser.error("expected positive counts")
    run_study(args.output, args.workers, args.reps, args.stresses)
