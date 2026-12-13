"""Posterior means and their covariance from the initial anchors of a recorded run."""

from dataclasses import dataclass
import math

import numpy as np

if __package__:
    from .evidence import _check_initial_likelihoods, _event_weight, _grid_responses, _natural, anchor_count
else:
    from evidence import _check_initial_likelihoods, _event_weight, _grid_responses, _natural, anchor_count


def _gram(values):
    centered = values - values.mean(axis=0)
    return centered.T @ centered / len(values)


@dataclass(frozen=True)
class PosteriorEstimate:
    evidence: float
    means: np.ndarray
    live_likelihood: float
    # Root-N covariance of the completed (L, Lf) totals, then the unscaled
    # covariance estimate of the reported means after the ratio Jacobian.
    marked_covariance: np.ndarray
    covariance: np.ndarray


def evaluate_posterior(run, k, observables, *, anchors=None):
    """Evaluate a fixed family supplied as a function from site rows to mark columns."""
    n = len(run.initial)
    k = _natural(k, 0, "event")
    if k > len(run.victims):
        raise ValueError("prefix extends past the recorded run")
    m = anchor_count(n) if anchors is None else _natural(anchors, 2, "anchor count")
    if m > n:
        raise ValueError("anchor count exceeds physical population")

    sites = np.concatenate([run.initial, run.births[:k]])
    values = np.asarray(observables(sites), dtype=float)
    if values.ndim != 2 or len(values) != len(sites) or not np.isfinite(values).all():
        raise ValueError("observables must return a finite matrix with one row per site")
    likelihood = np.array([run.model.likelihood_value(x) for x in sites])
    _check_initial_likelihoods(likelihood[:m])
    marks = np.column_stack([likelihood, likelihood[:, None] * values])
    live = np.arange(n)
    dead = np.zeros(marks.shape[1])
    for j, label in enumerate(run.victims[:k], 1):
        dead += _event_weight(n, j) * marks[live[label]]
        live[label] = n + j - 1
    # Match the scalar strict-stop reduction even for duplicate likelihood columns.
    live_mean = np.array([column[live].mean() for column in marks.T])
    totals = dead + math.exp(-k / n) * live_mean
    if totals[0] <= 0 or not np.isfinite(totals).all():
        raise FloatingPointError("nonfinite marked total or nonpositive evidence")
    means = totals[1:] / totals[0]

    cells = (m * k) // n
    initial = marks[:m]
    innovations = np.zeros((marks.shape[1], marks.shape[1]))
    for j, response, admitted in _grid_responses(
            run.model, run.initial[:m], initial, m, run.attempts, cells):
        if len(admitted) > 1:
            innovations += _gram(response[admitted])
        if j == 0:
            initial = response
    marked_cov = _gram(initial) + innovations / m
    jacobian = np.column_stack([-means, np.eye(len(means))]) / totals[0]
    covariance = jacobian @ marked_cov @ jacobian.T / n
    return PosteriorEstimate(totals[0], means, live_mean[0], marked_cov, covariance)
