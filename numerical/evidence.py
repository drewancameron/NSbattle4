"""Finite-T Gaussian nested sampling and replay of the Lean within-run estimator.

The likelihood is peak-one, exp(-V/2). Event indices start at one. The
variance returned by evaluate is for the root-N fluctuation. Run
`python3 numerical/evidence.py saved_run.npz [--event K]` to replay a prefix.
"""

from __future__ import annotations

import argparse
from dataclasses import asdict, dataclass
import json
import math
from pathlib import Path

import numpy as np


def _array(value, shape):
    array = np.array(value, dtype=float, copy=True)
    if array.shape != shape or not np.isfinite(array).all():
        raise ValueError(f"expected a finite array of shape {shape}")
    array.setflags(write=False)
    return array


def _natural(value, lower, name):
    if isinstance(value, (bool, np.bool_)) or not isinstance(value, (int, np.integer)) or value < lower:
        raise ValueError(f"{name} must be an integer at least {lower}")
    return int(value)


class GaussianModel:
    """Normalized Gaussian prior, peak-one Gaussian likelihood and Gaussian increments."""

    parameters = ("prior_mean", "prior_cov", "likelihood_mean", "likelihood_cov", "proposal_cov")

    def __init__(self, prior_mean, prior_cov, likelihood_mean, likelihood_cov, proposal_cov):
        self.d = np.asarray(prior_mean).size
        if self.d < 2:
            raise ValueError("the smooth model requires dimension at least two")
        self.prior_mean = _array(prior_mean, (self.d,))
        self.likelihood_mean = _array(likelihood_mean, (self.d,))
        for name, matrix in (("prior", prior_cov), ("likelihood", likelihood_cov), ("proposal", proposal_cov)):
            covariance = _array(matrix, (self.d, self.d))
            if not np.array_equal(covariance, covariance.T):
                raise ValueError(f"{name} covariance must be symmetric")
            chol = np.linalg.cholesky(covariance)
            setattr(self, name + "_cov", covariance)
            setattr(self, name + "_chol", chol)
            setattr(self, name + "_whitener", np.linalg.inv(chol.T))
        self.prior_log_constant = self._log_constant(self.prior_chol)
        self.proposal_log_constant = self._log_constant(self.proposal_chol)

        # Integral of the product of two Gaussian densities, multiplied by the
        # peak-one likelihood's missing normalizing denominator.
        combined = np.linalg.cholesky(self.prior_cov + self.likelihood_cov)
        offset = np.linalg.solve(combined, self.prior_mean - self.likelihood_mean)
        self.evidence = math.exp(self._log_constant(combined)
                                 - self._log_constant(self.likelihood_chol) - (offset @ offset) / 2)

    def _log_constant(self, chol):
        return -self.d * math.log(2 * math.pi) / 2 - np.log(np.diag(chol)).sum()

    def potential(self, positions):
        y = (positions - self.likelihood_mean) @ self.likelihood_whitener
        return np.einsum("...i,...i->...", y, y)

    def likelihood_value(self, position):
        # Use the same scalar evaluation in the sampler and in every replay,
        # including when the position was copied from an initial particle.
        return math.exp(-float(self.potential(position)) / 2)

    def log_prior(self, positions):
        y = (positions - self.prior_mean) @ self.prior_whitener
        return self.prior_log_constant - np.einsum("...i,...i->...", y, y) / 2


def fixture(name):
    eye = np.eye(2)
    if name == "G0":
        return GaussianModel([0, 0], eye, [0, 0], eye, eye / 8)
    if name in ("G5", "G5_noncommuting"):
        return GaussianModel([0, 0], np.diag([1, 4]), [1, 0], [[2, 1], [1, 2]], eye / 8)
    raise ValueError(f"unknown Gaussian fixture {name!r}")


@dataclass
class Run:
    """Slot labels refer to the cloud just before each deletion and birth.

    Older records have no seed log. They remain usable for anchor replay.
    """

    model: GaussianModel
    attempts: int
    initial: np.ndarray
    victims: np.ndarray
    births: np.ndarray
    delta: float | None = None
    stop_index: int | None = None
    parents: np.ndarray | None = None
    accepted: np.ndarray | None = None

    def __post_init__(self):
        n = len(self.initial)
        k = len(self.victims)
        _natural(n, 2, "population")
        _natural(self.attempts, 1, "attempts")
        self.initial = _array(self.initial, (n, self.model.d))
        self.births = _array(self.births, (k, self.model.d))
        victims = np.asarray(self.victims)
        if victims.shape != (k,) or (k and victims.dtype.kind not in "iu"):
            raise ValueError("victims must be an array of integer labels")
        if k and (victims.min() < 0 or victims.max() >= n):
            raise ValueError("victim outside the live cloud")
        self.victims = np.array(victims, dtype=np.intp, copy=True)
        self.victims.setflags(write=False)
        for name, upper in (("parents", n-1), ("accepted", self.attempts)):
            if getattr(self, name) is None:
                continue
            labels = np.asarray(getattr(self, name))
            if labels.shape != (k,) or (k and (labels.dtype.kind not in "iu"
                                               or labels.min() < 0 or labels.max() > upper)):
                raise ValueError(f"invalid per-event {name}")
            labels = np.array(labels, dtype=np.intp, copy=True)
            labels.setflags(write=False)
            setattr(self, name, labels)
        if self.parents is not None and np.any(self.parents == self.victims):
            raise ValueError("a parent must be a surviving label")
        if self.delta is not None and not (math.isfinite(self.delta) and self.delta > 0):
            raise ValueError("delta must be finite and positive")
        if self.stop_index is not None:
            if self.delta is None or _natural(self.stop_index, 1, "stop_index") > k:
                raise ValueError("strict stop outside the recorded events")

    def save(self, path):
        params = {key: getattr(self.model, key) for key in self.model.parameters}
        for key in ("parents", "accepted"):
            if getattr(self, key) is not None:
                params[key] = getattr(self, key)
        with Path(path).open("wb") as stream:
            np.savez_compressed(stream, **params, attempts=self.attempts, initial=self.initial,
                                victims=self.victims, births=self.births,
                                delta=np.nan if self.delta is None else self.delta,
                                stop_index=-1 if self.stop_index is None else self.stop_index)

    @classmethod
    def load(cls, path):
        with np.load(path, allow_pickle=False) as data:
            model = GaussianModel(**{key: data[key] for key in GaussianModel.parameters})
            delta, stop = float(data["delta"]), int(data["stop_index"])
            return cls(model, int(data["attempts"]), data["initial"], data["victims"], data["births"],
                       None if math.isnan(delta) else delta, None if stop == -1 else stop,
                       data.get("parents"), data.get("accepted"))


def _event_weight(n, j):
    # A stable evaluation of v_(j-1) - v_j.
    return math.exp(-(j - 1) / n) * -math.expm1(-1 / n)


def _check_initial_likelihoods(values):
    if not np.isfinite(values).all() or not values.any():
        raise FloatingPointError("initial likelihoods are nonfinite or all underflow to zero")


def simulate(model, N, T, rng, *, fixed_k=0, delta=None, _stress_parent=None):
    """Test the strict hit after replacement. The private hook is for biased-draw tests."""
    n = _natural(N, 2, "population")
    attempts = _natural(T, 1, "attempts")
    fixed_k = _natural(fixed_k, 0, "fixed_k")
    if delta is not None and not (math.isfinite(delta) and delta > 0):
        raise ValueError("delta must be finite and positive")

    initial = model.prior_mean + rng.standard_normal((n, model.d)) @ model.prior_chol.T
    cloud = initial.copy()
    potential = model.potential(cloud)
    log_prior = model.log_prior(cloud)
    likelihood = np.array([model.likelihood_value(x) for x in initial])
    _check_initial_likelihoods(likelihood)
    dead = 0.0
    victims, parents, births, accepted = [], [], [], []
    stop = None
    while len(victims) < fixed_k or (delta is not None and stop is None):
        j = len(victims) + 1
        cutoff = potential.max()
        tied = np.flatnonzero(potential == cutoff)
        # Uniform selection among tied minima has the law of the first such
        # label in an independent uniform permutation.
        victim = int(tied[rng.integers(len(tied))])
        seed = int(rng.integers(n - 1))
        seed += seed >= victim
        if _stress_parent is not None:
            seed = _stress_parent(victim, seed, rng, potential)
            if seed == victim or not 0 <= seed < n:
                raise ValueError("invalid stress parent")
        parents.append(seed)
        state = cloud[seed]
        energy, logp = potential[seed], log_prior[seed]
        increments = rng.standard_normal((attempts, model.d)) @ model.proposal_chol.T
        uniforms = rng.random(attempts)
        moves = 0
        for increment, u in zip(increments, uniforms):
            candidate = state + increment
            new_energy = model.potential(candidate)
            if new_energy < cutoff:
                new_logp = model.log_prior(candidate)
                if u == 0 or math.log(u) < new_logp - logp:
                    state, energy, logp = candidate, new_energy, new_logp
                    moves += 1
        accepted.append(moves)
        old_value, new_value = likelihood[victim], model.likelihood_value(state)
        victims.append(victim)
        births.append(state.copy())
        dead += _event_weight(n, j) * old_value
        cloud[victim], potential[victim], log_prior[victim], likelihood[victim] = state, energy, logp, new_value
        # Sum in label order, just as replay does, so roundoff in a running
        # update cannot turn equality at the recorded boundary into a hit.
        remainder = math.exp(-j / n) * float(likelihood.mean())
        if delta is not None and stop is None:
            threshold = delta * dead
            if threshold == 0 and remainder == 0:
                raise FloatingPointError("both sides of the strict stopping comparison underflow to zero")
            if remainder < threshold:
                stop = j
    return Run(model, attempts, initial, np.array(victims, dtype=np.intp),
               np.asarray(births).reshape(-1, model.d), delta, stop,
               np.array(parents, dtype=np.intp), np.array(accepted, dtype=np.intp))


@dataclass(frozen=True)
class Estimate:
    total: float
    dead: float
    remainder: float
    variance: float
    initial_variance: float
    innovation_variance: float
    min_anchors: int


class _EmpiricalTransition:
    """Move weights to sorted initial anchors. All other mass stays on the seed."""

    def __init__(self, model, sites, anchor_ids):
        self.anchors = anchor_ids
        # Subtract before whitening to keep copied positions exactly coincident.
        offsets = sites[:, None, :] - sites[anchor_ids]
        displacements = offsets @ model.proposal_whitener
        sq_norm = np.einsum("...i,...i->...", displacements, displacements)
        logp = model.log_prior(sites)
        self.log_weights = (model.proposal_log_constant - sq_norm / 2
                            - np.maximum(logp[:, None], logp[anchor_ids]) - math.log(len(anchor_ids)))
        if not np.isfinite(self.log_weights).all():
            raise FloatingPointError("Gaussian move log weights outside floating-point range")
        # Reuse ordinary weights and prefix sums at every gate when the entire
        # sum is representable. Extreme log ratios take the scaled path below.
        self.weights = self.prefix_mass = None
        if self.log_weights.max() < math.log(np.finfo(float).max) - math.log(len(anchor_ids)) - 1:
            self.weights = np.exp(self.log_weights)
            self.prefix_mass = np.cumsum(self.weights, axis=1)

    def apply(self, count, values, attempts):
        if not count:
            return values
        if self.weights is not None:
            weights = self.weights[:, :count]
            move_mass = self.prefix_mass[:, count - 1]
            divisor = np.maximum(1, move_mass)
            stay = np.maximum(0, 1 - move_mass)
        else:
            logs = self.log_weights[:, :count]
            scale = np.maximum(0, logs.max(axis=1))
            weights = np.exp(logs - scale[:, None])
            unit = np.exp(-scale)
            move_mass = weights.sum(axis=1)
            divisor = np.maximum(unit, move_mass)
            stay = np.maximum(0, unit - move_mass)
        if values.ndim == 2:
            stay, divisor = stay[:, None], divisor[:, None]
        anchors = self.anchors[:count]
        for _ in range(attempts):
            values = (weights @ values[anchors] + stay * values) / divisor
        return values


def _grid_responses(model, sites, marks, n, attempts, k):
    """Yield (cell, response on all sites, admitted initial anchor indices) backwards."""
    potential = model.potential(sites)
    anchor_ids = np.argsort(potential[:n], kind="stable")
    sorted_energy = potential[anchor_ids]
    # Right rank counts ties as a block, exactly as recordedPotentialCut does.
    ranks = np.searchsorted(sorted_energy, potential, side="right")
    anchor_ranks = ranks[anchor_ids]
    transition = _EmpiricalTransition(model, sites, anchor_ids)
    correction = np.zeros_like(marks, dtype=float)
    for j in range(k - 1, -1, -1):
        mass = math.exp(-j / n)
        if j:
            gate = ranks / n < mass
            count = int(np.searchsorted(anchor_ranks / n, mass, side="left"))
        else:
            gate, count = slice(None), n  # mass one admits all positions
        base = mass * marks
        # Linearity combines the two applications of the T-attempt kernel in
        # empiricalGridCorrection_step into one. Continuation is kept off-cut.
        moved = transition.apply(count, base + correction, attempts)
        correction[gate] += (moved[gate] - base[gate]) / n
        yield j, base + correction, anchor_ids[:count]


@dataclass(frozen=True)
class VarianceFit:
    initial_variance: float
    innovation_variance: float
    min_anchors: int

    @property
    def variance(self):
        return self.initial_variance + self.innovation_variance


def anchor_count(population):
    """The growing schedule used by the Gaussian screen, min(N, ceil(4 sqrt(N)))."""
    n = _natural(population, 2, "population")
    return min(n, math.isqrt(16 * n - 1) + 1)


def anchor_variance(model, positions, attempts, cells):
    """Fit the root-population variance on iid initial positions and their own event grid.

    For a physical prefix k with population N, pass cells = (m * k) // N and
    the first m initial positions in their original order, with 2 <= m <= N.
    This function needs neither the deleted positions nor the reported total.
    """
    positions = np.asarray(positions, dtype=float)
    if positions.ndim != 2 or positions.shape[1] != model.d or not np.isfinite(positions).all():
        raise ValueError("positions must be a finite (m, d) matrix")
    m = _natural(len(positions), 2, "anchor count")
    cells = _natural(cells, 0, "cells")
    attempts = _natural(attempts, 1, "attempts")
    likelihood = np.array([model.likelihood_value(x) for x in positions])
    _check_initial_likelihoods(likelihood)
    if cells == 0:
        return VarianceFit(float(likelihood.var()), 0.0, m)
    min_anchors, variance_sum = m, 0.0
    for j, response, admitted in _grid_responses(model, positions, likelihood, m, attempts, cells):
        count = len(admitted)
        min_anchors = min(min_anchors, count)
        if j == 0:
            initial_variance = float(response.var())
            variance_sum += initial_variance
        elif count > 1:
            variance_sum += float(response[admitted].var())
    return VarianceFit(initial_variance, variance_sum / m, min_anchors)


def evaluate(model, run, T, k, *, anchors=None):
    """Replay k physical events. Setting anchors=m fits variance on the first m initial sites."""
    attempts = _natural(T, 1, "attempts")
    k = _natural(k, 0, "event")
    if k > len(run.victims) or attempts != run.attempts:
        raise ValueError("prefix or attempt count disagrees with the recorded run")
    if model is not run.model and any(not np.array_equal(getattr(model, field), getattr(run.model, field))
                                      for field in model.parameters):
        raise ValueError("model disagrees with the recorded run")

    n = len(run.initial)
    sites = np.concatenate((run.initial, run.births[:k]))
    likelihood = np.array([model.likelihood_value(x) for x in sites])
    _check_initial_likelihoods(likelihood[:n])
    live = np.arange(n)
    deleted_ids = np.empty(k, dtype=np.intp)
    dead = 0.0
    for j, victim in enumerate(run.victims[:k]):
        deleted_ids[j] = live[victim]
        dead += _event_weight(n, j + 1) * likelihood[live[victim]]
        live[victim] = n + j
    remainder = math.exp(-k / n) * float(likelihood[live].mean())
    if anchors is not None:
        m = _natural(anchors, 2, "anchor count")
        if m > n:
            raise ValueError("anchor count exceeds physical population")
        fit = anchor_variance(model, run.initial[:m], attempts, (m * k) // n)
        return Estimate(float(dead + remainder), float(dead), remainder, fit.variance,
                        fit.initial_variance, fit.innovation_variance, fit.min_anchors)
    if k == 0:
        initial_variance = float(likelihood.var())
        return Estimate(remainder, 0.0, remainder, initial_variance, initial_variance, 0.0, n)

    min_anchors, variance_sum = n, 0.0
    for j, response, admitted in _grid_responses(model, sites, likelihood, n, attempts, k):
        live[run.victims[j]] = deleted_ids[j]  # post-replacement cloud at j
        min_anchors = min(min_anchors, len(admitted))
        cell_variance = float(response[live].var())
        variance_sum += cell_variance
    initial_variance = cell_variance
    innovation_variance = variance_sum / n
    return Estimate(float(dead + remainder), float(dead), remainder, initial_variance + innovation_variance,
                    initial_variance, innovation_variance, min_anchors)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("record")
    parser.add_argument("--event", type=int)
    parser.add_argument("--anchors", metavar="M|auto",
                        help="fit variance from the first M initial particles only; auto uses ceil(4 sqrt(N)), capped at N")
    args = parser.parse_args()
    record = Run.load(args.record)
    event = args.event if args.event is not None else record.stop_index
    if event is None:
        event = len(record.victims)
    anchors = None
    if args.anchors is not None:
        if args.anchors == "auto":
            anchors = anchor_count(len(record.initial))
        else:
            try:
                anchors = int(args.anchors)
            except ValueError:
                parser.error("--anchors requires an integer or auto")
        if not 2 <= anchors <= len(record.initial):
            parser.error("--anchors must lie between 2 and the recorded population")
    estimate = evaluate(record.model, record, record.attempts, event, anchors=anchors)
    standard_error = math.sqrt(estimate.variance / len(record.initial))
    fit_info = {} if anchors is None else {"anchors": anchors, "fit_cells": (anchors * event) // len(record.initial)}
    print(json.dumps({"event": event, **fit_info, **asdict(estimate),
                      "standard_error": standard_error,
                      "log_standard_error": standard_error / estimate.total},
                     indent=2, allow_nan=False))
