"""Regression checks for the finite statistic and event conventions in Lean."""

import math
from pathlib import Path
import tempfile
import unittest

import numpy as np

from numerical.evidence import GaussianModel, Run, _EmpiricalTransition, evaluate, fixture, simulate


def literal_estimate(model, run, k):
    """Scalar, unsorted G5.61 grid calculation, evaluating both T-fold terms separately."""
    initial = run.initial
    sites = np.vstack([initial, run.births[:k]])
    n = len(initial)
    size = len(sites)
    prior_inv = np.linalg.inv(model.prior_cov)
    like_inv = np.linalg.inv(model.likelihood_cov)
    prop_inv = np.linalg.inv(model.proposal_cov)
    prior_z = math.sqrt((2 * math.pi) ** model.d * np.linalg.det(model.prior_cov))
    prop_z = math.sqrt((2 * math.pi) ** model.d * np.linalg.det(model.proposal_cov))
    potential = []
    density = []
    for x in sites:
        e, y = x - model.likelihood_mean, x - model.prior_mean
        potential.append(e @ like_inv @ e)
        density.append(math.exp(-(y @ prior_inv @ y) / 2) / prior_z)
    likelihood = [math.exp(-v / 2) for v in potential]
    clouds = [list(range(n))]
    dead = 0.0
    for i, label in enumerate(run.victims[:k]):
        live = clouds[-1].copy()
        dead += (math.exp(-i / n) - math.exp(-(i + 1) / n)) * likelihood[live[label]]
        live[label] = n + i
        clouds.append(live)
    remainder = math.exp(-k / n) * sum(likelihood[i] for i in clouds[k]) / n
    correction = [0.0] * size
    variances = []
    for j in reversed(range(k)):
        a = math.exp(-j / n)
        admitted = [a >= 1 or sum(z <= v for z in potential[:n]) / n < a for v in potential]

        def replacement(f):
            for _ in range(run.attempts):
                out = []
                for h, x in enumerate(sites):
                    weights = []
                    for i, y in enumerate(initial):
                        offset = x - y
                        q = math.exp(-(offset @ prop_inv @ offset) / 2) / prop_z
                        weights.append(q / (n * max(density[h], density[i])) if admitted[i] else 0.0)
                    probabilities = [w / max(1, sum(weights)) for w in weights]
                    out.append(sum(p * value for p, value in zip(probabilities, f))
                               + (1 - sum(probabilities)) * f[h])
                f = out
            return f

        fit_likelihood, fit_correction = replacement(likelihood), replacement(correction)
        correction = [d + (a * (fit_likelihood[i] - likelihood[i]) + fit_correction[i]) / n
                      if admitted[i] else d for i, d in enumerate(correction)]
        values = [a * likelihood[i] + correction[i] for i in clouds[j]]
        variances.append(sum(x*x for x in values) / n - (sum(values) / n) ** 2)
    initial_var = variances[-1] if k else np.var(likelihood[:n])
    return dead, remainder, initial_var, sum(variances) / n


class ScriptedRng:
    def __init__(self, normals, integers, uniforms):
        self.normals = list(normals)
        self.labels = list(integers)
        self.uniforms = list(uniforms)

    def standard_normal(self, shape):
        sample = np.array(self.normals.pop(0))
        assert sample.shape == shape
        return sample

    def integers(self, high):
        value = self.labels.pop(0)
        assert 0 <= value < high
        return value

    def random(self, size):
        values = np.array(self.uniforms.pop(0))
        assert values.shape == (size,)
        return values


class EvidenceTests(unittest.TestCase):
    def test_literal_recursion_with_ties_copies_and_empty_anchor_cut(self):
        model = fixture("G5")
        initial = np.array([[3., .1], [-1., -.1], [1.8, .3], [1.5, .2]])
        victims = np.array([1, 0, 0, 1, 2, 3, 1, 2])
        births = np.array([initial[0], initial[2], [1.1, .15], initial[3],
                           [1.23, .10], [1.11, -.02], [1.09, .03], [1.02, -.01]])
        for t in (1, 3):
            run = Run(model, t, initial, victims, births)
            for k in (0, 1, 4, 8):
                actual = evaluate(model, run, t, k)
                expected = literal_estimate(model, run, k)
                np.testing.assert_allclose([actual.dead, actual.remainder, actual.initial_variance,
                                            actual.innovation_variance], expected, rtol=1e-12, atol=2e-15)
                self.assertAlmostEqual(actual.variance, sum(expected[2:]))
                if k == 8:
                    self.assertEqual(actual.min_anchors, 0)

    def test_fixed_zero_and_replay_of_saved_prefix(self):
        model = fixture("G0")
        run = simulate(model, 5, 2, np.random.default_rng(51), fixed_k=8, delta=0.5)
        result = evaluate(model, run, 2, 0)
        initial = np.exp(-np.sum(run.initial**2, axis=1) / 2)
        self.assertAlmostEqual(result.total, initial.mean())
        self.assertAlmostEqual(result.variance, initial.var(ddof=0))
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "run.npz"
            run.save(path)
            loaded = Run.load(path)
            self.assertEqual(run.stop_index, loaded.stop_index)
            self.assertGreaterEqual(len(loaded.victims), max(run.stop_index, 8))
            for k in range(len(run.victims) + 1):
                estimate = evaluate(loaded.model, loaded, 2, k)
                self.assertEqual(estimate, evaluate(model, run, 2, k))
                if 0 < k < run.stop_index:
                    self.assertGreaterEqual(estimate.remainder, run.delta * estimate.dead)
                if k == run.stop_index:
                    self.assertLess(estimate.remainder, run.delta * estimate.dead)
            prefix = Run(model, 2, run.initial, run.victims[:3], run.births[:3])
            self.assertEqual(evaluate(model, prefix, 2, 3), evaluate(model, run, 2, 3))

    def test_strict_stop_continues_at_equality(self):
        model = fixture("G0")
        delta = math.exp(-0.5) / -math.expm1(-0.5)
        self.assertEqual(delta * -math.expm1(-0.5), math.exp(-0.5))
        rng = ScriptedRng([np.zeros((2, 2)), np.ones((3, 2)), np.ones((3, 2))],
                          [1, 0, 0, 0], [[0.5] * 3] * 2)
        run = simulate(model, 2, 3, rng, delta=delta)
        self.assertEqual(run.stop_index, 2)
        np.testing.assert_array_equal(run.victims, [1, 0])
        k1, k2 = (evaluate(model, run, 3, k) for k in (1, 2))
        self.assertEqual(k1.remainder, delta * k1.dead)
        self.assertLess(k2.remainder, delta * k2.dead)

    def test_stop_uses_replayed_total_at_floating_point_equality(self):
        # These trajectories formerly hit at k in simulation and had equality
        # at k in replay because the two live sums used different arithmetic.
        for name, seed, k in (("G0", 0, 3), ("G5", 2, 7)):
            model = fixture(name)
            prefix = simulate(model, 8, 2, np.random.default_rng(seed), fixed_k=k)
            end = evaluate(model, prefix, 2, k)
            delta = end.remainder / end.dead
            self.assertEqual(end.remainder, delta * end.dead)
            run = simulate(model, 8, 2, np.random.default_rng(seed), delta=delta)
            self.assertGreater(run.stop_index, k)
            at_hit = evaluate(model, run, 2, run.stop_index)
            self.assertLess(at_hit.remainder, delta * at_hit.dead)

    def test_tied_survivor_seed_and_rejections_consume_attempts(self):
        model = GaussianModel([0, 0], np.eye(2), [0, 0], np.eye(2), np.eye(2))
        rng = ScriptedRng([[[1, 0], [-1, 0], [0, 0]], [[1, 0], [-.5, 0], [.65, 0], [.3, 0]]],
                          [1, 0], [[.1, .1, .1, .99]])
        run = simulate(model, 3, 4, rng, fixed_k=1)
        np.testing.assert_array_equal(run.victims, [1])
        np.testing.assert_array_equal(run.births, [[.5, 0]])
        self.assertFalse(rng.normals or rng.labels or rng.uniforms)
        value = evaluate(model, run, 4, 1)
        v = math.exp(-1/3)
        self.assertAlmostEqual(value.dead, (1-v) * math.exp(-.5))
        self.assertAlmostEqual(value.remainder, v * (1 + math.exp(-.5) + math.exp(-.125))/3)

    def test_extreme_density_ratios_preserve_constants(self):
        model = fixture("G0")
        sites = np.array([[50., 0.], [0., 0.], [1., 0.]])
        kernel = _EmpiricalTransition(model, sites, np.array([1, 2, 0]))
        for count in range(4):
            np.testing.assert_allclose(kernel.apply(count, np.ones(3), 3), 1., rtol=1e-15, atol=1e-15)

    def test_unrepresentable_initial_likelihoods_raise_before_strict_stop(self):
        model = GaussianModel([0, 0], np.eye(2), [1e6, 0], np.eye(2), np.eye(2))
        with self.assertRaisesRegex(FloatingPointError, "underflow"):
            simulate(model, 2, 1, np.random.default_rng(123), delta=.1)
        record = Run(model, 1, np.zeros((2, 2)), [], np.empty((0, 2)))
        with self.assertRaisesRegex(FloatingPointError, "underflow"):
            evaluate(model, record, 1, 0)


if __name__ == "__main__":
    unittest.main()
