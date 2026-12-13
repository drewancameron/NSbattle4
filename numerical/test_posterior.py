import math
import unittest

import numpy as np

if __package__:
    from .evidence import Run, _EmpiricalTransition, evaluate, fixture, simulate
    from .posterior import evaluate_posterior
    from .posterior_study import RUN_FIELDS, summarize
else:
    from evidence import Run, _EmpiricalTransition, evaluate, fixture, simulate
    from posterior import evaluate_posterior
    from posterior_study import RUN_FIELDS, summarize


class PosteriorTest(unittest.TestCase):
    def test_shared_marks_and_physical_scaling(self):
        model = fixture("G5")
        run = simulate(model, 32, 4, np.random.default_rng(19), fixed_k=48, delta=0.5)

        def marks(sites):
            h = np.sin(sites[:, 0] + 0.3 * sites[:, 1])
            return np.column_stack([np.ones(len(sites)), h, h, -2*h])

        for k in (0, 48, run.stop_index):
            for m in (2, 19, 32):
                with self.subTest(k=k, m=m):
                    out = evaluate_posterior(run, k, marks, anchors=m)
                    scalar = evaluate(model, run, 4, k, anchors=m)
                    self.assertEqual(out.evidence, scalar.total)
                    self.assertAlmostEqual(out.marked_covariance[0, 0], scalar.variance)
                    self.assertEqual(out.means[0], 1)
                    self.assertAlmostEqual(out.means[1], out.means[2])
                    self.assertAlmostEqual(out.means[3], -2*out.means[1])
                    self.assertGreaterEqual(np.linalg.eigvalsh(out.marked_covariance).min(), -1e-13)
                    self.assertAlmostEqual(out.covariance[0, 0], 0)
                    np.testing.assert_allclose(out.covariance[:, 1], out.covariance[:, 2], atol=1e-14)
                    self.assertAlmostEqual(out.covariance[3, 3], 4*out.covariance[1, 1])
                    if k == 0:
                        l = np.array([model.likelihood_value(x) for x in run.initial])
                        target = np.average(marks(run.initial), axis=0, weights=l)
                        np.testing.assert_allclose(out.means, target)
                        influence = l[:m] * (marks(run.initial[:m])[:, 1] - target[1]) / l.mean()
                        self.assertAlmostEqual(out.covariance[1, 1], influence.var() / 32)

    def test_signed_cross_terms_with_explicit_transition_and_partial_grid(self):
        # The tied best anchors leave empty cells late in the recursion.
        model = fixture("G0")
        initial = np.array([[1., 0.], [-1., 0.], [0., 1.5], [1., 1.], [0.1, 0.2], [0.2, -0.1]])
        m, k, n = 4, 17, len(initial)
        run = Run(model, 3, initial, np.arange(k) % n,
                  np.array([[j / 20, -0.1] for j in range(k)]))

        def marks(x):
            return np.column_stack([np.sin(x[:, 0]), np.cos(x[:, 1])])

        def weighted(x):
            return np.exp(-np.sum(x*x, axis=1)[:, None] / 2) * np.column_stack([np.ones(len(x)), marks(x)])

        out = evaluate_posterior(run, k, marks, anchors=m)
        live = initial.copy()
        deleted = []
        for victim, birth in zip(run.victims, run.births):
            deleted.append(live[victim].copy())
            live[victim] = birth
        v = np.exp(-np.arange(k+1) / n)
        totals = (-np.diff(v)) @ weighted(np.array(deleted)) + v[-1] * weighted(live).mean(axis=0)
        np.testing.assert_allclose(out.means, totals[1:] / totals[0], atol=1e-15)

        x = initial[:m]
        energy = np.sum(x*x, axis=1)
        rank = np.array([(energy <= e).sum() for e in energy])
        distance = np.sum((x[:, None] - x[None, :])**2, axis=2)
        weights = 8 * np.exp(-4*distance + np.minimum.outer(energy, energy)/2) / m
        values = weighted(x)
        correction = np.zeros_like(values)
        gram = np.zeros((3, 3))
        for j in reversed(range((m*k)//n)):
            a = math.exp(-j/m)
            gate = (rank/m < a) | (j == 0)
            moves = weights * gate
            kernel = moves / np.maximum(1, moves.sum(axis=1))[:, None]
            kernel += np.diag(1 - kernel.sum(axis=1))
            walk = np.linalg.matrix_power(kernel, run.attempts)
            correction += gate[:, None] * (a * (walk @ values - values) + walk @ correction) / m
            if gate.sum() > 1:
                covariance = np.cov((a*values + correction)[gate].T, bias=True)
                gram += covariance / m
                if j == 0:
                    gram += covariance
        np.testing.assert_allclose(out.marked_covariance, gram, rtol=1e-12, atol=1e-15)
        derivative = np.column_stack([-totals[1:]/totals[0], np.eye(2)]) / totals[0]
        np.testing.assert_allclose(out.covariance, derivative @ gram @ derivative.T / n,
                                   rtol=1e-12, atol=1e-15)

    def test_extreme_log_weights_same_for_signed_columns(self):
        model = fixture("G0")
        x = np.array([[50., 0.], [0., 0.], [1., 0.]])
        transition = _EmpiricalTransition(model, x, np.array([1, 2, 0]))
        values = np.array([[0., -1.], [1., 0.2], [-2., 1.]])
        for count in range(4):
            scalar = [transition.apply(count, col, 3) for col in values.T]
            np.testing.assert_allclose(transition.apply(count, values, 3), np.column_stack(scalar),
                                       rtol=1e-14, atol=1e-15)

    def test_paired_bootstrap_and_off_diagonal_contrast(self):
        rows = []
        errors = np.array([[1., 0.], [0., 1.], [1., -1.], [-1., 1.]])
        for rep, (x, y) in enumerate(errors):
            # Exactly paired observations, and cross-covariance 0.75 gives
            # Var(sin - cos) = 0.5 despite both marginal variances being 1.
            fit = [x, y, 1., 0.75, 1.]
            sample = ["G0", 1, 32, rep, 23, 32, 1., 0.5, x, y, x, y, *fit, *fit]
            rows.append(dict(zip(RUN_FIELDS, sample, strict=True)))
        out = summarize(rows, ("G0", 1, 32), 200)
        for entry in ("tt", "te", "ee"):
            for suffix in ("", "_lo", "_hi"):
                self.assertEqual(out[f"diff_{entry}{suffix}"], 0.)
        for endpoint in ("fixed", "strict"):
            self.assertEqual(out[f"{endpoint}_sin_bias"], 0.25)
            self.assertEqual(out[f"{endpoint}_sin_mse"], 0.75)
            self.assertAlmostEqual(out[f"{endpoint}_sin_mse_ratio"], 1 / 0.75)
            self.assertEqual(out[f"{endpoint}_sin_minus_cos_pct"], 50.)
            self.assertAlmostEqual(out[f"{endpoint}_sin_minus_cos_var_ratio"],
                                   0.5 / np.var(errors[:, 0] - errors[:, 1], ddof=1))

        # With two rows, every nonconstant resample contains both rows once.
        small = summarize(rows[:2], ("G0", 1, 32), 200)
        for mark in ("sin", "cos", "sin_minus_cos"):
            key = f"fixed_{mark}_var_ratio"
            self.assertTrue(2 <= small[key + "_draws"] < 200)
            for suffix in ("_lo", "_hi"):
                self.assertEqual(small[key + suffix], small[key])
                self.assertEqual(small[key + suffix], small[key.replace("fixed", "strict") + suffix])


if __name__ == "__main__":
    unittest.main()
