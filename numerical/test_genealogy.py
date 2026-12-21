"""Compare the sparse log implementation to a literal dense pilot update."""

from dataclasses import replace
import math
from pathlib import Path
import tempfile
import unittest

import numpy as np

from numerical.evidence import Run, fixture, simulate
from numerical.genealogy import concentration, diagnostics, posterior_scores, replay, threshold
from numerical.genealogy_bias import EnergyAudit
from numerical.genealogy_rate import components, evidence_limit
from numerical.posterior import evaluate_posterior
from numerical.posterior_study import marks


def dense(run, k, x):
    """Direct N-vector updates from research/particle-landscape/pilot.cpp."""
    n = len(run.initial)
    family = np.arange(n)
    cloud = x[:n].copy()
    q = np.ones(n)
    score = cloud - cloud.mean(axis=0)
    dead = np.zeros(x.shape[1])
    for j, v in enumerate(run.victims[:k]):
        p, d = family[run.parents[j]], family[v]
        before, after = math.exp(-j/n), math.exp(-(j+1)/n)
        width = before-after
        survivors = np.delete(family, v)
        count = np.bincount(survivors, minlength=n)
        survivor_mean = np.delete(cloud, v, axis=0).mean(axis=0)
        dead += width*cloud[v]
        for a in range(n):
            q[a] += (p == a) - count[a]/(n-1)
            change = (n*width-before)*(a == d) + after*(a == p) - width*count[a]
            score[a] -= survivor_mean*change
        score[d] += (n*width-before)*cloud[v]
        score[p] += after*x[n+j]
        for i in range(n):
            if i != v:
                score[family[i]] -= width*cloud[i]
        family[v] = p
        cloud[v] = x[n+j]
    sums = np.zeros_like(score)
    np.add.at(sums, family, cloud)
    return (dead + math.exp(-k/n)*cloud.mean(axis=0), score, q,
            sums - q[:, None]*cloud.mean(axis=0))


class GenealogyTests(unittest.TestCase):
    def test_energy_audit_conditioning_and_zero_force(self):
        # The victim has the worst energy. The median tie gives four of five
        # survivors in the group, and the fifth survivor is outside it.
        energy = np.array([1., 2., 3., 3., 4., 5.])
        rng = np.random.default_rng(24)
        bets = np.array([-.4, -.2, .2, .4])
        factors = []
        for seed in range(5):
            audit = EnergyAudit(0.)
            self.assertEqual(audit(5, seed, rng, energy), seed)
            factors.append(np.exp(audit.wealth))
            np.testing.assert_allclose(factors[-1], 1+bets*((seed < 4)-4/5))
        np.testing.assert_allclose(np.mean(factors, axis=0), 1.)
        # With full forcing, only the better group can be drawn.
        forced = EnergyAudit(1.)
        self.assertEqual({forced(5, 4, rng, energy) for _ in range(80)}, {0, 1, 2, 3})
        model = fixture("G5")
        plain = simulate(model, 11, 4, np.random.default_rng(24), fixed_k=44)
        audited = simulate(model, 11, 4, np.random.default_rng(24), fixed_k=44,
                           _stress_parent=EnergyAudit(0.))
        for field in ("initial", "victims", "parents", "accepted", "births"):
            np.testing.assert_array_equal(getattr(audited, field), getattr(plain, field))

    def test_joint_scores_across_times_against_dense(self):
        for seed, n in ((42, 13), (48, 32), (51, 64)):
            model = fixture("G5")
            run = simulate(model, n, 4, np.random.default_rng(seed), fixed_k=2*n)
            sites = np.vstack([run.initial, run.births])
            likelihood = np.array([model.likelihood_value(x) for x in sites])
            phi = marks(sites)
            x = np.column_stack([likelihood, likelihood[:, None]*phi])
            z, s = posterior_scores(run, 2*n, marks)
            totals, raw, _, _ = dense(run, 2*n, x)
            jac = np.eye(3)
            jac[1:, 0] = -totals[1:]/totals[0]
            jac[1:] /= totals[0]
            np.testing.assert_allclose(z, np.r_[totals[0], totals[1:]/totals[0]], atol=2e-14)
            np.testing.assert_allclose(s, raw @ jac.T, atol=2e-13)

            j, ok, _, _, h = threshold(run, n, .25, lambda x: marks(x)[:, 0])
            ids = np.arange(n)
            step = 0
            while step < n and likelihood[ids].min() <= .25:
                ids[run.victims[step]] = n+step
                step += 1
            self.assertEqual((j, ok), (step, likelihood[ids].min() > .25))
            _, _, _, cut = dense(run, j, np.column_stack([np.ones(3*n), phi[:, 0]]))
            p = (1-1/n)**j
            c, f = cut.T
            reference = np.column_stack([-c, p*c, f-phi[ids, 0].mean()*c, p*f])
            np.testing.assert_allclose(h, reference, atol=2e-13)
            empirical = np.column_stack([h, replay(run, 2*n, x).total_scores, h[:, 1]])
            expected = np.column_stack([reference, raw, reference[:, 1]])
            gram = empirical.T @ empirical/n
            np.testing.assert_allclose(gram, expected.T @ expected/n, atol=2e-13)
            np.testing.assert_allclose(gram[1], gram[-1], atol=2e-15)
            self.assertGreaterEqual(np.linalg.eigvalsh(gram).min(), -1e-12)

    def test_rate_components_against_step_error(self):
        n = 17
        run = simulate(fixture("G0"), n, 4, np.random.default_rng(3), fixed_k=n)
        z, latent, initial_only, centered, exact = components(run)
        sites = np.vstack([run.initial, run.births])
        x = np.exp(-run.model.potential(sites)/2)
        total, raw, _, _ = dense(run, n, x[:, None])
        self.assertAlmostEqual(z, total[0])
        self.assertAlmostEqual(exact, np.mean(raw**2))
        live = x[:n].copy()
        family = np.arange(n)
        paths = live[:, None] - np.array([.5, live.mean(), live.mean()])
        for j, (d, p) in enumerate(zip(run.victims, run.parents)):
            v = math.exp(-(j+1)/n)
            m = np.array([1-v/2, 1-v/2, np.delete(live, d).mean()])
            for i in range(n):
                if i != d:
                    paths[family[i]] -= v*(live[i]-m)/(n-1)
            paths[family[p]] += v*(x[n+j]-m)
            family[d], live[d] = family[p], x[n+j]
        np.testing.assert_allclose([latent, initial_only, centered], (paths**2).mean(axis=0), atol=2e-14)
        coarse, fine = evidence_limit(64), evidence_limit(128)
        self.assertLess(fine[1], coarse[1])
        self.assertAlmostEqual(fine[0], coarse[0], places=4)

    def test_sparse_dense_all_prefixes(self):
        for name, n in [("G0", 2), ("G5", 11)]:
            run = simulate(fixture(name), n, 4, np.random.default_rng(12), fixed_k=4*n, delta=.2)
            sites = np.vstack([run.initial, run.births])
            x = np.column_stack([np.exp(-run.model.potential(sites)/2), marks(sites),
                                 np.full(len(sites), .3), marks(sites)[:, 1]])
            for k in range(len(run.victims)+1):
                fit = replay(run, k, x[:n+k])
                for actual, expected in zip((fit.totals, fit.total_scores, fit.control, fit.cut_scores),
                                            dense(run, k, x)):
                    np.testing.assert_allclose(actual, expected, atol=2e-13, rtol=1e-13)
                np.testing.assert_array_equal(fit.total_scores[:, 3], 0.)
                np.testing.assert_array_equal(fit.total_scores[:, 2], fit.total_scores[:, 4])
                np.testing.assert_allclose(fit.total_scores.mean(axis=0),
                                           fit.totals-x[:n].mean(axis=0), atol=2e-14)
                self.assertAlmostEqual(fit.control.sum(), n)
                z = np.column_stack([fit.total_scores, fit.cut_scores])
                self.assertGreaterEqual(np.linalg.eigvalsh(z.T @ z/n).min(), -1e-12)
                if k == 0:
                    np.testing.assert_allclose(z[:, :5].T @ z[:, :5]/n,
                                               np.cov(x[:n].T, ddof=0), atol=2e-15)

    def test_parent_roundtrip_and_legacy(self):
        run = simulate(fixture("G0"), 16, 4, np.random.default_rng(77), fixed_k=80)
        self.assertTrue(np.any(run.accepted > 0) and np.any(run.accepted == 0))
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp)/"log.npz"
            run.save(path)
            loaded = Run.load(path)
            np.testing.assert_array_equal(loaded.parents, run.parents)
            np.testing.assert_array_equal(loaded.accepted, run.accepted)
            self.assertFalse(loaded.parents.flags.writeable)
            live = loaded.initial.copy()
            for v, p, child, moves in zip(loaded.victims, loaded.parents, loaded.births, loaded.accepted):
                self.assertNotEqual(v, p)
                self.assertEqual(np.array_equal(live[p], child), moves == 0)
                live[v] = child
            replace(run, parents=None, accepted=None).save(path)
            old = Run.load(path)
            self.assertIsNone(old.parents)
            evaluate_posterior(old, 80, marks)
            with self.assertRaisesRegex(ValueError, "parent log"):
                posterior_scores(old, 1, marks)
            posterior_scores(old, 0, marks)
        for invalid in [run.victims, run.parents[:-1], run.parents.astype(float), run.parents+16]:
            with self.assertRaises(ValueError):
                replace(run, parents=invalid)

    def test_capped_ties_and_clearance_at_cap(self):
        # Both worst positions have the same likelihood. The first parent is tied.
        run = Run(fixture("G0"), 1, [[1, 0], [-1, 0], [0, 0]],
                  [0, 1], [[.3, 0], [.3, 0]], parents=[1, 0], accepted=[1, 0])
        for cap, success in [(0, False), (1, False), (2, True)]:
            j, ok, values, g2, scores = threshold(run, cap, math.exp(-.5), lambda x: x[:, 0])
            self.assertEqual((j, ok), (cap, success))
            self.assertAlmostEqual(values[1], (2/3)**cap)
            g3 = scores.T @ scores/3
            self.assertAlmostEqual(g2[2, 2], g3[2, 2])
            self.assertGreaterEqual(np.linalg.eigvalsh(g3).min(), -1e-14)
            if cap == 2:
                self.assertAlmostEqual(values[2], .2)
                self.assertAlmostEqual(values[3], .2*(2/3)**2)
                np.testing.assert_allclose(scores[:, 2], [0., .2, -.2], atol=1e-15)
        self.assertEqual(threshold(run, 2, 0., lambda x: x[:, 0])[:2], (0, True))
        stats = diagnostics(run, 2)
        self.assertEqual(stats["copy"], .5)
        self.assertEqual(stats["tie"], .5)

    def test_parent_audit_and_zero_scores(self):
        # Group selected after deletion with deterministic tie breaking.
        run = Run(fixture("G0"), 1, np.zeros((4, 2)), [3, 2], np.zeros((2, 2)), parents=[0, 0])
        lam = np.array([-.9, -.5, .5, .9])
        expected = ((1+lam*2/3)*(1+lam/3)).mean()
        self.assertAlmostEqual(math.exp(diagnostics(run, 2)["log_peak"]), expected)
        share, ess, zero = concentration(np.array([[0., -2.], [0., 2.]]))
        np.testing.assert_array_equal(share, [0., .5])
        np.testing.assert_array_equal(ess, [0., 2.])
        np.testing.assert_array_equal(zero, [True, False])
