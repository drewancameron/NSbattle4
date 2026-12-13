"""Independent finite-matrix checks for the initial-anchor estimator."""

import json
import math
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

import numpy as np

from numerical.evidence import (
    GaussianModel,
    Run,
    anchor_count,
    anchor_variance,
    evaluate,
    fixture,
    simulate,
)


def literal_fit(model, anchors, attempts, cells):
    # Construct each Markov matrix directly, including the diagonal stay mass.
    # np.linalg.matrix_power is independent of the reference code's T iterations.
    m = len(anchors)
    centred = anchors - model.prior_mean
    prior_form = np.einsum("ij,jk,ik->i", centred, np.linalg.inv(model.prior_cov), centred)
    logp = -(model.d * math.log(2 * math.pi) + np.linalg.slogdet(model.prior_cov)[1] + prior_form) / 2
    shifted = anchors - model.likelihood_mean
    potentials = np.einsum("ij,jk,ik->i", shifted, np.linalg.inv(model.likelihood_cov), shifted)
    ranks = np.array([np.count_nonzero(potentials <= x) for x in potentials])
    values = np.exp(-potentials / 2)
    differences = anchors[:, None] - anchors[None, :]
    precis = np.linalg.inv(model.proposal_cov)
    exp = np.einsum("abi,ij,abj->ab", differences, precis, differences)
    q = np.exp(-exp / 2) / math.sqrt((2 * math.pi) ** model.d * np.linalg.det(model.proposal_cov))
    weights = q / (m * np.exp(np.maximum(logp[:, None], logp)))
    correction = np.zeros(m)
    cell_variances = []
    count = m
    initial = values.var()
    for j in reversed(range(cells)):
        mass = math.exp(-j / m)
        gate = np.ones(m, dtype=bool) if j == 0 else ranks / m < mass
        count = min(count, np.count_nonzero(gate))
        admitted = weights * gate
        transition = admitted / np.maximum(1, admitted.sum(axis=1))[:, None]
        transition += np.diag(1 - transition.sum(axis=1))
        replacement = np.linalg.matrix_power(transition, attempts)
        correction += gate * (mass * (replacement @ values - values) + replacement @ correction) / m
        response = mass * values + correction
        cell_variances.append(np.var(response[gate]) if gate.any() else 0.0)
        if j == 0:
            initial = np.var(response)
    return initial, sum(cell_variances) / m, count


class AnchorEvidenceTests(unittest.TestCase):
    def test_explicit_markov_matrix_with_ties_partial_grid_and_empty_cuts(self):
        model = fixture("G0")
        # The tied minimum potentials leave empty strict cuts at late cells.
        initial = np.array([[-1.0, 0.0], [2.0, 0.0], [1.0, 0.0], [0.0, 3.0], [0.0, 0.0], [0.3, 0.6]])
        run = Run(model, 3, initial, np.zeros(17, dtype=int), np.array([[j / 20, 0.1] for j in range(17)]))
        for k in [0, 1, 2, 6, 17]:
            expected = literal_fit(model, initial[:4], 3, (4 * k) // len(initial))
            got = evaluate(model, run, 3, k, anchors=4)
            np.testing.assert_allclose(
                [got.initial_variance, got.innovation_variance, got.min_anchors],
                expected,
                rtol=1e-13,
                atol=2e-16,
            )
            dense = evaluate(model, run, 3, k)
            self.assertEqual(
                (got.dead, got.remainder, got.total), (dense.dead, dense.remainder, dense.total)
            )
        self.assertEqual(got.min_anchors, 0)

    def test_displaced_correlated_prior_likelihood_and_proposal(self):
        model = GaussianModel(
            [-0.5, 0.2],
            [[2, 0.6], [0.6, 1]],
            [1, -0.1],
            [[1, -0.3], [-0.3, 0.5]],
            [[0.25, 0.1], [0.1, 0.4]],
        )
        positions = np.array([[0, 0.1], [1, 2], [1, 0.2], [-1.3, 2], [0.3, -1]])
        actual = anchor_variance(model, positions, 3, 6)
        np.testing.assert_allclose(
            (actual.initial_variance, actual.innovation_variance, actual.min_anchors),
            literal_fit(model, positions, 3, 6),
            rtol=1e-13,
            atol=2e-16,
        )

    def test_fitted_variance_uses_first_labels_and_endpoint_only(self):
        model = fixture("G5")
        r = simulate(model, 8, 4, np.random.default_rng(927), fixed_k=12)
        s = Run(model, 4, np.vstack([r.initial[:3], r.initial[3:] + 5]), r.victims, r.births + 3)
        a, b = [evaluate(model, run, 4, 12, anchors=3) for run in [r, s]]
        self.assertEqual(a.variance, b.variance)
        self.assertNotEqual(a.total, b.total)
        self.assertEqual(a.variance, anchor_variance(model, r.initial[:3], 4, 4).variance)
        self.assertEqual(anchor_count(512), 91)
        self.assertEqual(anchor_count(2), 2)
        for m in (0, 1, 9, 2.5, True):
            with self.assertRaises(ValueError):
                evaluate(model, r, 4, 12, anchors=m)

    def test_cli_uses_full_population_for_errors(self):
        model = fixture("G0")
        r = simulate(model, 32, 2, np.random.default_rng(132), delta=0.3)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "run.npz"
            r.save(path)
            output = json.loads(
                subprocess.check_output(
                    [
                        sys.executable,
                        str(Path(__file__).with_name("evidence.py")),
                        str(path),
                        "--anchors",
                        "auto",
                    ],
                    text=True,
                )
            )
        self.assertEqual(output["event"], r.stop_index)
        self.assertEqual(output["anchors"], 23)
        self.assertEqual(output["fit_cells"], 23 * r.stop_index // 32)
        self.assertEqual(output["standard_error"], math.sqrt(output["variance"] / 32))
        self.assertEqual(output["log_standard_error"], output["standard_error"] / output["total"])


if __name__ == "__main__":
    unittest.main()
