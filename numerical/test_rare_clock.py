"""Scalar and full-response checks for the fixed Gaussian coefficient."""
import math
import unittest

import numpy as np

from numerical.clock_excess_quadrature import radial_cells
from numerical.rare_clock import coefficient, scaled_variance


class RareClockTests(unittest.TestCase):
    def test_copy_terms(self):
        np.testing.assert_allclose(coefficient(0), [1., 1.], atol=1e-13)
        b = 5
        a = math.exp(-b)
        initial, births, defect = scaled_variance(b, 0, 16)
        self.assertAlmostEqual(initial, 1-a)
        self.assertAlmostEqual(births, 1-(1+b)*a)
        self.assertLess(defect, 1e-12)

    def test_weighted_balance(self):
        widths, matrix = radial_cells(np.geomspace(1e-6, 1, 160))
        joint = widths[:, None]*matrix
        np.testing.assert_allclose(joint, joint.T, atol=1e-15)
        self.assertLess(matrix.sum(axis=1).max(), 1)

    def test_g0_peak_and_tail(self):
        for t, target in ((1, .097330), (4, .023391), (16, .005841)):
            with self.subTest(t=t):
                initial, births = coefficient(t)
                self.assertAlmostEqual(initial+births, target, places=6)
                u, v, defect = scaled_variance(16, t, 16)
                self.assertLess(defect, 1e-12)
                self.assertLess(abs(u-initial), 3e-5)
                self.assertLess(abs(v-births), 3e-5)
