"""Regression checks for the deterministic G0 matched-scale response solver."""
import math
import unittest

import numpy as np
from scipy.integrate import quad

from numerical.clock_excess_quadrature import radial_cells
from numerical.scale_clock import clock_variances, holding_bounds


class ScaleClockTests(unittest.TestCase):
    def test_copy_boundary_and_half_steps(self):
        # With no attempts w_s is exp(b-s) on the terminal disk and zero elsewhere.
        for row in clock_variances(1., 12, levels=(4., .5, 2.), attempts=(0,)):
            b = row["b"]
            self.assertAlmostEqual(row["initial"], math.expm1(b), places=11)
            self.assertAlmostEqual(row["births"], math.expm1(b)-b, places=11)
            self.assertAlmostEqual(row["parent_child_excess"], 2*math.expm1(b)-2*b, places=11)
            self.assertLess(row["max_mean_error"], 1e-12)

    def test_radial_balance_and_scale(self):
        edges = np.linspace(0, .01, 161)
        widths, narrow = radial_cells(edges, .25*edges[-1])
        _, wide = radial_cells(edges, 144*edges[-1])
        for p in (narrow, wide):
            joint = widths[:, None]*p
            np.testing.assert_allclose(joint, joint.T, atol=1e-15)
            self.assertTrue(np.all(p.sum(axis=1) < 1))
        self.assertGreater(narrow[0].sum(), .9)
        self.assertLess(wide[0].sum(), .01)
        with self.assertRaises(ValueError):
            radial_cells(edges, 0.)

    def test_peak_rejection_and_geometric_floor(self):
        for sigma in (.5, 2., 12.):
            for s in (0., 2., 16.):
                peak, floor = holding_bounds(s, sigma)
                r = math.exp(-s)
                variance = sigma**2 * r
                # The squared standard proposal radius divided by two is Exp(1).
                cutoff = -math.log1p(-r)/variance if s else math.inf
                accepted = quad(lambda x: math.exp(-x)*math.exp(-variance*x), 0, cutoff)[0]
                self.assertAlmostEqual(peak, 1-accepted, places=11)
                self.assertLessEqual(floor, peak)
                self.assertAlmostEqual(floor, math.exp(-4*cutoff), places=13)
        self.assertGreater(holding_bounds(16, 12)[1]**16, .5)

    def test_changing_scale_identity_and_refinement(self):
        coarse = clock_variances(1., 12, levels=(2, 4))
        fine = clock_variances(1., 24, levels=(2, 4))
        for old, new in zip(coarse, fine, strict=True):
            self.assertLess(new["max_mean_error"], 1e-12)
            self.assertGreater(new["min_cell_stay"], 0.)
            self.assertGreater(new["parent_child_excess"], 0.)
            self.assertLess(abs(new["relative_identity_error"]),
                            .35*abs(old["relative_identity_error"]))
            self.assertAlmostEqual(new["variance"]/old["variance"], 1., delta=.002)
        self.assertAlmostEqual(fine[3]["variance_per_b"], 1.1594, delta=.0005)
        with self.assertRaises(ValueError):
            clock_variances(1., 12, levels=(.01,))
