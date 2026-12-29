import math
import unittest
from unittest.mock import patch

import numpy as np

import growing_batches as batches


class GrowingBatches(unittest.TestCase):
    def test_widths_and_ties(self):
        self.assertEqual(batches.widths(64), (1, 2, 8, 16, 32))
        self.assertEqual(batches.widths(1024), (1, 2, 32, 101, 512))
        z = np.array([[0.9, 0.9, 0.2, 0.2], [0.8, 0.8, 0.8, 0.7]])
        np.testing.assert_array_equal(batches.biggest_tie(z), [2, 3])
        dead, pool = batches.partition(z, 2, np.random.default_rng(9))
        self.assertEqual(set(dead[0]), {0, 1})
        self.assertIn(3, pool[1])
        np.testing.assert_array_equal(np.sort(np.c_[dead, pool]), [[0, 1, 2, 3]] * 2)

    def test_one_survivor_frozen_and_historical_count(self):
        initial = np.array([[[0.3, 0.0], [0.9, 0.0], [2.0, 0.0]]])
        with patch.object(batches, 'walk', side_effect=lambda seeds, *_: seeds) as walk:
            j, clock, records, tie = batches.run(initial.copy(), 2, 'redraw', np.random.default_rng(1))
        self.assertEqual(j, 1)
        np.testing.assert_array_equal(walk.call_args.args[0], initial[:, [0, 0]])
        np.testing.assert_allclose(clock, -np.log(batches.mass(initial[:, 1])))
        np.testing.assert_array_equal(tie, [1.0])
        center = batches.CUTS + (2 / 3) * np.minimum(1, 3 * batches.CUTS)
        np.testing.assert_allclose(records[0], math.sqrt(3) * (np.array([4, 3]) / 3 - center))

    def test_strict_destination_and_attempt_count(self):
        seed = np.array([[[0.1, 0.0]]])
        y = np.array([[[1.0, 0.0]]])
        rng = unittest.mock.Mock()
        rng.standard_normal.return_value = y
        np.testing.assert_equal(batches.walk(seed, batches.mass(y), 'redraw', rng), seed)
        rng.reset_mock()
        rng.random.return_value = np.zeros((1, 1))
        np.testing.assert_equal(batches.walk(seed, batches.mass(seed), 'G0', rng), seed)
        self.assertEqual(rng.standard_normal.call_count, 4)
        self.assertEqual(rng.random.call_count, 4)

    def test_ideal_log_shrinkage_and_tie_mass(self):
        rng = np.random.default_rng(226)
        n, k = 12, 4
        j, clock, _, tie = batches.run(rng.standard_normal((8192, n, 2)), k, 'ideal', rng)
        target = j * sum(1 / (n - i) for i in range(k))
        se = math.sqrt(j * sum(1 / (n - i) ** 2 for i in range(k)) / len(clock))
        self.assertLess(abs(clock.mean() - target), 5 * se)
        np.testing.assert_equal(tie, np.full(len(clock), 1 / n))

    def test_replay_and_calls(self):
        def replay():
            return [{k: v for k, v in row.items() if k != 'microseconds_per_call'}
                    for row in batches.study([16], 8, 10)]
        first = replay()
        self.assertEqual(first, replay())
        for row in first:
            attempts = 4 if row['method'] == 'G0' else 1
            self.assertEqual(row['calls'], 8 * (16 + attempts * row['batches'] * row['K']))
            self.assertAlmostEqual(row['shift_sequential'] - row['shift_log'],
                                   4 * (row['log_time'] - row['sequential_time']))
