import unittest

from shuffle import schedule


class ShuffleTests(unittest.TestCase):
    def test_module_once_and_least_visited_first(self):
        self.assertEqual(schedule(["a"] * 9 + ["b", "c"], ["c", "b", "c"], 42),
                         ["a", "b", "c"])

    def test_repeatable_order_independent_of_scan_order(self):
        paths = list("abcdefghijkl")
        self.assertEqual(schedule(paths, [], 42), schedule(reversed(paths), [], 42))
        self.assertNotEqual(schedule(paths, [], 42), schedule(paths, [], 43))

    def test_cooldown_and_exclusions_do_not_backfill(self):
        self.assertEqual(schedule(["a", "b", "c"], ["a", "b"], 42, ["c"], 1), ["a"])
        self.assertEqual(schedule(["a"], ["a"], cooldown=1), [])
        self.assertEqual(schedule(["a"], ["a"]), ["a"])
        with self.assertRaises(ValueError):
            schedule(["a"], [], cooldown=-1)
