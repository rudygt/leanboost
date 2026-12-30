"""Algebra keys: which statements get the same one, seen as a hypothesis that says what the goal says."""

from __future__ import annotations

import tempfile
import unittest
from pathlib import Path
from typing import Any

from leanboost.session import FileSessionPool
from leanboost.toolchain import find_lean_sysroot

VARS = "(a b c d x y : Int) (n m k : Nat)"


@unittest.skipUnless(find_lean_sysroot(), "needs Lean")
class TestAlgebraKey(unittest.TestCase):
    def goals(self, cases: list[tuple[str, str]]) -> list[dict[str, Any]]:
        """The keys of each goal, given one hypothesis `h`."""
        text = "\n".join(f"theorem t{i} {VARS} (h : {h}) : {goal} := by\n  skip\n  sorry\n"
                         for i, (h, goal) in enumerate(cases))
        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp) / "K.lean"
            f.write_text(text)
            pool = FileSessionPool(root=Path(tmp), max_open=1, lean_options={})
            self.addCleanup(pool.close)
            res = pool.steps(f)
        self.assertTrue(res.get("ok"), res)
        goals = {(s["span"][0] - 1) // 4: s["before"][0] for s in res["steps"] if s["kind"].endswith("skip")}
        self.assertEqual(sorted(goals), list(range(len(cases))))
        return [goals[i] for i in range(len(cases))]

    def check(self, cases: list[tuple[str, str]], same: bool) -> None:
        for (h, goal), g in zip(cases, self.goals(cases), strict=True):
            with self.subTest(h=h, goal=goal):
                self.assertEqual(g.get("hyp") == "h", same)

    def test_statements_that_say_the_same(self) -> None:
        self.check([
            ("a + b = c", "c = b + a"),
            ("a < b", "¬ b ≤ a"),
            ("a < b", "a + 1 ≤ b"),
            # A multiple of an equation.
            ("2 * a = 2 * b", "a = b"),
            ("2 * a = 3 * b", "6 * b - 4 * a = 0"),
            # Powers.
            ("2 ^ (n + 1) = x", "x = 2 * 2 ^ n"),
            ("(-1) ^ (2 * n) * a = x", "a = x"),
            ("(0 : Int) ^ (n + 1) = x", "0 = x"),
        ], True)

    def test_statements_that_differ(self) -> None:
        self.check([
            ("a = b", "a = c"),
            ("a = b", "a = b + 1"),
            ("x * a = x * b", "a = b"),
            # The sign matters in an inequality.
            ("a ≤ b", "b ≤ a"),
            ("a ≤ b", "-a ≤ -b"),
            # The powers of 2 have period 127 modulo 2 ^ 127 - 1.
            ("x = 2 ^ 127", "x = 1"),
            ("x = 2 ^ (n + 127)", "x = 2 ^ n"),
            # These are 1 when `n` is 0.
            ("x = 0 ^ n", "x = 0"),
            ("x = (a - a) ^ n", "x = 0"),
            ("x = 0 ^ n", "x = 0 ^ m"),
        ], False)

    def test_powers_of_minus_one(self) -> None:
        """Variables get other values in every session, and each point has an even chance to tell `(-1) ^ n` from 1."""
        cases = [(f"x = (-1) ^ (n + {i} * m)", "x = 1") for i in range(1, 41)]
        self.assertLess(sum(g.get("hyp") == "h" for g in self.goals(cases)), 8)

    def test_combinations_fit_at_every_point(self) -> None:
        [g, g2, g3] = self.goals([("a = b", "a * x = b * x"), ("a = b", "a ^ 2 - b ^ 2 = (a + b) * (b - a)"),
                                  ("a = (-1) ^ n * b", "x * a = x * b")])
        self.assertEqual(g.get("combos"), ["(x) * h"])
        self.assertFalse(g2.get("combos"))
        # A multiple of `h` is both, but `h` itself needs no combination.
        [twice, same] = self.goals([("a = b", "2 * a = 2 * b"), ("a = b", "b = a")])
        self.assertEqual((twice.get("hyp"), twice.get("combos")), ("h", ["2 * h"]))
        self.assertEqual((same.get("hyp"), same.get("combos")), ("h", None))
        self.assertFalse(g3.get("combos"))


if __name__ == "__main__":
    unittest.main()
