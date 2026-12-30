"""`refute`: values that make a goal false, checked by Lean, and what is said when there are none."""

from __future__ import annotations

import contextlib
import io
import os
import tempfile
import unittest
from pathlib import Path
from unittest import mock

from leanboost import session
from leanboost.session import FileSessionPool
from leanboost.toolchain import find_lean_sysroot

DEFS = """\
def step (s x : Nat) : Nat := x - x / s

def count (d : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => step (d n) (count d n x)

def noDivisor (n : Nat) : Bool := (List.range n).all fun k => k < 2 || n % k != 0

def Big (n : Nat) : Prop := 7 ≤ n

def huge (m : Nat) : Nat := 2 ^ (48 * (2 ^ m) ^ 4)
"""


@unittest.skipUnless(find_lean_sysroot(), "needs Lean")
class TestRefute(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls._tmp = tempfile.TemporaryDirectory()
        cls.root = Path(cls._tmp.name)
        cls.file = cls.root / "R.lean"
        cls.pool = FileSessionPool(root=cls.root, max_open=1, lean_options={})

    @classmethod
    def tearDownClass(cls) -> None:
        cls.pool.close()
        cls._tmp.cleanup()

    def refute(self, statement: str, proof: str = "sorry", **kw: object) -> dict:
        """The answer for `theorem t <statement>`."""
        text = f"{DEFS}\ntheorem t {statement} := by\n  {proof}\n"
        self.file.write_text(text)
        res = self.pool.refute(self.file, "t", **kw)  # type: ignore[arg-type]
        self.assertTrue(res.get("ok"), res)
        return res

    def values(self, res: dict) -> dict[str, str]:
        return {v["name"]: v["value"] for v in res["values"]}

    def assert_false(self, statement: str, **expected: str) -> dict:
        res = self.refute(statement)
        self.assertEqual((res["status"], res["confirmed"]), ("false", True), res)
        self.assertEqual({k: v for k, v in self.values(res).items() if k in expected}, expected)
        return res

    def test_false_arithmetic(self) -> None:
        self.assert_false("(n : Nat) : n - 1 + 1 = n", n="0")
        self.assert_false("(a b : Int) (h : a * a = b * b) : a = b")
        self.assert_false("(x y z : Nat) (hx : 0 < x) (hy : 0 < y) (h : x^2 + y^2 = z^2) : z < 5", x="3", y="4", z="5")
        self.assert_false("(x y : Rat) (h : x < y) : x * x < y * y")
        self.assert_false("(p q : Prop) (h : p → q) : q → p", p="False", q="True")
        self.assert_false("(n : Nat) : ∃ k, k < n ∧ n = 2 * k", n="0")
        self.assert_false(": 2 + 2 = 5")

    def test_an_equation_with_more_than_one_solution(self) -> None:
        """A straight line through two points gives one solution of `x - 10 = 0`, but there are eleven."""
        self.assert_false("(x : Nat) (h : x - 10 = 0) : x = 10", x="0")
        self.assert_false("(x : Nat) (h : max x 5 = 5) : x = 5", x="0")
        self.assert_false("(x : Int) (h : max x 5 = 5) : 0 ≤ x")
        self.assert_false("(x : Int) (h : (x.natAbs : Int) = 5) : x = 5", x="-5")
        self.assert_false("(a b : Nat) (h : a - b = 0) (h' : b = 7) : a = 7", a="0", b="7")

    def test_an_equation_that_is_flat_far_from_zero(self) -> None:
        self.assert_false("(x a b c : Nat) (h : 900 - x = 123) : x + a * b * c < 700", x="777")
        self.assert_false("(x : Rat) (h : min x 900 = 77/13) : x < 0", x="77/13")
        self.assert_false("(x : Rat) (h : (if x < 900 then x else 900) = 77/13) : x < 0", x="77/13")

    def test_negative_numbers_and_fractions_of_the_statement(self) -> None:
        self.assert_false("(x y z : Int) (h : x * y * z = 5000) : x ≠ -50", x="-50")
        self.assert_false("(x : Int) : x * x * x ≠ -5000 * 5000 * 5000", x="-5000")
        self.assert_false("(x : Rat) : x ≠ 0.15", x="3/20")
        self.assert_false("(x : Rat) : x ≠ 3/20", x="3/20")
        self.assert_false("(x : Rat) (h : x * x = 0.0225) : x ≤ 0", x="3/20")

    def test_a_narrow_gap(self) -> None:
        self.assert_false("(x : Rat) : 0 ≤ (x - 5/8) * (x - 5/8) - 1/1000")
        self.assert_false("(x : Rat) : 0 < x * x - 27/10 * x + 1822/1000")
        self.assert_false("(x y : Rat) : 1/1000 < (x*x - 2*y) * (x*x - 2*y) + (y - 1.37) * (y - 1.37)")

    def test_every_value_is_only_said_when_the_goal_was_computed(self) -> None:
        self.assertEqual(self.refute("(x : Nat) (h : x - 10 = 3) : x = 13")["complete_to"], 2000)
        # Whether this holds is not known at any `n`: the quantifier has no bound.
        res = self.refute("(n : Nat) : 0 ≤ n ∧ ∀ k, n * k = k * n")
        self.assertEqual((res["status"], res["complete_to"]), ("none_found", None), res)

    def test_functions_of_the_file_are_run(self) -> None:
        self.assert_false("(s a b : Nat) (hs : 0 < s) : step s (a + b) = step s a + step s b")
        self.assert_false("(n : Nat) : noDivisor (n^2 + n + 41) = true")
        self.assert_false("(p : Nat) (h2 : 2 ≤ p) (hp : noDivisor p = true) : noDivisor (2^p - 1) = true", p="11")

    def test_functions_as_variables(self) -> None:
        self.assert_false("(f : Nat → Nat) (a b : Nat) (h : a ≤ b) : f a ≤ f b")
        # Lean proves the hypothesis about every `i` for the function that was found.
        res = self.assert_false("(d : Nat → Nat) (hd : ∀ i, 2 * i + 1 ≤ d i) (n x : Nat) : x ≤ count d n x")
        self.assertIn("fun", self.values(res)["d"])

    def test_true_statements_are_not_refuted(self) -> None:
        for statement in (
            "(a b : Nat) : a + b = b + a",
            "(a b q r : Nat) (hr : r < b) (h : a = q * b + r) : r = a % b",
            "(d : Nat → Nat) (n x : Nat) : count d n x ≤ x",
        ):
            self.assertEqual(self.refute(statement, budget=0.3)["status"], "none_found", statement)

    def test_every_value_up_to_a_number(self) -> None:
        self.assertGreaterEqual(self.refute("(a b : Nat) : a + b = b + a")["complete_to"], 16)

    def test_what_cannot_be_read_is_taken_for_any_number(self) -> None:
        res = self.refute("{α : Type} (xs ys : List α) (h : xs.length ≤ 3) : ys.length ≤ 3")
        self.assertEqual((res["status"], res["confirmed"]), ("not_enough", False), res)
        self.assertEqual({v["name"] for v in res["values"] if v.get("atom")}, {"xs.length", "ys.length"})

    def test_hypotheses_that_contradict_each_other(self) -> None:
        self.assertEqual(self.refute("(x y : Nat) (h : x < y) (h' : y < x) : x = 5", budget=0.3)["status"], "no_values")

    def test_a_hypothesis_that_omega_does_not_see(self) -> None:
        res = self.refute("(i j g : Nat) (h : Nat.le j i) (hg : 2 * i + 1 ≤ g) : j < g", budget=0.3)
        self.assertEqual([(h["name"], h["reads"]) for h in res["hidden"]], [("h", "j ≤ i")])
        self.assertEqual(res["proved_by"], "have h' : j ≤ i := h; omega")
        res = self.refute("(n : Nat) (h : Big n) : 5 < n", budget=0.3)
        self.assertEqual(res["proved_by"], "have h' : 7 ≤ n := h; omega")

    def test_numbers_too_large_to_write_down(self) -> None:
        """`huge 6` has 805 million binary digits: only its exponent is computed."""
        self.assert_false("(x m : Nat) (hm : 6 ≤ m) (hx : 2 ≤ x) (h : x < huge m) : x < 2 * m", m="6")
        self.assert_false("(m : Nat) (h : 6 ≤ m) : huge m ≤ m ^ 10", m="6")
        self.assertEqual(self.refute("(m : Nat) (h : 6 ≤ m) : m < huge m", budget=0.3)["status"], "none_found")

    def test_the_proof_does_not_use_the_hypotheses_themselves(self) -> None:
        """In the goal's own context `omega` would derive anything from hypotheses that cannot hold together."""
        res = self.refute("(f : Nat → Nat) (n : Nat) (h : ∀ x, f x < f x) : n = n + 1", budget=0.3)
        self.assertFalse(res["status"] == "false" and res["confirmed"], res)

    def test_inside_a_proof_and_with_an_overlay(self) -> None:
        text = f"{DEFS}\ntheorem t (a b : Nat) (h : a < b) : a ≤ b := by\n  have : a + 1 < b := by\n    sorry\n  omega\n"
        self.file.write_text("")
        line = text.split("\n").index("    sorry") + 1
        res = self.pool.refute(self.file, line, text=text)
        self.assertEqual((res["status"], self.values(res)), ("false", {"a": "0", "b": "1"}))

    def test_a_place_without_a_goal(self) -> None:
        self.file.write_text("theorem t : True := trivial\n")
        self.assertFalse(self.pool.refute(self.file, "t")["ok"])
        self.assertFalse(self.pool.refute(self.file, "missing")["ok"])


@unittest.skipUnless(find_lean_sysroot(), "needs Lean")
class TestRefuteBadFunctions(unittest.TestCase):
    """Functions of the file that take the process running them with them."""

    no_fork = "0"
    text = """\
def deep : Nat → Nat
  | 0 => 0
  | n+1 => 1 + deep n

partial def spin (n : Nat) : Nat := if n < 3 then n else spin (n + 1)

theorem fine (n : Nat) : n + deep n ≤ 5 := by sorry
theorem plain (n : Nat) : n ≤ 5 := by sorry
theorem far (n : Nat) (h : n = 1000000000) : deep n = 0 := by sorry
theorem crash (n : Nat) (h : n = 100000) : deep (n * n) = 0 := by sorry
theorem loop (n : Nat) (h : 5 ≤ n) : spin n = 0 := by sorry
"""

    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.file = Path(tmp.name) / "B.lean"
        self.file.write_text(self.text)
        env = mock.patch.dict(os.environ, {"LEANBOOST_NO_FORK": self.no_fork})
        env.start()
        self.addCleanup(env.stop)
        self.pool = FileSessionPool(root=Path(tmp.name), max_open=1, lean_options={})
        self.addCleanup(self.pool.close)

    def test_an_automatic_search_leaves_the_worker_alone(self) -> None:
        for name in ("fine", "far", "crash", "loop"):
            with self.subTest(name):
                res = self.pool.refute(self.file, name, automatic=True, timeout=3)
                self.assertTrue(res["ok"] or self.no_fork == "0", res)
        res = self.pool.refute(self.file, "plain", automatic=True)
        self.assertEqual((res["status"], res["confirmed"], res["added_cmds"]), ("false", True, 0), res)

    def test_a_search_that_ends_early_says_so(self) -> None:
        self.assertEqual(self.pool.refute(self.file, "fine")["status"], "false")
        # Not run on a billion.
        res = self.pool.refute(self.file, "far")
        self.assertEqual((res["ok"], res["status"], res["complete_to"]), (True, "no_values", None), res)
        res = self.pool.refute(self.file, "crash")
        self.assertFalse(res["ok"])
        self.assertRegex(res["error"], "ended early.*out of memory or stack")
        self.assertLess(len(res["error"]), 200)
        res = self.pool.refute(self.file, "loop", timeout=3)
        self.assertFalse(res["ok"])
        self.assertRegex(res["error"], "no answer after 3 s.*may not end")
        # The next request gets an answer.
        self.assertEqual(self.pool.refute(self.file, "plain", timeout=60)["status"], "false")


class TestRefuteBadFunctionsNoFork(TestRefuteBadFunctions):
    no_fork = "1"


class TestRefuteLines(unittest.TestCase):
    """What the command line prints."""

    def test_false(self) -> None:
        res = {"status": "false", "confirmed": True, "values": [{"name": "n", "value": "0"}]}
        self.assertEqual(session._refute_lines(res), ["FALSE at n = 0 (checked by Lean)"])
        res = {"status": "false", "confirmed": False, "unconfirmed": "why", "values": [{"name": "n", "value": "0"}]}
        self.assertEqual(session._refute_lines(res), ["FALSE, it seems, at n = 0: why"])

    def test_none_found_with_a_proof(self) -> None:
        res = {"status": "none_found", "tried": 9, "complete_to": 40, "proved_by": "omega",
               "hidden": [{"name": "h", "type": "j.le i", "reads": "j ≤ i"}]}
        self.assertEqual(session._refute_lines(res), [
            "  `h : j.le i` says `j ≤ i`, which omega and linarith may not see", "PROVED by `omega`"])
        del res["proved_by"], res["hidden"]
        self.assertEqual(session._refute_lines(res), ["NO COUNTEREXAMPLE found: 9 choices, every value up to 40"])

    def try_many(self, *extra: str, ok: bool = False) -> tuple[str, list[str]]:
        """What `try-many` prints when its tactics fail (or not), and the requests it made."""
        ops: list[str] = []

        def rpc(_sock: Path, req: dict, timeout: float) -> dict:
            ops.append(req["op"])
            if req["op"] == "refute":
                return {"ok": True, "status": "false", "confirmed": True, "values": [{"name": "n", "value": "0"}]}
            status = "proved" if ok else "error"
            return {"ok": ok, "status": status, "results": [{"index": 0, "ok": ok, "status": status, "tactic": "omega"}],
                    **({"proved_tactic": "omega", "proved_index": 0} if ok else {})}

        with tempfile.TemporaryDirectory() as tmp:
            f = Path(tmp) / "F.lean"
            f.write_text("")
            out = io.StringIO()
            with (mock.patch.object(session, "ensure_daemon", return_value=Path(tmp) / "sock"),
                  mock.patch.object(session, "_rpc", rpc), contextlib.redirect_stdout(out)):
                session.main(["try-many", str(f), "1", "omega", "--root", tmp, *extra])
        return out.getvalue(), ops

    def test_try_many_checks_a_goal_that_nothing_proves(self) -> None:
        out, ops = self.try_many()
        self.assertEqual(ops, ["try_many", "refute"])
        self.assertIn("the goal: FALSE at n = 0 (checked by Lean)", out)
        self.assertEqual(self.try_many("--no-refute")[1], ["try_many"])
        self.assertEqual(self.try_many(ok=True)[1], ["try_many"])


if __name__ == "__main__":
    unittest.main()
