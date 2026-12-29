"""Unit tests for the unified incremental `FileSessionPool` (`check`, `goals`, `try`, `lookup`)."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import tempfile
import threading
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest.mock import patch

from leanboost.places import describe
from leanboost.session import (
    BUILD_ID,
    FileSessionPool,
    _can_reuse_daemon,
    ensure_daemon,
    extract_header_info,
    lean_options_for,
    stop_daemon,
)
from leanboost.session import main as session_cli
from leanboost.lemmas import built_modules
from leanboost.toolchain import DYLIB_SUFFIX, find_lean_sysroot, lean_version, worker_lean, worker_sysroot


def _has_toolchain() -> bool:
    try:
        find_lean_sysroot()
    except Exception:
        return False
    return True


@unittest.skipUnless(_has_toolchain(), "a Lean toolchain is required")
class TestFileSession(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-session-"))
        self.pool = FileSessionPool(root=self.tmp, max_open=2, lean_options={})

    def tearDown(self) -> None:
        self.pool.close()
        shutil.rmtree(self.tmp, ignore_errors=True)

    def _lean(self, f: Path) -> list[tuple[int, str, str]]:
        """What plain `lean` reports for `f`, which a check of `f` must report too."""
        out = subprocess.run([str(find_lean_sysroot() / "bin" / "lean"), "--json", str(f)],
                             capture_output=True, text=True, check=False)
        msgs = [json.loads(line) for line in out.stdout.splitlines() if line.startswith("{")]
        return sorted((m["pos"]["line"], m["severity"], m["data"].strip()) for m in msgs)

    @staticmethod
    def _diags(res: dict) -> list[tuple[int, str, str]]:
        return sorted((d["line"], d["severity"], d["message"]) for d in res["diagnostics"])

    def test_header_after_a_comment_on_the_same_line(self) -> None:
        f = self.tmp / "Inline.lean"
        f.write_text("/- c -/ import Init import Init.Core\n\ntheorem t : True := trivial\n", encoding="utf-8")
        res = self.pool.check(f)
        self.assertFalse(res.get("header_changed"), res)
        self.assertTrue(res["ok"], res)
        self.assertEqual(self._diags(res), self._lean(f))

    def test_incremental_check_goals_try_and_lookup(self) -> None:
        mod_file = self.tmp / "Sample.lean"
        mod_file.write_text(
            "module\n\n"
            "public import Init\n\n"
            "public def addTwo (n : Nat) : Nat := n + 2\n\n"
            "public theorem mid_thm (a b : Nat) : a + b = b + a := by\n"
            "  sorry\n\n"
            "public theorem end_thm (n : Nat) : addTwo n = n + 2 := by\n"
            "  rfl\n",
            encoding="utf-8",
        )

        # 1. Initial check (clean except sorry warning when warningAsError=false)
        r1 = self.pool.check(mod_file)
        self.assertTrue(r1["ok"], r1)
        self.assertGreaterEqual(r1.get("added_cmds", 0), 2, r1)

        # 2. An unchanged re-check elaborates nothing new
        r1_again = self.pool.check(mod_file)
        self.assertEqual(r1_again.get("added_cmds"), 0, r1_again)
        self.assertEqual(r1_again["diagnostics"], r1["diagnostics"])

        # 3. Edit ONLY the bottom theorem to have an error -> reuses prefix checkpoints (`added_cmds == 0`)
        mod_file.write_text(
            "module\n\n"
            "public import Init\n\n"
            "public def addTwo (n : Nat) : Nat := n + 2\n\n"
            "public theorem mid_thm (a b : Nat) : a + b = b + a := by\n"
            "  omega\n\n"
            "public theorem end_thm (n : Nat) : addTwo n = n + 3 := by\n"
            "  rfl\n",
            encoding="utf-8",
        )
        r_bad = self.pool.check(mod_file)
        self.assertFalse(r_bad["ok"])
        self.assertTrue(any(d["severity"] == "error" and d["line"] >= 10 for d in r_bad["diagnostics"]), r_bad)

        # 4. Mid-file `goals` and `try` even while `end_thm` below line 8 is broken!
        mod_file.write_text(
            "module\n\n"
            "public import Init\n\n"
            "public def addTwo (n : Nat) : Nat := n + 2\n\n"
            "public theorem mid_thm (a b : Nat) : a + b = b + a := by\n"
            "  sorry\n\n"
            "public theorem broken_below : 1 = 2 := by\n"
            "  rfl\n",
            encoding="utf-8",
        )
        g = self.pool.goals(mod_file, 8)
        self.assertTrue(g["ok"], g)
        self.assertTrue(any("a + b = b + a" in s for s in g["goals_before"]), g)

        # Try partial tactic (`intro` / `have`) -> leaves open goal (`status == "ok"`)
        t_step = self.pool.try_tactic(mod_file, 8, "have h : a + 0 = a := Nat.add_zero a")
        self.assertTrue(t_step["ok"], t_step)
        self.assertEqual(t_step["status"], "ok")
        self.assertEqual(len(t_step["goals_after"]), 1)
        self.assertIn("h : a + 0 = a", t_step["goals_after"][0])

        # Try closing tactic (`omega`) -> `status == "proved"` and file on disk is untouched!
        t_prove = self.pool.try_tactic(mod_file, 8, "omega")
        self.assertTrue(t_prove["ok"], t_prove)
        self.assertEqual(t_prove["status"], "proved")
        self.assertIn("sorry", mod_file.read_text(encoding="utf-8"))

        # Try invalid tactic -> `status == "error"`
        t_err = self.pool.try_tactic(mod_file, 8, "exact 42")
        self.assertFalse(t_err["ok"])
        self.assertEqual(t_err["status"], "error")

        # Try sorry smuggling -> rejected (`status == "error"`, not `"proved"`)
        t_sorry = self.pool.try_tactic(mod_file, 8, "sorry")
        self.assertFalse(t_sorry["ok"], t_sorry)
        self.assertEqual(t_sorry["status"], "error")

        # Try infinite-loop tactic bomb -> killed at timeout, parent stays healthy!
        t_loop = self.pool.try_tactic(mod_file, 8, "sleep 5000", timeout=0.6)
        self.assertFalse(t_loop["ok"])
        self.assertEqual(t_loop["status"], "timeout")

        # Confirm warm parent survived the timeout kill cleanly
        t_after = self.pool.try_tactic(mod_file, 8, "omega")
        self.assertTrue(t_after["ok"], t_after)
        self.assertEqual(t_after["status"], "proved")

        # 5. Statement keys for lookup reuse the warm `module` worker (no 2nd worker spawned)
        self.assertEqual(len(self.pool.status()["workers"]), 1)
        k1 = self.pool.statement_key("(x y : Nat) : x + y = y + x", imports=("Init",))
        k2 = self.pool.statement_key("∀ {a b : Nat}, a + b = b + a", imports=("Init",))
        self.assertTrue(k1["ok"] and k2["ok"], (k1, k2))
        self.assertEqual(k1["norm_key"], k2["norm_key"])
        self.assertEqual(len(self.pool.status()["workers"]), 1)
        self.assertFalse(self.pool.statement_key("(x : Nat) : x = x + 1 +", imports=("Init",))["ok"])

        # Confirm `norm_key` from the reused `module` worker matches a plain non-module worker identically
        plain_pool = FileSessionPool(root=self.tmp, max_open=1, lean_options={})
        try:
            k_plain = plain_pool.statement_key("(x y : Nat) : x + y = y + x", imports=("Init",))
            self.assertTrue(k_plain["ok"], k_plain)
            self.assertEqual(k1["norm_key"], k_plain["norm_key"])
        finally:
            plain_pool.close()

    def test_goals_and_try_take_a_declaration_by_name(self) -> None:
        f = self.tmp / "ByName.lean"
        f.write_text(
            "namespace A\n\n"
            "theorem two (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n"
            "  constructor\n"
            "  · sorry\n"
            "  · sorry\n\n"
            "theorem bad (n : Nat) : n + 0 = n := by\n"
            "  have h : n = n := rfl\n"
            "  exact h.nope\n\n"
            "theorem short (n : Nat) : 0 + n = n := by\n"
            "  have h : n = n := rfl\n\n"
            "theorem fine (p : Prop) (hp : p) : p := by\n"
            "  exact hp\n\n"
            "theorem term : True := sorry\n\n"
            "theorem mixed : True ∧ True := by\n"
            "  exact ⟨sorry, by sorry⟩\n\n"
            "mutual\n"
            "theorem m1 (a : Nat) : a = a := by\n  rfl\n"
            "theorem m2 (b : Nat) : b = b := by\n  sorry\n"
            "end\n\n"
            "end A\n", encoding="utf-8")

        def at(res: dict) -> tuple:
            self.assertTrue(res.get("ok"), res)
            return res["decl"], res["place"], res["line"], res["col"]

        g = self.pool.goals(f, "two")
        self.assertEqual(at(g), ("A.two", "sorry", 5, 4))
        self.assertEqual((g["sorry"], g["sorries"]), (1, [[5, 4], [6, 4]]))
        self.assertTrue(g["goals_before"][0].endswith("⊢ p"), g)
        self.assertEqual(describe(g), "A.two, sorry 1 of 2 (others at 6:4)")
        g = self.pool.goals(f, "A.two", sorry=2)
        self.assertEqual(at(g), ("A.two", "sorry", 6, 4))
        self.assertTrue(g["goals_before"][0].endswith("⊢ q"), g)
        self.assertEqual(at(self.pool.goals(f, "bad")), ("A.bad", "first error", 10, 2))
        self.assertEqual(at(self.pool.goals(f, "fine")), ("A.fine", "first tactic", 16, 2))
        self.assertEqual(at(self.pool.goals(f, "mixed")), ("A.mixed", "sorry", 21, 19))
        g = self.pool.goals(f, "m2")  # Lean reads the `mutual` block as one command
        self.assertEqual(at(g), ("A.m2", "sorry", 27, 2))
        self.assertTrue(g["goals_before"][0].endswith("⊢ b = b"), g)
        self.assertEqual(at(self.pool.goals(f, "m1")), ("A.m1", "first tactic", 25, 2))

        for name, sorry, why in (("short", None, "unsolved goals"), ("term", None, "write `by sorry`"),
                                 ("mixed", 1, "write `by sorry`"), ("two", 3, "has 2 `sorry`, no number 3"),
                                 ("twoo", None, "did you mean A.two (line 3)?"), ("sorry", None, "several `sorry`")):
            res = self.pool.goals(f, name, sorry=sorry)
            self.assertFalse(res["ok"], (name, res))
            self.assertIn(why, res["error"], name)

        t = self.pool.try_tactic(f, "two", "exact hq", sorry=2)
        self.assertEqual((at(t), t["status"]), (("A.two", "sorry", 6, 4), "proved"), t)
        t = self.pool.try_many(f, "two", ["exact hq", "exact hp"])
        self.assertEqual((at(t), t["proved_tactic"]), (("A.two", "sorry", 5, 4), "exact hp"), t)
        self.assertEqual(self.pool.try_many(f, "nope", ["rfl"])["results"], [])

        # The name still finds the proof after an edit above it moved every line.
        f.write_text("-- one\n-- two\n" + f.read_text(encoding="utf-8"), encoding="utf-8")
        self.assertEqual(at(self.pool.goals(f, "two", sorry=2)), ("A.two", "sorry", 8, 4))

    def test_try_knows_the_lemmas_made_of_proofs_in_earlier_steps(self) -> None:
        # `by omega` inside `w[i]'(by omega)` becomes a lemma `aux._proof_1`, which later goals mention.
        f = self.tmp / "TryAux.lean"
        f.write_text(
            "theorem aux (w : List Nat) (i j : Nat) (h : i < w.length) (hj : j < i) : w[i] + w[j] = w[j] + w[i] := by\n"
            "  have : w[i]'(by omega) + w[j]'(by omega) = w[j]'(by omega) + w[i]'(by omega) := by\n"
            "    exact Nat.add_comm _ _\n"
            "  exact this\n",
            encoding="utf-8",
        )
        for line, tactic in ((3, "exact Nat.add_comm _ _"), (3, "omega"), (4, "exact this"), (4, "omega")):
            res = self.pool.try_tactic(f, line, tactic)
            self.assertEqual((res["status"], res["proof_status"]), ("proved", "Completed"), (line, tactic, res))
        self.assertEqual(self.pool.try_tactic(f, 3, "exact Nat.mul_comm _ _")["status"], "error")

    def test_try_accepts_semicolon_and_multiline_tactic_sequences(self) -> None:
        f = self.tmp / "TrySeq.lean"
        f.write_text(
            "theorem seq1 (a b : Nat) : a + b = b + a := by\n"
            "  sorry\n",
            encoding="utf-8",
        )
        # Semicolon-chained closing sequence (like the prompt example `simp [hx]; ring`)
        t_semi = self.pool.try_tactic(f, 2, "have h : a + 0 = a := Nat.add_zero a; omega")
        self.assertTrue(t_semi["ok"], t_semi)
        self.assertEqual(t_semi["status"], "proved", t_semi)

        # Semicolon-chained partial sequence leaves expected hypotheses in goal state
        t_part = self.pool.try_tactic(
            f, 2, "have h1 : a + 0 = a := Nat.add_zero a; have h2 : b + 0 = b := Nat.add_zero b"
        )
        self.assertTrue(t_part["ok"], t_part)
        self.assertEqual(t_part["status"], "ok", t_part)
        self.assertIn("h1 : a + 0 = a", t_part["goals_after"][0])
        self.assertIn("h2 : b + 0 = b", t_part["goals_after"][0])

        # Multi-line indented tactic sequence closing goal
        t_multi = self.pool.try_tactic(f, 2, "have h : a + 0 = a := by\n  simp\nomega")
        self.assertTrue(t_multi["ok"], t_multi)
        self.assertEqual(t_multi["status"], "proved", t_multi)

        # Error on the second line of a multi-line tactic sequence reports at file line 3
        t_err = self.pool.try_tactic(f, 2, "have h : a + 0 = a := Nat.add_zero a\nexact foo")
        self.assertFalse(t_err["ok"], t_err)
        self.assertEqual(t_err["status"], "error", t_err)
        self.assertTrue(any("foo" in d["message"] and d["line"] == 3 for d in t_err["diagnostics"]), t_err)

        # Out-of-range line reports the last command's line range
        t_oob = self.pool.try_tactic(f, 99, "omega")
        self.assertFalse(t_oob["ok"], t_oob)
        self.assertIn("last command spans lines", t_oob.get("error", ""), t_oob)

        # Linters are silenced during try trials (unused hypothesis produces no warning)
        t_quiet = self.pool.try_tactic(f, 2, "have unused_h : True := trivial; omega")
        self.assertTrue(t_quiet["ok"], t_quiet)
        self.assertEqual(t_quiet["status"], "proved", t_quiet)
        self.assertEqual(t_quiet.get("diagnostics"), [], t_quiet)

    def test_try_accepts_block_copied_with_file_indentation(self) -> None:
        f = self.tmp / "TryIndent.lean"
        f.write_text(
            "theorem ind1 (a b : Nat) : a + b = b + a := by\n"
            "  sorry\n",
            encoding="utf-8",
        )
        # Copied out of the file: a bare first line, the rest at the proof's own two-space indent.
        copied = self.pool.try_tactic(f, 2, "have h : a + 0 = a := by simp\n  omega")
        self.assertTrue(copied["ok"], copied)
        self.assertEqual(copied["status"], "proved", copied)

        # Errors in such a block land on file positions, on the first line too.
        first = self.pool.try_tactic(f, 2, "exact foo\n  omega")
        self.assertTrue(any("foo" in d["message"] and (d["line"], d["col"]) == (2, 8) for d in first["diagnostics"]), first)
        second = self.pool.try_tactic(f, 2, "have h : a + 0 = a := by simp\n  exact foo")
        self.assertTrue(any("foo" in d["message"] and (d["line"], d["col"]) == (3, 8) for d in second["diagnostics"]), second)

    def test_try_reads_a_nested_block_relative_to_its_first_line(self) -> None:
        f = self.tmp / "TryNested.lean"
        f.write_text("theorem nest (p : Prop) (hp : p) : p := by\n  sorry\n", encoding="utf-8")
        # The second line is indented as much as the proof, but it is the inside of the `by` that ends the first.
        nested = self.pool.try_tactic(f, 2, "have h0 : True := by\n  trivial")
        self.assertEqual(nested["status"], "ok", nested)
        self.assertIn("h0 : True", nested["goals_after"][0])
        self.assertEqual(self.pool.try_tactic(f, 2, "have h0 : True := by\n  trivial\nexact hp")["status"], "proved")

    def test_try_fails_like_the_file_when_a_term_inside_fails(self) -> None:
        """`rw ... at *` skips a location whose rewrite throws, but a term that fails to elaborate is logged, as in
        a file, so the tactic fails rather than rewriting the other locations."""
        f = self.tmp / "TryAtStar.lean"
        src = ("theorem star (a b c : Int) (h : 30 ∣ (a + b + c)) : 30 ∣ (a + b + c) := by\n"
               "  have aux := h\n  obtain ⟨k, hk⟩ := aux\n  sorry\n")
        f.write_text(src, encoding="utf-8")
        tac = "rw [show c = 30 * k - a - b by omega] at *"
        tried = self.pool.try_tactic(f, 4, tac)
        self.assertEqual(tried["status"], "error", tried)
        self.assertTrue(any("omega could not prove the goal" in d["message"] for d in tried["diagnostics"]), tried)
        # The file says the same.
        f.write_text(src.replace("  sorry\n", f"  {tac}\n  all_goals sorry\n"), encoding="utf-8")
        self.assertIn((4, "error"), {(line, sev) for line, sev, _ in self._lean(f)})

    def test_check_reports_sorry_of_a_declaration_realized_in_a_later_proof(self) -> None:
        """`simp [f]` makes `f`'s equation lemmas on first use. Built from a definition that failed, they use
        `sorry`, and Lean reports that through the command's snapshot tasks, not its message log."""
        f = self.tmp / "Realized.lean"
        f.write_text("def f (n : Nat) : Nat :=\n  match n with\n  | 0 => missing\n  | n + 1 => n\n\n"
                     "theorem t : f 1 = 0 := by simp [f]\n", encoding="utf-8")
        res = self.pool.check(f)
        self.assertIn((6, "warning", "declaration uses `sorry`"), self._diags(res), res)
        self.assertEqual(self._diags(res), self._lean(f))

    def test_check_stops_reporting_at_max_errors_as_lean_does(self) -> None:
        """Lean reports the 101st error as "maximum number of errors … reached" and nothing after it. The limit is
        the one the file starts with: a `set_option maxErrors` inside the file does not move it."""
        f = self.tmp / "ManyErrors.lean"
        body = "".join(f"theorem e{i} : False := missing{i}\n" for i in range(105))
        f.write_text("set_option maxErrors 1000\n\ntheorem w : True := by sorry\n\n" + body + "\n#check Nat\n",
                     encoding="utf-8")
        res = self.pool.check(f)
        diags = self._diags(res)
        self.assertEqual(diags, self._lean(f))
        self.assertEqual(sum(1 for d in diags if d[1] == "error"), 101, diags[-3:])
        self.assertIn((105, "error", "maximum number of errors (100; from option `maxErrors`) reached, exiting"), diags)
        f.write_text(f.read_text(encoding="utf-8") + "theorem later : False := missing_later\n", encoding="utf-8")
        res = self.pool.check(f)
        self.assertEqual(self._diags(res), self._lean(f))

    def test_check_reports_what_a_command_prints_as_lean_does(self) -> None:
        """Output written while a command elaborates (Mathlib's linarith uses `dbg_trace`) is an information message
        at the command's start in `lean`, stdout and stderr alike."""
        f = self.tmp / "Prints.lean"
        f.write_text("import Lean\nopen Lean Elab Tactic\n\n"
                     "elab \"shout\" : tactic => do\n  IO.eprintln \"to stderr\"\n  IO.println \"to stdout\"\n\n"
                     "theorem t : True := by\n  shout\n  trivial\n", encoding="utf-8")
        res = self.pool.check(f)
        self.assertTrue(res["ok"], res)
        self.assertIn((8, "information", "to stderr\nto stdout"), self._diags(res), res)
        self.assertEqual(self._diags(res), self._lean(f))

    def test_check_runs_module_linters_at_the_end_of_the_file(self) -> None:
        """Lean 4.36 runs module linters, such as Mathlib's `missingEnd`, after the end-of-file command."""
        from leanboost.toolchain import lean_version

        sysroot = find_lean_sysroot()
        if tuple(int(x) for x in lean_version(sysroot).split("-")[0].split(".")[:2]) < (4, 36):
            self.skipTest("module linters start with Lean 4.36")
        proj = self.tmp / "lintproj"
        (proj / "Proj").mkdir(parents=True)
        (proj / "lean-toolchain").write_text(sysroot.name.replace("---", ":").replace("--", "/") + "\n")
        (proj / "lakefile.toml").write_text('name = "proj"\n[[lean_lib]]\nname = "Proj"\n')
        (proj / "Proj/Lint.lean").write_text(
            "import Lean\nopen Lean Elab Command\n\n"
            "def endLinter : ModuleLinter where run _ := do\n"
            "  if (← getScopes).length > 1 then logWarning \"unclosed scope\"\n\n"
            "initialize addModuleLinter endLinter\n")
        path = {"PATH": f"{sysroot / 'bin'}:{os.environ['PATH']}"}
        subprocess.run(["lake", "build", "Proj.Lint"], cwd=proj, env={**os.environ, **path}, check=True, capture_output=True)
        f = proj / "Proj/Open.lean"
        f.write_text("import Proj.Lint\n\nnamespace Foo\n\ntheorem t : True := trivial\n", encoding="utf-8")
        plain = subprocess.run(["lake", "env", "lean", "--json", str(f)], cwd=proj, env={**os.environ, **path},
                               capture_output=True, text=True, check=False)
        expected = sorted((m["pos"]["line"], m["severity"], m["data"].strip())
                          for m in map(json.loads, plain.stdout.splitlines()))
        self.assertTrue(any("unclosed scope" in m for _, _, m in expected), plain)
        with patch.dict(os.environ, path):
            pool = FileSessionPool(root=proj, max_open=1)
            try:
                first = pool.check(f)
                # After an edit too, where the parent reuses the commands before it.
                f.write_text(f.read_text() + "\ntheorem u : True := trivial\n", encoding="utf-8")
                edited = pool.check(f)
                f.write_text(f.read_text() + "\nend Foo\n", encoding="utf-8")
                closed = pool.check(f)
            finally:
                pool.close()
        self.assertEqual(self._diags(first), expected)
        self.assertTrue(any("unclosed scope" in d["message"] for d in edited["diagnostics"]), edited)
        self.assertFalse(any("unclosed scope" in d["message"] for d in closed["diagnostics"]), closed)

    def test_check_builds_imports_whose_olean_is_missing(self) -> None:
        """Lake copies cached outputs into `.lake/build` only when a build asks, so a checkout can lack an
        import's `.olean`. The check builds the file's imports and answers for the file, not with follow-on
        errors. Lean names only the first `.olean` it cannot load, so one build must restore all of them."""
        sysroot = find_lean_sysroot()
        name = sysroot.name.replace("---", ":").replace("--", "/")
        proj = self.tmp / "proj"
        (proj / "Proj").mkdir(parents=True)
        (proj / "lean-toolchain").write_text(name + "\n")
        (proj / "lakefile.toml").write_text('name = "proj"\n[[lean_lib]]\nname = "Proj"\n')
        (proj / "Proj/A.lean").write_text("def Proj.base : Nat := 1\n")
        (proj / "Proj/B.lean").write_text("import Proj.A\ndef Proj.top : Nat := Proj.base + 1\n")
        (proj / "Proj/X.lean").write_text("def Proj.x : Nat := 3\n")
        (proj / "Proj/C.lean").write_text("import Proj.B\nimport Proj.X\ntheorem t : Proj.top + Proj.x = 5 := rfl\n")
        path = {"PATH": f"{sysroot / 'bin'}:{os.environ['PATH']}"}
        subprocess.run(["lake", "build", "Proj.C"], cwd=proj, env={**os.environ, **path}, check=True, capture_output=True)
        # Lean stops at A (C imports B imports A) and never gets to X, a direct import.
        oleans = [proj / f".lake/build/lib/lean/Proj/{m}.olean" for m in ("A", "X")]
        for olean in oleans:
            olean.unlink()
        with patch.dict(os.environ, path):
            pool = FileSessionPool(root=proj, max_open=2)
            try:
                r = pool.check(proj / "Proj/C.lean")
            finally:
                pool.close()
            self.assertTrue(r["ok"], r)
            self.assertEqual(r["built_imports"], ["Proj.A", "Proj.B", "Proj.X"])
            self.assertTrue(all(olean.is_file() for olean in oleans))

            # An import that does not build is reported once, with Lake's own error.
            (proj / "Proj/A.lean").write_text("def Proj.base : Nat := oops\n")
            oleans[0].unlink()
            pool = FileSessionPool(root=proj, max_open=2)
            try:
                r = pool.goals(proj / "Proj/C.lean", 3)
                c = pool.check(proj / "Proj/C.lean")
            finally:
                pool.close()
        self.assertIn("`lake build Proj.A Proj.B Proj.X` failed", r.get("error") or "", r)
        self.assertFalse(c["ok"])
        self.assertEqual(len(c["diagnostics"]), 1, c)
        self.assertIn("Proj.A has no build outputs", c["diagnostics"][0]["message"])
        self.assertIn("oops", c["diagnostics"][0]["message"])

    def _abc_project(self) -> tuple[Path, dict[str, str]]:
        """Proj.C imports Proj.B, which imports Proj.A; all three built."""
        sysroot = find_lean_sysroot()
        name = sysroot.name.replace("---", ":").replace("--", "/")
        proj = self.tmp / "proj"
        (proj / "Proj").mkdir(parents=True)
        (proj / "lean-toolchain").write_text(name + "\n")
        (proj / "lakefile.toml").write_text('name = "proj"\n[[lean_lib]]\nname = "Proj"\n')
        (proj / ".gitignore").write_text(".lake\n")
        (proj / "Proj/A.lean").write_text("def Proj.base : Nat := 1\n")
        (proj / "Proj/B.lean").write_text("import Proj.A\ndef Proj.top : Nat := Proj.base + 1\n")
        (proj / "Proj/C.lean").write_text("import Proj.B\ntheorem t : Proj.top = 2 := rfl\n")
        path = {"PATH": f"{sysroot / 'bin'}:{os.environ['PATH']}"}
        subprocess.run(["lake", "build", "Proj.C"], cwd=proj, env={**os.environ, **path}, check=True, capture_output=True)
        return proj, path

    def test_lemmas_made_on_demand_for_an_import_are_not_shared_between_files(self) -> None:
        """Lean names such a lemma, like an equation of an imported `match`, after the module that asked for it. With
        one that another file asked for, it panicked: "duplicate normalized declaration name"."""
        proj, path = self._abc_project()
        (proj / "Proj/A.lean").write_text(
            "def run : Nat → Option Nat\n  | 0 => some 0\n  | n + 1 => (run n).bind fun k => some (k + 1)\n\n"
            "def pick (n : Nat) : Nat := match n with | 0 => 1 | 5 => 2 | k + 1 => k\n")
        subprocess.run(["lake", "build", "Proj.A"], cwd=proj, env={**os.environ, **path}, check=True, capture_output=True)
        simp = "theorem {0}1 : run 1 = some 1 := by simp [run]\ntheorem {0}2 : pick 3 = 2 := by simp [pick]\n"
        split = "theorem {0}3 (n : Nat) : pick n = pick n := by\n  unfold pick\n  split <;> rfl\n"
        with patch.dict(os.environ, path):
            pool = FileSessionPool(root=proj, max_open=1)
            try:
                for name, text in (("X", simp + split), ("Y", split + simp), ("Z", simp), ("X", split + simp)):
                    f = proj / f"Proj/{name}.lean"
                    f.write_text("import Proj.A\n\n" + text.format(name.lower()), encoding="utf-8")
                    res = pool.check(f)
                    self.assertTrue(res["ok"], res)
                    self.assertEqual(res["diagnostics"], [], name)
            finally:
                pool.close()

    def test_check_rebuilds_imports_edited_since_their_olean(self) -> None:
        """Lean loads an import's `.olean` without comparing it with the source, so after an edit to an
        imported module the check rebuilds it first instead of answering with the old declarations."""
        proj, path = self._abc_project()
        c = proj / "Proj/C.lean"
        with patch.dict(os.environ, path):
            pool = FileSessionPool(root=proj, max_open=2)
            try:
                first = pool.check(c)
                (proj / "Proj/A.lean").write_text("def Proj.base : Nat := 2\ndef Proj.extra : Nat := 5\n")
                c.write_text("import Proj.B\ntheorem t : Proj.top = 3 := rfl\ntheorem u : Proj.extra = 5 := rfl\n")
                edited = pool.check(c)
                again = pool.check(c)
                # Building A alone leaves B compiled against the old A.
                (proj / "Proj/A.lean").write_text("def Proj.base : Nat := 2\ndef Proj.extra : Nat := 6\n")
                subprocess.run(["lake", "build", "Proj.A"], cwd=proj, check=True, capture_output=True)
                c.write_text("import Proj.B\ntheorem u : Proj.extra = 6 := rfl\n")
                partial = pool.check(c)
                (proj / "Proj/A.lean").write_text("def Proj.base : Nat := oops\n")
                broken = pool.goals(c, 2)
                broken_check = pool.check(c)
            finally:
                pool.close()
        self.assertTrue(first["ok"], first)
        self.assertNotIn("built_imports", first)
        self.assertTrue(edited["ok"], edited)
        self.assertEqual(edited["built_imports"], ["Proj.A", "Proj.B"])
        self.assertTrue(again["ok"], again)
        self.assertNotIn("built_imports", again)
        self.assertTrue(partial["ok"], partial)
        self.assertEqual(partial["built_imports"], ["Proj.B"])
        # The failed build deletes A's outputs, so the next check builds again instead of using the warm header.
        for r, reason in ((broken, "changed since its `.olean` was built"), (broken_check, "has no build outputs")):
            self.assertFalse(r["ok"], r)
            self.assertIn(f"Proj.A {reason}", r["error"])
            self.assertIn("`lake build Proj.A Proj.B` failed", r["error"])
            self.assertIn("oops", r["error"])
        self.assertEqual([d["message"] for d in broken_check["diagnostics"]], [broken_check["error"]])

    def test_imports_built_for_another_file_restart_a_warm_header_too(self) -> None:
        """The header's key covers direct imports only: a worker that loaded a transitive import before it was
        rebuilt elsewhere (`build_imports`, another file's check) must not answer with the old one."""
        proj, path = self._abc_project()
        c, d = proj / "Proj/C.lean", proj / "Proj/D.lean"
        d.write_text("import Proj.B\nimport Proj.A\ntheorem t : Proj.top = 2 := rfl\n")
        with patch.dict(os.environ, path):
            pool = FileSessionPool(root=proj, max_open=2)
            restarts: list[bool] = []
            real = pool._run_on_file

            def run(p, payload, timeout, force_restart, stream=None):
                restarts.append(force_restart)
                return real(p, payload, timeout, force_restart, stream)

            pool._run_on_file = run
            try:
                self.assertTrue(pool.check(c)["ok"] and pool.check(d)["ok"])
                (proj / "Proj/A.lean").write_text("def Proj.base : Nat := 2\n")
                for file in (c, d):
                    file.write_text(file.read_text().replace("= 2", "= 3"))
                with patch.object(pool, "_lake_build", wraps=pool._lake_build) as build:
                    self.assertTrue(pool.build_imports([c, d])["ok"])
                    results = [pool.check(file) for file in (c, d, c, d)]
                    build.assert_called_once()
            finally:
                pool.close()
        self.assertEqual([r["diagnostics"] for r in results], [[]] * 4)
        self.assertEqual(restarts, [False, False, True, True, False, False])

    def test_after_a_checkout_lake_confirms_old_oleans_once(self) -> None:
        """An `.olean` written before the checkout last moved may have been built from other sources, so
        Lake confirms it before the first check that imports it. The build cache restores `.olean`s with
        their own old times: once Lake has confirmed a module, its old-looking `.olean` is trusted until a
        source is edited."""
        proj, path = self._abc_project()
        git = ["git", "-c", "user.name=t", "-c", "user.email=t@example.com"]
        for args in (["init", "-q"], ["add", "-A"], ["commit", "-qm", "one"], ["commit", "-qm", "two", "--allow-empty"]):
            subprocess.run([*git, *args], cwd=proj, check=True, capture_output=True)
        subprocess.run([*git, "checkout", "-q", "--detach", "HEAD~1"], cwd=proj, check=True, capture_output=True)
        for olean in (proj / ".lake/build/lib/lean/Proj").glob("*.olean"):
            os.utime(olean, (1_000_000_000, 1_000_000_000))
        c = proj / "Proj/C.lean"
        with patch.dict(os.environ, path):
            pool = FileSessionPool(root=proj, max_open=2)
            try:
                checked_out = pool.check(c)
                confirmed = pool.check(c)
                a = proj / "Proj/A.lean"
                a.write_text("def Proj.base : Nat := 2\n")
                later = time.time() + 5  # past the reflog's whole second
                os.utime(a, (later, later))
                c.write_text("import Proj.B\ntheorem t : Proj.top = 3 := rfl\n")
                edited = pool.check(c)
                again = pool.check(c)
            finally:
                pool.close()
        self.assertTrue(checked_out["ok"], checked_out)
        self.assertEqual(checked_out["built_imports"], ["Proj.A", "Proj.B"])
        self.assertTrue(confirmed["ok"], confirmed)
        self.assertNotIn("built_imports", confirmed)
        self.assertTrue(edited["ok"], edited)
        self.assertEqual(edited["built_imports"], ["Proj.A", "Proj.B"])
        self.assertTrue(again["ok"], again)
        self.assertNotIn("built_imports", again)

    def test_check_rebuilds_imports_a_checkout_changed_under_their_olean(self) -> None:
        """Git writes the files of the commit it checks out, so a module the checkout changed looks
        unedited, yet its `.olean` is the previous commit's. (A new Mathlib pin does the same to every
        module of the package, with no source of it changed.) The check rebuilds such imports instead of
        answering with the old declarations."""
        proj, path = self._abc_project()  # built with `Proj.base = 1`
        git = ["git", "-c", "user.name=t", "-c", "user.email=t@example.com"]
        for args in (["init", "-q"], ["add", "-A"], ["commit", "-qm", "one"]):
            subprocess.run([*git, *args], cwd=proj, check=True, capture_output=True)
        (proj / "Proj/A.lean").write_text("def Proj.base : Nat := 2\n")
        (proj / "Proj/C.lean").write_text("import Proj.B\ntheorem t : Proj.top = 3 := rfl\n")
        for args in (["commit", "-qam", "two"], ["checkout", "-q", "--detach", "HEAD~1"], ["checkout", "-q", "--detach", "HEAD@{1}"]):
            subprocess.run([*git, *args], cwd=proj, check=True, capture_output=True)
        self.assertIn("base : Nat := 2", (proj / "Proj/A.lean").read_text())
        with patch.dict(os.environ, path):
            pool = FileSessionPool(root=proj, max_open=2)
            try:
                r = pool.check(proj / "Proj/C.lean")
            finally:
                pool.close()
        self.assertTrue(r["ok"], r)  # against the old `.olean`s: `Proj.top = 3` does not hold by `rfl`
        self.assertEqual(r["built_imports"], ["Proj.A", "Proj.B"])

    def test_check_and_index_find_a_path_dependency(self) -> None:
        """`require dep from "../dep"`: Lake builds such a dependency where it is, not under `.lake/packages`."""
        sysroot = find_lean_sysroot()
        name = sysroot.name.replace("---", ":").replace("--", "/")
        dep, proj = self.tmp / "dep", self.tmp / "proj"
        (dep / "Dep").mkdir(parents=True)
        (proj / "Proj").mkdir(parents=True)
        for d in (dep, proj):
            (d / "lean-toolchain").write_text(name + "\n")
        (dep / "lakefile.toml").write_text('name = "dep"\n[[lean_lib]]\nname = "Dep"\n')
        (dep / "Dep/Basic.lean").write_text("theorem Dep.two : 1 + 1 = 2 := rfl\n")
        (proj / "lakefile.toml").write_text(
            'name = "proj"\n\n[[require]]\nname = "dep"\npath = "../dep"\n\n[[lean_lib]]\nname = "Proj"\n')
        (proj / "Proj/Use.lean").write_text("import Dep.Basic\ntheorem Proj.use : 1 + 1 = 2 := Dep.two\n")
        path = {"PATH": f"{sysroot / 'bin'}:{os.environ['PATH']}"}
        subprocess.run(["lake", "build", "Proj.Use"], cwd=proj, env={**os.environ, **path}, check=True, capture_output=True)
        self.assertFalse((proj / ".lake/packages/dep").exists())
        with patch.dict(os.environ, path):
            pool = FileSessionPool(root=proj, max_open=1)
            try:
                r = pool.check(proj / "Proj/Use.lean")
            finally:
                pool.close()
        self.assertTrue(r["ok"], r)
        self.assertIn(("Dep.Basic", "dep"), {(m.module, m.package) for m in built_modules(proj)})

    def test_check_builds_imports_when_the_package_has_no_build_outputs(self) -> None:
        """With no outputs under the package's prefix at all, Lean says "unknown module prefix" instead of
        naming a module; the check builds the file's own imports, not the whole library."""
        proj, path = self._abc_project()
        git = ["git", "-c", "user.name=t", "-c", "user.email=t@example.com"]
        for args in (["init", "-q"], ["add", "-A"], ["commit", "-qm", "one"], ["commit", "-qm", "two", "--allow-empty"]):
            subprocess.run([*git, *args], cwd=proj, check=True, capture_output=True)
        subprocess.run([*git, "checkout", "-q", "--detach", "HEAD~1"], cwd=proj, check=True, capture_output=True)
        shutil.rmtree(proj / ".lake/build/lib/lean/Proj")
        with patch.dict(os.environ, path):
            pool = FileSessionPool(root=proj, max_open=2)
            try:
                r = pool.check(proj / "Proj/C.lean")
            finally:
                pool.close()
        self.assertTrue(r["ok"], r)
        self.assertEqual(r["built_imports"], ["Proj.B"])
        self.assertTrue((proj / ".lake/build/lib/lean/Proj/A.olean").is_file())

    def test_native_meta_code_of_a_module_import_sees_its_runtime_constants(self) -> None:
        """Lean sets some constants that native `meta` code reads (here, the boxed `' '` that the compiler
        hoists out of `spaces`) only in the import's `runtime_initialize_*`, and skips that initializer for
        a non-`meta` import into a module. A worker that loads the import's native code runs it before the
        import's `meta_initialize_*`, or `meta` code reads NULL and the worker crashes: while importing
        (`threeSpaces` is computed by the `meta` initializer) or later (the `spaces%` macro)."""
        if worker_lean() == "slean":
            self.skipTest("native libraries are not loaded on slean")
        sysroot = find_lean_sysroot()
        name = sysroot.name.replace("---", ":").replace("--", "/")
        proj = self.tmp / "nat"
        proj.mkdir()
        (proj / "lean-toolchain").write_text(name + "\n")
        (proj / "lakefile.toml").write_text(
            'name = "nat"\n[[lean_lib]]\nname = "Gen"\nprecompileModules = true\n[[lean_lib]]\nname = "Use"\n')
        (proj / "Gen.lean").write_text(
            "module\n\npublic meta import Lean\n\npublic section\n\n"
            "meta def spaces (n : Nat) : String := String.ofList ((List.range n).map (fun _ => ' '))\n\n"
            "meta def threeSpaces : String := spaces 3\n\n"
            'syntax (name := spacesTerm) "spaces% " num : term\n\n'
            "macro_rules\n  | `(spaces% $n) => pure (Lean.Syntax.mkStrLit (spaces n.getNat))\n")
        use = proj / "Use.lean"
        use.write_text('module\n\nimport Gen\n\nexample : spaces% 3 = "   " := rfl\n')
        path = {"PATH": f"{sysroot / 'bin'}:{os.environ['PATH']}"}
        subprocess.run(["lake", "build", "Gen", "Gen:shared"], cwd=proj, env={**os.environ, **path}, check=True,
                       capture_output=True)
        (lib,) = (proj / ".lake/build/lib").glob(f"lib*Gen*{DYLIB_SUFFIX}")
        with patch.dict(os.environ, {**path, "LEANBOOST_NATIVE_PRELOAD": str(lib)}):
            pool = FileSessionPool(root=proj, max_open=1)
            try:
                r = pool.check(use)
            finally:
                pool.close()
        self.assertTrue(r.get("native_preloaded"), r)
        self.assertTrue(r["ok"], r)
        self.assertEqual(r["diagnostics"], [], r)

    def test_try_kernel_check_accepts_hypotheses_with_solved_universe_levels(self) -> None:
        f = self.tmp / "TryLevels.lean"
        # `h`'s type keeps the universe metavariable of `Sort _`, solved to 1 only after the binder is added.
        f.write_text(
            "theorem lvl1 (a : Nat) : a = a := by\n"
            "  have h (n : Nat) : (fun (α : Sort _) (x : α) => x) Nat n = n := fun _ => rfl\n"
            "  sorry\n",
            encoding="utf-8",
        )
        res = self.pool.try_tactic(f, 3, "have := h a; rfl")
        self.assertEqual(res["status"], "proved", res)
        self.assertEqual(res["proof_status"], "Completed", res)

    def test_lookup_sees_the_files_declarations_as_they_are_on_disk(self) -> None:
        """No check needed first, and never a declaration the file no longer has."""
        for name, header in (("LocalMod.lean", "module\n\npublic import Init\n\n@[expose] public "),
                             ("LocalPlain.lean", "import Init\n\n")):
            f = self.tmp / name
            f.write_text(f"{header}def myPlusSeven (n : Nat) : Nat := n + 7\n\ntheorem extra : True := trivial\n",
                         encoding="utf-8")
            first = self.pool.statement_key("(n : Nat) : myPlusSeven n = n + 7", imports=("Init",), file_path=f)
            self.assertTrue(first["ok"], (name, first))
            self.assertTrue(first["used_file_env"], (name, first))
            f.write_text(f.read_text(encoding="utf-8").replace("myPlusSeven", "yourPlusSeven"), encoding="utf-8")
            old = self.pool.statement_key("(n : Nat) : myPlusSeven n = n + 7", imports=("Init",), file_path=f)
            new = self.pool.statement_key("(n : Nat) : yourPlusSeven n = n + 7", imports=("Init",), file_path=f)
            self.assertFalse(old["ok"], (name, old))
            self.assertTrue(new["ok"], (name, new))

    def test_module_files_whose_imports_differ_only_in_public_keep_a_worker_each(self) -> None:
        """A worker answers `header_changed` to a header whose imports differ in `public`, `meta` or `all`, so
        such files must not share workers: each check would restart the workers of both."""
        a, b = self.tmp / "PubImport.lean", self.tmp / "PrivImport.lean"
        a.write_text("module\n\npublic import Init\n\npublic theorem a_thm : 1 + 1 = 2 := rfl\n", encoding="utf-8")
        b.write_text("module\n\nimport Init\n\npublic theorem b_thm : 2 + 2 = 4 := rfl\n", encoding="utf-8")
        for f in (a, b):
            first = self.pool.check(f)
            self.assertTrue(first["ok"], first)
            self.assertTrue(first["cold_parent"], first)
        for f in (a, b):
            again = self.pool.check(f)
            self.assertTrue(again["ok"], again)
            self.assertFalse(again["cold_parent"], again)
            self.assertEqual(again["added_cmds"], 0, again)
        self.assertEqual(len(self.pool.status()["workers"]), 2)

    def test_lookup_first_boots_module_worker_and_sees_local_defs(self) -> None:
        mod_file = self.tmp / "LocalDef.lean"
        mod_file.write_text(
            "module\n\n"
            "public import Init\n\n"
            "@[expose] public def myLocalPlusSeven (n : Nat) : Nat := n + 7\n\n"
            "public theorem local_helper (n : Nat) : myLocalPlusSeven n = n + 7 := rfl\n",
            encoding="utf-8",
        )
        # 1. Calling lookup BEFORE check boots a `module` worker (enabling importArts)
        lk0 = self.pool.statement_key("(a b : Nat) : a + b = b + a", imports=("Init",), file_path=mod_file)
        self.assertTrue(lk0["ok"], lk0)
        self.assertEqual(len(self.pool.status()["workers"]), 1)
        w = self.pool._pool.workers()[0][1]
        self.assertTrue(w.ready_info.get("is_module"), w.ready_info)

        # 2. Subsequent check reuses that exact same worker (cold_parent == False, still 1 worker)
        r = self.pool.check(mod_file)
        self.assertTrue(r["ok"], r)
        self.assertFalse(r["cold_parent"], r)
        self.assertEqual(len(self.pool.status()["workers"]), 1)

        # 3. Lookup referencing `myLocalPlusSeven` defined in `mod_file` succeeds via cached file env
        lk_local = self.pool.statement_key(
            "(n : Nat) : myLocalPlusSeven n = n + 7",
            imports=("Init",),
            file_path=mod_file,
        )
        self.assertTrue(lk_local["ok"], lk_local)
        self.assertTrue(lk_local.get("used_file_env"), lk_local)
        self.assertEqual(len(self.pool.status()["workers"]), 1)

    def test_error_after_cached_prefix_is_reported(self) -> None:
        f = self.tmp / "Mid.lean"
        good = (
            "theorem a1 : 1 + 1 = 2 := rfl\n\n"
            "theorem a2 (n : Nat) : n + 0 = n := rfl\n\n"
            "theorem a3 (n : Nat) : 0 + n = n := by simp\n\n"
            "theorem a4 : True := trivial\n"
        )
        f.write_text(good, encoding="utf-8")
        self.assertTrue(self.pool.check(f)["ok"])
        f.write_text(good.replace("n + 0 = n := rfl", "n + 0 = n + 1 := rfl"), encoding="utf-8")
        bad = self.pool.check(f)
        self.assertFalse(bad["ok"], bad)
        self.assertEqual({d["line"] for d in bad["diagnostics"] if d["severity"] == "error"}, {3}, bad)
        f.write_text(good, encoding="utf-8")
        self.assertTrue(self.pool.check(f)["ok"])

    def test_parse_errors_are_reported_as_lean_reports_them(self) -> None:
        cases = {
            "StrayFirst": "not_a_command 1 2\n\ntheorem a : True := trivial\n\ntheorem b : True := trivial\n",
            "StrayMid": "theorem a : True := trivial\n\nnot_a_command 1 2\n\ntheorem b : True := trivial\n",
            "StrayLast": "theorem a : True := trivial\n\nnot_a_command 1 2\n",
            "OpenTerm": "theorem a : True := trivial\n\ntheorem c : True := (\n\ntheorem b : True := trivial\n",
        }
        for name, text in cases.items():
            with self.subTest(name):
                f = self.tmp / f"{name}.lean"
                f.write_text(text, encoding="utf-8")
                lean = self._lean(f)
                self.assertEqual([sev for _, sev, _ in lean], ["error"], lean)
                res = self.pool.check(f)
                self.assertEqual(self._diags(res), lean)
                self.assertFalse(res["ok"], res)

    def test_parse_error_after_cached_prefix_is_reported(self) -> None:
        f = self.tmp / "WarmParse.lean"
        good = (
            "theorem s1 : 1 + 1 = 2 := rfl\n\n"
            "theorem s2 (n : Nat) : n + 0 = n := rfl\n\n"
            "theorem s3 (n : Nat) : 0 + n = n := by simp\n\n"
            "theorem s4 : True := trivial\n"
        )
        f.write_text(good, encoding="utf-8")
        self.assertTrue(self.pool.check(f)["ok"])
        edits = {
            "open term mid-file": good.replace("n + 0 = n := rfl", "n + 0 = n := ("),
            "stray identifier mid-file": good.replace("theorem s3", "not_a_command 1 2\n\ntheorem s3"),
            "open term in the last command": good.replace("True := trivial", "True := ("),
        }
        for name, text in edits.items():
            with self.subTest(name):
                f.write_text(text, encoding="utf-8")
                lean = self._lean(f)
                self.assertEqual([sev for _, sev, _ in lean], ["error"], lean)
                res = self.pool.check(f)
                self.assertGreaterEqual(res.get("cached_cmds", 0), 1, res)
                self.assertEqual(self._diags(res), lean)
                f.write_text(good, encoding="utf-8")
                self.assertTrue(self.pool.check(f)["ok"])

    def test_files_of_one_header_are_checked_at_once_by_workers_of_their_own(self) -> None:
        pool = FileSessionPool(root=self.tmp, max_open=1, replicas=2, lean_options={})
        self.addCleanup(pool.close)
        timed = "import Init\n\n#eval IO.monoMsNow\n\n#eval IO.sleep 1500\n\n#eval IO.monoMsNow\n"
        files = [self.tmp / "Overlap1.lean", self.tmp / "Overlap2.lean"]
        for f in files:
            f.write_text(timed, encoding="utf-8")
        results: dict[Path, dict] = {}
        threads = [threading.Thread(target=lambda f=f: results.__setitem__(f, pool.check(f))) for f in files]
        for t in threads:
            t.start()
        for t in threads:
            t.join(120)
        spans = []
        for f in files:
            self.assertTrue(results[f]["ok"], results[f])
            spans.append([int(d["message"]) for d in results[f]["diagnostics"] if d["severity"] == "information"])
        self.assertLess(max(s for s, _ in spans), min(e for _, e in spans), spans)  # the two sleeps overlapped
        self.assertEqual(len(pool.status()["workers"]), 2)

    def test_proof_only_edit_reuses_later_commands(self) -> None:
        f = self.tmp / "Splice.lean"
        base = (
            "theorem p1 : 1 + 1 = 2 := rfl\n\n"
            "theorem p2 (n : Nat) : n + 0 = n := by\n  simp\n\n"
            "theorem p3 (n : Nat) : 0 + n = n := by simp\n\n"
            "theorem p4 : (2 : Nat) = 3 := rfl\n\n"
            "theorem p5 : True := trivial\n"
        )
        f.write_text(base, encoding="utf-8")
        cold = self.pool.check(f)
        self.assertEqual({d["line"] for d in cold["diagnostics"] if d["severity"] == "error"}, {8}, cold)

        # The proof of p2 grows by two lines: p3 and p4 are reused and p4's error moves down two lines.
        longer = base.replace("  simp\n", "  have h : n + 0 = n := by\n    simp\n  exact h\n")
        f.write_text(longer, encoding="utf-8")
        res = self.pool.check(f)
        self.assertGreaterEqual(res.get("reused_cmds", 0), 2, res)
        self.assertEqual({d["line"] for d in res["diagnostics"] if d["severity"] == "error"}, {10}, res)

        # A broken proof keeps the statement, so later commands are still reused.
        broken = base.replace("  simp\n", "  exact foo\n")
        f.write_text(broken, encoding="utf-8")
        res = self.pool.check(f)
        self.assertGreaterEqual(res.get("reused_cmds", 0), 2, res)
        self.assertEqual({d["line"] for d in res["diagnostics"] if d["severity"] == "error"}, {4, 8}, res)

        # A changed statement re-elaborates everything after it.
        restated = base.replace("theorem p2 (n : Nat) : n + 0 = n", "theorem p2 (n : Nat) : 0 + n + 0 = n")
        f.write_text(restated, encoding="utf-8")
        res = self.pool.check(f)
        self.assertEqual(res.get("reused_cmds"), 0, res)

    def test_a_proof_edit_re_elaborates_later_commands_that_can_see_proofs(self) -> None:
        """`#print axioms` reads a proof, so a proof edit above it must not keep its old result."""
        f = self.tmp / "SeesProofs.lean"
        base = (
            "theorem r1 : True := True.intro\n\n"
            "theorem r2 (n : Nat) : 0 + n = n := by simp\n\n"
            "/-- info: 'r1' does not depend on any axioms -/\n"
            "#guard_msgs in\n#print axioms r1\n"
        )
        f.write_text(base, encoding="utf-8")
        first = self.pool.check(f)
        self.assertTrue(first["ok"], first)
        # Same statement, but the proof now uses an axiom.
        f.write_text(base.replace(":= True.intro", ":= Classical.choice ⟨True.intro⟩"), encoding="utf-8")
        warm = self.pool.check(f)
        fresh_pool = FileSessionPool(root=self.tmp, max_open=1, lean_options={})
        try:
            fresh = fresh_pool.check(f)
        finally:
            fresh_pool.close()
        self.assertFalse(fresh["ok"], fresh)
        self.assertEqual(warm.get("reused_cmds"), 0, warm)
        key = lambda r: sorted((d["line"], d["severity"], d["message"]) for d in r["diagnostics"])  # noqa: E731
        self.assertEqual(key(warm), key(fresh))

    def test_a_proof_edit_reuses_later_notation3_commands(self) -> None:
        """Mathlib's `notation3` only elaborates a term, as a declaration does, so a proof edit above it
        keeps the reuse. A stand-in command of the same syntax kind stands for Mathlib's here."""
        f = self.tmp / "Notation3.lean"
        base = (
            "namespace Mathlib.Notation3\n"
            "syntax (name := notation3) \"notation3 \" str \" => \" term : command\n"
            "macro_rules | `(notation3 $s => $t) => `(notation $s:str => $t)\n"
            "end Mathlib.Notation3\n\n"
            "theorem n1 : True := True.intro\n\n"
            "notation3 \"TT\" => True\n\n"
            "theorem n2 : TT := trivial\n\n"
            "theorem n3 : TT := trivial\n"
        )
        f.write_text(base, encoding="utf-8")
        self.assertTrue(self.pool.check(f)["ok"])
        f.write_text(base.replace(":= True.intro", ":= by\n  trivial"), encoding="utf-8")
        res = self.pool.check(f)
        self.assertTrue(res["ok"], res)
        self.assertGreaterEqual(res.get("reused_cmds", 0), 2, res)

    def test_a_tactic_that_runs_a_program_works_in_a_request(self) -> None:
        """Requests run in forks of the worker, and from Lean 4.38 on starting a process needs the thread of
        libuv's event loop, which a fork does not inherit."""
        if lean_version(find_lean_sysroot()).startswith("4.37."):
            self.skipTest("known to hang on Lean 4.37, whose event loop a fork cannot start again")
        f = self.tmp / "Program.lean"
        # The solver `bv_decide` runs, which is only in the toolchain's `bin`.
        run = '(run_tac discard <| IO.Process.output {cmd := "cadical", args := #["--version"]})'
        f.write_text("import Lean\nopen Lean Elab Tactic\n\ntheorem s : True := by\n  sorry\n", encoding="utf-8")
        self.assertTrue(self.pool.check(f)["ok"])
        res = self.pool.try_many(f, 5, [f"({run}; trivial)", "omega"], timeout=20.0, stop_on_proved=False)
        self.assertEqual(res["results"][0]["status"], "proved", res)
        f.write_text(f.read_text().replace("sorry", f"{run}\n  trivial"), encoding="utf-8")
        self.assertTrue(self.pool.check(f, timeout=20.0)["ok"])

    def test_a_fork_while_a_thread_starts_does_not_hang(self) -> None:
        """A tactic's process, forked while a thread of the request's process registered with mimalloc, got a lock that
        nothing released, so a program it ran was never waited for. That hit 2-3 % of such requests on Lean 4.38: this
        many miss it about once in twenty runs."""
        if lean_version(find_lean_sysroot()).startswith("4.37."):
            self.skipTest("known to hang on Lean 4.37, whose event loop a fork cannot start again")
        run = '((run_tac discard <| IO.Process.output {cmd := "true"}); trivial)'
        failed: list[dict] = []

        def requests(i: int) -> None:
            root = self.tmp / f"s{i}"
            root.mkdir()
            f = root / "Program.lean"
            f.write_text("import Lean\nopen Lean Elab Tactic\n\ntheorem s : True := by\n  sorry\n", encoding="utf-8")
            pool = FileSessionPool(root=root, max_open=1, lean_options={})
            try:
                for _ in range(30):
                    res = pool.try_many(f, 5, [run], timeout=10.0)
                    if failed or res["results"][0]["status"] != "proved":
                        failed.append(res)
                        return
            finally:
                pool.close()

        with ThreadPoolExecutor(max_workers=4) as ex:
            list(ex.map(requests, range(4)))
        self.assertEqual(failed, [])

    def test_the_interface_after_an_edit_that_adds_internal_constants_matches_a_fresh_elaboration(self) -> None:
        """A proof edit can add internal constants: `omega`'s `_proof_1`, a `native_decide` axiom, an
        auxiliary lemma that a later, unchanged theorem then shares through the auxiliary-lemma cache. The
        reused later states do not have them, so the interface must report what a fresh elaboration does."""
        cases = {
            "omega": (
                "theorem a1 (x : Nat) (h : x > 3) : x ≠ 2 := fun e => absurd h (e ▸ by decide)\n\n"
                "theorem a2 : True := trivial\n\ntheorem a3 : True := trivial\n",
                ":= fun e => absurd h (e ▸ by decide)", ":= by omega", {"a1"}),
            "native_decide": (
                "theorem a1 : 2 + 2 = 4 := rfl\n\ntheorem a2 : 2 + 2 = 4 := a1\n\ntheorem a3 : True := trivial\n",
                "a1 : 2 + 2 = 4 := rfl", "a1 : 2 + 2 = 4 := by native_decide", {"a1", "a2"}),
            "shared auxiliary lemma": (
                "theorem a1 : ∀ x : Nat, x = x := by\n  exact fun x => rfl\n\n"
                "theorem a2 : True := trivial\n\n"
                "theorem a3 : ∀ x : Nat, x = x := by\n  as_aux_lemma =>\n    intro x; rfl\n\n"
                "theorem a4 : True := trivial\n",
                "exact fun x => rfl",
                "as_aux_lemma =>\n    intro x; exact Classical.byContradiction fun h => h rfl", {"a1", "a3"}),
        }

        def axioms(iface: dict) -> dict[str, list[str]]:
            self.assertTrue(iface.get("ok"), iface)
            return {d["name"]: d["axioms"] for d in iface["declarations"] if d["name"].startswith("a")}

        for label, (base, old, new, gained) in cases.items():
            with self.subTest(label):
                f = self.tmp / f"Internals{len(label)}.lean"
                f.write_text(base, encoding="utf-8")
                if label == "native_decide" and tuple(
                        int(x) for x in lean_version(find_lean_sysroot()).split("-")[0].split(".")[:2]) >= (4, 38):
                    base = "set_option trustEvalAsAxioms true\n\n" + base  # 4.38 refuses native_decide without it
                    f.write_text(base, encoding="utf-8")
                before = axioms(self.pool.interface(f))
                f.write_text(base.replace(old, new), encoding="utf-8")
                self.assertTrue(self.pool.check(f).get("ok"))
                warm = axioms(self.pool.interface(f))
                fresh_pool = FileSessionPool(root=self.tmp, max_open=1, lean_options={})
                try:
                    fresh = axioms(fresh_pool.interface(f))
                finally:
                    fresh_pool.close()
                self.assertEqual(warm, fresh)
                self.assertEqual({n for n in fresh if fresh[n] != before[n]}, gained, fresh)

    def test_the_interface_after_proof_edits_reuses_later_commands_and_reports_current_axioms(self) -> None:
        """After a proof edit the interface reuses the later commands, whose states still hold the old proof,
        and still reports each theorem's current axioms, through the theorems that use the edited one. A second
        edit further down, made on those reused states, keeps the axioms of both edits."""
        f = self.tmp / "InterfaceSplice.lean"
        base = (
            "axiom myAx : True\n\n"
            "theorem a1 : True := True.intro\n\n"
            "theorem a2 : True := a1\n\n"
            "theorem a3 (n : Nat) : 0 + n = n := Nat.zero_add n\n\n"
            "theorem a4 : True := (fun _ _ => trivial) a2 (a3 0)\n\n"
            "theorem a5 : True := trivial\n"
        )

        def axioms(iface: dict) -> dict[str, list[str]]:
            self.assertTrue(iface.get("ok"), iface)
            return {d["name"]: d["axioms"] for d in iface["declarations"] if d["name"].startswith("a")}

        f.write_text(base, encoding="utf-8")
        self.assertEqual(axioms(self.pool.interface(f)), {"a1": [], "a2": [], "a3": [], "a4": [], "a5": []})

        first = base.replace("a1 : True := True.intro", "a1 : True := Classical.choice ⟨True.intro⟩")
        f.write_text(first, encoding="utf-8")
        self.assertGreaterEqual(self.pool.check(f).get("reused_cmds", 0), 1)
        res = self.pool.interface(f)
        self.assertEqual(res.get("added_cmds"), 0, res)  # every command's state is reused
        choice = ["Classical.choice"]
        self.assertEqual(axioms(res), {"a1": choice, "a2": choice, "a3": [], "a4": choice, "a5": []})

        second = first.replace(":= Nat.zero_add n", ":= (fun _ => Nat.zero_add n) myAx")
        f.write_text(second, encoding="utf-8")
        self.assertGreaterEqual(self.pool.check(f).get("reused_cmds", 0), 1)
        res = self.pool.interface(f)
        self.assertEqual(res.get("added_cmds"), 0, res)
        both = ["Classical.choice", "myAx"]
        self.assertEqual(axioms(res), {"a1": choice, "a2": choice, "a3": ["myAx"], "a4": both, "a5": []})

    def _reused_after_proof_edit(self, name: str) -> tuple[Path, str, int]:
        """Check three theorems, then edit the first proof: the check reuses the later commands, whose
        states still hold the old proof. Returns the file, its text and the number of reused commands."""
        f = self.tmp / f"{name}.lean"
        base = (
            "theorem r1 : True := True.intro\n\n"
            "theorem r2 (n : Nat) : 0 + n = n := by simp\n\n"
            "theorem r3 : True := trivial\n"
        )
        f.write_text(base, encoding="utf-8")
        self.assertTrue(self.pool.check(f)["ok"])
        edited = base.replace(":= True.intro", ":= Classical.choice ⟨True.intro⟩")
        f.write_text(edited, encoding="utf-8")
        res = self.pool.check(f)
        self.assertGreaterEqual(res.get("reused_cmds", 0), 1, res)
        return f, edited, res["reused_cmds"]

    def test_commands_that_see_proofs_do_not_run_on_states_reused_after_a_proof_edit(self) -> None:
        no_axioms = "\n/-- info: 'r1' does not depend on any axioms -/\n#guard_msgs in\n#print axioms r1\n"
        r4 = "\ntheorem r4 : True := trivial\n"
        r5 = "\ntheorem r5 : True := trivial\n"
        later_edits = {
            "Appended": lambda text: [text + no_axioms],
            "AppendedAfterBlind": lambda text: [text + r4, text + r4 + no_axioms],
            "AppendedAfterTwoBlind": lambda text: [text + r4 + r5, text + r4 + r5 + no_axioms],
            "AppendedAfterParseError": lambda text: [text + "\ntheorem r4 : True := (\n" + no_axioms],
            "Replaced": lambda text: [text.replace("theorem r3 : True := trivial\n", no_axioms.lstrip("\n"))],
        }
        for name, texts in later_edits.items():
            with self.subTest(name):
                f, edited, _ = self._reused_after_proof_edit(name)
                for text in texts(edited):
                    f.write_text(text, encoding="utf-8")
                    lean = self._lean(f)
                    self.assertEqual(self._diags(self.pool.check(f)), lean)
                self.assertIn("'r1' depends on axioms: [Classical.choice]", [msg for _, _, msg in lean], lean)

    def test_blind_command_added_after_a_proof_edit_keeps_the_reused_commands(self) -> None:
        f, edited, reused = self._reused_after_proof_edit("StillReused")
        f.write_text(edited + "\ntheorem r4 : True := trivial\n", encoding="utf-8")
        res = self.pool.check(f)
        self.assertTrue(res["ok"], res)
        self.assertGreaterEqual(res["cached_cmds"], 1 + reused, res)

    def test_goals_runs_a_command_that_sees_proofs_on_an_up_to_date_state(self) -> None:
        f, edited, _ = self._reused_after_proof_edit("GoalsSeesProofs")
        f.write_text(edited + "\n#print axioms r1\n", encoding="utf-8")
        lean = self._lean(f)
        self.assertEqual([msg for _, _, msg in lean], ["'r1' depends on axioms: [Classical.choice]"])
        self.assertEqual(self._diags(self.pool.goals(f, 7)), lean)
        again = self.pool.goals(f, 7)
        self.assertEqual((again["added_cmds"], again["target_cached"]), (0, True), again)

    def test_goals_on_a_failing_command_is_cached_when_the_check_elaborated_it_again(self) -> None:
        f, edited, _ = self._reused_after_proof_edit("TargetKept")
        # r4 is elaborated on the reused states, then again once the unfinished r5 needs up-to-date ones.
        later = edited + "\ntheorem r4 (n : Nat) : n = n + 1 := by\n  simp\n\ntheorem r5 : True := (\n"
        f.write_text(later, encoding="utf-8")
        self.assertEqual(self._diags(self.pool.check(f)), self._lean(f))
        goals = self.pool.goals(f, 8)
        self.assertEqual((goals["ok"], goals["target_cached"]), (True, True), goals)

    def _proof_edit_above_a_command_without_checkpoint(self, name: str) -> Path:
        """`goals` at the last command, which sees proofs, leaves it without a checkpoint. The first proof
        is then edited: every command that has a checkpoint is blind, so they can be reused."""
        f = self.tmp / f"{name}.lean"
        base = (
            "theorem g1 : True := True.intro\n\n"
            "theorem g2 (n : Nat) : 0 + n = n := by\n  simp\n\n"
            "theorem g3 : True := trivial\n\n"
            "#print axioms g1\n"
        )
        f.write_text(base, encoding="utf-8")
        self.pool.goals(f, 8)
        f.write_text(base.replace(":= True.intro", ":= Classical.choice ⟨True.intro⟩"), encoding="utf-8")
        return f

    def test_check_elaborates_reused_commands_again_before_a_command_that_sees_proofs(self) -> None:
        f = self._proof_edit_above_a_command_without_checkpoint("CheckFirst")
        res = self.pool.check(f)
        self.assertEqual(self._diags(res), self._lean(f))
        self.assertEqual((res["cached_cmds"], res["added_cmds"], res["reused_cmds"]), (0, 3, 0), res)

    def test_goals_below_a_proof_edit_reuses_commands_above_one_that_sees_proofs(self) -> None:
        f = self._proof_edit_above_a_command_without_checkpoint("GoalsFirst")
        goals = self.pool.goals(f, 4)
        self.assertEqual((goals["ok"], goals["reused_cmds"]), (True, 2), goals)
        res = self.pool.check(f)
        self.assertEqual(self._diags(res), self._lean(f))
        self.assertEqual((res["cached_cmds"], res["added_cmds"], res["reused_cmds"]), (1, 2, 0), res)

    def test_goal_before_a_cached_proof_observer_reuses_the_safe_prefix(self) -> None:
        f = self.tmp / "GoalBeforeObserver.lean"
        base = (
            "theorem r1 : True := True.intro\n\n"
            "theorem r2 : True := trivial\n\n"
            "theorem r3 : True := by\n  trivial\n\n"
            "#print axioms r1\n\n"
            "theorem r4 : True := trivial\n"
        )
        f.write_text(base, encoding="utf-8")
        checked = self.pool.check(f)
        self.assertTrue(checked["ok"], checked)
        self.assertGreaterEqual(checked["added_cmds"], 4, checked)

        f.write_text(base.replace("True.intro", "Classical.choice ⟨True.intro⟩", 1), encoding="utf-8")
        goal = self.pool.goals(f, 6)
        self.assertTrue(goal["ok"], goal)
        self.assertEqual(goal.get("reused_cmds"), 2, goal)

        checked = self.pool.check(f)
        self.assertEqual(self._diags(checked), self._lean(f))
        self.assertIn("'r1' depends on axioms: [Classical.choice]", [d["message"] for d in checked["diagnostics"]])

    def test_proof_edit_that_adds_or_drops_aux_lemmas_reuses_later_commands(self) -> None:
        f = self.tmp / "SpliceAux.lean"
        base = (
            "theorem q1 (a b : Nat) (h : a ≤ b) : a < b + 1 := by\n  grind\n\n"
            "theorem q2 (n : Nat) : 0 + n = n := by simp\n\n"
            "theorem q3 : (2 : Nat) = 3 := rfl\n\n"
            "theorem q4 : True := trivial\n"
        )
        f.write_text(base, encoding="utf-8")
        self.pool.check(f)
        # `grind` adds `q1._proof_1_1`; the broken proof adds none, and the fixed one adds it back.
        fixed = base.replace("  grind\n", "  -- fixed\n  grind\n")
        for text, errors in [(base.replace("  grind\n", "  exact foo\n"), {2, 6}), (fixed, {7})]:
            f.write_text(text, encoding="utf-8")
            res = self.pool.check(f)
            self.assertGreaterEqual(res.get("reused_cmds", 0), 2, res)
            self.assertEqual({d["line"] for d in res["diagnostics"] if d["severity"] == "error"}, errors, res)

    def test_edit_of_an_older_version_reuses_that_version(self) -> None:
        f = self.tmp / "Versions.lean"
        base = (
            "theorem v1 : 1 + 1 = 2 := rfl\n\n"
            "theorem v2 (n : Nat) : n + 0 = n := by\n  simp\n\n"
            "theorem v3 (n : Nat) : 0 + n = n := by simp\n\n"
            "theorem v4 : (2 : Nat) = 3 := rfl\n\n"
            "theorem v5 : True := trivial\n"
        )
        f.write_text(base, encoding="utf-8")
        self.pool.check(f)
        f.write_text(base.replace("theorem v2", "example : True := trivial\n\ntheorem v2"), encoding="utf-8")
        self.pool.check(f)
        # The example is reverted and v2's proof edited before the next check: the engine last saw the
        # text with the example, and still holds the older version's suffix.
        f.write_text(base.replace("  simp\n", "  exact foo\n"), encoding="utf-8")
        res = self.pool.check(f)
        self.assertGreaterEqual(res.get("reused_cmds", 0), 2, res)
        self.assertEqual({d["line"] for d in res["diagnostics"] if d["severity"] == "error"}, {4, 8}, res)

    def test_last_command_is_elaborated_after_the_check_answers(self) -> None:
        f = self.tmp / "Tail.lean"
        base = (
            "theorem w1 (n : Nat) : n + 0 = n := by\n  simp\n\n"
            "theorem w2 (a b : Nat) : a + b = b + a := by\n  omega\n"
        )
        f.write_text(base, encoding="utf-8")
        first = self.pool.check(f)
        self.assertEqual(first.get("child_steps"), 2, first)
        # The parent elaborates the last command after answering, while an agent reads the result.
        time.sleep(0.2)
        goals = self.pool.goals(f, 5)
        self.assertTrue(goals["ok"] and goals.get("target_cached"), goals)
        f.write_text(base.replace("  simp\n", "  simp only [Nat.add_zero]\n"), encoding="utf-8")
        res = self.pool.check(f)
        self.assertTrue(res["ok"], res)
        self.assertEqual((res.get("reused_cmds"), res.get("child_steps")), (1, 1), res)

    def test_try_reports_tactic_errors_at_file_positions_and_goals_are_cached(self) -> None:
        f = self.tmp / "TryErr.lean"
        f.write_text("theorem t1 (a b : Nat) : a + b = b + a := by\n  sorry\n", encoding="utf-8")
        first = self.pool.goals(f, 2)
        self.assertTrue(first["ok"], first)
        again = self.pool.goals(f, 2)
        self.assertTrue(again.get("target_cached"), again)
        res = self.pool.try_tactic(f, 2, "exact foo")
        self.assertEqual(res["status"], "error", res)
        self.assertTrue(any("foo" in d["message"] and d["line"] == 2 for d in res["diagnostics"]), res)
        res = self.pool.try_tactic(f, 2, "rw [Nat.mul_comm]")
        self.assertEqual(res["status"], "error", res)
        self.assertTrue(res["diagnostics"], res)

    def test_project_options_turn_linter_warnings_into_errors(self) -> None:
        f = self.tmp / "Lint.lean"
        f.write_text("theorem lint1 (h : 1 = 1) : True := trivial\n", encoding="utf-8")
        plain = self.pool.check(f)
        self.assertTrue(plain["ok"], plain)
        self.assertTrue(any("not explicitly referenced" in d["message"] for d in plain["diagnostics"]), plain)
        strict = FileSessionPool(root=self.tmp, max_open=1, lean_options={"warningAsError": "true"})
        try:
            res = strict.check(f)
        finally:
            strict.close()
        self.assertFalse(res["ok"], res)
        self.assertTrue(any(d["severity"] == "error" and "not explicitly referenced" in d["message"] for d in res["diagnostics"]), res)

    def test_slow_prefix_command_times_out_and_parent_restarts(self) -> None:
        f = self.tmp / "Slow.lean"
        f.write_text("theorem s1 : True := by\n  sleep 5000\n  trivial\n\ntheorem s2 : True := trivial\n", encoding="utf-8")
        res = self.pool.check(f, timeout=1.0)
        self.assertEqual(res.get("status"), "timeout", res)
        f.write_text("theorem s1 : True := trivial\n\ntheorem s2 : True := trivial\n", encoding="utf-8")
        self.assertTrue(self.pool.check(f)["ok"])

    @patch("leanboost.session.MAX_FILES", 4)
    def test_a_fifth_file_evicts_only_the_least_recently_checked(self) -> None:
        files = [self.tmp / f"Lru{i}.lean" for i in range(1, 6)]
        for i, f in enumerate(files, 1):
            f.write_text(f"theorem l{i}a : True := trivial\n\ntheorem l{i}b : True := trivial\n", encoding="utf-8")
            self.pool.check(f)
        cached = {f.stem: self.pool.check(f).get("cached_cmds") for f in [*files[1:4], files[0]]}
        self.assertEqual({k: v > 0 for k, v in cached.items()},
                         {"Lru2": True, "Lru3": True, "Lru4": True, "Lru1": False}, cached)

    def test_unix_socket_daemon_cli_lifecycle(self) -> None:
        sdir = self.tmp / "sess"
        f = self.tmp / "CliMod.lean"
        f.write_text(
            "import Init\n\ntheorem cli_t (n : Nat) : n + 0 = n := by\n  sorry\n",
            encoding="utf-8",
        )
        try:
            ensure_daemon(sdir, self.tmp, max_open=2)
            rc_g = session_cli(["goals", str(f), "4", "--session-dir", str(sdir), "--root", str(self.tmp)])
            self.assertEqual(rc_g, 0)
            rc_t = session_cli(["try", str(f), "4", "omega", "--session-dir", str(sdir), "--root", str(self.tmp)])
            self.assertEqual(rc_t, 0)
        finally:
            stop_daemon(sdir)


class TestSlean(unittest.TestCase):
    """`LEANBOOST_LEAN=slean`: which toolchain runs the workers. The toolchains here are empty files."""

    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="leanboost-slean-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        env = patch.dict(os.environ, {"ELAN_HOME": str(self.tmp), "LEANBOOST_LEAN": "slean"})
        env.start()
        self.addCleanup(env.stop)
        self.official = self.toolchain("leanprover--lean4---v4.36.0")

    def toolchain(self, name: str, slean: bool = False) -> Path:
        d = self.tmp / "toolchains" / name
        for f in ("bin/lean", "bin/leanc", *(["lib/lean/libslean_rt_static.a"] if slean else [])):
            (d / f).parent.mkdir(parents=True, exist_ok=True)
            (d / f).touch()
        return d

    def test_workers_run_on_the_newest_slean_for_the_project_s_lean(self) -> None:
        self.toolchain("vjeux--slean---v4.36.0-slean.1.9.0", slean=True)
        newest = self.toolchain("vjeux--slean---v4.36.0-slean.1.28.0", slean=True)
        self.toolchain("vjeux--slean---v4.37.0-slean.1.30.0", slean=True)
        self.toolchain("vjeux--slean---v14.36.0-slean.2.0.0", slean=True)
        with patch("leanboost.toolchain.lean_version", return_value="4.36.0"):
            self.assertEqual(worker_sysroot(self.official), newest)
            self.assertEqual(worker_sysroot(newest), newest)
            with patch.dict(os.environ, {"LEANBOOST_LEAN": "official"}):
                self.assertEqual(worker_sysroot(self.official), self.official)
                self.assertEqual(worker_sysroot(newest), newest)  # a project that pins slean

    def test_a_missing_slean_and_a_wrong_name_are_reported(self) -> None:
        self.toolchain("vjeux--slean---v4.37.0-slean.1.28.0", slean=True)
        with patch("leanboost.toolchain.lean_version", return_value="4.36.0"):
            with self.assertRaisesRegex(RuntimeError, r"no slean for Lean 4\.36\.0 is installed: run `elan toolchain"):
                worker_sysroot(self.official)
        with patch.dict(os.environ, {"LEANBOOST_LEAN": "leap"}):
            with self.assertRaisesRegex(RuntimeError, "unknown LEANBOOST_LEAN 'leap'"):
                worker_sysroot(self.official)

    def test_a_daemon_on_another_lean_is_replaced(self) -> None:
        info = {"ok": True, "build": BUILD_ID, "engine": "local", "lean": "official"}
        self.assertFalse(_can_reuse_daemon(info, no_start=False))
        self.assertTrue(_can_reuse_daemon({**info, "lean": "slean"}, no_start=False))
        self.assertTrue(_can_reuse_daemon(info, no_start=True))
        with patch.dict(os.environ, {"LEANBOOST_LEAN": ""}):
            self.assertTrue(_can_reuse_daemon(info, no_start=False))


class TestHeaderInfo(unittest.TestCase):
    def _spec(self, header: str) -> tuple:
        with tempfile.TemporaryDirectory(prefix="test-leanboost-header-") as tmp:
            f = Path(tmp) / "H.lean"
            f.write_text(header + "\ntheorem t : True := trivial\n", encoding="utf-8")
            return extract_header_info(f)["header_spec"]

    def test_the_header_spec_tells_apart_what_a_worker_tells_apart(self) -> None:
        plain = self._spec("module\nimport A\nimport B")
        for other in (
            "import A\nimport B",  # not a `module`
            "module\nprelude\nimport A\nimport B",
            "module\npublic import A\nimport B",
            "module\nmeta import A\nimport B",
            "module\nimport all A\nimport B",
            "module\nimport B\nimport A",
        ):
            self.assertNotEqual(self._spec(other), plain, other)

    def test_the_header_spec_ignores_what_a_worker_ignores(self) -> None:
        self.assertEqual(self._spec("module\n\n-- why\nimport A  -- for `a`\n/- and -/\nimport B"),
                         self._spec("module\nimport A\nimport B"))
        # Every import of a file that is not a `module` is exported, with `public` or without.
        self.assertEqual(self._spec("public import A"), self._spec("import A"))

    def test_header_tokens_can_share_lines_with_comments_and_each_other(self) -> None:
        two = self._spec("import A\nimport B")
        for header in (
            "/- c -/ import A\nimport B",
            "/- Copyright\n   c -/ import A import B",
            "/- a /- nested -/ b -/\nimport A /- spans\nlines -/ import B",
            "import\n  A\nimport B",
        ):
            self.assertEqual(self._spec(header), two, header)

    def test_header_src_ends_with_the_header(self) -> None:
        def src(text: str) -> str:
            return extract_header_info(Path("H.lean"), text=text)["header_src"]

        self.assertEqual(src("/- c -/ import A\n\ndef x := 1\n"), "/- c -/ import A\n")
        self.assertEqual(src("import A /- x\n y -/\ndef x := 1\n"), "import A /- x\n y -/\n")
        self.assertEqual(src("import A def x := 1\n"), "import A ")
        # `public` and `meta` start commands too: they are header tokens only before `import`.
        self.assertEqual(src("module\npublic import A\n\npublic section\n"), "module\npublic import A\n")
        self.assertEqual(src("meta def x := 1\n"), "")
        # A doc comment is a command, so it ends the header.
        self.assertEqual(src("/-! doc -/\nimport A\n"), "")


class TestLeanOptions(unittest.TestCase):
    def test_package_then_library_options(self) -> None:
        lakefile = {
            "name": "MyLib",
            "leanOptions": {"maxHeartbeats": 400000, "warningAsError": False},
            "lean_lib": [
                {"name": "Other", "leanOptions": {"pp.all": True}},
                {
                    "name": "MyLib",
                    "globs": ["MyLib.*"],
                    "leanOptions": {"weak": {"linter": {"style": {"longFile": 1500}}}, "warningAsError": True},
                },
            ],
        }
        self.assertEqual(
            lean_options_for(lakefile, "MyLib.Topology.CompactOpen"),
            {"maxHeartbeats": "400000", "warningAsError": "true", "weak.linter.style.longFile": "1500"},
        )
        self.assertEqual(lean_options_for(lakefile, "Scratch"), {"maxHeartbeats": "400000", "warningAsError": "false"})


class TestStaleImports(unittest.TestCase):
    def test_diamond_stale_propagation_and_reflog_cache(self) -> None:
        from unittest.mock import patch

        tmp = Path(tempfile.mkdtemp(prefix="leanboost_stale_"))
        self.addCleanup(shutil.rmtree, tmp, True)
        # Set up a git repo with a commit so `.git/logs/HEAD` exists.
        subprocess.run(["git", "init", "-q"], cwd=tmp, check=True)
        subprocess.run(["git", "config", "user.email", "t@e"], cwd=tmp, check=True)
        subprocess.run(["git", "config", "user.name", "t"], cwd=tmp, check=True)
        (tmp / "Base.lean").write_text("import Init\ndef b := 1\n", encoding="utf-8")
        (tmp / "Left.lean").write_text("import Base\ndef l := b\n", encoding="utf-8")
        (tmp / "Right.lean").write_text("import Base\ndef r := b\n", encoding="utf-8")
        (tmp / "Top.lean").write_text("import Left\nimport Right\ndef t := l + r\n", encoding="utf-8")
        subprocess.run(["git", "add", "."], cwd=tmp, check=True)
        subprocess.run(["git", "commit", "-qm", "init"], cwd=tmp, check=True)

        # Pretend Base was edited at t=140 and rebuilt (Base.olean at t=150), while both arms of
        # the diamond (Left.olean, Right.olean) are still at t=100 -> both Left and Right are stale.
        lib = tmp / ".lake" / "build" / "lib" / "lean"
        lib.mkdir(parents=True)
        for mod, ts in (("Base", 150), ("Left", 100), ("Right", 100)):
            ol = lib / f"{mod}.olean"
            ol.write_bytes(b"ok")
            os.utime(ol, (ts, ts))
        os.utime(tmp / "Base.lean", (140, 140))
        os.utime(tmp / "Left.lean", (50, 50))
        os.utime(tmp / "Right.lean", (50, 50))

        pool = FileSessionPool(root=tmp)
        real_run = subprocess.run
        git_calls = 0

        def counting_run(cmd, *args, **kwargs):
            nonlocal git_calls
            if cmd and cmd[0] == "git":
                git_calls += 1
            return real_run(cmd, *args, **kwargs)

        with patch("leanboost.session.subprocess.run", side_effect=counting_run):
            stale1, _ = pool._stale_imports(tmp / "Top.lean")
            stale2, _ = pool._stale_imports(tmp / "Top.lean")

        # Both sides of the diamond (Left and Right) must be detected stale.
        self.assertEqual(list(stale1), ["Left", "Right"])
        self.assertEqual(list(stale2), ["Left", "Right"])
        # Reflog was read only once across both calls because `.git/logs/HEAD` did not change.
        self.assertEqual(git_calls, 1)

    def test_sources_found_by_an_earlier_walk_answer_as_a_fresh_pool_does(self) -> None:
        tmp = Path(tempfile.mkdtemp(prefix="leanboost_stale_cache_"))
        self.addCleanup(shutil.rmtree, tmp, True)
        subprocess.run(["git", "init", "-q"], cwd=tmp, check=True)
        subprocess.run(["git", "-c", "user.email=t@e", "-c", "user.name=t", "commit", "-q", "--allow-empty", "-m",
                        "init"], cwd=tmp, check=True)
        lib = tmp / ".lake" / "build" / "lib" / "lean"
        lib.mkdir(parents=True)

        def module(name: str, imports: str, olean_at: int | None) -> None:
            (tmp / f"{name}.lean").write_text(f"{imports}\ndef x{name} := 1\n", encoding="utf-8")
            if olean_at is not None:
                (lib / f"{name}.olean").write_bytes(b"ok")
                os.utime(lib / f"{name}.olean", (olean_at, olean_at))

        module("Base", "import Init", 100)
        module("Mid", "import Base", 100)
        module("Top", "import Mid\nimport Later", None)
        pool = FileSessionPool(root=tmp)

        def same_as_fresh() -> dict[str, str]:
            stale, _ = pool._stale_imports(tmp / "Top.lean")
            self.assertEqual(stale, FileSessionPool(root=tmp)._stale_imports(tmp / "Top.lean")[0])
            return stale

        self.assertEqual(set(same_as_fresh()), {"Base", "Mid"})
        (tmp / "Mid.lean").unlink()  # a source found before, deleted since
        self.assertEqual(set(same_as_fresh()), set())
        module("Later", "import Base", None)  # a module not there at the first walks
        self.assertEqual(set(same_as_fresh()), {"Base", "Later"})


@unittest.skipUnless(_has_toolchain(), "a Lean toolchain is required")
class TestLakefileLean(unittest.TestCase):
    """A `lakefile.lean` project's options reach the check, as `lake build` would apply them."""

    def setUp(self) -> None:
        from leanboost.toolchain import lean_version

        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-lakefile-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        cache = patch("leanboost.session.CACHE_ROOT", self.tmp / "cache")
        cache.start()
        self.addCleanup(cache.stop)
        (self.tmp / "lean-toolchain").write_text(f"leanprover/lean4:v{lean_version(find_lean_sysroot())}\n")
        (self.tmp / "lakefile.lean").write_text(
            "import Lake\nopen Lake DSL\n\n"
            "def strict : Array LeanOption := #[⟨`autoImplicit, false⟩]\n\n"
            "package demo where\n  leanOptions := strict\n\n"
            "@[default_target] lean_lib Demo where\n  leanOptions := #[⟨`linter.unusedVariables, false⟩]\n",
            encoding="utf-8",
        )

    def test_options_computed_by_the_lakefile_apply_and_are_read_once(self) -> None:
        pool = FileSessionPool(root=self.tmp, max_open=1)
        self.addCleanup(pool.close)
        self.assertIsNone(pool.lakefile_error)
        self.assertEqual(pool.lean_options("Demo.Basic"), {"autoImplicit": "false", "linter.unusedVariables": "false"})
        f = self.tmp / "Demo" / "Basic.lean"
        f.parent.mkdir()
        f.write_text("theorem refl_any (x : α) : x = x := rfl\n", encoding="utf-8")
        res = pool.check(f)
        self.assertFalse(res["ok"], res)
        self.assertIn("Unknown identifier `α`", " ".join(d["message"] for d in res["diagnostics"]), res)
        with patch("leanboost.session.subprocess.run", side_effect=AssertionError("lake ran again")):
            self.assertEqual(FileSessionPool(root=self.tmp, max_open=1).lean_options("Demo.Basic")["autoImplicit"],
                             "false")

    def test_an_unreadable_lakefile_is_reported_not_silently_ignored(self) -> None:
        (self.tmp / "lakefile.lean").write_text("import Lake\nthis is not Lean\n", encoding="utf-8")
        pool = FileSessionPool(root=self.tmp, max_open=1)
        self.addCleanup(pool.close)
        self.assertIn("could not read the project's Lean options from lakefile.lean", pool.lakefile_error or "")
        f = self.tmp / "Plain.lean"
        f.write_text("theorem t : True := trivial\n", encoding="utf-8")
        self.assertIn("checking with Lean's defaults", pool.check(f).get("hint", ""))


class TestNoFork(unittest.TestCase):
    """`LEANBOOST_NO_FORK=1` (the default on macOS): requests run in the warm worker, which survives their timeouts."""

    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-nofork-"))
        env = patch.dict(os.environ, {"LEANBOOST_NO_FORK": "1"})
        env.start()
        self.addCleanup(env.stop)
        self.pool = FileSessionPool(root=self.tmp, max_open=1, lean_options={})
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.addCleanup(self.pool.close)

    def worker_pids(self) -> list[int]:
        return [w["pid"] for w in self.pool.status()["workers"]]

    def test_a_runaway_tactic_times_out_and_the_warm_worker_stays(self) -> None:
        f = self.tmp / "Loop.lean"
        # `rw` swaps `a + b` back and forth forever: `rfl` never closes `_ = c`.
        f.write_text("theorem t (a b c : Nat) (h : b + a = c) : a + b = c := by\n  sorry\n", encoding="utf-8")
        self.pool.check(f)  # warm the worker and cache the file
        pids = self.worker_pids()
        t0 = time.monotonic()
        r = self.pool.try_tactic(f, 2, "repeat rw [Nat.add_comm]", timeout=1.0)
        self.assertEqual(r.get("status"), "timeout", r)
        self.assertEqual(r.get("error"), "Timed out after 1s", r)
        self.assertLess(time.monotonic() - t0, 5.0)
        many = self.pool.try_many(f, 2, ["repeat rw [Nat.add_comm]", "omega"], timeout=1.0, stop_on_proved=False)
        self.assertEqual([x["status"] for x in many["results"]], ["timeout", "proved"], many)
        self.assertEqual(self.pool.try_tactic(f, 2, "omega")["status"], "proved")
        self.assertEqual(self.worker_pids(), pids)

    def test_a_slow_earlier_command_times_out_once_and_stays_cached(self) -> None:
        f = self.tmp / "Slow.lean"
        f.write_text("theorem s1 : True := by\n  sleep 2000\n  trivial\n\ntheorem s2 : True := trivial\n",
                     encoding="utf-8")
        self.pool.check(Path(self.tmp / "Warm.lean"), text="theorem w : True := trivial\n")
        pids = self.worker_pids()
        r = self.pool.check(f, timeout=1.0)
        self.assertEqual(r.get("status"), "timeout", r)
        self.assertIn("they are cached for the next request", r.get("error", ""))
        t0 = time.monotonic()
        r = self.pool.check(f, timeout=1.0)
        self.assertTrue(r["ok"], r)
        self.assertGreater(r["cached_cmds"], 0, r)
        self.assertLess(time.monotonic() - t0, 1.0)
        self.assertEqual(self.worker_pids(), pids)


if __name__ == "__main__":
    unittest.main()
