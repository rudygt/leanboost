"""`leanboost.autofix`: edits from Lean's own diagnostics, and names close to an unknown one."""

from __future__ import annotations

import shutil
import sqlite3
import tempfile
import unittest
from pathlib import Path

from leanboost import autofix


def diag(line, col, end_line, end_col, message, severity="error"):
    return {"line": line, "col": col, "end_line": end_line, "end_col": end_col, "severity": severity, "message": message}


UNUSED = "This simp argument is unused:\n  {0}\n\nHint: Omit it from the simp argument list.\n  [apply] simp only [x]"


def unused(text, name, line):
    row = text.splitlines()[line - 1]
    col = row.index(name)
    return diag(line, col, line, col + len(name), UNUSED.format(name))


class TestPlan(unittest.TestCase):
    def fix(self, text, diags):
        return autofix.apply(text, autofix.plan(text, diags))

    def test_unused_simp_arguments_are_dropped_from_their_list(self):
        text = "example : True := by\n  simp only [Subgroup.smul_def, TopRep.distribMulAction_smul, trivialF2_ρ_apply_apply]\n"
        both = [unused(text, "TopRep.distribMulAction_smul", 2), unused(text, "trivialF2_ρ_apply_apply", 2)]
        self.assertEqual(self.fix(text, both), "example : True := by\n  simp only [Subgroup.smul_def]\n")
        first = [unused(text, "Subgroup.smul_def", 2)]
        self.assertEqual(
            self.fix(text, first),
            "example : True := by\n  simp only [TopRep.distribMulAction_smul, trivialF2_ρ_apply_apply]\n",
        )

    def test_an_emptied_list_goes_and_nested_arguments_stay_whole(self):
        text = "  simp [foo (a := 1) [b, c]] at h\n"
        self.assertEqual(self.fix(text, [unused(text, "foo (a := 1) [b, c]", 1)]), "  simp at h\n")
        text = "  simpa [f, ← g x, h] using hx\n"
        self.assertEqual(self.fix(text, [unused(text, "← g x", 1)]), "  simpa [f, h] using hx\n")

    def test_multiline_lists_keep_their_layout(self):
        text = "  simp only [a,\n    b,\n    c]\n"
        self.assertEqual(self.fix(text, [unused(text, "b", 2)]), "  simp only [a,\n    c]\n")
        self.assertEqual(self.fix(text, [unused(text, "c", 3)]), "  simp only [a,\n    b]\n")

    def test_a_list_that_is_not_a_simp_list_is_left_alone(self):
        text = "  rw [a, b]\n"
        self.assertEqual(autofix.plan(text, [unused(text, "b", 1)]), [])

    def test_deprecated_names_are_renamed_where_the_spelling_still_resolves(self):
        msg = ("`continuous_subtype_val` has been deprecated: Use `continuous_subtypeVal` instead\n\n"
               "Hint: Replace the deprecated name:\n  continuous_subtype_̵v̵V̲al")
        text = "  exact continuous_subtype_val.comp h\n"
        d = diag(1, 8, 1, 30, msg)
        self.assertEqual(self.fix(text, [d]), "  exact continuous_subtypeVal.comp h\n")
        # Generalized field notation: `hf.foo` for `Ns.foo` → `hf.bar` when `Ns.bar` replaces it.
        text = "  exact hf.mono_left h\n"
        d = diag(1, 8, 1, 20, "`Foo.mono_left` has been deprecated: Use `Foo.monoLeft` instead")
        self.assertEqual(self.fix(text, [d]), "  exact hf.monoLeft h\n")
        # A replacement in another namespace would not resolve under the old spelling.
        d = diag(1, 8, 1, 20, "`Foo.mono_left` has been deprecated: Use `Bar.monoLeft` instead")
        self.assertEqual(autofix.plan(text, [d]), [])

    def test_deprecated_names_whose_replacement_changes_type_are_left_alone(self):
        msg = ("`ContinuousAlternatingMap.neg_apply` has been deprecated: Use `neg_apply` instead\n\n"
               "Note: The updated constant has a different type:\n  ∀ ..., (-f) v = -f v\n"
               "Hint: Replace the deprecated name:\n  C̵o̵n̵t̵i̵n̵u̵o̵u̵s̵A̵l̵t̵e̵r̵n̵a̵t̵i̵n̵g̵M̵a̵p̵.̵neg_apply")
        text = "  simp [ContinuousAlternatingMap.neg_apply]\n"
        self.assertEqual(autofix.plan(text, [diag(1, 8, 1, 42, msg)]), [])
        same = msg.replace("Note: The updated constant has a different type:\n  ∀ ..., (-f) v = -f v\n", "")
        self.assertEqual(self.fix(text, [diag(1, 8, 1, 42, same)]), "  simp [neg_apply]\n")

    def test_character_diff_hints_apply_only_over_their_own_text(self):
        msg = "Try this: \n  letI̵\n\nThe goal is a proposition, so `let` is preferred over `letI`."
        text = "  letI := inst\n"
        self.assertEqual(self.fix(text, [diag(1, 2, 1, 6, msg, "warning")]), "  let := inst\n")
        self.assertEqual(autofix.plan("  have := inst\n", [diag(1, 2, 1, 6, msg, "warning")]), [])

    def test_unrelated_errors_produce_no_edit(self):
        text = "  exact foo\n"
        self.assertEqual(autofix.plan(text, [diag(1, 8, 1, 11, "Unknown identifier `foo`")]), [])

    def test_no_new_diagnostics(self):
        before = [diag(2, 1, 2, 2, UNUSED.format("a")), diag(5, 1, 5, 2, "unsolved goals\n⊢ False")]
        fixed = [UNUSED.format("a")]
        self.assertTrue(autofix.no_new_diagnostics(before, fixed, [diag(4, 1, 4, 2, "unsolved goals\n⊢ False")]))
        self.assertFalse(autofix.no_new_diagnostics(before, fixed, [diag(4, 1, 4, 2, "Type mismatch")]))
        self.assertFalse(autofix.no_new_diagnostics(before, fixed, [diag(2, 1, 2, 2, UNUSED.format("a"))]))


class TestSimilarNames(unittest.TestCase):
    def test_ranks_exact_then_same_last_component_then_alike(self):
        conn = sqlite3.connect(":memory:")
        conn.execute("CREATE TABLE catalog (decl_name TEXT, module TEXT, source_pkg TEXT, kind TEXT)")
        rows = [
            ("continuous_subtypeVal", "Mathlib.Topology.Constructions", "mathlib", "user"),
            ("Continuous.subtype_val", "Mathlib.Topology.Constructions", "mathlib", "user"),
            ("MyLib.BinaryQuadraticForm.cmPoint", "MyLib.NumberTheory.BQF", "MyLib", "user"),
            ("Real.sqrt_nonneg", "Mathlib.Analysis.SpecialFunctions.Sqrt", "mathlib", "user"),
            ("_private.X.0.continuous_subtype_val_aux", "X", "mathlib", "priv"),
        ]
        conn.executemany("INSERT INTO catalog VALUES (?, ?, ?, ?)", rows)
        got = [r[0] for r in autofix.similar_names(conn, "continuous_subtype_val")]
        self.assertEqual(got[0], "continuous_subtypeVal")
        self.assertIn("Continuous.subtype_val", got)
        self.assertNotIn("Real.sqrt_nonneg", got)
        self.assertNotIn("_private.X.0.continuous_subtype_val_aux", got)
        self.assertEqual(
            [r[0] for r in autofix.similar_names(conn, "MyLib.QuadraticOrder.cmPoint")],
            ["MyLib.BinaryQuadraticForm.cmPoint"],
        )
        self.assertEqual(autofix.similar_names(conn, "Real.sqrt_nonneg")[0][0], "Real.sqrt_nonneg")

    def test_a_short_name_is_found_in_its_namespace_under_an_opened_one(self):
        # teorth/analysis: `Rat.Steady.co` written inside `namespace Chapter5`, which declares `Rat.Steady.coe`.
        conn = sqlite3.connect(":memory:")
        conn.execute("CREATE TABLE catalog (decl_name TEXT, module TEXT, source_pkg TEXT, kind TEXT)")
        conn.executemany("INSERT INTO catalog VALUES (?, ?, ?, ?)", [
            ("Chapter5.Rat.Steady.coe", "Analysis.Section_5_1", "Analysis", "user"),
            ("Chapter5.Rat.Steady.add", "Analysis.Section_5_1", "Analysis", "user"),
            ("Rat.cast_coe", "Mathlib.Data.Rat.Cast", "mathlib", "user"),
        ])
        got = [r[0] for r in autofix.similar_names(conn, "Rat.Steady.co")]
        self.assertEqual(got, ["Chapter5.Rat.Steady.coe"])


def _has_lean() -> bool:
    try:
        from leanboost.toolchain import find_lean_sysroot

        find_lean_sysroot()
    except Exception:  # noqa: BLE001 - any failure to locate Lean means skip
        return False
    return True


@unittest.skipUnless(_has_lean(), "a Lean toolchain is required")
class TestWithLean(unittest.TestCase):
    def test_real_diagnostics_fix_cleanly(self):
        from leanboost.session import FileSessionPool

        tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-autofix-"))
        self.addCleanup(shutil.rmtree, tmp, True)
        pool = FileSessionPool(root=tmp, max_open=1, lean_options={"warningAsError": "true"})
        self.addCleanup(pool.close)
        f = tmp / "Fix.lean"
        f.write_text(
            "theorem newName (n : Nat) : n + 0 = n := Nat.add_zero n\n"
            "@[deprecated newName (since := \"2026-01-01\")]\n"
            "theorem oldName (n : Nat) : n + 0 = n := Nat.add_zero n\n\n"
            "theorem uses (n m : Nat) : n + 0 + m = n + m := by\n"
            "  simp only [Nat.add_zero, Nat.mul_one, Nat.zero_add]\n\n"
            "theorem uses2 (n : Nat) : n + 0 = n := oldName n\n",
            encoding="utf-8",
        )
        res = pool.check(f)
        text = f.read_text(encoding="utf-8")
        edits = autofix.plan(text, res["diagnostics"])
        whats = " | ".join(e.what for e in edits)
        self.assertIn("`Nat.mul_one`", whats, res["diagnostics"])
        self.assertIn("`Nat.zero_add`", whats, res["diagnostics"])
        self.assertIn("`oldName` with `newName`", whats, res["diagnostics"])
        f.write_text(autofix.apply(text, edits), encoding="utf-8")
        again = pool.check(f)
        self.assertTrue(again["ok"], again)
        self.assertEqual([d for d in again["diagnostics"] if d["severity"] in ("error", "warning")], [])
        fixed = autofix.fixed_messages(res["diagnostics"], text, edits)
        self.assertTrue(autofix.no_new_diagnostics(res["diagnostics"], fixed, again["diagnostics"]))
        self.assertIn("simp only [Nat.add_zero]", f.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
