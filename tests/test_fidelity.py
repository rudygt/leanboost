from __future__ import annotations

import json
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from leanboost.fidelity import compare_interface, compare_profile
from leanboost.session import FileSessionPool
from leanboost.session import main as session_cli
from leanboost.toolchain import find_lean_sysroot, lean_version


def _has_lean() -> bool:
    try:
        find_lean_sysroot()
        return True
    except RuntimeError:
        return False


def _decl(
    name: str,
    *,
    kind: str = "theorem",
    visibility: str = "user",
    level_params: list[str] | None = None,
    raw_type_hash: str = "r1",
    alpha_type_hash: str = "a1",
    norm_type_hash: str = "n1",
    value_hash: str | None = None,
    axioms: list[str] | None = None,
) -> dict:
    return {
        "name": name,
        "raw_name": name,
        "visibility": visibility,
        "kind": kind,
        "level_params": level_params or [],
        "raw_type_hash": raw_type_hash,
        "alpha_type_hash": alpha_type_hash,
        "norm_type_hash": norm_type_hash,
        "value_hash": value_hash,
        "axioms": axioms or [],
    }


class TestCompareInterface(unittest.TestCase):
    def test_a_baseline_that_failed_or_is_not_a_snapshot_fails_the_comparison(self) -> None:
        """With no declarations to compare, any candidate would pass."""
        cand = {"ok": True, "declarations": [_decl("foo")]}
        failed = {"ok": False, "error": "elaboration failed", "declarations": []}
        not_a_snapshot = {"ok": True, "commands": [], "total_heartbeats": 1}  # a profile, say
        for base in (failed, not_a_snapshot):
            v = compare_interface(base, cand)
            self.assertFalse(v["ok"], v)
            self.assertEqual([x["kind"] for x in v["violations"]], ["baseline_invalid"])

    def test_against_a_baseline_that_failed_nothing_is_simpler(self) -> None:
        base = {"ok": False, "total_tactics": 9, "total_tokens": 90, "total_heartbeats": 100}
        cand = {"ok": True, "total_tactics": 5, "total_tokens": 50, "total_heartbeats": 100}
        self.assertFalse(compare_profile(base, cand)["pareto_simpler"])
        self.assertTrue(compare_profile(dict(base, ok=True), cand)["pareto_simpler"])

    def test_a_warning_traded_for_another_is_a_new_warning(self) -> None:
        def prof(tactics: int, *warnings: tuple[int, str]) -> dict:
            return {"ok": True, "total_tactics": tactics, "total_tokens": 10 * tactics, "total_heartbeats": 100,
                    "commands": [{"start_line": 1, "end_line": 4, "decls": ["a"]},
                                 {"start_line": 6, "end_line": 9, "decls": ["b"]}],
                    "diagnostics": [{"severity": "warning", "line": ln, "col": 2, "message": m} for ln, m in warnings]}

        base = prof(9, (2, "unused variable `h`"))
        traded = compare_profile(base, prof(5, (3, "declaration uses 'sorry'")))
        self.assertEqual(traded["candidate_warnings"], traded["baseline_warnings"])
        self.assertFalse(traded["pareto_simpler"])
        self.assertEqual(traded["new_warnings"], [{"decl": "a", "message": "declaration uses 'sorry'"}])
        # The same warning in another declaration is new there too.
        self.assertFalse(compare_profile(base, prof(5, (7, "unused variable `h`")))["pareto_simpler"])
        # A warning that only moved lines within its declaration is not new; dropping one is fine.
        moved = compare_profile(base, prof(5, (4, "unused variable `h`")))
        self.assertEqual(moved["new_warnings"], [])
        self.assertTrue(moved["pareto_simpler"])
        self.assertTrue(compare_profile(base, prof(5))["pareto_simpler"])

    def test_save_and_baseline_on_one_file_are_refused_before_anything_is_written(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            f, snap = Path(d) / "Foo.lean", Path(d) / "base.json"
            f.write_text("theorem t : True := trivial\n", encoding="utf-8")
            baseline = json.dumps({"ok": True, "declarations": [_decl("t")]})
            snap.write_text(baseline, encoding="utf-8")
            for cmd in ("fidelity", "profile"):
                with self.subTest(cmd), patch("leanboost.session.ensure_daemon") as daemon:
                    rc = session_cli([cmd, str(f), "--root", d, "--save", str(snap), "--baseline", str(snap)])
                    self.assertEqual(rc, 2)
                    daemon.assert_not_called()
                    self.assertEqual(snap.read_text(encoding="utf-8"), baseline)

    def test_with_save_the_candidate_is_still_checked_against_the_baseline(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            f, base_path, out = Path(d) / "Foo.lean", Path(d) / "base.json", Path(d) / "cand.json"
            f.write_text("theorem t : True := trivial\n", encoding="utf-8")
            base_path.write_text(json.dumps({"ok": True, "declarations": [_decl("t"), _decl("u")]}), encoding="utf-8")
            cand = {"ok": True, "declarations": [_decl("t")]}  # `u` was removed
            with patch("leanboost.session.ensure_daemon"), patch("leanboost.session._rpc", return_value=cand):
                rc = session_cli(["fidelity", str(f), "--root", d, "--save", str(out), "--baseline", str(base_path)])
            self.assertEqual(rc, 1)
            self.assertEqual(json.loads(out.read_text(encoding="utf-8")), cand)

    def test_identical_interface_and_private_helper_addition_pass(self) -> None:
        base = {"ok": True, "declarations": [_decl("foo", axioms=["propext"]), _decl("bar", kind="def", value_hash="v1")]}
        cand = {
            "ok": True,
            "declarations": [
                _decl("foo", axioms=[]),  # dropping an axiom is allowed
                _decl("bar", kind="def", value_hash="v1"),
                _decl("helper", visibility="priv", axioms=["propext"]),
            ],
        }
        v = compare_interface(base, cand)
        self.assertTrue(v["ok"], v)
        self.assertEqual(v["violations"], [])

    def test_rejects_type_change_missing_decl_def_value_change_and_new_axioms(self) -> None:
        base = {
            "ok": True,
            "declarations": [
                _decl("t1", alpha_type_hash="a1", norm_type_hash="n1"),
                _decl("t2"),
                _decl("d1", kind="def", value_hash="v1"),
                _decl("t3", axioms=[]),
            ],
        }
        cand = {
            "ok": True,
            "declarations": [
                _decl("t1", alpha_type_hash="a2", norm_type_hash="n1"),
                # t2 missing
                _decl("d1", kind="def", value_hash="v2"),
                _decl("t3", axioms=["Classical.choice"]),
                _decl("priv_sorry", visibility="priv", axioms=["sorryAx"]),
            ],
        }
        v = compare_interface(base, cand)
        self.assertFalse(v["ok"])
        kinds = {(x["kind"], x["decl"]) for x in v["violations"]}
        self.assertIn(("type_changed", "t1"), kinds)
        self.assertIn(("missing_decl", "t2"), kinds)
        self.assertIn(("value_changed", "d1"), kinds)
        self.assertIn(("new_axioms", "t3"), kinds)
        self.assertIn(("sorry_introduced", "priv_sorry"), kinds)

    def test_a_private_sorry_the_baseline_already_had_is_allowed(self) -> None:
        snap = {"ok": True, "declarations": [_decl("helper", visibility="priv", axioms=["sorryAx"]), _decl("t")]}
        self.assertEqual(compare_interface(snap, snap)["violations"], [])


class TestCompareProfile(unittest.TestCase):
    def test_computes_speedups_and_decl_deltas(self) -> None:
        base = {
            "ok": True,
            "total_elab_ms": 200.0,
            "total_heartbeats": 10000,
            "total_tactics": 20,
            "total_tokens": 120,
            "total_lines": 15,
            "commands": [
                {"start_line": 1, "end_line": 3, "decls": ["a"], "elab_ms": 150.0, "heartbeats": 8000, "tactics": 15, "tokens": 90},
                {"start_line": 5, "end_line": 7, "decls": ["b"], "elab_ms": 50.0, "heartbeats": 2000, "tactics": 5, "tokens": 30},
            ],
        }
        cand = {
            "ok": True,
            "total_elab_ms": 100.0,
            "total_heartbeats": 5000,
            "total_tactics": 10,
            "total_tokens": 70,
            "total_lines": 9,
            "commands": [
                {"start_line": 1, "end_line": 3, "decls": ["a"], "elab_ms": 50.0, "heartbeats": 3000, "tactics": 5, "tokens": 40},
                {"start_line": 5, "end_line": 7, "decls": ["b"], "elab_ms": 50.0, "heartbeats": 2000, "tactics": 5, "tokens": 30},
            ],
        }
        diff = compare_profile(base, cand)
        self.assertEqual(diff["speedup_ms"], 2.0)
        self.assertEqual(diff["speedup_heartbeats"], 2.0)
        self.assertEqual(diff["delta_heartbeats"], -5000)
        self.assertEqual(diff["delta_tactics"], -10)
        self.assertEqual(diff["delta_tokens"], -50)
        self.assertTrue(diff["pareto_simpler"])
        self.assertEqual(len(diff["decl_deltas"]), 1)
        self.assertEqual(diff["decl_deltas"][0]["decl"], "a")

        # Anti-golf guardrail: fewer tactics but >5% heartbeat regression is NOT pareto_simpler.
        slow_golf = dict(cand, total_heartbeats=12000)
        self.assertFalse(compare_profile(base, slow_golf)["pareto_simpler"])


@unittest.skipUnless(_has_lean(), "a Lean toolchain is required")
class TestProfileAndFidelityWithLean(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp = Path(tempfile.mkdtemp(prefix="leanboost-fidelity-"))
        cls.pool = FileSessionPool(root=cls.tmp, max_open=2, lean_options={})

    @classmethod
    def tearDownClass(cls) -> None:
        cls.pool.close()
        shutil.rmtree(cls.tmp, ignore_errors=True)

    def test_profile_warm_and_fresh_report_heartbeats_and_decls(self) -> None:
        f = self.tmp / "Prof.lean"
        src = (
            "def myVal : Nat := 2 + 2\n\n"
            "theorem slowOne (n : Nat) : n + 0 + 0 = n := by\n  simp\n\n"
            "theorem tailOne : True := trivial\n"
        )
        f.write_text(src, encoding="utf-8")
        p1 = self.pool.profile(f)
        self.assertTrue(p1["ok"], p1)
        self.assertGreater(p1["total_heartbeats"], 0)
        decls = [d for c in p1["commands"] for d in c["decls"]]
        self.assertEqual(decls, ["myVal", "slowOne", "tailOne"])

        # Edit slowOne's proof: warm profile re-times slowOne (cached=False) and keeps myVal cached.
        f.write_text(src.replace("  simp\n", "  omega\n"), encoding="utf-8")
        p2 = self.pool.profile(f)
        self.assertTrue(p2["ok"], p2)
        by_decl = {c["decls"][0]: c for c in p2["commands"] if c["decls"]}
        self.assertTrue(by_decl["myVal"]["cached"])
        self.assertFalse(by_decl["slowOne"]["cached"])

        # Fresh profile elaborates all commands from scratch with virtually identical heartbeats.
        pf = self.pool.profile(f, fresh=True)
        self.assertTrue(pf["ok"], pf)
        self.assertTrue(all(not c["cached"] for c in pf["commands"]))
        self.assertAlmostEqual(pf["total_heartbeats"], p2["total_heartbeats"], delta=max(50, int(0.01 * pf["total_heartbeats"])))

    def test_semicolon_golfing_does_not_cheat_tactics_or_tokens(self) -> None:
        f = self.tmp / "Simplify.lean"
        verbose = (
            "theorem addComm (a b : Nat) : a + b = b + a := by\n"
            "  have h1 : a + b = a + b := rfl\n"
            "  rw [h1]\n"
            "  exact Nat.add_comm a b\n"
        )
        golfed = (
            "theorem addComm (a b : Nat) : a + b = b + a := by"
            " have h1 : a + b = a + b := rfl; rw [h1]; exact Nat.add_comm a b\n"
        )
        simpler = "theorem addComm (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"

        f.write_text(verbose, encoding="utf-8")
        p_base = self.pool.profile(f, fresh=True)
        self.assertTrue(p_base["ok"], p_base)
        self.assertGreaterEqual(p_base["total_tactics"], 3)

        # Semicolon-packing onto 1 line cuts lines, NOT tactics or tokens!
        f.write_text(golfed, encoding="utf-8")
        p_golf = self.pool.profile(f, fresh=True)
        d_golf = compare_profile(p_base, p_golf)
        self.assertLess(d_golf["delta_lines"], 0)
        self.assertGreaterEqual(d_golf["delta_tactics"], 0)
        self.assertGreaterEqual(d_golf["delta_tokens"], 0)
        self.assertFalse(d_golf["pareto_simpler"])

        # True simplification cuts tactics, tokens, and heartbeats.
        f.write_text(simpler, encoding="utf-8")
        p_simp = self.pool.profile(f, fresh=True)
        d_simp = compare_profile(p_base, p_simp)
        self.assertLess(d_simp["delta_tactics"], 0)
        self.assertLess(d_simp["delta_tokens"], 0)
        self.assertTrue(d_simp["pareto_simpler"], d_simp)

    def test_interface_fidelity_accepts_proof_refactor_and_rejects_sorry_and_axiom_after_splice(self) -> None:
        f = self.tmp / "Fidelity.lean"
        base_src = (
            "def f (n : Nat) : Nat := n + 1\n\n"
            "theorem t1 (n : Nat) : f n = 1 + n := by\n  simp [f, Nat.add_comm]\n\n"
            "theorem t2 : True := trivial\n"
        )
        f.write_text(base_src, encoding="utf-8")
        base_iface = self.pool.interface(f)
        self.assertTrue(base_iface["ok"], base_iface)

        # Equivalent proof optimization + private helper: PASS.
        opt_src = (
            "def f (n : Nat) : Nat := n + 1\n\n"
            "private theorem helper (n : Nat) : n + 1 = 1 + n := Nat.add_comm n 1\n\n"
            "theorem t1 (n : Nat) : f n = 1 + n := helper n\n\n"
            "theorem t2 : True := trivial\n"
        )
        f.write_text(opt_src, encoding="utf-8")
        opt_iface = self.pool.interface(f)
        self.assertTrue(compare_interface(base_iface, opt_iface)["ok"], opt_iface)

        # Introduce Classical.choice into t1 after warming with a proof edit that splices t2: FAIL.
        ax_src = base_src.replace("  simp [f, Nat.add_comm]\n", "  exact Classical.choice ⟨Nat.add_comm n 1⟩\n")
        f.write_text(ax_src, encoding="utf-8")
        self.pool.check(f)  # may splice t2 with staleProofs
        ax_iface = self.pool.interface(f)
        self.assertTrue(ax_iface["ok"], ax_iface)
        v_ax = compare_interface(base_iface, ax_iface)
        self.assertFalse(v_ax["ok"], v_ax)
        self.assertEqual({x["kind"] for x in v_ax["violations"]}, {"new_axioms"})

        # Introduce sorry: FAIL.
        f.write_text(base_src.replace("  simp [f, Nat.add_comm]\n", "  sorry\n"), encoding="utf-8")
        v_sorry = compare_interface(base_iface, self.pool.interface(f))
        self.assertFalse(v_sorry["ok"], v_sorry)
        self.assertTrue(any(x["kind"] in ("new_axioms", "sorry_introduced") for x in v_sorry["violations"]))

        # Change def body: FAIL.
        f.write_text(base_src.replace("n + 1", "1 + n"), encoding="utf-8")
        v_def = compare_interface(base_iface, self.pool.interface(f))
        self.assertFalse(v_def["ok"], v_def)
        self.assertTrue(any(x["kind"] == "value_changed" and x["decl"] == "f" for x in v_def["violations"]))

    def test_axioms_of_an_imported_theorem_whose_proof_is_not_loaded(self) -> None:
        """A `module` file imports theorems without their proofs. Up to Lean 4.37 the import records the axioms;
        from 4.38 on Lake loads the proofs, and an import it cannot load is named, not taken for axiom-free."""
        sysroot = find_lean_sysroot()
        proj = self.tmp / "axioms-project"
        proj.mkdir()
        (proj / "lean-toolchain").write_text(sysroot.name.replace("---", ":").replace("--", "/") + "\n")
        (proj / "lakefile.toml").write_text('name = "ax"\n[[lean_lib]]\nname = "Ax"\nglobs = ["Ax.*"]\n')
        (proj / "Ax").mkdir()
        (proj / "Ax" / "Lib.lean").write_text(
            "module\npublic theorem lib (p q : Prop) (h : p ↔ q) : p = q := propext h\n", encoding="utf-8")
        f = proj / "Ax" / "Use.lean"
        base_src = "module\npublic import Ax.Lib\npublic theorem t (p : Prop) : p = p := rfl\n"
        f.write_text(base_src, encoding="utf-8")
        pool = FileSessionPool(root=proj, max_open=1, lean_options={})
        self.addCleanup(pool.close)
        base = pool.interface(f)
        self.assertTrue(base["ok"], base)
        self.assertEqual(base["declarations"][0]["axioms"], [])

        f.write_text(base_src.replace(":= rfl", ":= lib p p Iff.rfl"), encoding="utf-8")
        used = pool.interface(f)
        self.assertTrue(used["ok"], used)
        self.assertEqual(used["declarations"][0]["axioms"], ["propext"])
        self.assertEqual({v["kind"] for v in compare_interface(base, used)["violations"]}, {"new_axioms"})

        if tuple(int(x) for x in lean_version(sysroot).split("-")[0].split(".")[:2]) >= (4, 38):
            for proof in (proj / ".lake").rglob("Lib.olean.private"):
                proof.unlink()
            blind = pool.interface(f)
            self.assertTrue(blind["ok"], blind)
            self.assertIn("unresolved import lib", blind["declarations"][0]["axioms"])
            self.assertEqual({v["kind"] for v in compare_interface(base, blind)["violations"]}, {"new_axioms"})

    def test_interface_fidelity_rejects_changed_attributes(self) -> None:
        f = self.tmp / "Attrs.lean"
        base_src = (
            "@[simp] theorem foo (n : Nat) : n + 0 = n := Nat.add_zero n\n\n"
            "@[irreducible] def g (n : Nat) : Nat := n + 1\n\n"
            "theorem bar (n : Nat) : 0 + n = n := Nat.zero_add n\n\n"
            "attribute [simp] bar\n\n"
            "theorem t (n : Nat) : n = n := by\n  rfl\n\n"
            "@[simp] theorem last (n : Nat) : n * 1 = n := Nat.mul_one n\n"
        )
        f.write_text(base_src, encoding="utf-8")
        base = self.pool.interface(f)
        self.assertTrue(base["ok"], base)

        def violations(src: str) -> set[tuple[str, str | None]]:
            f.write_text(src, encoding="utf-8")
            cand = self.pool.interface(f)
            self.assertTrue(cand["ok"], cand)
            return {(v["kind"], v["decl"]) for v in compare_interface(base, cand)["violations"]}

        respelled = base_src.replace("by\n  rfl", "rfl").replace("@[simp] theorem foo", "@[ simp ]\ntheorem foo")
        self.assertEqual(violations(respelled), set())
        self.assertEqual(violations(base_src.replace("@[simp] theorem foo", "theorem foo")), {("attrs_changed", "foo")})
        self.assertEqual(violations(base_src.replace("@[irreducible] def g", "def g")),
                         {("attrs_changed", "g"), ("reducibility_changed", "g")})
        self.assertEqual(violations(base_src.replace("attribute [simp] bar\n", "")), {("attribute_commands_changed", None)})
        self.assertEqual(violations(base_src.replace("@[simp] theorem last", "theorem last")), {("attrs_changed", "last")})

    def test_interface_fidelity_rejects_changes_only_the_environment_records(self) -> None:
        """`abbrev`, `instance` and its priority, `class`, and a private definition's value: none of them is
        an `@[...]` attribute, and each changes what the file means to the files that import it."""
        f = self.tmp / "EnvFacts.lean"
        base_src = (
            "abbrev A := Nat\n\n"
            "instance foo : Inhabited Nat := ⟨3⟩\n\n"
            "instance (priority := low) bar : Inhabited Bool := ⟨true⟩\n\n"
            "class C (α : Type) where x : α\n\n"
            "private def k : Nat := by exact 1\n\n"
            "def pub : Nat := k + 0\n\n"
            "theorem t (n : Nat) : n = n := by\n  rfl\n"
        )
        f.write_text(base_src, encoding="utf-8")
        base = self.pool.interface(f)
        self.assertTrue(base["ok"], base)

        def violations(src: str) -> set[tuple[str, str | None]]:
            f.write_text(src, encoding="utf-8")
            cand = self.pool.interface(f)
            self.assertTrue(cand["ok"], cand)
            return {(v["kind"], v["decl"]) for v in compare_interface(base, cand)["violations"]}

        self.assertEqual(violations(base_src.replace("by\n  rfl", "rfl").replace("by exact 1", "1")), set())
        self.assertEqual(violations(base_src.replace("abbrev A", "def A")), {("reducibility_changed", "A")})
        self.assertIn(("instance_changed", "foo"), violations(base_src.replace("instance foo", "def foo")))
        self.assertEqual(violations(base_src.replace("(priority := low) bar", "bar")), {("instance_changed", "bar")})
        self.assertIn(("class_changed", "C"), violations(base_src.replace("class C", "structure C")))
        self.assertEqual(violations(base_src.replace("by exact 1", "by exact 2")), {("private_def_changed", "k")})

    def test_attributes_on_a_command_that_expands_to_a_declaration_are_kept(self) -> None:
        # Mathlib's `lemma`: its own command kind, with the same modifiers as `theorem`.
        f = self.tmp / "LemmaAttrs.lean"
        base_src = (
            "syntax (name := lemmaCmd) declModifiers group(\"lemma \" declId ppIndent(declSig) declVal) : command\n"
            "macro_rules | `($mods:declModifiers lemma $id $sig $val) => `($mods:declModifiers theorem $id $sig $val)\n\n"
            "@[simp] lemma foo (n : Nat) : n + 0 = n := Nat.add_zero n\n\n"
            "theorem t : True := trivial\n"
        )
        f.write_text(base_src, encoding="utf-8")
        base = self.pool.interface(f)
        self.assertTrue(base["ok"], base)
        f.write_text(base_src.replace("@[simp] lemma foo", "lemma foo"), encoding="utf-8")
        v = compare_interface(base, self.pool.interface(f))
        self.assertEqual({(x["kind"], x["decl"]) for x in v["violations"]}, {("attrs_changed", "foo")})

    def test_module_file_axioms_include_those_reached_through_imported_lemmas(self) -> None:
        f = self.tmp / "ModAxioms.lean"
        header = "module\n\npublic import Init\n\n"
        f.write_text(header + "public theorem foo : True := trivial\n", encoding="utf-8")
        base = self.pool.interface(f)
        self.assertTrue(base["ok"], base)
        f.write_text(header + "public theorem foo : True := (Classical.em True).elim id (fun _ => trivial)\n", encoding="utf-8")
        cand = self.pool.interface(f)
        self.assertTrue(cand["ok"], cand)
        # `lean` prints `'foo' depends on axioms: [propext, Classical.choice, Quot.sound]` for this file.
        foo = next(d for d in cand["declarations"] if d["name"] == "foo")
        self.assertEqual(sorted(foo["axioms"]), ["Classical.choice", "Quot.sound", "propext"])
        v = compare_interface(base, cand)
        self.assertEqual({(x["kind"], x["decl"]) for x in v["violations"]}, {("new_axioms", "foo")})

    def test_deriving_decidable_eq_is_filename_invariant(self) -> None:
        src = (
            "structure Pair where\n"
            "  a : Nat\n"
            "  b : Nat\n"
            "  deriving DecidableEq\n\n"
            "theorem pair_refl (p : Pair) : p = p := rfl\n"
        )
        f1 = self.tmp / "DeriveBase.lean"
        f2 = self.tmp / "DeriveCopy.lean"
        f1.write_text(src, encoding="utf-8")
        f2.write_text(src, encoding="utf-8")
        i1 = self.pool.interface(f1)
        i2 = self.pool.interface(f2)
        self.assertTrue(i1["ok"], i1)
        self.assertTrue(i2["ok"], i2)
        res = compare_interface(i1, i2)
        self.assertTrue(res["ok"], res)
