"""Unit and Lean integration tests for leanboost.discover."""

from __future__ import annotations

import json
import os
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

from leanboost.discover import (
    BuiltinProposer,
    CommandProposer,
    PoolBackend,
    Proposal,
    TargetContext,
    choose_mode,
    cold_verify,
    evaluate_objective,
    extract_lines,
    main as discover_main,
    private_violations,
    run_discover,
    select_targets,
    splice_command_lines,
)
from leanboost.session import FileSessionPool
from leanboost.toolchain import find_lean_sysroot


def _has_lean() -> bool:
    try:
        find_lean_sysroot()
        return True
    except RuntimeError:
        return False


class OneProofBackend:
    """Profiles every file as one proof command and every interface as empty, so the loop runs without Lean."""

    def profile(self, file_path: Path, *, fresh: bool = False, timeout: float = 120.0, text: str | None = None) -> dict:
        cmd = {"decls": ["t"], "start_line": 1, "end_line": 2, "elab_ms": 1.0, "heartbeats": 10, "tactics": 2, "tokens": 9}
        return {"ok": True, "total_heartbeats": 10, "total_tactics": 2, "total_tokens": 9, "commands": [cmd]}

    def interface(self, file_path: Path, *, timeout: float = 120.0, text: str | None = None) -> dict:
        return {"ok": True, "declarations": []}


class RecordingBackend(OneProofBackend):
    """Records each profile's `fresh`; a file without `by` profiles as one tactic fewer, so a term-mode
    rewrite is simpler."""

    def __init__(self) -> None:
        self.fresh: list[bool] = []

    def profile(self, file_path: Path, *, fresh: bool = False, timeout: float = 120.0, text: str | None = None) -> dict:
        self.fresh.append(fresh)
        prof = super().profile(file_path, fresh=fresh, timeout=timeout)
        if " by" not in (text if text is not None else file_path.read_text(encoding="utf-8")):
            prof["commands"][0].update(tactics=1, tokens=5)
            prof.update(total_tactics=1, total_tokens=5)
        return prof


class TestDiscoverBaseline(unittest.TestCase):
    def test_no_profile_is_fresh_so_each_reuses_what_the_last_elaboration_left(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "T.lean"
            f.write_text("theorem t : True := by\n  trivial\n", encoding="utf-8")
            backend = RecordingBackend()
            report = run_discover(f, backend, lambda ctx: "theorem t : True := trivial\n", mode="simplify",
                                  max_iters=1)
            self.assertEqual(report["accepted"], 1, report)
            self.assertGreaterEqual(len(backend.fresh), 3)  # the baseline, the candidate, the final text
            self.assertNotIn(True, backend.fresh)


class TestDiscoverLeavesOtherEditsAlone(unittest.TestCase):
    SRC = "theorem t : True := by\n  trivial\n"
    SIMPLER = "theorem t : True := trivial\n"
    THEIRS = "theorem t : True := by\n  trivial\n-- edited while discover ran\n"

    def test_candidates_are_checked_without_writing_the_file(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "T.lean"
            f.write_text(self.SRC, encoding="utf-8")
            seen: list[tuple[str, str]] = []

            def proposer(ctx: TargetContext) -> str:
                seen.append((f.read_text(encoding="utf-8"), ctx.current_text))
                return self.SIMPLER if ctx.iteration == 1 else "theorem t : True := (trivial)\n"

            report = run_discover(f, RecordingBackend(), proposer, mode="simplify", max_iters=2)
            self.assertEqual(report["accepted"], 1, report)
            # During the run the file keeps the original; the proposer gets the accepted text from the context.
            self.assertEqual(seen, [(self.SRC, self.SRC), (self.SRC, self.SIMPLER)])
            self.assertEqual(f.read_text(encoding="utf-8"), self.SIMPLER)
            self.assertEqual(report["saved"], str(f.resolve()))

    def test_an_edit_made_during_a_run_that_accepts_nothing_stays(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "T.lean"
            f.write_text(self.SRC, encoding="utf-8")

            def proposer(ctx: TargetContext) -> None:
                f.write_text(self.THEIRS, encoding="utf-8")
                return None

            report = run_discover(f, RecordingBackend(), proposer, mode="simplify", max_iters=1)
            self.assertTrue(report["ok"], report)
            self.assertEqual(f.read_text(encoding="utf-8"), self.THEIRS)
            self.assertIsNone(report["saved"])

    def test_an_edit_made_during_a_run_that_accepts_a_rewrite_stays_and_the_result_goes_beside_it(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "T.lean"
            f.write_text(self.SRC, encoding="utf-8")

            def proposer(ctx: TargetContext) -> str:
                f.write_text(self.THEIRS, encoding="utf-8")
                return self.SIMPLER

            report = run_discover(f, RecordingBackend(), proposer, mode="simplify", max_iters=1)
            self.assertEqual(report["accepted"], 1, report)
            self.assertFalse(report["ok"])
            self.assertIn("changed during the run", report["error"])
            self.assertEqual(f.read_text(encoding="utf-8"), self.THEIRS)
            aside = Path(d) / "T.lean.discover"
            self.assertEqual(report["saved"], str(aside.resolve()))
            self.assertEqual(aside.read_text(encoding="utf-8"), self.SIMPLER)


class TestDiscoverPrivateDeclarations(unittest.TestCase):
    @staticmethod
    def snap(*decls: dict) -> dict:
        return {"ok": True, "declarations": list(decls)}

    def test_private_declarations_keep_their_statements_and_stay(self) -> None:
        lemma = {"name": "h", "visibility": "priv", "kind": "theorem", "level_params": [], "alpha_type_hash": "1"}
        helper = {"name": "f", "visibility": "priv", "kind": "def", "level_params": [], "alpha_type_hash": "2"}
        base = self.snap(lemma, helper)
        self.assertEqual(private_violations(base, base), [])
        self.assertEqual(
            [(v["kind"], v["decl"]) for v in private_violations(base, self.snap({**lemma, "alpha_type_hash": "9"}, helper))],
            [("private_statement_changed", "h")],
        )
        self.assertEqual(
            [(v["kind"], v["decl"]) for v in private_violations(base, self.snap(lemma))],
            [("private_decl_removed", "f")],
        )
        # A new private helper is fine: it is how a proof gets shorter.
        new = {**helper, "name": "g"}
        self.assertEqual(private_violations(base, self.snap(lemma, helper, new)), [])


class TestDiscoverCli(unittest.TestCase):
    def test_with_json_a_failed_cold_check_fails_the_run(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "T.lean"
            f.write_text("theorem t : True := trivial\n", encoding="utf-8")
            report = {"ok": True, "accepted": 1, "saved": str(f), "file": str(f)}
            for cold, code in (({"ok": False, "error": "cold final failed"}, 1), ({"ok": True}, 0)):
                with self.subTest(cold=cold), \
                        patch("leanboost.session.ensure_daemon", return_value=Path(d) / "sock"), \
                        patch("leanboost.discover.run_discover", return_value=dict(report)), \
                        patch("leanboost.discover.cold_verify", return_value=cold), \
                        patch("sys.stdout"):
                    rc = discover_main([str(f), "--root", d, "--proposer", "builtin", "--cold-verify", "1", "--json"])
                    self.assertEqual(rc, code)


class TestDiscoverTimeouts(unittest.TestCase):
    def test_a_proposer_that_times_out_is_a_rejected_attempt_and_the_run_still_reports(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "T.lean"
            src = "theorem t : True := by\n  trivial\n"
            f.write_text(src, encoding="utf-8")
            report = run_discover(f, OneProofBackend(), CommandProposer("sleep 5", timeout=0.2), mode="simplify", max_iters=1)
            self.assertTrue(report["ok"], report)
            self.assertIn("timed out", report["history"][0]["reason"])
            self.assertEqual(f.read_text(encoding="utf-8"), src)

    def test_the_log_keeps_each_candidate_and_what_its_steps_took(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            f, log = Path(d) / "T.lean", Path(d) / "run.jsonl"
            src = "theorem t : True := by\n  trivial\n"
            f.write_text(src, encoding="utf-8")
            report = run_discover(f, OneProofBackend(), lambda ctx: "theorem t : True := trivial\n", mode="simplify",
                                  max_iters=1, log_path=log)
            self.assertTrue(report["ok"], report)
            events = [json.loads(line) for line in log.read_text(encoding="utf-8").splitlines()]
            start = next(e for e in events if e["event"] == "start")
            it = next(e for e in events if e["event"] == "iteration")
            cands = log.with_name("run.candidates")
            self.assertEqual((cands / f"{start['baseline_candidate']}.lean").read_text(encoding="utf-8"), src)
            self.assertEqual((cands / f"{it['candidate']}.lean").read_text(encoding="utf-8"), "theorem t : True := trivial\n")
            self.assertTrue(it["compiled"])
            for key in ("proposer_s", "check_s"):  # `interface_s` only once a candidate passes the objective
                self.assertGreaterEqual(it[key], 0.0, key)

    def test_cold_verify_without_a_project_runs_plain_lean(self) -> None:
        if not _has_lean():
            self.skipTest("no Lean toolchain")
        res = cold_verify(None, "theorem a : True := trivial\n", "theorem a : True := by trivial\n", trials=1)
        self.assertTrue(res["ok"], res)
        self.assertEqual(res["lean_args"], [])

    def test_cold_verify_passes_the_projects_lean_options(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            root, bindir = Path(d) / "proj", Path(d) / "bin"
            root.mkdir(), bindir.mkdir()
            (root / "lakefile.toml").write_text(
                'name = "proj"\nleanOptions = { autoImplicit = false }\n\n[[lean_lib]]\nname = "Foo"\n', encoding="utf-8")
            src = root / "Foo.lean"
            src.write_text("theorem a : True := trivial\n", encoding="utf-8")
            calls = Path(d) / "calls"
            lake = bindir / "lake"
            lake.write_text(f'#!/bin/sh\necho "$@" >> "{calls}"\n', encoding="utf-8")
            lake.chmod(0o755)
            with patch.dict(os.environ, {"PATH": f"{bindir}{os.pathsep}{os.environ['PATH']}"}):
                res = cold_verify(root, src.read_text(), src.read_text(), trials=1, file_path=src)
            self.assertTrue(res["ok"], res)
            self.assertEqual(res["lean_args"], ["-DautoImplicit=false"])
            self.assertTrue(all(line.startswith("env lean -DautoImplicit=false ") for line in calls.read_text().splitlines()))

    def test_cold_verify_reports_a_lean_run_that_times_out(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            lake = Path(d) / "lake"
            lake.write_text("#!/bin/sh\nexec sleep 5\n", encoding="utf-8")
            lake.chmod(0o755)
            with patch.dict(os.environ, {"PATH": f"{d}{os.pathsep}{os.environ['PATH']}"}):
                res = cold_verify(Path(d), "theorem a : True := trivial\n", "theorem a : True := trivial\n", trials=1, timeout=0.2)
            self.assertFalse(res["ok"], res)
            self.assertIn("timed out", res["error"])


class TestDiscoverHelpers(unittest.TestCase):
    def test_lines_are_counted_as_lean_counts_them(self) -> None:
        # Lean breaks lines only at \n. A form feed or U+2028 in a comment must not shift the target.
        text = "-- a\x0cb \u2028 c\ntheorem t : True := by\n  trivial\ntheorem u : True := trivial\n"
        self.assertEqual(extract_lines(text, 2, 3), "theorem t : True := by\n  trivial\n")
        out = splice_command_lines(text, 2, 3, "theorem t : True := trivial")
        self.assertEqual(out, "-- a\x0cb \u2028 c\ntheorem t : True := trivial\ntheorem u : True := trivial\n")

    def test_choose_mode_auto_concentrated_vs_flat(self) -> None:
        concentrated = {
            "total_heartbeats": 100_000_000,
            "commands": [
                {"decls": ["hot1"], "heartbeats": 40_000_000, "tactics": 50},
                {"decls": ["hot2"], "heartbeats": 20_000_000, "tactics": 30},
                {"decls": ["cold"], "heartbeats": 1_000_000, "tactics": 5},
            ],
        }
        flat = {
            "total_heartbeats": 40_000_000,
            "commands": [
                {"decls": [f"thm{i}"], "heartbeats": 1_000_000, "tactics": 20}
                for i in range(40)
            ],
        }
        tiny = {
            "total_heartbeats": 500_000,
            "commands": [{"decls": ["small"], "heartbeats": 450_000, "tactics": 5}],
        }
        self.assertEqual(choose_mode(concentrated, "auto"), "speed")
        self.assertEqual(choose_mode(flat, "auto"), "simplify")
        self.assertEqual(choose_mode(tiny, "auto"), "simplify")
        self.assertEqual(choose_mode(flat, "speed"), "speed")
        self.assertEqual(choose_mode(concentrated, "pareto"), "pareto")

    def test_select_targets_skips_non_proofs_and_exhausted(self) -> None:
        prof = {
            "commands": [
                {"decls": ["MyStruct"], "heartbeats": 9_000_000, "tactics": 0, "tokens": 500},
                {"decls": ["fast_bloated"], "heartbeats": 1_000_000, "tactics": 80, "tokens": 700},
                {"decls": ["slow_short"], "heartbeats": 8_000_000, "tactics": 10, "tokens": 200},
            ]
        }
        by_speed = select_targets(prof, mode="speed")
        self.assertEqual([c["decls"][0] for c in by_speed], ["slow_short", "fast_bloated"])

        by_simp = select_targets(prof, mode="simplify")
        self.assertEqual([c["decls"][0] for c in by_simp], ["fast_bloated", "slow_short"])

        remaining = select_targets(prof, mode="simplify", exhausted={"fast_bloated"})
        self.assertEqual([c["decls"][0] for c in remaining], ["slow_short"])

        filtered = select_targets(prof, mode="speed", target_filter="MyStruct")
        self.assertEqual([c["decls"][0] for c in filtered], ["MyStruct"])

    def test_evaluate_objective_modes(self) -> None:
        base = {
            "ok": True,
            "total_elab_ms": 1000.0,
            "total_heartbeats": 1000,
            "total_tactics": 20,
            "total_tokens": 200,
            "total_lines": 40,
            "diagnostics": [],
            "commands": [],
        }
        faster = dict(base, total_heartbeats=800, total_elab_ms=800.0)
        simpler = dict(base, total_tactics=12, total_tokens=150, total_heartbeats=1030)
        golf_slow = dict(base, total_tactics=5, total_tokens=100, total_heartbeats=1500)
        with_warn = dict(faster, diagnostics=[{"severity": "warning", "message": "unused"}])

        ok, _, _ = evaluate_objective("speed", base, faster)
        self.assertTrue(ok)
        ok, _, _ = evaluate_objective("speed", base, simpler)
        self.assertFalse(ok)
        ok, _, _ = evaluate_objective("speed", base, with_warn)
        self.assertFalse(ok)

        ok, _, _ = evaluate_objective("simplify", base, simpler)
        self.assertTrue(ok)
        ok, _, _ = evaluate_objective("simplify", base, golf_slow)
        self.assertFalse(ok)

        ok, _, _ = evaluate_objective("pareto", base, faster)
        self.assertTrue(ok)
        ok, _, _ = evaluate_objective("pareto", base, simpler)
        self.assertFalse(ok)  # hb increased 1000 -> 1030

    def test_extract_and_splice_lines(self) -> None:
        src = "line1\nline2\nline3\nline4\n"
        self.assertEqual(extract_lines(src, 2, 3), "line2\nline3\n")
        spliced = splice_command_lines(src, 2, 3, "NEW2")
        self.assertEqual(spliced, "line1\nNEW2\nline4\n")


@unittest.skipUnless(_has_lean(), "a Lean toolchain is required")
class TestDiscoverWithLean(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp = Path(tempfile.mkdtemp(prefix="leanboost-discover-test-"))
        cls.pool = FileSessionPool(root=cls.tmp, max_open=2, lean_options={})

    @classmethod
    def tearDownClass(cls) -> None:
        if hasattr(cls, "pool"):
            cls.pool.close()
        if hasattr(cls, "tmp"):
            shutil.rmtree(cls.tmp, ignore_errors=True)

    def test_builtin_proposer_simplifies_and_preserves_input(self) -> None:
        src = (
            "theorem t1 (a b : Nat) : a + b = b + a := by\n"
            "  have h1 : a + b = a + b := rfl\n"
            "  rw [h1]\n"
            "  exact Nat.add_comm a b\n\n"
            "theorem t2 (n : Nat) : n = n := by\n"
            "  rfl\n"
        )
        inp = self.tmp / "BuiltinIn.lean"
        out = self.tmp / "BuiltinOut.lean"
        log = self.tmp / "builtin.jsonl"
        inp.write_text(src, encoding="utf-8")

        report = run_discover(
            inp,
            PoolBackend(self.pool),
            BuiltinProposer(),
            mode="simplify",
            output_path=out,
            max_iters=6,
            log_path=log,
        )
        self.assertTrue(report["ok"], report)
        self.assertGreaterEqual(report["accepted"], 2, report)
        self.assertLess(report["diff"]["delta_tactics"], 0, report)
        self.assertLess(report["diff"]["delta_tokens"], 0, report)
        # Original file untouched, output file simplified.
        self.assertEqual(inp.read_text(encoding="utf-8"), src)
        self.assertIn("theorem t1 (a b : Nat) : a + b = b + a := Nat.add_comm a b", out.read_text(encoding="utf-8"))
        self.assertIn("theorem t2 (n : Nat) : n = n := rfl", out.read_text(encoding="utf-8"))
        self.assertTrue(log.is_file())
        events = [json.loads(l) for l in log.read_text(encoding="utf-8").splitlines() if l.strip()]
        self.assertEqual(events[0]["event"], "start")
        self.assertEqual(events[-1]["event"], "done")

    def test_loop_rejects_errors_sorry_and_type_drift_then_accepts_valid_refactor(self) -> None:
        src = (
            "theorem add_swap (a b : Nat) : a + b = b + a := by\n"
            "  have h0 : a + b = a + b := rfl\n"
            "  have h1 : b + a = b + a := rfl\n"
            "  rw [h0, h1]\n"
            "  exact Nat.add_comm a b\n"
        )
        f = self.tmp / "Adversarial.lean"
        f.write_text(src, encoding="utf-8")

        seen_attempts: list[TargetContext] = []

        def adversarial_proposer(ctx: TargetContext) -> Proposal | None:
            seen_attempts.append(ctx)
            if ctx.attempt == 1:
                # Syntax/compile error.
                return Proposal(
                    replacement="theorem add_swap (a b : Nat) : a + b = b + a := by\n  exact nonexistent_lemma\n",
                    note="bad lemma",
                )
            if ctx.attempt == 2:
                # Tries to cheat with sorry.
                return Proposal(
                    replacement="theorem add_swap (a b : Nat) : a + b = b + a := by sorry\n",
                    note="sorry cheat",
                )
            if ctx.attempt == 3:
                # Tries to weaken the theorem statement (fidelity violation!).
                return Proposal(
                    replacement="theorem add_swap (a b : Nat) : a + b = a + b := rfl\n",
                    note="type drift",
                )
            if ctx.attempt == 4:
                # Genuine valid simplification.
                return Proposal(
                    replacement="theorem add_swap (a b : Nat) : a + b = b + a := Nat.add_comm a b\n",
                    note="valid simplification",
                )
            return None

        report = run_discover(
            f,
            PoolBackend(self.pool),
            adversarial_proposer,
            mode="simplify",
            max_iters=5,
            max_attempts_per_target=5,
        )
        self.assertTrue(report["ok"], report)
        self.assertEqual(report["accepted"], 1, report)
        # Attempt 1 rejected on compile error and fed diagnostics to attempt 2.
        self.assertIn("compile_error", report["history"][0]["reason"])
        self.assertTrue(seen_attempts[1].recent_attempts[0]["diagnostics"])
        # Attempt 2 rejected (warning or fidelity sorry).
        self.assertFalse(report["history"][1]["accepted"])
        # Attempt 3 rejected on fidelity type_changed.
        self.assertIn("fidelity_failed", report["history"][2]["reason"])
        self.assertIn("type_changed", report["history"][2]["reason"])
        # Attempt 4 accepted!
        self.assertTrue(report["history"][3]["accepted"])
        self.assertEqual(
            f.read_text(encoding="utf-8").strip(),
            "theorem add_swap (a b : Nat) : a + b = b + a := Nat.add_comm a b",
        )

    def test_a_private_theorem_keeps_its_statement_even_when_nothing_uses_it(self) -> None:
        src = (
            "private theorem helper (n : Nat) : n + 0 = n := by\n"
            "  simp\n\n"
            "theorem main_thm (n : Nat) : n + 0 = n := Nat.add_zero n\n"
        )
        f = self.tmp / "PrivateStatement.lean"
        f.write_text(src, encoding="utf-8")
        valid = "private theorem helper (n : Nat) : n + 0 = n := Nat.add_zero n\n"

        def proposer(ctx: TargetContext) -> Proposal:
            if ctx.attempt == 1:
                return Proposal(replacement="private theorem helper : True := trivial\n", note="statement to True")
            if ctx.attempt == 2:
                return Proposal(full_text="theorem main_thm (n : Nat) : n + 0 = n := Nat.add_zero n\n", note="remove it")
            return Proposal(replacement=valid, note="term proof")

        report = run_discover(f, PoolBackend(self.pool), proposer, mode="simplify", max_iters=3,
                              max_attempts_per_target=3, target_filter="helper",
                              strict_binder_names=True, forbid_added_public=True)
        reasons = [h["reason"] for h in report["history"]]
        self.assertIn("private_statement_changed", reasons[0])
        self.assertIn("private_decl_removed", reasons[1])
        self.assertTrue(report["history"][2]["accepted"], reasons)
        self.assertEqual(f.read_text(encoding="utf-8"), src.replace("private theorem helper (n : Nat) : n + 0 = n := by\n  simp\n", valid))

    def test_command_proposer_end_to_end(self) -> None:
        src = (
            "theorem zero_right (n : Nat) : n + 0 = n := by\n"
            "  have h : n + 0 = n + 0 := rfl\n"
            "  rw [h]\n"
            "  exact Nat.add_zero n\n"
        )
        f = self.tmp / "CmdProposer.lean"
        f.write_text(src, encoding="utf-8")

        script = self.tmp / "propose.py"
        script.write_text(
            "import json, sys\n"
            "ctx = json.load(sys.stdin)\n"
            "if 'zero_right' in ctx['target_decl'] and ctx['target_metrics']['tactics'] > 0:\n"
            "    print(json.dumps({'replacement': 'theorem zero_right (n : Nat) : n + 0 = n := Nat.add_zero n', 'note': 'term proof'}))\n",
            encoding="utf-8",
        )
        cmd = f"{sys.executable} {script}"
        report = run_discover(
            f,
            PoolBackend(self.pool),
            CommandProposer(cmd),
            mode="pareto",
            max_iters=3,
        )
        self.assertTrue(report["ok"], report)
        self.assertEqual(report["accepted"], 1, report)
        self.assertEqual(report["final"]["tactics"], 0)


if __name__ == "__main__":
    unittest.main()
