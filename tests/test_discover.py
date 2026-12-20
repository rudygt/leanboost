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
    describe_attempt,
    evaluate_objective,
    extract_lines,
    extract_scope_header,
    format_target_prompt,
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

    def profile(self, file_path: Path, *, fresh: bool = False, timeout: float = 120.0) -> dict:
        cmd = {"decls": ["t"], "start_line": 1, "end_line": 2, "elab_ms": 1.0, "heartbeats": 10, "tactics": 2, "tokens": 9}
        return {"ok": True, "total_heartbeats": 10, "total_tactics": 2, "total_tokens": 9, "commands": [cmd]}

    def interface(self, file_path: Path, *, timeout: float = 120.0) -> dict:
        return {"ok": True, "declarations": []}


class TwoProofBackend:
    """Each line `<name> <n>` is one proof with n tactics and n tokens, so shrinking n is always accepted."""

    def profile(self, file_path: Path, *, fresh: bool = False, timeout: float = 120.0) -> dict:
        cmds = []
        for i, line in enumerate(file_path.read_text(encoding="utf-8").splitlines(), start=1):
            name, n = line.split()
            cmds.append({"decls": [name], "start_line": i, "end_line": i, "elab_ms": 1.0,
                         "heartbeats": 10, "tactics": int(n), "tokens": int(n)})
        tac = sum(c["tactics"] for c in cmds)
        return {"ok": True, "total_heartbeats": 10 * len(cmds), "total_tactics": tac, "total_tokens": tac, "commands": cmds}

    def interface(self, file_path: Path, *, timeout: float = 120.0) -> dict:
        return {"ok": True, "declarations": []}


def _shrink(ctx: TargetContext) -> Proposal:
    name, n = ctx.target_source.split()
    return Proposal(replacement=f"{name} {int(n) - 1}\n")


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

    def test_cold_verify_reports_a_lean_run_that_times_out(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            lake = Path(d) / "lake"
            lake.write_text("#!/bin/sh\nexec sleep 5\n", encoding="utf-8")
            lake.chmod(0o755)
            with patch.dict(os.environ, {"PATH": f"{d}{os.pathsep}{os.environ['PATH']}"}):
                res = cold_verify(Path(d), "theorem a : True := trivial\n", "theorem a : True := trivial\n", trials=1, timeout=0.2)
            self.assertFalse(res["ok"], res)
            self.assertIn("timed out", res["error"])


class TestTargetRotation(unittest.TestCase):
    def test_accepted_edits_rotate_targets_and_retire_them_at_the_cap(self) -> None:
        def run(cap: int, iters: int) -> list[str]:
            with tempfile.TemporaryDirectory() as d:
                f = Path(d) / "T.lean"
                f.write_text("big 10\nsmall 5\n", encoding="utf-8")
                rep = run_discover(f, TwoProofBackend(), _shrink, mode="simplify", max_iters=iters,
                                   max_accepts_per_target=cap)
                self.assertTrue(all(h["accepted"] for h in rep["history"]), rep["history"])
                return [h["target"].split(".")[-1] for h in rep["history"]]
        # Rotation: the other proof is tried before the same one is edited again; the cap retires both after 2.
        self.assertEqual(run(cap=2, iters=6), ["big", "small", "big", "small"])
        # Without a cap the rotation continues.
        self.assertEqual(run(cap=0, iters=5), ["big", "small", "big", "small", "big"])


class TestDiscoverHelpers(unittest.TestCase):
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

    def test_select_targets_rotates_to_targets_with_fewer_accepts(self) -> None:
        prof = {"commands": [
            {"decls": ["big"], "tactics": 30, "tokens": 300, "heartbeats": 1, "start_line": 1},
            {"decls": ["mid"], "tactics": 20, "tokens": 200, "heartbeats": 1, "start_line": 10},
            {"decls": ["small"], "tactics": 10, "tokens": 100, "heartbeats": 1, "start_line": 20},
        ]}
        names = lambda ts: [t["decls"][0] for t in ts]
        self.assertEqual(names(select_targets(prof, mode="simplify")), ["big", "mid", "small"])
        keys = {t["decls"][0]: k for t in prof["commands"] for k in [__import__("leanboost.fidelity", fromlist=["_decl_key"])._decl_key(t)]}
        rotated = select_targets(prof, mode="simplify", accepted={keys["big"]: 1})
        self.assertEqual(names(rotated), ["mid", "small", "big"])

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


class TestPromptContext(unittest.TestCase):
    SRC = "\n".join(['module', 'public import Mathlib.Tactic', 'namespace A', 'variable {x : Nat}', 'namespace Closed', 'variable (gone : Nat)', 'end Closed', '/- a block comment', 'namespace Fake', '-/', 'section', 'variable [inst : Inhabited Nat]', '  (h : x = x)', 'open Nat in', 'theorem helper : True := trivial', 'open Nat', 'theorem target : True := by', '  trivial'])

    def test_scope_header_keeps_open_scopes_and_drops_closed_ones(self) -> None:
        hdr = extract_scope_header(self.SRC, 17)
        self.assertIn("public import Mathlib.Tactic", hdr)
        self.assertIn("namespace A", hdr)
        self.assertIn("variable {x : Nat}", hdr)
        self.assertIn("variable [inst : Inhabited Nat]\n  (h : x = x)", hdr)  # continuation kept
        self.assertIn("open Nat", hdr)
        self.assertNotIn("Closed", hdr)  # scope ended before the target
        self.assertNotIn("gone", hdr)
        self.assertNotIn("Fake", hdr)  # inside a block comment
        self.assertNotIn("open Nat in", hdr)  # applies to one command only
        self.assertLess(hdr.index("namespace A"), hdr.index("section"))

    def test_scope_header_sees_variables_past_the_first_40_lines(self) -> None:
        src = "namespace A\n" + "theorem t : True := trivial\n" * 50 + "variable [late : Inhabited Nat]\ntheorem u : True := trivial\n"
        self.assertIn("late", extract_scope_header(src, 53))

    def test_failed_attempt_shows_candidate_relative_line_and_target_deltas(self) -> None:
        compile_fail = {
            "attempt": 1, "reason": "compile_error: boom",
            "diagnostics": [{"line": 12, "severity": "error", "message": "unknown identifier `foo`"}],
            "candidate": "theorem t : True := by\n  exact foo\n",
        }
        text = "\n".join(describe_attempt(compile_fail, mode="simplify", start_line=11))
        self.assertIn("compile error at target line 2: unknown identifier `foo`", text)
        self.assertIn("exact foo", text)
        self.assertEqual(text.count("unknown identifier"), 1)  # not repeated
        not_simpler = {"attempt": 2, "reason": "not_pareto_simpler: tac 175->176, tok 2931->2939",
                       "delta_tactics": 1, "delta_tokens": 8, "delta_heartbeats": -10}
        text = "\n".join(describe_attempt(not_simpler, mode="simplify", start_line=11))
        self.assertIn("tactics +1, tokens +8", text)
        self.assertNotIn("175", text)  # whole-file totals are not shown
        long_err = dict(compile_fail, diagnostics=[{"line": 12, "message": "x" * 5000}])
        self.assertLess(len("\n".join(describe_attempt(long_err, mode="simplify", start_line=11))), 900)

    def test_prompt_includes_rendered_attempts(self) -> None:
        prompt = format_target_prompt(
            mode="simplify", target_decl="t", start_line=11, end_line=12,
            target_source="theorem t : True := trivial\n", file_header="namespace A",
            target_metrics={"heartbeats": 1, "elab_ms": 1.0, "tactics": 1, "tokens": 5},
            recent_attempts=[{"attempt": 1, "reason": "compile_error: boom", "diagnostics": [],
                              "candidate": "theorem t : True := nope"}],
        )
        self.assertIn("Candidate tried:", prompt)
        self.assertIn("theorem t : True := nope", prompt)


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
