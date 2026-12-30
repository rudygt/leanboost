"""Unit and Lean integration tests for leanboost.discover."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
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
    check_proof_rules,
    choose_mode,
    cold_verify,
    describe_attempt,
    evaluate_objective,
    extract_lines,
    extract_scope_header,
    format_target_prompt,
    judge_candidate,
    run_discover,
    select_targets,
    splice_command_lines,
)
from leanboost.session import FileSessionPool, default_session_dir, ensure_daemon, stop_daemon
from leanboost.toolchain import find_lean_sysroot, lean_version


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


class StepBackend:
    """Each line `<name> <tokens> <heartbeats>` is one proof, so a proposer can move both metrics."""

    def profile(self, file_path: Path, *, fresh: bool = False, timeout: float = 120.0) -> dict:
        cmds = []
        for i, line in enumerate(file_path.read_text(encoding="utf-8").splitlines(), start=1):
            name, tok, hb = line.split()
            cmds.append({"decls": [name], "start_line": i, "end_line": i, "elab_ms": 1.0,
                         "heartbeats": int(hb), "tactics": int(tok), "tokens": int(tok)})
        return {"ok": True, "total_heartbeats": sum(c["heartbeats"] for c in cmds),
                "total_tactics": sum(c["tactics"] for c in cmds), "total_tokens": sum(c["tokens"] for c in cmds),
                "commands": cmds}

    def interface(self, file_path: Path, *, timeout: float = 120.0) -> dict:
        return {"ok": True, "declarations": []}


def _scripted(steps: list[tuple[int, int]]):
    """Proposer that applies the next (token change, heartbeat change) to the target each call."""
    it = iter(steps)

    def propose(ctx: TargetContext) -> Proposal:
        name, tok, hb = ctx.target_source.split()
        dt, dh = next(it)
        return Proposal(replacement=f"{name} {int(tok) + dt} {int(hb) + dh}\n")
    return propose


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


    def test_cold_verify_uses_the_projects_own_lake(self) -> None:
        with tempfile.TemporaryDirectory() as d, patch("leanboost.discover.project_lake", return_value="/none/lake") as lake:
            with self.assertRaises(FileNotFoundError):
                cold_verify(Path(d), "", "", trials=1)
            lake.assert_called_once_with(Path(d))
            lake.side_effect = RuntimeError("no `lake`")
            self.assertEqual(cold_verify(Path(d), "", "", trials=1)["error"], "no `lake`")


class TestProofRules(unittest.TestCase):
    def test_check_proof_rules(self) -> None:
        d = {"delta_heartbeats": 50, "delta_tokens": -4}
        self.assertTrue(check_proof_rules(d)[0])
        self.assertTrue(check_proof_rules(d, hb_budget="proof", proof_hb_change=-80)[0])
        ok, why = check_proof_rules(d, hb_budget="proof", proof_hb_change=-20)
        self.assertFalse(ok)
        self.assertTrue(why.startswith("not_proof_budget"), why)
        ok, why = check_proof_rules(d, min_token_cut=5)
        self.assertFalse(ok)
        self.assertTrue(why.startswith("not_min_cut"), why)
        # Minimum effect: a heartbeats-only step must save >= 1% of the proof's heartbeats.
        hb_only = {"delta_heartbeats": -161, "delta_tokens": 0, "delta_tactics": 0}
        ok, why = check_proof_rules(hb_only, target_heartbeats=100_000, min_hb_effect=0.01)
        self.assertFalse(ok)
        self.assertTrue(why.startswith("below_min_effect"), why)
        self.assertTrue(check_proof_rules(hb_only, target_heartbeats=10_000, min_hb_effect=0.01)[0])
        self.assertTrue(check_proof_rules(hb_only, target_heartbeats=100_000)[0])  # off by default
        # A step that also simplifies is not subject to it.
        self.assertTrue(check_proof_rules(dict(hb_only, delta_tokens=-1), target_heartbeats=100_000,
                                          min_hb_effect=0.01)[0])

    def _run(self, steps, **kw):
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "T.lean"
            f.write_text("p 100 1000\n", encoding="utf-8")
            rep = run_discover(f, StepBackend(), _scripted(steps), mode="simplify", max_iters=len(steps),
                               max_accepts_per_target=0, **kw)
            return [h["accepted"] for h in rep["history"]], rep

    def test_proof_budget_lets_saved_heartbeats_pay_for_a_later_step(self) -> None:
        # -30 hb, then +20 (running -10: ok), then +20 (running +10: rejected), then -5 (ok).
        acc, rep = self._run([(-5, -30), (-5, 20), (-5, 20), (-5, -5)], hb_budget="proof")
        self.assertEqual(acc, [True, True, False, True])
        self.assertTrue(rep["history"][2]["reason"].startswith("not_proof_budget"))
        # The per-step rule alone (simplify allows +5%) accepts all four.
        self.assertEqual(self._run([(-5, -30), (-5, 20), (-5, 20), (-5, -5)])[0], [True] * 4)

    def test_min_token_cut_rejects_small_edits(self) -> None:
        acc, rep = self._run([(-1, -10), (-3, -10), (-2, -10)], min_token_cut=3)
        self.assertEqual(acc, [False, True, False])
        self.assertTrue(rep["history"][0]["reason"].startswith("not_min_cut"))

    def test_heartbeat_only_steps_need_a_minimum_effect(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "T.lean"
            f.write_text("p 100 1000\n", encoding="utf-8")
            # Pareto accepts any drop; -5 hb is 0.5% of the proof (noise), -20 hb is 2%.
            rep = run_discover(f, StepBackend(), _scripted([(0, -5), (0, -20)]), mode="pareto", max_iters=2,
                               max_accepts_per_target=0)
            self.assertEqual([h["accepted"] for h in rep["history"]], [False, True])
            self.assertTrue(rep["history"][0]["reason"].startswith("below_min_effect"), rep["history"][0])
            rep = run_discover(f, StepBackend(), _scripted([(0, -5)]), mode="pareto", max_iters=1,
                               min_hb_effect=0)
            self.assertTrue(rep["history"][0]["accepted"])

    def test_accepted_steps_log_the_original_and_the_replacement(self) -> None:
        acc, rep = self._run([(-5, -30)])
        self.assertEqual(rep["history"][0]["original"].strip(), "p 100 1000")
        self.assertEqual(rep["history"][0]["replacement"].strip(), "p 95 970")

    def test_rules_reach_the_proposer(self) -> None:
        seen = []

        def propose(ctx: TargetContext) -> Proposal:
            seen.append(dict(ctx.rules))
            name, tok, hb = ctx.target_source.split()
            return Proposal(replacement=f"{name} {int(tok) - 5} {int(hb) - 7}\n")
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "T.lean"
            f.write_text("p 100 1000\n", encoding="utf-8")
            run_discover(f, StepBackend(), propose, mode="simplify", max_iters=2, max_accepts_per_target=0,
                         hb_budget="proof", min_token_cut=3)
        rules = {"hb_budget": "proof", "proof_hb_change": 0, "min_token_cut": 3, "min_hb_effect": 0.01,
                 "min_hb_gain": 0.01, "target_heartbeats": 1000}
        self.assertEqual(seen, [rules, {**rules, "proof_hb_change": -7, "target_heartbeats": 993}])

    def test_a_proposer_gets_the_loops_verdict_from_the_same_rules(self) -> None:
        """`min_hb_effect` was once applied by the loop only: a proposer's own test then said an edit would pass."""
        verdicts = []

        def propose(ctx: TargetContext) -> Proposal:
            name, tok, hb = ctx.target_source.split()
            replacement = f"{name} {tok} {int(hb) - 5}\n"
            with tempfile.TemporaryDirectory() as d:
                new = Path(d) / "T.lean"
                new.write_text(replacement, encoding="utf-8")
                best = StepBackend().profile(Path(ctx.file_path))
                verdicts.append(judge_candidate(ctx.mode, best, StepBackend().profile(new), ctx.rules)[:2])
            return Proposal(replacement=replacement)
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "T.lean"
            f.write_text("p 100 1000\n", encoding="utf-8")
            report = run_discover(f, StepBackend(), propose, mode="pareto", max_iters=1)
        self.assertEqual(verdicts, [(report["history"][0]["accepted"], report["history"][0]["reason"])])
        self.assertTrue(verdicts[0][1].startswith("below_min_effect"), verdicts)


class TestProposerErrors(unittest.TestCase):
    def test_a_failing_proposer_stops_the_run_without_retiring_targets(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "T.lean"
            src = "p 100 1000\nq 50 500\n"
            f.write_text(src, encoding="utf-8")
            rep = run_discover(f, StepBackend(), CommandProposer("echo out of credits >&2; exit 1"),
                               mode="simplify", max_iters=10, max_proposer_errors=3)
            self.assertEqual(rep["stopped"], "proposer_failing")
            self.assertEqual(len(rep["history"]), 3)
            self.assertTrue(all(h["reason"].startswith("proposer_error") for h in rep["history"]))
            # Not retired: the same (hottest) target is tried each time.
            self.assertEqual({h["target"] for h in rep["history"]}, {rep["history"][0]["target"]})
            self.assertEqual(f.read_text(encoding="utf-8"), src)

    def test_an_empty_answer_is_still_no_proposal(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "T.lean"
            f.write_text("p 100 1000\n", encoding="utf-8")
            rep = run_discover(f, StepBackend(), CommandProposer("true"), mode="simplify", max_iters=3)
            self.assertIsNone(rep["stopped"])
            self.assertTrue(rep["history"][0]["reason"].startswith("no_proposal"))


    def test_an_empty_replacement_is_a_decline_not_a_deletion(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "T.lean"
            f.write_text("p 100 1000\n", encoding="utf-8")
            rep = run_discover(f, StepBackend(), CommandProposer("""echo '{"replacement": "  ", "note": "skip"}'"""),
                               mode="simplify", max_iters=3)
            self.assertIsNone(rep["stopped"])
            self.assertEqual(len(rep["history"]), 1)  # declined, so retired
            self.assertTrue(rep["history"][0]["reason"].startswith("no_proposal"), rep["history"][0])
            self.assertEqual(f.read_text(encoding="utf-8"), "p 100 1000\n")

    def test_an_unchanged_proof_retires_the_target_at_once(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "T.lean"
            f.write_text("p 100 1000\nq 50 500\n", encoding="utf-8")
            rep = run_discover(f, StepBackend(), lambda ctx: Proposal(replacement=ctx.target_source), mode="simplify",
                               max_iters=5)
            self.assertEqual([h["reason"] for h in rep["history"]], ["no_change", "no_change"])
            self.assertEqual(len({h["target"] for h in rep["history"]}), 2)

    def test_a_baseline_that_fails_says_why(self) -> None:
        class Broken(StepBackend):
            def profile(self, file_path, *, fresh=False, timeout=120.0):
                return {"ok": False, "diagnostics": [{"severity": "error", "line": 3,
                                                      "message": "unknown identifier 'foo'"}]}
        with tempfile.TemporaryDirectory() as d:
            f = Path(d) / "T.lean"
            f.write_text("p 100 1000\n", encoding="utf-8")
            rep = run_discover(f, Broken(), _shrink, mode="simplify", max_iters=1)
        self.assertFalse(rep["ok"])
        self.assertIn("line 3: unknown identifier 'foo'", rep["error"])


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
        text = "\n".join(describe_attempt(compile_fail, start_line=11))
        self.assertIn("compile error at target line 2: unknown identifier `foo`", text)
        self.assertIn("exact foo", text)
        self.assertEqual(text.count("unknown identifier"), 1)  # not repeated
        not_simpler = {"attempt": 2, "reason": "not_pareto_simpler: tac 175->176, tok 2931->2939",
                       "delta_tactics": 1, "delta_tokens": 8, "delta_heartbeats": -10}
        text = "\n".join(describe_attempt(not_simpler, start_line=11))
        self.assertIn("tactics +1, tokens +8", text)
        self.assertNotIn("175", text)  # whole-file totals are not shown
        long_err = dict(compile_fail, diagnostics=[{"line": 12, "message": "x" * 5000}])
        self.assertLess(len("\n".join(describe_attempt(long_err, start_line=11))), 900)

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

    def test_prompt_states_the_rules_and_what_reviewers_turn_down(self) -> None:
        def prompt(mode: str, **rules) -> str:
            return format_target_prompt(mode=mode, target_decl="t", start_line=1, end_line=1, target_source="x\n",
                                        file_header="", target_metrics={}, recent_attempts=[], rules=rules)
        simplify = prompt("simplify", hb_budget="proof", proof_hb_change=-1500, min_token_cut=3, min_hb_effect=0.01)
        for part in ("Accepted only if: tactics and tokens must not increase", "accepted edits so far: -1,500",
                     "at least 3 tokens must go", "Not worth proposing"):
            self.assertIn(part, simplify)
        self.assertNotIn("changes only heartbeats", simplify)  # such an edit never passes there
        self.assertIn("changes only heartbeats must save at least 1% of", prompt("pareto", min_hb_effect=0.01))
        self.assertNotIn("tokens must go", prompt("pareto"))
        speed = prompt("speed", min_hb_gain=0.005)
        self.assertIn("must drop by at least 0.5%;", speed)
        self.assertNotIn("Not worth proposing", speed)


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


@unittest.skipUnless(_has_lean(), "a Lean toolchain is required")
class TestProposerTools(unittest.TestCase):
    """`examples/discover_mcp.py`, as an agent uses it."""

    SOURCE = ("theorem first : True := trivial\n\ntheorem swap (p q : Prop) (hp : p) (hq : q) : q ∧ p := by\n"
              "  constructor\n  · exact hq\n  · exact hp\n")

    def test_an_agent_tests_its_edits_in_the_loops_session(self) -> None:
        tmp = Path(tempfile.mkdtemp(prefix="leanboost-discover-mcp-")).resolve()  # the loop finds its session by the real path
        self.addCleanup(shutil.rmtree, tmp, True)
        root = tmp / "proj"
        (root / ".lake").mkdir(parents=True)
        (root / "lean-toolchain").write_text(f"leanprover/lean4:v{lean_version(find_lean_sysroot())}\n")
        file = root / "T.lean"
        file.write_text(self.SOURCE, encoding="utf-8")
        self.addCleanup(stop_daemon, default_session_dir(root))
        ensure_daemon(default_session_dir(root), root)
        rules = {"hb_budget": "step", "min_token_cut": 3}
        (tmp / "ctx.json").write_text(json.dumps({
            "file_path": str(file), "start_line": 3, "end_line": 6, "mode": "simplify", "rules": rules, "target_decl": "swap"}))
        head = "theorem swap (p q : Prop) (hp : p) (hq : q) : q ∧ p := "
        calls = [("evaluate_candidate", {"replacement": head + "⟨hq, hp⟩"}),
                 ("evaluate_candidate", {"replacement": head + "by\n  constructor\n  · simp only [Nat.add_zero]\n  · exact hp"}),
                 ("evaluate_candidate", {"replacement": "theorem swap (p q : Prop) (hp : p) (_ : q) : p := hp"}),
                 ("goals", {"line": 4, "col": 4}), ("try_tactics", {"line": 3, "col": 4, "tactics": ["assumption", "exact hp"]}),
                 ("goals", {})]
        messages = [{"id": 0, "method": "initialize"}, {"method": "notifications/initialized"}, {"id": 1, "method": "tools/list"},
                    {"id": 2, "method": "nope"},
                    *({"id": 10 + i, "method": "tools/call", "params": {"name": n, "arguments": a}} for i, (n, a) in enumerate(calls))]
        script = Path(__file__).resolve().parents[1] / "examples" / "discover_mcp.py"
        run = subprocess.run([sys.executable, str(script)], input="".join(json.dumps(m) + "\n" for m in messages), text=True,
                             capture_output=True, timeout=120, cwd=root, check=False,
                             env={**os.environ, "LB_CTX": str(tmp / "ctx.json"), "LB_LOG": str(tmp / "log.jsonl"), "LB_ROOT": ""})
        answers = {a["id"]: a for a in map(json.loads, run.stdout.splitlines())}
        self.assertEqual(sorted(answers), [0, 1, 2, *range(10, 16)], run.stderr)
        self.assertEqual([t["name"] for t in answers[1]["result"]["tools"]], ["evaluate_candidate", "goals", "try_tactics"])
        self.assertIn("error", answers[2])
        good, bad, other, goal, tried, wrong = (json.loads(answers[10 + i]["result"]["content"][0]["text"]) for i in range(6))
        self.assertTrue(good["would_accept"], good)
        self.assertFalse(bad["would_accept"])
        self.assertEqual((bad["errors"][0]["line"], bad["errors"][0]["goal"].splitlines()[-1]), (3, "⊢ q"), bad)
        self.assertFalse(other["would_accept"])
        self.assertIn("fidelity_failed", other["verdict"])
        self.assertIn("⊢ p", str(goal["goals_before"]))
        self.assertEqual([r["status"] for r in tried["results"]], ["proved", "error"], tried)
        self.assertIn("error", wrong)
        self.assertEqual(file.read_text(encoding="utf-8"), self.SOURCE)
        self.assertEqual(len((tmp / "log.jsonl").read_text().splitlines()), len(calls))


if __name__ == "__main__":
    unittest.main()
