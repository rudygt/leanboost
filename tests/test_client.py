"""Tests for the synchronous Python `Client`, result converters, and runnable example."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
import zipfile
from pathlib import Path
from typing import Any
from unittest.mock import MagicMock, patch

import leanboost
from leanboost import (
    CheckResult,
    Client,
    ClientClosedError,
    ConfigurationError,
    Diagnostic,
    GoalNotFoundError,
    GoalsResult,
    LeanboostError,
    MalformedResponseError,
    RequestError,
    RequestTimeoutError,
    TacticAttempt,
    WorkerError,
)
from leanboost.results import (
    parse_check_result,
    parse_diagnostic,
    parse_goals_result,
    parse_try_many_result,
    parse_try_result,
)
from leanboost.session import (
    FileSessionPool,
    LakefileError,
    daemon_socket,
    serve_daemon,
    stop_daemon,
)
from leanboost.toolchain import find_lean_sysroot, lean_version

REPO_ROOT = Path(__file__).resolve().parents[1]
EXAMPLE_SCRIPT = REPO_ROOT / "examples" / "quickstart.py"
EXAMPLE_LEAN = REPO_ROOT / "examples" / "Example.lean"


def _has_lean() -> bool:
    try:
        find_lean_sysroot()
    except Exception:  # noqa: BLE001
        return False
    return True


def _run_fresh_lean(project: Path, file_path: Path) -> tuple[bool, list[tuple[int, int, str, str]]]:
    """Run fresh `lake env lean --json` (or `lean --json` if no lakefile) and return `(ok, diags)`."""
    sysroot = find_lean_sysroot(project)
    env = os.environ.copy()
    env["PATH"] = f"{sysroot / 'bin'}:{env.get('PATH', '')}"
    has_lake = (project / "lakefile.toml").is_file() or (project / "lakefile.lean").is_file()
    cmd = (
        [str(sysroot / "bin" / "lake"), "env", "lean", "--json", str(file_path)]
        if has_lake
        else [str(sysroot / "bin" / "lean"), "--json", str(file_path)]
    )
    proc = subprocess.run(cmd, cwd=project, env=env, capture_output=True, text=True, check=False)
    diags: list[tuple[int, int, str, str]] = []
    for line in proc.stdout.splitlines():
        if line.startswith("{"):
            msg = json.loads(line)
            diags.append((msg["pos"]["line"], msg["pos"]["column"], msg["severity"], msg["data"].strip()))
    diags.sort()
    ok = proc.returncode == 0 and not any(sev == "error" for _, _, sev, _ in diags)
    return ok, diags


def _diag_tuples(diags: tuple[Diagnostic, ...] | list[dict[str, Any]]) -> list[tuple[int, int, str, str]]:
    out: list[tuple[int, int, str, str]] = []
    for d in diags:
        if isinstance(d, Diagnostic):
            out.append((d.line, d.col, d.severity, d.message))
        else:
            out.append((d["line"], d["col"], d["severity"], d["message"]))
    return sorted(out)


# ---------------------------------------------------------------------------
# Captured real-worker response fixtures (offline contract tests)
# ---------------------------------------------------------------------------

FIXTURE_CHECK_VALID: dict[str, Any] = {
    "added_cmds": 0,
    "cached_cmds": 0,
    "child_ms": 2.21,
    "child_steps": 2,
    "cold_parent": False,
    "diagnostics": [],
    "has_errors": False,
    "native_preloaded": False,
    "ok": True,
    "parent_startup_s": 0.0,
    "rel_path": "Example.lean",
    "reused_cmds": 0,
    "sync_ms": 0.2,
    "wall_ms": 8.5,
}

FIXTURE_CHECK_WARNING: dict[str, Any] = {
    **FIXTURE_CHECK_VALID,
    "cold_parent": True,
    "diagnostics": [
        {
            "col": 0,
            "end_col": 7,
            "end_line": 1,
            "line": 1,
            "message": "declaration uses `sorry`",
            "severity": "warning",
        }
    ],
}

FIXTURE_CHECK_INVALID: dict[str, Any] = {
    **FIXTURE_CHECK_VALID,
    "ok": False,
    "has_errors": True,
    "diagnostics": [
        {
            "col": 2,
            "end_col": 5,
            "end_line": 2,
            "line": 2,
            "message": "Tactic `rfl` failed",
            "severity": "error",
        }
    ],
}

FIXTURE_CHECK_HEADER_ERR: dict[str, Any] = {
    "cold_parent": False,
    "diagnostics": [
        {
            "col": 0,
            "end_col": 0,
            "end_line": 2,
            "line": 2,
            "message": "unexpected end of input; expected identifier",
            "severity": "error",
        }
    ],
    "has_errors": True,
    "native_preloaded": False,
    "ok": False,
    "parent_startup_s": 0.0,
    "rel_path": "Example.lean",
    "wall_ms": 2.1,
}

FIXTURE_GOALS_OK: dict[str, Any] = {
    "added_cmds": 0,
    "cached_cmds": 1,
    "col": 2,
    "cold_parent": False,
    "elab_ms": 0.91,
    "end_col": 7,
    "end_line": 2,
    "goals_after": [],
    "goals_before": ["n : Nat\n⊢ n = n"],
    "is_sorry": True,
    "line": 2,
    "ok": True,
    "rel_path": "Example.lean",
    "reused_cmds": 0,
    "sync_ms": 0.02,
    "tactic": "sorry",
    "target_cached": False,
    "wall_ms": 8.1,
}

FIXTURE_TRY_PROVED: dict[str, Any] = {
    "added_cmds": 0,
    "cached_cmds": 1,
    "col": 2,
    "cold_parent": False,
    "diagnostics": [],
    "elab_ms": 0.86,
    "goals_after": [],
    "goals_before": ["n : Nat\n⊢ n = n"],
    "line": 2,
    "ok": True,
    "proof_status": "Completed",
    "rel_path": "Example.lean",
    "reused_cmds": 0,
    "status": "proved",
    "sync_ms": 0.01,
    "target_cached": True,
    "wall_ms": 6.1,
}

FIXTURE_TRY_MANY_MIXED: dict[str, Any] = {
    "added_cmds": 0,
    "cached_cmds": 1,
    "col": 2,
    "cold_parent": False,
    "elab_ms": 310.0,
    "goals_before": ["n : Nat\n⊢ n = n"],
    "line": 2,
    "ok": True,
    "proved_index": 0,
    "proved_tactic": "rfl",
    "rel_path": "Example.lean",
    "results": [
        {"diagnostics": [], "elab_ms": 1.0, "goals_after": [], "index": 0, "ok": True, "proof_status": "Completed", "status": "proved", "tactic": "rfl"},
        {
            "diagnostics": [{"col": 2, "end_col": 13, "end_line": 2, "line": 2, "message": "Type mismatch", "severity": "error"}],
            "elab_ms": 1.5,
            "index": 1,
            "ok": False,
            "status": "error",
            "tactic": "exact False",
        },
        {"diagnostics": [], "elab_ms": 1.7, "goals_after": ["n : Nat\nh : n = n\n⊢ n = n"], "index": 2, "ok": True, "status": "ok", "tactic": "have h : n = n := rfl"},
        {"diagnostics": [], "elab_ms": 1.1, "goals_after": [], "index": 3, "ok": True, "proof_status": "Completed", "status": "proved", "tactic": "rfl"},
        {"elab_ms": 300.4, "error": "Tactic timed out after 300 ms", "index": 4, "ok": False, "status": "timeout", "tactic": "sleep 5000"},
    ],
    "reused_cmds": 0,
    "status": "proved",
    "sync_ms": 0.01,
    "target_cached": True,
    "wall_ms": 314.0,
}


class TestResultsConversion(unittest.TestCase):
    """Offline contract tests for worker response parsing (no Lean required)."""

    def test_check_valid_warning_invalid_and_header_error(self) -> None:
        self.assertIs(leanboost.Client, Client)
        self.assertTrue(issubclass(ConfigurationError, LeanboostError))
        self.assertTrue(issubclass(ClientClosedError, LeanboostError))
        self.assertTrue(issubclass(RequestError, LeanboostError))
        self.assertTrue(issubclass(RequestTimeoutError, (RequestError, TimeoutError)))
        self.assertTrue(issubclass(WorkerError, RequestError))
        self.assertTrue(issubclass(MalformedResponseError, RequestError))
        self.assertTrue(issubclass(GoalNotFoundError, RequestError))

        r_ok = parse_check_result({**FIXTURE_CHECK_VALID, "parent_startup_s": 0.42, "hint": "hint: native"})
        self.assertIsInstance(r_ok, CheckResult)
        self.assertEqual(r_ok.ok, True)
        self.assertEqual(r_ok.diagnostics, ())
        self.assertEqual(r_ok.errors, ())
        self.assertEqual(r_ok.warnings, ())
        self.assertEqual(r_ok.path, "Example.lean")
        self.assertEqual(r_ok.wall_ms, 8.5)
        self.assertEqual(r_ok.child_ms, 2.21)
        self.assertEqual(r_ok.sync_ms, 0.2)
        self.assertEqual(r_ok.parent_startup_s, 0.42)
        self.assertEqual(r_ok.hint, "hint: native")

        r_warn = parse_check_result(FIXTURE_CHECK_WARNING)
        self.assertTrue(r_warn.ok)
        self.assertEqual(len(r_warn.warnings), 1)
        self.assertEqual(r_warn.errors, ())
        self.assertEqual(r_warn.diagnostics[0].line, 1)
        self.assertEqual(r_warn.diagnostics[0].col, 0)
        self.assertEqual(r_warn.diagnostics[0].end_col, 7)

        r_err = parse_check_result(FIXTURE_CHECK_INVALID)
        self.assertFalse(r_err.ok)
        self.assertEqual(len(r_err.errors), 1)
        self.assertEqual(r_err.errors[0].line, 2)
        self.assertEqual(r_err.errors[0].col, 2)

        r_hdr = parse_check_result(FIXTURE_CHECK_HEADER_ERR)
        self.assertFalse(r_hdr.ok)
        self.assertEqual(len(r_hdr.errors), 1)

    def test_check_failures_and_malformed_payloads(self) -> None:
        with self.assertRaises(RequestTimeoutError):
            parse_check_result({"ok": False, "status": "timeout", "error": "Timed out after 0.3s", "wall_ms": 300.0})

        with self.assertRaises(WorkerError):
            parse_check_result({"ok": False, "status": "crash", "error": "Worker child exited without response"})

        with self.assertRaises(WorkerError):
            parse_check_result({"ok": False, "header_changed": True})

        # Lake import build failure carries both `error` and a synthetic `diagnostics` list.
        with self.assertRaisesRegex(WorkerError, "lake build"):
            parse_check_result(
                {
                    "ok": False,
                    "error": "imported module Dep was edited, and `lake build Dep` failed:\nboom",
                    "diagnostics": [{"severity": "error", "message": "boom", "line": 1, "col": 0}],
                }
            )

        for bad in (
            "not a dict",
            {},
            {"ok": True},  # missing diagnostics
            {"diagnostics": []},  # missing ok
            {"ok": "yes", "diagnostics": []},
            {"ok": True, "has_errors": True, "diagnostics": []},
            {"ok": True, "diagnostics": [{"severity": "error", "line": 1, "col": 0, "message": "boom"}]},
            {"ok": False, "diagnostics": []},  # ok=False without error diagnostic or error
            {"ok": True, "diagnostics": [{"severity": "warning", "line": True, "col": 0, "message": "x"}]},
            {"ok": True, "diagnostics": [], "wall_ms": float("nan")},
        ):
            with self.subTest(bad=bad):
                with self.assertRaises(MalformedResponseError):
                    parse_check_result(bad)

    def test_goals_valid_empty_unavailable_and_failures(self) -> None:
        g = parse_goals_result(
            {**FIXTURE_GOALS_OK, "header_errors": ["warn"], "built_imports": ["Dep"], "build_s": 0.4}
        )
        self.assertIsInstance(g, GoalsResult)
        self.assertEqual(g.goals, ("n : Nat\n⊢ n = n",))
        self.assertEqual(g.goals_after, ())
        self.assertEqual((g.line, g.col, g.end_line, g.end_col), (2, 2, 2, 7))
        self.assertEqual(g.tactic, "sorry")
        self.assertTrue(g.is_sorry)
        self.assertEqual(g.elab_ms, 0.91)
        self.assertEqual(g.header_errors, ("warn",))
        self.assertEqual(g.built_imports, ("Dep",))
        self.assertEqual(g.build_s, 0.4)

        # Empty successful goal list is distinct from unavailable goal.
        g_empty = parse_goals_result({**FIXTURE_GOALS_OK, "goals_before": []})
        self.assertEqual(g_empty.goals, ())

        with self.assertRaises(GoalNotFoundError) as ctx1:
            parse_goals_result(
                {
                    "ok": False,
                    "cmd_start_line": 1,
                    "cmd_end_line": 2,
                    "error": "No tactic goal state at line 1 (command spans lines 1-2)",
                    "diagnostics": [{"severity": "warning", "line": 1, "col": 0, "message": "note"}],
                }
            )
        self.assertEqual(len(ctx1.exception.diagnostics), 1)

        with self.assertRaises(GoalNotFoundError):
            parse_goals_result({"ok": False, "status": "error", "error": "No command found at line 99"})

        with self.assertRaises(GoalNotFoundError) as ctx_hdr:
            parse_goals_result(FIXTURE_CHECK_HEADER_ERR)
        self.assertEqual(len(ctx_hdr.exception.diagnostics), 1)

        with self.assertRaises(RequestTimeoutError):
            parse_goals_result({"ok": False, "status": "timeout", "error": "session worker parent did not answer within 0.3s"})

        with self.assertRaises(WorkerError):
            parse_goals_result({"ok": False, "error": "fork() failed"})

        with self.assertRaises(MalformedResponseError):
            parse_goals_result({"ok": True})  # missing goals_before

        with self.assertRaises(MalformedResponseError):
            parse_goals_result({"ok": False})  # missing error

    def test_try_tactic_outcomes_timeouts_and_invariants(self) -> None:
        proved = parse_try_result(FIXTURE_TRY_PROVED, "rfl")
        self.assertIsInstance(proved, TacticAttempt)
        self.assertTrue(proved.ok)
        self.assertTrue(proved.proved)
        self.assertEqual(proved.status, "proved")
        self.assertEqual(proved.tactic, "rfl")
        self.assertEqual(proved.goals, ())
        self.assertIsNone(proved.index)
        self.assertEqual(proved.proof_status, "Completed")

        partial = parse_try_result(
            {**FIXTURE_TRY_PROVED, "status": "ok", "goals_after": ["⊢ True"], "proof_status": None},
            "have h : True := trivial",
        )
        self.assertTrue(partial.ok)
        self.assertFalse(partial.proved)
        self.assertEqual(partial.status, "ok")
        self.assertEqual(partial.goals, ("⊢ True",))

        sorry_rej = parse_try_result(
            {
                "ok": False,
                "status": "error",
                "proof_status": "proof contains sorry",
                "goals_after": [],
                "goals_before": ["⊢ n = n"],
                "diagnostics": [],
                "line": 2,
                "col": 2,
                "elab_ms": 0.35,
            },
            "sorry",
        )
        self.assertFalse(sorry_rej.ok)
        self.assertFalse(sorry_rej.proved)
        self.assertEqual(sorry_rej.status, "error")
        self.assertEqual(sorry_rej.proof_status, "proof contains sorry")

        parse_err = parse_try_result(
            {"ok": False, "status": "error", "error": "<try>:1:7: unexpected end of input", "goals_before": ["⊢ True"], "line": 2},
            "exact (",
        )
        self.assertFalse(parse_err.ok)
        self.assertEqual(parse_err.status, "error")
        self.assertIn("unexpected end of input", parse_err.error or "")

        # Forked tactic child timeout -> attempt outcome with status="timeout".
        tac_to = parse_try_result(
            {"ok": False, "status": "timeout", "error": "Timed out after 0.3s", "wall_ms": 305.0},
            "sleep 5000",
        )
        self.assertFalse(tac_to.ok)
        self.assertFalse(tac_to.proved)
        self.assertEqual(tac_to.status, "timeout")
        self.assertEqual(tac_to.wall_ms, 305.0)

        # Parent / socket / VM timeout -> RequestTimeoutError (whole-request timeout).
        for msg in (
            "session worker parent did not answer within 0.3s",
            "Socket worker did not answer within 0.3s",
            "Firecracker clone timed out after 0.3s",
        ):
            with self.subTest(msg=msg):
                with self.assertRaises(RequestTimeoutError):
                    parse_try_result({"ok": False, "status": "timeout", "error": msg, "wall_ms": 310.0}, "rfl")

        # Unknown status preserved conservatively without inferring proved.
        unknown = parse_try_result(
            {"ok": True, "status": "experimental_hint", "goals_before": ["⊢ True"], "line": 2},
            "rfl",
        )
        self.assertEqual(unknown.status, "experimental_hint")
        self.assertTrue(unknown.ok)
        self.assertFalse(unknown.proved)

        with self.assertRaises(GoalNotFoundError):
            parse_try_result({"ok": False, "status": "error", "error": "No tactic goal state at line 1"}, "rfl")

        with self.assertRaises(WorkerError):
            parse_try_result({"ok": False, "status": "crash", "error": "crashed"}, "rfl")

        # Warning diagnostic alongside proved is allowed (only error diagnostics contradict proved).
        proved_with_warn = parse_try_result(
            {
                **FIXTURE_TRY_PROVED,
                "diagnostics": [{"severity": "warning", "line": 2, "col": 2, "message": "unused variable"}],
                "header_errors": ["hdr"],
                "built_imports": ["Dep"],
                "build_s": 0.25,
            },
            "rfl",
        )
        self.assertTrue(proved_with_warn.proved)
        self.assertEqual(len(proved_with_warn.diagnostics), 1)
        self.assertEqual(proved_with_warn.header_errors, ("hdr",))
        self.assertEqual(proved_with_warn.built_imports, ("Dep",))
        self.assertEqual(proved_with_warn.build_s, 0.25)

        # Contradictory or incomplete responses must never produce proved=True (raise MalformedResponseError).
        for bad in (
            {**FIXTURE_TRY_PROVED, "ok": False},
            {**FIXTURE_TRY_PROVED, "goals_after": ["⊢ False"]},
            {k: v for k, v in FIXTURE_TRY_PROVED.items() if k != "goals_after"},  # missing goals_after
            {k: v for k, v in FIXTURE_TRY_PROVED.items() if k != "proof_status"},  # missing proof_status
            {**FIXTURE_TRY_PROVED, "proof_status": "proof contains sorry"},
            {**FIXTURE_TRY_PROVED, "proof_status": ""},
            {**FIXTURE_TRY_PROVED, "error": "something failed"},
            {
                **FIXTURE_TRY_PROVED,
                "diagnostics": [{"severity": "error", "line": 2, "col": 2, "message": "type mismatch"}],
            },
            {**FIXTURE_TRY_PROVED, "status": "ok", "proof_status": None, "goals_after": []},  # ok with empty goals
            {
                k: v
                for k, v in {**FIXTURE_TRY_PROVED, "status": "ok", "proof_status": None}.items()
                if k != "goals_after"
            },  # ok missing goals_after
            {
                **FIXTURE_TRY_PROVED,
                "status": "ok",
                "proof_status": None,
                "goals_after": ["⊢ True"],
                "error": "boom",
            },
            {
                **FIXTURE_TRY_PROVED,
                "status": "ok",
                "proof_status": None,
                "goals_after": ["⊢ True"],
                "diagnostics": [{"severity": "error", "line": 2, "col": 2, "message": "boom"}],
            },
            {
                **FIXTURE_TRY_PROVED,
                "status": "ok",
                "proof_status": "proof contains sorry",
                "goals_after": ["⊢ True"],
            },
            {"ok": True, "status": "error", "goals_before": ["⊢ True"], "line": 2},
            {"ok": False, "status": "error", "proof_status": "Completed", "goals_before": ["⊢ True"], "line": 2},
            {"ok": True, "status": "timeout", "error": "Timed out after 0.3s"},
            {"ok": True, "status": "experimental_hint", "error": "boom", "goals_before": ["⊢ True"], "line": 2},
            {
                "ok": True,
                "status": "experimental_hint",
                "diagnostics": [{"severity": "error", "line": 2, "col": 2, "message": "boom"}],
                "goals_before": ["⊢ True"],
                "line": 2,
            },
        ):
            with self.subTest(bad=bad):
                with self.assertRaises(MalformedResponseError):
                    parse_try_result(bad, "rfl")

    def test_try_many_ordering_duplicates_timeouts_early_stop_and_incomplete(self) -> None:
        tactics = ["rfl", "exact False", "have h : n = n := rfl", "rfl", "sleep 5000"]
        # Reverse raw order to verify correlation & sorting by original `index`, and allow duplicate winner index 3.
        shuffled = dict(
            FIXTURE_TRY_MANY_MIXED,
            proved_index=3,
            proved_tactic="rfl",
            results=list(reversed(FIXTURE_TRY_MANY_MIXED["results"])),
        )
        attempts = parse_try_many_result(shuffled, tactics, stop_on_proved=False)
        self.assertEqual([a.index for a in attempts], [0, 1, 2, 3, 4])
        self.assertEqual([a.tactic for a in attempts], tactics)
        self.assertEqual([a.status for a in attempts], ["proved", "error", "ok", "proved", "timeout"])
        self.assertEqual([a.proved for a in attempts], [True, False, False, True, False])
        self.assertEqual(attempts[2].goals, ("n : Nat\nh : n = n\n⊢ n = n",))
        self.assertEqual(len(attempts[1].diagnostics), 1)
        self.assertEqual(attempts[4].error, "Tactic timed out after 300 ms")

        # All tactics timed out (top-level status="timeout" WITH results) -> per-tactic timeout outcomes.
        all_to = parse_try_many_result(
            {
                "ok": False,
                "status": "timeout",
                "goals_before": ["⊢ True"],
                "proved_index": None,
                "proved_tactic": None,
                "results": [{"index": 0, "tactic": "sleep 5000", "ok": False, "status": "timeout", "error": "Tactic timed out after 300 ms"}],
            },
            ["sleep 5000"],
            stop_on_proved=False,
        )
        self.assertEqual(len(all_to), 1)
        self.assertEqual(all_to[0].status, "timeout")

        # Whole-request outer timeout (status="timeout" WITHOUT results) -> RequestTimeoutError.
        with self.assertRaises(RequestTimeoutError):
            parse_try_many_result({"ok": False, "status": "timeout", "error": "Timed out after 10.0s"}, ["rfl"], stop_on_proved=True)

        with self.assertRaises(RequestTimeoutError):
            parse_try_many_result({"ok": False, "status": "timeout", "results": [], "error": "Timed out after 10.0s"}, ["rfl"], stop_on_proved=True)

        # Early stop: if a worker omits skipped indices after a proved attempt, preserve actual results without fabricating.
        partial_stop = parse_try_many_result(
            {
                "ok": True,
                "status": "proved",
                "goals_before": ["⊢ True"],
                "proved_index": 0,
                "proved_tactic": "trivial",
                "results": [
                    {
                        "index": 0,
                        "tactic": "trivial",
                        "ok": True,
                        "status": "proved",
                        "proof_status": "Completed",
                        "goals_after": [],
                    }
                ],
            },
            ["trivial", "simp"],
            stop_on_proved=True,
        )
        self.assertEqual(len(partial_stop), 1)
        self.assertEqual(partial_stop[0].index, 0)
        self.assertTrue(partial_stop[0].proved)

        # Missing index when stop_on_proved=False (or when nothing proved) -> MalformedResponseError.
        with self.assertRaisesRegex(MalformedResponseError, "missing indices"):
            parse_try_many_result(
                {
                    "ok": True,
                    "status": "proved",
                    "goals_before": ["⊢ True"],
                    "proved_index": 0,
                    "proved_tactic": "trivial",
                    "results": [
                        {
                            "index": 0,
                            "tactic": "trivial",
                            "ok": True,
                            "status": "proved",
                            "proof_status": "Completed",
                            "goals_after": [],
                        }
                    ],
                },
                ["trivial", "simp"],
                stop_on_proved=False,
            )

        with self.assertRaisesRegex(MalformedResponseError, "missing indices"):
            parse_try_many_result(
                {
                    "ok": False,
                    "status": "error",
                    "goals_before": ["⊢ True"],
                    "results": [{"index": 0, "tactic": "rfl", "ok": False, "status": "error"}],
                },
                ["rfl", "simp"],
                stop_on_proved=True,
            )

        # Empty results, duplicate/out-of-range index, tactic mismatch, missing completion evidence,
        # and aggregate batch contradictions -> MalformedResponseError.
        valid_proved_item = {
            "index": 0,
            "tactic": "rfl",
            "ok": True,
            "status": "proved",
            "proof_status": "Completed",
            "goals_after": [],
        }
        valid_ok_item = {"index": 0, "tactic": "rfl", "ok": True, "status": "ok", "goals_after": ["⊢ True"]}
        valid_err_item = {"index": 0, "tactic": "rfl", "ok": False, "status": "error"}
        valid_to_item = {"index": 0, "tactic": "rfl", "ok": False, "status": "timeout", "error": "Tactic timed out"}

        for tacs, bad in (
            (["rfl"], {"ok": True, "status": "proved", "goals_before": ["⊢ True"], "results": []}),
            (["rfl"], {"ok": False, "status": "error", "results": [valid_err_item]}),  # missing goals_before
            (
                ["rfl"],
                {"ok": False, "status": "error", "error": "boom", "goals_before": ["⊢ True"], "results": [valid_err_item]},
            ),
            (
                ["rfl"],
                {"ok": False, "status": "error", "goals_before": ["⊢ True"], "results": [valid_err_item, valid_err_item]},
            ),
            (
                ["rfl"],
                {"ok": False, "status": "error", "goals_before": ["⊢ True"], "results": [{**valid_err_item, "index": 5}]},
            ),
            (
                ["rfl"],
                {"ok": False, "status": "error", "goals_before": ["⊢ True"], "results": [{**valid_err_item, "tactic": "wrong"}]},
            ),
            # Per-item proved missing proof_status / goals_after / carrying error
            (
                ["rfl"],
                {
                    "ok": True,
                    "status": "proved",
                    "goals_before": ["⊢ True"],
                    "proved_index": 0,
                    "proved_tactic": "rfl",
                    "results": [{k: v for k, v in valid_proved_item.items() if k != "proof_status"}],
                },
            ),
            (
                ["rfl"],
                {
                    "ok": True,
                    "status": "proved",
                    "goals_before": ["⊢ True"],
                    "proved_index": 0,
                    "proved_tactic": "rfl",
                    "results": [{**valid_proved_item, "proof_status": "proof contains sorry"}],
                },
            ),
            (
                ["rfl"],
                {
                    "ok": True,
                    "status": "proved",
                    "goals_before": ["⊢ True"],
                    "proved_index": 0,
                    "proved_tactic": "rfl",
                    "results": [{**valid_proved_item, "error": "boom"}],
                },
            ),
            (
                ["rfl"],
                {
                    "ok": True,
                    "status": "proved",
                    "goals_before": ["⊢ True"],
                    "proved_index": 0,
                    "proved_tactic": "rfl",
                    "results": [
                        {
                            **valid_proved_item,
                            "diagnostics": [{"severity": "error", "line": 2, "col": 2, "message": "err"}],
                        }
                    ],
                },
            ),
            # Aggregate ok / status / proved_index / proved_tactic mismatches
            (
                ["rfl"],
                {
                    "ok": False,
                    "status": "proved",
                    "goals_before": ["⊢ True"],
                    "proved_index": 0,
                    "proved_tactic": "rfl",
                    "results": [valid_proved_item],
                },
            ),
            (
                ["rfl"],
                {
                    "ok": True,
                    "status": "ok",
                    "goals_before": ["⊢ True"],
                    "proved_index": 0,
                    "proved_tactic": "rfl",
                    "results": [valid_proved_item],
                },
            ),
            (
                ["rfl"],
                {
                    "ok": True,
                    "status": "proved",
                    "goals_before": ["⊢ True"],
                    "proved_index": None,
                    "proved_tactic": None,
                    "results": [valid_proved_item],
                },
            ),
            (
                ["rfl"],
                {
                    "ok": True,
                    "status": "proved",
                    "goals_before": ["⊢ True"],
                    "proved_index": 0,
                    "proved_tactic": "other",
                    "results": [valid_proved_item],
                },
            ),
            (
                ["rfl", "simp"],
                {
                    "ok": True,
                    "status": "proved",
                    "goals_before": ["⊢ True"],
                    "proved_index": 1,  # points to non-proved item
                    "proved_tactic": "simp",
                    "results": [valid_proved_item, {"index": 1, "tactic": "simp", "ok": False, "status": "error"}],
                },
            ),
            (
                ["rfl"],
                {
                    "ok": True,
                    "status": "proved",
                    "goals_before": ["⊢ True"],
                    "proved_index": 0,
                    "proved_tactic": "rfl",
                    "results": [valid_ok_item],
                },
            ),
            (
                ["rfl"],
                {
                    "ok": True,
                    "status": "ok",
                    "goals_before": ["⊢ True"],
                    "proved_index": 0,
                    "proved_tactic": "rfl",
                    "results": [valid_ok_item],
                },
            ),
            (
                ["rfl"],
                {"ok": True, "status": "error", "goals_before": ["⊢ True"], "results": [valid_err_item]},
            ),
            (
                ["rfl", "simp"],
                {
                    "ok": False,
                    "status": "timeout",  # not all items timed out
                    "goals_before": ["⊢ True"],
                    "results": [valid_to_item, {"index": 1, "tactic": "simp", "ok": False, "status": "error"}],
                },
            ),
            (
                ["rfl"],
                {"ok": False, "status": "error", "goals_before": ["⊢ True"], "results": [valid_to_item]},
            ),
        ):
            with self.subTest(bad=bad):
                with self.assertRaises(MalformedResponseError):
                    parse_try_many_result(bad, tacs, stop_on_proved=False)

        with self.assertRaises(GoalNotFoundError):
            parse_try_many_result(
                {"ok": False, "status": "error", "error": "No tactic goal state at line 1", "results": []},
                ["rfl"],
                stop_on_proved=True,
            )

    def test_parse_diagnostic_rejects_bad_types(self) -> None:
        with self.assertRaises(MalformedResponseError):
            parse_diagnostic({"severity": "", "line": 1, "col": 0, "message": "x"})
        with self.assertRaises(MalformedResponseError):
            parse_diagnostic({"severity": "error", "line": 1, "col": False, "message": "x"})


class TestClientUnitAndLifecycle(unittest.TestCase):
    """Offline tests for Client imports, path resolution, lifecycle, and error wrapping."""

    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="leanboost-client-unit-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.proj = self.tmp / "proj"
        self.proj.mkdir()
        self.other = self.tmp / "other"
        self.other.mkdir()

    def test_package_import_has_no_session_side_effects_or_runpy_warnings(self) -> None:
        self.assertTrue((REPO_ROOT / "src" / "leanboost" / "py.typed").is_file())
        env = {**os.environ, "PYTHONPATH": str(REPO_ROOT / "src")}
        p1 = subprocess.run(
            [
                sys.executable,
                "-W",
                "error",
                "-c",
                "import sys, leanboost; assert 'leanboost.session' not in sys.modules; assert 'Client' in leanboost.__all__",
            ],
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(p1.returncode, 0, p1.stderr)

        for mod in ("leanboost.session", "leanboost.lemmas"):
            p = subprocess.run(
                [sys.executable, "-W", "error", "-m", mod, "--help"],
                env=env,
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(p.returncode, 0, (mod, p.stderr))

    def test_project_resolution_relative_paths_and_unchanged_cwd(self) -> None:
        fake_pool = MagicMock(lakefile_error=None)
        fake_pool.check.return_value = FIXTURE_CHECK_VALID
        old_cwd = Path.cwd()
        os.chdir(self.other)
        try:
            with patch("leanboost.session.FileSessionPool", return_value=fake_pool) as pool_cls:
                with Client(project=str(self.proj)) as lean:
                    self.assertEqual(lean.project, self.proj.resolve())
                    self.assertEqual(Path.cwd(), self.other.resolve())
                    lean.check("Sub/Foo.lean", text="")
                    # Changing cwd after Client creation still resolves against `project`.
                    os.chdir(self.tmp)
                    lean.check(Path("Bar.lean"), text="")
                    self.assertEqual(Path.cwd(), self.tmp.resolve())
        finally:
            os.chdir(old_cwd)

        pool_cls.assert_called_once()
        self.assertEqual(pool_cls.call_args.kwargs["root"], self.proj.resolve())
        first_call, second_call = fake_pool.check.call_args_list
        self.assertEqual(first_call.args[0], (self.proj / "Sub" / "Foo.lean").resolve())
        self.assertEqual(first_call.kwargs, {"timeout": 300.0, "text": ""})
        self.assertEqual(second_call.args[0], (self.proj / "Bar.lean").resolve())
        self.assertEqual(second_call.kwargs, {"timeout": 300.0, "text": ""})

    def test_default_project_discovers_enclosing_checkout(self) -> None:
        (self.proj / "lean-toolchain").write_text("leanprover/lean4:v4.0.0\n", encoding="utf-8")
        (self.proj / ".lake").mkdir()
        sub = self.proj / "Sub"
        sub.mkdir()
        fake_pool = MagicMock(lakefile_error=None)
        fake_pool.check.return_value = FIXTURE_CHECK_VALID
        old_cwd = Path.cwd()
        os.chdir(sub)
        try:
            with patch("leanboost.session.FileSessionPool", return_value=fake_pool) as pool_cls:
                with Client() as lean:
                    self.assertEqual(lean.project, self.proj.resolve())
                    lean.check("Sub/Foo.lean", text="")
        finally:
            os.chdir(old_cwd)
        self.assertEqual(pool_cls.call_args.kwargs["root"], self.proj.resolve())
        self.assertEqual(fake_pool.check.call_args.args[0], (self.proj / "Sub" / "Foo.lean").resolve())

    def test_invalid_project_and_argument_validation(self) -> None:
        with self.assertRaises(FileNotFoundError):
            Client(project=self.tmp / "nonexistent")
        file_as_proj = self.tmp / "not_a_dir.lean"
        file_as_proj.write_text("", encoding="utf-8")
        with self.assertRaises(NotADirectoryError):
            Client(project=file_as_proj)

        fake_pool = MagicMock(lakefile_error=None)
        with patch("leanboost.session.FileSessionPool", return_value=fake_pool):
            with Client(project=self.proj) as lean:
                with self.assertRaises(ValueError):
                    lean.check("A.lean", timeout=0)
                with self.assertRaises(TypeError):
                    lean.check("A.lean", timeout=True)  # type: ignore[arg-type]
                with self.assertRaises(TypeError):
                    lean.check("A.lean", text=123)  # type: ignore[arg-type]
                with self.assertRaises(ValueError):
                    lean.goals("A.lean", line=0)
                with self.assertRaises(ValueError):
                    lean.goals("A.lean", line=1, col=-1)
                with self.assertRaises(TypeError):
                    lean.try_tactic("A.lean", line=1, tactic=123)  # type: ignore[arg-type]
                with self.assertRaises(TypeError):
                    lean.try_many("A.lean", line=1, tactics="rfl")
                with self.assertRaises(ValueError):
                    lean.try_many("A.lean", line=1, tactics=[])
                with self.assertRaises(ValueError):
                    lean.try_many("A.lean", line=1, tactics=["rfl"], max_parallel=0)

    def test_lifecycle_close_once_exception_cleanup_and_use_after_close(self) -> None:
        fake_pool = MagicMock(lakefile_error=None)
        fake_pool.check.return_value = FIXTURE_CHECK_VALID
        with patch("leanboost.session.FileSessionPool", return_value=fake_pool):
            lean = Client(project=self.proj)
            lean.check("A.lean")
            lean.check("A.lean")
            self.assertFalse(lean.closed)
            lean.close()
            self.assertTrue(lean.closed)
            lean.close()  # harmless repeat
            fake_pool.close.assert_called_once()

            with self.assertRaises(ClientClosedError):
                lean.check("A.lean")
            with self.assertRaises(ClientClosedError):
                lean.goals("A.lean", 1)
            with self.assertRaises(ClientClosedError):
                lean.try_tactic("A.lean", 1, "rfl")
            with self.assertRaises(ClientClosedError):
                lean.try_many("A.lean", 1, ["rfl"])
            with self.assertRaises(ClientClosedError):
                with lean:
                    pass

        # Exception inside `with` still closes pool exactly once and propagates original error.
        fake_pool2 = MagicMock(lakefile_error=None)
        with patch("leanboost.session.FileSessionPool", return_value=fake_pool2):
            with self.assertRaisesRegex(RuntimeError, "boom"):
                with Client(project=self.proj) as lean2:
                    raise RuntimeError("boom")
            self.assertTrue(lean2.closed)
            fake_pool2.close.assert_called_once()

    def test_pool_exception_wrapping_preserves_causes(self) -> None:
        fake_pool = MagicMock(lakefile_error=None)
        with patch("leanboost.session.FileSessionPool", return_value=fake_pool):
            with Client(project=self.proj) as lean:
                fake_pool.check.side_effect = TimeoutError("inner timeout")
                with self.assertRaises(RequestTimeoutError) as ctx_to:
                    lean.check("A.lean")
                self.assertIsInstance(ctx_to.exception.__cause__, TimeoutError)

                fake_pool.check.side_effect = FileNotFoundError("no file")
                with self.assertRaises(RequestError) as ctx_fnf:
                    lean.check("A.lean")
                self.assertIsInstance(ctx_fnf.exception.__cause__, FileNotFoundError)

                fake_pool.check.side_effect = RuntimeError("worker died")
                with self.assertRaises(WorkerError) as ctx_rt:
                    lean.check("A.lean")
                self.assertIsInstance(ctx_rt.exception.__cause__, RuntimeError)

    def test_configuration_error_on_lakefile_failure_and_opt_in_warning(self) -> None:
        # Genuinely absent lakefile remains supported with no warning in both strict and fallback modes.
        with Client(project=self.proj) as clean:
            self.assertIsNone(clean.config_warning)
        with Client(project=self.proj, strict_config=False) as clean_fb:
            self.assertIsNone(clean_fb.config_warning)

        # Valid symlink to a valid lakefile.toml is also supported cleanly.
        real_toml = self.tmp / "real_lakefile.toml"
        real_toml.write_text('name = "linked"\n', encoding="utf-8")
        sym_proj = self.tmp / "sym_ok"
        sym_proj.mkdir()
        (sym_proj / "lakefile.toml").symlink_to(real_toml)
        with Client(project=sym_proj) as linked:
            self.assertIsNone(linked.config_warning)

        def make_case_dir(name: str) -> Path:
            d = self.tmp / f"cfg_{name}"
            d.mkdir()
            return d

        # Matrix of configuration failures: strict raises ConfigurationError with cause;
        # strict_config=False preserves config_warning.
        cases: list[tuple[str, Path, type[BaseException], str]] = []

        # 1. Malformed TOML
        d_toml = make_case_dir("malformed_toml")
        (d_toml / "lakefile.toml").write_text("name = [\n", encoding="utf-8")
        cases.append(("malformed_toml", d_toml, tomllib.TOMLDecodeError, "lakefile.toml"))

        # 2. Invalid UTF-8 in lakefile.toml and lakefile.lean
        d_utf8_toml = make_case_dir("bad_utf8_toml")
        (d_utf8_toml / "lakefile.toml").write_bytes(b"\xff\xfeinvalid")
        cases.append(("bad_utf8_toml", d_utf8_toml, UnicodeDecodeError, "lakefile.toml"))

        d_utf8_lean = make_case_dir("bad_utf8_lean")
        (d_utf8_lean / "lakefile.lean").write_bytes(b"\xff\xfeinvalid")
        cases.append(("bad_utf8_lean", d_utf8_lean, UnicodeDecodeError, "lakefile.lean"))

        # 3. Filesystem read failures (directory at config path, plus unreadable file / PermissionError)
        d_dir_toml = make_case_dir("dir_toml")
        (d_dir_toml / "lakefile.toml").mkdir()
        cases.append(("dir_toml", d_dir_toml, IsADirectoryError, "lakefile.toml"))

        d_dir_lean = make_case_dir("dir_lean")
        (d_dir_lean / "lakefile.lean").mkdir()
        cases.append(("dir_lean", d_dir_lean, IsADirectoryError, "lakefile.lean"))

        # 4. Dangling configuration symlinks (for both lakefile.toml and lakefile.lean)
        d_dangle_toml = make_case_dir("dangle_toml")
        (d_dangle_toml / "lakefile.toml").symlink_to(d_dangle_toml / "missing.toml")
        cases.append(("dangle_toml", d_dangle_toml, FileNotFoundError, "lakefile.toml"))

        d_dangle_lean = make_case_dir("dangle_lean")
        (d_dangle_lean / "lakefile.lean").symlink_to(d_dangle_lean / "missing.lean")
        cases.append(("dangle_lean", d_dangle_lean, FileNotFoundError, "lakefile.lean"))

        # Dangling lakefile.toml must NOT silently fall through to a sibling lakefile.lean.
        d_dangle_shadow = make_case_dir("dangle_toml_with_lean")
        (d_dangle_shadow / "lakefile.toml").symlink_to(d_dangle_shadow / "missing.toml")
        (d_dangle_shadow / "lakefile.lean").write_text("import Lake\n", encoding="utf-8")
        cases.append(("dangle_toml_with_lean", d_dangle_shadow, FileNotFoundError, "lakefile.toml"))

        for label, proj_dir, expected_cause, expected_source in cases:
            with self.subTest(case=label):
                with self.assertRaises(ConfigurationError) as ctx:
                    Client(project=proj_dir)
                self.assertIsInstance(ctx.exception.__cause__, expected_cause)
                self.assertIn(expected_source, str(ctx.exception))

                with Client(project=proj_dir, strict_config=False) as fb:
                    self.assertIsNotNone(fb.config_warning)
                    self.assertIn(expected_source, fb.config_warning or "")
                    self.assertIn("checking with Lean's defaults", fb.config_warning or "")

                # Existing FileSessionPool / CLI behavior: lakefile.toml failures reject; lakefile.lean falls back.
                if expected_source == "lakefile.toml":
                    with self.assertRaises(expected_cause):
                        FileSessionPool(root=proj_dir)
                else:
                    pool = FileSessionPool(root=proj_dir)
                    try:
                        self.assertIn(expected_source, pool.lakefile_error or "")
                    finally:
                        pool.close()

        # Unreadable file permission error (chmod 0o000 when non-root, mocked PermissionError if root).
        d_perm = make_case_dir("unreadable_toml")
        perm_file = d_perm / "lakefile.toml"
        perm_file.write_text('name = "secret"\n', encoding="utf-8")
        if hasattr(os, "geteuid") and os.geteuid() != 0:
            perm_file.chmod(0o000)
            self.addCleanup(perm_file.chmod, 0o600)
            with self.assertRaises(ConfigurationError) as ctx_perm:
                Client(project=d_perm)
            self.assertIsInstance(ctx_perm.exception.__cause__, PermissionError)
            with Client(project=d_perm, strict_config=False) as fb_perm:
                self.assertIn("lakefile.toml", fb_perm.config_warning or "")
        else:
            with patch.object(Path, "read_bytes", side_effect=PermissionError("denied")):
                with self.assertRaises(ConfigurationError) as ctx_perm:
                    Client(project=d_perm)
                self.assertIsInstance(ctx_perm.exception.__cause__, PermissionError)
                with Client(project=d_perm, strict_config=False) as fb_perm:
                    self.assertIn("lakefile.toml", fb_perm.config_warning or "")

        # Simulated lakefile_error on pool raises ConfigurationError by default and closes the pool.
        cause = LakefileError("lake translate-config failed")
        fake_pool = MagicMock(
            lakefile_error="hint: could not read the project's Lean options from lakefile.lean (boom)",
            _lakefile_exc=cause,
        )
        with patch("leanboost.session.FileSessionPool", return_value=fake_pool):
            with self.assertRaises(ConfigurationError) as ctx_lf:
                Client(project=self.proj)
        self.assertIs(ctx_lf.exception.__cause__, cause)
        fake_pool.close.assert_called_once()

        # Opting into fallback preserves `config_warning` instead of raising.
        fake_pool2 = MagicMock(
            lakefile_error="hint: could not read the project's Lean options from lakefile.lean (boom)",
            _lakefile_exc=cause,
        )
        with patch("leanboost.session.FileSessionPool", return_value=fake_pool2):
            with Client(project=self.proj, strict_config=False) as lean:
                self.assertEqual(lean.config_warning, fake_pool2.lakefile_error)
        fake_pool2.close.assert_called_once()


@unittest.skipUnless(_has_lean(), "a Lean toolchain is required")
class TestClientWithLean(unittest.TestCase):
    """Real-worker integration tests covering parity, overlays, tactics, timeouts, and example."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp = Path(tempfile.mkdtemp(prefix="leanboost-client-lean-"))
        cls.project = cls.tmp / "proj"
        (cls.project / ".lake").mkdir(parents=True)
        (cls.project / "lean-toolchain").write_text(
            f"leanprover/lean4:v{lean_version(find_lean_sysroot())}\n",
            encoding="utf-8",
        )
        cls.other_cwd = cls.tmp / "elsewhere"
        cls.other_cwd.mkdir()

    @classmethod
    def tearDownClass(cls) -> None:
        shutil.rmtree(cls.tmp, ignore_errors=True)

    def test_verdict_and_diagnostic_parity_with_pool_and_fresh_lean(self) -> None:
        cases = {
            "Valid.lean": "theorem ok_thm (n : Nat) : n + 0 = n := Nat.add_zero n\n",
            "WarnOnly.lean": "example (n : Nat) : n = n := by\n  sorry\n\n#check Nat\n",
            "Invalid.lean": "theorem bad_thm (n : Nat) : n = n + 1 := by\n  rfl\n",
        }
        pool = FileSessionPool(root=self.project, max_open=2, lean_options={})
        self.addCleanup(pool.close)
        with Client(project=self.project, lean_options={}) as lean:
            for name, src in cases.items():
                with self.subTest(name=name):
                    f = self.project / name
                    f.write_text(src, encoding="utf-8")
                    res = lean.check(name)
                    pool_res = pool.check(f)
                    fresh_ok, fresh_diags = _run_fresh_lean(self.project, f)

                    self.assertEqual(res.ok, pool_res["ok"])
                    self.assertEqual(res.ok, fresh_ok)
                    self.assertEqual(_diag_tuples(res.diagnostics), _diag_tuples(pool_res["diagnostics"]))
                    self.assertEqual(_diag_tuples(res.diagnostics), fresh_diags)

            # Warm reuse on repeated check.
            warm = lean.check("Valid.lean")
            self.assertTrue(warm.ok)
            self.assertFalse(warm.cold_parent)

    def test_proved_refers_only_to_probed_goal_when_later_decl_is_broken(self) -> None:
        f = self.project / "TwoDecls.lean"
        src = (
            "theorem first (n : Nat) : n = n := by\n"
            "  sorry\n\n"
            "theorem broken_after : (1 : Nat) = 2 := by\n"
            "  rfl\n"
        )
        f.write_text(src, encoding="utf-8")
        with Client(project=self.project, lean_options={}) as lean:
            attempt = lean.try_tactic("TwoDecls.lean", line=2, tactic="rfl")
            self.assertTrue(attempt.proved)
            self.assertEqual(attempt.status, "proved")

            candidate = src.replace("  sorry", "  rfl", 1)
            checked = lean.check("TwoDecls.lean", text=candidate)
            self.assertFalse(checked.ok)
            self.assertTrue(any(d.line == 5 and d.severity == "error" for d in checked.diagnostics), checked)

    def test_overlay_cycle_empty_text_other_cwd_and_autofix_env_never_write_disk(self) -> None:
        f = self.project / "OverlayCycle.lean"
        # Contains an autofixable warning (`unused simp arg`) plus a `sorry`.
        saved = (
            "theorem uses (n : Nat) : n + 0 = n := by\n"
            "  simp only [Nat.add_zero, Nat.mul_one]\n\n"
            "example (n : Nat) : n = n := by\n"
            "  sorry\n"
        )
        f.write_text(saved, encoding="utf-8")
        raw_bytes = f.read_bytes()
        mtime_before = f.stat().st_mtime_ns

        old_cwd = Path.cwd()
        os.chdir(self.other_cwd)
        try:
            with patch.dict(
                os.environ,
                {
                    "LEANBOOST_CHECK_FIX": "1",
                    "LEANBOOST_SESSION_NO_START": "1",
                    "LEANBOOST_SESSION_DIR": str(self.tmp / "no-daemon-here"),
                },
            ):
                with Client(project=self.project, lean_options={}) as lean:
                    # 1. Saved text (passes with warnings, never autofixed on disk)
                    r_saved1 = lean.check("OverlayCycle.lean")
                    self.assertTrue(r_saved1.ok)
                    self.assertTrue(r_saved1.warnings)

                    # 2. Good overlay
                    r_good = lean.check("OverlayCycle.lean", text="theorem clean (n : Nat) : n = n := rfl\n")
                    self.assertTrue(r_good.ok)
                    self.assertEqual(r_good.diagnostics, ())

                    # 3. Bad overlay
                    r_bad = lean.check("OverlayCycle.lean", text="theorem bad : 1 = 2 := rfl\n")
                    self.assertFalse(r_bad.ok)
                    self.assertTrue(r_bad.errors)

                    # 4. Empty overlay `""` (must override disk, not fall back to disk)
                    r_empty = lean.check("OverlayCycle.lean", text="")
                    self.assertTrue(r_empty.ok)
                    self.assertEqual(r_empty.diagnostics, ())

                    # 5. Saved text again
                    r_saved2 = lean.check("OverlayCycle.lean")
                    self.assertTrue(r_saved2.ok)
                    self.assertEqual(_diag_tuples(r_saved2.diagnostics), _diag_tuples(r_saved1.diagnostics))

                    self.assertEqual(Path.cwd(), self.other_cwd.resolve())
        finally:
            os.chdir(old_cwd)

        self.assertEqual(f.read_bytes(), raw_bytes)
        self.assertEqual(f.stat().st_mtime_ns, mtime_before)

    def test_goals_tactics_duplicates_early_stop_timeouts_and_recovery(self) -> None:
        f = self.project / "Tactics.lean"
        src = (
            "theorem term_only : True := trivial\n\n"
            "example (n : Nat) : n = n := by\n"
            "  sorry\n"
        )
        f.write_text(src, encoding="utf-8")

        with Client(project=self.project, lean_options={}) as lean:
            # Unavailable goals raise GoalNotFoundError.
            with self.assertRaises(GoalNotFoundError):
                lean.goals("Tactics.lean", line=1)
            with self.assertRaises(GoalNotFoundError):
                lean.goals("Tactics.lean", line=99)

            g = lean.goals("Tactics.lean", line=4)
            self.assertEqual(g.goals, ("n : Nat\n⊢ n = n",))
            self.assertEqual(g.line, 4)
            self.assertEqual(g.col, 2)
            self.assertTrue(g.is_sorry)

            # Successful, partial, failing, parse-error, sorry, and timed-out single tactics.
            a_ok = lean.try_tactic("Tactics.lean", line=4, tactic="rfl")
            self.assertTrue(a_ok.proved)
            self.assertEqual(a_ok.status, "proved")
            self.assertEqual(a_ok.goals, ())

            a_part = lean.try_tactic("Tactics.lean", line=4, tactic="have h : n = n := rfl")
            self.assertTrue(a_part.ok)
            self.assertFalse(a_part.proved)
            self.assertEqual(a_part.status, "ok")
            self.assertEqual(len(a_part.goals), 1)
            self.assertIn("h : n = n", a_part.goals[0])

            a_fail = lean.try_tactic("Tactics.lean", line=4, tactic="exact False")
            self.assertFalse(a_fail.ok)
            self.assertFalse(a_fail.proved)
            self.assertEqual(a_fail.status, "error")
            self.assertTrue(a_fail.diagnostics)

            a_parse = lean.try_tactic("Tactics.lean", line=4, tactic="exact (")
            self.assertFalse(a_parse.ok)
            self.assertEqual(a_parse.status, "error")
            self.assertTrue(a_parse.error)

            a_sorry = lean.try_tactic("Tactics.lean", line=4, tactic="sorry")
            self.assertFalse(a_sorry.ok)
            self.assertFalse(a_sorry.proved)
            self.assertEqual(a_sorry.status, "error")
            self.assertIn("sorry", a_sorry.proof_status or "")

            a_to = lean.try_tactic("Tactics.lean", line=4, tactic="sleep 5000", timeout=0.3)
            self.assertFalse(a_to.ok)
            self.assertFalse(a_to.proved)
            self.assertEqual(a_to.status, "timeout")

            # Duplicates + mixed outcomes + per-tactic timeout in try_many.
            proposals = ["exact False", "rfl", "have h : n = n := rfl", "rfl", "sleep 5000"]
            attempts = lean.try_many(
                "Tactics.lean",
                line=4,
                tactics=proposals,
                timeout=0.3,
                stop_on_proved=False,
                max_parallel=4,
            )
            self.assertEqual([a.index for a in attempts], [0, 1, 2, 3, 4])
            self.assertEqual([a.tactic for a in attempts], proposals)
            self.assertEqual([a.status for a in attempts], ["error", "proved", "ok", "proved", "timeout"])

            # Early stop cancels remaining work once a proof succeeds.
            stopped = lean.try_many(
                "Tactics.lean",
                line=4,
                tactics=["rfl", "sleep 5000", "exact False"],
                timeout=1.0,
                stop_on_proved=True,
                max_parallel=1,
            )
            self.assertEqual(stopped[0].index, 0)
            self.assertTrue(stopped[0].proved)
            self.assertTrue(all(a.status == "cancelled" for a in stopped[1:]), stopped)

            # Whole-request check timeout raises RequestTimeoutError, and client recovers cleanly afterwards.
            with self.assertRaises(RequestTimeoutError):
                lean.check(
                    "Tactics.lean",
                    text="theorem slow : True := by\n  sleep 5000\n  trivial\n",
                    timeout=0.3,
                )

            # Whole-request parent timeout in try_tactic raises RequestTimeoutError, and client recovers cleanly.
            slow_prefix = "theorem slow : True := by\n  sleep 5000\n  trivial\n\nexample : True := by\n  sorry\n"
            with self.assertRaises(RequestTimeoutError):
                lean.try_tactic("Tactics.lean", line=6, tactic="trivial", text=slow_prefix, timeout=0.3)

            # Subsequent request after timeouts still works on the same client.
            recovered = lean.check("Tactics.lean")
            self.assertTrue(recovered.ok)

    def test_overlay_changing_imports_uses_built_local_module(self) -> None:
        proj = Path(tempfile.mkdtemp(prefix="leanboost-client-imports-"))
        self.addCleanup(shutil.rmtree, proj, True)
        (proj / "lean-toolchain").write_text(
            f"leanprover/lean4:v{lean_version(find_lean_sysroot())}\n",
            encoding="utf-8",
        )
        (proj / "lakefile.toml").write_text('name = "clientdemo"\n\n[[lean_lib]]\nname = "Dep"\n', encoding="utf-8")
        (proj / "Dep.lean").write_text("def depVal : Nat := 7\n", encoding="utf-8")
        main_file = proj / "Main.lean"
        disk_src = "theorem plain : True := trivial\n"
        main_file.write_text(disk_src, encoding="utf-8")

        with Client(project=proj, lean_options={}) as lean:
            self.assertTrue(lean.check("Main.lean").ok)
            res = lean.check("Main.lean", text="import Dep\n\ntheorem usesDep : depVal = 7 := rfl\n")
            self.assertTrue(res.ok, res)
        self.assertEqual(main_file.read_text(encoding="utf-8"), disk_src)

    def test_runnable_example_and_fresh_lake_env_lean_comparison(self) -> None:
        work = Path(tempfile.mkdtemp(prefix="leanboost-example-run-"))
        self.addCleanup(shutil.rmtree, work, True)
        (work / "lean-toolchain").write_text(
            f"leanprover/lean4:v{lean_version(find_lean_sysroot())}\n",
            encoding="utf-8",
        )
        (work / "lakefile.toml").write_text('name = "exdemo"\n', encoding="utf-8")
        (work / ".lake").mkdir()
        ex_lean = work / "Example.lean"
        original = EXAMPLE_LEAN.read_text(encoding="utf-8")
        self.assertEqual(original, "example (n : Nat) : n = n := by\n  sorry\n")
        ex_lean.write_text(original, encoding="utf-8")

        # Run examples/quickstart.py as written against the real worker.
        env = {**os.environ, "PYTHONPATH": str(REPO_ROOT / "src")}
        proc = subprocess.run(
            [sys.executable, str(EXAMPLE_SCRIPT)],
            cwd=work,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("0 rfl proved", proc.stdout)
        self.assertIn("1 exact False error", proc.stdout)
        self.assertEqual(ex_lean.read_text(encoding="utf-8"), original)

        # Separate temporary copy for fresh `lake env lean` comparison (good + deliberately broken replacement).
        verify_dir = Path(tempfile.mkdtemp(prefix="leanboost-example-verify-"))
        self.addCleanup(shutil.rmtree, verify_dir, True)
        (verify_dir / "lean-toolchain").write_text(
            f"leanprover/lean4:v{lean_version(find_lean_sysroot())}\n",
            encoding="utf-8",
        )
        (verify_dir / "lakefile.toml").write_text('name = "exverify"\n', encoding="utf-8")
        good_copy = verify_dir / "Good.lean"
        good_copy.write_text(original.replace("  sorry", "  rfl", 1), encoding="utf-8")
        bad_copy = verify_dir / "Bad.lean"
        bad_copy.write_text(original.replace("  sorry", "  exact False", 1), encoding="utf-8")

        good_ok, good_diags = _run_fresh_lean(verify_dir, good_copy)
        bad_ok, bad_diags = _run_fresh_lean(verify_dir, bad_copy)
        self.assertTrue(good_ok, good_diags)
        self.assertEqual(good_diags, [])
        self.assertFalse(bad_ok)
        self.assertTrue(any(sev == "error" for _, _, sev, _ in bad_diags), bad_diags)

        with Client(project=work, lean_options={}) as lean:
            sdk_good = lean.check("Example.lean", text=good_copy.read_text(encoding="utf-8"))
            sdk_bad = lean.check("Example.lean", text=bad_copy.read_text(encoding="utf-8"))
            self.assertEqual(sdk_good.ok, good_ok)
            self.assertEqual(_diag_tuples(sdk_good.diagnostics), good_diags)
            self.assertEqual(sdk_bad.ok, bad_ok)
            self.assertEqual(_diag_tuples(sdk_bad.diagnostics), bad_diags)

    @unittest.skipUnless(shutil.which("uv"), "uv is required to test installed package outside source tree")
    def test_example_runs_from_installed_package_outside_source_tree(self) -> None:
        work = Path(tempfile.mkdtemp(prefix="leanboost-installed-example-"))
        self.addCleanup(shutil.rmtree, work, True)
        (work / "lean-toolchain").write_text(
            f"leanprover/lean4:v{lean_version(find_lean_sysroot())}\n",
            encoding="utf-8",
        )
        (work / "lakefile.toml").write_text('name = "pkgdemo"\n', encoding="utf-8")
        (work / ".lake").mkdir()
        (work / "Example.lean").write_text(EXAMPLE_LEAN.read_text(encoding="utf-8"), encoding="utf-8")
        script_copy = work / "quickstart.py"
        script_copy.write_text(EXAMPLE_SCRIPT.read_text(encoding="utf-8"), encoding="utf-8")

        env = {k: v for k, v in os.environ.items() if k != "PYTHONPATH"}
        # Build a fresh wheel from the current working tree and confirm PEP 561 `py.typed` is packaged.
        dist_dir = work / "dist"
        build = subprocess.run(
            ["uv", "build", "--wheel", "--offline", "--out-dir", str(dist_dir), str(REPO_ROOT)],
            cwd=work,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(build.returncode, 0, build.stdout + build.stderr)
        wheels = list(dist_dir.glob("leanboost-*.whl"))
        self.assertEqual(len(wheels), 1, wheels)
        wheel = wheels[0]
        with zipfile.ZipFile(wheel) as zf:
            names = set(zf.namelist())
        self.assertIn("leanboost/py.typed", names)
        self.assertIn("leanboost/client.py", names)
        self.assertIn("leanboost/results.py", names)
        self.assertIn("leanboost/worker/ProofSnapshot.lean", names)
        self.assertIn("leanboost/worker/Refute.lean", names)

        # Confirm import resolves from the installed wheel (not the source tree) with `py.typed` present.
        check_loc = subprocess.run(
            [
                "uv",
                "run",
                "--offline",
                "--no-project",
                "--with",
                str(wheel),
                "python",
                "-c",
                "import leanboost; print(leanboost.__file__); assert 'ConfigurationError' in leanboost.__all__",
            ],
            cwd=work,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(check_loc.returncode, 0, check_loc.stdout + check_loc.stderr)
        imported_from = Path(check_loc.stdout.strip()).resolve()
        self.assertFalse(imported_from.is_relative_to(REPO_ROOT / "src"), imported_from)
        self.assertTrue((imported_from.parent / "py.typed").is_file(), imported_from.parent)

        for command in ("leanboost", "leanboost-session", "leanboost-lemmas"):
            help_out = subprocess.run(
                ["uv", "run", "--offline", "--no-project", "--with", str(wheel), command, "--help"],
                cwd=work, env=env, capture_output=True, text=True, check=True,
            ).stdout
            self.assertIn(f"usage: {command} ", help_out)
            self.assertEqual("try-many" in help_out, command != "leanboost-lemmas")
            self.assertEqual("lookup" in help_out, command != "leanboost-session")

        # Run the example script itself from the installed wheel outside the source tree.
        run_ex = subprocess.run(
            [
                "uv",
                "run",
                "--offline",
                "--no-project",
                "--with",
                str(wheel),
                "python",
                str(script_copy),
            ],
            cwd=work,
            env=env,
            capture_output=True,
            text=True,
            check=False,
        )
        self.assertEqual(run_ex.returncode, 0, run_ex.stdout + run_ex.stderr)
        self.assertIn("0 rfl proved", run_ex.stdout)
        self.assertIn("1 exact False error", run_ex.stdout)

    def test_lakefile_error_prevents_silent_auto_implicit_fallback(self) -> None:
        proj = Path(tempfile.mkdtemp(prefix="leanboost-client-lakefile-"))
        self.addCleanup(shutil.rmtree, proj, True)
        (proj / "lean-toolchain").write_text(
            f"leanprover/lean4:v{lean_version(find_lean_sysroot())}\n",
            encoding="utf-8",
        )
        (proj / "lakefile.lean").write_text(
            "import Lake\nopen Lake DSL\n\n"
            "package strictdemo where\n"
            "  leanOptions := #[⟨`autoImplicit, false⟩]\n\n"
            "@[default_target] lean_lib StrictDemo where\n",
            encoding="utf-8",
        )
        target = proj / "StrictDemo" / "Basic.lean"
        target.parent.mkdir()
        target.write_text("theorem refl_any (x : α) : x = x := rfl\n", encoding="utf-8")

        # 1. With valid lakefile.lean (`autoImplicit := false`), undeclared `α` is rejected.
        with patch("leanboost.session.CACHE_ROOT", proj / "cache"):
            with Client(project=proj) as lean:
                self.assertIsNone(lean.config_warning)
                res = lean.check("StrictDemo/Basic.lean")
                self.assertFalse(res.ok, res)
                self.assertTrue(any("Unknown identifier `α`" in d.message for d in res.diagnostics), res)
                self.assertIsNotNone(res.parent_startup_s)

        # 2. A simulated LakefileError must raise ConfigurationError by default, never silently return ok=True.
        with patch("leanboost.session.read_lakefile", side_effect=LakefileError("simulated translate failure")):
            with self.assertRaises(ConfigurationError) as ctx:
                Client(project=proj)
            self.assertIsInstance(ctx.exception.__cause__, LakefileError)

            # 3. Opt-in `strict_config=False` exposes the configuration warning on both client and cold CheckResult.
            with Client(project=proj, strict_config=False) as fallback_lean:
                self.assertIn("simulated translate failure", fallback_lean.config_warning or "")
                res_fb = fallback_lean.check("StrictDemo/Basic.lean")
                self.assertTrue(res_fb.ok, res_fb)  # Lean default autoImplicit=true
                self.assertIn("simulated translate failure", res_fb.hint or "")

        # 4. An actually unreadable lakefile.lean on disk also raises ConfigurationError by default.
        (proj / "lakefile.lean").write_text("import Lake\nthis is not valid lean\n", encoding="utf-8")
        with patch("leanboost.session.CACHE_ROOT", proj / "cache2"):
            with self.assertRaises(ConfigurationError) as ctx_broken:
                Client(project=proj)
            self.assertIsInstance(ctx_broken.exception.__cause__, LakefileError)

        # 5. Malformed lakefile.toml: CLI and daemon reject on both cold and subsequent (warm-attempt) checks,
        # while SDK strict mode raises ConfigurationError and explicit fallback mode succeeds with warning/hint.
        bad_toml_proj = Path(tempfile.mkdtemp(prefix="leanboost-client-badtoml-"))
        self.addCleanup(shutil.rmtree, bad_toml_proj, True)
        (bad_toml_proj / "lean-toolchain").write_text(
            f"leanprover/lean4:v{lean_version(find_lean_sysroot())}\n",
            encoding="utf-8",
        )
        (bad_toml_proj / "lakefile.toml").write_text("name = [\n", encoding="utf-8")
        plain = bad_toml_proj / "Plain.lean"
        plain.write_text("theorem t : True := trivial\n", encoding="utf-8")

        sdir = bad_toml_proj / "session"
        self.addCleanup(stop_daemon, sdir)
        with self.assertRaises(tomllib.TOMLDecodeError):
            serve_daemon(sdir, root=bad_toml_proj)
        self.assertFalse(daemon_socket(sdir).exists())

        cli_env = {**os.environ, "PYTHONPATH": str(REPO_ROOT / "src")}
        cli_cmd = [
            sys.executable,
            "-m",
            "leanboost.session",
            "check",
            str(plain),
            "--root",
            str(bad_toml_proj),
            "--session-dir",
            str(sdir),
            "--no-fix",
        ]
        cold_cli = subprocess.run(cli_cmd, cwd=bad_toml_proj, env=cli_env, capture_output=True, text=True, check=False)
        self.assertNotEqual(cold_cli.returncode, 0, cold_cli.stdout + cold_cli.stderr)
        self.assertIn("TOMLDecodeError", cold_cli.stdout + cold_cli.stderr)
        self.assertFalse(daemon_socket(sdir).exists())

        # Second CLI check must also be rejected (no silently passing warm daemon without a warning).
        warm_cli = subprocess.run(cli_cmd, cwd=bad_toml_proj, env=cli_env, capture_output=True, text=True, check=False)
        self.assertNotEqual(warm_cli.returncode, 0, warm_cli.stdout + warm_cli.stderr)
        self.assertIn("TOMLDecodeError", warm_cli.stdout + warm_cli.stderr)
        self.assertFalse(daemon_socket(sdir).exists())

        with self.assertRaises(ConfigurationError) as ctx_bad_toml:
            Client(project=bad_toml_proj)
        self.assertIsInstance(ctx_bad_toml.exception.__cause__, tomllib.TOMLDecodeError)
        with Client(project=bad_toml_proj, strict_config=False) as fb_toml:
            self.assertIn("lakefile.toml", fb_toml.config_warning or "")
            res_toml = fb_toml.check("Plain.lean")
            self.assertTrue(res_toml.ok, res_toml)
            self.assertIn("lakefile.toml", res_toml.hint or "")


if __name__ == "__main__":
    unittest.main()
