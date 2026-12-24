"""`leanboost-session check`: Lean's own fixes applied on request, and names suggested for unknown ones."""

from __future__ import annotations

import errno
import io
import json
import os
import shutil
import subprocess
import tempfile
import time
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from typing import Any
import unittest.mock
from unittest.mock import patch

from leanboost import check
from leanboost.catalog import Catalog, CatalogRow, ModuleFile
from leanboost.lemmas import store_path
from leanboost.session import main as session_main
from leanboost.session import _rpc, daemon_socket, stop_daemon
from leanboost.toolchain import find_lean_sysroot, lean_version

SOURCE = (
    "theorem newName (n : Nat) : n + 0 = n := Nat.add_zero n\n"
    '@[deprecated newName (since := "2026-01-01")]\n'
    "theorem oldName (n : Nat) : n + 0 = n := Nat.add_zero n\n\n"
    "theorem uses (n m : Nat) : n + 0 + m = n + m := by\n"
    "  simp only [Nat.add_zero, Nat.mul_one]\n\n"
    "theorem uses2 (n : Nat) : n + 0 = n := oldName n\n\n"
    "theorem swap (a b : Nat) : a + b = b + a := Nat.add_com a b\n"
)


def _has_lean() -> bool:
    try:
        find_lean_sysroot()
    except Exception:  # noqa: BLE001 - any failure to locate Lean means skip
        return False
    return True


@unittest.skipUnless(_has_lean(), "a Lean toolchain is required")
class TestCheckCommand(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-check-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.root = self.tmp / "proj"
        (self.root / ".lake").mkdir(parents=True)
        (self.root / "lean-toolchain").write_text(f"leanprover/lean4:v{lean_version(find_lean_sysroot())}\n")
        self.sessions = self.tmp / "session"
        self.addCleanup(stop_daemon, self.sessions)
        olean = self.tmp / "Basic.olean"
        olean.write_bytes(b"x")
        catalog = Catalog(store_path(self.root), home_package="proj")
        catalog.replace_modules([ModuleFile("Init.Data.Nat.Basic", "lean4", olean)], [
            CatalogRow("Init.Data.Nat.Basic", "Nat.add_comm", "k1", "lean4", "user", True),
            CatalogRow("Init.Data.Nat.Basic", "Nat.add_assoc", "k2", "lean4", "user", True),
        ])
        catalog.close()
        self.file = self.root / "Fix.lean"
        self.file.write_text(SOURCE, encoding="utf-8")
        env = patch.dict(os.environ, {"LEANBOOST_CHECK_FIX": "0"})
        env.start()
        self.addCleanup(env.stop)

    def check(self, *flags: str) -> tuple[int, str]:
        out = io.StringIO()
        with redirect_stdout(out), redirect_stderr(out):
            rc = session_main(["check", str(self.file), "--root", str(self.root),
                               "--session-dir", str(self.sessions), *flags])
        return rc, out.getvalue()

    def test_fix_applies_leans_edits_and_suggests_the_misspelt_name(self) -> None:
        rc, out = self.check("--fix")
        self.assertEqual(rc, 1, out)  # the misspelt name is still an error
        self.assertIn("fixed: ", out)
        self.assertIn("`Nat.mul_one`", out)
        self.assertIn("`oldName` with `newName`", out)
        self.assertIn("was edited on disk by these fixes", out)
        self.assertRegex(out, r"Fix.lean:10:\d+: error: .*Nat\.add_com.*\n  did you mean `Nat.add_comm`")
        self.assertIn("Fix.lean: 1 error(s), 0 warning(s)", out)
        text = self.file.read_text(encoding="utf-8")
        self.assertIn("simp only [Nat.add_zero]\n", text)
        self.assertIn("n + 0 = n := newName n", text)

    def test_a_save_during_the_fix_recheck_is_not_rolled_back(self) -> None:
        from leanboost import check as check_mod

        saved = SOURCE + "\ntheorem extra : False := trivial\n"  # also a new error, so the edits are not kept
        real, calls = check_mod._check, []

        def save_then_check(sock: Path, file: Path, timeout: float) -> dict[str, Any]:
            calls.append(file)
            if len(calls) == 2:  # an editor saves while Lean's edits are re-checked
                file.write_text(saved, encoding="utf-8")
            return real(sock, file, timeout)

        with patch.object(check_mod, "_check", save_then_check):
            rc, out = self.check("--fix")
        self.assertEqual(len(calls), 2, out)
        self.assertEqual(self.file.read_text(encoding="utf-8"), saved)
        self.assertIn("changed on disk while Lean's suggested edits were re-checked", out)

    def test_without_fix_the_file_is_left_alone_and_names_are_still_suggested(self) -> None:
        rc, out = self.check()
        self.assertEqual(rc, 1, out)
        self.assertEqual(self.file.read_text(encoding="utf-8"), SOURCE)
        self.assertNotIn("fixed: ", out)
        self.assertIn("did you mean `Nat.add_comm`", out)
        self.assertIn("Fix.lean: 1 error(s), 2 warning(s)", out)


    def test_the_daemon_notes_a_worker_start_for_progress(self) -> None:
        since = time.time()
        self.check()
        notes = _rpc(daemon_socket(self.sessions), {"op": "progress", "since": since}, 5.0)["notes"]
        self.assertTrue(any(n["message"].startswith("starting a local worker for ") for n in notes), notes)


@unittest.skipUnless(_has_lean(), "a Lean toolchain is required")
class TestGoals(unittest.TestCase):
    """The goal at a `sorry` or a failed tactic follows the message, unless the message shows it."""

    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-goals-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.root = self.tmp / "proj"
        (self.root / ".lake").mkdir(parents=True)
        (self.root / "lean-toolchain").write_text(f"leanprover/lean4:v{lean_version(find_lean_sysroot())}\n")
        self.addCleanup(stop_daemon, self.tmp / "session")

    def check(self, source: str, *args: str) -> str:
        (self.root / "H.lean").write_text(source, encoding="utf-8")
        out = io.StringIO()
        with redirect_stdout(out), redirect_stderr(out):
            session_main(["check", str(self.root / "H.lean"), "--no-fix", *args, "--root", str(self.root),
                          "--session-dir", str(self.tmp / "session")])
        return out.getvalue()

    def test_the_goal_of_each_sorry_follows_its_warning(self) -> None:
        source = ("theorem é_two (p q : Prop) (hp : p) (hq : q) : p ∧ q := by\n  constructor\n  · sorry -- sorry\n  · sorry\n\n"
                  "def term : Nat := sorry\n\ntheorem last (n : Nat) : n = n := by sorry\n")
        lines = self.check(source, "--goals").splitlines()
        at = lines.index("goal at the `sorry` on line 3:")
        self.assertIn("declaration uses", lines[at - 1])
        self.assertEqual(lines[at + 1 : at + 6], ["case left", "p q : Prop", "hp : p", "hq : q", "⊢ p"])
        self.assertEqual(lines[at + 6], "goal at the `sorry` on line 4:")
        self.assertEqual(lines[at + 11], "⊢ q")
        self.assertEqual(lines[lines.index("goal at the `sorry` on line 8:") + 2], "⊢ n = n")
        self.assertEqual(sum(line.startswith("goal at") for line in lines), 3)  # none for the term
        self.assertNotIn("goal at", self.check(source))  # only on request
        self.assertEqual(self.check(source + "\ntheorem more : 1 = 1 := by sorry\n", "--goals").count("goal at"), 3)

    def test_a_failed_tactic_shows_its_goal_once(self) -> None:
        out = self.check("theorem t (a b : Nat) (h : a = b) : b = a := by\n  cases Nat.lt_irrefl\n", "--goals")
        self.assertLessEqual(out.count("⊢ b = a"), 1, out)
        out = self.check("theorem t (a b : Nat) (h : a = b) : b = a := by\n  rw [Nat.add_comm]\n", "--goals")
        self.assertEqual((out.count("⊢ b = a"), out.count("goal at")), (1, 0), out)  # Lean's message has it
        out = self.check("theorem t (a b : Nat) (h : a = b) : b = a := by\n  simp only [Nat.add_zero]\n", "--goals")
        self.assertIn("goal at this tactic on line 2:\na b : Nat\nh : a = b\n⊢ b = a\n", out)

    def test_unsaved_text_and_json(self) -> None:
        self.check("theorem t : True := trivial\n")
        new = self.tmp / "new.lean"
        new.write_text("theorem t (n : Nat) : n = n := by\n  sorry\n")
        args = ["check", str(self.root / "H.lean"), "--goals", "--json", "--content", str(new), "--root", str(self.root),
                "--session-dir", str(self.tmp / "session")]
        out = io.StringIO()
        with redirect_stdout(out):
            session_main(args)
        self.assertEqual(json.loads(out.getvalue())["goals"], {"0": ["goal at the `sorry` on line 2:\nn : Nat\n⊢ n = n"]})

    def test_a_long_goal_keeps_its_target(self) -> None:
        goal = "\n".join([*(f"h{i} : {'x' * 40}" for i in range(100)), "⊢ target"])
        short = check._shortened(goal)
        self.assertLess(len(short), check.MAX_GOAL_CHARS + 60)
        self.assertTrue(short.startswith("… (earlier hypotheses left out)\nh") and short.endswith("\nh99 : " + "x" * 40 + "\n⊢ target"))
        self.assertEqual(check._shortened("n : Nat\n⊢ n = n"), "n : Nat\n⊢ n = n")
        self.assertLess(len(check._shortened("h : p\n⊢ " + "y" * 9000)), check.MAX_GOAL_CHARS + 10)


@unittest.skipUnless(_has_lean(), "a Lean toolchain is required")
class TestSeveralFiles(unittest.TestCase):
    def test_their_stale_imports_are_built_in_one_go(self) -> None:
        tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-files-"))
        self.addCleanup(shutil.rmtree, tmp, True)
        self.addCleanup(stop_daemon, tmp / "session")
        sysroot = find_lean_sysroot()
        root = tmp / "proj"
        (root / "P").mkdir(parents=True)
        (root / "lean-toolchain").write_text(f"leanprover/lean4:v{lean_version(sysroot)}\n")
        (root / "lakefile.toml").write_text('name = "p"\n[[lean_lib]]\nname = "P"\n')
        sources = {"A": "def a := 1\n", "B": "import P.A\ndef b := a\n",
                   "UseA": "import P.A\ntheorem t : a = 2 := rfl\n", "UseB": "import P.B\ntheorem t : b = 2 := rfl\n"}
        for name, source in sources.items():
            (root / "P" / f"{name}.lean").write_text(source)
        uses = [str(root / "P" / f"{name}.lean") for name in ("UseA", "UseB")]

        def check() -> list[dict[str, Any]]:
            out = io.StringIO()
            with redirect_stdout(out), redirect_stderr(io.StringIO()):
                session_main(["check", *uses, "--json", "--root", str(root), "--session-dir", str(tmp / "session")])
            return [json.loads(line) for line in out.getvalue().splitlines()]

        with patch.dict(os.environ, PATH=f"{sysroot / 'bin'}:{os.environ['PATH']}"):
            subprocess.run(["lake", "build", "P.B"], cwd=root, check=True, capture_output=True)
            self.assertEqual([r["ok"] for r in check()], [False, False])
            (root / "P" / "A.lean").write_text("def a := 2\n")
            results = check()
            self.assertEqual([r["diagnostics"] for r in results], [[], []])
            self.assertFalse(any("built_imports" in r for r in results), results)  # no check had to build
            (root / "P" / "A.lean").write_text("def a := nope\n")
            self.assertTrue(all("P/A.lean:1:" in r["error"] for r in check()))  # each file's own check says why


class TestUncheckedExitStatus(unittest.TestCase):
    """A file the session could not check at all exits 3, apart from Lean errors (1), so callers can fall back."""

    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-check-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        (self.tmp / "lean-toolchain").write_text("leanprover/lean4:v4.0.0\n")
        self.file = self.tmp / "A.lean"
        self.file.write_text("theorem t : True := trivial\n")

    def run_check(self, answer: Any, *flags: str, err: io.StringIO | None = None) -> tuple[int, str]:
        out = io.StringIO()
        with (
            patch("leanboost.check.ensure_daemon", return_value=self.tmp / "session.sock"),
            patch("leanboost.check._rpc", side_effect=answer),
            redirect_stdout(out),
            redirect_stderr(err or out),
        ):
            rc = session_main(["check", str(self.file), "--root", str(self.tmp), "--no-fix", *flags])
        return rc, out.getvalue()

    def test_a_dead_session_exits_3(self) -> None:
        rc, out = self.run_check(ConnectionRefusedError("refused"))
        self.assertEqual(rc, 3, out)
        self.assertIn("session unavailable", out)
        self.assertIn("A.lean: not checked", out)
        self.assertNotIn("error(s)", out)

    def test_a_timeout_is_a_failed_check_not_an_unchecked_file(self) -> None:
        rc, out = self.run_check(lambda *a, **k: {"ok": False, "status": "timeout", "error": "slow"})
        self.assertEqual(rc, 1, out)
        self.assertIn("timed out after 300s", out)
        self.assertNotIn("error(s)", out)

    def test_no_start_without_a_running_session_exits_3_and_starts_nothing(self) -> None:
        out = io.StringIO()
        with patch("leanboost.session.subprocess.Popen") as start, redirect_stdout(out), redirect_stderr(out):
            rc = session_main(["check", str(self.file), "--root", str(self.tmp),
                               "--session-dir", str(self.tmp / "none"), "--no-start"])
        self.assertEqual(rc, 3, out.getvalue())
        self.assertIn("no running session", out.getvalue())
        start.assert_not_called()

    def run_unstartable(self, *flags: str) -> tuple[int, str, str]:
        """A check whose daemon cannot bind its socket: the session dir's path is too long for a Unix socket, and
        so is the directory for the short socket paths that stand in for long ones."""
        sdir = self.tmp / ("s" * 120)
        out, err = io.StringIO(), io.StringIO()
        with (
            patch.dict(os.environ, {"LEANBOOST_SOCKET_DIR": str(self.tmp / ("t" * 120))}),
            redirect_stdout(out),
            redirect_stderr(err),
        ):
            rc = session_main(["check", str(self.file), "--root", str(self.tmp), "--session-dir", str(sdir),
                               "--no-fix", *flags])
        return rc, out.getvalue(), err.getvalue()

    def test_a_daemon_that_cannot_bind_its_socket_exits_3_and_says_why(self) -> None:
        rc, out, err = self.run_unstartable()
        self.assertEqual(rc, 3, err)
        self.assertIn("session daemon exited (1) before it was ready: cannot listen on a Unix socket", err)
        self.assertNotIn("Traceback", err)
        self.assertEqual(out, "")

    def test_a_daemon_that_cannot_start_prints_an_unchecked_json_result(self) -> None:
        rc, out, err = self.run_unstartable("--json")
        self.assertEqual(rc, 3, err)
        res = json.loads(out)
        self.assertEqual((res["ok"], res["status"]), (False, "unchecked"))
        self.assertNotIn("diagnostics", res)
        self.assertIn("cannot listen on a Unix socket", res["error"])

    def test_a_daemon_that_exits_early_exits_3_with_its_last_log_line(self) -> None:
        def crash(*_a: Any, stdout: Any, **_k: Any) -> Any:
            stdout.write(b"Traceback (most recent call last):\nRuntimeError: no worker for you\n")
            stdout.flush()
            proc = unittest.mock.MagicMock(returncode=2)
            proc.poll.return_value = 2
            return proc

        sdir = self.tmp / "sess"
        sdir.mkdir()
        (sdir / "daemon.log").write_bytes(b"an older run's last line\n")
        out, err = io.StringIO(), io.StringIO()
        with patch("leanboost.session.subprocess.Popen", side_effect=crash), redirect_stdout(out), redirect_stderr(err):
            rc = session_main(["check", str(self.file), "--root", str(self.tmp), "--session-dir", str(sdir),
                               "--no-fix", "--json"])
        self.assertEqual(rc, 3, err.getvalue())
        self.assertIn("exited (2) before it was ready: RuntimeError: no worker for you", err.getvalue())
        self.assertEqual(json.loads(out.getvalue())["status"], "unchecked")

    def test_a_session_dir_that_cannot_be_made_exits_3_and_names_the_fix(self) -> None:
        blocker = self.tmp / "not-a-dir"
        blocker.write_text("")
        out, err = io.StringIO(), io.StringIO()
        with patch("leanboost.session.subprocess.Popen") as start, redirect_stdout(out), redirect_stderr(err):
            rc = session_main(["check", str(self.file), "--root", str(self.tmp),
                               "--session-dir", str(blocker / "sess"), "--no-fix", "--json"])
        self.assertEqual(rc, 3, err.getvalue())
        self.assertIn(f"cannot start a session daemon in {blocker / 'sess'}", err.getvalue())
        self.assertIn("LEANBOOST_SESSION_DIR", err.getvalue())
        self.assertNotIn("Traceback", err.getvalue())
        self.assertEqual(json.loads(out.getvalue())["status"], "unchecked")
        start.assert_not_called()

    def test_a_read_only_session_cache_exits_3(self) -> None:
        def read_only(*_a: Any, **_k: Any) -> None:
            raise OSError(errno.EROFS, "Read-only file system", str(self.tmp / "ro"))

        out, err = io.StringIO(), io.StringIO()
        with patch("leanboost.session.Path.mkdir", read_only), redirect_stdout(out), redirect_stderr(err):
            rc = session_main(["check", str(self.file), "--root", str(self.tmp),
                               "--session-dir", str(self.tmp / "ro" / "sess"), "--no-fix"])
        self.assertEqual(rc, 3, err.getvalue())
        self.assertIn("Read-only file system", err.getvalue())

    def test_a_daemon_that_never_gets_ready_exits_3(self) -> None:
        proc = unittest.mock.MagicMock()
        proc.poll.return_value = None
        out, err = io.StringIO(), io.StringIO()
        with (
            patch("leanboost.session.subprocess.Popen", return_value=proc),
            patch("leanboost.session.time.monotonic", side_effect=[0.0, 0.0, 301.0]),
            redirect_stdout(out),
            redirect_stderr(err),
        ):
            rc = session_main(["check", str(self.file), "--root", str(self.tmp),
                               "--session-dir", str(self.tmp / "sess"), "--no-fix"])
        self.assertEqual(rc, 3, err.getvalue())
        self.assertIn("not ready within 300s", err.getvalue())
        proc.kill.assert_called_once()

    def test_lean_errors_exit_1(self) -> None:
        diag = {"line": 1, "col": 0, "severity": "error", "message": "boom"}
        rc, out = self.run_check(lambda *a, **k: {"ok": False, "diagnostics": [diag]})
        self.assertEqual(rc, 1, out)
        self.assertIn("A.lean:1:0: error: boom", out)

    def test_warning_as_error_fails_on_a_warning_and_prints_information(self) -> None:
        diags = [{"line": 1, "col": 0, "severity": "warning", "message": "unused variable `h`"},
                 {"line": 3, "col": 0, "severity": "information", "message": "'t' depends on axioms: [propext]"}]
        answer = lambda *a, **k: {"ok": True, "diagnostics": diags}  # noqa: E731
        rc, out = self.run_check(answer)
        self.assertEqual(rc, 0, out)
        self.assertIn("A.lean:3:0: information: 't' depends on axioms: [propext]", out)
        rc, out = self.run_check(answer, "--warning-as-error")
        self.assertEqual(rc, 1, out)
        self.assertIn("warnings fail the check (--warning-as-error)", out)
        err = io.StringIO()
        rc, out = self.run_check(answer, "--warning-as-error", "--json", err=err)
        self.assertEqual(rc, 1)
        self.assertEqual(json.loads(out)["diagnostics"], diags)  # stdout stays one JSON document
        self.assertEqual(err.getvalue(), "")

    def test_a_slow_check_prints_the_daemons_progress_to_stderr_only(self) -> None:
        def answer(sock: Any, req: dict[str, Any], timeout: float) -> dict[str, Any]:
            if req["op"] == "progress":
                return {"ok": True, "notes": [{"seq": 1, "time": req["since"], "message": "starting a remote worker"}]}
            time.sleep(0.6)
            return {"ok": True, "diagnostics": []}

        err = io.StringIO()
        with patch.multiple("leanboost.check", PROGRESS_AFTER_S=0.05, PROGRESS_POLL_S=0.05, HEARTBEAT_S=0.2):
            rc, out = self.run_check(answer, "--json", err=err)
        self.assertEqual(rc, 0, out)
        self.assertEqual(json.loads(out)["diagnostics"], [])
        self.assertEqual(err.getvalue().count("A.lean: starting a remote worker"), 1, err.getvalue())
        self.assertIn("A.lean: still checking (", err.getvalue())

    def test_a_fast_check_prints_no_progress(self) -> None:
        calls: list[str] = []

        def answer(sock: Any, req: dict[str, Any], timeout: float) -> dict[str, Any]:
            calls.append(req["op"])
            return {"ok": True, "diagnostics": []}

        rc, out = self.run_check(answer)
        self.assertEqual((rc, calls), (0, ["check"]), out)
        self.assertNotIn("still checking", out)


if __name__ == "__main__":
    unittest.main()
