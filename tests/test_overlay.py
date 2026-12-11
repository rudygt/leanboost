"""Dry-run in-memory overlays (`--content`, `--edits`, and RPC/Python `text`) across `leanboost-session`."""

from __future__ import annotations

import io
import json
import os
import shutil
import subprocess
import tempfile
import threading
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from typing import Any
from unittest.mock import patch

from leanboost import check as _check_mod  # ensure bound before patching leanboost.session
from leanboost.engine import WorkerSpec
from leanboost.remote_engine import RemoteWorker
from leanboost.session import (
    FileSessionPool,
    _rpc,
    apply_edits,
    ensure_daemon,
    extract_header_info,
    load_overlay_text,
    session_rpc,
    stop_daemon,
)
from leanboost.session import main as session_main
from leanboost.toolchain import find_lean_sysroot, lean_version


def _has_lean() -> bool:
    try:
        find_lean_sysroot()
    except Exception:  # noqa: BLE001
        return False
    return True


class TestApplyEdits(unittest.TestCase):
    def test_single_and_sequential_edits(self) -> None:
        base = "theorem a : True := by\n  sorry\n"
        out = apply_edits(
            base,
            [
                {"old": "  sorry", "new": "  have h : True := trivial\n  sorry"},
                {"old": "  sorry", "new": "  exact h"},
            ],
        )
        self.assertEqual(out, "theorem a : True := by\n  have h : True := trivial\n  exact h\n")

    def test_empty_edits_list_is_noop(self) -> None:
        base = "theorem a : True := trivial\n"
        self.assertEqual(apply_edits(base, []), base)

    def test_file_field_matches_root_relative_cwd_relative_and_absolute(self) -> None:
        tmp = Path(tempfile.mkdtemp(prefix="leanboost-edits-"))
        self.addCleanup(shutil.rmtree, tmp, True)
        sub = tmp / "Pkg"
        sub.mkdir()
        target = sub / "Foo.lean"
        target.write_text("def x := 1\n", encoding="utf-8")

        # Root-relative path
        self.assertEqual(
            apply_edits("def x := 1\n", [{"file": "Pkg/Foo.lean", "old": "1", "new": "2"}], target=target, root=tmp),
            "def x := 2\n",
        )
        # Absolute path
        self.assertEqual(
            apply_edits("def x := 1\n", [{"file": str(target), "old": "1", "new": "3"}], target=target, root=tmp),
            "def x := 3\n",
        )
        # Cwd-relative path
        old_cwd = Path.cwd()
        os.chdir(sub)
        try:
            self.assertEqual(
                apply_edits("def x := 1\n", [{"file": "Foo.lean", "old": "1", "new": "4"}], target=target, root=tmp),
                "def x := 4\n",
            )
        finally:
            os.chdir(old_cwd)

    def test_rejects_cross_file_target(self) -> None:
        tmp = Path(tempfile.mkdtemp(prefix="leanboost-edits-"))
        self.addCleanup(shutil.rmtree, tmp, True)
        target = tmp / "Foo.lean"
        with self.assertRaisesRegex(ValueError, "one target file"):
            apply_edits(
                "def x := 1\n",
                [{"file": "Bar.lean", "old": "1", "new": "2"}],
                target=target,
                root=tmp,
            )

    def test_rejects_missing_ambiguous_empty_and_malformed_edits(self) -> None:
        with self.assertRaisesRegex(ValueError, "not found"):
            apply_edits("def x := 1\n", [{"old": "missing", "new": "2"}])
        with self.assertRaisesRegex(ValueError, "matched more than once"):
            apply_edits("a\na\n", [{"old": "a", "new": "b"}])
        with self.assertRaisesRegex(ValueError, "matched more than once"):
            apply_edits("-- aaa\n", [{"old": "aa", "new": "b"}])
        with self.assertRaisesRegex(ValueError, "non-empty"):
            apply_edits("def x := 1\n", [{"old": "", "new": "2"}])
        with self.assertRaisesRegex(ValueError, "string 'old' and 'new'"):
            apply_edits("def x := 1\n", [{"old": "1", "new": 2}])  # type: ignore[list-item]
        with self.assertRaisesRegex(ValueError, "must be an object"):
            apply_edits("def x := 1\n", ["not a dict"])  # type: ignore[list-item]
        with self.assertRaisesRegex(ValueError, "'file' must be a non-empty string"):
            apply_edits("def x := 1\n", [{"file": "", "old": "1", "new": "2"}])


class TestLoadOverlayText(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="leanboost-overlay-load-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.target = self.tmp / "Target.lean"
        self.target.write_text("theorem t : True := sorry\n", encoding="utf-8")

    def test_none_when_no_flags(self) -> None:
        self.assertIsNone(load_overlay_text(self.target))

    def test_content_from_file_and_stdin_including_empty_string(self) -> None:
        cand = self.tmp / "cand.lean"
        cand.write_text("theorem t : True := trivial\n", encoding="utf-8")
        self.assertEqual(load_overlay_text(self.target, content_path=str(cand)), "theorem t : True := trivial\n")

        empty = self.tmp / "empty.lean"
        empty.write_text("", encoding="utf-8")
        res = load_overlay_text(self.target, content_path=str(empty))
        self.assertIsNotNone(res)
        self.assertEqual(res, "")

        with patch("sys.stdin", io.StringIO("theorem s : True := trivial\n")):
            self.assertEqual(load_overlay_text(self.target, content_path="-"), "theorem s : True := trivial\n")

    def test_edits_from_wrapped_object_bare_list_and_stdin(self) -> None:
        wrapped = self.tmp / "wrapped.json"
        wrapped.write_text(
            json.dumps({"edits": [{"file": "Target.lean", "old": "sorry", "new": "trivial"}]}),
            encoding="utf-8",
        )
        self.assertEqual(
            load_overlay_text(self.target, edits_path=str(wrapped), root=self.tmp),
            "theorem t : True := trivial\n",
        )

        bare = self.tmp / "bare.json"
        bare.write_text(json.dumps([{"old": "sorry", "new": "True.intro"}]), encoding="utf-8")
        self.assertEqual(
            load_overlay_text(self.target, edits_path=str(bare), root=self.tmp),
            "theorem t : True := True.intro\n",
        )

        stdin_payload = json.dumps([{"old": "sorry", "new": "by trivial"}])
        with patch("sys.stdin", io.StringIO(stdin_payload)):
            self.assertEqual(
                load_overlay_text(self.target, edits_path="-", root=self.tmp),
                "theorem t : True := by trivial\n",
            )

    def test_error_cases(self) -> None:
        with self.assertRaisesRegex(ValueError, "cannot be used together"):
            load_overlay_text(self.target, content_path="a", edits_path="b")

        missing = self.tmp / "Missing.lean"
        edits = self.tmp / "e.json"
        edits.write_text("[]", encoding="utf-8")
        with self.assertRaises(FileNotFoundError):
            load_overlay_text(missing, edits_path=str(edits))

        bad_json = self.tmp / "bad.json"
        bad_json.write_text("{not json", encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "invalid JSON"):
            load_overlay_text(self.target, edits_path=str(bad_json))

        bad_shape = self.tmp / "shape.json"
        bad_shape.write_text('{"edits": "nope"}', encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "JSON array"):
            load_overlay_text(self.target, edits_path=str(bad_shape))

    def test_preserves_crlf_content_and_matches_crlf_edits(self) -> None:
        saved = "theorem t : True := by\r\n  sorry\r\n"
        self.target.write_bytes(saved.encode("utf-8"))
        edits = self.tmp / "edits.json"
        edits.write_text(json.dumps([{"old": "by\r\n  sorry", "new": "by\r\n  trivial"}]), encoding="utf-8")
        self.assertEqual(load_overlay_text(self.target, content_path=str(self.target)), saved)
        self.assertEqual(load_overlay_text(self.target, edits_path=str(edits)), saved.replace("sorry", "trivial"))


class TestExtractHeaderInfoWithText(unittest.TestCase):
    def test_parses_header_from_text_without_reading_disk(self) -> None:
        tmp = Path(tempfile.mkdtemp(prefix="leanboost-hdr-"))
        self.addCleanup(shutil.rmtree, tmp, True)
        ghost = tmp / "Pkg" / "Ghost.lean"  # intentionally does not exist on disk
        src = "module\npublic import Foo.Bar\nimport Baz\n\ntheorem x : True := trivial\n"
        info = extract_header_info(ghost, tmp, text=src)
        self.assertTrue(info["is_module"])
        self.assertEqual(info["imports"], ("Foo.Bar", "Baz"))
        self.assertTrue(info["has_explicit_imports"])
        self.assertEqual(info["rel_path"], "Pkg/Ghost.lean")
        self.assertEqual(info["module_name"], "Pkg.Ghost")
        self.assertEqual(info["header_src"], "module\npublic import Foo.Bar\nimport Baz\n")

        empty = extract_header_info(ghost, tmp, text="")
        self.assertEqual(empty["header_src"], "")
        self.assertEqual(empty["imports"], ("Init",))
        self.assertFalse(empty["has_explicit_imports"])


class TestOverlayCliValidation(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="leanboost-overlay-cli-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        (self.tmp / "lean-toolchain").write_text("leanprover/lean4:v4.0.0\n", encoding="utf-8")
        (self.tmp / ".lake").mkdir()
        self.file = self.tmp / "A.lean"
        self.file.write_text("theorem a : True := sorry\n", encoding="utf-8")
        self.file2 = self.tmp / "B.lean"
        self.file2.write_text("theorem b : True := trivial\n", encoding="utf-8")
        self.cand = self.tmp / "cand.lean"
        self.cand.write_text("theorem a : True := trivial\n", encoding="utf-8")
        self.edits = self.tmp / "edits.json"
        self.edits.write_text(json.dumps([{"old": "sorry", "new": "trivial"}]), encoding="utf-8")

    def _run_cli(self, argv: list[str]) -> tuple[int, str]:
        buf = io.StringIO()
        with redirect_stdout(buf), redirect_stderr(buf):
            try:
                rc = session_main(argv)
            except SystemExit as exc:
                rc = int(exc.code) if isinstance(exc.code, int) else 2
        return rc, buf.getvalue()

    def test_check_rejects_multiple_files_and_explicit_fix_with_overlay(self) -> None:
        rc, out = self._run_cli(
            ["check", str(self.file), str(self.file2), "--root", str(self.tmp), "--content", str(self.cand)]
        )
        self.assertEqual(rc, 2, out)
        self.assertIn("single target file", out)

        rc, out = self._run_cli(
            ["check", str(self.file), "--root", str(self.tmp), "--fix", "--edits", str(self.edits)]
        )
        self.assertEqual(rc, 2, out)
        self.assertIn("--fix cannot be used", out)

        rc, out = self._run_cli(
            ["check", str(self.tmp / "Missing.lean"), "--root", str(self.tmp), "--edits", str(self.edits)]
        )
        self.assertEqual(rc, 2, out)
        self.assertIn("no such file", out)

    def test_mutually_exclusive_content_and_edits_across_commands(self) -> None:
        cases = [
            ["check", str(self.file)],
            ["goals", str(self.file), "1"],
            ["try", str(self.file), "1", "trivial"],
            ["try-many", str(self.file), "1", "trivial"],
            ["profile", str(self.file)],
            ["fidelity", str(self.file)],
        ]
        for base in cases:
            with self.subTest(base[0]):
                rc, out = self._run_cli([*base, "--content", str(self.cand), "--edits", str(self.edits)])
                self.assertEqual(rc, 2, out)
                self.assertIn("not allowed with argument", out)

    def test_no_start_rejects_an_older_daemon_for_overlays(self) -> None:
        args = [str(self.file), "--root", str(self.tmp), "--session-dir", str(self.tmp), "--content", str(self.cand)]
        with (
            patch("leanboost.session._rpc", return_value={"ok": True, "build": "old"}) as rpc,
            patch("leanboost.check._rpc") as check_rpc,
            patch("leanboost.session.subprocess.Popen") as start,
        ):
            rc, out = self._run_cli(["check", *args, "--no-start"])
            self.assertEqual(rc, 3, out)
            self.assertIn("does not support dry-run overlays", out)

            with patch.dict(os.environ, {"LEANBOOST_SESSION_NO_START": "1"}):
                for cmd in ("check", "profile"):
                    rc, out = self._run_cli([cmd, *args])
                    self.assertEqual(rc, 3, out)
                    self.assertIn("does not support dry-run overlays", out)

            with self.assertRaisesRegex(ConnectionError, "does not support dry-run overlays"):
                session_rpc(self.tmp, {"op": "check", "file_path": str(self.file), "text": ""}, 5.0)
            self.assertEqual([call.args[1] for call in rpc.call_args_list], [{"op": "ping"}] * 4)
            check_rpc.assert_not_called()
            start.assert_not_called()

    def test_profile_and_fidelity_reject_save_paths_that_alias_the_target(self) -> None:
        ghost = self.tmp / "Ghost.lean"
        symlink = self.tmp / "symlink.json"
        symlink.symlink_to(self.file)
        hardlink = self.tmp / "hardlink.json"
        hardlink.hardlink_to(self.file)
        original = self.file.read_bytes()
        with patch("leanboost.session.ensure_daemon") as start:
            for cmd in ("profile", "fidelity"):
                for target, output in ((ghost, ghost), (self.file, self.file), (self.file, symlink), (self.file, hardlink)):
                    with self.subTest(cmd=cmd, output=output.name):
                        rc, out = self._run_cli([cmd, str(target), "--content", str(self.cand), "--save", str(output)])
                        self.assertEqual(rc, 2, out)
                        self.assertIn("--save must use a separate path", out)
            start.assert_not_called()
        self.assertFalse(ghost.exists())
        self.assertEqual(self.file.read_bytes(), original)

    def test_check_disables_env_fix_with_overlay_and_forwards_empty_text(self) -> None:
        seen: list[dict[str, Any]] = []
        empty = self.tmp / "empty.lean"
        empty.write_text("", encoding="utf-8")
        ghost = self.tmp / "Ghost.lean"

        def fake_rpc(_sock: Path, req: dict[str, Any], timeout: float = 0.0) -> dict[str, Any]:
            seen.append(req)
            return {"ok": True, "diagnostics": []}

        with (
            patch.dict(os.environ, {"LEANBOOST_CHECK_FIX": "1"}),
            patch("leanboost.check.ensure_daemon", return_value=self.tmp / "session.sock"),
            patch("leanboost.check._rpc", side_effect=fake_rpc),
            patch("leanboost.check.autofixed", side_effect=AssertionError("autofixed must not run on overlay")),
        ):
            rc, out = self._run_cli(["check", str(ghost), "--root", str(self.tmp), "--content", str(empty)])
        self.assertEqual(rc, 0, out)
        self.assertEqual(len(seen), 1)
        self.assertIn("text", seen[0])
        self.assertEqual(seen[0]["text"], "")
        self.assertFalse(ghost.exists())

    def test_all_commands_forward_overlay_text_in_rpc(self) -> None:
        ghost = self.tmp / "Ghost.lean"
        seen: list[dict[str, Any]] = []

        def fake_rpc(_sock: Path, req: dict[str, Any], timeout: float = 0.0) -> dict[str, Any]:
            seen.append(req)
            op = req["op"]
            if op == "goals":
                return {"ok": True, "goals_before": ["⊢ True"], "goals_after": []}
            if op == "try":
                return {"ok": True, "status": "proved", "goals_after": []}
            if op == "try_many":
                return {"ok": True, "status": "proved", "proved_tactic": "trivial", "results": []}
            if op == "profile":
                return {"ok": True, "commands": [], "total_elab_ms": 0.0, "total_heartbeats": 0}
            if op == "interface":
                return {"ok": True, "declarations": []}
            return {"ok": True, "diagnostics": []}

        with (
            patch("leanboost.session.ensure_daemon", return_value=self.tmp / "session.sock"),
            patch("leanboost.check.ensure_daemon", return_value=self.tmp / "session.sock"),
            patch("leanboost.session._rpc", side_effect=fake_rpc),
            patch("leanboost.check._rpc", side_effect=fake_rpc),
        ):
            for argv in (
                ["check", str(ghost), "--root", str(self.tmp), "--content", str(self.cand)],
                ["goals", str(ghost), "1", "--root", str(self.tmp), "--content", str(self.cand)],
                ["try", str(ghost), "1", "trivial", "--root", str(self.tmp), "--content", str(self.cand)],
                ["try-many", str(ghost), "1", "trivial", "--root", str(self.tmp), "--content", str(self.cand)],
                ["profile", str(ghost), "--root", str(self.tmp), "--content", str(self.cand)],
                ["fidelity", str(ghost), "--root", str(self.tmp), "--content", str(self.cand)],
                ["goals", str(self.file), "1", "--root", str(self.tmp), "--edits", str(self.edits)],
                ["try", str(self.file), "1", "trivial", "--root", str(self.tmp), "--edits", str(self.edits)],
                ["try-many", str(self.file), "1", "trivial", "--root", str(self.tmp), "--edits", str(self.edits)],
                ["profile", str(self.file), "--root", str(self.tmp), "--edits", str(self.edits)],
                ["fidelity", str(self.file), "--root", str(self.tmp), "--edits", str(self.edits)],
            ):
                rc, out = self._run_cli(argv)
                self.assertEqual(rc, 0, (argv, out))

        self.assertEqual(len(seen), 11)
        for req in seen:
            self.assertEqual(req.get("text"), "theorem a : True := trivial\n", req)


class TestRemoteWorkerOverlayText(unittest.TestCase):
    def test_remote_worker_sends_overlay_text_without_reading_disk(self) -> None:
        sent: list[tuple[str, dict[str, Any]]] = []

        class FakeTransport:
            def request_json(self, method: str, path: str, body: dict[str, Any], timeout: float = 0.0) -> tuple[int, dict[str, Any]]:
                sent.append((path, body))
                return 200, {"ok": True, "diagnostics": []}

        spec = WorkerSpec(
            sysroot=Path("/unused"),
            lean_path=(),
            header_src="",
            init_rel_path="Ghost.lean",
            module_name="Ghost",
            package_name="proj",
            lean_options={},
            project_dir=None,
            imports_sig="sig",
        )
        worker = RemoteWorker(
            spec,
            FakeTransport(),  # type: ignore[arg-type]
            toolchain="leanprover/lean4:v4.0.0",
            lake_manifest=None,
            cone=[],
        )
        payload = {"op": "check", "file_path": "/nonexistent/Ghost.lean", "rel_path": "Ghost.lean",
                   "text": "", "overlay": True}
        res = worker.execute(payload)
        self.assertTrue(res["ok"], res)
        self.assertEqual(len(sent), 1)
        path, body = sent[0]
        self.assertEqual(path, "/api/v1/session/execute-overlay")
        self.assertEqual(body["file_text"], "")
        self.assertIn("file_sha256", body)

        with patch.object(worker.transport, "request_json", return_value=(404, {"error": "not found"})) as rpc:
            rejected = worker.execute(payload)
        self.assertFalse(rejected["ok"], rejected)
        self.assertIn("does not support dry-run overlays", rejected["error"])
        rpc.assert_called_once()
        self.assertEqual(rpc.call_args.args[1], path)


@unittest.skipUnless(_has_lean(), "a Lean toolchain is required")
class TestOverlayWithLean(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.tmp = Path(tempfile.mkdtemp(prefix="leanboost-overlay-lean-"))
        cls.root = cls.tmp / "proj"
        (cls.root / ".lake").mkdir(parents=True)
        (cls.root / "lean-toolchain").write_text(
            f"leanprover/lean4:v{lean_version(find_lean_sysroot())}\n",
            encoding="utf-8",
        )
        cls.sessions = cls.tmp / "session"
        cls.sock = ensure_daemon(cls.sessions, cls.root)

    @classmethod
    def tearDownClass(cls) -> None:
        stop_daemon(cls.sessions)
        shutil.rmtree(cls.tmp, ignore_errors=True)

    def _cli(self, *argv: str, stdin_text: str | None = None) -> tuple[int, str]:
        buf = io.StringIO()
        cm = patch("sys.stdin", io.StringIO(stdin_text)) if stdin_text is not None else patch.dict(os.environ, {})
        with cm, redirect_stdout(buf), redirect_stderr(buf):
            rc = session_main([*argv, "--root", str(self.root), "--session-dir", str(self.sessions)])
        return rc, buf.getvalue()

    def test_check_content_and_edits_never_mutate_disk_or_mtime(self) -> None:
        f = self.root / "DiskUntouched.lean"
        broken = "theorem addZero (n : Nat) : n + 0 = n := by\n  exact nope\n"
        f.write_text(broken, encoding="utf-8")
        mtime_before = f.stat().st_mtime_ns

        # Fix via --content file
        cand = self.tmp / "fixed.lean"
        cand.write_text("theorem addZero (n : Nat) : n + 0 = n := Nat.add_zero n\n", encoding="utf-8")
        rc, out = self._cli("check", str(f), "--content", str(cand))
        self.assertEqual(rc, 0, out)
        self.assertEqual(f.read_text(encoding="utf-8"), broken)
        self.assertEqual(f.stat().st_mtime_ns, mtime_before)

        # Fix via --edits JSON file (wrapped format with relative "file")
        edits_file = self.tmp / "fix_edits.json"
        edits_file.write_text(
            json.dumps({"edits": [{"file": "DiskUntouched.lean", "old": "  exact nope", "new": "  simp"}]}),
            encoding="utf-8",
        )
        rc, out = self._cli("check", str(f), "--edits", str(edits_file))
        self.assertEqual(rc, 0, out)
        self.assertEqual(f.read_text(encoding="utf-8"), broken)
        self.assertEqual(f.stat().st_mtime_ns, mtime_before)

        # Broken candidate via --content - (stdin) reports error and leaves disk untouched
        rc, out = self._cli("check", str(f), "--content", "-", stdin_text="theorem bad : 1 = 2 := rfl\n")
        self.assertEqual(rc, 1, out)
        self.assertIn("DiskUntouched.lean:1:", out)
        self.assertEqual(f.read_text(encoding="utf-8"), broken)
        self.assertEqual(f.stat().st_mtime_ns, mtime_before)

        # Empty-string --content overrides the broken disk file instead of falling back to disk
        empty = self.tmp / "empty.lean"
        empty.write_text("", encoding="utf-8")
        rc, out = self._cli("check", str(f), "--content", str(empty))
        self.assertEqual(rc, 0, out)
        self.assertEqual(f.read_text(encoding="utf-8"), broken)
        self.assertEqual(f.stat().st_mtime_ns, mtime_before)

        # Bare edits array via --edits - (stdin)
        rc, out = self._cli(
            "check",
            str(f),
            "--edits",
            "-",
            stdin_text=json.dumps([{"old": "  exact nope", "new": "  exact Nat.add_zero n"}]),
        )
        self.assertEqual(rc, 0, out)
        self.assertEqual(f.read_text(encoding="utf-8"), broken)
        self.assertEqual(f.stat().st_mtime_ns, mtime_before)

    def test_check_content_on_nonexistent_target_file(self) -> None:
        ghost = self.root / "SpeculativeNew.lean"
        self.assertFalse(ghost.exists())
        cand = self.tmp / "spec.lean"
        cand.write_text("theorem spec (n : Nat) : n + 0 = n := Nat.add_zero n\n", encoding="utf-8")
        rc, out = self._cli("check", str(ghost), "--content", str(cand), "--no-start")
        self.assertEqual(rc, 0, out)
        self.assertFalse(ghost.exists())

    def test_goals_try_and_try_many_evaluate_overlay_without_touching_disk(self) -> None:
        f = self.root / "ProofTarget.lean"
        disk_src = "theorem comm (a b : Nat) : a + b = b + a := Nat.add_comm a b\n"
        f.write_text(disk_src, encoding="utf-8")
        mtime_before = f.stat().st_mtime_ns

        edits = self.tmp / "to_sorry.json"
        edits.write_text(
            json.dumps([{"old": ":= Nat.add_comm a b", "new": ":= by\n  sorry"}]),
            encoding="utf-8",
        )

        rc_g, out_g = self._cli("goals", str(f), "2", "--edits", str(edits), "--json")
        self.assertEqual(rc_g, 0, out_g)
        g = json.loads(out_g)
        self.assertTrue(g["ok"], g)
        self.assertTrue(any("a + b = b + a" in s for s in g["goals_before"]), g)

        rc_t, out_t = self._cli("try", str(f), "2", "exact Nat.add_comm a b", "--edits", str(edits), "--json")
        self.assertEqual(rc_t, 0, out_t)
        self.assertEqual(json.loads(out_t)["status"], "proved")

        rc_m, out_m = self._cli("try-many", str(f), "2", "rfl", "omega", "--edits", str(edits), "--json")
        self.assertEqual(rc_m, 0, out_m)
        tm = json.loads(out_m)
        self.assertEqual(tm["status"], "proved")
        self.assertEqual(tm["proved_tactic"], "omega")

        self.assertEqual(f.read_text(encoding="utf-8"), disk_src)
        self.assertEqual(f.stat().st_mtime_ns, mtime_before)

    def test_profile_and_fidelity_evaluate_overlay_without_touching_disk(self) -> None:
        f = self.root / "FidelityOverlay.lean"
        verbose = (
            "def f (n : Nat) : Nat := n + 1\n\n"
            "theorem addComm (a b : Nat) : a + b = b + a := by\n"
            "  have h1 : a + b = a + b := rfl\n"
            "  rw [h1]\n"
            "  exact Nat.add_comm a b\n"
        )
        f.write_text(verbose, encoding="utf-8")
        mtime_before = f.stat().st_mtime_ns

        base_iface = self.tmp / "base_iface.json"
        base_prof = self.tmp / "base_prof.json"
        self.assertEqual(self._cli("fidelity", str(f), "--save", str(base_iface))[0], 0)
        self.assertEqual(self._cli("profile", str(f), "--fresh", "--save", str(base_prof))[0], 0)

        simpler_edits = self.tmp / "simpler.json"
        simpler_edits.write_text(
            json.dumps(
                [
                    {
                        "old": "by\n  have h1 : a + b = a + b := rfl\n  rw [h1]\n  exact Nat.add_comm a b",
                        "new": "Nat.add_comm a b",
                    }
                ]
            ),
            encoding="utf-8",
        )
        rc_fid, out_fid = self._cli("fidelity", str(f), "--baseline", str(base_iface), "--edits", str(simpler_edits))
        self.assertEqual(rc_fid, 0, out_fid)
        self.assertIn("PASS", out_fid)

        rc_prof, out_prof = self._cli(
            "profile", str(f), "--fresh", "--baseline", str(base_prof), "--edits", str(simpler_edits), "--json"
        )
        self.assertEqual(rc_prof, 0, out_prof)
        prof_res = json.loads(out_prof)
        self.assertTrue(prof_res["diff"]["pareto_simpler"], prof_res["diff"])

        bad_cand = self.tmp / "bad_type.lean"
        bad_cand.write_text("def f (n : Nat) : Nat := n + 1\n\ntheorem addComm (a b : Nat) : a + b = a + b := rfl\n", encoding="utf-8")
        rc_bad, out_bad = self._cli("fidelity", str(f), "--baseline", str(base_iface), "--content", str(bad_cand))
        self.assertEqual(rc_bad, 1, out_bad)
        self.assertIn("FAIL", out_bad)

        self.assertEqual(f.read_text(encoding="utf-8"), verbose)
        self.assertEqual(f.stat().st_mtime_ns, mtime_before)

    def test_daemon_rejects_non_string_text_and_statement_key_uses_overlay(self) -> None:
        f = self.root / "KeyTarget.lean"
        f.write_text("theorem plain : True := trivial\n", encoding="utf-8")
        bad = _rpc(self.sock, {"op": "check", "file_path": str(f), "text": 123}, timeout=15.0)
        self.assertFalse(bad.get("ok"))
        self.assertIn("text must be a string", str(bad.get("error")))

        overlay = "def OnlyInOverlay : Nat := 7\n"
        key_res = _rpc(
            self.sock,
            {
                "op": "statement_key",
                "statement": "OnlyInOverlay = 7",
                "imports": ["Init"],
                "file_path": str(f),
                "text": overlay,
                "timeout": 60.0,
            },
            timeout=90.0,
        )
        self.assertTrue(key_res.get("ok"), key_res)
        self.assertTrue(key_res.get("norm_key"), key_res)

        req = {
            "op": "statement_key",
            "statement": "1 <@!> 2 = 3",
            "imports": ["Init"],
            "text": 'infixl:65 " <@!> " => Nat.add\n',
        }
        missing_path = session_rpc(self.sessions, req, timeout=90.0)
        self.assertFalse(missing_path.get("ok"), missing_path)
        self.assertIn("requires file_path", missing_path["error"])
        notation_res = session_rpc(self.sessions, dict(req, file_path=str(f)), timeout=90.0)
        self.assertTrue(notation_res.get("ok"), notation_res)
        self.assertTrue(notation_res.get("used_file_env"), notation_res)

    def test_overlay_changing_imports_builds_and_loads_overlay_import(self) -> None:
        proj = Path(tempfile.mkdtemp(prefix="leanboost-overlay-imports-"))
        self.addCleanup(shutil.rmtree, proj, True)
        (proj / "lean-toolchain").write_text(
            f"leanprover/lean4:v{lean_version(find_lean_sysroot())}\n",
            encoding="utf-8",
        )
        (proj / "lakefile.toml").write_text('name = "ovdemo"\n\n[[lean_lib]]\nname = "Dep"\n', encoding="utf-8")
        (proj / "Dep.lean").write_text("def depAnswer : Nat := 42\n", encoding="utf-8")
        main_file = proj / "Main.lean"
        disk_src = "theorem onDisk : True := trivial\n"
        main_file.write_text(disk_src, encoding="utf-8")
        mtime_before = main_file.stat().st_mtime_ns

        pool = FileSessionPool(root=proj, max_open=2, lean_options={})
        self.addCleanup(pool.close)

        # Warm disk file (imports Init only), then check an overlay that imports local Dep (not built yet!).
        self.assertTrue(pool.check(main_file)["ok"])
        overlay = "import Dep\n\ntheorem usesDep : depAnswer = 42 := rfl\n"
        res = pool.check(main_file, text=overlay)
        self.assertTrue(res["ok"], res)
        self.assertEqual(main_file.read_text(encoding="utf-8"), disk_src)
        self.assertEqual(main_file.stat().st_mtime_ns, mtime_before)

    def test_concurrent_overlay_checks_on_same_file_are_isolated(self) -> None:
        f = self.root / "Concurrent.lean"
        disk_src = "theorem base : True := trivial\n"
        f.write_text(disk_src, encoding="utf-8")
        mtime_before = f.stat().st_mtime_ns

        pool = FileSessionPool(root=self.root, max_open=2, replicas=2, lean_options={})
        self.addCleanup(pool.close)

        good_src = "theorem candGood (n : Nat) : n + 0 = n := Nat.add_zero n\n"
        bad_src = "theorem candBad : (1 : Nat) = 2 := rfl\n"
        barrier = threading.Barrier(2)
        results: dict[str, list[dict[str, Any]]] = {"good": [], "bad": []}

        def worker(label: str, src: str) -> None:
            barrier.wait()
            for _ in range(3):
                results[label].append(pool.check(f, text=src))

        t1 = threading.Thread(target=worker, args=("good", good_src))
        t2 = threading.Thread(target=worker, args=("bad", bad_src))
        t1.start()
        t2.start()
        t1.join(120)
        t2.join(120)

        self.assertEqual(len(results["good"]), 3)
        self.assertEqual(len(results["bad"]), 3)
        for r in results["good"]:
            self.assertTrue(r["ok"], r)
        for r in results["bad"]:
            self.assertFalse(r["ok"], r)
            self.assertTrue(any(d["severity"] == "error" for d in r.get("diagnostics") or []), r)
        self.assertEqual(f.read_text(encoding="utf-8"), disk_src)
        self.assertEqual(f.stat().st_mtime_ns, mtime_before)

    def test_overlay_reuses_warm_prefix_and_keeps_disk_version_cached(self) -> None:
        f = self.root / "WarmOverlay.lean"
        disk_src = (
            "theorem p1 : 1 + 1 = 2 := rfl\n\n"
            "theorem p2 (n : Nat) : n + 0 = n := Nat.add_zero n\n\n"
            "theorem p3 : True := trivial\n"
        )
        f.write_text(disk_src, encoding="utf-8")
        pool = FileSessionPool(root=self.root, max_open=2, lean_options={})
        self.addCleanup(pool.close)

        base = pool.check(f)
        self.assertTrue(base["ok"], base)
        cand = pool.check(f, text=disk_src.replace("theorem p3 : True := trivial", "theorem p3 : 2 + 2 = 4 := rfl"))
        self.assertTrue(cand["ok"], cand)
        self.assertGreaterEqual(cand.get("cached_cmds", 0), 2, cand)

        # An overlay identical to the saved file must retain its saved status.
        self.assertTrue(pool.check(f, text=disk_src)["ok"])
        for i in range(3):
            variant = pool.check(f, text=f"def candidateIndex := {i}\n" + disk_src)
            self.assertTrue(variant["ok"], variant)

        # Even with more distinct versions than cache slots, the disk check still hits its prefix.
        back = pool.check(f)
        self.assertTrue(back["ok"], back)
        self.assertEqual(back.get("added_cmds"), 0, back)

    def test_warm_crlf_edit_matches_plain_lean_diagnostics(self) -> None:
        target = self.root / "Crlf.lean"
        saved = "\r\n" * 24 + "theorem first : True := trivial\r\n" + "theorem last : True := trivial\r\n"
        target.write_bytes(saved.encode("utf-8"))
        edits = self.tmp / "crlf-edits.json"
        edits.write_text(json.dumps([{"old": "trivial\r\ntheorem last", "new": "invalid\r\ntheorem last"}]))
        candidate = self.root / "CrlfOracle.lean"
        candidate.write_bytes(saved.replace("trivial\r\ntheorem last", "invalid\r\ntheorem last").encode("utf-8"))

        rc, out = self._cli("check", str(target))
        self.assertEqual(rc, 0, out)
        rc, out = self._cli("check", str(target), "--edits", str(edits), "--json")
        oracle = subprocess.run([str(find_lean_sysroot() / "bin/lean"), "--json", str(candidate)],
                                cwd=self.root, capture_output=True, text=True, check=False)
        self.assertEqual(oracle.returncode, 1, oracle.stdout + oracle.stderr)
        self.assertEqual(rc, 1, out)
        expected = [d["data"] for d in map(json.loads, oracle.stdout.splitlines()) if d["severity"] == "error"]
        errors = [d["message"] for d in json.loads(out)["diagnostics"] if d["severity"] == "error"]
        self.assertEqual(errors, expected)
        self.assertEqual(target.read_bytes(), saved.encode("utf-8"))


if __name__ == "__main__":
    unittest.main()
