"""Tests for deferred-header socket workers, CAS `.olean` sync, Kimina routes, and `RemoteEngine`."""

from __future__ import annotations

import argparse
import contextlib
import hashlib
import http.server
import io
import json
import os
import shlex
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from collections.abc import Callable
from pathlib import Path
from types import SimpleNamespace
from typing import Any
from unittest.mock import patch

from leanboost.engine import WorkerSpec
from leanboost.firecracker_engine import (
    FirecrackerEngine,
    UnixHTTPConnection,
    UnixSocketEngine,
    _Builder,
    merge_diff_sparse,
)
from leanboost.remote_engine import RemoteEngine, RemoteTransport, _pack_cas_upload, collect_project_cone
from leanboost.remote_server import (
    CASStore,
    RemoteSessionHub,
    ThreadingUnixHTTPServer,
    _remote_daemon_build,
    make_handler,
)
from leanboost.session import BUILD_ID, FileSessionPool, machine_memory_kib
from leanboost.toolchain import compile_module, find_lean_sysroot, resolve_project_env


def _has_lean() -> bool:
    try:
        find_lean_sysroot()
        return True
    except RuntimeError:
        return False


class ScriptedWorker:
    """A worker that answers each request with `answer(payload)`."""

    spec, startup_s, native = None, 0.0, False

    def __init__(self, answer: Callable[[dict[str, Any]], dict[str, Any]]) -> None:
        self.answer, self.ready_info = answer, {"pid": 1}

    def execute(self, payload: dict[str, Any], *, timeout: float = 60.0) -> dict[str, Any]:
        return self.answer(payload)

    def alive(self) -> bool:
        return True

    def parent_dirty_kib(self) -> int:
        return 1024

    def close(self) -> None:
        pass


class ScriptedEngine:
    name, concurrent = "stub", False

    def __init__(self, answer: Callable[[dict[str, Any]], dict[str, Any]]) -> None:
        self.answer, self.started = answer, 0

    def start(self, spec: Any) -> ScriptedWorker:
        self.started += 1
        return ScriptedWorker(self.answer)


class TestCASAndSparseMerge(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-cas-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)

    def test_cas_upload_validates_digests_and_hardlinks_materialized_env(self) -> None:
        cas = CASStore(self.tmp / "state")
        f1 = self.tmp / "A.olean"
        f2 = self.tmp / "Sub_B.olean"
        f1.write_bytes(b"olean-alpha-" * 100)
        f2.write_bytes(b"olean-beta-" * 100)
        h1 = hashlib.sha256(f1.read_bytes()).hexdigest()
        h2 = hashlib.sha256(f2.read_bytes()).hexdigest()

        self.assertEqual(cas.missing([h1, h2]), [h1, h2])
        framed = _pack_cas_upload([(h1, f1), (h2, f2)])
        self.assertEqual(cas.ingest_framed(framed), 2)
        self.assertEqual(cas.missing([h1, h2]), [])

        env_files = [{"path": "Pkg/A.olean", "sha256": h1}, {"path": "Pkg/Sub/B.olean", "sha256": h2}]
        env_id, missing, lib_dir, bundle = cas.resolve_env_files(env_files, materialize_dir=True)
        self.assertTrue(env_id)
        self.assertEqual(missing, [])
        assert lib_dir is not None
        self.assertEqual((lib_dir / "Pkg/A.olean").read_bytes(), f1.read_bytes())
        self.assertEqual((lib_dir / "Pkg/Sub/B.olean").read_bytes(), f2.read_bytes())
        self.assertEqual(len(bundle), 2)

        with self.assertRaises(ValueError):
            cas.put_bytes("0" * 64, b"wrong")
        with self.assertRaises(ValueError):
            cas.resolve_env_files([{"path": "../escape.olean", "sha256": h1}], materialize_dir=True)

    @unittest.skipUnless(sys.platform.startswith("linux"), "Firecracker snapshots are merged on a Linux server")
    def test_merge_diff_sparse_copies_only_data_extents(self) -> None:
        base = self.tmp / "base.mem"
        diff = self.tmp / "diff.mem"
        page = 4096
        base.write_bytes(b"A" * page + b"B" * page + b"C" * page)
        with diff.open("wb") as fp:
            fp.truncate(3 * page)
            fp.seek(page)
            fp.write(b"X" * page)
        stats = merge_diff_sparse(base, diff)
        self.assertGreaterEqual(stats["extents"], 1)
        data = base.read_bytes()
        self.assertEqual(data[:page], b"A" * page)
        self.assertEqual(data[page : 2 * page], b"X" * page)
        self.assertEqual(data[2 * page :], b"C" * page)


class TestAncestorCgroupMemoryLimit(unittest.TestCase):
    def test_reads_memory_max_from_ancestor_user_slice(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            cg_root = Path(td)
            leaf = cg_root / "user.slice" / "user-1001.slice" / "session-5.scope"
            leaf.mkdir(parents=True)
            # Host root has "max", leaf has "max", middle `user-1001.slice` enforces 2 GiB
            (cg_root / "memory.max").write_text("max\n")
            (leaf / "memory.max").write_text("max\n")
            (cg_root / "user.slice" / "user-1001.slice" / "memory.max").write_text(str(2 * (1 << 30)) + "\n")

            with patch("leanboost.session._cgroup_dirs", return_value=[leaf, leaf.parent, leaf.parent.parent, cg_root]):
                self.assertEqual(machine_memory_kib(), 2 * 1024 * 1024)


class TestProjectConeCollection(unittest.TestCase):
    def test_walks_transitive_local_imports_and_skips_pinned_git_dependencies(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            proj = Path(td) / "proj"
            (proj / "Pkg").mkdir(parents=True)
            (proj / "lean-toolchain").write_text("leanprover/lean4:v4.37.0-rc1\n")
            (proj / "lake-manifest.json").write_text(
                json.dumps({
                    "version": "1.2.0",
                    "packagesDir": ".lake/packages",
                    "packages": [{"type": "git", "name": "mathlib", "rev": "abc123", "url": "https://example.invalid/m"}],
                })
            )
            # Pinned git dependency `.olean` should NOT be included in uploaded project cone
            mlib = proj / ".lake/packages/mathlib/.lake/build/lib/lean"
            mlib.mkdir(parents=True)
            (mlib / "Mathlib.olean").write_bytes(b"mathlib-olean")

            # Local package build outputs: Top -> Mid -> Leaf, plus Unrelated (not imported!)
            plib = proj / ".lake/build/lib/lean/Pkg"
            plib.mkdir(parents=True)
            (proj / "Pkg/Leaf.lean").write_text("import Mathlib\nimport Lean.Local\ndef leaf := 1\n")
            (proj / "Pkg/Mid.lean").write_text("import Pkg.Leaf\ndef mid := leaf\n")
            (proj / "Pkg/Unrelated.lean").write_text("def unrelated := 99\n")
            for name in ("Leaf", "Mid", "Unrelated"):
                (plib / f"{name}.olean").write_bytes(f"olean-{name}".encode())
                (plib / f"{name}.olean.private").write_bytes(f"priv-{name}".encode())
            namespaced = plib.parent / "Lean"
            namespaced.mkdir()
            (namespaced / "Local.olean").write_bytes(b"project-lean-extension")

            sysroot = Path(td) / "sysroot"
            (sysroot / "bin").mkdir(parents=True)
            syslib = sysroot / "lib/lean"
            syslib.mkdir(parents=True)
            (syslib / "Lean.olean").write_bytes(b"toolchain-lean")
            spec = WorkerSpec(
                sysroot=sysroot,
                lean_path=(str(proj / ".lake/build/lib/lean"), str(mlib), str(syslib)),
                header_src="import Mathlib\nimport Lean\nimport Pkg.Mid\n",
                init_rel_path="Pkg/Top.lean",
                module_name="Pkg.Top",
                package_name="Pkg",
                project_dir=proj,
            )
            tc, manifest, cone = collect_project_cone(spec)
            self.assertEqual(tc, "leanprover/lean4:v4.37.0-rc1")
            self.assertIsNotNone(manifest)
            rels = [rel for rel, _, _ in cone]
            self.assertEqual(
                rels,
                ["Lean/Local.olean", "Pkg/Leaf.olean", "Pkg/Leaf.olean.private", "Pkg/Mid.olean", "Pkg/Mid.olean.private"],
            )


class TestSSHBootstrapAndEngineSwitch(unittest.TestCase):
    def test_ssh_bootstrap_passes_script_as_arg_and_sends_tarball_on_stdin_when_needed(self) -> None:
        calls: list[tuple[list[str], str]] = []

        def fake_run(cmd: list[str], *, input: str = "", **kw: Any) -> Any:
            calls.append((cmd, input))
            if len(calls) == 1:
                return subprocess.CompletedProcess(cmd, 0, stdout=json.dumps({"ok": False, "need_pkg": True}) + "\n", stderr="")
            return subprocess.CompletedProcess(
                cmd, 0, stdout=json.dumps({"ok": True, "sock": "/tmp/remote/server.sock", "build": BUILD_ID}) + "\n", stderr=""
            )

        t = RemoteTransport("worker@example.invalid", remote_engine_mode="firecracker")
        with patch("leanboost.remote_engine.subprocess.run", side_effect=fake_run):
            sock = t._ensure_remote_deployed()
        self.assertEqual(sock, "/tmp/remote/server.sock")
        self.assertEqual(len(calls), 2)
        # First probe sends empty stdin; second sends base64 package tarball; both carry script via `-c`
        self.assertEqual(calls[0][1], "")
        self.assertTrue(len(calls[1][1]) > 100)
        self.assertIn("python3 -c", calls[0][0][-1])

    # Stands in for `ssh -L LOCAL:REMOTE HOST`: writes its pid, and with SERVE set answers /health on LOCAL.
    FAKE_SSH = """import http.server, os, socketserver, sys, time
    open(os.environ["PIDFILE"] + ".new", "w").write(str(os.getpid()))
    os.rename(os.environ["PIDFILE"] + ".new", os.environ["PIDFILE"])
    if not os.environ.get("SERVE"):
        time.sleep(60)
    class H(http.server.BaseHTTPRequestHandler):
        def address_string(self): return "client"
        def log_message(self, *a): pass
        def do_GET(self):
            self.send_response(200); self.send_header("Content-Length", "12"); self.end_headers()
            self.wfile.write(b'{"ok": true}')
    socketserver.UnixStreamServer(sys.argv[sys.argv.index("-L") + 1].split(":")[0], H).serve_forever()
    """.replace("\n    ", "\n")

    def _gone(self, pid: int, message: str) -> None:
        deadline = time.monotonic() + 5
        while (stat := subprocess.run(["ps", "-o", "stat=", "-p", str(pid)], capture_output=True, text=True,
                                      check=False).stdout.strip()) and not stat.startswith("Z"):
            self.assertLess(time.monotonic(), deadline, message)
            time.sleep(0.02)

    def test_the_tunnel_ends_with_a_client_that_is_killed(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fake, pidfile = Path(td) / "ssh.py", Path(td) / "pid"
            fake.write_text(self.FAKE_SSH)
            code = ("import sys\nfrom leanboost.remote_engine import RemoteTransport\n"
                    "t = RemoteTransport('worker@example.invalid', ssh_cmd=sys.argv[1])\n"
                    "t._ensure_remote_deployed = lambda: '/nowhere.sock'\nt.ensure_connected()\n"
                    "print('connected', flush=True)\nsys.stdin.read()\n")
            client = subprocess.Popen([sys.executable, "-c", code, shlex.join([sys.executable, str(fake)])],
                                      env={**os.environ, "PIDFILE": str(pidfile), "SERVE": "1"},
                                      stdin=subprocess.PIPE, stdout=subprocess.PIPE)
            try:
                self.assertEqual(client.stdout.readline(), b"connected\n")
                pid = int(pidfile.read_text())
            finally:
                client.kill()
                client.communicate()
            self._gone(pid, "the tunnel outlived its client")

    def test_closing_the_transport_ends_the_tunnel_and_its_guard(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fake, pidfile = Path(td) / "ssh.py", Path(td) / "pid"
            fake.write_text(self.FAKE_SSH)
            with patch.dict(os.environ, {"PIDFILE": str(pidfile), "SERVE": "1"}):
                t = RemoteTransport("worker@example.invalid", ssh_cmd=shlex.join([sys.executable, str(fake)]))
                with patch.object(t, "_ensure_remote_deployed", return_value="/nowhere.sock"):
                    t.ensure_connected()
                guard = t._tunnel_guard
                t.close()
            self.assertIsNotNone(guard.poll())
            self.assertIsNone(t._tunnel_guard)
            self._gone(int(pidfile.read_text()), "the tunnel outlived its transport")

    def test_remote_daemon_build_replaces_daemon_when_explicit_engine_differs(self) -> None:
        fake_health = {"ok": True, "build": BUILD_ID, "engine": "unix_socket"}
        with patch("leanboost.remote_server._remote_http", return_value=fake_health):
            self.assertEqual(_remote_daemon_build(Path("/tmp/x.sock"), "auto"), BUILD_ID)
            self.assertEqual(_remote_daemon_build(Path("/tmp/x.sock"), "unix_socket"), BUILD_ID)
            self.assertNotEqual(_remote_daemon_build(Path("/tmp/x.sock"), "firecracker"), BUILD_ID)

    def _serve(self, root: Path, token: str | None) -> Path:
        """A real remote server on a Unix socket, started with `token` (or none) in its environment."""
        env = {"LEANBOOST_REMOTE_TOKEN": token or "", "LEAN_SERVER_API_KEY": ""}
        hub = RemoteSessionHub(root / "state", engine=UnixSocketEngine(), max_open=1)
        self.addCleanup(hub.close)
        with patch.dict(os.environ, env):
            handler = make_handler(hub, [time.monotonic()], threading.Event())
        sock = root / "server.sock"
        srv = ThreadingUnixHTTPServer(str(sock), handler)
        threading.Thread(target=srv.serve_forever, daemon=True).start()
        self.addCleanup(srv.server_close)
        self.addCleanup(srv.shutdown)
        return sock

    def test_health_reports_whether_the_server_requires_a_token(self) -> None:
        from leanboost.remote_server import _remote_http

        with tempfile.TemporaryDirectory(prefix="leanboost-auth-") as td:
            open_sock = self._serve(Path(td) / "open", None)
            locked_sock = self._serve(Path(td) / "locked", "s3cret")
            # A client token proves nothing about the server: this one accepts it, and anybody else.
            with patch.dict(os.environ, {"LEANBOOST_REMOTE_TOKEN": "s3cret"}):
                self.assertIs(_remote_http(open_sock, "GET", "/health")["auth_required"], False)
                self.assertIs(_remote_http(locked_sock, "GET", "/health")["auth_required"], True)

    def test_a_daemon_that_refuses_the_token_is_not_replaced(self) -> None:
        from leanboost.remote_server import RemoteAuthError, ensure_remote_daemon
        from leanboost.remote_server import main as remote_server_main

        with tempfile.TemporaryDirectory(prefix="leanboost-auth-") as td:
            root = Path(td)
            sock = self._serve(root, "s3cret")
            for tok in ("wrong", ""):
                with (patch.dict(os.environ, {"LEANBOOST_REMOTE_TOKEN": tok, "LEAN_SERVER_API_KEY": ""}),
                      patch("leanboost.remote_server.subprocess.Popen") as popen):
                    with self.assertRaises(RemoteAuthError):
                        _remote_daemon_build(sock)
                    with self.assertRaises(RemoteAuthError) as ctx:
                        ensure_remote_daemon(root, sock_path=sock)
                    self.assertIn("LEANBOOST_REMOTE_TOKEN", str(ctx.exception))
                    # The daemon CLI says so in one line, without a traceback.
                    with patch("sys.stderr", new_callable=io.StringIO) as err:
                        self.assertEqual(remote_server_main(["ensure", "--state-dir", str(root),
                                                             "--sock", str(sock)]), 1)
                    self.assertTrue(err.getvalue().startswith("leanboost-remote: "), err.getvalue())
                    self.assertNotIn("Traceback", err.getvalue())
                    popen.assert_not_called()
                self.assertTrue(sock.is_socket(), "the live daemon's socket must stay")

    def test_requests_with_a_timeout_that_is_not_a_positive_finite_number_are_refused(self) -> None:
        with tempfile.TemporaryDirectory(prefix="leanboost-timeout-") as td:
            sock = self._serve(Path(td), None)

            def post(path: str, raw: str) -> tuple[int, dict[str, Any]]:
                conn = UnixHTTPConnection(sock, timeout=10.0)
                try:
                    conn.request("POST", path, body=raw.encode(), headers={"Content-Type": "application/json"})
                    resp = conn.getresponse()
                    return resp.status, json.loads(resp.read())
                finally:
                    conn.close()

            for bad in ("NaN", "Infinity", "-1", "1e9", '"soon"', "true", "[]"):
                for path, body in (("/api/check", '{"snippets": [], "timeout": %s}'),
                                   ("/verify", '{"codes": [], "timeout": %s}'),
                                   ("/api/v1/session/execute", '{"op": "check", "timeout": %s}')):
                    status, res = post(path, body % bad)
                    self.assertEqual(status, 400, (path, bad, res))
                    self.assertIn("timeout", res["error"], (path, bad))
            # An empty batch with a valid timeout (or Kimina's 0 for the default) is fine.
            for ok in ("30", "0", "null"):
                self.assertEqual(post("/api/check", '{"snippets": [], "timeout": %s}' % ok)[0], 200, ok)

    def test_tunnel_refuses_tcp_to_a_server_that_does_not_require_a_token(self) -> None:
        from leanboost.session import main as session_main

        def deployed(health: dict[str, Any]) -> Callable[[RemoteTransport], str]:
            def fake(transport: RemoteTransport) -> str:
                transport.remote_health = health
                return "/tmp/remote/server.sock"
            return fake

        argv = ["remote", "tunnel", "worker@example.invalid", "--port", "19876"]
        with patch.dict(os.environ, {"LEANBOOST_REMOTE_TOKEN": "s3cret"}):
            for health, rc in (({"ok": True, "auth_required": False}, 2), ({"ok": True}, 2),
                               ({"ok": True, "auth_required": True}, 0)):
                with (patch.object(RemoteTransport, "_ensure_remote_deployed", autospec=True,
                                   side_effect=deployed(health)),
                      patch("leanboost.remote_engine.subprocess.call", return_value=0) as call):
                    self.assertEqual(session_main(argv), rc, health)
                    self.assertEqual(call.called, rc == 0, health)
            # `--allow-unauthenticated` still opens it.
            with (patch.object(RemoteTransport, "_ensure_remote_deployed", autospec=True,
                               side_effect=deployed({"ok": True, "auth_required": False})),
                  patch("leanboost.remote_engine.subprocess.call", return_value=0) as call):
                self.assertEqual(session_main([*argv, "--allow-unauthenticated"]), 0)
                call.assert_called_once()


@unittest.skipUnless(_has_lean(), "a Lean toolchain is required")
class TestDeferredSocketAndRemoteWithLean(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.sysroot = find_lean_sysroot()

    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-remote-lean-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)

    def _build_helper_module(self, mod_name: str, src: str) -> Path:
        build_dir = self.tmp / "built"
        build_dir.mkdir(parents=True, exist_ok=True)
        src_path = self.tmp / f"{mod_name}.lean"
        src_path.write_text(src, encoding="utf-8")
        _, env = resolve_project_env(project_dir=None, sysroot=self.sysroot)
        env["LEAN_PATH"] = f"{build_dir}:{self.sysroot / 'lib/lean'}"
        compile_module(self.sysroot, src_path, build_dir, env)
        return build_dir / f"{mod_name}.olean"

    def test_a_checked_file_cannot_read_the_servers_token(self) -> None:
        """The workers inherited it from the server's environment, and its /proc entry showed it too."""
        from leanboost.remote_server import RemoteAuthError, ensure_remote_daemon, stop_remote_daemon

        code = ('#eval show IO Unit from do\n'
                '  IO.println s!"env {(← IO.getEnv "LEANBOOST_REMOTE_TOKEN").isSome} {(← IO.getEnv "LEAN_SERVER_API_KEY").isSome}"\n'
                '  let environ ← (IO.FS.readFile "/proc/PID/environ").toBaseIO\n'
                '  IO.println s!"proc {match environ with | .ok text => decide ((text.splitOn "s3cret").length > 1) | .error _ => false}"\n')
        for engine in ("local", "unix_socket"):
            with (self.subTest(engine=engine), tempfile.TemporaryDirectory(prefix="lb-tok-", dir="/tmp") as td,
                  patch.dict(os.environ, {"LEANBOOST_REMOTE_TOKEN": "s3cret", "LEAN_SERVER_API_KEY": "s3cret"})):
                root = Path(td)
                sock = ensure_remote_daemon(root / "state", engine_mode=engine, idle_seconds=60.0)
                try:
                    pid = (root / "state" / "remote.pid").read_text().strip()
                    (root / "p").mkdir()
                    f = root / "p" / "A.lean"
                    f.write_text(code.replace("PID", pid), encoding="utf-8")
                    pool = FileSessionPool(root=root / "p", engine=RemoteEngine(f"unix://{sock}"), lean_options={})
                    try:
                        res = pool.check(f)
                    finally:
                        pool.close()
                    self.assertEqual("".join(d["message"] for d in res["diagnostics"]).split("\n")[:2],
                                     ["env false false", "proc false"], res)
                    with patch.dict(os.environ, {"LEANBOOST_REMOTE_TOKEN": "wrong", "LEAN_SERVER_API_KEY": ""}):
                        with self.assertRaises(RemoteAuthError):  # still required
                            ensure_remote_daemon(root / "state", engine_mode=engine)
                finally:
                    self.assertTrue(stop_remote_daemon(root / "state"))

    def test_unix_socket_deferred_header_bundle_upload_and_child_timeout_survival(self) -> None:
        helper_olean = self._build_helper_module("RemoteHelper", "def magicFortyTwo : Nat := 42\n")
        engine = UnixSocketEngine()
        spec = WorkerSpec(
            sysroot=self.sysroot,
            lean_path=(),  # Not on host LEAN_PATH: worker can only find it via `upload_bundle`!
            header_src="import RemoteHelper\n",
            init_rel_path="Use.lean",
            module_name="Use",
            package_name="",
        )
        worker = engine.start(spec, bundle_files=[("RemoteHelper.olean", helper_olean)])
        self.addCleanup(worker.close)
        self.assertTrue(worker.ready_info.get("ready"))
        self.assertEqual(worker.ready_info.get("header_errors"), [])

        # 1. Check inline text using the uploaded `.olean`
        src1 = (
            "import RemoteHelper\n\n"
            "theorem t1 : magicFortyTwo = 42 := rfl\n\n"
            "theorem t2 (n : Nat) : n + 0 = n := by\n"
            "  sorry\n"
        )
        r1 = worker.execute({"op": "check", "rel_path": "Use.lean", "cache_key": "ws1:Use.lean", "text": src1})
        self.assertTrue(r1["ok"], r1)

        # 2. Goals & try on line 6
        g = worker.execute({"op": "goals", "rel_path": "Use.lean", "cache_key": "ws1:Use.lean", "text": src1, "line": 6})
        self.assertTrue(g["ok"], g)
        self.assertIn("n + 0 = n", g["goals_before"][0])

        tr = worker.execute({
            "op": "try",
            "rel_path": "Use.lean",
            "cache_key": "ws1:Use.lean",
            "text": src1,
            "line": 6,
            "tactic": "exact Nat.add_zero n",
        })
        self.assertEqual(tr["status"], "proved", tr)

        # 3. Runaway tactic times out inside `leanboost_waitpid_timeout` without killing the warm socket worker
        bad = worker.execute(
            {
                "op": "try",
                "rel_path": "Use.lean",
                "cache_key": "ws1:Use.lean",
                "text": src1,
                "line": 6,
                "tactic": "sleep 5000",
            },
            timeout=0.5,
        )
        self.assertFalse(bad["ok"])
        self.assertEqual(bad["status"], "timeout", bad)
        self.assertTrue(worker.alive())

        # 4. Warm checkpoints survive after the child timeout
        src2 = src1.replace("  sorry\n", "  exact Nat.add_zero n\n")
        r2 = worker.execute({"op": "check", "rel_path": "Use.lean", "cache_key": "ws1:Use.lean", "text": src2})
        self.assertTrue(r2["ok"], r2)
        self.assertGreaterEqual(r2.get("cached_cmds", 0), 1)

    def test_remote_server_cas_sync_worktree_sharing_and_kimina_endpoints(self) -> None:
        # Start a real `RemoteSessionHub` over a local Unix socket (`unix://...`) backed by `UnixSocketEngine`
        state_dir = self.tmp / "server_state"
        sock_path = self.tmp / "remote.sock"
        hub = RemoteSessionHub(state_dir, engine=UnixSocketEngine(), max_open=2)
        self.addCleanup(hub.close)
        stop_ev = threading.Event()
        srv = ThreadingUnixHTTPServer(str(sock_path), make_handler(hub, [0.0], stop_ev))
        t = threading.Thread(target=srv.serve_forever, daemon=True)
        t.start()
        self.addCleanup(srv.shutdown)
        self.addCleanup(srv.server_close)

        # Create two simulated local Lake checkouts (`wt1` and `wt2`) with a built project module `SharedBase.olean`
        helper_olean = self._build_helper_module("SharedBase", "def baseConst : Nat := 7\n")
        tc_txt = f"leanprover/lean4:v{(self.sysroot / 'bin/lean') and ''}"
        # Read actual toolchain version string so server resolves `self.sysroot`
        ver_out = subprocess.run([str(self.sysroot / "bin/lean"), "--version"], capture_output=True, text=True, check=True).stdout
        # Point default_project / LEAN_SYSROOT so server uses `self.sysroot`
        with patch.dict(os.environ, {"LEAN_SYSROOT": str(self.sysroot)}):
            pools: list[FileSessionPool] = []
            files: list[Path] = []
            for idx in (1, 2):
                wt = self.tmp / f"wt{idx}"
                lib_d = wt / ".lake/build/lib/lean"
                lib_d.mkdir(parents=True)
                (wt / "lean-toolchain").write_text(self.sysroot.name.replace("---", ":").replace("--", "/") + "\n")
                (wt / "SharedBase.lean").write_text("def baseConst : Nat := 7\n")
                shutil.copyfile(helper_olean, lib_d / "SharedBase.olean")
                f = wt / "Work.lean"
                f.write_text(
                    f"import SharedBase\n\n"
                    f"theorem wt_thm_{idx} : baseConst = 7 := rfl\n\n"
                    f"theorem goal_thm_{idx} (k : Nat) : 0 + k = k := by\n"
                    f"  sorry\n",
                    encoding="utf-8",
                )
                eng = RemoteEngine(target=f"unix://{sock_path}")
                self.addCleanup(eng.close)
                pool = FileSessionPool(root=wt, engine=eng)
                self.addCleanup(pool.close)
                pools.append(pool)
                files.append(f)

            # Both worktrees check, query goals, try tactics, profile, interface, and lookup against ONE shared remote worker!
            c1 = pools[0].check(files[0])
            c2 = pools[1].check(files[1])
            self.assertTrue(c1["ok"], c1)
            self.assertTrue(c2["ok"], c2)
            self.assertEqual(len(hub.health()["workers"]), 1, "both worktrees should share one warm remote worker")
            self.assertEqual(hub.health()["cas_objects"], 1, "SharedBase.olean uploaded once to CAS")

            # Follow-up `goals`, `try`, `profile`, `interface`, and `statement_key` reuse cached `file_sha256` on server
            g1 = pools[0].goals(files[0], 6)
            self.assertTrue(g1["ok"], g1)
            tr1 = pools[0].try_tactic(files[0], 6, "simp")
            self.assertEqual(tr1["status"], "proved", tr1)

            # Parallel try_many over remote engine: fast winner cancels slow `sleep 5000`
            t0 = time.monotonic()
            tm_race = pools[0].try_many(
                files[0],
                6,
                ["exact False", "sleep 5000", "simp"],
                timeout=3.0,
                stop_on_proved=True,
                max_parallel=4,
            )
            self.assertEqual(tm_race["status"], "proved", tm_race)
            self.assertEqual(tm_race["proved_tactic"], "simp")
            self.assertEqual(tm_race["proved_index"], 2)
            self.assertLess(time.monotonic() - t0, 3.0, "winning tactic should cancel slow sibling immediately")
            self.assertEqual(tm_race["results"][1]["status"], "cancelled")

            # Parallel try_many with stop_on_proved=False evaluates all and isolates per-tactic timeout
            tm_all = pools[0].try_many(
                files[0],
                6,
                ["exact False", "simp", "sleep 5000"],
                timeout=0.5,
                stop_on_proved=False,
                max_parallel=4,
            )
            self.assertEqual(tm_all["status"], "proved", tm_all)
            self.assertEqual(tm_all["results"][0]["status"], "error")
            self.assertEqual(tm_all["results"][1]["status"], "proved")
            self.assertEqual(tm_all["results"][2]["status"], "timeout")

            # Verify warm remote worker is still alive and serving after cancelled/timed-out sub-children
            c_after = pools[0].check(files[0])
            self.assertTrue(c_after["ok"], c_after)

            # Verify local FileSessionPool `try_many` end-to-end
            local_pool = FileSessionPool(root=files[0].parent)
            self.addCleanup(local_pool.close)
            loc_tm = local_pool.try_many(
                files[0],
                6,
                ["exact False", "simp"],
                timeout=5.0,
                stop_on_proved=True,
            )
            self.assertEqual(loc_tm["status"], "proved", loc_tm)
            self.assertEqual(loc_tm["proved_tactic"], "simp")

            prof1 = pools[0].profile(files[0])
            self.assertTrue(prof1["ok"], prof1)
            self.assertEqual(len(prof1["commands"]), 2)

            iface1 = pools[0].interface(files[0])
            self.assertTrue(iface1["ok"], iface1)
            decl_names = [d["name"] for d in iface1["declarations"]]
            self.assertIn("wt_thm_1", decl_names)

            skey = pools[0].statement_key("(k : Nat) : 0 + k = k", imports=("SharedBase",), file_path=files[0])
            self.assertTrue(skey["ok"], skey)
            self.assertEqual(len(skey["norm_key"]), 32)

            for value in range(3):
                candidate = f"import SharedBase\n\ndef candidateValue := baseConst + {value}\n"
                overlay = pools[0].check(files[0], text=candidate)
                self.assertTrue(overlay["ok"], overlay)
            saved = pools[0].check(files[0])
            self.assertTrue(saved["ok"], saved)
            self.assertEqual(saved["added_cmds"], 0, saved)

            crlf_target = files[0].with_name("Crlf.lean")
            crlf = "import SharedBase\r\n" + "\r\n" * 24 + (
                "theorem first : True := trivial\r\ntheorem last : True := trivial\r\n"
            )
            warm = pools[0].check(crlf_target, text=crlf)
            self.assertTrue(warm["ok"], warm)
            broken = pools[0].check(crlf_target, text=crlf.replace("trivial", "invalid", 1))
            self.assertFalse(broken["ok"], broken)
            self.assertTrue(any("invalid" in d["message"] for d in broken["diagnostics"]), broken)

            # Test Kimina `/api/check` & `/verify` endpoints over the exact same Unix socket!
            def http_post(path: str, body: dict[str, Any]) -> dict[str, Any]:
                conn = UnixHTTPConnection(sock_path, timeout=60.0)
                try:
                    conn.request(
                        "POST",
                        path,
                        body=json.dumps(body).encode("utf-8"),
                        headers={"Content-Type": "application/json"},
                    )
                    resp = conn.getresponse()
                    self.assertEqual(resp.status, 200)
                    return json.loads(resp.read().decode("utf-8"))
                finally:
                    conn.close()

            k_res = http_post(
                "/api/check",
                {
                    "snippets": [
                        {"id": "ok1", "code": "theorem k1 (a : Nat) : a = a := by\n  rfl\n"},
                        {"id": "sor1", "code": "theorem k2 (n : Nat) : n = n := by\n  sorry\n"},
                        {"id": "err1", "code": "theorem k3 : 1 = 2 := rfl\n"},
                    ],
                    "timeout": 30,
                    "infotree": "substantive",
                },
            )
            by_id = {r["id"]: r for r in k_res["results"]}
            self.assertIsNone(by_id["ok1"]["error"])
            self.assertEqual(by_id["ok1"]["response"]["sorries"], [])
            self.assertTrue(len(by_id["ok1"]["response"]["tactics"]) >= 1)

            self.assertEqual(len(by_id["sor1"]["response"]["sorries"]), 1)
            self.assertIn("n = n", by_id["sor1"]["response"]["sorries"][0]["goal"])

            err_msgs = [m for m in by_id["err1"]["response"]["messages"] if m["severity"] == "error"]
            self.assertTrue(len(err_msgs) >= 1)

            v_res = http_post("/verify", {"codes": [{"custom_id": "v1", "proof": "#check Nat\n"}]})
            self.assertEqual(v_res["results"][0]["custom_id"], "v1")
            self.assertIsNone(v_res["results"][0]["error"])


class TestRemoteHardening(unittest.TestCase):
    def test_missing_manifest_returns_503_and_pool_closes_engine(self) -> None:
        with tempfile.TemporaryDirectory(prefix="leanboost-hardening-") as td:
            root = Path(td)
            hub = RemoteSessionHub(root / "srv", engine=UnixSocketEngine())
            self.addCleanup(hub.close)

            fake_manifest = {
                "version": "1.3.0",
                "packagesDir": ".lake/packages",
                "packages": [
                    {
                        "type": "git",
                        "name": "mathlib",
                        "url": "https://example.invalid/mathlib4",
                        "rev": "deadbeef" * 5,
                        "inherited": False,
                    }
                ],
            }
            old_auto = os.environ.get("LEANBOOST_REMOTE_AUTO_MANIFEST")
            os.environ["LEANBOOST_REMOTE_AUTO_MANIFEST"] = "0"
            try:
                code, res = hub.execute_session(
                    {
                        "op": "check",
                        "toolchain": "",
                        "lake_manifest": fake_manifest,
                        "file_text": "import Mathlib\ntheorem t : True := trivial\n",
                        "rel_path": "T.lean",
                    }
                )
            finally:
                if old_auto is None:
                    os.environ.pop("LEANBOOST_REMOTE_AUTO_MANIFEST", None)
                else:
                    os.environ["LEANBOOST_REMOTE_AUTO_MANIFEST"] = old_auto

            self.assertEqual(code, 503, res)
            self.assertFalse(res["ok"])
            self.assertEqual(res["status"], "manifest_missing")
            self.assertNotIn("diagnostics", res)

            # Verify FileSessionPool.close() closes its engine and _unbuilt_imports catches remote guest paths
            closed: list[bool] = []

            class DummyEngine:
                name = "dummy"
                concurrent = False

                def start(self, spec: Any) -> Any:
                    raise AssertionError("not called")

                def close(self) -> None:
                    closed.append(True)

            proj = root / "proj"
            (proj / "Foo").mkdir(parents=True)
            (proj / "Foo" / "Bar.lean").write_text("def x := 1\n", encoding="utf-8")
            pool = FileSessionPool(root=proj, engine=DummyEngine())
            missing = pool._unbuilt_imports(
                {
                    "ok": False,
                    "header_errors": [
                        "object file '/mnt/project/lib/lean/Foo/Bar.olean' of module Foo.Bar does not exist"
                    ],
                },
                own=["Foo.Bar"],
            )
            self.assertEqual(missing, ["Foo.Bar"])
            pool.close()
            self.assertEqual(closed, [True])

    def test_snapshots_are_evicted_oldest_first_while_the_disk_is_low(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            engine = FirecrackerEngine(work_dir=Path(td) / "fc", max_ctx_snaps=4)
            for age, name in enumerate("abcde"):  # `a` is the newest
                d = engine.snaps_dir / f"ctx-{name}"
                d.mkdir()
                (d / "ready.json").write_text("{}")
                os.utime(d / "ready.json", (1000 - age, 1000 - age))

            def left() -> str:
                return "".join(sorted(p.name[-1] for p in engine.snaps_dir.glob("ctx-*")))

            def usage(_: Any) -> Any:  # each snapshot takes a quarter of the disk
                return SimpleNamespace(total=100, free=100 - 25 * len(left()))

            with patch("leanboost.firecracker_engine.shutil.disk_usage", return_value=SimpleNamespace(total=100, free=50)):
                self.assertEqual((engine.prune_context_snapshots(), left()), (1, "abcd"))
            with patch("leanboost.firecracker_engine.shutil.disk_usage", side_effect=usage):
                self.assertEqual((engine.prune_context_snapshots(keep=engine.snaps_dir / "ctx-d"), left()), (1, "abd"))
            with patch("leanboost.firecracker_engine.shutil.disk_usage", return_value=SimpleNamespace(total=100, free=0)):
                self.assertEqual((engine.prune_context_snapshots(keep=engine.snaps_dir / "ctx-d"), left()), (2, "d"))

    def test_a_file_list_is_kept_only_under_its_own_digest(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            hub = RemoteSessionHub(Path(td) / "state", engine=UnixSocketEngine())
            self.addCleanup(hub.close)
            files = [{"path": "Pkg/A.olean", "sha256": "0" * 64}]
            key = hashlib.sha256(json.dumps(files).encode("utf-8")).hexdigest()
            self.assertIsNone(hub._env_files({"env_key": key}))
            with self.assertRaises(ValueError):
                hub._env_files({"env_key": key, "env_files": []})
            self.assertIsNone(hub._env_files({"env_key": key}))
            self.assertEqual(hub._env_files({"env_key": key, "env_files": files}), files)
            self.assertEqual(hub._env_files({"env_key": key}), files)

    def test_shutdown_kills_a_vm_that_is_still_loading_imports(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            engine = FirecrackerEngine(work_dir=Path(td) / "fc")
            hub = RemoteSessionHub(Path(td) / "state", engine=engine)
            tmp = Path(td) / "vm"
            tmp.mkdir()
            builder = _Builder(tmp, tmp, False)
            builder.proc = subprocess.Popen(["sleep", "60"])
            self.addCleanup(builder.kill)
            engine._booting.add(builder)
            t0 = time.monotonic()
            hub.close()
            self.assertIsNotNone(builder.proc.wait(timeout=5))
            self.assertLess(time.monotonic() - t0, 5)

    def test_lazy_firecracker_worker_answers_from_builder_then_moves_to_clone(self) -> None:
        from leanboost import firecracker_engine as fe

        class FakeClient:
            def __init__(self, name: str) -> None:
                self.name = name

            def rpc(self, payload: dict[str, Any], *, timeout: float = 60.0) -> dict[str, Any]:
                return {"ok": True, "served_by": self.name}

            def close(self) -> None:
                pass

        class FakeBuilder:
            def __init__(self) -> None:
                self.client = FakeClient("builder")
                self.api_sock = Path("/nonexistent/api.sock")
                self.ready_info = {"ready": True}
                self.native = False
                self.timing = {"boot_ms": 1200.0}
                self.proc = None
                self.killed = False

            def alive(self) -> bool:
                return not self.killed

            def kill(self) -> None:
                self.killed = True

        class FakeClone:
            def __init__(self, **_: Any) -> None:
                self.closed = False

            def alive(self) -> bool:
                return not self.closed

            def execute(self, payload: dict[str, Any], *, timeout: float = 60.0) -> dict[str, Any]:
                return {"ok": True, "served_by": "clone"}

            def close(self) -> None:
                self.closed = True

        class FakeEngine:
            clones_dir = Path("/nonexistent")

            def __init__(self, *, fail: bool) -> None:
                self.fail = fail
                self.snapshots = 0
                self.errors: list[str] = []

            def firecracker_bin(self) -> Path:
                return Path("/nonexistent/firecracker")

            def _snapshot_lazy(self, builder: Any, ctx: Any) -> None:
                self.snapshots += 1
                if self.fail:
                    raise RuntimeError("no space left on device")

            def _record_snapshot_error(self, exc: BaseException) -> None:
                self.errors.append(str(exc))

        def wait_for(cond: Any) -> None:
            deadline = time.monotonic() + 5.0
            while not cond() and time.monotonic() < deadline:
                time.sleep(0.01)

        spec = WorkerSpec(
            sysroot=Path("/"), lean_path=(), header_src="import Mathlib\n", init_rel_path="X.lean", module_name="X", package_name=""
        )
        ctx = fe._Context("k", Path("/nonexistent/ctx-k"), Path("/nonexistent/pre"), None, False, [])
        with patch.object(fe, "FirecrackerWorker", FakeClone):
            # The builder answers the first request; the snapshot comes after it, then the clone takes over.
            eng = FakeEngine(fail=False)
            b = FakeBuilder()
            w = fe.LazyFirecrackerWorker(engine=eng, spec=spec, builder=b, ctx=ctx)  # type: ignore[arg-type]
            self.assertEqual(w.startup_s, 1.2)
            self.assertEqual(eng.snapshots, 0)
            self.assertEqual(w.execute({"op": "check"})["served_by"], "builder")
            wait_for(lambda: b.killed)
            self.assertEqual(w.execute({"op": "check"})["served_by"], "clone")
            self.assertTrue(b.killed)
            self.assertEqual(eng.snapshots, 1)
            w.close()
            self.assertFalse(w.alive())

            # A candidate runs on the clone even when a disk check already scheduled the snapshot.
            overlay = {"op": "check", "text": "theorem candidate : True := trivial", "overlay": True}
            for disk_request_first in (False, True):
                with self.subTest(disk_request_first=disk_request_first):
                    eng = FakeEngine(fail=False)
                    b = FakeBuilder()
                    w = fe.LazyFirecrackerWorker(engine=eng, spec=spec, builder=b, ctx=ctx)  # type: ignore[arg-type]
                    if disk_request_first:
                        with patch.object(fe.threading, "Thread") as background:
                            self.assertEqual(w.execute({"op": "check"})["served_by"], "builder")
                            background.return_value.start.assert_called_once()
                    self.assertEqual(eng.snapshots, 0)
                    self.assertEqual(w.execute(overlay)["served_by"], "clone")
                    self.assertEqual(eng.snapshots, 1)
                    w.close()

            # If a cold snapshot fails, the builder can check the candidate without later snapshotting it.
            eng = FakeEngine(fail=True)
            b = FakeBuilder()
            w = fe.LazyFirecrackerWorker(engine=eng, spec=spec, builder=b, ctx=ctx)  # type: ignore[arg-type]
            with patch.object(fe, "fc_api"):
                self.assertEqual(w.execute(overlay)["served_by"], "builder")
                self.assertFalse(w.may_snapshot())
                w.snapshot_now()
            self.assertEqual(eng.snapshots, 1)
            w.close()

            # A failed snapshot resumes the builder, which keeps answering; it is not retried.
            eng = FakeEngine(fail=True)
            b = FakeBuilder()
            w = fe.LazyFirecrackerWorker(engine=eng, spec=spec, builder=b, ctx=ctx)  # type: ignore[arg-type]
            with patch.object(fe, "fc_api") as fc_api:
                w.execute({"op": "check"})
                wait_for(lambda: bool(eng.errors))
                self.assertEqual(w.execute({"op": "check"})["served_by"], "builder")
                fc_api.assert_called_once_with(b.api_sock, "PATCH", "/vm", {"state": "Resumed"})
            self.assertEqual(w.execute({"op": "check"})["served_by"], "builder")
            self.assertEqual(eng.snapshots, 1)
            self.assertEqual(eng.errors, ["no space left on device"])
            self.assertTrue(w.alive())
            w.close()
            self.assertTrue(b.killed)

            # close() during the snapshot (eviction, shutdown) kills the builder: not a snapshot error.
            eng = FakeEngine(fail=True)
            b = FakeBuilder()
            w = fe.LazyFirecrackerWorker(engine=eng, spec=spec, builder=b, ctx=ctx)  # type: ignore[arg-type]
            eng._snapshot_lazy = lambda builder, ctx: (w.close(), eng.__class__._snapshot_lazy(eng, builder, ctx))  # type: ignore[method-assign]
            with patch.object(fe, "fc_api") as fc_api:
                w.execute({"op": "check"})
                wait_for(lambda: eng.snapshots == 1)
                with w._lock:  # the snapshot thread has finished
                    pass
                fc_api.assert_not_called()
            self.assertEqual(eng.errors, [])
            self.assertFalse(w.alive())

    @contextlib.contextmanager
    def fake_firecracker(self, *, requests_wait: threading.Event | None = None, snapshot_error: str = "", boot_s: float = 0.0):
        """A `FirecrackerEngine` whose VMs are fakes: yields it, a spec, the builders it booted and the snapshots
        it tried. Builder requests wait for `requests_wait`; snapshots fail with `snapshot_error`."""
        from leanboost import firecracker_engine as fe

        class Client:
            def rpc(self, payload: dict[str, Any], *, timeout: float = 60.0) -> dict[str, Any]:
                if requests_wait is not None:
                    requests_wait.wait(5)
                return {"ok": True, "served_by": "builder"}

        class Builder:
            def __init__(self) -> None:
                self.client, self.api_sock, self.proc = Client(), Path("/nonexistent/api.sock"), None
                self.ready_info, self.native, self.timing = {"ready": True}, False, {"boot_ms": 900.0}
                self.killed = False

            def alive(self) -> bool:
                return not self.killed

            def kill(self) -> None:
                self.killed = True

        class Clone:
            def __init__(self, **_: Any) -> None:
                self.closed = False

            def alive(self) -> bool:
                return not self.closed

            def execute(self, payload: dict[str, Any], *, timeout: float = 60.0) -> dict[str, Any]:
                return {"ok": True, "served_by": "clone"}

            def close(self) -> None:
                self.closed = True

        boots: list[Builder] = []
        tried: list[Path] = []

        def boot(spec: WorkerSpec, ctx: Any) -> Builder:
            time.sleep(boot_s)
            boots.append(Builder())
            return boots[-1]

        def snapshot(b: Builder, ctx_dir: Path) -> None:
            tried.append(ctx_dir)
            if snapshot_error:
                raise RuntimeError(snapshot_error)
            ctx_dir.mkdir(parents=True)
            (ctx_dir / "ready.json").write_text(json.dumps({"ready_info": b.ready_info}))
            (ctx_dir / "mem").write_bytes(b"")
            (ctx_dir / "vmstate").write_bytes(b"")

        spec = WorkerSpec(
            sysroot=Path("/"), lean_path=(), header_src="import Mathlib\n", init_rel_path="X.lean", module_name="X", package_name=""
        )
        with tempfile.TemporaryDirectory() as td:
            eng = fe.FirecrackerEngine(work_dir=Path(td))
            ctx = fe._Context("k", Path(td) / "snaps" / "ctx-k", Path(td) / "pre", None, False, [])
            with (
                patch.object(eng, "_resolve_context", return_value=ctx),
                patch.object(eng, "_boot_builder", side_effect=boot),
                patch.object(eng, "_snapshot_builder", side_effect=snapshot),
                patch.object(eng, "firecracker_bin", return_value=Path("/nonexistent/firecracker")),
                patch.object(fe, "FirecrackerWorker", Clone),
                patch.object(fe, "fc_api"),
            ):
                yield eng, spec, boots, tried

    def test_a_second_firecracker_start_clones_the_first_builder_instead_of_booting_another(self) -> None:
        from leanboost import firecracker_engine as fe

        first_request = threading.Event()
        with self.fake_firecracker(requests_wait=first_request) as (eng, spec, boots, _):
            lazy = eng.start(spec)
            self.assertIsInstance(lazy, fe.LazyFirecrackerWorker)
            answer: list[dict[str, Any]] = []
            running = threading.Thread(target=lambda: answer.append(lazy.execute({"op": "check"})))
            running.start()
            more: list[Any] = []
            starting = [threading.Thread(target=lambda: more.append(eng.start(spec))) for _ in range(2)]
            for t in starting:
                t.start()
            time.sleep(0.3)
            self.assertEqual(more, [])  # the snapshot waits for the builder's request to end
            first_request.set()
            running.join(5)
            for t in starting:
                t.join(5)
            self.assertEqual(answer, [{"ok": True, "served_by": "builder"}])
            self.assertTrue(all(isinstance(w, fe.FirecrackerWorker) for w in more) and len(more) == 2)
            self.assertEqual(len(boots), 1)
            self.assertTrue(boots[0].killed)
            self.assertEqual(lazy.execute({"op": "check"})["served_by"], "clone")

    def test_firecracker_starts_racing_for_a_new_context_boot_one_builder(self) -> None:
        from leanboost import firecracker_engine as fe

        class YieldingLock:
            """A lock whose holder pauses after it lets go, so that the other start runs in between."""

            def __init__(self) -> None:
                self._lock = threading.Lock()

            def __enter__(self) -> None:
                self._lock.acquire()

            def __exit__(self, *exc: object) -> None:
                self._lock.release()
                time.sleep(0.05)

        ctx_lock = YieldingLock()
        with self.fake_firecracker(boot_s=0.3) as (eng, spec, boots, _), patch.object(eng, "_ctx_lock", return_value=ctx_lock):
            together = threading.Barrier(2, timeout=5.0)
            started: list[Any] = []

            def start() -> None:
                together.wait()
                started.append(eng.start(spec))

            threads = [threading.Thread(target=start) for _ in range(2)]
            for t in threads:
                t.start()
            for t in threads:
                t.join(5)
            self.assertEqual(len(boots), 1)
            self.assertEqual(sorted(isinstance(w, fe.LazyFirecrackerWorker) for w in started), [False, True])

    def test_a_firecracker_builder_tries_its_snapshot_once(self) -> None:
        from leanboost import firecracker_engine as fe

        with self.fake_firecracker(snapshot_error="no space left on device") as (eng, spec, boots, tried):
            first = eng.start(spec)
            second = eng.start(spec)  # the first builder's snapshot fails, so this one boots its own
            self.assertEqual((len(boots), len(tried)), (2, 1))
            self.assertIsInstance(second, fe.LazyFirecrackerWorker)
            first.snapshot_now()
            self.assertEqual(first.execute({"op": "check"})["served_by"], "builder")
            time.sleep(0.2)
            self.assertEqual(len(tried), 1)

    def test_socket_client_never_reads_the_reply_of_a_timed_out_request(self) -> None:
        import socket
        import struct

        from leanboost.firecracker_engine import SocketSessionClient, _recv_exact

        with tempfile.TemporaryDirectory(prefix="leanboost-stale-") as td:
            sp = Path(td) / "w.sock"
            srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
            srv.bind(str(sp))
            srv.listen(4)

            def handle(c: socket.socket) -> None:
                with c:
                    while True:
                        try:
                            (n,) = struct.unpack("!I", _recv_exact(c, 4))
                            req = json.loads(_recv_exact(c, n))
                        except Exception:  # noqa: BLE001
                            return
                        time.sleep(0.4 if req["id"] == "A" else 0.0)
                        raw = json.dumps({"reply_to": req["id"]}).encode()
                        with contextlib.suppress(OSError):
                            c.sendall(struct.pack("!I", len(raw)) + raw)

            def serve() -> None:
                while True:
                    try:
                        c, _ = srv.accept()
                    except OSError:
                        return
                    threading.Thread(target=handle, args=(c,), daemon=True).start()

            threading.Thread(target=serve, daemon=True).start()
            client = SocketSessionClient(sp)
            try:
                with self.assertRaises(TimeoutError):
                    client.rpc({"id": "A"}, timeout=0.1)
                time.sleep(0.5)  # A's late reply has reached the old connection
                self.assertEqual(client.rpc({"id": "B"}, timeout=2.0), {"reply_to": "B"})
            finally:
                client.close()
                srv.close()

    @unittest.skipUnless(sys.platform.startswith("linux"), "the stop script runs on the Linux remote server")
    def test_remote_stop_script_signals_only_the_server(self) -> None:
        import sys

        from leanboost.remote_engine import REMOTE_STOP_SCRIPT

        with tempfile.TemporaryDirectory(prefix="leanboost-stop-") as td:
            env = dict(os.environ, LEANBOOST_REMOTE_DIR=td)
            other = subprocess.Popen(["sleep", "30"])
            server = subprocess.Popen(
                [sys.executable, "-c", "import time; time.sleep(30)", "-m", "leanboost.remote_server", "serve"]
            )
            try:
                # A stale remote.pid naming an unrelated process (after a crash or reboot) must not be signalled.
                for proc, survives in ((other, True), (server, False)):
                    Path(td, "remote.pid").write_text(f"{proc.pid}\n", encoding="utf-8")
                    out = subprocess.run(
                        [sys.executable, "-"], input=REMOTE_STOP_SCRIPT, text=True, capture_output=True, env=env, timeout=30
                    )
                    self.assertIn('"stopped": true', out.stdout)
                    with contextlib.suppress(subprocess.TimeoutExpired):
                        proc.wait(timeout=2.0)
                    self.assertEqual(proc.poll() is None, survives)
            finally:
                for proc in (other, server):
                    proc.kill()
                    proc.wait()

    def test_firecracker_context_snapshot_lru_prunes_oldest_and_keeps_preimport(self) -> None:
        from leanboost.firecracker_engine import FirecrackerEngine

        with tempfile.TemporaryDirectory(prefix="leanboost-fc-lru-") as td:
            eng = FirecrackerEngine(work_dir=Path(td), max_ctx_snaps=2)
            pre = eng.snaps_dir / "preimport-base"
            pre.mkdir()
            (pre / "meta.json").write_text("{}", encoding="utf-8")

            snaps = []
            for idx, name in enumerate(("ctx-oldest", "ctx-middle", "ctx-newest")):
                d = eng.snaps_dir / name
                d.mkdir()
                rf = d / "ready.json"
                rf.write_text("{}", encoding="utf-8")
                ts = 1_700_000_000 + idx * 100
                os.utime(rf, (ts, ts))
                snaps.append(d)

            # Touch ctx-oldest so it becomes most recently used -> ctx-middle should be evicted
            os.utime(snaps[0] / "ready.json", (1_700_000_999, 1_700_000_999))
            # Test the count limit in isolation. Low disk space triggers additional evictions.
            with patch("leanboost.firecracker_engine.shutil.disk_usage", return_value=SimpleNamespace(total=100, free=50)):
                removed = eng.prune_context_snapshots(keep=snaps[2])
            self.assertEqual(removed, 1)
            self.assertTrue(pre.is_dir(), "preimport snapshot must never be pruned")
            self.assertTrue(snaps[0].is_dir(), "recently touched ctx-oldest must be kept")
            self.assertFalse(snaps[1].is_dir(), "least recently used ctx-middle must be pruned")
            self.assertTrue(snaps[2].is_dir(), "kept ctx-newest must remain")
            self.assertEqual(eng.context_snapshot_count(), 2)

    def test_ensure_daemon_respects_no_start_and_never_downgrades_remote_daemon(self) -> None:
        import socket

        from leanboost.session import daemon_socket, ensure_daemon

        with tempfile.TemporaryDirectory(prefix="leanboost-guard-") as td:
            sdir = Path(td)
            sock_path = daemon_socket(sdir)

            # 1. LEANBOOST_SESSION_NO_START=1 refuses to spawn when nothing is running
            old_no_start = os.environ.get("LEANBOOST_SESSION_NO_START")
            os.environ["LEANBOOST_SESSION_NO_START"] = "1"
            try:
                with self.assertRaises(ConnectionError):
                    ensure_daemon(sdir, None)
            finally:
                if old_no_start is None:
                    os.environ.pop("LEANBOOST_SESSION_NO_START", None)
                else:
                    os.environ["LEANBOOST_SESSION_NO_START"] = old_no_start

            # 2. _can_reuse_daemon respects no_start, BUILD_ID, and explicit LEANBOOST_ENGINE
            from leanboost.session import BUILD_ID, _can_reuse_daemon

            with patch.dict(os.environ, {}, clear=False):
                os.environ.pop("LEANBOOST_ENGINE", None)
                self.assertTrue(_can_reuse_daemon({"ok": True, "build": "stale-build", "engine": "remote"}, no_start=True))
                self.assertFalse(_can_reuse_daemon({"ok": True, "build": "stale-build", "engine": "remote"}, no_start=False))
                self.assertTrue(_can_reuse_daemon({"ok": True, "build": BUILD_ID, "engine": "remote"}, no_start=False))

            with patch.dict(os.environ, {"LEANBOOST_ENGINE": "remote"}):
                self.assertFalse(_can_reuse_daemon({"ok": True, "build": BUILD_ID, "engine": "local"}, no_start=False))
                self.assertTrue(_can_reuse_daemon({"ok": True, "build": BUILD_ID, "engine": "remote"}, no_start=False))
                self.assertTrue(_can_reuse_daemon({"ok": True, "build": "stale-build", "engine": "local"}, no_start=True))

            # 3. With LEANBOOST_SESSION_NO_START=1, a live stub daemon (even with stale build) is reused
            stop = threading.Event()
            srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
            srv.bind(str(sock_path))
            srv.listen(4)
            srv.settimeout(0.2)
            self.addCleanup(srv.close)

            def serve() -> None:
                while not stop.is_set():
                    try:
                        conn, _ = srv.accept()
                    except socket.timeout:
                        continue
                    except OSError:
                        break
                    with conn:
                        conn.recv(4096)
                        conn.sendall(b'{"ok": true, "build": "stale-build", "engine": "remote"}\n')

            t = threading.Thread(target=serve, daemon=True)
            t.start()
            self.addCleanup(lambda: (stop.set(), t.join(timeout=2.0)))

            with patch.dict(os.environ, {"LEANBOOST_SESSION_NO_START": "1"}):
                self.assertEqual(ensure_daemon(sdir, None), sock_path)

    def test_cas_prune_image_gc_and_remote_stats_formatting(self) -> None:
        from leanboost.firecracker_engine import FirecrackerEngine
        from leanboost.remote_engine import format_remote_stats
        from leanboost.remote_server import RemoteMetrics

        with tempfile.TemporaryDirectory(prefix="leanboost-gc-stats-") as td:
            root = Path(td)

            # 1. CASStore LRU pruning of blobs + materialized envs + hit-rate stats
            cas = CASStore(root / "cas_root", max_bytes=2000, max_envs=2)
            digests = []
            for idx in range(4):
                blob = bytes([idx + 1]) * 700
                sha = hashlib.sha256(blob).hexdigest()
                p = cas.put_bytes(sha, blob)
                ts = 1_700_000_000 + idx * 100
                os.utime(p, (ts, ts))
                digests.append(sha)
            # Hit check: 2 hits (0, 1 -> touched as recently used), 1 miss -> 66.7% hit rate
            fake_miss = "0" * 64
            self.assertEqual(cas.missing([digests[0], digests[1], fake_miss]), [fake_miss])
            ev = cas.prune()
            self.assertEqual(ev["blobs"], 2)
            # Recently hit blobs (0, 1) stay; unhit older blobs (2, 3) are evicted
            self.assertTrue(cas.has(digests[0]))
            self.assertTrue(cas.has(digests[1]))
            self.assertFalse(cas.has(digests[2]))
            self.assertFalse(cas.has(digests[3]))
            for idx in range(3):
                e = cas.envs_dir / f"env{idx}"
                e.mkdir()
                m = e / ".ready"
                m.write_text("ok\n", encoding="utf-8")
                ts = 1_700_000_000 + idx * 100
                os.utime(m, (ts, ts))
            ev2 = cas.prune(max_bytes=0, max_envs=2)
            self.assertEqual(ev2["envs"], 1)
            self.assertFalse((cas.envs_dir / "env0").exists())
            self.assertTrue((cas.envs_dir / "env2").exists())
            cstats = cas.stats()
            self.assertAlmostEqual(cstats["hit_rate"], 2 / 3, places=3)
            self.assertEqual(cstats["evicted_envs"], 1)

            # 2. FirecrackerEngine image & preimport GC protects referenced images
            eng = FirecrackerEngine(work_dir=root / "fc", max_images=1)
            r_old = eng.images_dir / "rootfs-old.ext4"
            r_ref = eng.images_dir / "rootfs-ref.ext4"
            r_new = eng.images_dir / "rootfs-new.ext4"
            for idx, p in enumerate((r_old, r_ref, r_new)):
                p.write_bytes(b"img")
                os.utime(p, (1_700_000_000 + idx * 100, 1_700_000_000 + idx * 100))
            pre_old = eng.snaps_dir / "preimport-old"
            pre_new = eng.snaps_dir / "preimport-new"
            pre_old.mkdir()
            pre_new.mkdir()
            (pre_old / "meta.json").write_text(json.dumps({"rootfs": str(r_old)}), encoding="utf-8")
            (pre_new / "meta.json").write_text(json.dumps({"rootfs": str(r_ref)}), encoding="utf-8")
            os.utime(pre_old / "meta.json", (1_700_000_100, 1_700_000_100))
            os.utime(pre_new / "meta.json", (1_700_000_900, 1_700_000_900))
            res = eng.prune_images(keep_rootfs=r_new)
            self.assertEqual(res["preimports"], 1)
            self.assertEqual(res["rootfs"], 1)
            self.assertFalse(pre_old.exists())
            self.assertTrue(pre_new.exists())
            self.assertFalse(r_old.exists())
            self.assertTrue(r_ref.exists(), "rootfs referenced by surviving preimport must stay")
            self.assertTrue(r_new.exists(), "explicitly kept rootfs must stay")

            # 3. RemoteMetrics + format_remote_stats rendering
            m = RemoteMetrics()
            for ms in (120.0, 240.0, 360.0):
                m.record("check", cold=False, wall_ms=ms, ok=True)
            m.record("check", cold=True, wall_ms=8500.0, ok=True)
            snap = m.snapshot()
            self.assertEqual(snap["ops"]["check.warm"]["count"], 3)
            self.assertEqual(snap["ops"]["check.warm"]["p50_ms"], 240.0)
            rendered = format_remote_stats(
                {
                    "ok": True,
                    "engine": "firecracker",
                    "build": "abcd1234",
                    "pid": 42,
                    "max_open": 6,
                    "inflight": 0,
                    "max_inflight": 4,
                    "memory_budget_mib": 10649,
                    "workers": [],
                    "stats": {
                        **snap,
                        "cas": cstats,
                        "host": {"cgroup_anon_mib": 512.0, "cgroup_oom_kills": 0, "disk_free_gib": 60.0, "disk_total_gib": 100.0},
                        "snapshots": eng.snapshot_stats(),
                    },
                },
                "worker@example.invalid",
            )
            self.assertIn("check.warm", rendered)
            self.assertIn("oom_kills=0", rendered)
            self.assertIn("hit_rate=66.7%", rendered)


class TestReviewRegressions(unittest.TestCase):
    """Targeted regression tests for every issue identified in the v0.3.0 review."""

    def test_http_security_limits_csrf_and_kimina_empty_validation(self) -> None:
        import struct
        import zlib
        import leanboost.remote_server as rs

        with tempfile.TemporaryDirectory(prefix="leanboost-http-sec-") as td:
            root = Path(td)
            sock_path = root / "srv.sock"
            hub = RemoteSessionHub(root / "state", engine=UnixSocketEngine(), max_open=2)
            self.addCleanup(hub.close)
            stop_ev = threading.Event()
            srv = ThreadingUnixHTTPServer(str(sock_path), make_handler(hub, [time.monotonic()], stop_ev))
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            self.addCleanup(srv.shutdown)
            self.addCleanup(srv.server_close)

            def raw_req(method: str, path: str, body: bytes | None = None, headers: dict[str, str] | None = None) -> tuple[int, dict[str, Any]]:
                conn = UnixHTTPConnection(sock_path, timeout=30.0)
                try:
                    try:
                        conn.request(method, path, body=body, headers=headers or {})
                    except BrokenPipeError:
                        pass
                    resp = conn.getresponse()
                    return resp.status, json.loads(resp.read().decode("utf-8"))
                finally:
                    conn.close()

            # #3: Reject browser Origin header and wrong Content-Type
            st, res = raw_req(
                "POST",
                "/api/v1/cas/missing",
                body=b'{"digests": []}',
                headers={"Content-Type": "application/json", "Origin": "https://evil.example.invalid"},
            )
            self.assertEqual(st, 403, res)

            st, res = raw_req(
                "POST",
                "/api/v1/cas/missing",
                body=b'{"digests": []}',
                headers={"Content-Type": "text/plain"},
            )
            self.assertEqual(st, 415, res)

            st, res = raw_req(
                "POST",
                "/api/v1/cas/upload",
                body=b"\x00\x00\x00\x00",
                headers={"Content-Type": "application/json"},
            )
            self.assertEqual(st, 415, res)

            # #18: Reject Transfer-Encoding: chunked (411) and oversized Content-Length (413)
            st, res = raw_req(
                "POST",
                "/api/v1/cas/missing",
                body=b"",
                headers={"Content-Type": "application/json", "Transfer-Encoding": "chunked"},
            )
            self.assertEqual(st, 411, res)

            with patch.object(rs, "MAX_JSON_BODY_BYTES", 32):
                st, res = raw_req(
                    "POST",
                    "/api/v1/cas/missing",
                    body=b'{"digests": ["' + b"a" * 64 + b'"]}',
                    headers={"Content-Type": "application/json"},
                )
                self.assertEqual(st, 413, res)

            # #18: Reject zlib bomb exceeding MAX_CAS_ENTRY_BYTES with 400
            big = b"A" * 8192
            zbig = zlib.compress(big)
            sha_big = hashlib.sha256(big).hexdigest().encode("ascii")
            framed = struct.pack("!I", 1) + sha_big + struct.pack("!I", len(zbig)) + zbig
            with patch.object(rs, "MAX_CAS_ENTRY_BYTES", 2048):
                st, res = raw_req(
                    "POST",
                    "/api/v1/cas/upload",
                    body=framed,
                    headers={"Content-Type": "application/octet-stream"},
                )
                self.assertEqual(st, 400, res)
                self.assertIn("cap", res["error"])

            # #4: /verify and /api/check reject missing or empty proof/code (never pass!) and accept trailing slash
            st, res = raw_req(
                "POST",
                "/verify/",
                body=json.dumps(
                    {
                        "codes": [
                            {"custom_id": "empty", "proof": "   "},
                            {"custom_id": "missing"},
                        ]
                    }
                ).encode("utf-8"),
                headers={"Content-Type": "application/json"},
            )
            self.assertEqual(st, 200, res)
            by_id = {r["custom_id"]: r for r in res["results"]}
            self.assertIsNotNone(by_id["empty"]["error"])
            self.assertIsNone(by_id["empty"]["response"])
            self.assertIsNotNone(by_id["missing"]["error"])
            self.assertIsNone(by_id["missing"]["response"])

            st, res = raw_req(
                "POST",
                "/api/check/",
                body=json.dumps({"snippets": [{"id": "s_empty", "code": ""}]}).encode("utf-8"),
                headers={"Content-Type": "application/json"},
            )
            self.assertEqual(st, 200, res)
            self.assertIsNotNone(res["results"][0]["error"])
            self.assertIsNone(res["results"][0]["response"])

            # #15: Duplicate/colliding env_files paths & malformed entries return 400 without corrupting CAS
            blob1 = b"blob-one-content"
            blob2 = b"blob-two-content"
            sha1 = hashlib.sha256(blob1).hexdigest()
            sha2 = hashlib.sha256(blob2).hexdigest()
            hub.cas.put_bytes(sha1, blob1)
            hub.cas.put_bytes(sha2, blob2)

            st, res = raw_req(
                "POST",
                "/api/v1/session/execute",
                body=json.dumps(
                    {
                        "op": "check",
                        "file_text": "theorem t : True := trivial\n",
                        "env_files": [
                            {"path": "Foo.olean", "sha256": sha1},
                            {"path": "./Foo.olean", "sha256": sha2},
                        ],
                    }
                ).encode("utf-8"),
                headers={"Content-Type": "application/json"},
            )
            self.assertEqual(st, 400, res)
            self.assertIn("duplicate", res["error"])
            self.assertEqual(hub.cas.path_for(sha1).read_bytes(), blob1, "CAS blob must not be corrupted")

            st, res = raw_req(
                "POST",
                "/api/v1/session/execute",
                body=json.dumps(
                    {
                        "op": "check",
                        "file_text": "theorem t : True := trivial\n",
                        "env_files": [{"path": "Foo.olean"}],
                    }
                ).encode("utf-8"),
                headers={"Content-Type": "application/json"},
            )
            self.assertEqual(st, 400, res)

            # #16: min_age_s protects freshly uploaded blobs from mid-request eviction
            cas2 = CASStore(root / "cas_age", max_bytes=100, max_envs=1)
            fresh = b"x" * 200
            fsha = hashlib.sha256(fresh).hexdigest()
            cas2.put_bytes(fsha, fresh)
            ev = cas2.prune(min_age_s=60.0)
            self.assertEqual(ev["blobs"], 0)
            self.assertTrue(cas2.has(fsha))

    def test_remote_client_ssh_error_port_timeout_and_tunnel_guard(self) -> None:
        from leanboost.remote_engine import RemoteTransport, cli_remote

        # #5 + SSH port nit: parse ssh://user@host:port cleanly and fail without NameError on ssh exit 255
        c_port = RemoteTransport("ssh://worker@example.invalid:2222")
        self.assertEqual(c_port.ssh_host, "worker@example.invalid")
        self.assertEqual(c_port._ssh_host_port(), ("worker@example.invalid", 2222))
        self.assertIn("-p", c_port._ssh_cmd_prefix())
        self.assertIn("2222", c_port._ssh_cmd_prefix())

        with tempfile.TemporaryDirectory(prefix="leanboost-fakessh-") as td:
            fake_bin = Path(td)
            fake_ssh = fake_bin / "ssh"
            fake_ssh.write_text("#!/bin/sh\necho 'forced ssh failure' >&2\nexit 255\n", encoding="utf-8")
            fake_ssh.chmod(0o755)
            c_fail = RemoteTransport("worker@example.invalid")
            with patch.dict(os.environ, {"PATH": f"{fake_bin}:{os.environ.get('PATH', '')}"}):
                with patch.object(c_fail, "_ensure_remote_deployed", return_value="/tmp/fake.sock"):
                    with self.assertRaises(RuntimeError) as ctx:
                        c_fail.ensure_connected()
                    self.assertIn("exited (255)", str(ctx.exception))

        # #6: TimeoutError in request_raw does NOT retry and does NOT tear down the tunnel
        with tempfile.TemporaryDirectory(prefix="leanboost-timeout-") as td:
            sock_path = Path(td) / "slow.sock"
            hits = [0]

            class SlowHandler(http.server.BaseHTTPRequestHandler):
                def log_message(self, fmt: str, *args: Any) -> None:
                    return

                def do_POST(self) -> None:
                    hits[0] += 1
                    time.sleep(0.5)
                    raw = b'{"ok": true}\n'
                    with contextlib.suppress(OSError):
                        self.send_response(200)
                        self.send_header("Content-Type", "application/json")
                        self.send_header("Content-Length", str(len(raw)))
                        self.end_headers()
                        self.wfile.write(raw)

            srv = ThreadingUnixHTTPServer(str(sock_path), SlowHandler)
            t = threading.Thread(target=srv.serve_forever, daemon=True)
            t.start()
            self.addCleanup(srv.shutdown)
            self.addCleanup(srv.server_close)

            c_slow = RemoteTransport("worker@example.invalid")
            stop_calls = [0]
            with (
                patch.object(c_slow, "ensure_connected", return_value=sock_path),
                patch.object(c_slow, "_stop_tunnel_locked", side_effect=lambda: stop_calls.__setitem__(0, stop_calls[0] + 1)),
            ):
                with self.assertRaises(TimeoutError):
                    c_slow.request_json("POST", "/api/v1/session/execute", {"op": "check"}, timeout=0.1)
            self.assertEqual(hits[0], 1, "TimeoutError must not trigger an automatic retry")
            self.assertEqual(stop_calls[0], 0, "TimeoutError must not tear down the shared SSH tunnel")

        # #3: cli_remote tunnel refuses unauthenticated TCP bind without --allow-unauthenticated
        from leanboost.session import main as session_main

        with patch.dict(os.environ, {}, clear=False):
            os.environ.pop("LEANBOOST_REMOTE_TOKEN", None)
            os.environ.pop("LEAN_SERVER_API_KEY", None)
            self.assertEqual(session_main(["remote", "tunnel", "worker@example.invalid", "--port", "19876"]), 2)

    def test_idle_shutdown_waits_for_inflight_request(self) -> None:
        from leanboost.remote_server import serve_remote_daemon

        with tempfile.TemporaryDirectory(prefix="leanboost-idle-") as td:
            root = Path(td)
            sock_path = root / "server.sock"

            class SlowWorker:
                spec = None
                ready_info: dict[str, Any] = {"pid": 1}
                startup_s = 0.0
                native = False

                def execute(self, payload: dict[str, Any], *, timeout: float = 60.0) -> dict[str, Any]:
                    time.sleep(0.6)
                    return {"ok": True, "diagnostics": []}

                def alive(self) -> bool:
                    return True

                def parent_dirty_kib(self) -> int:
                    return 1024

                def close(self) -> None:
                    return

            class SlowEngine:
                name = "slow_stub"
                concurrent = False

                def start(self, spec: Any) -> Any:
                    return SlowWorker()

            with patch("leanboost.remote_server.select_backend_engine", return_value=SlowEngine()):
                t = threading.Thread(
                    target=serve_remote_daemon,
                    kwargs={"state_dir": root, "sock_path": sock_path, "idle_seconds": 0.25},
                    daemon=True,
                )
                t.start()
                deadline = time.monotonic() + 5.0
                while not sock_path.exists() and time.monotonic() < deadline:
                    time.sleep(0.02)
                self.assertTrue(sock_path.exists())

                conn = UnixHTTPConnection(sock_path, timeout=10.0)
                try:
                    body = json.dumps({"op": "check", "file_text": "theorem a : True := trivial\n"}).encode("utf-8")
                    conn.request("POST", "/api/v1/session/execute", body=body, headers={"Content-Type": "application/json"})
                    resp = conn.getresponse()
                    data = json.loads(resp.read().decode("utf-8"))
                    self.assertEqual(resp.status, 200, data)
                    self.assertTrue(data["ok"], data)
                finally:
                    conn.close()
                t.join(timeout=5.0)
                self.assertFalse(t.is_alive(), "daemon should exit once idle AFTER in-flight request completes")

    def test_pool_eviction_protects_busy_worker_and_closes_outside_pool_lock(self) -> None:
        with tempfile.TemporaryDirectory(prefix="leanboost-pool-race-") as td:
            root = Path(td)
            w1_started = threading.Event()
            w1_release = threading.Event()
            w1_closed_while_busy = [False]
            w1_busy = [False]
            close_entered = threading.Event()
            close_release = threading.Event()

            class StubWorker:
                def __init__(self, tag: str) -> None:
                    self.tag = tag
                    self.spec = None
                    self.ready_info: dict[str, Any] = {"pid": 1}
                    self.startup_s = 0.0
                    self.native = False
                    self.closed = False

                def execute(self, payload: dict[str, Any], *, timeout: float = 60.0) -> dict[str, Any]:
                    if self.tag == "w1":
                        w1_busy[0] = True
                        w1_started.set()
                        w1_release.wait(timeout=5.0)
                        w1_busy[0] = False
                    return {"ok": True, "tag": self.tag}

                def alive(self) -> bool:
                    return not self.closed

                def parent_dirty_kib(self) -> int:
                    return 1024

                def close(self) -> None:
                    if self.tag == "w1" and w1_busy[0]:
                        w1_closed_while_busy[0] = True
                    if self.tag == "w2":
                        close_entered.set()
                        close_release.wait(timeout=5.0)
                    self.closed = True

            tags = iter(["w1", "w2", "w3"])

            class StubEngine:
                name = "stub"
                concurrent = False

                def start(self, spec: Any) -> Any:
                    return StubWorker(next(tags))

            hub = RemoteSessionHub(root, engine=StubEngine(), max_open=1, max_inflight=4)
            self.addCleanup(hub.close)

            # Start request 1 on w1 (holds w1 busy)
            r1: list[Any] = []
            t1 = threading.Thread(
                target=lambda: r1.append(
                    hub.execute_session({"op": "check", "file_text": "theorem a : True := trivial\n", "header_src": "-- h1\n"})
                ),
                daemon=True,
            )
            t1.start()
            self.assertTrue(w1_started.wait(timeout=5.0))

            # Request 2 on a different header starts w2 without evicting busy w1
            code2, res2 = hub.execute_session({"op": "check", "file_text": "theorem b : True := trivial\n", "header_src": "-- h2\n"})
            self.assertEqual(code2, 200, res2)
            self.assertFalse(w1_closed_while_busy[0], "busy worker must never be closed during concurrent eviction")
            w1_release.set()
            t1.join(timeout=5.0)
            self.assertEqual(r1[0][0], 200)

            # Now w1 and w2 are both idle; starting w3 evicts idle w2 whose close() blocks,
            # and /health must NOT block on _pool_lock while w2.close() is running!
            t3 = threading.Thread(
                target=lambda: hub.execute_session({"op": "check", "file_text": "theorem c : True := trivial\n", "header_src": "-- h3\n"}),
                daemon=True,
            )
            t3.start()
            self.assertTrue(close_entered.wait(timeout=5.0))
            t_h0 = time.monotonic()
            h = hub.health()
            self.assertTrue(h["ok"])
            self.assertLess(time.monotonic() - t_h0, 1.0, "/health must not stall while evicted worker closes")
            close_release.set()
            t3.join(timeout=5.0)

    def test_a_server_with_more_replicas_than_cpus_runs_that_many_requests_at_once(self) -> None:
        together = threading.Barrier(6, timeout=5.0)

        def answer(payload: dict[str, Any]) -> dict[str, Any]:
            together.wait()
            return {"ok": True}

        with tempfile.TemporaryDirectory() as td, patch("os.cpu_count", return_value=2):
            hub = RemoteSessionHub(Path(td), engine=ScriptedEngine(answer), replicas=6)  # type: ignore[arg-type]
            self.addCleanup(hub.close)
            results: list[tuple[int, dict[str, Any]]] = []
            threads = [
                threading.Thread(target=lambda i=i: results.append(hub.execute_session(
                    {"op": "check", "file_text": "", "header_src": "-- h\n", "rel_path": f"F{i}.lean"})))
                for i in range(6)
            ]
            for t in threads:
                t.start()
            for t in threads:
                t.join(10)
            self.assertEqual([code for code, _ in results], [200] * 6, results)

    def test_only_a_check_that_finished_sets_how_long_a_file_waits_for_its_busy_worker(self) -> None:
        slow_a, b_running, b_go = threading.Event(), threading.Event(), threading.Event()

        def answer(payload: dict[str, Any]) -> dict[str, Any]:
            if payload["rel_path"] == "B.lean":
                b_running.set()
                b_go.wait(5)
            elif slow_a.is_set():
                time.sleep(0.6)
                if payload["op"] == "check":
                    return {"ok": False, "status": "timeout", "error": "Timed out after 0.6s"}
            return {"ok": True, "diagnostics": []}

        engine = ScriptedEngine(answer)
        with tempfile.TemporaryDirectory() as td:
            hub = RemoteSessionHub(Path(td), engine=engine, replicas=2)  # type: ignore[arg-type]
            self.addCleanup(hub.close)

            def run(op: str, rel_path: str) -> dict[str, Any]:
                return hub.execute_session({"op": op, "file_text": "", "header_src": "-- h\n", "rel_path": rel_path})[1]

            run("check", "A.lean")  # quick
            slow_a.set()
            self.assertEqual(run("check", "A.lean")["status"], "timeout")
            self.assertTrue(run("try", "A.lean")["ok"])
            slow_a.clear()
            t = threading.Thread(target=run, args=("check", "B.lean"))  # takes A's worker, the only one
            t.start()
            self.addCleanup(t.join, 5)
            self.addCleanup(b_go.set)
            self.assertTrue(b_running.wait(5))
            t0 = time.monotonic()
            self.assertTrue(run("check", "A.lean")["ok"])
            self.assertLess(time.monotonic() - t0, 0.4)  # A's last finished check was quick: it starts a worker at once
            self.assertEqual(engine.started, 2)

    def test_warming_a_manifest_whose_worker_is_busy_neither_waits_nor_starts_another(self) -> None:
        engine = ScriptedEngine(lambda payload: {"ok": True})
        with tempfile.TemporaryDirectory() as td:
            deps = Path(td) / "deps"
            deps.mkdir()
            (deps / "Mathlib.olean").touch()
            hub = RemoteSessionHub(Path(td) / "srv", engine=engine, replicas=2)  # type: ignore[arg-type]
            self.addCleanup(hub.close)
            minfo = {"manifest_id": "m1", "dep_dirs": [deps]}
            with patch.object(hub.manifests, "resolve_sysroot", return_value=Path(td)):
                first = hub.warm_manifest("tc", minfo)
                self.assertTrue(first["warmed"] and first["cold"], first)
                ((key, _, _),) = hub._pool.workers()
                with hub._pool.lease(key, "Busy.lean", lambda: self.fail("the header has a worker")):
                    again = hub.warm_manifest("tc", minfo)
                self.assertTrue(again["warmed"], again)
                self.assertFalse(again["cold"], again)
            self.assertEqual(engine.started, 1)

    def test_ensure_passes_the_servers_limits_to_the_server_it_starts(self) -> None:
        import leanboost.remote_server as rs

        class Started(Exception):
            pass

        cmds: list[list[str]] = []

        def popen(cmd: list[str], **kw: Any) -> None:
            cmds.append(cmd)
            raise Started

        with tempfile.TemporaryDirectory() as td, patch.object(rs.subprocess, "Popen", popen):
            argv = ["ensure", "--state-dir", td, "--replicas", "1", "--max-open", "3", "--max-inflight", "2",
                    "--memory-percent", "40"]
            with self.assertRaises(Started):
                rs.main(argv)
        (cmd,) = cmds
        for flag, value in (("--replicas", "1"), ("--max-open", "3"), ("--max-inflight", "2"), ("--memory-percent", "40.0")):
            self.assertEqual(cmd[cmd.index(flag) + 1], value, cmd)

    def test_the_status_line_counts_import_sets_against_max_open_and_workers_apart(self) -> None:
        from leanboost.remote_engine import format_remote_stats

        workers = [{"key": k} for k in ("h1", "h1", "h1", "h2", "h2", "h2")]
        rendered = format_remote_stats(
            {"engine": "local", "max_open": 2, "replicas": 3, "inflight": 0, "max_inflight": 4, "workers": workers}, "host")
        self.assertIn("workers: 6 warm (2/2 import sets, up to 3 each)", rendered)

    @unittest.skipUnless(_has_lean(), "Lean toolchain not installed")
    def test_socket_worker_survives_a_failed_reply_and_a_failing_child_exits(self) -> None:
        import struct

        sysroot = find_lean_sysroot()
        check = {"op": "check", "rel_path": "C.lean", "cache_key": "c", "text": "def x := 1\n", "allow_empty_header": True}
        spec = WorkerSpec(sysroot=sysroot, lean_path=(), header_src="", init_rel_path="Reg.lean", module_name="Reg", package_name="")
        with tempfile.TemporaryDirectory(prefix="leanboost-worker-n2-") as td:
            child_tmp = Path(td) / "tmp"
            child_tmp.mkdir()
            with patch.dict(os.environ, {"TMPDIR": str(child_tmp)}):
                worker = UnixSocketEngine().start(spec)
            try:

                # The client leaves before a reply on the connection that ran init_header, so the worker's write
                # fails. The session must survive it: it used to live in a `let mut` that Lean drops when the
                # per-connection `try` throws, and every later request got "worker is in preimport state".
                sock = worker.client._connect(5.0)  # the persistent connection init_header ran on
                raw = json.dumps(dict(check, timeout=8)).encode()
                sock.sendall(struct.pack("!I", len(raw)) + raw)
                worker.client.close()
                time.sleep(1.5)
                res = worker.execute(check, timeout=30.0)
                self.assertTrue(res.get("ok"), res)

                # A forked child that cannot write its response must exit: the request fails at once as a crash,
                # instead of waiting out its timeout while the child serves the socket as a second server.
                os.chmod(child_tmp, 0o555)
                t0 = time.monotonic()
                res = worker.execute(dict(check, cache_key="c2"), timeout=8.0)
                self.assertEqual(res.get("status"), "crash", res)
                self.assertLess(time.monotonic() - t0, 6.0)
                os.chmod(child_tmp, 0o755)
                self.assertTrue(worker.execute(dict(check, cache_key="c3"), timeout=30.0).get("ok"))
            finally:
                os.chmod(child_tmp, 0o755)
                worker.close()

    def test_socket_worker_resilience_kimina_parity_and_trymany_cleanup(self) -> None:
        import socket as _socket

        sysroot = find_lean_sysroot()
        with tempfile.TemporaryDirectory(prefix="leanboost-worker-reg-") as td:
            root = Path(td)
            eng = UnixSocketEngine()
            spec = WorkerSpec(
                sysroot=sysroot,
                lean_path=(),
                header_src="",
                init_rel_path="Reg.lean",
                module_name="Reg",
                package_name="",
            )
            worker = eng.start(spec)
            self.addCleanup(worker.close)

            # #9: Abruptly drop a malformed client connection — worker must stay alive and keep serving!
            bad_s = _socket.socket(_socket.AF_UNIX, _socket.SOCK_STREAM)
            bad_s.connect(str(worker.sock_path))
            bad_s.sendall(b"\x00\x00\x00\x20{broken")
            bad_s.close()
            time.sleep(0.05)
            self.assertTrue(worker.alive(), "socket worker must survive a broken client connection")

            # #14: kimina_check parity ("info" severity, term-mode sorry, "infotree" key)
            k_info = worker.execute(
                {
                    "op": "kimina_check",
                    "rel_path": "Info.lean",
                    "cache_key": "k:info",
                    "text": "#check Nat\n",
                    "allow_empty_header": True,
                }
            )
            self.assertIn("response", k_info, k_info)
            sevs = [m["severity"] for m in k_info["response"]["messages"]]
            self.assertIn("info", sevs, f"expected 'info' severity, got {sevs}")
            self.assertNotIn("information", sevs)

            k_term = worker.execute(
                {
                    "op": "kimina_check",
                    "rel_path": "TermSorry.lean",
                    "cache_key": "k:term",
                    "text": "theorem ts : True := sorry\n",
                    "allow_empty_header": True,
                    "infotree": "substantive",
                }
            )
            self.assertIn("response", k_term, k_term)
            self.assertEqual(len(k_term["response"]["sorries"]), 1, f"term-mode sorry must be reported: {k_term}")
            self.assertIn("infotree", k_term["response"])

            # #2 & #8: Concurrent try-many with 6 tactics (no .tmp collision) + timeout kills child group cleanly
            tm_src = "theorem tm_reg (n : Nat) : n + 0 = n := by\n  sorry\n"
            tm_res = worker.execute(
                {
                    "op": "try_many",
                    "rel_path": "TM.lean",
                    "cache_key": "k:tm",
                    "text": tm_src,
                    "line": 2,
                    "tactics": ["exact False", "intro x", "rfl", "simp", "omega", "exact Nat.add_zero n"],
                    "tactic_timeout_ms": 5000,
                    "stop_on_proved": False,
                    "max_parallel": 6,
                }
            )
            self.assertEqual(tm_res["status"], "proved", tm_res)
            self.assertEqual(len(tm_res["results"]), 6)
            self.assertEqual(tm_res["results"][0]["status"], "error")
            self.assertEqual(tm_res["results"][2]["status"], "proved")
            self.assertEqual(tm_res["results"][3]["status"], "proved")
            self.assertEqual(tm_res["results"][5]["status"], "proved")

            # Timeout on slow tactics leaves zero orphan child processes under worker PID
            tm_to = worker.execute(
                {
                    "op": "try_many",
                    "rel_path": "TM.lean",
                    "cache_key": "k:tm",
                    "text": tm_src,
                    "line": 2,
                    "tactics": ["sleep 5000", "sleep 5000"],
                    "tactic_timeout_ms": 250,
                    "stop_on_proved": False,
                    "max_parallel": 2,
                },
                timeout=10.0,
            )
            self.assertEqual(tm_to["results"][0]["status"], "timeout", tm_to)
            self.assertEqual(tm_to["results"][1]["status"], "timeout", tm_to)
            time.sleep(0.15)
            children_file = Path(f"/proc/{worker.pid}/task/{worker.pid}/children")
            if children_file.is_file():
                self.assertEqual(children_file.read_text(encoding="utf-8").strip(), "", "no orphan tactic children should remain")

    def test_no_start_cli_exits_3(self) -> None:
        from leanboost.session import main as session_main

        with tempfile.TemporaryDirectory(prefix="leanboost-nostart-cli-") as td:
            root = Path(td)
            f = root / "T.lean"
            f.write_text("theorem t : True := by\n  sorry\n", encoding="utf-8")
            sdir = root / "empty_session"
            with patch.dict(os.environ, {"LEANBOOST_SESSION_NO_START": "1"}):
                self.assertEqual(session_main(["goals", str(f), "2", "--session-dir", str(sdir)]), 3)
                self.assertEqual(session_main(["try", str(f), "2", "trivial", "--session-dir", str(sdir)]), 3)
                self.assertEqual(session_main(["try-many", str(f), "2", "trivial", "--session-dir", str(sdir)]), 3)

    def test_firecracker_deps_key_prune_ctx_sweep_and_local_cone(self) -> None:
        from leanboost.engine import default_engine
        from leanboost.firecracker_engine import FirecrackerEngine, FirecrackerWorker, _collect_local_cone

        with tempfile.TemporaryDirectory(prefix="leanboost-fc-reg-") as td:
            root = Path(td)

            # #19: _deps_key changes when ANY .olean changes (not only Mathlib/Batteries)
            dep_d = root / "dep_lib"
            (dep_d / "CustomPkg").mkdir(parents=True)
            o1 = dep_d / "CustomPkg" / "Alpha.olean"
            o1.write_bytes(b"v1")
            eng = FirecrackerEngine(work_dir=root / "fc", max_images=1)
            k1 = eng._deps_key([dep_d], None)
            o1.write_bytes(b"v2-modified")
            os.utime(o1, (time.time() + 10, time.time() + 10))
            k2 = eng._deps_key([dep_d], None)
            self.assertNotEqual(k1, k2)

            # #20: bad fc_bin leaks no clone_dir; _sweep_stale_dirs cleans up dead-PID temp dirs
            spec = WorkerSpec(
                sysroot=root,
                lean_path=(),
                header_src="",
                init_rel_path="X.lean",
                module_name="X",
                package_name="",
            )
            with self.assertRaises(RuntimeError):
                FirecrackerWorker(
                    spec=spec,
                    fc_bin=root / "nonexistent-fc",
                    snap_dir=root,
                    clones_root=eng.clones_dir,
                    ready_info={},
                    native=False,
                )
            self.assertEqual(list(eng.clones_dir.iterdir()), [], "failed FirecrackerWorker must not leak clone_dir")

            stale_tmp = eng.snaps_dir / ".tmp-ctx-99999999-123"
            stale_tmp.mkdir()
            stale_clone = eng.clones_dir / "clone-99999999-abc"
            stale_clone.mkdir()
            eng._sweep_stale_dirs()
            self.assertFalse(stale_tmp.exists(), "dead-PID .tmp-* snap dir should be swept")
            self.assertFalse(stale_clone.exists(), "dead-PID clone dir should be swept")

            # #21: prune_images deletes ctx-* referencing an evicted preimport-*
            pre_old = eng.snaps_dir / "preimport-old"
            pre_new = eng.snaps_dir / "preimport-new"
            pre_old.mkdir()
            pre_new.mkdir()
            (pre_old / "meta.json").write_text("{}", encoding="utf-8")
            (pre_new / "meta.json").write_text("{}", encoding="utf-8")
            os.utime(pre_old / "meta.json", (1_700_000_100, 1_700_000_100))
            os.utime(pre_new / "meta.json", (1_700_000_900, 1_700_000_900))
            ctx_old = eng.snaps_dir / "ctx-linked-old"
            ctx_new = eng.snaps_dir / "ctx-linked-new"
            ctx_old.mkdir()
            ctx_new.mkdir()
            (ctx_old / "ready.json").write_text(json.dumps({"preimport": "preimport-old"}), encoding="utf-8")
            (ctx_new / "ready.json").write_text(json.dumps({"preimport": "preimport-new"}), encoding="utf-8")
            res = eng.prune_images()
            self.assertEqual(res["preimports"], 1)
            self.assertEqual(res["ctx"], 1)
            self.assertFalse(ctx_old.exists(), "ctx tied to pruned preimport must be deleted")
            self.assertTrue(ctx_new.exists(), "ctx tied to surviving preimport must remain")

            # #23: _collect_local_cone collects only transitively imported modules
            proj = root / "proj"
            lib = proj / ".lake/build/lib/lean"
            (proj / "Pkg").mkdir(parents=True)
            (lib / "Pkg").mkdir(parents=True)
            (proj / "Pkg" / "A.lean").write_text("import Pkg.B\ndef a := 1\n", encoding="utf-8")
            (proj / "Pkg" / "B.lean").write_text("import Lean.Local\ndef b := 2\n", encoding="utf-8")
            (proj / "Pkg" / "Unused.lean").write_text("def u := 3\n", encoding="utf-8")
            for name in ("A", "B", "Unused"):
                (lib / "Pkg" / f"{name}.olean").write_bytes(b"olean")
            (lib / "Lean").mkdir()
            (lib / "Lean" / "Local.olean").write_bytes(b"olean")
            cone = _collect_local_cone(lib, proj, "import Pkg.A\n")
            rels = [rel for rel, _ in cone]
            self.assertEqual(rels, ["Lean/Local.olean", "Pkg/A.olean", "Pkg/B.olean"])

            # engine.py error message includes unix_socket
            with patch.dict(os.environ, {"LEANBOOST_ENGINE": "bogus"}):
                with self.assertRaises(RuntimeError) as ctx:
                    default_engine()
                self.assertIn("unix_socket", str(ctx.exception))


if __name__ == "__main__":
    unittest.main()
