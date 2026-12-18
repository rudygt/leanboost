"""The session pool runs workers only through an `Engine`: a scripted engine, no Lean needed."""

from __future__ import annotations

import io
import json
import os
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from collections.abc import Callable
from typing import Any
from unittest.mock import patch

from leanboost import procinfo
from leanboost.engine import WorkerSpec, default_engine
from leanboost.local_engine import repl_tags
from leanboost.pool import MAX_FILES
from leanboost.session import (
    NATIVE_HINT,
    FileSessionPool,
    _rpc,
    daemon_socket,
    ensure_daemon,
    native_hint,
    stop_daemon,
)
from leanboost.session import main as session_main
from leanboost.toolchain import DYLIB_SUFFIX, discover_native_preload


GIB = 1024 * 1024  # in KiB


class FakeWorker:
    def __init__(self, spec: WorkerSpec, engine: FakeEngine) -> None:
        self.spec, self.engine = spec, engine
        self.ready_info: dict[str, Any] = {"pid": 4242, "is_module": False}
        self.startup_s, self.native = 0.01, engine.native
        self.dirty, self.closed, self.requests = 0, False, []

    def execute(self, payload: dict[str, Any], *, timeout: float = 60.0) -> dict[str, Any]:
        self.requests.append(payload)
        if self.engine.on_execute is not None:
            self.engine.on_execute()
        if self.engine.dirty_after_request is not None:
            self.dirty = self.engine.dirty_after_request
        if self.engine.reply is not None and (res := self.engine.reply(payload)) is not None:
            return res
        if self.engine.header_changed_once:
            self.engine.header_changed_once = False
            return {"ok": False, "header_changed": True}
        return {"ok": True, "diagnostics": [], "added_cmds": 1}

    def alive(self) -> bool:
        return not self.closed and not self.engine.dead

    def parent_dirty_kib(self) -> int:
        return self.dirty

    def close(self) -> None:
        self.closed = True


class FakeEngine:
    name = "fake"
    concurrent = False

    def __init__(self) -> None:
        self.started: list[FakeWorker] = []
        self.dead = self.header_changed_once = self.native = False
        self.dirty_after_request: int | None = None
        self.on_execute: Callable[[], Any] | None = None
        self.reply: Callable[[dict[str, Any]], dict[str, Any] | None] | None = None  # None: the usual answer

    def start(self, spec: WorkerSpec) -> FakeWorker:
        w = FakeWorker(spec, self)
        self.started.append(w)
        return w


def lake_manifest(root: Path, packages_dir: str, *packages: dict[str, Any]) -> None:
    """`lake-manifest.json` as Lake writes it (manifest version 1.2.0)."""
    common = {"scope": "", "manifestFile": "lake-manifest.json", "inherited": False, "configFile": "lakefile.lean"}
    root.mkdir(parents=True)
    (root / "lake-manifest.json").write_text(json.dumps({
        "version": "1.2.0", "packagesDir": packages_dir, "packages": [{**common, **p} for p in packages],
        "name": "proj", "lakeDir": ".lake", "fixedToolchain": False}))


def git_package(name: str) -> dict[str, Any]:
    return {"type": "git", "name": name, "url": f"https://example.invalid/{name}", "subDir": None,
            "rev": "0" * 40, "inputRev": "main"}


def mathlib_elsewhere(tmp: Path) -> list[tuple[str, Path, dict[str, Path]]]:
    """Checkouts whose Mathlib is not at `.lake/packages/mathlib`, as (layout, root, each package's directory)."""
    custom, path = tmp / "custom" / "proj", tmp / "path" / "proj"
    lake_manifest(custom, "vendor/.lake/packages", git_package("mathlib"), git_package("proofwidgets"))
    lake_manifest(path, ".lake/packages", {"type": "path", "name": "mathlib", "dir": "../mathlib4"},
                  git_package("proofwidgets"))
    layouts = [
        ("custom packagesDir", custom, {"mathlib": custom / "vendor/.lake/packages/mathlib",
                                        "proofwidgets": custom / "vendor/.lake/packages/proofwidgets"}),
        ("path dependency", path, {"mathlib": tmp / "path" / "mathlib4",
                                   "proofwidgets": path / ".lake/packages/proofwidgets"}),
    ]
    for _, _, dirs in layouts:
        for d in dirs.values():
            d.mkdir(parents=True)
    return layouts


class TestPoolOverAnEngine(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-engine-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        sysroot = self.tmp / "toolchain"  # stands in for a Lean toolchain: no Lean runs in these tests
        (sysroot / "bin").mkdir(parents=True)
        (sysroot / "bin" / "lean").touch()
        (sysroot / "bin" / "leanc").touch()
        env = patch.dict(os.environ, {"LEAN_SYSROOT": str(sysroot)})
        env.start()
        self.addCleanup(env.stop)
        memory = patch("leanboost.session.machine_memory_kib", return_value=10 * GIB)  # a 10 GiB machine
        memory.start()
        self.addCleanup(memory.stop)
        self.engine = FakeEngine()
        self.pool = self.new_pool(max_open=1)

    def new_pool(self, **kw: Any) -> FileSessionPool:
        pool = FileSessionPool(root=self.tmp, lean_options={}, engine=self.engine, **kw)
        self.addCleanup(pool.close)
        return pool

    def file(self, name: str, imports: str) -> Path:
        p = self.tmp / name
        p.write_text(f"{imports}\n\ntheorem t : True := trivial\n", encoding="utf-8")
        return p

    def test_a_header_gets_one_worker_whose_spec_carries_it(self) -> None:
        a = self.file("A.lean", "import Init")
        self.assertTrue(self.pool.check(a)["ok"])
        self.assertTrue(self.pool.check(a)["ok"])
        self.assertEqual(len(self.engine.started), 1)
        w = self.engine.started[0]
        self.assertIn("import Init", w.spec.header_src)
        self.assertEqual(w.spec.init_rel_path, "A.lean")
        self.assertEqual([r["op"] for r in w.requests], ["check", "check"])
        self.assertEqual(w.requests[0]["file_path"], str(a.resolve()))
        self.assertEqual(self.pool.status()["workers"][0]["engine"], "fake")

    def test_files_of_one_header_are_checked_at_once(self) -> None:
        pool = self.new_pool(max_open=1, replicas=2)
        both_running = threading.Barrier(2, timeout=5)  # broken, and the checks fail, if they run one at a time
        self.engine.on_execute = both_running.wait
        files = [self.file(f"{n}.lean", "import Init") for n in ("A", "B")]
        results: dict[str, dict[str, Any]] = {}
        threads = [threading.Thread(target=lambda f=f: results.__setitem__(f.name, pool.check(f))) for f in files]
        for t in threads:
            t.start()
        for t in threads:
            t.join(10)
        self.assertEqual(sorted(results), ["A.lean", "B.lean"])
        self.assertTrue(all(r["ok"] for r in results.values()), results)
        self.assertEqual(len(self.engine.started), 2)
        self.assertEqual(sorted(w["busy"] for w in pool.status()["workers"]), [0, 0])

    def test_only_a_check_that_finished_sets_how_long_a_file_waits_for_its_busy_worker(self) -> None:
        pool = self.new_pool(max_open=1, replicas=2)
        a, b = self.file("A.lean", "import Init"), self.file("B.lean", "import Init")
        slow_a, b_running, b_go = threading.Event(), threading.Event(), threading.Event()

        def reply(payload: dict[str, Any]) -> dict[str, Any] | None:
            if payload["rel_path"] == "B.lean":
                b_running.set()
                b_go.wait(5)
            elif slow_a.is_set():
                time.sleep(0.6)
                if payload["op"] == "check":
                    return {"ok": False, "status": "timeout", "error": "Timed out after 0.6s"}
            return None

        self.engine.reply = reply
        pool.check(a)  # quick
        slow_a.set()
        self.assertEqual(pool.check(a, timeout=0.6)["status"], "timeout")
        self.assertTrue(pool.try_tactic(a, 3, "trivial")["ok"])
        slow_a.clear()
        t = threading.Thread(target=pool.check, args=(b,))  # takes A's worker, the only one
        t.start()
        self.addCleanup(t.join, 5)
        self.addCleanup(b_go.set)
        self.assertTrue(b_running.wait(5))
        t0 = time.monotonic()
        self.assertTrue(pool.check(a)["ok"])
        self.assertLess(time.monotonic() - t0, 0.4)  # A's last finished check was quick: it starts a worker at once
        self.assertEqual(len(self.engine.started), 2)

    def test_each_request_tells_the_worker_how_many_files_to_keep(self) -> None:
        self.pool.check(self.file("A.lean", "import Init"))
        self.assertEqual(self.engine.started[0].requests[0]["max_files"], MAX_FILES)

    def test_another_header_evicts_the_oldest_worker_past_max_open(self) -> None:
        self.pool.check(self.file("A.lean", "import Init"))
        self.pool.check(self.file("B.lean", "import Init.Data.List"))
        first, second = self.engine.started
        self.assertTrue(first.closed)
        self.assertFalse(second.closed)

    def test_a_dead_worker_is_replaced(self) -> None:
        a = self.file("A.lean", "import Init")
        self.pool.check(a)
        self.engine.dead = True
        self.pool.check(a)
        self.assertEqual(len(self.engine.started), 2)

    def test_a_heavy_worker_within_the_budget_is_kept(self) -> None:
        a = self.file("A.lean", "import Init")
        self.engine.dirty_after_request = 4 * GIB  # under half of 10 GiB
        for _ in range(3):
            self.pool.check(a)
        self.assertEqual(len(self.engine.started), 1)
        self.assertEqual(self.pool.status()["memory_budget_mib"], 5 * 1024)

    def test_over_budget_the_least_recently_used_other_worker_goes_first(self) -> None:
        pool = self.new_pool(max_open=3)
        self.engine.dirty_after_request = 2 * GIB
        a, b, c = (self.file(f"{n}.lean", imp) for n, imp in
                   (("A", "import Init"), ("B", "import Init.Data.List"), ("C", "import Init.Data.Array")))
        for f in (a, b, c, b):  # 6 GiB in three workers; the fourth request finds the pool over 5 GiB
            pool.check(f)
        wa, wb, wc = self.engine.started
        self.assertTrue(wa.closed)  # least recently used
        self.assertFalse(wb.closed or wc.closed)
        self.assertEqual(len(self.engine.started), 3)

    def test_a_worker_over_the_budget_by_itself_is_restarted(self) -> None:
        a = self.file("A.lean", "import Init")
        self.pool.check(a)
        self.engine.started[0].dirty = 6 * GIB
        self.pool.check(a)
        self.assertEqual(len(self.engine.started), 2)
        self.assertTrue(self.engine.started[0].closed)

    def test_the_share_of_memory_can_be_raised(self) -> None:
        pool = self.new_pool(max_open=1, memory_percent=80)
        a = self.file("A.lean", "import Init")
        self.engine.dirty_after_request = 6 * GIB
        pool.check(a)
        pool.check(a)
        self.assertEqual(len(self.engine.started), 1)

    def test_a_changed_header_restarts_the_worker_and_reruns_the_request(self) -> None:
        a = self.file("A.lean", "import Init")
        self.pool.check(a)
        self.engine.header_changed_once = True
        self.assertTrue(self.pool.check(a)["ok"])
        self.assertEqual(len(self.engine.started), 2)
        self.assertEqual(len(self.engine.started[1].requests), 1)


    def test_a_mathlib_worker_without_native_code_hints_once_at_its_start(self) -> None:
        (self.tmp / ".lake" / "packages" / "mathlib").mkdir(parents=True)
        a = self.file("A.lean", "import Mathlib.Tactic")
        self.assertIn("leanboost-session native", self.pool.check(a).get("hint", ""))
        self.assertNotIn("hint", self.pool.check(a))  # same worker: said once
        self.assertNotIn("hint", self.pool.check(self.file("B.lean", "import Init")))  # no Mathlib import
        self.engine.native = True
        self.engine.dead = True  # the next check starts a native worker
        self.engine.started[-1].closed = True
        self.engine.dead = False
        self.assertNotIn("hint", self.pool.check(a))

    def test_the_native_hint_can_be_turned_off(self) -> None:
        (self.tmp / ".lake" / "packages" / "mathlib").mkdir(parents=True)
        with patch.dict(os.environ, {"LEANBOOST_NATIVE_HINT": "0"}):
            self.assertNotIn("hint", self.pool.check(self.file("A.lean", "import Mathlib.Tactic")))


class TestNativeCommand(unittest.TestCase):
    """`leanboost-session native` runs `lake build Mathlib:shared` (a scripted `lake` here)."""

    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-native-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.root = self.tmp / "proj"
        (self.root / ".lake").mkdir(parents=True)
        (self.root / "lean-toolchain").write_text("leanprover/lean4:v4.0.0\n")
        bin_dir = self.tmp / "bin"
        bin_dir.mkdir()
        lake = bin_dir / "lake"
        lake.write_text(
            "#!/bin/sh\n"
            'echo "$@" >> "$LAKE_LOG"\n'
            "lib=${MATHLIB_DIR:-.lake/packages/mathlib}/.lake/build/lib\n"
            f'mkdir -p "$lib" && head -c 1000000 /dev/zero > "$lib/libmathlib_Mathlib{DYLIB_SUFFIX}"\n'
        )
        lake.chmod(0o755)
        self.env = patch.dict(os.environ, {"PATH": f"{bin_dir}:{os.environ['PATH']}",
                                           "LAKE_LOG": str(self.tmp / "lake.log"),
                                           "LEANBOOST_SESSION_DIR": str(self.tmp / "session")})
        self.env.start()
        self.addCleanup(self.env.stop)

    def run_cli(self, root: Path | None = None) -> tuple[int, str]:
        err = io.StringIO()
        with redirect_stderr(err), redirect_stdout(err):
            rc = session_main(["native", "--root", str(root or self.root)])
        return rc, err.getvalue()

    def test_builds_mathlib_shared_and_reports_the_libraries(self) -> None:
        (self.root / ".lake" / "packages" / "mathlib").mkdir(parents=True)
        rc, out = self.run_cli()
        self.assertEqual(rc, 0, out)
        self.assertEqual((self.tmp / "lake.log").read_text().split(), ["build", "Mathlib:shared"])
        self.assertIn("1 libraries, 1 MB; new workers load them", out)

    def test_a_project_without_mathlib_is_refused_before_building(self) -> None:
        rc, out = self.run_cli()
        self.assertEqual(rc, 2)
        self.assertIn("does not depend on Mathlib", out)
        self.assertFalse((self.tmp / "lake.log").exists())

    def test_builds_mathlib_where_the_lake_manifest_puts_it(self) -> None:
        for layout, root, dirs in mathlib_elsewhere(self.tmp):
            env = {"MATHLIB_DIR": str(dirs["mathlib"]), "LAKE_LOG": str(root / "lake.log")}
            with self.subTest(layout), patch.dict(os.environ, env):
                rc, out = self.run_cli(root)
                self.assertEqual(rc, 0, out)
                self.assertEqual((root / "lake.log").read_text().split(), ["build", "Mathlib:shared"])
                self.assertIn("1 libraries, 1 MB; new workers load them", out)

    def test_mathlib_in_the_manifest_but_not_fetched_yet_is_refused_before_building(self) -> None:
        lake_manifest(self.tmp / "unfetched", ".lake/packages", git_package("mathlib"))
        rc, out = self.run_cli(self.tmp / "unfetched")
        self.assertEqual(rc, 2)
        self.assertIn("does not depend on Mathlib", out)
        self.assertFalse((self.tmp / "lake.log").exists())


class TestMathlibWhereTheManifestPutsIt(unittest.TestCase):
    """Under a custom `packagesDir` or as a path dependency, Mathlib is not at `.lake/packages/mathlib`."""

    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-manifest-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)

    def test_workers_load_each_library_from_its_packages_own_directory_in_load_order(self) -> None:
        for layout, root, dirs in mathlib_elsewhere(self.tmp):
            with self.subTest(layout):
                libs = [dirs["proofwidgets"] / f".lake/build/lib/libproofwidgets_ProofWidgets{DYLIB_SUFFIX}",
                        dirs["mathlib"] / f".lake/build/lib/libmathlib_Mathlib{DYLIB_SUFFIX}"]
                for lib in libs:
                    lib.parent.mkdir(parents=True)
                    lib.touch()
                self.assertEqual(discover_native_preload(project_dir=root, env={}), ":".join(map(str, libs)))

    def test_a_mathlib_worker_without_native_code_gets_the_hint(self) -> None:
        for layout, root, _ in mathlib_elsewhere(self.tmp):
            with self.subTest(layout):
                self.assertEqual(native_hint(root, ("Mathlib.Tactic",), False), NATIVE_HINT)


class TestDefaultEngine(unittest.TestCase):
    def test_local_by_default_and_unknown_names_are_refused(self) -> None:
        with patch.dict(os.environ, {"LEANBOOST_ENGINE": "local"}):
            self.assertEqual(default_engine().name, "local")
        with patch.dict(os.environ, {"LEANBOOST_ENGINE": "firecracker"}):
            self.assertEqual(default_engine().name, "firecracker")
        with patch.dict(os.environ, {"LEANBOOST_ENGINE": "unknown-engine"}), self.assertRaises(RuntimeError):
            default_engine()


if __name__ == "__main__":
    unittest.main()


class TestReplTags(unittest.TestCase):
    def test_a_patch_release_the_repl_does_not_tag_falls_back_to_its_minor_release(self) -> None:
        self.assertEqual(repl_tags("4.34.1"), ["v4.34.1", "v4.34.0"])
        self.assertEqual(repl_tags("4.36.0"), ["v4.36.0"])
        self.assertEqual(repl_tags("4.37.0-rc1"), ["v4.37.0-rc1"])


class TestStopDaemon(unittest.TestCase):
    def test_a_daemon_left_as_a_zombie_counts_as_stopped(self) -> None:
        # In a container without an init process, nothing reaps the daemon once it exits.
        zombie = subprocess.Popen(["true"])
        try:
            while procinfo.running(zombie.pid):
                time.sleep(0.01)
            with tempfile.TemporaryDirectory() as d:
                (Path(d) / "daemon.pid").write_text(f"{zombie.pid}\n")
                t0 = time.monotonic()
                self.assertTrue(stop_daemon(Path(d), timeout=5.0))
                self.assertLess(time.monotonic() - t0, 1.0)
        finally:
            zombie.wait()

    def test_a_stale_pid_file_never_signals_the_process_that_got_the_pid(self) -> None:
        # The daemon is gone and an unrelated process now has its PID.
        other = subprocess.Popen(["sleep", "30"])
        try:
            with tempfile.TemporaryDirectory() as d:
                (Path(d) / "daemon.pid").write_text(f"{other.pid}\n")
                t0 = time.monotonic()
                self.assertTrue(stop_daemon(Path(d), timeout=5.0))
                self.assertLess(time.monotonic() - t0, 1.0)
                self.assertIsNone(other.poll(), "stop_daemon signaled a process that is not the daemon")
                self.assertFalse((Path(d) / "daemon.pid").exists())
        finally:
            other.kill()
            other.wait()

    def test_a_daemon_that_does_not_quit_is_killed(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            code = "import signal, time; signal.signal(signal.SIGTERM, signal.SIG_IGN); print('ready', flush=True); time.sleep(60)"
            hung = subprocess.Popen([sys.executable, "-c", code, "leanboost.session", "serve", "--session-dir", d],
                                    stdout=subprocess.PIPE, text=True)
            try:
                self.assertEqual(hung.stdout.readline().strip(), "ready")
                (Path(d) / "daemon.pid").write_text(f"{hung.pid}\n")
                self.assertTrue(stop_daemon(Path(d), timeout=0.3))
                self.assertEqual(hung.wait(timeout=5), -signal.SIGKILL)
            finally:
                hung.kill()
                hung.wait()
                hung.stdout.close()

    def test_a_daemon_that_stops_in_order_removes_its_pid_file(self) -> None:
        with tempfile.TemporaryDirectory() as d:
            sessions = Path(d) / "s"
            ensure_daemon(sessions, None)
            pid = int((sessions / "daemon.pid").read_text())
            self.assertTrue(stop_daemon(sessions, timeout=10.0))
            deadline = time.monotonic() + 10
            while (sessions / "daemon.pid").exists() and time.monotonic() < deadline:
                time.sleep(0.02)
            self.assertFalse((sessions / "daemon.pid").exists())
            self.assertIsNone(procinfo.cmdline(pid))


class TestEnsureDaemon(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.sessions = Path(tmp.name)
        self.addCleanup(stop_daemon, self.sessions, timeout=10.0)

    def test_a_daemon_started_from_other_code_is_replaced(self) -> None:
        # Answers as a leanboost 0.1.1 daemon does: `ping` carries no build, and later ops are unknown.
        srv = socket.socket(socket.AF_UNIX, socket.SOCK_STREAM)
        srv.bind(str(daemon_socket(self.sessions)))
        srv.listen(8)
        asked_to_quit = threading.Event()

        def serve() -> None:
            with srv:
                while not asked_to_quit.is_set():
                    conn, _ = srv.accept()
                    with conn:
                        op = json.loads(conn.recv(1 << 16))["op"]
                        known = op in ("ping", "quit")
                        res = {"ok": True, "pid": os.getpid()} if known else {"ok": False, "error": f"Unknown op: {op!r}"}
                        conn.sendall(json.dumps(res).encode() + b"\n")
                        if op == "quit":
                            asked_to_quit.set()

        threading.Thread(target=serve, daemon=True).start()
        sock = ensure_daemon(self.sessions, None)
        self.assertTrue(asked_to_quit.wait(5.0), "the old daemon was reused instead of stopped")
        self.assertNotEqual(_rpc(sock, {"op": "ping"}, 5.0)["pid"], os.getpid())

    def test_a_daemon_started_from_this_code_is_reused(self) -> None:
        sock = ensure_daemon(self.sessions, None)
        first = _rpc(sock, {"op": "ping"}, 5.0)["pid"]
        sock = ensure_daemon(self.sessions, None)
        self.assertEqual(_rpc(sock, {"op": "ping"}, 5.0)["pid"], first)


class TestStopDaemonWithoutPidfd(TestStopDaemon):
    """The same cases on a Python built without pidfd support, as uv's standalone builds are."""

    def setUp(self) -> None:
        for module, name in ((os, "pidfd_open"), (signal, "pidfd_send_signal")):
            patcher = patch.dict(module.__dict__)
            patcher.start()
            self.addCleanup(patcher.stop)
            module.__dict__.pop(name, None)
