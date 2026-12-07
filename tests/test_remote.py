"""Tests for deferred-header socket workers, CAS `.olean` sync, Kimina routes, and `RemoteEngine`."""

from __future__ import annotations

import hashlib
import json
import os
import shutil
import subprocess
import tempfile
import threading
import time
import unittest
from pathlib import Path
from typing import Any
from unittest.mock import patch

from leanboost.engine import WorkerSpec
from leanboost.firecracker_engine import UnixHTTPConnection, UnixSocketEngine, merge_diff_sparse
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
            (proj / "Pkg/Leaf.lean").write_text("import Mathlib\ndef leaf := 1\n")
            (proj / "Pkg/Mid.lean").write_text("import Pkg.Leaf\ndef mid := leaf\n")
            (proj / "Pkg/Unrelated.lean").write_text("def unrelated := 99\n")
            for name in ("Leaf", "Mid", "Unrelated"):
                (plib / f"{name}.olean").write_bytes(f"olean-{name}".encode())
                (plib / f"{name}.olean.private").write_bytes(f"priv-{name}".encode())

            sysroot = Path(td) / "sysroot"
            (sysroot / "bin").mkdir(parents=True)
            spec = WorkerSpec(
                sysroot=sysroot,
                lean_path=(str(proj / ".lake/build/lib/lean"), str(mlib)),
                header_src="import Mathlib\nimport Pkg.Mid\n",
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
                ["Pkg/Leaf.olean", "Pkg/Leaf.olean.private", "Pkg/Mid.olean", "Pkg/Mid.olean.private"],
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

    def test_remote_daemon_build_replaces_daemon_when_explicit_engine_differs(self) -> None:
        fake_health = {"ok": True, "build": BUILD_ID, "engine": "unix_socket"}
        with patch("leanboost.remote_server._remote_http", return_value=fake_health):
            self.assertEqual(_remote_daemon_build(Path("/tmp/x.sock"), "auto"), BUILD_ID)
            self.assertEqual(_remote_daemon_build(Path("/tmp/x.sock"), "unix_socket"), BUILD_ID)
            self.assertNotEqual(_remote_daemon_build(Path("/tmp/x.sock"), "firecracker"), BUILD_ID)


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
            removed = eng.prune_context_snapshots(keep=snaps[2])
            self.assertEqual(removed, 1)
            self.assertTrue(pre.is_dir(), "preimport snapshot must never be pruned")
            self.assertTrue(snaps[0].is_dir(), "recently touched ctx-oldest must be kept")
            self.assertFalse(snaps[1].is_dir(), "least recently used ctx-middle must be pruned")
            self.assertTrue(snaps[2].is_dir(), "kept ctx-newest must remain")
            self.assertEqual(eng.context_snapshot_count(), 2)

    def test_ensure_daemon_respects_no_start_and_never_downgrades_remote_daemon(self) -> None:
        import socket

        from leanboost.session import ensure_daemon

        with tempfile.TemporaryDirectory(prefix="leanboost-guard-") as td:
            sdir = Path(td)
            sock_path = sdir / "session.sock"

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

            # 2. Stub remote daemon with stale build id must NOT be replaced by a scrubbed client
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

            old_eng = os.environ.pop("LEANBOOST_ENGINE", None)
            try:
                got = ensure_daemon(sdir, None)
                self.assertEqual(got, sock_path)
                os.environ["LEANBOOST_SESSION_NO_START"] = "1"
                self.assertEqual(ensure_daemon(sdir, None), sock_path)
            finally:
                os.environ.pop("LEANBOOST_SESSION_NO_START", None)
                if old_eng is not None:
                    os.environ["LEANBOOST_ENGINE"] = old_eng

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


if __name__ == "__main__":
    unittest.main()
