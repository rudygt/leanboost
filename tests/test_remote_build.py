"""`lake build` on the remote server: the outputs land in the client's Lake cache, and its own build restores them."""

from __future__ import annotations

import concurrent.futures
import http.server
import io
import json
import os
import shutil
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

from leanboost import remote_build
from leanboost.remote_engine import RemoteEngine
from leanboost.remote_server import RemoteSessionHub, ThreadingUnixHTTPServer, make_handler
from leanboost.session import FileSessionPool, daemon_socket
from leanboost.toolchain import elan_home, find_lean_sysroot, lean_version

SYSROOT = find_lean_sysroot(None)
LAKE = str(SYSROOT / "bin" / "lake")


def git(root: Path, *args: str) -> str:
    return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", *args], cwd=root, check=True,
                          capture_output=True, text=True).stdout.strip()


class Pure(unittest.TestCase):
    def test_the_url_sent_has_no_credentials(self) -> None:
        for url in ("https://user:secret@example.org/a/b.git", "git@example.org:a/b.git", "ssh://git@example.org/a/b.git",
                    "https://example.org/a/b.git?token=secret"):
            self.assertEqual(remote_build.public_url(url), "https://example.org/a/b.git")
        with self.assertRaises(remote_build.BuildError):
            remote_build.public_url("/srv/project")

    def test_the_cache_of_a_project_from_its_artifact_url(self) -> None:
        self.assertEqual(remote_build.cache_endpoints("https://c.example.org/x/artifacts/Own/Repo/"),
                         {"artifacts": "https://c.example.org/x/artifacts", "revisions": "https://c.example.org/x/revisions",
                          "repo": "Own/Repo"})
        self.assertIsNone(remote_build.cache_endpoints("https://c.example.org/Own/Repo"))

    def test_only_source_paths_are_written(self) -> None:
        for bad in ("/etc/x", "../x", "a/../../x", ".git/hooks/post-checkout", ".lake/build/x", "a//b", ""):
            with self.assertRaises(ValueError):
                remote_build._safe_path(bad)
        self.assertEqual(remote_build._safe_path("A/B.lean"), "A/B.lean")

    def test_outputs_with_another_file_are_refused(self) -> None:
        buf = io.BytesIO()
        with tarfile.open(fileobj=buf, mode="w") as tar:
            entry = tarfile.TarInfo("../evil")
            entry.size = 1
            tar.addfile(entry, io.BytesIO(b"x"))
        with self.assertRaises(remote_build.BuildError):
            remote_build.install(buf.getvalue(), Path("/"), "/nonexistent/lake")


class RemoteBuild(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="lb-rb-", dir="/tmp")).resolve()  # a link on macOS
        self.addCleanup(shutil.rmtree, self.tmp, True)
        origin = self.tmp / "origin"
        (origin / "P").mkdir(parents=True)
        (origin / "lakefile.toml").write_text('name = "P"\ndefaultTargets = ["P"]\nplatformIndependent = true\n\n'
                                              '[[lean_lib]]\nname = "P"\nglobs = ["P.*"]\n')
        (origin / "lean-toolchain").write_text(f"{SYSROOT}\n")
        (origin / ".gitignore").write_text("/.lake\n/lake-manifest.json\n")
        (origin / "P" / "A.lean").write_text("def a := 1\n")
        (origin / "P" / "B.lean").write_text("import P.A\ndef b := a + 1\n")
        (origin / "P" / "Old.lean").write_text("def old := 0\n")
        git(origin, "init", "-q", "-b", "main")
        git(origin, "config", "uploadpack.allowFilter", "true")
        git(origin, "config", "uploadpack.allowAnySHA1InWant", "true")
        git(origin, "add", ".")
        git(origin, "commit", "-qm", "base")
        self.root = self.tmp / "client"
        subprocess.run(["git", "clone", "-q", f"file://{origin}", str(self.root)], check=True)
        self.origin, self.base = origin, git(origin, "rev-parse", "HEAD")
        env = mock.patch.dict(os.environ, {"LAKE_CACHE_DIR": str(self.tmp / "client-lake"), "LEANBOOST_REMOTE_ARTIFACTS": "",
                                           "PATH": f"{SYSROOT / 'bin'}:{os.environ['PATH']}"})
        env.start()
        self.addCleanup(env.stop)
        root = mock.patch.object(remote_build, "CACHE_ROOT", self.tmp / "client-cache")
        root.start()
        self.addCleanup(root.stop)
        os.environ.pop("LAKE_ARTIFACT_CACHE", None)
        limits = mock.patch.multiple(remote_build, MIN_FREE_DISK=0.0, DISK_STOP=0)  # whatever this machine has left
        limits.start()
        self.addCleanup(limits.stop)
        self.hub = RemoteSessionHub(self.tmp / "server", engine_mode="local")
        self.addCleanup(self.hub.close)
        resolve = mock.patch.object(self.hub.manifests, "resolve_sysroot", return_value=SYSROOT)
        resolve.start()
        self.addCleanup(resolve.stop)
        sock = self.sock = self.tmp / "s.sock"
        srv = ThreadingUnixHTTPServer(str(sock), make_handler(self.hub, [0.0], threading.Event()))
        threading.Thread(target=srv.serve_forever, daemon=True).start()
        self.addCleanup(srv.server_close)
        self.addCleanup(srv.shutdown)
        self.pool = FileSessionPool(root=self.root, engine=RemoteEngine(f"unix://{sock}"))
        self.addCleanup(self.pool.close)

    def lake(self, *targets: str) -> tuple[int, str]:
        res = subprocess.run([LAKE, "build", "--iofail", *targets], cwd=self.root, capture_output=True, text=True, check=False)
        return res.returncode, res.stdout + res.stderr

    def test_a_changed_checkout_is_built_there_and_restored_here(self) -> None:
        (self.root / "P" / "A.lean").write_text("def a := 5\n")
        (self.root / "P" / "New.lean").write_text("import P.B\ntheorem t : b = 6 := rfl\n")
        (self.root / "P" / "Old.lean").unlink()
        res = self.pool.remote_build(["+P.A", "+P.B", "+P.New"], self.base)
        self.assertTrue(res["ok"], res)
        self.assertEqual((res["rc"], res["built"], res["installed"]), (0, 3, 3), res)
        rc, out = self.lake("+P.A", "+P.B", "+P.New")
        self.assertEqual(rc, 0, out)
        self.assertNotIn("Built P.", out)
        (self.root / "P" / "New.lean").write_text("import P.B\ntheorem u : b = 6 := rfl\n")
        self.assertIn("Built P.New", self.lake("+P.New")[1])  # what a module compiled here looks like
        # The next build has its own files, not the last one's.
        git(self.root, "checkout", "-q", "--", ".")
        (self.root / "P" / "New.lean").write_text("import P.B\ntheorem t : b = 2 := rfl\n")
        res = self.pool.remote_build(["+P.New", "+P.Old"], self.base)
        self.assertEqual((res["ok"], res.get("rc")), (True, 0), res)

    def test_what_this_machine_compiled_is_not_compiled_again_there(self) -> None:
        (self.root / "P" / "A.lean").write_text("module\npublic def a := 5\n")
        (self.root / "P" / "New.lean").write_text("import P.B\ntheorem t : b = b := rfl\n")
        self.assertIn("Built P.B", self.lake("+P.A", "+P.B")[1])
        res = self.pool.remote_build(["+P.A", "+P.B", "+P.New"], self.base)
        self.assertEqual((res.get("rc"), res.get("sent"), res.get("built"), res.get("installed")), (0, 2, 1, 1), res)
        rc, out = self.lake("+P.A", "+P.B", "+P.New")
        self.assertEqual(rc, 0, out)
        self.assertNotIn("Built P.", out)
        # What the server compiled is not sent back to it, nor is anything from before the session.
        self.assertIsNone(remote_build.compiled_here(self.root, time.time() + 60))
        with tarfile.open(fileobj=io.BytesIO(remote_build.compiled_here(self.root, 0.0) or b"")) as tar:
            rows = tar.extractfile("outputs.jsonl").read().decode().splitlines()  # type: ignore[union-attr]
        self.assertEqual(len(rows), 3)  # the version, P.A and P.B

    def test_a_changed_module_is_compiled_there_even_when_an_old_one_was_sent(self) -> None:
        (self.root / "P" / "A.lean").write_text("def a := 5\n")
        self.lake("+P.A", "+P.B")
        (self.root / "P" / "A.lean").write_text("def a := 6\n")
        res = self.pool.remote_build(["+P.A", "+P.B"], self.base)
        self.assertEqual((res.get("rc"), res.get("built"), res.get("installed")), (0, 2, 2), res)

    def test_compiled_modules_that_cannot_be_used_are_left_out(self) -> None:
        (self.root / "P" / "A.lean").write_text("def a := 5\n")
        with mock.patch.object(remote_build, "compiled_here", return_value=b"not an archive"):
            res = self.pool.remote_build(["+P.A"], self.base)
        self.assertEqual((res.get("rc"), res.get("sent"), res.get("built")), (0, 0, 1), res)

    def test_what_compiled_comes_back_when_a_module_fails(self) -> None:
        (self.root / "P" / "A.lean").write_text("def a := 5\n")
        (self.root / "P" / "Bad.lean").write_text("import P.B\ntheorem t : b = 7 := rfl\n")
        res = self.pool.remote_build(["+P.A", "+P.B", "+P.Bad"], self.base)
        self.assertTrue(res["ok"], res)
        self.assertNotEqual(res["rc"], 0)
        self.assertEqual(res["installed"], 2, res)
        self.assertIn("P.Bad", res["log"])
        self.assertEqual(res["failed"], ["P.Bad"], res)
        self.assertIn("Bad.lean:2:", res["messages"])
        self.assertNotIn("trace: ", res["messages"])
        self.assertNotIn("P.B ", res["messages"])
        rc, out = self.lake("+P.A", "+P.B", "+P.Bad")
        self.assertNotEqual(rc, 0)  # the client's own verdict, with Lean's message
        self.assertIn("Bad.lean:2:", out)
        self.assertNotIn("Built P.B", out)

    def test_published_outputs_are_looked_up_under_the_toolchains_name(self) -> None:
        asked: list[str] = []

        class Cache(http.server.BaseHTTPRequestHandler):
            def do_GET(self) -> None:
                asked.append(self.path)
                self.send_error(404)

            def log_message(self, *_: object) -> None:
                pass

        srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Cache)
        threading.Thread(target=srv.serve_forever, daemon=True).start()
        self.addCleanup(srv.server_close)
        self.addCleanup(srv.shutdown)
        name = f"leanprover/lean4:v{lean_version(SYSROOT)}"
        (self.root / "lean-toolchain").write_text(name + "\n")
        url = f"http://127.0.0.1:{srv.server_port}/artifacts/Own/Repo"
        with mock.patch.dict(os.environ, {"LEANBOOST_REMOTE_ARTIFACTS": url}):
            res = self.pool.remote_build(["+P.A"], self.base)
        self.assertIn("cache get failed", res["error"])  # nothing is published there: no build of the whole project
        self.assertTrue(asked)
        for path in asked:
            self.assertIn(f"/revisions/Own/Repo/tc/{name.replace('/', '--').replace(':', '---')}/", path)

    def test_a_build_nobody_waits_for_is_stopped(self) -> None:
        (self.root / "P" / "Slow.lean").write_text("#eval IO.sleep 60000\n")
        req = remote_build.build_request(self.root, ["+P.Slow"], self.base)
        with mock.patch.object(remote_build, "CLIENT_GONE_S", 3.0):
            code, _ = self.hub.builds.start(req)
            self.assertEqual(code, 200)
            self.assertEqual(self.hub.builds.start(req)[0], 409)
            job = self.hub.builds._job
            began = time.monotonic()
            self.assertTrue(job.done.wait(30.0))
            self.assertLess(time.monotonic() - began, 25.0)
        self.assertIn("client is gone", job.result["error"])
        self.assertFalse(self.hub.is_busy())

    def test_a_build_stops_before_memory_runs_out(self) -> None:
        (self.root / "P" / "Slow.lean").write_text("#eval IO.sleep 60000\n")
        with mock.patch.object(remote_build, "memory_used", return_value=0.97):
            res = self.pool.remote_build(["+P.Slow"], self.base)
        self.assertFalse(res["ok"])
        self.assertIn("memory", res["error"])

    def test_a_session_without_a_server_says_so(self) -> None:
        self.pool.engine = mock.Mock(spec=["close"])
        self.assertIn("no remote server", self.pool.remote_build(["+P.A"], self.base)["error"])

    def daemon(self) -> Path:
        """A session daemon of the checkout whose engine is the server."""
        session = self.tmp / "session"
        env = {**os.environ, "LEANBOOST_ENGINE": "remote", "LEANBOOST_REMOTE": f"unix://{self.sock}"}
        proc = subprocess.Popen([sys.executable, "-m", "leanboost.session", "serve", "--session-dir", str(session), "--root",
                                 str(self.root)], env=env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        self.addCleanup(proc.wait)
        self.addCleanup(proc.terminate)
        deadline = time.monotonic() + 30
        while not daemon_socket(session).exists():
            self.assertLess(time.monotonic(), deadline)
            time.sleep(0.05)
        return session

    def name_the_toolchain(self) -> None:
        """A check finds the toolchain by its name, as elan installs it."""
        name = f"leanprover/lean4:v{lean_version(SYSROOT)}"
        if not (elan_home() / "toolchains" / name.replace("/", "--").replace(":", "---")).is_dir():
            self.skipTest(f"{name} is not installed")
        (self.root / "lean-toolchain").write_text(name + "\n")

    def request(self, session: Path, target: str) -> subprocess.Popen[str]:
        """A client of the daemon that asks for a build, as a process of its own that can be killed."""
        code = ("import json, sys; from pathlib import Path; from leanboost.session import session_rpc; "
                "print(json.dumps(session_rpc(Path(sys.argv[1]), {'op': 'build', 'targets': [sys.argv[2]], 'base': sys.argv[3]}, 90.0)))")
        return subprocess.Popen([sys.executable, "-c", code, str(session), target, self.base], stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, text=True)

    def test_a_check_has_edited_imports_compiled_on_the_server(self) -> None:
        self.name_the_toolchain()
        use = self.root / "P" / "Use.lean"
        use.write_text("import P.B\ntheorem t : b = 6 := rfl\n")
        self.lake("+P.B")
        (self.root / "P" / "A.lean").write_text("def a := 5\n")
        built = []
        real = self.pool.remote_build

        def there(*args: object, **kwargs: object) -> dict:
            built.append(real(*args, **kwargs))  # type: ignore[arg-type]
            return built[-1]

        with mock.patch.object(self.pool, "remote_build", there):
            res = self.pool.check(use)
            self.assertEqual((res["ok"], res["diagnostics"]), (True, []), res)
            self.assertEqual([(r["rc"], r["built"]) for r in built], [(0, 2)])
            self.assertNotIn("Built P.", self.lake("+P.B")[1])
            self.assertEqual(self.pool.check(use)["diagnostics"], [])
            self.assertEqual(len(built), 1)  # nothing changed since
            shutil.rmtree(self.root / ".lake" / "build")
            self.assertEqual(self.pool.check(use)["diagnostics"], [])
            self.assertEqual(len(built), 1)  # Lake here restores it
            (self.root / "P" / "A.lean").write_text("def a := nope\n")
            res = self.pool.check(use)
        self.assertIn("P/A.lean:1:", res["error"])  # Lean's message, from Lake here
        self.assertFalse(res["ok"])

    def test_files_checked_together_have_their_imports_compiled_in_one_build(self) -> None:
        self.name_the_toolchain()
        uses = [self.root / "P" / f"Use{i}.lean" for i in (1, 2)]
        for use, imports in zip(uses, ("import P.B", "import P.B\nimport P.A"), strict=True):
            use.write_text(f"{imports}\ntheorem t : b = 6 := rfl\n")
        self.lake("+P.B")
        for use in uses:
            self.assertFalse(self.pool.check(use)["ok"])
        (self.root / "P" / "A.lean").write_text("def a := 5\n")
        with mock.patch.object(self.pool, "remote_build", wraps=self.pool.remote_build) as there:
            self.assertTrue(self.pool.build_imports(uses)["ok"])
            for use in uses:
                self.assertEqual(self.pool.check(use)["diagnostics"], [])
            there.assert_called_once()
            self.assertEqual(self.pool.build_imports(uses), {"ok": True, "built": 0})  # nothing changed since
            there.assert_called_once()
            (self.root / "P" / "A.lean").write_text("def a := nope\n")
            self.assertFalse(self.pool.build_imports(uses)["ok"])
            self.assertIn("P/A.lean:1:", self.pool.check(uses[0])["error"])  # its own check says so

    def test_during_a_merge_the_merged_branch_is_no_change_to_send(self) -> None:
        def git(*args: str) -> str:
            return subprocess.run(["git", "-c", "user.name=t", "-c", "user.email=t@example.invalid", *args], cwd=self.root,
                                  check=True, capture_output=True, text=True).stdout.strip()

        git("checkout", "-q", "--detach", self.base)
        (self.root / "P" / "Theirs.lean").write_text("def theirs := 1\n")
        git("add", "P/Theirs.lean")
        git("commit", "-qm", "theirs")
        theirs = git("rev-parse", "HEAD")
        for ref in ("refs/remotes/origin/HEAD", "refs/remotes/origin/main", "refs/remotes/origin/master"):
            git("update-ref", "--no-deref", ref, theirs)
        git("checkout", "-q", "--detach", self.base)
        (self.root / "P" / "Ours.lean").write_text("def ours := 1\n")
        git("add", "P/Ours.lean")
        git("commit", "-qm", "ours")
        self.assertEqual(remote_build.public_base(self.root), self.base)
        git("merge", "-q", "--no-commit", "--no-ff", theirs)
        self.assertEqual(remote_build.public_base(self.root), theirs)
        self.assertEqual(list(remote_build.changed_files(self.root, theirs)), ["P/Ours.lean"])
        git("commit", "-qm", "merged")
        self.assertEqual(remote_build.public_base(self.root), theirs)

    def test_a_check_builds_here_when_the_server_cannot(self) -> None:
        self.name_the_toolchain()
        use = self.root / "P" / "Use.lean"
        use.write_text("import P.B\ntheorem t : b = 6 := rfl\n")
        self.lake("+P.B")
        (self.root / "P" / "A.lean").write_text("def a := 5\n")
        with mock.patch.object(remote_build, "remote_build", side_effect=remote_build.BuildError("full")) as there:
            self.assertEqual(self.pool.check(use)["diagnostics"], [])
        there.assert_called_once()

    def test_a_killed_build_stops_there_and_the_next_one_waits_for_its_turn(self) -> None:
        daemon = self.daemon()
        (self.root / "P" / "Slow.lean").write_text("#eval IO.sleep 60000\n")
        slow = self.request(daemon, "+P.Slow")
        deadline = time.monotonic() + 30
        while not (self.hub.builds.busy() and self.hub.builds._job.phase == "building"):
            self.assertLess(time.monotonic(), deadline)
            time.sleep(0.05)
        (self.root / "P" / "Slow.lean").unlink()
        (self.root / "P" / "A.lean").write_text("def a := 5\n")
        with concurrent.futures.ThreadPoolExecutor() as ex:
            waiting = ex.submit(self.pool.remote_build, ["+P.A"], self.base)  # of another session
            queued = self.request(daemon, "+P.A")
            time.sleep(1.0)
            self.assertFalse(waiting.done())
            slow.kill()
            slow.communicate()
            out = queued.communicate(timeout=30)[0]
            self.assertEqual(waiting.result(timeout=30).get("rc"), 0)
        self.assertEqual(json.loads(out).get("rc"), 0, out)

    def test_checks_run_on_the_server_after_the_build(self) -> None:
        (self.root / "P" / "A.lean").write_text("def a := 5\n")
        script = 'cat P/A.lean "$1"; echo "$PWD $KEPT"; lean --version | cut -c1-4; date +%s%N; sleep 1; date +%s%N; exit $2'
        commands = [{"name": name, "argv": ["sh", "{scripts}/lint/c.sh", "{scripts}/names", rc], "env": {"KEPT": "{cache}/x"}}
                    for name, rc in (("one", "0"), ("two", "3"))]
        checks = {"scripts": {"lint/c.sh": script, "names": "P.A\n"}, "commands": commands}
        res = self.pool.remote_build(["+P.B"], self.base, checks=checks)
        self.assertEqual((res["ok"], res["rc"], res["installed"]), (True, 0, 0), res)
        self.assertEqual([(c["name"], c["rc"]) for c in res["checks"]], [("one", 0), ("two", 3)])
        spans = []
        for check in res["checks"]:
            source, name, where, lean, start, end = check["output"].splitlines()
            self.assertEqual((source, name, lean), ("def a := 5", "P.A", "Lean"))
            self.assertEqual(where.split()[0], str(self.root))  # paths are the client's
            spans.append((int(start), int(end)))
        self.assertLess(max(s for s, _ in spans), min(e for _, e in spans))  # at the same time
        self.assertEqual([p.name for p in self.hub.builds.root.glob("checks-*")], [])
        (self.root / "P" / "A.lean").write_text("def a : Nat := true\n")
        res = self.pool.remote_build(["+P.B"], self.base, checks=checks)
        self.assertNotEqual(res["rc"], 0)
        self.assertNotIn("checks", res)
        for bad in ({"commands": []}, {"commands": [{"name": "x", "argv": []}]}, {**checks, "scripts": {"../x": ""}}):
            self.assertFalse(self.pool.remote_build(["+P.B"], self.base, checks=bad)["ok"], bad)

    def check(self, *commands: dict, **kw) -> dict:
        res = self.pool.remote_build(["+P.A"], self.base, checks={"commands": list(commands)}, **kw)
        return {c["name"]: c for c in res.get("checks", [])} or res

    def test_paths_of_a_server_folder_behind_a_symlink_are_the_clients_too(self) -> None:
        (self.tmp / "link").symlink_to(self.tmp / "server")
        self.hub.builds.root = self.tmp / "link" / "builds"
        out = self.check({"name": "x", "argv": ["sh", "-c", "pwd -P; echo {root}/P"]})["x"]["output"]
        self.assertEqual(out.split(), [str(self.root), f"{self.root}/P"])

    def test_a_server_that_ignores_checks_is_an_error(self) -> None:
        with mock.patch.object(remote_build, "_valid_checks", return_value=None):  # as one from before checks
            res = self.check({"name": "x", "argv": ["true"]})
        self.assertFalse(res["ok"])
        self.assertIn("did not run the checks", res["error"])

    def test_a_check_that_cannot_run_or_hangs_leaves_the_others_their_results(self) -> None:
        began = time.monotonic()
        res = self.check({"name": "gone", "argv": ["/nonexistent/lint"]}, {"name": "fine", "argv": ["echo", "fine"]},
                         {"name": "stuck", "argv": ["sh", "-c", "echo started; sleep 300"], "timeout": 1})
        self.assertLess(time.monotonic() - began, 60)
        self.assertEqual((res["fine"]["rc"], res["fine"]["output"]), (0, "fine\n"))
        self.assertNotIn("error", res["fine"])
        self.assertEqual((res["gone"]["rc"], res["stuck"]["rc"]), (None, None))
        self.assertIn("/nonexistent/lint", res["gone"]["error"])
        self.assertIn("not finished after 1 s", res["stuck"]["error"])
        self.assertEqual(res["stuck"]["output"], "started\n")

    def test_the_servers_environment_does_not_reach_a_build(self) -> None:
        with mock.patch.dict(os.environ, {"LEANBOOST_REMOTE_TOKEN": "s3cret", "AWS_SECRET_ACCESS_KEY": "s3cret", "https_proxy": "http://p"}):
            out = self.check({"name": "env", "argv": ["env"], "env": {"OWN": "1"}})["env"]["output"]
        self.assertNotIn("s3cret", out)
        for name in ("PATH=", "HOME=", "https_proxy=", "OWN=", "ELAN_TOOLCHAIN="):
            self.assertIn(name, out)

    @unittest.skipUnless(sys.platform == "linux" and os.getuid(), "reads /proc as an ordinary user")
    def test_the_token_cannot_be_read_from_the_server_process(self) -> None:
        code = "import os; from leanboost import remote_server as r; r._hide_token(); print(sorted(k for k in os.environ if k.startswith('LEANBOOST_REMOTE_TOKEN')), flush=True); input()"
        with subprocess.Popen([sys.executable, "-c", code], env={**os.environ, "LEANBOOST_REMOTE_TOKEN": "s3cret"}, text=True,
                              stdin=subprocess.PIPE, stdout=subprocess.PIPE) as proc:
            self.assertEqual(proc.stdout.readline(), "[]\n")
            with self.assertRaises(PermissionError):
                Path(f"/proc/{proc.pid}/environ").read_bytes()
            proc.communicate("\n")

    def idle(self) -> None:
        """Wait for the end of the last build's thread, which trims after the answer."""
        for thread in threading.enumerate():
            if thread.name == "remote-build":
                thread.join(30)

    def test_the_limit_counts_everything_and_other_clients_go_first(self) -> None:
        builds = self.hub.builds
        self.check({"name": "x", "argv": ["sh", "-c", "head -c 9000000 /dev/zero > {cache}/big"]})
        self.idle()
        mine = builds._job.req["client"]
        ws, other = builds._workspace(builds._job.req["url"], mine), builds.root / ("0" * 16)
        self.assertTrue((ws / "checks" / "big").is_file())
        other.mkdir()
        (other / "big").write_bytes(bytes(9000000))
        with mock.patch.object(remote_build, "MAX_MIB", 12), mock.patch.object(remote_build, "MIN_FREE_DISK", 0.0):
            self.check({"name": "x", "argv": ["true"]})
            self.idle()
            self.assertEqual((other.exists(), (ws / "checks" / "big").exists(), (ws / "lake").exists()), (False, True, True))
            with (ws / "checks" / "big").open("ab") as f:
                f.write(bytes(9000000))
            self.check({"name": "x", "argv": ["true"]})
            self.idle()
            self.assertEqual(((ws / "checks").exists(), (ws / "lake").exists(), (ws / "src" / ".git").exists()), (False, False, True))
            self.assertEqual(list(builds.root.glob(".trash-*")), [])
            self.assertTrue(self.pool.remote_build(["+P.A"], self.base)["ok"])  # and it builds again

    def test_over_the_limit_nothing_compiled_is_lost(self) -> None:
        builds = self.hub.builds
        (self.root / "P" / "A.lean").write_text("def a := 5\n")
        self.assertEqual(self.pool.remote_build(["+P.A", "+P.B"], self.base)["built"], 2)
        self.idle()
        ws = builds._workspace(builds._job.req["url"], builds._job.req["client"])
        files = lambda: {f.name for f in (ws / "lake" / "artifacts").iterdir()}  # noqa: E731
        archives = {f for f in files() if f.endswith(".ltar")}
        self.assertLess(len(archives), len(files()))
        for _ in range(2):  # the second time from entries that name their archive themselves
            sizes = iter([10**9, 0, 0])  # KiB before and after: over the limit once
            with mock.patch.object(remote_build.subprocess, "run", side_effect=lambda *a, **kw: subprocess.CompletedProcess(a, 0, f"{next(sizes)} x", "")), \
                    mock.patch.object(remote_build, "MIN_FREE_DISK", 0.0):
                builds._trim(ws)
            self.assertEqual(files(), archives)
            self.assertFalse((ws / "src" / ".lake" / "build").exists())
            self.assertEqual(list(builds.root.glob(".trash-*")), [])
            res = self.pool.remote_build(["+P.A", "+P.B"], self.base)
            self.assertEqual((res.get("rc"), res.get("built"), res.get("installed")), (0, 0, 2), res)
            self.idle()
            self.assertLess(len(archives), len(files()))
        rc, out = self.lake("+P.A", "+P.B")
        self.assertEqual(rc, 0, out)
        self.assertNotIn("Built P.", out)

    def test_a_module_without_its_archive_keeps_its_files(self) -> None:
        builds = self.hub.builds
        (self.root / "P" / "A.lean").write_text("def a := 5\n")
        self.pool.remote_build(["+P.A", "+P.B"], self.base)
        self.idle()
        ws = builds._workspace(builds._job.req["url"], builds._job.req["client"])
        artifacts = ws / "lake" / "artifacts"
        next(artifacts.glob("*.ltar")).unlink()
        before = {f.name for f in artifacts.iterdir()}
        self.assertTrue(builds._keep_archives_only(ws))
        left = {f.name for f in artifacts.iterdir()}
        self.assertTrue(any(f.endswith(".olean") for f in left) and left < before, left)
        self.assertEqual(self.pool.remote_build(["+P.A", "+P.B"], self.base)["built"], 0)
        self.idle()
        with mock.patch.object(builds, "busy", return_value=True):  # Lake runs: nothing is touched
            now = {f.name for f in artifacts.iterdir()}
            self.assertFalse(builds._keep_archives_only(ws))
            self.assertEqual({f.name for f in artifacts.iterdir()}, now)

    def test_a_build_makes_room_on_a_full_disk_and_goes_on(self) -> None:
        builds = self.hub.builds
        (self.root / "P" / "A.lean").write_text("def a := 5\n")
        self.pool.remote_build(["+P.A", "+P.B"], self.base)
        self.idle()
        ws = builds._workspace(builds._job.req["url"], builds._job.req["client"])
        unpacked = {f.name for f in (ws / "lake" / "artifacts").iterdir() if not f.name.endswith(".ltar")}
        (self.root / "P" / "New.lean").write_text("import P.B\ntheorem t : b = 6 := rfl\n")
        (self.root / "P" / "Slow.lean").write_text("import P.New\n#eval IO.sleep 3000\n")
        real, left = builds._keep_archives_only, []

        def usage(path):  # full once New is compiled, until there is room
            new = (ws / "src" / ".lake" / "build" / "lib" / "lean" / "P" / "New.trace").is_file()
            return SimpleNamespace(total=1 << 40, free=0 if new and not left else 1 << 40)

        def room(ws, during=None):
            self.assertTrue(real(ws, during=during))
            left.append({f.name for f in (ws / "lake" / "artifacts").iterdir()})
            return True

        with mock.patch.object(builds, "_keep_archives_only", room), mock.patch.object(remote_build.shutil, "disk_usage", usage), \
                mock.patch.object(remote_build, "DISK_STOP", 1 << 30):
            res = self.pool.remote_build(["+P.A", "+P.B", "+P.New", "+P.Slow"], self.base)
            self.idle()
        self.assertEqual((res.get("ok"), res.get("rc"), res.get("built"), res.get("installed")), (True, 0, 2, 4), res)
        self.assertEqual(len(left), 1)
        self.assertFalse(unpacked & left[0])
        rc, out = self.lake("+P.A", "+P.B", "+P.New", "+P.Slow")
        self.assertEqual(rc, 0, out)
        self.assertNotIn("Built P.", out)

    def test_a_build_that_was_cut_off_is_an_error(self) -> None:
        command = self.hub.builds._command

        def cut_off(job, cmd, **kw):
            rc = command(job, cmd, **kw)
            if cmd[1] == "build":
                Path(cmd[cmd.index("-o") + 1]).unlink()
                return 1
            return rc

        with mock.patch.object(self.hub.builds, "_command", cut_off):
            res = self.pool.remote_build(["+P.A"], self.base)
        self.assertFalse(res["ok"], res)
        self.assertIn("ended early", res["error"])
        (self.root / "P" / "Slow.lean").write_text("#eval IO.sleep 60000\n")
        with mock.patch.object(remote_build, "DISK_STOP", 1 << 62):  # no room can be made
            res = self.pool.remote_build(["+P.Slow"], self.base)
        self.assertFalse(res["ok"], res)
        self.assertIn("disk is full", res["error"])

    def test_a_client_never_gets_what_another_one_sent_or_built(self) -> None:
        (self.root / "P" / "A.lean").write_text("def a := 5\n")
        self.assertEqual(self.pool.remote_build(["+P.A"], self.base)["built"], 1)
        self.assertEqual(self.pool.remote_build(["+P.A"], self.base)["built"], 0)
        with mock.patch.object(remote_build, "client_id", return_value="b" * 32):
            self.assertEqual(self.pool.remote_build(["+P.A"], self.base)["built"], 1)

    def test_a_result_stays_until_its_client_has_it(self) -> None:
        builds = self.hub.builds
        jobs = []
        for text in ("def a := 5\n", "def a := 6\n"):  # the second starts before the first one's client asks again
            (self.root / "P" / "A.lean").write_text(text)
            code, res = builds.start(remote_build.build_request(self.root, ["+P.A"], self.base))
            self.assertEqual(code, 200, res)
            self.assertTrue(builds._job.done.wait(60))
            jobs.append(res["id"])
        self.assertEqual([builds.status(j, 0)["modules"] for j in jobs], [1, 1])
        self.assertNotEqual(*(builds.outputs(j) for j in jobs))
        self.idle()
        with mock.patch.object(remote_build, "RESULT_KEPT_S", -1.0):
            builds.start(remote_build.build_request(self.root, ["+P.A"], self.base))
        self.assertRaises(ValueError, builds.status, jobs[0], 0)
        self.assertTrue(builds._job.done.wait(60))
        self.assertLessEqual(len(list(builds.root.glob("outputs*.tar"))), 1)

    def test_modules_sent_by_two_clients_do_not_replace_each_other(self) -> None:
        keys = [self.hub.builds.compiled(data)["compiled"] for data in (b"one", b"two")]
        self.assertEqual([self.hub.builds._compiled[k] for k in keys], [b"one", b"two"])
