"""`leanboost.artifacts`: a remote server takes a project's built files from its Lake cache."""

from __future__ import annotations

import hashlib
import http.server
import json
import os
import shutil
import subprocess
import tempfile
import threading
import unittest
from pathlib import Path
from typing import Any

from leanboost import artifacts
from leanboost.remote_server import CASStore
from leanboost.toolchain import find_lean_sysroot


def _leantar() -> Path | None:
    try:
        path = find_lean_sysroot() / "bin" / "leantar"
    except Exception:
        return None
    return path if path.is_file() else None


def _sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class TestArtifacts(unittest.TestCase):
    def setUp(self) -> None:
        self.tmp = Path(tempfile.mkdtemp(prefix="test-leanboost-artifacts-"))
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.lib = self.tmp / "lib"
        (self.lib / "Pkg").mkdir(parents=True)

    def _module(self, name: str, dep_hash: str, outputs: dict[str, Any] | None = None) -> dict[str, Path]:
        """A built module's files, by digest."""
        files = {}
        for suffix in (".olean", ".olean.private", ".ir"):
            p = self.lib / "Pkg" / f"{name}{suffix}"
            p.write_bytes(f"{name}{suffix} ".encode() * 50)
            files[_sha(p.read_bytes())] = p
        (self.lib / "Pkg" / f"{name}.trace").write_text(json.dumps(
            {"schemaVersion": "2025-09-10", "depHash": dep_hash, "outputs": outputs or {}}))
        return files

    def test_archives_come_from_the_trace_or_the_newest_revision_map(self) -> None:
        maps = self.tmp / "cache/revisions/Pkg"
        maps.mkdir(parents=True)
        (maps / "old.jsonl").write_text('"2026-03-17"\n["%s","%s.ltar"]\n' % ("a" * 16, "1" * 16))
        (maps / "new.jsonl").write_text('"2026-03-17"\n["%s","%s.ltar"]\n' % ("b" * 16, "2" * 16))
        os.utime(maps / "old.jsonl", (1, 1))
        files = {**self._module("A", "a" * 16), **self._module("B", "b" * 16),
                 **self._module("C", "c" * 16, {"l": "3" * 16 + ".ltar"}), **self._module("BuiltHere", "d" * 16)}
        got = artifacts.archives_for(files, [self.tmp / "nowhere", self.tmp / "cache/revisions"])
        self.assertEqual({(a["archive"][0], a["dep_hash"][0], len(a["sha256"])) for a in got},
                         {("1", "a", 3), ("2", "b", 3), ("3", "c", 3)})

    def test_a_request_that_names_no_cache_or_no_archive_is_refused(self) -> None:
        ok = {"archive": "1" * 16, "dep_hash": "a" * 16, "sha256": []}
        for url, archives in (("http://example.invalid/x", [ok]), ("file:///etc", [ok]),
                              ("https://example.invalid", [{**ok, "archive": "../../x"}]),
                              ("https://example.invalid", [ok] * (artifacts.MAX_ARCHIVES + 1))):
            with self.assertRaises(ValueError, msg=url):
                list(artifacts.fetch(url, archives, leantar=Path("/bin/true"), work=self.tmp))

    @unittest.skipUnless(_leantar(), "this Lean has no leantar")
    def test_the_server_stores_only_files_with_a_digest_it_was_asked_for(self) -> None:
        leantar = _leantar()
        assert leantar is not None
        web = self.tmp / "web"
        web.mkdir()
        files = {n: self._module(n, h * 16) for n, h in (("A", "a"), ("Stale", "b"), ("Gone", "c"))}
        for name, archive in (("A", "1"), ("Stale", "2")):
            subprocess.run([str(leantar), "-C", str(self.lib), str(web / f"{archive * 16}.art"), f"Pkg/{name}.trace",
                            *(f"Pkg/{name}{s}" for s in (".olean", ".olean.private", ".ir"))], check=True, cwd=self.lib)

        class Quiet(http.server.SimpleHTTPRequestHandler):
            def __init__(self, *args: Any) -> None:
                super().__init__(*args, directory=str(web))

            def log_message(self, format: str, *args: Any) -> None:
                pass

        srv = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Quiet)
        threading.Thread(target=srv.serve_forever, daemon=True).start()
        self.addCleanup(srv.server_close)
        self.addCleanup(srv.shutdown)
        changed = _sha(b"the client built this one again")
        asked = [{"archive": "1" * 16, "dep_hash": "a" * 16, "sha256": list(files["A"])},
                 {"archive": "2" * 16, "dep_hash": "b" * 16, "sha256": [changed]},
                 {"archive": "3" * 16, "dep_hash": "c" * 16, "sha256": list(files["Gone"])}]
        cas = CASStore(self.tmp / "state")
        stored = cas.fetch(f"http://127.0.0.1:{srv.server_port}", asked, leantar)
        self.assertEqual(sorted(stored), sorted(files["A"]))
        self.assertEqual(cas.missing([*files["A"], changed, *files["Gone"]]), [changed, *files["Gone"]])
        for sha, path in files["A"].items():
            self.assertEqual(cas.path_for(sha).read_bytes(), path.read_bytes())
        self.assertEqual([p.name for p in cas.objs_dir.iterdir() if p.name.startswith(".")], [])


if __name__ == "__main__":
    unittest.main()
