"""Clients that start together on an empty cache: one builds the REPL and the worker, the others wait for it."""

from __future__ import annotations

import os
import tempfile
import threading
import time
import unittest
from pathlib import Path
from typing import Any
from unittest.mock import patch

from leanboost import local_engine
from leanboost.local_engine import ensure_repl, ensure_session_binary

# Like Lake, it makes the object directory first and links the executable last. It stops in between until
# `$FAKE/go` exists.
FAKE_LAKE = """#!/bin/sh
echo run >> "$FAKE/runs"
mkdir -p .lake/build/ir/REPL .lake/build/lib/lean .lake/build/bin
echo a > .lake/build/ir/REPL/A.c.o.export
touch "$FAKE/partial"
while [ ! -e "$FAKE/go" ]; do sleep 0.01; done
echo b > .lake/build/ir/REPL/B.c.o.export
echo exe > .lake/build/bin/repl
"""


def _script(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(text)
    path.chmod(0o755)


class TestFirstBuild(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.sysroot, self.cache = self.base / "toolchain", self.base / "repl"
        _script(self.sysroot / "bin" / "lean", "#!/bin/sh\necho 'Lean (version 4.37.0, Release)'\n")
        _script(self.sysroot / "bin" / "lake", FAKE_LAKE)
        self.repl = self.cache / "v4.37.0"
        self.repl.mkdir(parents=True)
        (self.repl / "lakefile.toml").write_text('name = "REPL"\n')  # cloned already: no network here
        env = patch.dict(os.environ, {"FAKE": str(self.base)})
        env.start()
        self.addCleanup(env.stop)
        os.environ.pop("LEANBOOST_REPL_DIR", None)

    def _objects(self) -> list[str]:
        return sorted(p.name for p in (self.repl / ".lake" / "build" / "ir" / "REPL").glob("*.export"))

    def _runs(self) -> int:
        return len((self.base / "runs").read_text().splitlines())

    def test_a_client_that_arrives_during_the_repl_build_waits_for_it(self) -> None:
        # The bug: the object directory exists from the start of the build, and counted as a finished one. The
        # second client linked the worker with the objects there were, and failed on undefined symbols.
        seen: list[list[str]] = []

        def client() -> None:
            ensure_repl(self.sysroot, cache_dir=self.cache)
            seen.append(self._objects())

        first, second = threading.Thread(target=client), threading.Thread(target=client)
        first.start()
        try:
            deadline = time.monotonic() + 10
            while not (self.base / "partial").exists() and time.monotonic() < deadline:
                time.sleep(0.01)
            self.assertTrue((self.base / "partial").exists())
            second.start()
            second.join(0.5)  # long enough for it to return early, if it does
        finally:
            (self.base / "go").touch()
            first.join(10)
        second.join(10)
        self.assertEqual(seen, [["A.c.o.export", "B.c.o.export"]] * 2)
        self.assertEqual(self._runs(), 1)

    def test_an_interrupted_repl_build_is_finished(self) -> None:
        (self.repl / ".lake" / "build" / "ir" / "REPL").mkdir(parents=True)
        (self.base / "go").touch()
        ensure_repl(self.sysroot, cache_dir=self.cache)
        self.assertEqual(self._objects(), ["A.c.o.export", "B.c.o.export"])
        ensure_repl(self.sysroot, cache_dir=self.cache)
        self.assertEqual(self._runs(), 1)

    def test_one_client_builds_the_worker(self) -> None:
        # Every client compiles in the same directory, so two builds at once would overwrite each other's objects.
        objects = self.repl / ".lake" / "build" / "ir" / "REPL"
        objects.mkdir(parents=True)
        (self.repl / ".lake" / "build" / "lib" / "lean").mkdir(parents=True)
        (objects / "A.c.o.export").write_text("a")
        builds: list[Path] = []

        def compile_module(_sysroot: Path, _source: Path, build_dir: Path, _env: dict[str, str]) -> Path:
            builds.append(build_dir)
            time.sleep(0.2)  # the other clients arrive meanwhile
            return build_dir / "NormScan.o"

        def link(_sysroot: Path, _objects: list[Any], out: Path, env: dict[str, str] | None = None) -> None:
            out.write_text("worker")

        found: list[Path] = []

        def client() -> None:
            found.append(ensure_session_binary(sysroot=self.sysroot, cache_dir=self.base / "bin"))

        with (patch.dict(os.environ, {"LEANBOOST_REPL_DIR": str(self.repl)}),
              patch.object(local_engine, "compile_module", compile_module),
              patch.object(local_engine, "link_lean_dynamic", link),
              patch.object(local_engine.subprocess, "run")):
            clients = [threading.Thread(target=client) for _ in range(3)]
            for c in clients:
                c.start()
            for c in clients:
                c.join(10)
        self.assertEqual(len(builds), 1)
        self.assertEqual(len(found), 3)
        self.assertEqual(len(set(found)), 1)
        self.assertEqual(found[0].read_text(), "worker")


if __name__ == "__main__":
    unittest.main()
