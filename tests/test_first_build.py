"""The first client builds the worker from packaged sources. Others share the result."""

from __future__ import annotations

import tempfile
import time
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from unittest.mock import patch

from leanboost import local_engine


class TestFirstBuild(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.cache = self.root / "bin"
        self.sysroot = self.root / "toolchain"

    def worker(self) -> Path:
        return local_engine.ensure_session_binary(sysroot=self.sysroot, cache_dir=self.cache)

    def test_one_client_builds_the_worker(self) -> None:
        def link(sysroot: Path, objects: list[Path], out: Path, *, env: dict[str, str]) -> None:
            self.assertEqual(sysroot, self.sysroot)
            self.assertEqual([p.name for p in objects],
                             ["NormScan.o", "AlgebraValue.o", "AlgebraKey.o", "AlgebraApply.o", "ProofSnapshot.o",
                              "Session.o", "runtime.o"])
            time.sleep(0.1)  # let the other clients reach the build lock
            out.write_text("worker")

        with (patch.object(local_engine, "link_lean_dynamic", side_effect=link) as linker,
              patch.object(local_engine.subprocess, "run") as run,
              ThreadPoolExecutor(3) as clients):
            futures = [clients.submit(self.worker) for _ in range(3)]
            paths = [f.result(timeout=10) for f in futures]
        linker.assert_called_once()
        self.assertEqual(len(set(paths)), 1)
        self.assertEqual(paths[0].read_text(), "worker")
        # No git, Lake or external checkout. Each module compiles with the chosen Lean and leanc.
        tools = [Path(c.args[0][0]) for c in run.call_args_list]
        self.assertEqual(tools[:-1], [self.sysroot / "bin" / t for t in ("lean", "leanc")] * 6)
        self.assertIn("-c", run.call_args_list[-1].args[0])

    def test_changing_a_helper_invalidates_the_worker(self) -> None:
        def build(sysroot: Path, build_dir: Path, bin_path: Path) -> None:
            bin_path.write_text("worker")

        helper = self.root / "ProofSnapshot.lean"
        helper.write_text("import Lean")
        with (patch.object(local_engine, "WORKER_MODULES", (helper,)),
              patch.object(local_engine, "_build_session_binary", side_effect=build) as compile_worker):
            original = self.worker()
            self.assertEqual(original, self.worker())
            helper.write_text("import Lean\n-- changed")
            self.assertNotEqual(original, self.worker())
            self.assertEqual(compile_worker.call_count, 2)

    def test_an_interrupted_link_is_retried(self) -> None:
        def interrupt(sysroot: Path, objects: list[Path], out: Path, *, env: dict[str, str]) -> None:
            out.write_text("partial")
            raise RuntimeError("interrupted")

        with (patch.object(local_engine.subprocess, "run"),
              patch.object(local_engine, "link_lean_dynamic", side_effect=interrupt)):
            with self.assertRaisesRegex(RuntimeError, "interrupted"):
                self.worker()
            with self.assertRaisesRegex(RuntimeError, "interrupted"):
                self.worker()


if __name__ == "__main__":
    unittest.main()
