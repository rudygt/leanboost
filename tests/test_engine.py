"""The session pool runs workers only through an `Engine`: a scripted engine, no Lean needed."""

from __future__ import annotations

import os
import shutil
import tempfile
import unittest
from pathlib import Path
from typing import Any
from unittest.mock import patch

from leanboost.engine import WorkerSpec, default_engine
from leanboost.session import MAX_PARENT_DIRTY_KIB, FileSessionPool


class FakeWorker:
    def __init__(self, spec: WorkerSpec, engine: FakeEngine) -> None:
        self.spec, self.engine = spec, engine
        self.ready_info: dict[str, Any] = {"pid": 4242, "is_module": False}
        self.startup_s, self.native = 0.01, False
        self.dirty, self.closed, self.requests = 0, False, []

    def execute(self, payload: dict[str, Any], *, timeout: float = 60.0) -> dict[str, Any]:
        self.requests.append(payload)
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

    def __init__(self) -> None:
        self.started: list[FakeWorker] = []
        self.dead = self.header_changed_once = False

    def start(self, spec: WorkerSpec) -> FakeWorker:
        w = FakeWorker(spec, self)
        self.started.append(w)
        return w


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
        self.engine = FakeEngine()
        self.pool = FileSessionPool(root=self.tmp, max_open=1, lean_options={}, engine=self.engine)
        self.addCleanup(self.pool.close)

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

    def test_another_header_evicts_the_oldest_worker_past_max_open(self) -> None:
        self.pool.check(self.file("A.lean", "import Init"))
        self.pool.check(self.file("B.lean", "import Init.Data.List"))
        first, second = self.engine.started
        self.assertTrue(first.closed)
        self.assertFalse(second.closed)

    def test_a_dead_or_bloated_worker_is_replaced(self) -> None:
        a = self.file("A.lean", "import Init")
        self.pool.check(a)
        self.engine.started[0].dirty = MAX_PARENT_DIRTY_KIB + 1
        self.pool.check(a)
        self.assertEqual(len(self.engine.started), 2)
        self.assertTrue(self.engine.started[0].closed)
        self.engine.dead = True
        self.pool.check(a)
        self.assertEqual(len(self.engine.started), 3)

    def test_a_changed_header_restarts_the_worker_and_reruns_the_request(self) -> None:
        a = self.file("A.lean", "import Init")
        self.pool.check(a)
        self.engine.header_changed_once = True
        self.assertTrue(self.pool.check(a)["ok"])
        self.assertEqual(len(self.engine.started), 2)
        self.assertEqual(len(self.engine.started[1].requests), 1)


class TestDefaultEngine(unittest.TestCase):
    def test_local_by_default_and_unknown_names_are_refused(self) -> None:
        with patch.dict(os.environ, {"LEANBOOST_ENGINE": "local"}):
            self.assertEqual(default_engine().name, "local")
        with patch.dict(os.environ, {"LEANBOOST_ENGINE": "firecracker"}), self.assertRaises(RuntimeError):
            default_engine()


if __name__ == "__main__":
    unittest.main()
