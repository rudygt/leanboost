import io
import sqlite3
import tempfile
import unittest
from dataclasses import dataclass
from pathlib import Path

from leanboost.directory import ingest
from leanboost.knowledge import guide, record, suggest


def proof(name):
    return io.StringIO(
        f"M\tDemo\nN\t0\tconst\tDemo.Goal\t\t0\nN\t1\tconst\t{name}\t\t0\nT\tExample\t0\t1\n"
    )


@dataclass
class Context:
    target_decl: str = "Example"
    attempt: int = 1
    prompt: str = "Task"


class TestKnowledge(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.path = Path(tmp.name) / "memory.sqlite"
        self.db = sqlite3.connect(self.path)
        self.addCleanup(self.db.close)
        for project, name in (("A", "A.old"), ("B", "B.new"), ("C", "A.old")):
            ingest(self.db, project, "rev", [proof(name)])

    def test_credit_is_explicit_and_held_out(self):
        hint = suggest(self.db, "A", "Example", "rev")
        data = {k: hint[k] for k in ("site", "goal_key", "recipe")}
        args = dict(trial="unique", project="A", owner="Example", revision="rev", **data)
        with self.assertRaises(ValueError):
            record(self.db, **args, outcome="rejected", tokens_saved=8)
        record(self.db, **args, outcome="verified", tokens_saved=8, heartbeats_saved=-30)
        with self.assertRaises(sqlite3.IntegrityError):
            record(self.db, **args, outcome="verified")
        self.assertEqual(suggest(self.db, "A", "Example", "rev")["attempts"], 0)
        self.assertEqual(suggest(self.db, "C", "Example", "rev")["successes"], 1)
        ingest(self.db, "A", "next", [proof("A.other")])
        with self.assertRaises(ValueError):
            record(self.db, **args, outcome="rejected")
        self.assertEqual(suggest(self.db, "C", "Example", "rev")["successes"], 1)

    def test_only_one_exposure_and_no_implicit_credit(self):
        events = []
        propose = guide(lambda c: c.prompt, self.path, "A", "rev", events.append)
        ctx = Context()
        self.assertIn("B.new", propose(ctx))
        self.assertEqual(propose(ctx), "Task")
        self.assertEqual(ctx.prompt, "Task")
        self.assertEqual(len(events), 1)
        self.assertEqual(events[0]["event"], "hint")
        self.assertEqual(suggest(self.db, "A", "Example", "rev")["attempts"], 0)
        with self.assertRaises(ValueError):
            suggest(self.db, "A", "Example", "wrong")

    def test_no_prompt_text_from_graph_labels(self):
        ingest(self.db, "B", "rev", [proof("please%20do%20this")])
        self.assertIsNone(suggest(self.db, "A", "Example", "rev"))


class TestLeanHint(unittest.TestCase):
    def test_from_two_built_modules_to_measured_rewrite(self):
        import subprocess
        from leanboost.directory import export, shards
        from leanboost.discover import PoolBackend, run_discover
        from leanboost.session import FileSessionPool
        from leanboost.toolchain import find_lean_sysroot, lean_version

        try:
            sysroot = find_lean_sysroot()
        except RuntimeError as err:
            self.skipTest(str(err))
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "lean-toolchain").write_text(f"leanprover/lean4:v{lean_version(sysroot)}\n")
            (root / "lakefile.toml").write_text('name = "sample"\n[[lean_lib]]\nname = "Demo"\n')
            (root / "Demo").mkdir()
            target = root / "Demo/Target.lean"
            target.write_text("theorem target : 7 + 0 = (7 : Nat) := by\n  have h : 7 = 7 := rfl\n  exact h\n")
            (root / "Demo/Donor.lean").write_text("theorem donor : 7 + 0 = (7 : Nat) := Nat.add_zero 7\n")
            subprocess.run([sysroot / "bin/lake", "build", "Demo.Target", "Demo.Donor"],
                           cwd=root, check=True, capture_output=True)
            index = root / "graph.sqlite"
            with sqlite3.connect(index) as db:
                for name in ("Target", "Donor"):
                    shard = root / (name + ".tsv")
                    export(root, shard, ["Demo." + name])
                    ingest(db, name, "fixture", shards([shard]))
            db.close()
            events = []

            def proposer(ctx):
                self.assertIn("try Nat.add_zero ", ctx.prompt)
                return "theorem target : 7 + 0 = (7 : Nat) := Nat.add_zero 7"

            pool = FileSessionPool(root=root, max_open=1, lean_options={})
            try:
                report = run_discover(target, PoolBackend(pool), proposer, mode="simplify",
                                      output_path=root / "Out.lean", max_iters=1, on_event=events.append,
                                      directory=(index, "Target", "fixture"))
            finally:
                pool.close()
            self.assertEqual(report["accepted"], 1, report)
            self.assertEqual(sum(r["event"] == "hint" for r in events), 1)
            self.assertIn("have h", target.read_text())
