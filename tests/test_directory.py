import gzip
import io
import sqlite3
import tempfile
import unittest
from pathlib import Path

from leanboost.directory import donors, hot, ingest, shards, sites
from leanboost.proof_graph import Binder, Node, Skip, bindings, describe, encode, parse, shape


# fun x h => let y : P x := use h; y. Use a known predicate as the test head.
def sample(owner="goal", via="use", evidence="A", typ="Nat"):
    return f"""M\tExample
N\t0\tconst\t{typ}\t\t0
N\t1\tconst\t{evidence}\t\t0
N\t2\tbvar\t0\t\t1
N\t3\tapp\t\t\t1\t1\t2
N\t4\tconst\tNat.Prime\t\t0
N\t5\tbvar\t1\t\t2
N\t6\tapp\t\t\t2\t4\t5
N\t7\tconst\t{via}\t\t0
N\t8\tapp\t\t\t1\t7\t2
N\t9\tlet\t\t\t2\t6\t8\t2
N\t10\tlam\t\t\t1\t3\t9
N\t11\tlam\t\t\t0\t0\t10
T\t{owner}\t0\t11
"""


class TestDirectory(unittest.TestCase):
    def setUp(self):
        self.db = sqlite3.connect(":memory:")
        self.addCleanup(self.db.close)
        self.add("A", sample())

    def add(self, project, data):
        return ingest(self.db, project, "r1", [io.StringIO(data)])

    def test_out_of_project_support_and_replacement(self):
        self.assertEqual(donors(self.db, "A", "goal"), [])
        data = sample("source", "solve")
        self.add("B", data + data.replace("Example", "Another"))
        row, = donors(self.db, "A", "goal")
        self.assertEqual((row["modules"], row["via"], row["source_owner"]), (2, "solve", "source"))
        self.assertFalse(row["verified"])
        self.assertEqual(len(row["premises"]), 1)
        self.assertTrue(hot(self.db, 2))
        self.add("B", sample("source", "other"))
        new, = donors(self.db, "A", "goal", site=1)
        self.assertEqual((new["modules"], new["via"]), (1, "other"))
        self.assertEqual(sites(self.db, "A", "goal", new["goal_key"], 5)[0]["site"], 1)

    def test_missing_premise_and_different_type(self):
        self.add("B", sample("different", evidence="B"))
        self.assertEqual(donors(self.db, "A", "goal"), [])
        self.assertEqual(donors(self.db, "A", "goal", soft=True)[0]["missing"], [0])
        self.add("B", sample(typ="Int"))
        self.assertEqual(donors(self.db, "A", "goal", soft=True), [])

    def test_failed_import_rolls_back(self):
        for bad in ["", sample() + "N\t12\tapp\t\t\t0\t12\t0\n", sample() * 2]:
            with self.assertRaises(ValueError):
                self.add("A", bad)
            self.assertEqual(len(sites(self.db, "A", None, None, 10)), 2)

    def test_shared_node_context_and_bound_variables(self):
        _, _, g, _, root = next(parse(io.StringIO(sample())))
        i, ctx, typ, val = next(bindings(g, root))
        self.assertEqual(i, 9)
        self.assertEqual(shape(g, ctx, typ)[0], shape(g, (Binder(4), *ctx), typ)[0])
        self.assertNotEqual(shape(g, ctx, typ)[0], shape(g, (Binder(1), ctx[1]), typ)[0])
        self.assertNotEqual(shape(g, ctx, typ)[0], shape(g, (Binder(0, 4), ctx[1]), typ)[0])
        # Same node under different binder types must be inspected twice.
        g.extend([Node("lam", "", "", (1, 10)), Node("app", "", "", (root, 12))])
        self.assertEqual(len([v for v in bindings(g, 13) if v[0] == 9]), 2)
        self.assertIsNotNone(describe(g, ctx, typ, val)["recipe"])
        with self.assertRaises(Skip):
            encode(g, root, 0, str, limit=2)
        with self.assertRaises(Skip):
            shape(g, (), 5)

    def test_gzip_and_escaped_labels(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "one.tsv.gz"
            p.write_bytes(gzip.compress(sample("A%25B").encode()))
            ingest(self.db, "B", "r2", shards([p]))
            self.assertEqual(donors(self.db, "A", "goal")[0]["source_owner"], "A%B")
