import json
import unittest
from pathlib import Path

from select_variants import select


class TestReplay(unittest.TestCase):
    def test_checkpoints(self):
        score = 543435
        for row in json.loads(Path(__file__).with_name("rounds.json").read_text()):
            self.assertEqual(len(row["modules"]), 2)
            score -= sum(v["saved"] for v in row["modules"].values())
            self.assertEqual(row["tokens"], score)
        self.assertEqual(score, 543070)

    def test_budget(self):
        data = json.loads(Path(__file__).with_name("psi.json").read_text())
        saved, delta, picks = select(data, -649601)
        self.assertEqual(saved, 1156)
        self.assertLessEqual(delta, -649601)
        self.assertEqual(len(picks), 25)
        self.assertEqual(select(data, 10**9)[0], 1227)
        with self.assertRaises(ValueError):
            select(data, -(10**9))
