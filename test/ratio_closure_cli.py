"""Exact discovery regressions. Run with the repository's *_cli.py suite."""

import json
from pathlib import Path
import subprocess
import sys
import unittest


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts" / "ratio_closure.py"
FIXTURES = ROOT / "test" / "ratio_closure"


def reaction(src, dst, rate=1):
    return {"source": src, "target": dst, "rate": rate}


class RatioClosureCLI(unittest.TestCase):
    def run_case(self, data):
        proc = subprocess.run([sys.executable, str(SCRIPT)], input=json.dumps(data),
                              capture_output=True, text=True, timeout=20)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        return json.loads(proc.stdout)

    def test_envz(self):
        proc = subprocess.run([sys.executable, str(SCRIPT), str(FIXTURES / "envz.json")],
                              capture_output=True, text=True, timeout=20, check=True)
        answer = json.loads(proc.stdout)
        first, second = answer["rounds"]
        self.assertEqual(sorted(map(len, first["series"])), [2, 2, 5])
        self.assertEqual(first["acr"], {})
        self.assertIn([0, 2, "2"], first["crr"])
        self.assertEqual(second["acr"], {"5": "2/3"})
        self.assertEqual([first["rank"], second["rank"]], [6, 7])
        self.assertTrue(answer["toricCertified"])

    def test_remark35_and_rate_dependence(self):
        data = json.loads((FIXTURES / "remark35.json").read_text())
        first, second = self.run_case(data)["rounds"]
        self.assertEqual(first["acr"], {"0": "1"})
        self.assertEqual(second["acr"], {"0": "1", "1": "1/2"})
        data["reactions"][0]["rate"] = 2
        data["reference"] = [2, "2/3"]
        self.assertEqual(self.run_case(data)["rounds"][-1]["acr"], {"0": "2", "1": "2/3"})

    def test_three_round_cascade(self):
        # 1-A, 2-B-AB, 2-C-BC at unit reference. Each round unlocks one species.
        data = {"numSpecies": 3, "reference": [1, 1, 1], "reactions": [
            reaction([0, 0, 0], [1, 2, 2]), reaction([1, 0, 0], [0, 0, 0]),
            reaction([0, 1, 0], [0, 0, 0]), reaction([1, 1, 0], [1, 0, 0]),
            reaction([0, 0, 1], [0, 0, 0]), reaction([0, 1, 1], [0, 1, 0])]}
        answer = self.run_case(data)
        self.assertEqual([r["rank"] for r in answer["rounds"]], [1, 2, 3])
        self.assertEqual(answer["rounds"][-1]["acr"], {"0": "1", "1": "1", "2": "1"})
        self.assertTrue(answer["toricCertified"])

    def test_saturation_and_parallel_channels(self):
        data = {"numSpecies": 1, "reference": [2], "reactions": [
            reaction([0], [1], 3), reaction([0], [1], 1), reaction([2], [1])]}
        self.assertEqual(self.run_case(data)["rounds"][0]["acr"], {"0": "2"})

    def test_unresolved_trinomial_is_not_certified(self):
        # 2-A-AB=0 leaves A and B free to vary together.
        data = {"numSpecies": 2, "reference": [1, 1], "reactions": [
            reaction([0, 0], [1, 0], 2), reaction([1, 0], [0, 0]),
            reaction([1, 1], [0, 1])]}
        self.assertEqual(self.run_case(data),
                         {"rounds": [], "toricCertified": False, "residualRank": 1})

    def test_invalid_inputs_fail_closed(self):
        for ref, rate, src in [([1, 1], 1, [0, 0]), ([0, 1], 1, [0, 0]),
                               ([1, 1], 0, [0, 0]), ([1, 1], 1.0, [0, 0]),
                               ([1, 1], 1, [-1, 0]), ([1, 1], 1, [0])]:
            data = json.loads((FIXTURES / "remark35.json").read_text())
            data["reference"] = ref
            data["reactions"][0].update(rate=rate, source=src)
            with self.subTest(ref=ref, rate=rate, src=src):
                p = subprocess.run([sys.executable, str(SCRIPT)], input=json.dumps(data),
                                   capture_output=True, text=True, timeout=20)
                self.assertEqual(p.returncode, 2)
                self.assertEqual(p.stdout, "")
                self.assertNotIn("Traceback", p.stderr)
