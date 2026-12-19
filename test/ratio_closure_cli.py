"""Exact discovery regressions. Run with the repository's *_cli.py suite."""

import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts" / "ratio_closure.py"
FIXTURES = ROOT / "test" / "ratio_closure"


def reaction(src, dst, rate=1):
    return {"source": src, "target": dst, "rate": rate}


class RatioClosureCLI(unittest.TestCase):
    def run_case(self, data, *args):
        proc = subprocess.run([sys.executable, str(SCRIPT), *args], input=json.dumps(data),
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

    def test_reference_free_matches_every_round(self):
        for name in ("remark35", "envz"):
            data = json.loads((FIXTURES / f"{name}.json").read_text())
            reference = ([1, "1/2"] if name == "remark35" else
                         [1, 1, "1/2", 1, 1, "2/3", "1/2", "1/6", "1/3"])
            original = self.run_case(dict(data, reference=reference))
            result = self.run_case(data)
            self.assertEqual(result["feasibility"], "feasible")
            self.assertEqual(original["rounds"], result["rounds"])
            self.assertTrue(result["toricCertified"])
            data["reference"] = result["witness"]
            self.assertEqual(self.run_case(data), original)

    def test_nonunit_rates_and_negative_exponent_gap(self):
        data = json.loads((FIXTURES / "remark35.json").read_text())
        data["reactions"][0]["rate"] = "5/2"
        data["reactions"].reverse()
        result = self.run_case(data)
        self.assertEqual(result["witness"], ["5/2", "5/7"])
        self.assertEqual(result["rounds"][-1]["crr"], [[0, 1, "7/2"]])

    def test_inconsistent_ratios(self):
        # A = 1 but B = 2 AB. A positive activity vector alone would be possible.
        data = {"numSpecies": 2, "reactions": [
            reaction([0, 0], [1, 0]), reaction([1, 0], [0, 0]),
            reaction([0, 1], [0, 2]), reaction([1, 1], [1, 0], 2)]}
        result = self.run_case(data)
        self.assertEqual(result["feasibility"], "infeasible")
        self.assertEqual(result["reason"], "inconsistent monomial ratios")
        self.assertEqual(result["rounds"], [])

    def test_one_signed_and_zero_activity_obstructions(self):
        inputs = [
            [reaction([0, 0], [1, 0])],
            [reaction([0, 0], [1, 1]), reaction([1, 1], [0, 0]),
             reaction([0, 1], [1, 0])]]
        for reactions in inputs:
            result = self.run_case({"numSpecies": 2, "reactions": reactions})
            self.assertEqual(result["feasibility"], "infeasible")
            self.assertFalse(result["toricCertified"])

    def test_positive_radical_and_irrational_merge(self):
        data = {"numSpecies": 2, "reactions": [
            reaction([0, 0], [2, 0]), reaction([2, 0], [1, 0])]}
        result = self.run_case(data)
        root = {"positiveRoot": 2, "radicand": "2"}
        self.assertEqual(result["witness"], [root, "1"])
        self.assertTrue(result["toricCertified"])
        data["reactions"].extend([reaction([0, 0], [0, 1]),
                                  reaction([0, 1], [0, 0]), reaction([1, 1], [1, 0])])
        result = self.run_case(data)
        self.assertEqual(result["feasibility"], "unknown")
        self.assertEqual(result["conditionalRounds"][0]["acr"], {"0": root})
        self.assertIsNone(result["residualRank"])

    def test_stalled_is_not_a_negative_verdict(self):
        result = self.run_case(json.loads((FIXTURES / "stalled.json").read_text()))
        self.assertEqual(result["rounds"], [])
        self.assertEqual(result["residualRank"], 1)
        self.assertEqual(result["witness"], ["1"])
        self.assertFalse(result["toricCertified"])

    def test_positive_factor(self):
        data = json.loads((FIXTURES / "stalled.json").read_text())
        result = self.run_case(data, "--factors")
        self.assertEqual(result["rounds"][0]["acr"], {"0": "1"})
        self.assertEqual(result["residualRank"], 0)
        self.assertEqual(result["witness"], ["1"])
        self.assertEqual(result["factorCertificates"][0]["charge"], ["-1"])

    def test_rational_factor_and_mixed_sign_rejection(self):
        data = {"numSpecies": 1, "reactions": [
            reaction([0], [1], "14/3"), reaction([1], [2], "1/3"), reaction([2], [1])]}
        self.assertEqual(self.run_case(data, "--factors")["witness"], ["7/3"])
        # (x-1)(x-2)(x-3) changes sign at all three positive roots.
        data["reactions"] = [reaction([0], [1], 6), reaction([1], [0], 11),
                             reaction([2], [3], 6), reaction([3], [2])]
        result = self.run_case(data, "--factors")
        self.assertEqual(result["factorCertificates"], [])
        self.assertEqual(result["rounds"], [])
        self.assertFalse(result["toricCertified"])

    def test_ratio_with_free_scale(self):
        # (y-x)(1+x+y) determines x/y while both concentrations vary.
        data = {"numSpecies": 2, "reactions": [
            reaction([0, 1], [1, 1]), reaction([0, 2], [1, 2]),
            reaction([1, 0], [0, 0]), reaction([2, 0], [1, 0])]}
        result = self.run_case(data, "--factors")
        self.assertEqual(result["rounds"][-1]["crr"], [[0, 1, "1"]])
        self.assertEqual(result["rounds"][-1]["acr"], {})
        self.assertTrue(result["toricCertified"])

    def test_combination_then_merge(self):
        data = json.loads((FIXTURES / "combined.json").read_text())
        self.assertEqual(self.run_case(data)["rounds"], [])
        result = self.run_case(data, "--factors")
        self.assertEqual([r["rank"] for r in result["rounds"]], [1, 2])
        self.assertEqual(result["witness"], ["1/3", "1"])
        self.assertTrue(result["toricCertified"])
        proof, = result["factorCertificates"]
        self.assertTrue(all(x != "0" for x in proof["charge"]))
        data["reactions"].reverse()
        self.assertEqual(self.run_case(data, "--factors")["factorCertificates"], [proof])

    def test_export_checks_against_network(self):
        source = subprocess.check_output([sys.executable, str(SCRIPT), "--lean-factors",
                                          str(FIXTURES / "combined.json")], text=True)
        self.assertIn("theorem feasible", source)
        self.assertIn("theorem factor_0", source)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "CheckFactor.lean"
            path.write_text(source)
            proc = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  capture_output=True, text=True, timeout=120)
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)

    @unittest.skipUnless(importlib.util.find_spec("z3"), "optional z3-solver")
    def test_weighted_squares_and_search_limit(self):
        data = json.loads((FIXTURES / "squares.json").read_text())
        self.assertEqual(self.run_case(data, "--factors")["factorCertificates"], [])
        weak = self.run_case(data, "--certify", "--degree", "0")
        self.assertTrue(all("unknown" in q for q in weak["crossCertificates"]))
        answer = self.run_case(data, "--certify")
        self.assertEqual(answer["witness"], ["1", "1"])
        self.assertEqual(len(answer["crossCertificates"]), 2)
        for result in answer["crossCertificates"]:
            self.assertEqual({t["kind"] for t in result["terms"]},
                             {"positive", "balance", "square"})

    @unittest.skipUnless(importlib.util.find_spec("z3"), "optional z3-solver")
    def test_varying_and_monomial_queries(self):
        data = {"numSpecies": 2, "reactions": [
            reaction([1, 0], [0, 0]), reaction([0, 1], [1, 1])],
            "queries": [{"numerator": [1, 0], "denominator": [0, 1]},
                        {"numerator": [1, 0], "denominator": [0, 0]}]}
        fixed, free = self.run_case(data, "--certify", "--degree", "3")["crossCertificates"]
        self.assertIn("terms", fixed)
        self.assertIn("unknown", free)
        self.assertIn("ratio:1", self.run_case(data, "--decide")["varying"])

    @unittest.skipUnless(importlib.util.find_spec("z3"), "optional z3-solver")
    def test_lean_certificate_replay(self):
        cases = [(json.loads((FIXTURES / "squares.json").read_text()), "theorem fixed_1"),
                 ({"numSpecies": 1, "reactions": [reaction([0], [2]), reaction([2], [1])]},
                  "RealCertificate.bracket"),
                 ({"numSpecies": 1, "reactions": [reaction([0], [1]), reaction([1], [0]),
                                                    reaction([2], [3])]}, "theorem infeasible")]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "CheckSquares.lean"
            for data, expected in cases:
                source = subprocess.check_output([sys.executable, str(SCRIPT), "--lean-certify"],
                                                 input=json.dumps(data), text=True)
                self.assertIn(expected, source)
                if expected == "theorem infeasible":
                    self.assertNotIn("theorem fixed_", source)
                else:
                    self.assertIn("theorem fixed_0", source)
                path.write_text(source)
                proc = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                      capture_output=True, text=True, timeout=120)
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            # A wrong rate invalidates the polynomial identity even if Z3
            # originally found a certificate for the unmodified network.
            bad = source.replace("![1, 1, 1]", "![1, 3, 1]")
            self.assertNotEqual(bad, source)
            path.write_text(bad)
            proc = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT,
                                  capture_output=True, text=True, timeout=120)
            self.assertNotEqual(proc.returncode, 0)
            self.assertIn("error:", proc.stdout + proc.stderr)

    @unittest.skipUnless(importlib.util.find_spec("z3"), "optional z3-solver")
    def test_decisions_match_complete_closure(self):
        for name in ("remark35", "envz"):
            data = json.loads((FIXTURES / f"{name}.json").read_text())
            last = self.run_case(data)["rounds"][-1]
            decision = self.run_case(data, "--decide")
            self.assertTrue(decision["complete"])
            self.assertEqual(decision["acr"], last["acr"])
            self.assertEqual(decision["crr"], last["crr"])
            n = data["numSpecies"]
            self.assertEqual(len(decision["varying"]) + len(last["acr"]) + len(last["crr"]),
                             n * (n + 1) // 2)

    @unittest.skipUnless(importlib.util.find_spec("z3"), "optional z3-solver")
    def test_singleton_multiple_and_infeasible(self):
        data = json.loads((FIXTURES / "stalled.json").read_text())
        self.assertEqual(self.run_case(data, "--decide")["acr"], {"0": "1"})
        data["reactions"] = [reaction([0], [2]), reaction([1], [0], 3), reaction([2], [3])]
        result = self.run_case(data, "--decide")
        self.assertEqual(result["acr"], {})
        self.assertCountEqual(result["varying"]["acr:0"], [["1"], ["2"]])
        data["reactions"][1]["rate"] = 1
        self.assertEqual(self.run_case(data, "--decide"), {"feasibility": "infeasible"})

    @unittest.skipUnless(importlib.util.find_spec("z3"), "optional z3-solver")
    def test_exact_algebraic_and_custom_queries(self):
        data = {"numSpecies": 2, "reactions": [
            reaction([0, 0], [2, 0]), reaction([2, 0], [1, 0])],
            "queries": [{"numerator": [2, 1], "denominator": [0, 1]},
                        {"numerator": [1, 0], "denominator": [0, 2]}]}
        result = self.run_case(data, "--decide")
        self.assertIn("root-obj", result["acr"]["0"]["algebraic"])
        self.assertEqual(result["ratios"], {"0": "2"})
        self.assertIn("ratio:1", result["varying"])
        self.assertTrue(result["complete"])
