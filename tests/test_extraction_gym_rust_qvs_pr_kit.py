# SPDX-License-Identifier: MIT
from __future__ import annotations

import json
import random
import sys
import unittest
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[1]
PR_DIR = REPO_ROOT / "upstream_pr_extraction_gym"
sys.path.insert(0, str(PR_DIR))

import run_extraction_gym_pr_suite as suite  # noqa: E402


class EvilInt(int):
    pass


class TestExtractionGymRustQvsPrKit(unittest.TestCase):
    def test_01_bool_and_evil_int_rejected_with_zero_co_names(self) -> None:
        f = suite.extraction_gym_qvs_beam_pr_6ring_gate_bps
        self.assertEqual(f.__code__.co_names, ())
        self.assertEqual(f(True, 90, 90, 90, 90, 90), -36000)
        self.assertEqual(f(False, 90, 90, 90, 90, 90), -36000)
        self.assertEqual(f(EvilInt(90), 90, 90, 90, 90, 90), -32000)
        self.assertEqual(f(-1, 90, 90, 90, 90, 90), -32000)
        self.assertEqual(f(101, 90, 90, 90, 90, 90), -32000)

    def test_02_6ring_floor_veto_cliff_and_live_witness(self) -> None:
        f = suite.extraction_gym_qvs_beam_pr_6ring_gate_bps
        self.assertEqual(f(59, 100, 100, 100, 100, 100), -29000)
        self.assertEqual(f(60, 60, 60, 60, 60, 60), 6800)
        # Exact floor cliff jump: 6800 - (-29000) == 35800 bps
        self.assertEqual(f(60, 60, 60, 60, 60, 60) - f(59, 60, 60, 60, 60, 60), 35800)
        # Live certified PR witness -> 84728 bps >= 80000 Lock-80
        self.assertEqual(f(100, 100, 98, 97, 99, 100), 84728)
        self.assertEqual(f(100, 100, 100, 100, 100, 100), 87200)

    def test_03_cyclic_hessian_edge01_and_wrap50_non_separable(self) -> None:
        f = suite.extraction_gym_qvs_beam_pr_6ring_gate_bps
        d01 = (
            f(81, 81, 80, 80, 80, 80)
            - f(81, 80, 80, 80, 80, 80)
            - f(80, 81, 80, 80, 80, 80)
            + f(80, 80, 80, 80, 80, 80)
        )
        d50 = (
            f(81, 80, 80, 80, 80, 81)
            - f(81, 80, 80, 80, 80, 80)
            - f(80, 80, 80, 80, 80, 81)
            + f(80, 80, 80, 80, 80, 80)
        )
        self.assertEqual(d01, 2)
        self.assertEqual(d50, 2)

    def test_04_pr48_d1_d2_d3_reference_proofs(self) -> None:
        ref = suite.simulate_pr48_d1_d2_d3_reference()
        self.assertEqual(ref["pr48_d1_naive_stale_cost"], 70.0)
        self.assertEqual(ref["pr48_d1_orphan_gc_cost"], 20.0)
        self.assertEqual(ref["pr48_d2_sign_safe_lb"], 0.0)
        self.assertEqual(ref["pr48_d2_exact_cost"], 8.0)
        self.assertEqual(ref["pr48_d3_greedy_dag_cost"], 31.0)
        self.assertEqual(ref["pr48_d3_qvs_beam_dag_cost"], 25.0)
        self.assertGreater(ref["pr48_d3_diverse_beam_vs2"], ref["pr48_d3_clone_beam_vs2"])

    def test_05_hermetic_verify_saved_pr_kit_and_live_rust_benchmarks(self) -> None:
        data = suite.verify_saved_pr_kit()
        self.assertEqual(data["datasets_tested"], 10)
        self.assertEqual(data["strict_improvements_count"], 4)
        self.assertGreaterEqual(data["gate_6ring_bps"], 80000)
        by_ds = {row["dataset"]: row for row in data["benchmarks"]}
        self.assertEqual(by_ds["data/dummy_examples/choice.json"]["qvs_beam_delta_vs_faster_greedy"], -15.0)
        self.assertEqual(
            by_ds["data/rover/box_filter_3iteration_egraph.json"]["qvs_beam_delta_vs_faster_greedy"],
            -118.0,
        )
        self.assertAlmostEqual(
            by_ds["data/tensat/resnet50.json"]["qvs_beam_delta_vs_faster_greedy"],
            -0.011072,
            places=6,
        )
        self.assertAlmostEqual(
            by_ds["data/tensat/resnet50_acyclic.json"]["qvs_beam_delta_vs_faster_greedy"],
            -0.009752,
            places=6,
        )

    def test_06_kural3_zero_chr36_and_gh007_neutral_patch_identity(self) -> None:
        checked = [
            PR_DIR / "faster_greedy_dag_coupled_postpass.rs",
            PR_DIR / "qvs_orphan_gc_beam.rs",
            PR_DIR / "run_extraction_gym_pr_suite.py",
            PR_DIR / "live_rust_benchmark_results.json",
            PR_DIR / "0001-feat-extract-coupled-postpass-and-qvs-orphan-gc-beam.patch",
            PR_DIR / "README.md",
            REPO_ROOT / "formal" / "ExtractionGymRustPostpassQvsBeamPrSoundness.lean",
        ]
        gm = "@" + "gmail.com"
        for path in checked:
            raw = path.read_bytes()
            self.assertNotIn(36, raw, f"KURAL-3 violation in {path.name}")
            txt = raw.decode("utf-8")
            self.assertNotIn(gm, txt.lower())
            self.assertNotIn("alpalbayrak91@", txt.lower())

    def test_07_pbt_500_monotone_and_bounded_6ring_gate(self) -> None:
        rng = random.Random(202611300520)
        f = suite.extraction_gym_qvs_beam_pr_6ring_gate_bps
        for _ in range(500):
            rs = [rng.randint(60, 99) for _ in range(6)]
            base = f(*rs)
            self.assertGreaterEqual(base, 6800)
            self.assertLessEqual(base, 87200)
            idx = rng.randrange(6)
            bumped = list(rs)
            bumped[idx] += 1
            self.assertGreaterEqual(f(*bumped), base + 255)


if __name__ == "__main__":
    unittest.main()
