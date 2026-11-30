#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Pytest Suite for BDTC-IAI-qVS Extraction-Gym Operator & Portfolio Engine.

Package   : KOTA-K4-fsporkulub-202611300450
Work Item : IS-K4-BDTC-IAI-QVS-EXTRACTION-GYM-20261130
Topic     : KONU-4-ONCU-ARGE-VITRIN
Compliance: Zero warnings under python3 -W error, zero ASCII-36 bytes (USD only).
"""
from __future__ import annotations

import json
import math
from pathlib import Path
import tempfile
from typing import Any
import unittest

from vitrin.bdtc_iai_qvs_extraction_gym import (
    bdtc_qvs_pure_ast_6ring_gate,
    compute_schur_psd_qvs,
    load_serialized_egraph,
    run_bdtc_iai_qvs_on_egraph,
    run_real13_extraction_gym_benchmark,
    verify_and_score_dag_extraction,
    verify_zero_co_names,
)


class _EvilInt(int):
    def __mul__(self, other: Any) -> int:
        return int(42)


class TestBdtcIaiQvsExtractionGym(unittest.TestCase):
    def test_01_pure_ast_6ring_gate_and_lean_theorem_parity(self) -> None:
        meta = verify_zero_co_names(bdtc_qvs_pure_ast_6ring_gate)
        self.assertTrue(meta["zero_co_names"])
        self.assertEqual(meta["co_names"], ())

        self.assertEqual(bdtc_qvs_pure_ast_6ring_gate(True, 100, 100, 100, 100, 100), -36500)
        self.assertEqual(bdtc_qvs_pure_ast_6ring_gate(False, 100, 100, 100, 100, 100), -36500)
        self.assertEqual(bdtc_qvs_pure_ast_6ring_gate(_EvilInt(85), 85, 85, 85, 85, 85), -32500)
        self.assertEqual(bdtc_qvs_pure_ast_6ring_gate(101, 100, 100, 100, 100, 100), -32500)
        self.assertEqual(bdtc_qvs_pure_ast_6ring_gate(59, 100, 100, 100, 100, 100), -29000)
        self.assertEqual(bdtc_qvs_pure_ast_6ring_gate(60, 60, 60, 60, 60, 60), 7500)
        self.assertEqual(
            bdtc_qvs_pure_ast_6ring_gate(60, 60, 60, 60, 60, 60)
            - bdtc_qvs_pure_ast_6ring_gate(59, 60, 60, 60, 60, 60),
            36500,
        )
        self.assertEqual(bdtc_qvs_pure_ast_6ring_gate(80, 80, 80, 80, 80, 80), 35100)
        self.assertEqual(bdtc_qvs_pure_ast_6ring_gate(100, 100, 100, 100, 100, 100), 72300)
        self.assertEqual(bdtc_qvs_pure_ast_6ring_gate(100, 96, 95, 94, 98, 100), 66474)

    def test_02_schur_psd_on_4angle_witness_where_relu_clip_fails(self) -> None:
        angles = [math.radians(a) for a in (0.0, 35.0, 70.0, 105.0)]
        vecs = [[math.cos(t), math.sin(t)] for t in angles]
        qvs = compute_schur_psd_qvs(vecs, [1.0, 1.0, 1.0, 1.0], center=False)
        self.assertGreaterEqual(qvs.min_eigenvalue, -1e-10)
        self.assertGreater(qvs.vs_1, 1.5)
        self.assertGreater(qvs.qvs_2, 1.4)

    def test_03_synthetic_shared_hub_dag_where_bdtc_iai_beats_tree_unfolding(self) -> None:
        # Shared hub e-class 'h' has two equivalent choices:
        #   h__cheap_tree: cost 6, no children
        #   h__shared_op : cost 4 + child c0 (cost 3) = tree cost 7, BUT if c0 is already
        #                  used by root 'r', deduplicated DAG cost of choosing h__shared_op
        #                  adds only +4 instead of +6!
        synthetic = {
            "nodes": {
                "r__0": {"op": "add", "cost": 1.0, "eclass": "r", "children": ["h__0", "c__0"]},
                "h__0": {"op": "lit6", "cost": 6.0, "eclass": "h", "children": []},
                "h__1": {"op": "mul_c", "cost": 4.0, "eclass": "h", "children": ["c__0"]},
                "c__0": {"op": "var_x", "cost": 3.0, "eclass": "c", "children": []},
                "cyc__0": {"op": "loop", "cost": 0.1, "eclass": "h", "children": ["r__0"]},
            },
            "root_eclasses": ["r"],
        }
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "shared_hub_test.json"
            p.write_text(json.dumps(synthetic), encoding="utf-8")
            eg = load_serialized_egraph(p)

            # Verify cycle rejection on cyc__0
            bad_cert = verify_and_score_dag_extraction(eg, {"r": "r__0", "h": "cyc__0", "c": "c__0"})
            self.assertFalse(bad_cert.valid)

            res = run_bdtc_iai_qvs_on_egraph(eg)
            # Tree-greedy picks h__0 (cost 6 < 4+3=7), yielding total DAG cost 1 + 6 + 3 = 10.
            # Shared-hub DAG splice picks h__1 (cost 4, reusing c__0), yielding total DAG cost 1 + 4 + 3 = 8!
            self.assertEqual(res["dijkstra_dag_cost"], 10.0)
            self.assertEqual(res["bdtc_iai_best_dag_cost"], 8.0)
            self.assertTrue(res["zero_regression"])

    def test_04_real13_extraction_gym_corpus_qvs_ge_3_and_zero_regressions(self) -> None:
        root = Path(__file__).resolve().parent.parent
        candidates = [
            root / "alplab-vendi-ast-synth" / "benchmarks" / "extraction_gym_real13",
            root / "benchmarks" / "extraction_gym_real13",
            Path("/home/alp/workspace/agent-hub/projects/alplab-vendi-ast-synth/benchmarks/extraction_gym_real13"),
        ]
        bench_dir = next((c for c in candidates if c.is_dir()), None)
        self.assertIsNotNone(bench_dir, "extraction_gym_real13 benchmark directory must exist")
        assert bench_dir is not None

        summary = run_real13_extraction_gym_benchmark(bench_dir)
        self.assertEqual(summary["benchmark_count"], 13)
        self.assertTrue(summary["zero_cost_regressions"])
        self.assertGreaterEqual(summary["cross_benchmark_schur_qvs"]["qvs_2"], 3.0)
        self.assertGreaterEqual(summary["cross_benchmark_schur_qvs"]["vs_1"], 3.0)
        self.assertGreaterEqual(summary["cross_benchmark_schur_qvs"]["min_eigenvalue"], -1e-9)
        self.assertTrue(summary["accepted"])
        self.assertGreaterEqual(summary["gate_bps"], 35000)
        self.assertEqual(summary["chr36"], 0)

    def test_05_kural3_zero_chr36_across_all_job2_artifacts(self) -> None:
        root = Path(__file__).resolve().parent.parent
        for rel in (
            "vitrin/bdtc_iai_qvs_extraction_gym.py",
            "formal/BdtcIaiQvsExtractionGymSoundness.lean",
            "tests/test_bdtc_iai_qvs_extraction_gym.py",
        ):
            fp = root / rel
            if fp.is_file():
                self.assertEqual(fp.read_bytes().count(36), 0, f"chr(36) found in {fp}")


if __name__ == "__main__":
    unittest.main()
