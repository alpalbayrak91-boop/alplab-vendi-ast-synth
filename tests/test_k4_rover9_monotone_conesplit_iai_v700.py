#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
from __future__ import annotations

import ast
import inspect
import json
from pathlib import Path
import random
import unittest

from alplab_vendi_ast_synth.rover9_monotone_conesplit_iai_v700 import (
    assert_kural3_zero_chr36,
    build_4hop_box4_stencil_witness,
    certify_monotone_cone_split_bnb,
    compute_v700_operator_vendi_scores,
    iai_dominator_stripped_residual_postpass,
    rover_v700_6ring_gate_bps,
    scc_localized_acyclic_decomposition,
    verify_dag_extraction,
)

REPO_ROOT = Path(__file__).resolve().parents[1]


class EvilInt(int):
    pass


class TestRover9MonotoneConeSplitIaiV700(unittest.TestCase):
    def test_01_pure_ast_6ring_gate_zero_globals_and_adversarial_vetoes(self) -> None:
        self.assertEqual(rover_v700_6ring_gate_bps.__code__.co_names, ())
        src = inspect.getsource(rover_v700_6ring_gate_bps)
        assert_kural3_zero_chr36(src)
        tree = ast.parse(src)
        calls = [n for n in ast.walk(tree) if isinstance(n, ast.Call)]
        self.assertEqual(len(calls), 0)
        self.assertEqual(rover_v700_6ring_gate_bps(True, 80, 80, 80, 80, 80), -36000)
        self.assertEqual(rover_v700_6ring_gate_bps(80, False, 80, 80, 80, 80), -36000)
        self.assertEqual(rover_v700_6ring_gate_bps(80.0, 80, 80, 80, 80, 80), -32400)
        self.assertEqual(rover_v700_6ring_gate_bps(EvilInt(80), 80, 80, 80, 80, 80), -32400)
        self.assertEqual(rover_v700_6ring_gate_bps(-1, 80, 80, 80, 80, 80), -32400)
        self.assertEqual(rover_v700_6ring_gate_bps(101, 80, 80, 80, 80, 80), -32400)
        self.assertEqual(rover_v700_6ring_gate_bps(59, 100, 100, 100, 100, 100), -28400)
        self.assertEqual(rover_v700_6ring_gate_bps(60, 60, 60, 60, 60, 60), 6000)
        self.assertEqual(rover_v700_6ring_gate_bps(80, 80, 80, 80, 80, 80), 34800)
        self.assertEqual(rover_v700_6ring_gate_bps(100, 100, 100, 100, 100, 100), 73200)

    def test_02_gate_c6_symmetry_and_mixed_hessian_pbt(self) -> None:
        rng = random.Random(20261130)
        for _ in range(500):
            vals = [rng.randint(60, 99) for _ in range(6)]
            base = rover_v700_6ring_gate_bps(*vals)
            rot = rover_v700_6ring_gate_bps(*(vals[1:] + vals[:1]))
            self.assertEqual(base, rot)
            v11 = rover_v700_6ring_gate_bps(vals[0] + 1, vals[1] + 1, vals[2], vals[3], vals[4], vals[5])
            v10 = rover_v700_6ring_gate_bps(vals[0] + 1, vals[1], vals[2], vals[3], vals[4], vals[5])
            v01 = rover_v700_6ring_gate_bps(vals[0], vals[1] + 1, vals[2], vals[3], vals[4], vals[5])
            self.assertEqual(v11 - v10 - v01 + base, 2)

    def test_03_dominator_stripped_iai_4hop_box4_trap_escape(self) -> None:
        eg = build_4hop_box4_stencil_witness()
        # Incumbent stuck at local minimum 743 (U35.0 + OLD29.0 + OLD2427.0 + U44.0)
        incumbent = {
            "IN": "IN.0",
            "OLD2427": "OLD2427.0",
            "OLD29": "OLD29.0",
            "U35": "U35.0",
            "U44": "U44.0",
            "ROOT": "ROOT.0",
        }
        ver_inc = verify_dag_extraction(eg, incumbent)
        self.assertEqual(ver_inc["dag_cost"], 743)
        out = iai_dominator_stripped_residual_postpass(eg, incumbent)
        self.assertEqual(out["initial_dag_cost"], 743)
        self.assertEqual(out["dag_cost"], 719)
        self.assertEqual(out["delta"], -24)
        ver_opt = verify_dag_extraction(eg, out["choices"])
        self.assertTrue(ver_opt["valid_dag"])
        self.assertEqual(ver_opt["dag_cost"], 719)

    def test_04_monotone_cone_split_bnb_exact_and_prunes_exponential_space(self) -> None:
        eg = build_4hop_box4_stencil_witness()
        cert = certify_monotone_cone_split_bnb(eg)
        self.assertTrue(cert["tractable"])
        self.assertEqual(cert["global_lb"], 719)
        # Build synthetic 14-shared-bus DAG where exhaustive space is 16384 but BnB prunes to < 64 nodes
        nodes = {"IN.0": {"eclass": "IN", "cost": 0.0, "children": []}}
        root_chs = []
        for k in range(14):
            bk = f"BUS_{k}"
            nodes[f"{bk}.0"] = {"eclass": bk, "cost": 50.0, "children": ["IN.0"]}
            c1, c2 = f"A_{k}", f"B_{k}"
            nodes[f"{c1}.0"] = {"eclass": c1, "cost": 10.0, "children": ["IN.0"]}
            nodes[f"{c1}.1"] = {"eclass": c1, "cost": 8.0, "children": [f"{bk}.0"]}
            nodes[f"{c2}.0"] = {"eclass": c2, "cost": 10.0, "children": ["IN.0"]}
            nodes[f"{c2}.1"] = {"eclass": c2, "cost": 8.0, "children": [f"{bk}.0"]}
            root_chs.extend([f"{c1}.0", f"{c2}.0"])
        nodes["R.0"] = {"eclass": "R", "cost": 0.0, "children": root_chs}
        eg14 = {"nodes": nodes, "root_eclasses": ["R"]}
        cert14 = certify_monotone_cone_split_bnb(eg14)
        self.assertTrue(cert14["tractable"])
        self.assertEqual(cert14["potentially_shared_pos_count"], 14)
        self.assertEqual(cert14["exhaustive_subset_space"], 16384)
        self.assertLess(cert14["bnb_nodes_visited"], 64)
        self.assertEqual(cert14["global_lb"], 280)

    def test_05_scc_localized_decomposition_detects_dag_vs_scc(self) -> None:
        eg_dag = build_4hop_box4_stencil_witness()
        rep_dag = scc_localized_acyclic_decomposition(eg_dag)
        self.assertTrue(rep_dag["is_pure_dag"])
        self.assertEqual(rep_dag["nontrivial_scc_count"], 0)
        eg_cyc = {
            "nodes": {
                "L.0": {"eclass": "L", "cost": 1.0, "children": []},
                "A.0": {"eclass": "A", "cost": 5.0, "children": ["L.0"]},
                "A.1": {"eclass": "A", "cost": 0.0, "children": ["B.0"]},
                "B.0": {"eclass": "B", "cost": 5.0, "children": ["L.0"]},
                "B.1": {"eclass": "B", "cost": 0.0, "children": ["A.0"]},
                "R.0": {"eclass": "R", "cost": 0.0, "children": ["A.0", "B.0"]},
            },
            "root_eclasses": ["R"],
        }
        rep_cyc = scc_localized_acyclic_decomposition(eg_cyc)
        self.assertFalse(rep_cyc["is_pure_dag"])
        self.assertEqual(rep_cyc["nontrivial_scc_count"], 1)
        self.assertEqual(rep_cyc["cyclic_class_count"], 2)

    def test_06_vendi_diversity_exceeds_konu4_floor(self) -> None:
        v = compute_v700_operator_vendi_scores()
        self.assertTrue(v["meets_konu4_vendi_3_0"])
        self.assertGreaterEqual(v["vs1_shannon"], 3.0)
        self.assertGreaterEqual(v["qvs2_renyi"], 3.0)

    def test_07_rust_v700_10dataset_receipt_and_lean_hygiene(self) -> None:
        rec_path = REPO_ROOT / "upstream_pr_extraction_gym" / "rover_tw4_dp_v700_10dataset_rust_receipt.json"
        lean_path = REPO_ROOT / "formal" / "RoverMonotoneConeSplitAndIaiSoundness.lean"
        rs_path = REPO_ROOT / "upstream_pr_extraction_gym" / "tw4_dp_coupled_dag.rs"
        for p in (rec_path, lean_path, rs_path):
            self.assertTrue(p.is_file(), f"Missing {p.name}")
            txt = p.read_text(encoding="utf-8")
            assert_kural3_zero_chr36(txt)
        lean_txt = lean_path.read_text(encoding="utf-8")
        self.assertNotIn("sorry", lean_txt)
        self.assertEqual(lean_txt.count("#print axioms"), 22)
        rec = json.loads(rec_path.read_text(encoding="utf-8"))
        self.assertEqual(rec["version"], "7.0.0")
        self.assertEqual(rec["currency"], "USD")
        self.assertEqual(rec["cargo_test_extract_passed"], 14)
        self.assertEqual(rec["global_optimal_certified_count"], 9)
        by_ds = {r["dataset"]: r for r in rec["rows"]}
        self.assertEqual(len(by_ds), 10)
        self.assertEqual(by_ds["rover/box_filter_4iteration_egraph.json"]["extractors"]["tw4-dp-coupled-dag"]["dag"], 1635)
        self.assertEqual(by_ds["rover/mcm_3_7_21_original_8iteration_egraph.json"]["extractors"]["tw4-dp-coupled-dag"]["dag"], 1050)
        self.assertEqual(by_ds["rover/mcm_3_7_21_original_9iteration_egraph.json"]["extractors"]["tw4-dp-coupled-dag"]["dag"], 1050)
        self.assertEqual(by_ds["set_covering/chess.json"]["extractors"]["tw4-dp-coupled-dag"]["dag"], 6)
        for k in (5, 6, 7, 8):
            row = by_ds[f"rover/fir_8_tap_{k}iteration_egraph.json"]
            self.assertTrue(row["certified_global_optimal"])
            self.assertEqual(row["global_lb"], 5936)
            self.assertEqual(row["extractors"]["tw4-dp-coupled-dag"]["dag"], 5936)


if __name__ == "__main__":
    unittest.main()
