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
)
from alplab_vendi_ast_synth.rover9_positive_head_conesplit_v710 import (
    audit_git_format_patch_hygiene,
    certify_positive_head_dijkstra_conesplit,
    compute_v710_operator_vendi_scores,
    generate_sparse_conesplit_benders_cuts,
    rover_v710_6ring_gate_bps,
    verify_conesplit_benders_cuts,
)

REPO_ROOT = Path(__file__).resolve().parents[1]


class EvilInt(int):
    pass


class TestRover9PositiveHeadConeSplitV710(unittest.TestCase):
    def test_01_pure_ast_v710_gate_zero_globals_and_adversarial_vetoes(self) -> None:
        self.assertEqual(rover_v710_6ring_gate_bps.__code__.co_names, ())
        src = inspect.getsource(rover_v710_6ring_gate_bps)
        assert_kural3_zero_chr36(src)
        tree = ast.parse(src)
        self.assertEqual(len([n for n in ast.walk(tree) if isinstance(n, ast.Call)]), 0)
        self.assertEqual(rover_v710_6ring_gate_bps(True, 85, 85, 85, 85, 85), -36000)
        self.assertEqual(rover_v710_6ring_gate_bps(85, False, 85, 85, 85, 85), -36000)
        self.assertEqual(rover_v710_6ring_gate_bps(85.0, 85, 85, 85, 85, 85), -32400)
        self.assertEqual(rover_v710_6ring_gate_bps(EvilInt(85), 85, 85, 85, 85, 85), -32400)
        self.assertEqual(rover_v710_6ring_gate_bps(-1, 85, 85, 85, 85, 85), -32400)
        self.assertEqual(rover_v710_6ring_gate_bps(101, 85, 85, 85, 85, 85), -32400)
        self.assertEqual(rover_v710_6ring_gate_bps(59, 100, 100, 100, 100, 100), -28400)
        self.assertEqual(rover_v710_6ring_gate_bps(60, 60, 60, 60, 60, 60), 6400)
        self.assertEqual(rover_v710_6ring_gate_bps(100, 100, 100, 100, 100, 100), 76000)

    def test_02_gate_c6_symmetry_and_hessian_pbt(self) -> None:
        rng = random.Random(202611302120)
        for _ in range(500):
            vals = [rng.randint(60, 99) for _ in range(6)]
            base = rover_v710_6ring_gate_bps(*vals)
            rot = rover_v710_6ring_gate_bps(*(vals[1:] + vals[:1]))
            self.assertEqual(base, rot)
            v11 = rover_v710_6ring_gate_bps(vals[0] + 1, vals[1] + 1, vals[2], vals[3], vals[4], vals[5])
            v10 = rover_v710_6ring_gate_bps(vals[0] + 1, vals[1], vals[2], vals[3], vals[4], vals[5])
            v01 = rover_v710_6ring_gate_bps(vals[0], vals[1] + 1, vals[2], vals[3], vals[4], vals[5])
            self.assertEqual(v11 - v10 - v01 + base, 2)

    def test_03_cyclic_zero_head_egraph_where_v700_fails_and_v710_certifies_exact_lb(self) -> None:
        eg = build_4hop_box4_stencil_witness()
        eg["nodes"]["B42.1"] = {"op": "zero_alias_cyc", "children": ["S43.0"], "eclass": "B42", "cost": 0.0}
        v700 = certify_monotone_cone_split_bnb(eg)
        self.assertFalse(v700["tractable"])
        self.assertEqual(v700["reason"], "cyclic_reduced_graph")
        cert_blind = certify_positive_head_dijkstra_conesplit(eg)
        self.assertTrue(cert_blind["tractable"])
        self.assertEqual(cert_blind["global_lb"], 719)
        cert_seeded = certify_positive_head_dijkstra_conesplit(eg, incumbent_ub=719)
        self.assertTrue(cert_seeded["tractable"])
        self.assertEqual(cert_seeded["global_lb"], 719)
        self.assertTrue(cert_seeded["certified_optimal_against_incumbent"])

    def test_04_sparse_benders_conesplit_cuts_and_independent_verifier(self) -> None:
        eg = build_4hop_box4_stencil_witness()
        eg["nodes"]["B42.1"] = {"op": "zero_alias_cyc", "children": ["S43.0"], "eclass": "B42", "cost": 0.0}
        res = generate_sparse_conesplit_benders_cuts(eg, target_lb=719)
        self.assertTrue(res["certified"])
        self.assertGreaterEqual(res["cut_count"], 1)
        chk = verify_conesplit_benders_cuts(eg, res["cuts"], min_required_lb=719)
        self.assertTrue(chk["all_sound"])
        self.assertEqual(chk["verified_cuts"], res["cut_count"])
        res_impossible = generate_sparse_conesplit_benders_cuts(eg, target_lb=720)
        self.assertFalse(res_impossible["certified"])

    def test_05_vendi_diversity_exceeds_konu4_floor(self) -> None:
        v = compute_v710_operator_vendi_scores()
        self.assertTrue(v["meets_konu4_vendi_3_0"])
        self.assertGreaterEqual(v["vs1_shannon"], 3.0)
        self.assertGreaterEqual(v["qvs2_renyi"], 3.0)

    def test_06_patches_receipts_and_lean_v710_hygiene(self) -> None:
        pr_dir = REPO_ROOT / "upstream_pr_extraction_gym"
        patch_standalone = pr_dir / "0001-feat-extract-tw4-dp-coupled-dag-v710-standalone.patch"
        patch_series = pr_dir / "0003-feat-extract-tw4-dp-coupled-dag-v700-series.patch"
        rs_standalone = pr_dir / "tw4_dp_coupled_dag_v710_standalone.rs"
        rec_v710 = pr_dir / "rover_tw4_dp_v710_10of10_optimal_receipt.json"
        rec_cuts = pr_dir / "box_filter_4_1635_benders_cuts_receipt.json"
        lean_v710 = REPO_ROOT / "formal" / "RoverPositiveHeadConeSplitSoundness.lean"

        for p in (patch_standalone, patch_series, rs_standalone, rec_v710, rec_cuts, lean_v710):
            self.assertTrue(p.is_file(), f"Missing {p.name}")
            txt = p.read_text(encoding="utf-8")
            assert_kural3_zero_chr36(txt)

        aud_s = audit_git_format_patch_hygiene(patch_standalone.read_text(encoding="utf-8"), require_standalone=True)
        self.assertTrue(aud_s["valid_format_patch"])
        self.assertTrue(aud_s["exgym_patch_d1_standalone_clean"])
        aud_b = audit_git_format_patch_hygiene(patch_series.read_text(encoding="utf-8"), require_standalone=False)
        self.assertTrue(aud_b["valid_format_patch"])

        lean_txt = lean_v710.read_text(encoding="utf-8")
        self.assertNotIn("sorry", lean_txt)
        self.assertEqual(lean_txt.count("#print axioms"), 18)

        rec = json.loads(rec_v710.read_text(encoding="utf-8"))
        self.assertEqual(rec["version"], "7.1.0")
        self.assertEqual(rec["currency"], "USD")
        self.assertEqual(rec["global_optimal_certified_count"], 10)
        by_ds = {r["dataset"]: r for r in rec["rows"]}
        self.assertEqual(len(by_ds), 10)
        b4 = by_ds["rover/box_filter_4iteration_egraph.json"]
        self.assertTrue(b4["certified_global_optimal"])
        self.assertEqual(b4["global_lb"], 1635)
        self.assertEqual(b4["dag_cost"], 1635)

        cuts_meta = json.loads(rec_cuts.read_text(encoding="utf-8"))
        self.assertEqual(cuts_meta["dataset"], "rover/box_filter_4iteration_egraph.json")
        self.assertEqual(cuts_meta["certified_global_lb"], 1635)
        self.assertEqual(cuts_meta["solver_comparison_baselines"]["cpsat_with_benders_cuts_best_bound"], 1635)


if __name__ == "__main__":
    unittest.main()
