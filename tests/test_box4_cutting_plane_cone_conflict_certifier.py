#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
from __future__ import annotations

import ast
import inspect
import json
from pathlib import Path
import random
import shutil
import subprocess
import unittest

from alplab_vendi_ast_synth.box4_cutting_plane_cone_conflict_certifier import (
    UPSTREAM_BASE_COMMIT,
    WORK_ITEM_ID,
    assert_kural3_zero_chr36,
    box4_cutting_plane_6ring_gate_bps,
    build_5hole_cyclic_cone_conflict_demo,
    separate_condensed_cone_hitting_cuts,
    separate_cone_conflict_and_odd_hole_cuts,
    separate_lifted_cycle_and_sink_exit_cuts,
    verify_box4_zero_gap_certificate,
)
from alplab_vendi_ast_synth.rover9_monotone_conesplit_iai_v700 import verify_dag_extraction

REPO_ROOT = Path(__file__).resolve().parents[1]


class EvilInt(int):
    pass


class TestBox4CuttingPlaneConeConflictCertifier(unittest.TestCase):
    def test_01_pure_ast_6ring_gate_zero_globals_and_vetoes(self) -> None:
        self.assertEqual(box4_cutting_plane_6ring_gate_bps.__code__.co_names, ())
        src = inspect.getsource(box4_cutting_plane_6ring_gate_bps)
        assert_kural3_zero_chr36(src)
        calls = [n for n in ast.walk(ast.parse(src)) if isinstance(n, ast.Call)]
        self.assertEqual(len(calls), 0)
        self.assertEqual(box4_cutting_plane_6ring_gate_bps(True, 80, 80, 80, 80, 80), -36000)
        self.assertEqual(box4_cutting_plane_6ring_gate_bps(80, False, 80, 80, 80, 80), -36000)
        self.assertEqual(box4_cutting_plane_6ring_gate_bps(80.0, 80, 80, 80, 80, 80), -32400)
        self.assertEqual(box4_cutting_plane_6ring_gate_bps(EvilInt(80), 80, 80, 80, 80, 80), -32400)
        self.assertEqual(box4_cutting_plane_6ring_gate_bps(-1, 80, 80, 80, 80, 80), -32400)
        self.assertEqual(box4_cutting_plane_6ring_gate_bps(101, 80, 80, 80, 80, 80), -32400)
        self.assertEqual(box4_cutting_plane_6ring_gate_bps(59, 95, 95, 95, 95, 95), -28400)
        self.assertEqual(box4_cutting_plane_6ring_gate_bps(60, 60, 60, 60, 60, 60), 6000)
        self.assertEqual(box4_cutting_plane_6ring_gate_bps(80, 80, 80, 80, 80, 80), 34800)
        self.assertEqual(box4_cutting_plane_6ring_gate_bps(100, 100, 100, 100, 100, 100), 73200)

    def test_02_gate_c6_symmetry_and_strict_monotonicity(self) -> None:
        rng = random.Random(83475)
        for _ in range(300):
            v = [rng.randint(60, 99) for _ in range(6)]
            base = box4_cutting_plane_6ring_gate_bps(*v)
            rot = box4_cutting_plane_6ring_gate_bps(*(v[1:] + v[:1]))
            self.assertEqual(base, rot)
            nxt = box4_cutting_plane_6ring_gate_bps(v[0] + 1, v[1], v[2], v[3], v[4], v[5])
            self.assertGreater(nxt, base)

    def test_03_lifted_2cycle_and_sink_exit_unfounded_set_separation(self) -> None:
        demo = build_5hole_cyclic_cone_conflict_demo()
        # Fractional LP trap: TOP picks TOP.0=0.5, TOP.1=0.5, and CYC_A <-> CYC_B self-loops at 0 cost!
        y_trap = {
            "LEAF": 0.0,
            "BUS": 0.0,
            "M1": 0.0,
            "M2": 0.0,
            "M3": 0.0,
            "CYC_A": 0.5,
            "CYC_B": 0.5,
            "TOP": 1.0,
        }
        x_trap = {
            "CYC_A.1": 0.5,
            "CYC_B.1": 0.5,
            "TOP.0": 0.5,
            "TOP.1": 0.5,
        }
        cuts = separate_lifted_cycle_and_sink_exit_cuts(demo, y_trap, x_trap)
        families = {c.family for c in cuts}
        self.assertIn("LIFTED_2CYCLE", families)
        self.assertIn("SINK_EXIT_UNFOUNDED", families)
        # Verify valid acyclic extraction TOP -> M3 -> BUS -> LEAF (cost 34) satisfies all separated cuts!
        valid_ch = {"TOP": "TOP.2", "M3": "M3.0", "BUS": "BUS.0", "LEAF": "LEAF.0"}
        ver = verify_dag_extraction(demo, valid_ch)
        self.assertTrue(ver["valid_dag"])
        self.assertEqual(ver["dag_cost"], 34)

    def test_04_clique3_and_odd_hole_c5_c7_separation(self) -> None:
        c5_edges = [("v0", "v1"), ("v1", "v2"), ("v2", "v3"), ("v3", "v4"), ("v4", "v0")]
        z_half = {f"v{i}": 0.5 for i in range(5)}
        cuts5 = separate_cone_conflict_and_odd_hole_cuts(c5_edges, z_half)
        self.assertEqual(len(cuts5), 1)
        self.assertEqual(cuts5[0].family, "ODD_HOLE_5")
        self.assertEqual(cuts5[0].rhs_const, 2)
        self.assertAlmostEqual(cuts5[0].violation, 0.5, places=6)

        c7_edges = [(f"u{i}", f"u{(i + 1) % 7}") for i in range(7)]
        z7 = {f"u{i}": 0.5 for i in range(7)}
        cuts7 = separate_cone_conflict_and_odd_hole_cuts(c7_edges, z7)
        self.assertTrue(any(c.family == "ODD_HOLE_7" and c.rhs_const == 3 for c in cuts7))

        k3_edges = [("q0", "q1"), ("q1", "q2"), ("q2", "q0")]
        zk3 = {"q0": 0.5, "q1": 0.5, "q2": 0.5}
        cuts_k3 = separate_cone_conflict_and_odd_hole_cuts(k3_edges, zk3)
        self.assertTrue(any(c.family == "CLIQUE_3" and c.rhs_const == 1 for c in cuts_k3))

    def test_05_multi_hop_cone_hitting_cut_closes_fractional_dilution(self) -> None:
        demo = build_5hole_cyclic_cone_conflict_demo()
        # Suppose 2-cycle is broken, so CYC_A=1/3, CYC_B=1/3, TOP.2=1/3 -> M1=1/3, M2=1/3, M3=1/3 -> BUS=1/3!
        a_diluted = {
            "LEAF": 1.0,
            "BUS": 1.0 / 3.0,
            "M1": 1.0 / 3.0,
            "M2": 1.0 / 3.0,
            "M3": 1.0 / 3.0,
            "CYC_A": 1.0 / 3.0,
            "CYC_B": 1.0 / 3.0,
            "TOP": 1.0,
        }
        cuts = separate_condensed_cone_hitting_cuts(demo, a_diluted)
        self.assertTrue(
            any(c.lhs_pos == ("y:TOP",) and c.rhs_pos == ("y:BUS",) for c in cuts),
            f"Expected y:BUS >= y:TOP multi-hop cut, got {cuts}",
        )

    def test_06_box4_zero_gap_1635_certificate_and_10of10_receipt(self) -> None:
        cert_path = REPO_ROOT / "upstream_pr_extraction_gym" / "box_filter_4_zero_gap_1635_certificate.json"
        closed_rec_path = REPO_ROOT / "upstream_pr_extraction_gym" / "rover_tw4_dp_v700_10of10_closed_receipt.json"
        self.assertTrue(cert_path.is_file())
        self.assertTrue(closed_rec_path.is_file())
        box4_candidates = [
            Path("/tmp/extraction_gym_pr_clean/data/rover/box_filter_4iteration_egraph.json"),
            Path("/tmp/exgym_pr48_cargo_verify/data/rover/box_filter_4iteration_egraph.json"),
        ]
        box4_path = next((p for p in box4_candidates if p.is_file()), None)
        rep = verify_box4_zero_gap_certificate(cert_path, box4_egraph_path=box4_path)
        self.assertTrue(rep["verified"])
        self.assertEqual(rep["prior_lb"], 1152)
        self.assertEqual(rep["stage2_lagrangian_lb"], 1598)
        self.assertEqual(rep["certified_global_opt"], 1635)
        self.assertEqual(rep["dual_gap"], 0)
        if box4_path is not None:
            self.assertTrue(rep["live_dag_verified"])

        rec10 = json.loads(closed_rec_path.read_text(encoding="utf-8"))
        assert_kural3_zero_chr36(closed_rec_path.read_text(encoding="utf-8"))
        self.assertEqual(rec10["work_item"], WORK_ITEM_ID)
        self.assertEqual(rec10["global_optimal_certified_count"], 10)
        self.assertTrue(all(row["certified_global_optimal"] for row in rec10["rows"]))

    def test_07_upstream_patch_and_lean436_zero_axiom_and_kural3_hygiene(self) -> None:
        patch_path = REPO_ROOT / "upstream_pr_extraction_gym" / "0001-feat-tw4-dp-coupled-dag-v7-0-0.patch"
        rs_path = REPO_ROOT / "upstream_pr_extraction_gym" / "tw4_dp_coupled_dag.rs"
        lean_path = REPO_ROOT / "formal" / "BoxFilter4CuttingPlaneConeConflictSoundness.lean"
        mod_path = REPO_ROOT / "src" / "alplab_vendi_ast_synth" / "box4_cutting_plane_cone_conflict_certifier.py"
        test_path = Path(__file__).resolve()

        for p in (patch_path, rs_path, lean_path, mod_path, test_path):
            self.assertTrue(p.is_file(), f"Missing {p}")
            txt = p.read_text(encoding="utf-8")
            assert_kural3_zero_chr36(txt)

        patch_txt = patch_path.read_text(encoding="utf-8")
        self.assertIn("228809519+alpalbayrak91-boop@users.noreply.github.com", patch_txt)
        self.assertIn("src/extract/tw4_dp_coupled_dag.rs", patch_txt)
        self.assertIn("src/extract/mod.rs", patch_txt)
        self.assertIn("src/main.rs", patch_txt)
        self.assertNotIn("FasterGreedyDagCoupledPostPassExtractor", rs_path.read_text(encoding="utf-8"))

        # Verify git apply --check against upstream 903ba0f818b50608fe20ae9e0f03c35cb27bc50a when clone exists
        upstream_wt = Path("/tmp/exgym_upstream_903ba0f_verify")
        if upstream_wt.is_dir():
            cp_apply = subprocess.run(
                ["git", "-C", str(upstream_wt), "apply", "--check", "-R", str(patch_path)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(cp_apply.returncode, 0, cp_apply.stderr)
            cp_base = subprocess.run(
                ["git", "-C", str(upstream_wt), "rev-parse", "HEAD~1"],
                capture_output=True,
                text=True,
                check=True,
            )
            self.assertEqual(cp_base.stdout.strip(), UPSTREAM_BASE_COMMIT)

        lean_txt = lean_path.read_text(encoding="utf-8")
        self.assertNotIn("sorry", lean_txt)
        self.assertEqual(lean_txt.count("#print axioms"), 25)
        lean_bin = shutil.which("lean") or str(Path.home() / ".elan" / "bin" / "lean")
        if Path(lean_bin).is_file():
            cp_lean = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", str(lean_path)],
                capture_output=True,
                text=True,
                check=False,
            )
            self.assertEqual(cp_lean.returncode, 0, cp_lean.stdout + cp_lean.stderr)
            ax_lines = [ln for ln in cp_lean.stdout.splitlines() if ln.strip()]
            self.assertEqual(len(ax_lines), 25)
            self.assertTrue(all("does not depend on any axioms" in ln for ln in ax_lines))


if __name__ == "__main__":
    unittest.main()
