#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Unit tests for KONU-4 IS-AFSPORK-83475C (`SAAT-fsporkulubu9-202611302035`):
  - Pure-AST 6-Ring Gate (`rover_v710_benders_6ring_gate_bps`, `co_names == ()`),
  - Two-Phase Monotone Blocked-Dijkstra Stopped-Cone Decision-Tree Certifier & Solver-Free Verifier
    on cyclic AND-OR e-graphs + 50-trial brute-force oracle soundness parity,
  - `box_filter_4_1635_conesplit_1643leaf_certificate.json` structure & KURAL-3 hygiene,
  - `0003-feat-extract-tw4-dp-coupled-dag-v700.patch` & `standalone_tw4_v700_main_903ba0f8.patch`
    mbox/noreply/KURAL-3 hygiene,
  - `formal/RoverBlockedConeSplitAndBalasFlowSoundness.lean` 20-theorem axiom-checked hygiene,
  - WL-(1,2) TF-IDF Vendi diversity floor (`VS_1 >= 3.0`, `qVS_2 >= 3.0`).
"""
from __future__ import annotations

import ast
import inspect
import itertools
import json
from pathlib import Path
import random
import unittest

from alplab_vendi_ast_synth.rover_box4_conesplit_benders_certifier_v710 import (
    assert_kural3_zero_chr36,
    build_blocked_dijkstra_conesplit_tree,
    compute_v710_operator_vendi_scores,
    rover_v710_benders_6ring_gate_bps,
    verify_conesplit_decision_tree_certificate,
    verify_git_format_patch_hygiene,
)

REPO_ROOT = Path(__file__).resolve().parents[1]


class SubclassInt(int):
    pass


def brute_force_optimal_dag_cost(raw: dict) -> tuple[int, dict[str, str]]:
    """Exact exhaustive oracle over all choice maps for small cyclic e-graphs."""
    nodes = raw["nodes"]
    roots = list(dict.fromkeys(str(r) for r in raw["root_eclasses"]))
    c2n: dict[str, list[str]] = {}
    for nid, nd in sorted(nodes.items()):
        c2n.setdefault(str(nd["eclass"]), []).append(str(nid))
    classes = sorted(c2n.keys())
    best_cost = 10 ** 15
    best_map: dict[str, str] = {}
    for prod in itertools.product(*(c2n[c] for c in classes)):
        cmap = dict(zip(classes, prod))
        state: dict[str, int] = {}
        cyc = False

        def dfs(u: str) -> None:
            nonlocal cyc
            st = state.get(u, 0)
            if st == 2 or cyc:
                return
            if st == 1:
                cyc = True
                return
            state[u] = 1
            nid = cmap[u]
            for ch in nodes[nid]["children"]:
                dfs(str(nodes[ch]["eclass"]))
            state[u] = 2

        for r in roots:
            dfs(r)
        if not cyc:
            tot = sum(int(round(float(nodes[cmap[u]]["cost"]))) for u in state)
            if tot < best_cost:
                best_cost = tot
                best_map = {u: cmap[u] for u in state}
    return best_cost, best_map


class TestBox4ConeSplitBendersAndPatchV710(unittest.TestCase):
    def test_01_pure_ast_gate_zero_globals_and_vetoes(self) -> None:
        self.assertEqual(rover_v710_benders_6ring_gate_bps.__code__.co_names, ())
        src = inspect.getsource(rover_v710_benders_6ring_gate_bps)
        assert_kural3_zero_chr36(src)
        calls = [n for n in ast.walk(ast.parse(src)) if isinstance(n, ast.Call)]
        self.assertEqual(len(calls), 0)
        self.assertEqual(rover_v710_benders_6ring_gate_bps(True, 80, 80, 80, 80, 80), -38000)
        self.assertEqual(rover_v710_benders_6ring_gate_bps(80, False, 80, 80, 80, 80), -38000)
        self.assertEqual(rover_v710_benders_6ring_gate_bps(80.5, 80, 80, 80, 80, 80), -34000)
        self.assertEqual(rover_v710_benders_6ring_gate_bps(SubclassInt(80), 80, 80, 80, 80, 80), -34000)
        self.assertEqual(rover_v710_benders_6ring_gate_bps(-1, 80, 80, 80, 80, 80), -34000)
        self.assertEqual(rover_v710_benders_6ring_gate_bps(101, 80, 80, 80, 80, 80), -34000)
        self.assertEqual(rover_v710_benders_6ring_gate_bps(59, 100, 100, 100, 100, 100), -29500)
        self.assertEqual(rover_v710_benders_6ring_gate_bps(60, 60, 60, 60, 60, 60), 6400)
        self.assertEqual(rover_v710_benders_6ring_gate_bps(100, 100, 100, 100, 100, 100), 76000)

    def test_02_gate_c6_symmetry_and_hessian_pbt(self) -> None:
        rng = random.Random(202611302035)
        for _ in range(400):
            v = [rng.randint(60, 99) for _ in range(6)]
            g00 = rover_v710_benders_6ring_gate_bps(*v)
            rot = rover_v710_benders_6ring_gate_bps(*(v[1:] + v[:1]))
            self.assertEqual(g00, rot)
            g11 = rover_v710_benders_6ring_gate_bps(v[0] + 1, v[1] + 1, v[2], v[3], v[4], v[5])
            g10 = rover_v710_benders_6ring_gate_bps(v[0] + 1, v[1], v[2], v[3], v[4], v[5])
            g01 = rover_v710_benders_6ring_gate_bps(v[0], v[1] + 1, v[2], v[3], v[4], v[5])
            self.assertEqual(g11 - g10 - g01 + g00, 2)
            h11 = rover_v710_benders_6ring_gate_bps(v[0] + 1, v[1], v[2] + 1, v[3], v[4], v[5])
            h01 = rover_v710_benders_6ring_gate_bps(v[0], v[1], v[2] + 1, v[3], v[4], v[5])
            self.assertEqual(h11 - g10 - h01 + g00, 0)

    def test_03_two_phase_dijkstra_conesplit_closes_shared_bus_and_handles_cycles(self) -> None:
        eg = {
            "nodes": {
                "Z.0": {"eclass": "Z", "cost": 0.0, "children": []},
                "IN.0": {"eclass": "IN", "cost": 2.0, "children": ["Z.0"]},
                "BUS.0": {"eclass": "BUS", "cost": 30.0, "children": ["IN.0"]},
                "SH.0": {"eclass": "SH", "cost": 0.0, "children": ["BUS.0"]},
                "A.0": {"eclass": "A", "cost": 25.0, "children": ["IN.0"]},
                "A.1": {"eclass": "A", "cost": 4.0, "children": ["SH.0"]},
                "A.2": {"eclass": "A", "cost": 0.0, "children": ["R.0"]},
                "B.0": {"eclass": "B", "cost": 25.0, "children": ["IN.0"]},
                "B.1": {"eclass": "B", "cost": 5.0, "children": ["BUS.0", "SH.0"]},
                "B.2": {"eclass": "B", "cost": 0.0, "children": ["R.0"]},
                "R.0": {"eclass": "R", "cost": 1.0, "children": ["A.0", "B.0", "Z.0"]},
            },
            "root_eclasses": ["R"],
        }
        opt_cost, opt_wit = brute_force_optimal_dag_cost(eg)
        self.assertEqual(opt_cost, 42)
        cert = build_blocked_dijkstra_conesplit_tree(eg, target_lb=opt_cost)
        self.assertTrue(cert["certified"])
        self.assertEqual(cert["certified_global_lb"], 42)
        ver = verify_conesplit_decision_tree_certificate(
            eg, cert["decision_tree_nodes"], claimed_lb=42, primal_choices=opt_wit
        )
        self.assertTrue(ver["valid_partition"])
        self.assertTrue(ver["sound_lower_bound"])
        self.assertTrue(ver["zero_optimality_gap"])
        self.assertEqual(ver["min_verified_lb"], 42)
        self.assertEqual(ver["primal_verified_dag_cost"], 42)
        cert_over = build_blocked_dijkstra_conesplit_tree(eg, target_lb=43)
        self.assertFalse(cert_over["certified"])
        self.assertLessEqual(cert_over["certified_global_lb"], 42)

    def test_04_random_cyclic_egraphs_soundness_never_overestimates_optimum(self) -> None:
        rng = random.Random(83475)
        for trial in range(50):
            nodes = {"L.0": {"eclass": "L", "cost": float(rng.randint(1, 5)), "children": []}}
            for ci in ("C1", "C2", "C3", "C4"):
                nodes[f"{ci}.0"] = {
                    "eclass": ci,
                    "cost": float(rng.randint(5, 25)),
                    "children": ["L.0"],
                }
                other = rng.choice([x for x in ("C1", "C2", "C3", "C4") if x != ci])
                other2 = rng.choice(["L", other])
                nodes[f"{ci}.1"] = {
                    "eclass": ci,
                    "cost": float(rng.randint(0, 12)),
                    "children": [f"{other}.0", f"{other2}.0"],
                }
            nodes["R.0"] = {"eclass": "R", "cost": 1.0, "children": ["C1.0", "C2.0", "C3.0"]}
            nodes["R.1"] = {"eclass": "R", "cost": 2.0, "children": ["C2.0", "C3.0", "C4.0"]}
            eg = {"nodes": nodes, "root_eclasses": ["R"]}
            opt_cost, opt_wit = brute_force_optimal_dag_cost(eg)
            cert = build_blocked_dijkstra_conesplit_tree(eg, target_lb=opt_cost)
            lb = cert["certified_global_lb"]
            self.assertLessEqual(lb, opt_cost, f"Soundness violation on trial {trial}: lb={lb} > opt={opt_cost}")
            ver = verify_conesplit_decision_tree_certificate(
                eg, cert["decision_tree_nodes"], claimed_lb=lb, primal_choices=opt_wit
            )
            self.assertTrue(ver["valid_partition"])
            self.assertTrue(ver["sound_lower_bound"])
            self.assertLessEqual(ver["min_verified_lb"], opt_cost)

    def test_05_vendi_scores_exceed_konu4_floor(self) -> None:
        scores = compute_v710_operator_vendi_scores()
        self.assertTrue(scores["meets_konu4_vendi_3_0"])
        self.assertGreaterEqual(scores["vs1_shannon"], 3.0)
        self.assertGreaterEqual(scores["qvs2_renyi"], 3.0)

    def test_06_box4_1643leaf_certificate_patches_and_lean_hygiene(self) -> None:
        cert_path = REPO_ROOT / "reports" / "box_filter_4_1635_conesplit_1643leaf_certificate.json"
        rec10_path = (
            REPO_ROOT
            / "upstream_pr_extraction_gym"
            / "rover_tw4_dp_v700_10of10_box4_1635_certified_receipt.json"
        )
        patch_stacked = REPO_ROOT / "upstream_pr_extraction_gym" / "0003-feat-extract-tw4-dp-coupled-dag-v700.patch"
        patch_sa = REPO_ROOT / "upstream_pr_extraction_gym" / "standalone_tw4_v700_main_903ba0f8.patch"
        lean_path = REPO_ROOT / "formal" / "RoverBlockedConeSplitAndBalasFlowSoundness.lean"

        for p in (cert_path, rec10_path, patch_stacked, patch_sa, lean_path):
            self.assertTrue(p.is_file(), f"Missing artifact: {p}")
            txt = p.read_text(encoding="utf-8")
            assert_kural3_zero_chr36(txt)

        for patch_p in (patch_stacked, patch_sa):
            rep = verify_git_format_patch_hygiene(patch_p.read_text(encoding="utf-8"))
            self.assertTrue(rep["valid_mbox"])
            self.assertTrue(rep["noreply_author"])
            self.assertIn("src/extract/tw4_dp_coupled_dag.rs", rep["touched_files"])
            self.assertIn("src/extract/mod.rs", rep["touched_files"])
            self.assertIn("src/main.rs", rep["touched_files"])

        self.assertNotIn("faster_greedy_dag_coupled_postpass", patch_sa.read_text(encoding="utf-8"))

        cert_doc = json.loads(cert_path.read_text(encoding="utf-8"))
        self.assertEqual(cert_doc["work_item"], "IS-AFSPORK-83475C")
        self.assertEqual(cert_doc["certified_global_optimum"], 1635)
        self.assertEqual(cert_doc["closed_dual_interval"], [1635, 1635])
        self.assertEqual(cert_doc["dual_gap_closed_units"], 483)
        self.assertEqual(len(cert_doc["decision_tree_nodes"]), 3285)
        leaves = [n for n in cert_doc["decision_tree_nodes"] if n["kind"] == "leaf"]
        self.assertEqual(len(leaves), 1643)
        self.assertTrue(all(int(n["lb"]) >= 1635 for n in leaves))

        rec10 = json.loads(rec10_path.read_text(encoding="utf-8"))
        self.assertEqual(rec10["global_optimal_certified_count"], 10)
        by_ds = {r["dataset"]: r for r in rec10["rows"]}
        self.assertTrue(by_ds["rover/box_filter_4iteration_egraph.json"]["certified_global_optimal"])
        self.assertEqual(by_ds["rover/box_filter_4iteration_egraph.json"]["global_lb"], 1635)

        lean_txt = lean_path.read_text(encoding="utf-8")
        self.assertNotIn("sorry", lean_txt)
        self.assertEqual(lean_txt.count("#print axioms"), 20)


if __name__ == "__main__":
    unittest.main()
