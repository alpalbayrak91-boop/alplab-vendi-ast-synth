#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: Apache-2.0
from __future__ import annotations

import inspect
import json
import pathlib
import unittest

from alplab_vendi_ast_synth.rover_k4_shared_bus_and_or_cut_v35 import (
    build_k4_trap_witness_egraph,
    exact_reduce_egraph_kernel,
    extract_k4_shared_bus_tw_dp,
    greedy_dag_baseline,
    rover_k4_6ring_pure_ast_gate_bps,
    separate_minimal_and_or_blocking_cuts,
    vendi_score_q1_ast_operators,
    vendi_score_q1_raw_ast_cone,
    verify_dag_extraction_stdlib,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class EvilInt(int):
    pass


class TestRoverK4SharedBusAndOrCutV35(unittest.TestCase):
    def test_01_zero_chr36_and_pure_ast_co_names_empty(self) -> None:
        mod_file = REPO_ROOT / "src" / "alplab_vendi_ast_synth" / "rover_k4_shared_bus_and_or_cut_v35.py"
        lean_file = REPO_ROOT / "formal" / "RoverSharedBusK4TreewidthDpSoundness.lean"
        rpt_file = REPO_ROOT / "reports" / "rover_7bench_exact_and_or_cut_receipt_20261130.json"
        for f in (mod_file, lean_file, rpt_file, pathlib.Path(__file__).resolve()):
            self.assertEqual(f.read_bytes().count(36), 0, f"chr36 in {f}")
        self.assertEqual(rover_k4_6ring_pure_ast_gate_bps.__code__.co_names, ())

    def test_02_pure_ast_6ring_gate_bounds_hostile_and_cyclic_hessian(self) -> None:
        fn = rover_k4_6ring_pure_ast_gate_bps
        for bad in (True, False, None, 80.0, "80", 80 + 0j, EvilInt(80)):
            self.assertEqual(fn(bad, 80, 80, 80, 80, 80), -31000)  # type: ignore[arg-type]
        self.assertEqual(fn(-1, 80, 80, 80, 80, 80), -29000)
        self.assertEqual(fn(101, 80, 80, 80, 80, 80), -29000)
        self.assertEqual(fn(59, 100, 100, 100, 100, 100), -26000)
        self.assertEqual(fn(60, 60, 60, 60, 60, 60), 40800)
        self.assertEqual(fn(100, 100, 100, 100, 100, 100), 120000)
        # Cyclic C6 symmetry and exact mixed discrete Hessian == +2 bps on all 6 cyclic edges
        base = [71, 77, 83, 89, 93, 97]
        vals = {fn(*(base[k:] + base[:k])) for k in range(6)}
        self.assertEqual(len(vals), 1)
        for idx in range(6):
            nxt = (idx + 1) % 6
            p00 = list(base)
            p10 = list(base); p10[idx] += 1
            p01 = list(base); p01[nxt] += 1
            p11 = list(base); p11[idx] += 1; p11[nxt] += 1
            hess = fn(*p11) - fn(*p10) - fn(*p01) + fn(*p00)
            self.assertEqual(hess, 2)

    def test_03_k4_shared_bus_escapes_all14_subset_local_minimum_trap(self) -> None:
        eg = build_k4_trap_witness_egraph(c_tap=10.0, delta=12.0, c_bus=40.0)
        base_ch = greedy_dag_baseline(eg)
        base_ver = verify_dag_extraction_stdlib(eg, base_ch)
        self.assertAlmostEqual(base_ver["dag_cost"], 88.0)
        # Verify every 1-, 2-, and 3-consumer switch strictly worsens cost (116, 104, 92 > 88)
        for mask in range(1, 15):
            ch = dict(base_ch)
            ch["bus"] = "bus_op"
            for i in range(4):
                if (mask >> i) & 1:
                    ch[f"cons_{i}"] = f"shared_{i}"
            v = verify_dag_extraction_stdlib(eg, ch)
            self.assertGreater(v["dag_cost"], 88.0)
        # Simultaneous k=4 shared-bus extractor achieves global optimum 80.0 < 88.0
        res = extract_k4_shared_bus_tw_dp(eg, min_fanout_k=4)
        self.assertAlmostEqual(res["dag_cost"], 80.0)
        self.assertAlmostEqual(res["delta_vs_baseline"], -8.0)

    def test_04_exact_minimal_and_or_blocking_cut_closes_diamond_gap(self) -> None:
        diamond_eg = {
            "nodes": {
                "w_leaf": {"eclass": "W", "cost": 10.0, "children": []},
                "l_op": {"eclass": "L", "cost": 1.0, "children": ["W"]},
                "r_op": {"eclass": "R", "cost": 1.0, "children": ["W"]},
                "u_add": {"eclass": "U", "cost": 1.0, "children": ["L", "R"]},
            },
            "root_eclasses": ["U"],
        }
        cuts = separate_minimal_and_or_blocking_cuts(diamond_eg)
        root_cut_sets = [set(c.cut_eclasses) for c in cuts if c.target_eclass == "U"]
        self.assertTrue(any(len(cs) == 1 for cs in root_cut_sets))
        red = exact_reduce_egraph_kernel(diamond_eg)
        self.assertEqual(red["reduced_eclasses"], 4)

    def test_05_vendi_ast_diversity_exceeds_konu4_target_3_00(self) -> None:
        op_sources = [
            inspect.getsource(verify_dag_extraction_stdlib),
            inspect.getsource(exact_reduce_egraph_kernel),
            inspect.getsource(separate_minimal_and_or_blocking_cuts),
            inspect.getsource(extract_k4_shared_bus_tw_dp),
            inspect.getsource(vendi_score_q1_ast_operators),
            inspect.getsource(rover_k4_6ring_pure_ast_gate_bps),
        ]
        raw_vs1 = vendi_score_q1_raw_ast_cone(op_sources)
        vs1 = vendi_score_q1_ast_operators(op_sources)
        self.assertLess(raw_vs1, 2.50)
        self.assertGreaterEqual(vs1, 3.00, f"Expected skeleton-free VS_1 >= 3.00, got {vs1}")
        # Verify alpha-renamed clones collapse to exact VS_1 == 1.000000
        clone_a = "def f(x, y):\n    while x < y:\n        x = x + 1\n    return x\n"
        clone_b = "def g(u, v):\n    while u < v:\n        u = u + 1\n    return u\n"
        self.assertAlmostEqual(vendi_score_q1_ast_operators([clone_a, clone_b]), 1.0, places=6)

    def test_06_rover_7bench_certified_receipt_integrity(self) -> None:
        rpt_file = REPO_ROOT / "reports" / "rover_7bench_exact_and_or_cut_receipt_20261130.json"
        doc = json.loads(rpt_file.read_text(encoding="utf-8"))
        self.assertEqual(doc["currency"], "USD")
        self.assertEqual(doc["cost_usd"], "0.0000 USD")
        benches = {b["name"]: b for b in doc["benchmarks"]}
        self.assertEqual(len(benches), 7)
        self.assertEqual(benches["box_filter_3iteration_egraph.json"]["certified_dag_cost"], 1701.0)
        self.assertEqual(benches["box_filter_5iteration_egraph.json"]["certified_dag_cost"], 1819.0)
        self.assertTrue(benches["box_filter_5iteration_egraph.json"]["global_optimal"])
        self.assertEqual(benches["fir_8_tap_5iteration_egraph.json"]["certified_dag_cost"], 5936.0)
        self.assertTrue(benches["fir_8_tap_5iteration_egraph.json"]["global_optimal"])
        self.assertEqual(benches["box_filter_4iteration_egraph.json"]["best_verified_dag_cost"], 1635.0)


if __name__ == "__main__":
    unittest.main()
