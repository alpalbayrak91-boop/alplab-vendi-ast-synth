#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: Apache-2.0
"""Unit and property-based tests for CIFT-01 Vendi-EGraph Entropy Pruning."""
from __future__ import annotations

from pathlib import Path
import random
import sys
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from alplab_vendi_ast_synth.vendi_egraph_entropy_pruner import (
    build_coupled_dag_benchmark_suite,
    cift01_vendi_egraph_prune_gate_bps,
    compute_tree_min_costs,
    compute_vendi_vs1_from_sketches,
    exact_coupled_dag_cost,
    prune_egraph_naive_topk,
    prune_egraph_vendi_entropy,
    run_cift01_vendi_egraph_benchmark,
)


class HostileInt(int):
    pass


class TestCift01VendiEGraphEntropyPruner(unittest.TestCase):
    def test_01_vendi_egraph_recovers_exact_coupled_dag_optimum_and_beats_naive_topk(self) -> None:
        res = run_cift01_vendi_egraph_benchmark(budget_k=4)
        self.assertEqual(res["benchmark_count"], 6)
        self.assertEqual(res["saturated_eclass_pruning_pct"], 60.0)
        self.assertLess(res["mean_vendi_egraph_dag_cost"], res["mean_naive_topk_dag_cost"])
        self.assertAlmostEqual(res["mean_vendi_egraph_dag_cost"], res["mean_exact_coupled_dag_cost"], places=6)
        self.assertEqual(res["exact_optimality_gap_pct"], 0.0)
        self.assertGreater(res["dag_cost_reduction_vs_naive_pct"], 10.0)
        self.assertGreater(res["mean_vendi_root_vs1"], res["mean_naive_root_vs1"])
        self.assertGreaterEqual(res["mean_vendi_root_vs1"], 2.50)
        self.assertGreaterEqual(res["gate_bps"], 26800)
        # Ablation without child-set Pareto dominance refinement: 22.3 vs 21.7 (2.765% gap, still beats Naive 27.5)
        res_no_ref = run_cift01_vendi_egraph_benchmark(budget_k=4, refine_child_set_dominance=False)
        self.assertAlmostEqual(res_no_ref["mean_vendi_egraph_dag_cost"], 22.3, places=4)
        self.assertLess(res["mean_vendi_egraph_dag_cost"], res_no_ref["mean_vendi_egraph_dag_cost"])

    def test_02_anchor_tree_cost_monotonicity_invariant_holds_for_all_k(self) -> None:
        suite = build_coupled_dag_benchmark_suite()
        for eg in suite:
            orig_tree = compute_tree_min_costs(eg)
            for k in (1, 2, 3, 4, 6):
                pruned = prune_egraph_vendi_entropy(eg, budget_k=k)
                pruned_tree = compute_tree_min_costs(pruned)
                for r in eg.roots:
                    self.assertAlmostEqual(orig_tree[r], pruned_tree[r], places=9)

    def test_03_psd_quadratic_cosine_vendi_bounds(self) -> None:
        # Identical vectors -> VS_1 == 1.0
        same = [(1.0, 0.0, 0.0, 0.0)] * 4
        self.assertAlmostEqual(compute_vendi_vs1_from_sketches(same), 1.0, places=9)
        # Antipodal pair (-1 dot product -> K_12 = 0) -> exact VS_1 == 2.0
        anti = [(1.0, 0.0, 0.0, 0.0), (-1.0, 0.0, 0.0, 0.0)]
        self.assertAlmostEqual(compute_vendi_vs1_from_sketches(anti), 2.0, places=9)

    def test_04_pure_ast_5ring_gate_and_1000_point_supermodular_pbt(self) -> None:
        self.assertEqual(cift01_vendi_egraph_prune_gate_bps.__code__.co_names, ())
        self.assertEqual(cift01_vendi_egraph_prune_gate_bps(60, 60, 60, 60, 60), 4800)
        self.assertEqual(cift01_vendi_egraph_prune_gate_bps(80, 80, 80, 80, 80), 26800)
        self.assertEqual(cift01_vendi_egraph_prune_gate_bps(100, 100, 100, 100, 100), 58800)
        self.assertEqual(cift01_vendi_egraph_prune_gate_bps(True, 80, 80, 80, 80), -32000)
        self.assertEqual(cift01_vendi_egraph_prune_gate_bps(HostileInt(80), 80, 80, 80, 80), -34000)
        self.assertEqual(cift01_vendi_egraph_prune_gate_bps(59, 80, 80, 80, 80), -28000)
        self.assertEqual(cift01_vendi_egraph_prune_gate_bps(101, 80, 80, 80, 80), -30000)

        rng = random.Random(20261201)
        for _ in range(1000):
            pt = [rng.randint(60, 99) for _ in range(5)]
            b = cift01_vendi_egraph_prune_gate_bps(*pt)
            for i in range(5):
                j = (i + 1) % 5
                pi, pj, pij = list(pt), list(pt), list(pt)
                pi[i] += 1
                pj[j] += 1
                pij[i] += 1
                pij[j] += 1
                fi = cift01_vendi_egraph_prune_gate_bps(*pi)
                fj = cift01_vendi_egraph_prune_gate_bps(*pj)
                fij = cift01_vendi_egraph_prune_gate_bps(*pij)
                self.assertGreater(fi, b)
                self.assertEqual(fij - fi - fj + b, 2)

    def test_05_zero_chr36_hygiene(self) -> None:
        for rel in (
            "src/alplab_vendi_ast_synth/vendi_egraph_entropy_pruner.py",
            "tests/test_vendi_egraph_entropy_pruner.py",
        ):
            self.assertNotIn(chr(36), (REPO_ROOT / rel).read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
