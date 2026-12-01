# SPDX-License-Identifier: MIT
"""Unit tests for CIFT-01 Vendi-EGraph Beam Extractor and Equality Saturation Pruner."""

from __future__ import annotations

import unittest

from alplab_vendi_ast_synth.cift01_vendi_egraph_pruner import (
    build_normalized_feature_gram,
    cift01_vendi_egraph_beam_gate_bps,
    compute_vendi_scores_from_gram,
    run_coupled_diamond_suite,
    run_nonmonotone_eqsat_benchmark,
)


class TestCift01VendiEGraphPruner(unittest.TestCase):
    def test_pure_ast_5ring_gate_invariants_and_hostile_probes(self) -> None:
        code_obj = cift01_vendi_egraph_beam_gate_bps.__code__
        self.assertEqual(code_obj.co_names, ())
        self.assertEqual(cift01_vendi_egraph_beam_gate_bps(60, 60, 60, 60, 60), 6000)
        self.assertEqual(cift01_vendi_egraph_beam_gate_bps(80, 80, 80, 80, 80), 32000)
        self.assertEqual(cift01_vendi_egraph_beam_gate_bps(100, 100, 100, 100, 100), 66000)
        self.assertEqual(cift01_vendi_egraph_beam_gate_bps(59, 100, 100, 100, 100), -27000)
        self.assertEqual(cift01_vendi_egraph_beam_gate_bps(-1, 80, 80, 80, 80), -30000)
        self.assertEqual(cift01_vendi_egraph_beam_gate_bps(101, 80, 80, 80, 80), -30000)
        self.assertEqual(cift01_vendi_egraph_beam_gate_bps(True, 80, 80, 80, 80), -32000)  # type: ignore[arg-type]
        self.assertEqual(cift01_vendi_egraph_beam_gate_bps(False, 80, 80, 80, 80), -32000)  # type: ignore[arg-type]
        self.assertEqual(cift01_vendi_egraph_beam_gate_bps(80.0, 80, 80, 80, 80), -34000)  # type: ignore[arg-type]
        self.assertEqual(cift01_vendi_egraph_beam_gate_bps("80", 80, 80, 80, 80), -34000)  # type: ignore[arg-type]
        self.assertEqual(cift01_vendi_egraph_beam_gate_bps(None, 80, 80, 80, 80), -34000)  # type: ignore[arg-type]

        class SubInt(int):
            pass

        self.assertEqual(cift01_vendi_egraph_beam_gate_bps(SubInt(80), 80, 80, 80, 80), -32000)
        # Cyclic mixed second difference == +2 bps
        h01 = (
            cift01_vendi_egraph_beam_gate_bps(76, 83, 70, 90, 65)
            - cift01_vendi_egraph_beam_gate_bps(76, 82, 70, 90, 65)
            - cift01_vendi_egraph_beam_gate_bps(75, 83, 70, 90, 65)
            + cift01_vendi_egraph_beam_gate_bps(75, 82, 70, 90, 65)
        )
        self.assertEqual(h01, 2)

    def test_two_path_vendi_gram_parity(self) -> None:
        orth_vecs = [{"a": 1.0}, {"b": 1.0}, {"c": 1.0}, {"d": 1.0}]
        g4 = build_normalized_feature_gram(orth_vecs)
        res4 = compute_vendi_scores_from_gram(g4)
        self.assertAlmostEqual(res4["vs1"], 4.0, places=9)
        self.assertAlmostEqual(res4["vs2_eig"], 4.0, places=9)
        self.assertLess(res4["vs2_abs_diff"], 1e-12)

        dup_vecs = [{"a": 1.0, "b": 1.0} for _ in range(4)]
        g1 = build_normalized_feature_gram(dup_vecs)
        res1 = compute_vendi_scores_from_gram(g1)
        self.assertAlmostEqual(res1["vs1"], 1.0, places=9)
        self.assertAlmostEqual(res1["vs2_trace"], 1.0, places=9)

    def test_coupled_diamond_beam_dag_recovers_global_optimum(self) -> None:
        summary = run_coupled_diamond_suite(beam_width=4)
        self.assertEqual(summary["instance_count"], 10)
        self.assertEqual(summary["vendi_strict_wins_over_greedy"], 10)
        self.assertEqual(summary["vendi_exact_opt_hits"], 10)
        self.assertLess(summary["total_vendi_dag_cost"], summary["total_greedy_dag_cost"])
        self.assertGreaterEqual(summary["mean_vendi_cl_vs1"], 3.0)
        self.assertGreater(summary["mean_vendi_cl_vs1"], summary["mean_greedy_cl_vs1"] + 1.5)

    def test_nonmonotone_eqsat_wave_pruner_escapes_clone_trap(self) -> None:
        bench = run_nonmonotone_eqsat_benchmark(beam_width=6, waves=5)
        self.assertEqual(bench["task_count"], 8)
        self.assertGreater(bench["vendi_opt_hits"], bench["greedy_opt_hits"])
        self.assertLess(bench["total_vendi_dag_cost"], bench["total_greedy_dag_cost"])
        self.assertGreaterEqual(bench["mean_vendi_vs1"], 3.0)
        self.assertGreater(bench["mean_vendi_vs1"], bench["mean_greedy_vs1"])

    def test_deep_height_egraph_cone_seed(self) -> None:
        from alplab_vendi_ast_synth.cift01_vendi_egraph_pruner import (
            parse_extraction_gym_egraph,
            run_beam_dag_extractor,
        )
        nodes = {"0__0": {"op": "leaf", "cost": 1.0, "eclass": "0", "children": []}}
        for depth in range(1, 9):
            nodes[f"{depth}__0"] = {
                "op": "unary",
                "cost": 1.0,
                "eclass": str(depth),
                "children": [f"{depth - 1}__0"],
            }
        spec = parse_extraction_gym_egraph({"nodes": nodes, "root_eclasses": ["8"]})
        res = run_beam_dag_extractor(spec, beam_width=4, mode="vendi_pareto", passes=2)
        self.assertEqual(res["dag_cost"], 9.0)


if __name__ == "__main__":
    unittest.main()
