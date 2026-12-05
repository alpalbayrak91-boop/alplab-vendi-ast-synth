# SPDX-License-Identifier: MIT
"""Unit tests for Versioned E-Graph Abstract Interpretation + Vendi AST-Operator v7.9.0."""

from __future__ import annotations

import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from alplab_vendi_ast_synth.versioned_egraph_ai_vendi_v79 import (
    AstCandidate,
    Interval,
    VersionedEGraphState,
    compute_vendi_scores,
    incumbent_as_ingredient_vendi_select,
    join_versioned_states,
    run_uncolored_diamond_baseline,
    run_unstructured_loop_eqsat_ai,
    run_v79_benchmark,
    run_versioned_diamond_ai,
    versioned_egraph_ai_v79_ast_gate,
)


class TestVersionedEGraphAIVendiV79(unittest.TestCase):
    def test_diamond_zero_context_leak_vs_uncolored(self) -> None:
        shared = ["x", "y", "z", "w"]
        then_eqs = [("y", "x"), ("z", "x")]
        else_eqs = [("y", "x"), ("z", "w")]
        uncolored = run_uncolored_diamond_baseline(shared, then_eqs, else_eqs)
        # Uncolored baseline leaks branch-only equalities and merges x == w!
        self.assertIn(("x", "z"), uncolored)
        self.assertIn(("w", "x"), uncolored)

        merged, versioned = run_versioned_diamond_ai(
            shared,
            then_eqs,
            else_eqs,
            then_bounds={"x": Interval(0, 10)},
            else_bounds={"x": Interval(5, 20)},
        )
        # Versioned EqSat-AI preserves ONLY shared equality (x == y), 0 leaks, 0 ASSUME nodes.
        self.assertEqual(versioned, {("x", "y")})
        self.assertEqual(merged.var_interval("x"), Interval(0, 20))
        self.assertEqual(merged.assume_nodes_created, 0)

    def test_local_decreasing_rewrite_and_singleton_folding(self) -> None:
        st = VersionedEGraphState()
        x = st.add_sym("x", Interval(5, 5))
        two = st.add_const(2)
        zero = st.add_const(0)
        prod = st.add_node("mul", (x, two))
        expr = st.add_node("add", (prod, zero))
        st.set_var("x", x)
        st.set_var("res", expr)
        st.local_decreasing_saturate()
        self.assertEqual(st.var_interval("res"), Interval.const(10))
        self.assertTrue(st.are_equal(st.get_var("res"), st.add_const(10)))

    def test_unstructured_loop_widening_terminates_soundly(self) -> None:
        res = run_unstructured_loop_eqsat_ai(init_i=0, step=1, max_iters=16)
        self.assertTrue(res["converged"])
        self.assertLessEqual(res["iters_used"], 4)
        self.assertEqual(res["i_interval"], Interval(0, None))
        self.assertTrue(res["acc_eq_x"])
        self.assertTrue(res["y_eq_x"])
        self.assertEqual(res["assume_nodes_created"], 0)

    def test_vendi_vs1_above_3_and_vas2_clone_detection(self) -> None:
        pool = [
            AstCandidate("a", "x + y", ("op:add", "var:x", "var:y"), 3, True),
            AstCandidate("a_clone", "x + y", ("op:add", "var:x", "var:y"), 3, True),
            AstCandidate("b", "a * b", ("op:mul", "var:a", "var:b"), 3, True),
            AstCandidate("c", "clip(z)", ("op:clip", "var:z", "iv:0_10"), 3, True),
            AstCandidate("d", "widen(i)", ("op:widen", "var:i", "pat:loop"), 4, True),
            AstCandidate("unsafe", "leak", ("op:assume",), 1, False),
        ]
        # Verify VAS_2 ranks duplicate clone lower than unique candidates
        scores_with_clone = compute_vendi_scores(pool[:5])
        self.assertLess(scores_with_clone["vas2_loo"][0], scores_with_clone["vas2_loo"][2])
        self.assertLess(scores_with_clone["vas2_loo"][1], scores_with_clone["vas2_loo"][3])

        selected, vendi = incumbent_as_ingredient_vendi_select(pool, k=4)
        self.assertEqual(len(selected), 4)
        self.assertTrue(all(c.context_safe for c in selected))
        self.assertGreaterEqual(vendi["vs1"], 3.0)
        self.assertGreaterEqual(vendi["vs2"], 3.0)

    def test_pure_ast_zero_global_gate_and_chr36(self) -> None:
        self.assertEqual(versioned_egraph_ai_v79_ast_gate.__code__.co_names, ())
        src_path = SRC / "alplab_vendi_ast_synth" / "versioned_egraph_ai_vendi_v79.py"
        self.assertEqual(src_path.read_text(encoding="utf-8").count(chr(36)), 0)
        # Fail-closed checks
        self.assertEqual(versioned_egraph_ai_v79_ast_gate(True, 100, 100, 3000), -35000)
        self.assertEqual(versioned_egraph_ai_v79_ast_gate(1, 100, 100, 3500), -31000)
        self.assertEqual(versioned_egraph_ai_v79_ast_gate(-1, 100, 100, 3500), -31000)
        self.assertEqual(versioned_egraph_ai_v79_ast_gate(0, 99, 100, 3500), -28000)
        self.assertEqual(versioned_egraph_ai_v79_ast_gate(0, 100, 100, 2499), -28000)
        # Pass & monotonicity
        g1 = versioned_egraph_ai_v79_ast_gate(0, 100, 100, 2500)
        g2 = versioned_egraph_ai_v79_ast_gate(0, 100, 100, 3500)
        g3 = versioned_egraph_ai_v79_ast_gate(0, 100, 100, 9000)
        self.assertEqual(g1, 60000)
        self.assertEqual(g2, 64000)
        self.assertEqual(g3, 76800)
        self.assertLess(g1, g2)
        self.assertLess(g2, g3)

    def test_full_24_program_benchmark(self) -> None:
        rep = run_v79_benchmark()
        self.assertEqual(rep["total_cfg_cases"], 24)
        self.assertEqual(rep["uncolored_leaks"], 24)
        self.assertEqual(rep["versioned_leaks"], 0)
        self.assertEqual(rep["join_exact_ok"], 24)
        self.assertTrue(rep["loop_converged"])
        self.assertGreaterEqual(rep["vs1"], 3.0)
        self.assertGreaterEqual(rep["gate_bps"], 62000)


if __name__ == "__main__":
    unittest.main()
