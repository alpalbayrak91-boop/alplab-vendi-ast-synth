# SPDX-License-Identifier: MIT
"""Unit tests for KONU-4 & IS-GUNDEM-08 OpenAlex 5-Pair AST Transfer Vitrin.

Cost: 0.0000 USD | ASCII-36 count: 0.
"""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path
import sys
import unittest

_HERE = Path(__file__).resolve()
for _cand_dir in (_HERE.parent, _HERE.parent.parent):
    if (_cand_dir / "openalex_5pair_ast_transfer_vitrin.py").exists():
        if str(_cand_dir) not in sys.path:
            sys.path.insert(0, str(_cand_dir))

from openalex_5pair_ast_transfer_vitrin import (
    AstCandidateSpec,
    OPENALEX_5PAIR_LEDGER,
    PORTFOLIO_8_AST_SOURCES,
    canonical_lyndon_rotation,
    duval_lyndon_factorization,
    exact_closed_ebh_fraction,
    op_affine_noise_symbol_allocation_auditor,
    op_duval_lyndon_cyclic_ring_ast_canonicalizer,
    op_k4_openalex_5ast_transfer_gate_bps,
    op_lex_groebner_polynomial_guard_normalizer,
    op_matroid_intersection_dual_budget_ast_selector,
    op_modular_decomposition_iai_ingredient_extractor,
    run_full_vitrin_benchmark,
    schur_hadamard_ast_vendi_portfolio,
)


class TestOpenAlexFivePairAstTransferVitrin(unittest.TestCase):
    def test_01_openalex_ledger_completeness_and_three_sentences(self) -> None:
        self.assertEqual(len(OPENALEX_5PAIR_LEDGER), 5)
        seen_ids = set()
        for pair in OPENALEX_5PAIR_LEDGER:
            self.assertNotIn(pair.method_concept_id, seen_ids)
            seen_ids.add(pair.method_concept_id)
            self.assertEqual(len(pair.proposal_tr_3_sentences), 3)
            for sent in pair.proposal_tr_3_sentences:
                self.assertTrue(sent.endswith("."))
                self.assertGreater(len(sent), 40)
            self.assertGreater(pair.laplace_ratio_se, Fraction(50, 1))
            self.assertGreater(pair.laplace_ratio_target, Fraction(600, 1))

    def test_02_exact_laplace_ratios(self) -> None:
        by_id = {p.pair_id: p for p in OPENALEX_5PAIR_LEDGER}
        self.assertEqual(by_id["MT-K4-01"].laplace_ratio_se, Fraction(1967, 4))
        self.assertEqual(by_id["MT-K4-02"].laplace_ratio_se, Fraction(1122, 3))
        self.assertEqual(by_id["MT-K4-03"].laplace_ratio_se, Fraction(1566, 6))
        self.assertEqual(by_id["MT-K4-04"].laplace_ratio_se, Fraction(1656, 32))
        self.assertEqual(by_id["MT-K4-05"].laplace_ratio_se, Fraction(686, 1))

    def test_03_groebner_normalizer_collapses_polynomial_clones(self) -> None:
        clones = [
            "(x - y) * (x + y)",
            "x * x - y * y",
            "x ** 2 + x * y - y * x - y ** 2",
            "(x + y) * x - (x + y) * y",
        ]
        normed = {op_lex_groebner_polynomial_guard_normalizer(c) for c in clones}
        self.assertEqual(normed, {"x ** 2 - y ** 2"})
        zero_id = op_lex_groebner_polynomial_guard_normalizer("(x - y) * (x + y) - (x * x - y * y)")
        self.assertEqual(zero_id, "0")

    def test_04_groebner_multivariate_ideal_reduction(self) -> None:
        rem1 = op_lex_groebner_polynomial_guard_normalizer(
            "x * x + 2 * x * y + y * y",
            ideal_generators_src=("x + y - 3",),
        )
        self.assertEqual(rem1, "9")
        rem2 = op_lex_groebner_polynomial_guard_normalizer(
            "x ** 2 + y ** 2",
            ideal_generators_src=("x * y - 1", "x - y"),
        )
        self.assertEqual(rem2, "2")

    def test_05_affine_auditor_eliminates_interval_dependency_fp(self) -> None:
        res = op_affine_noise_symbol_allocation_auditor(
            "[0] * ((n + 8) - n)",
            {"n": (0, 2_000_000)},
            max_safe_elements=1_000_000,
        )
        self.assertEqual(res["naive_verdict"], "REJECT_INTERVAL_ALLOCATION_BOMB")
        self.assertEqual(res["affine_verdict"], "PASS_SAFE_ALLOCATION")
        self.assertEqual(res["affine_interval"], (8.0, 8.0))
        self.assertEqual(res["affine_radius"], 0.0)

    def test_06_affine_auditor_catches_genuine_uncorrelated_bomb(self) -> None:
        res = op_affine_noise_symbol_allocation_auditor(
            "[0] * (2 * n + m)",
            {"n": (0, 400_000), "m": (0, 300_000)},
            max_safe_elements=1_000_000,
        )
        self.assertEqual(res["affine_verdict"], "REJECT_AFFINE_ALLOCATION_BOMB")
        self.assertEqual(res["affine_interval"], (0.0, 1_100_000.0))

    def test_07_affine_soundness_over_exhaustively_sampled_grid(self) -> None:
        expr = "(a - b) * (a + b) - a * a + 2 * b"
        bounds = {"a": (-5, 7), "b": (-4, 6)}
        res = op_affine_noise_symbol_allocation_auditor(expr, bounds, max_safe_elements=10_000)
        lo_af, hi_af = res["affine_interval"]
        for a in range(-5, 8):
            for b in range(-4, 7):
                exact_val = (a - b) * (a + b) - a * a + 2 * b
                self.assertLessEqual(lo_af, exact_val)
                self.assertGreaterEqual(hi_af, exact_val)

    def test_08_modular_decomposition_extracts_gallai_parallel_comodule_and_rejects_chain(self) -> None:
        chain_src = """
def chain_fn(dist_km, weight_kg, fee_bps):
    scaled_d = dist_km * 12 + 5
    fuel_idx = scaled_d * 3 + 1
    band_cost = fuel_idx + 40
    return band_cost + weight_kg * fee_bps
"""
        chain_out = op_modular_decomposition_iai_ingredient_extractor(chain_src)
        self.assertEqual(chain_out["autonomous_module_count"], 0)

        diamond_src = """
def diamond_fn(raw_km, tax_bps):
    norm_d = raw_km + 10
    short_leg = norm_d * 3 + 1
    long_leg = norm_d * 5 - 2
    merged_fare = short_leg + long_leg
    return merged_fare + tax_bps
"""
        out = op_modular_decomposition_iai_ingredient_extractor(diamond_src)
        self.assertGreaterEqual(out["autonomous_module_count"], 1)
        spans = [m["span"] for m in out["modules"]]
        self.assertIn((1, 2), spans)
        mod_12 = [m for m in out["modules"] if m["span"] == (1, 2)][0]
        self.assertEqual(mod_12["inputs"], ["norm_d"])
        self.assertEqual(mod_12["outputs"], ["long_leg", "short_leg"])

    def test_09_matroid_intersection_beats_greedy_and_matches_bruteforce(self) -> None:
        pool = (
            AstCandidateSpec("op_heavy_trap", "fam_A", 0b001, 10),
            AstCandidateSpec("op_a_alt", "fam_A", 0b010, 9),
            AstCandidateSpec("op_b_comp", "fam_B", 0b001, 8),
            AstCandidateSpec("op_c_orth", "fam_C", 0b100, 7),
        )
        caps = {"fam_A": 1, "fam_B": 1, "fam_C": 1}
        res = op_matroid_intersection_dual_budget_ast_selector(pool, caps)
        self.assertEqual(res["greedy_weight"], 17)
        self.assertEqual(res["optimal_weight"], 24)
        self.assertTrue(res["m1_valid"])
        self.assertTrue(res["m2_valid"])

    def test_10_duval_lyndon_factorization_and_rotation_invariance(self) -> None:
        seq = (4, 2, 4, 3, 1, 2, 1)
        factors = duval_lyndon_factorization(seq)
        reconstructed = tuple(x for fac in factors for x in fac)
        self.assertEqual(reconstructed, seq)
        self.assertTrue(all(factors[i] >= factors[i + 1] for i in range(len(factors) - 1)))

        ring = (8, 3, 9, 1, 6, 2)
        canon_set = {
            op_duval_lyndon_cyclic_ring_ast_canonicalizer(ring[s:] + ring[:s])["canonical_ast_src"]
            for s in range(6)
        }
        self.assertEqual(len(canon_set), 1)
        _, min_rot = canonical_lyndon_rotation(ring)
        self.assertEqual(min_rot, (1, 6, 2, 8, 3, 9))

    def test_11_vendi_portfolio_exceeds_target_and_is_strictly_pd(self) -> None:
        vm = schur_hadamard_ast_vendi_portfolio(PORTFOLIO_8_AST_SOURCES)
        self.assertEqual(vm["n_operators"], 8)
        self.assertGreaterEqual(vm["VS_1"], 6.5)
        self.assertGreaterEqual(vm["qVS_2"], 6.0)
        self.assertGreater(vm["min_eig"], 0.2)
        self.assertGreater(vm["min_vas_1"], 0.5)
        self.assertGreater(vm["min_vas_2"], 0.4)

    def test_12_closed_ebh_strictly_dominates_standard_ebh(self) -> None:
        e_vals = (
            Fraction(40, 1),
            Fraction(9, 2),
            Fraction(9, 2),
            Fraction(9, 2),
            Fraction(9, 2),
            Fraction(9, 2),
            Fraction(9, 2),
            Fraction(9, 2),
        )
        out = exact_closed_ebh_fraction(e_vals, Fraction(1, 5))
        self.assertEqual(out["standard_ebh_count"], 1)
        self.assertEqual(out["closed_ebh_count"], 8)
        self.assertEqual(out["subsets_checked"], 255)

    def test_13_six_ring_pure_ast_gate_invariants(self) -> None:
        self.assertEqual(op_k4_openalex_5ast_transfer_gate_bps.__code__.co_names, ())
        self.assertEqual(op_k4_openalex_5ast_transfer_gate_bps(False, 80, 80, 80, 80, 80), -35000)
        self.assertEqual(op_k4_openalex_5ast_transfer_gate_bps(None, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(op_k4_openalex_5ast_transfer_gate_bps(80.0, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(op_k4_openalex_5ast_transfer_gate_bps(80 + 0j, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(op_k4_openalex_5ast_transfer_gate_bps(float("nan"), 80, 80, 80, 80, 80), -31000)
        self.assertEqual(op_k4_openalex_5ast_transfer_gate_bps({1: 2}, 80, 80, 80, 80, 80), -31000)
        self.assertEqual(op_k4_openalex_5ast_transfer_gate_bps("80", 80, 80, 80, 80, 80), -31000)
        self.assertEqual(op_k4_openalex_5ast_transfer_gate_bps(59, 60, 60, 60, 60, 60), -28500)
        self.assertEqual(op_k4_openalex_5ast_transfer_gate_bps(60, 60, 60, 60, 60, 60), 6600)
        self.assertEqual(op_k4_openalex_5ast_transfer_gate_bps(80, 80, 80, 80, 80, 80), 33000)
        self.assertEqual(op_k4_openalex_5ast_transfer_gate_bps(100, 100, 100, 100, 100, 100), 69000)

    def test_14_zero_ascii36_across_module_and_tests(self) -> None:
        here = Path(__file__).resolve()
        candidates = [
            here,
            here.parent / "openalex_5pair_ast_transfer_vitrin.py",
            here.parent.parent / "openalex_5pair_ast_transfer_vitrin.py",
        ]
        checked = 0
        for p in candidates:
            if p.exists():
                self.assertNotIn(chr(36), p.read_text(encoding="utf-8"))
                checked += 1
        self.assertGreaterEqual(checked, 2)

    def test_15_full_benchmark_runner(self) -> None:
        res = run_full_vitrin_benchmark()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["cost_usd"], "0.0000 USD")


if __name__ == "__main__":
    unittest.main()
