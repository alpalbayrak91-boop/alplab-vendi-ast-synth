# SPDX-License-Identifier: MIT
"""Unit tests for KONU-4 v7.2.0 Ordered-WL Schur-Gram Vendi-Pareto IaI AST Splicer
and Declaration-Boundary FormalConjectures Radar."""
from __future__ import annotations

from fractions import Fraction
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
for cand_dir in (ROOT / "src", ROOT / "tools", ROOT):
    if cand_dir.exists() and str(cand_dir) not in sys.path:
        sys.path.insert(0, str(cand_dir))

try:
    from alplab_vendi_ast_synth.k4_fc_ast_vendi_radar_splicer import (
        build_schur_gram_matrix,
        compute_vendi_metrics,
        default_k4_operator_pool,
        scan_fc_declaration_sorries,
        select_iai_vendi_pareto_subset,
        verify_all_math_claims,
        verify_erdos21_degree_profiles,
        verify_erdos359_sequence,
        verify_firstproof4_degree,
        verify_hesse_sic_povm_cyclotomic,
        verify_nisan_example_small_n,
        verify_oeis_a158110,
    )
except ImportError:
    from k4_fc_ast_vendi_radar_splicer import (
        build_schur_gram_matrix,
        compute_vendi_metrics,
        default_k4_operator_pool,
        scan_fc_declaration_sorries,
        select_iai_vendi_pareto_subset,
        verify_all_math_claims,
        verify_erdos21_degree_profiles,
        verify_erdos359_sequence,
        verify_firstproof4_degree,
        verify_hesse_sic_povm_cyclotomic,
        verify_nisan_example_small_n,
        verify_oeis_a158110,
    )


class TestK4FcAstVendiRadarSplicer(unittest.TestCase):
    def test_fc_scan_1_no_trailing_answer_sorry_leak(self) -> None:
        sample = (
            "@[category test, AMS 11]\n"
            "theorem hasEqualLcmTuple_six_ten_fifteen : True := by\n"
            "  trivial\n\n"
            "def erdos_856.answer : Nat -> Nat := sorry\n\n"
            "@[category research open, question value, AMS 11]\n"
            "theorem erdos_856 : True := by\n"
            "  sorry\n"
        )
        recs = scan_fc_declaration_sorries(sample, "FormalConjectures/ErdosProblems/856.lean")
        by_name = {r.decl_name: r for r in recs}
        self.assertEqual(by_name["hasEqualLcmTuple_six_ten_fifteen"].status, "ALREADY_PROVED")
        self.assertFalse(by_name["hasEqualLcmTuple_six_ten_fifteen"].has_direct_sorry)
        self.assertTrue(by_name["erdos_856.answer"].has_direct_sorry)

    def test_fc_scan_2_transitive_classical_epsilon_poisoning(self) -> None:
        sample = (
            "theorem exists_unique_seq : Exists (fun f : Nat -> Nat => f 0 = 1) := by\n"
            "  sorry\n\n"
            "noncomputable def a : Nat -> Nat := Classical.epsilon (fun f => f 0 = 1)\n\n"
            "@[category test, AMS 11]\n"
            "theorem a_1 : a 1 = 2 := by\n"
            "  sorry\n"
        )
        recs = scan_fc_declaration_sorries(sample, "FormalConjectures/OEIS/368630.lean")
        by_name = {r.decl_name: r for r in recs}
        self.assertEqual(by_name["a_1"].status, "TRANSITIVE_SORRY_BLOCKED")
        self.assertTrue(by_name["a_1"].transitive_sorry_poisoned)

    def test_fc_scan_3_theorem_granular_pr_collision(self) -> None:
        sample = (
            "@[category test, AMS 5 11]\n"
            "theorem a_0 : 1 = 1 := by\n  sorry\n\n"
            "@[category test, AMS 5 11]\n"
            "theorem a_1 : 2 = 2 := by\n  sorry\n\n"
            "@[category test, AMS 5 11]\n"
            "theorem a_2 : 130 = 130 := by\n  sorry\n"
        )
        prs = [{"number": 8708, "title": "OEIS 158110: prove a_0"}]
        recs = scan_fc_declaration_sorries(sample, "FormalConjectures/OEIS/158110.lean", open_prs=prs)
        by_name = {r.decl_name: r for r in recs}
        self.assertEqual(by_name["a_0"].status, "OPEN_PR_CONFLICT")
        self.assertEqual(by_name["a_0"].conflicting_prs, (8708,))
        self.assertEqual(by_name["a_1"].status, "ACTIONABLE_ZERO_PR_TEST")
        self.assertEqual(by_name["a_2"].status, "ACTIONABLE_ZERO_PR_TEST")

    def test_schur_gram_psd_and_iai_vendi_exceeds_target_3(self) -> None:
        pool = default_k4_operator_pool()
        gram = build_schur_gram_matrix(pool, alpha=0.35)
        metrics = compute_vendi_metrics(gram, [c.quality_score for c in pool])
        self.assertGreaterEqual(metrics["min_eig"], -1e-9)
        res = select_iai_vendi_pareto_subset(pool, k=6, alpha=0.35)
        iai = res["iai_metrics"]
        base = res["baseline_metrics"]
        self.assertGreaterEqual(iai["vs1"], 3.0)
        self.assertGreaterEqual(iai["qvs1"], 3.0)
        self.assertGreater(iai["vs1"], base["vs1"] * 2.0)
        self.assertEqual(len(set(res["selected_domains"])), 6)

    def test_dual_math_verifiers_exact(self) -> None:
        self.assertEqual(
            verify_oeis_a158110(3),
            [Fraction(1), Fraction(2), Fraction(130), Fraction(44739500)],
        )
        self.assertTrue(verify_firstproof4_degree())
        self.assertEqual(verify_erdos359_sequence(8), [1, 2, 4, 5, 8, 10, 14, 15])
        nisan = verify_nisan_example_small_n()
        self.assertEqual(nisan["n=4"], {"sensitivity": 4, "block_sensitivity": 4})
        self.assertEqual(nisan["n=8"], {"sensitivity": 6, "block_sensitivity": 6})
        e21 = verify_erdos21_degree_profiles()
        self.assertEqual(e21["v20_k_witnesses"], 0)
        self.assertEqual(e21["v21_k_witnesses"], 0)
        self.assertEqual(e21["v19_n4_ge_10_k_witnesses"], 0)
        hesse = verify_hesse_sic_povm_cyclotomic()
        self.assertTrue(hesse["all_unit_norm"])
        self.assertTrue(hesse["all_offdiag_quarter"])
        self.assertEqual(hesse["num_ordered_offdiag_pairs"], 72)

    def test_kural3_zero_ascii36_hygiene(self) -> None:
        for fname in ("k4_fc_ast_vendi_radar_splicer.py",):
            candidates = [
                ROOT / "src" / "alplab_vendi_ast_synth" / fname,
                ROOT / "tools" / fname,
            ]
            found = [p for p in candidates if p.exists()]
            self.assertTrue(found)
            for p in found:
                self.assertNotIn(chr(36), p.read_text(encoding="utf-8"))
        summary = verify_all_math_claims()
        self.assertEqual(summary["oeis_a158110_0_to_3"], [1, 2, 130, 44739500])


if __name__ == "__main__":
    unittest.main()
