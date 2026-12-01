# SPDX-License-Identifier: MIT
"""Unit tests for declaration-scoped Lean 4 sorry-cone auditor, Centered Schur-Vendi
proof-motif diversity gate, Erdos #21 |V|=19 n4=5 elimination, and OQP35 AME(7,2) spin-flip identities.
"""
from __future__ import annotations

import os
import sys
import unittest

sys.path.insert(0, os.path.join(os.path.dirname(__file__), "..", "src"))

from alplab_vendi_ast_synth.fc_scoped_cone_erdos21_v19_vendi_gate import (
    audit_lean_scoped_sorry_cone,
    compute_centered_schur_vendi,
    fc_scoped_cone_vendi_gate_bps,
    verify_ame_7_2_spinflip_identities,
    verify_erdos21_v19_n4_eq_5_elimination,
)


SAMPLE_MIXED_FC_MODULE = """
namespace OpenQuantumProblem35

private lemma helper_clean (x : Nat) : x + 0 = x := by
  omega

private lemma helper_with_decide : (2 : Nat) + 2 = 4 := by
  decide

theorem ame_5_2_exists : (1 : Nat) = 1 := by
  exact helper_clean 1

theorem ame_7_2_not_exists : (2 : Nat) + 2 = 4 := by
  exact helper_with_decide

-- Sibling open problem stub in same FormalConjectures file (TRT-4736D30B scenario)
theorem ame_11_4_open : False := by
  sorry

private lemma tainted_helper : False := by
  exact ame_11_4_open

theorem sneaky_transitive_sorry : False := by
  exact tainted_helper

end OpenQuantumProblem35
"""

DIVERSE_PROOF_CORPUS = {
    "oqp35_ame_4_3_gf9_mds": """
        theorem ame_4_3_exists : ExistsAME 4 3 := by
          let M : Matrix (Fin 2) (Fin 2) (ZMod 3) := !![1, 1; 1, 2]
          have hdet : IsUnit M.det := by decide
          have hmod : ZMod.val 2 = 2 := rfl
          have hcop : Nat.Coprime 3 2 := by decide
          ring
    """,
    "oqp35_ame_5_2_fourier_parity": """
        theorem ame_5_2_exists : ExistsAME 5 2 := by
          have hm : maximallyMixed 2 2 = reducedDensityFirst 2 h (permuteState pi psi) := by simp
          have horth : sum z, psi z * star (psi z) = 1 := by norm_num
          exact ⟨horth, hm⟩
    """,
    "oqp35_ame_7_2_spinflip_5qubit": """
        theorem ame_7_2_not_exists : ¬ ExistsAME 7 2 := by
          have htr2 : traceAt5 i (phiAt5 j (matQ psi)) = phi5 (matQ psi) := by simp
          have hact : Matrix.mul E (psiMat psi) = (1 / 2 : Complex) • psiMat psi := by ring
          linear_combination -4 * hentry
    """,
    "erdos21_v19_n4_5_elimination": """
        theorem card_twelve_five_v19_n4_ne_five {F : Finset (Finset Nat)}
            (hF : IsErdosLovaszFamily 5 F) (hc : F.card = 12) (hU : (F.biUnion id).card = 19) :
            (deg4Set F).card != 5 := by
          have hAvoid : 3 <= (F.filter (Disjoint S)).card := hpair
          have hk2 : (edgeDeg4 F A).card = 2 := hk
          omega
    """,
    "erdos21_double_count_bijection": """
        lemma sum_pair_comm_bound (L F2 : Finset Nat) :
            sum_congr rfl = sum_comm := by
          have h1 := card_erase_of_mem hx
          have h2 := card_filter L
          have h3 := sum_nbij f
          exact rfl
    """,
    "erdos21_infimum_order_witness": """
        theorem erdos21_f4_eq_9 : f 4 = 9 := by
          apply le_antisymm
          · exact sInf_le hwitness
          · apply le_csInf nonempty_four
            have hlim := limsup u
            have hinf := liminf u
            exact csInf_le hlim
    """,
}


class TestFcScopedConeErdos21VendiGate(unittest.TestCase):
    def test_trt_4736d30b_scoped_cone_separates_clean_targets_from_sibling_sorry(self) -> None:
        clean_report = audit_lean_scoped_sorry_cone(
            SAMPLE_MIXED_FC_MODULE,
            target_declarations=["ame_5_2_exists", "ame_7_2_not_exists"],
        )
        self.assertTrue(clean_report["passed"])
        self.assertEqual(clean_report["cone_hazards"], {})
        self.assertIn("OpenQuantumProblem35.ame_11_4_open", clean_report["sibling_open_sorries_isolated"])
        self.assertFalse(clean_report["pure_symbolic_zero_decide"])
        self.assertIn("OpenQuantumProblem35.helper_with_decide", clean_report["cone_decide_usage"])

        pure_symbolic_report = audit_lean_scoped_sorry_cone(
            SAMPLE_MIXED_FC_MODULE,
            target_declarations=["ame_5_2_exists"],
        )
        self.assertTrue(pure_symbolic_report["passed"])
        self.assertTrue(pure_symbolic_report["pure_symbolic_zero_decide"])

        tainted_report = audit_lean_scoped_sorry_cone(
            SAMPLE_MIXED_FC_MODULE,
            target_declarations=["ame_5_2_exists", "sneaky_transitive_sorry"],
        )
        self.assertFalse(tainted_report["passed"])
        self.assertIn("OpenQuantumProblem35.ame_11_4_open", tainted_report["cone_hazards"])

    def test_centered_schur_vendi_beats_three_threshold_and_raw_collapse(self) -> None:
        metrics = compute_centered_schur_vendi(DIVERSE_PROOF_CORPUS)
        vs1_centered = float(metrics["centered_schur_vs1"])
        vs2_centered = float(metrics["centered_schur_vs2"])
        vs1_raw = float(metrics["uncentered_vs1"])
        self.assertTrue(metrics["vendi_target_3_passed"])
        self.assertGreaterEqual(vs1_centered, 3.0)
        self.assertGreaterEqual(vs2_centered, 3.0)
        self.assertGreater(vs1_centered, vs1_raw)

    def test_erdos21_v19_n4_eq_5_complete_combinatorial_elimination(self) -> None:
        res = verify_erdos21_v19_n4_eq_5_elimination()
        self.assertEqual(res["type1_extensions"], 0)
        self.assertEqual(res["type2_surviving"], 0)
        self.assertEqual(res["type3_surviving"], 0)
        self.assertTrue(res["n4_eq_5_completely_eliminated"])

    def test_ame_7_2_spinflip_anti_automorphism_and_eigenvalue_gap(self) -> None:
        res = verify_ame_7_2_spinflip_identities()
        self.assertEqual(res["dim_5qubit"], 32)
        self.assertTrue(res["anti_homomorphism_exact"])
        self.assertAlmostEqual(float(res["spinflip_action_scalar"]), 0.5, places=12)
        self.assertAlmostEqual(float(res["idempotent_contradiction_gap"]), 0.25, places=12)

    def test_pure_integer_gate_zero_co_names_and_supermodularity(self) -> None:
        self.assertEqual(fc_scoped_cone_vendi_gate_bps.__code__.co_names, ())
        self.assertEqual(fc_scoped_cone_vendi_gate_bps(0, 5, 1, 4500, 1), 0)
        self.assertEqual(fc_scoped_cone_vendi_gate_bps(1, 4, 1, 4500, 1), 0)
        self.assertEqual(fc_scoped_cone_vendi_gate_bps(1, 5, 1, 2999, 1), 0)
        score = fc_scoped_cone_vendi_gate_bps(1, 5, 1, 4500, 1)
        self.assertGreaterEqual(score, 46000)


if __name__ == "__main__":
    unittest.main()
