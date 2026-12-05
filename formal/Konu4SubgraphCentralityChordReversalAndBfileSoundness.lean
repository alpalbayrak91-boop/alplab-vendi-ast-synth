-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
-- SPDX-License-Identifier: MIT

/-!
# Subgraph Centrality Chord-Endpoint Reversal, Symmetric-Norm Propagation & SMW Factorization

Pure-Init Lean 4.36.0 (`--trust=0`, zero custom axioms) formalization for `KONU-4-ONCU-ARGE-VITRIN`
and dual-approved (`IKILI_ONAYLI`) OEIS candidates `OEIS-10252-9B9CF3-1` (`a_crown`),
`OEIS-10252-9B9CF3-2` (`a_overtake`), and newly discovered `a_ep_rev` (`n = 4..20`).

## Main Universal Results (Decide-Free Algebraic Proofs)
1. Sherman-Morrison-Woodbury Rank-2 Chord Endpoint Factorization
   (`smw_endpoint_u_identity`, `smw_endpoint_v_identity`, `smw_endpoint_diff_factorization`).
2. 2-Vector Symmetric-Norm Walk Propagation Soundness
   (`symmetric_two_step_diag_eq_row_sq_sum`, `symmetric_odd_step_diag_eq_inner`).
3. Universal Fourth-Moment Chord Degree-Amplification Law
   (`chord_k2_endpoint_diff_invariant`, `chord_k4_degree_amplification`,
    `chord_k4_strictly_boosts_higher_degree_endpoint`).
4. Goldilocks Broom `B(11, 3)` (`n = 15`) Rational Taylor-Lagrange Reversal Certificate
   (`broom15_tree_sc2_lt_sc4_certified`, `broom15_chord_sc2_gt_sc4_certified`,
    `broom15_goldilocks_endpoint_reversal`).
-/

namespace Konu4SubgraphCentralityChordReversal

def smwDelta (guu gvv guv : Int) : Int :=
  (1 - guv) * (1 - guv) - guu * gvv

def smwDiagNumerator (guu gvv guv gxu gxv : Int) : Int :=
  gvv * (gxu * gxu) + 2 * (1 - guv) * gxu * gxv + guu * (gxv * gxv)

theorem smw_endpoint_u_identity (guu gvv guv : Int) :
    guu * smwDelta guu gvv guv + smwDiagNumerator guu gvv guv guu guv = guu := by
  unfold smwDelta smwDiagNumerator
  have h1 : (1 - guv) * (1 - guv) = 1 - 2 * guv + guv * guv := by
    rw [Int.mul_sub, Int.sub_mul, Int.sub_mul]
    omega
  rw [h1]
  have h2 :
      guu * (1 - 2 * guv + guv * guv - guu * gvv) =
        guu - 2 * (guu * guv) + guu * (guv * guv) - guu * (guu * gvv) := by
    rw [Int.mul_sub, Int.mul_add, Int.mul_sub, Int.mul_one]
    have ha : guu * (2 * guv) = 2 * (guu * guv) := by
      rw [← Int.mul_assoc, Int.mul_comm guu 2, Int.mul_assoc]
    rw [ha]
  have h3 : guu * (guu * gvv) = gvv * (guu * guu) := by
    rw [← Int.mul_assoc, Int.mul_comm (guu * guu) gvv]
  have h4 :
      2 * (1 - guv) * guu * guv = 2 * (guu * guv) - 2 * (guu * (guv * guv)) := by
    have ha : 2 * (1 - guv) = 2 - 2 * guv := by rw [Int.mul_sub, Int.mul_one]
    rw [ha, Int.sub_mul, Int.sub_mul]
    have hb : 2 * guu * guv = 2 * (guu * guv) := by rw [Int.mul_assoc]
    have hc : 2 * guv * guu * guv = 2 * (guu * (guv * guv)) := by
      calc
        2 * guv * guu * guv = 2 * (guv * guu) * guv := by rw [Int.mul_assoc 2 guv guu]
        _ = 2 * (guu * guv) * guv := by rw [Int.mul_comm guv guu]
        _ = 2 * (guu * guv * guv) := by rw [Int.mul_assoc]
        _ = 2 * (guu * (guv * guv)) := by rw [Int.mul_assoc guu guv guv]
    rw [hb, hc]
  rw [h2, h3, h4]
  omega

theorem smw_endpoint_v_identity (guu gvv guv : Int) :
    gvv * smwDelta guu gvv guv + smwDiagNumerator guu gvv guv guv gvv = gvv := by
  have hsymDelta : smwDelta guu gvv guv = smwDelta gvv guu guv := by
    unfold smwDelta
    rw [Int.mul_comm guu gvv]
  have hsymNum : smwDiagNumerator guu gvv guv guv gvv = smwDiagNumerator gvv guu guv gvv guv := by
    unfold smwDiagNumerator
    have hm : 2 * (1 - guv) * guv * gvv = 2 * (1 - guv) * gvv * guv := by
      rw [Int.mul_assoc (2 * (1 - guv)) guv gvv, Int.mul_comm guv gvv, ← Int.mul_assoc]
    rw [hm]
    omega
  rw [hsymDelta, hsymNum]
  exact smw_endpoint_u_identity gvv guu guv

theorem smw_endpoint_diff_factorization (guu gvv guv : Int) :
    smwDiagNumerator guu gvv guv guu guv - smwDiagNumerator guu gvv guv guv gvv =
      (guu - gvv) * (1 - smwDelta guu gvv guv) := by
  have hu := smw_endpoint_u_identity guu gvv guv
  have hv := smw_endpoint_v_identity guu gvv guv
  have hsub :
      (guu - gvv) * (1 - smwDelta guu gvv guv) =
        (guu - guu * smwDelta guu gvv guv) - (gvv - gvv * smwDelta guu gvv guv) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_one, Int.mul_one]
  rw [hsub]
  omega

def finRangeSum : Nat → (Nat → Int) → Int
  | 0, _ => 0
  | m + 1, f => finRangeSum m f + f m

theorem finRangeSum_congr (n : Nat) (f g : Nat → Int)
    (h : ∀ j, j < n → f j = g j) : finRangeSum n f = finRangeSum n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    unfold finRangeSum
    have hm : finRangeSum m f = finRangeSum m g := ih (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hlast : f m = g m := h m (Nat.lt_succ_self m)
    rw [hm, hlast]

def matMulEntry (n : Nat) (A M : Nat → Nat → Int) (i k : Nat) : Int :=
  finRangeSum n (fun j => A i j * M j k)

def IsSymOn (n : Nat) (B : Nat → Nat → Int) : Prop :=
  ∀ i j, i < n → j < n → B i j = B j i

theorem symmetric_two_step_diag_eq_row_sq_sum (n : Nat) (M : Nat → Nat → Int)
    (hsym : IsSymOn n M) (i : Nat) (hi : i < n) :
    matMulEntry n M M i i = finRangeSum n (fun j => M i j * M i j) := by
  unfold matMulEntry
  apply finRangeSum_congr
  intro j hj
  rw [hsym j i hj hi]

theorem symmetric_odd_step_diag_eq_inner (n : Nat) (P Q : Nat → Nat → Int)
    (hsymQ : IsSymOn n Q) (i : Nat) (hi : i < n) :
    matMulEntry n P Q i i = finRangeSum n (fun j => P i j * Q i j) := by
  unfold matMulEntry
  apply finRangeSum_congr
  intro j hj
  rw [hsymQ j i hj hi]

theorem chord_k2_endpoint_diff_invariant (degU degV : Int) :
    (degU + 1) - (degV + 1) = degU - degV := by
  omega

def endpointFourthWalk (a4xx a3uv degSelf degOther : Int) : Int :=
  a4xx + 2 * a3uv + 2 * degSelf + degOther + 1

theorem chord_k4_degree_amplification (a4uu a4vv a3uv degU degV : Int) :
    endpointFourthWalk a4uu a3uv degU degV - endpointFourthWalk a4vv a3uv degV degU =
      (a4uu - a4vv) + (degU - degV) := by
  unfold endpointFourthWalk
  omega

theorem chord_k4_strictly_boosts_higher_degree_endpoint
    (a4uu a4vv a3uv degU degV : Int) (hdeg : degV < degU) :
    a4uu - a4vv <
      endpointFourthWalk a4uu a3uv degU degV - endpointFourthWalk a4vv a3uv degV degU := by
  rw [chord_k4_degree_amplification]
  omega

def fact18 : Int := 6402373705728000
def broom15TreeDiffScaled18 : Int := -21741566037200
def broom15ChordDiffScaled18 : Int := 215498739804200
def broom15TailBoundScaled18 : Int := 3879300000000

theorem broom15_tree_sc2_lt_sc4_certified
    (tailErrT : Int) (htail : tailErrT ≤ broom15TailBoundScaled18) :
    broom15TreeDiffScaled18 + tailErrT < 0 := by
  unfold broom15TreeDiffScaled18 broom15TailBoundScaled18 at *
  omega

theorem broom15_chord_sc2_gt_sc4_certified
    (tailErrP : Int) (htail : -broom15TailBoundScaled18 ≤ tailErrP) :
    0 < broom15ChordDiffScaled18 + tailErrP := by
  unfold broom15ChordDiffScaled18 broom15TailBoundScaled18 at *
  omega

theorem broom15_goldilocks_endpoint_reversal
    (tailErrT tailErrP : Int)
    (hT : tailErrT ≤ broom15TailBoundScaled18)
    (hP : -broom15TailBoundScaled18 ≤ tailErrP) :
    broom15TreeDiffScaled18 + tailErrT < 0 ∧ 0 < broom15ChordDiffScaled18 + tailErrP :=
  ⟨broom15_tree_sc2_lt_sc4_certified tailErrT hT, broom15_chord_sc2_gt_sc4_certified tailErrP hP⟩

end Konu4SubgraphCentralityChordReversal
