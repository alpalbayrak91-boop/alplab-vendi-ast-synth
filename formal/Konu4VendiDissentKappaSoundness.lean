/-
SPDX-FileCopyrightText: 2026 AlpLab Research
SPDX-License-Identifier: MIT

KONU-4 Oncu Ar-Ge Vitrin & IS-GUNDEM-03 Multi-Judge Calibration Soundness (Pure-Init Lean 4.36.0).
Zero external dependencies (no Mathlib import), zero sorryAx, zero ASCII-36.
-/

namespace Konu4VendiDissentKappa

def kappaNum (n diag margProdSum : Int) : Int :=
  n * diag - margProdSum

def kappaDen (n margProdSum : Int) : Int :=
  n * n - margProdSum

def pabakNum (n diag : Int) : Int :=
  2 * diag - n

theorem thm01_kappa_upper_bound_one
    (n diag margProdSum : Int)
    (hn : 0 < n)
    (hdiag : diag <= n)
    (hpe : margProdSum < n * n) :
    0 < kappaDen n margProdSum ∧ kappaNum n diag margProdSum <= kappaDen n margProdSum := by
  unfold kappaNum kappaDen
  have hmul : n * diag <= n * n := Int.mul_le_mul_of_nonneg_left hdiag (Int.le_of_lt hn)
  omega

theorem thm02_kappa_eq_one_iff_perfect_diag
    (n diag margProdSum : Int)
    (hn : 0 < n) :
    kappaNum n diag margProdSum = kappaDen n margProdSum ↔ diag = n := by
  unfold kappaNum kappaDen
  constructor
  · intro h
    have heq : n * diag = n * n := by omega
    have hsub : n * (diag - n) = 0 := by
      rw [Int.mul_sub, heq, Int.sub_self]
    cases Int.mul_eq_zero.mp hsub with
    | inl hn0 => omega
    | inr hd0 => omega
  · intro hd
    subst hd
    rfl

theorem thm03_feinstein_cicchetti_paradox_n30_witness :
    pabakNum 30 26 = 22 ∧
    0 < kappaDen 30 222 ∧
    0 < kappaNum 30 26 222 ∧
    0 < kappaDen 30 788 ∧
    kappaNum 30 26 788 < 0 := by
  decide

theorem thm04_live_30record_kanit_and_pooled90_exact_kappa :
    kappaNum 30 23 324 * 96 = 61 * kappaDen 30 324 ∧
    kappaNum 90 57 2854 * 2623 = 1138 * kappaDen 90 2854 := by
  decide

def quadDisagree (a b : Int) : Int :=
  (a - b) * (a - b)

theorem thm05_quad_disagree_nonneg_and_symm (a b : Int) :
    0 <= quadDisagree a b ∧ quadDisagree a b = quadDisagree b a := by
  unfold quadDisagree
  constructor
  · by_cases hge : 0 <= a - b
    · exact Int.mul_nonneg hge hge
    · have hle : a - b <= 0 := by omega
      exact Int.mul_nonneg_of_nonpos_of_nonpos hle hle
  · have h : b - a = -(a - b) := by omega
    rw [h, Int.neg_mul_neg]

theorem thm06_quad_disagree_eq_zero_iff (a b : Int) :
    quadDisagree a b = 0 ↔ a = b := by
  unfold quadDisagree
  constructor
  · intro h
    cases Int.mul_eq_zero.mp h with
    | inl h1 => omega
    | inr h2 => omega
  · intro h
    subst h
    omega

theorem thm07_quad_disagree_strict_superadditive
    (a b c : Int) (hab : a < b) (hbc : b < c) :
    quadDisagree a b + quadDisagree b c < quadDisagree a c := by
  unfold quadDisagree
  have hd1 : 0 < b - a := by omega
  have hd2 : 0 < c - b := by omega
  have hprod : 0 < (b - a) * (c - b) := Int.mul_pos hd1 hd2
  have hexp : (a - c) * (a - c) = (a - b) * (a - b) + (b - c) * (b - c) + 2 * ((b - a) * (c - b)) := by
    have hsum : a - c = (a - b) + (b - c) := by omega
    rw [hsum, Int.add_mul, Int.mul_add, Int.mul_add]
    have hneg : (a - b) * (b - c) + (b - c) * (a - b) = 2 * ((b - a) * (c - b)) := by
      have ha : a - b = -(b - a) := by omega
      have hc : b - c = -(c - b) := by omega
      rw [ha, hc, Int.neg_mul_neg, Int.neg_mul_neg, Int.mul_comm (c - b) (b - a)]
      omega
    omega
  omega

def legacyAdditivePromote (k y u _sapma _mukerrer _disk : Int) : Prop :=
  5 <= k + y + u

def receiptCoupledPromote (k y u sapma mukerrer disk : Int) : Prop :=
  sapma = 0 ∧ mukerrer = 0 ∧ 2 <= k ∧ 6 <= k + y + u + disk

theorem thm08_legacy_leakage_vs_conjunctive_closure :
    legacyAdditivePromote 2 2 2 1 0 0 ∧
    ¬ receiptCoupledPromote 2 2 2 1 0 0 ∧
    legacyAdditivePromote 1 3 2 0 0 0 ∧
    ¬ receiptCoupledPromote 1 3 2 0 0 0 ∧
    receiptCoupledPromote 2 1 2 0 0 1 := by
  unfold legacyAdditivePromote receiptCoupledPromote
  decide

theorem thm09_universal_drift_and_duplicate_veto
    (k y u sapma mukerrer disk : Int)
    (hbad : sapma ≠ 0 ∨ mukerrer ≠ 0) :
    ¬ receiptCoupledPromote k y u sapma mukerrer disk := by
  unfold receiptCoupledPromote
  omega

theorem thm10_universal_evidence_floor_veto
    (k y u sapma mukerrer disk : Int)
    (hk : k < 2) :
    ¬ receiptCoupledPromote k y u sapma mukerrer disk := by
  unfold receiptCoupledPromote
  omega

theorem thm11_receipt_coupled_monotone
    (k1 y1 u1 d1 k2 y2 u2 d2 sapma mukerrer : Int)
    (hk : k1 <= k2) (hy : y1 <= y2) (hu : u1 <= u2) (hd : d1 <= d2)
    (hprom : receiptCoupledPromote k1 y1 u1 sapma mukerrer d1) :
    receiptCoupledPromote k2 y2 u2 sapma mukerrer d2 := by
  unfold receiptCoupledPromote at *
  omega

theorem thm12_dissent_sum_kernel_identity (m totalSum : Int) :
    let offDiagSum := totalSum - m
    let sumScaledDissent := m * (m - 1) - offDiagSum
    m * sumScaledDissent = m * (m * m - totalSum) := by
  dsimp
  have h1 : m * (m * (m - 1) - (totalSum - m)) = m * (m * (m - 1) + m - totalSum) := by
    have hinner : m * (m - 1) - (totalSum - m) = m * (m - 1) + m - totalSum := by omega
    rw [hinner]
  rw [h1]
  have h2 : m * (m - 1) + m = m * m := by
    rw [Int.mul_sub, Int.mul_one]
    omega
  rw [h2]

def gate6RingCore (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  6000
  + (22 * (r0 - 55) + 18 * (r1 - 55) + 20 * (r2 - 55) + 16 * (r3 - 55) + 24 * (r4 - 55) + 20 * (r5 - 55))
  + (2 * ((r0 - 60) * (r1 - 60)) + 2 * ((r1 - 60) * (r2 - 60)) + 2 * ((r2 - 60) * (r3 - 60))
    + 2 * ((r3 - 60) * (r4 - 60)) + 2 * ((r4 - 60) * (r5 - 60)) + 2 * ((r5 - 60) * (r0 - 60)))
  + (4 * ((r0 - 60) * (r0 - 60)) + 4 * ((r1 - 60) * (r1 - 60)) + 4 * ((r2 - 60) * (r2 - 60))
    + 4 * ((r3 - 60) * (r3 - 60)) + 4 * ((r4 - 60) * (r4 - 60)) + 4 * ((r5 - 60) * (r5 - 60)))

theorem thm13_gate6ring_exact_anchors_and_live_certificate :
    gate6RingCore 60 60 60 60 60 60 = 6600 ∧
    gate6RingCore 60 60 60 60 60 60 - (-28500) = 35100 ∧
    gate6RingCore 100 100 100 100 100 100 = 69000 ∧
    gate6RingCore 92 90 99 98 100 95 = 57052 := by
  decide

theorem thm14_gate6ring_universal_floor_bound
    (r0 r1 r2 r3 r4 r5 : Int)
    (h0 : 60 <= r0) (h1 : 60 <= r1) (h2 : 60 <= r2)
    (h3 : 60 <= r3) (h4 : 60 <= r4) (h5 : 60 <= r5) :
    6600 <= gate6RingCore r0 r1 r2 r3 r4 r5 := by
  unfold gate6RingCore
  have p01 : 0 <= (r0 - 60) * (r1 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p12 : 0 <= (r1 - 60) * (r2 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p23 : 0 <= (r2 - 60) * (r3 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p34 : 0 <= (r3 - 60) * (r4 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p45 : 0 <= (r4 - 60) * (r5 - 60) := Int.mul_nonneg (by omega) (by omega)
  have p50 : 0 <= (r5 - 60) * (r0 - 60) := Int.mul_nonneg (by omega) (by omega)
  have d0 : 0 <= (r0 - 60) * (r0 - 60) := Int.mul_nonneg (by omega) (by omega)
  have d1 : 0 <= (r1 - 60) * (r1 - 60) := Int.mul_nonneg (by omega) (by omega)
  have d2 : 0 <= (r2 - 60) * (r2 - 60) := Int.mul_nonneg (by omega) (by omega)
  have d3 : 0 <= (r3 - 60) * (r3 - 60) := Int.mul_nonneg (by omega) (by omega)
  have d4 : 0 <= (r4 - 60) * (r4 - 60) := Int.mul_nonneg (by omega) (by omega)
  have d5 : 0 <= (r5 - 60) * (r5 - 60) := Int.mul_nonneg (by omega) (by omega)
  omega

theorem thm15_gate6ring_strict_unit_step_r0
    (r0 r1 r2 r3 r4 r5 : Int)
    (h0 : 60 <= r0) (h1 : 60 <= r1) (h5 : 60 <= r5) :
    gate6RingCore r0 r1 r2 r3 r4 r5 + 26 <= gate6RingCore (r0 + 1) r1 r2 r3 r4 r5 := by
  unfold gate6RingCore
  have hsq : (r0 + 1 - 60) * (r0 + 1 - 60) = (r0 - 60) * (r0 - 60) + 2 * (r0 - 60) + 1 := by
    have hs : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
    rw [hs, Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
    omega
  have hc01 : (r0 + 1 - 60) * (r1 - 60) = (r0 - 60) * (r1 - 60) + (r1 - 60) := by
    have hs : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
    rw [hs, Int.add_mul, Int.one_mul]
  have hc50 : (r5 - 60) * (r0 + 1 - 60) = (r5 - 60) * (r0 - 60) + (r5 - 60) := by
    have hs : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
    rw [hs, Int.mul_add, Int.mul_one]
  rw [hsq, hc01, hc50]
  omega

theorem thm16_gate6ring_cyclic_mixed_hessian_eq_two
    (r0 r1 r2 r3 r4 r5 : Int) :
    (gate6RingCore (r0 + 1) (r1 + 1) r2 r3 r4 r5
      - gate6RingCore (r0 + 1) r1 r2 r3 r4 r5
      - gate6RingCore r0 (r1 + 1) r2 r3 r4 r5
      + gate6RingCore r0 r1 r2 r3 r4 r5 = 2) ∧
    (gate6RingCore (r0 + 1) r1 r2 r3 r4 (r5 + 1)
      - gate6RingCore (r0 + 1) r1 r2 r3 r4 r5
      - gate6RingCore r0 r1 r2 r3 r4 (r5 + 1)
      + gate6RingCore r0 r1 r2 r3 r4 r5 = 2) := by
  unfold gate6RingCore
  have h11 (x y : Int) :
      (x + 1 - 60) * (y + 1 - 60) = (x - 60) * (y - 60) + (x - 60) + (y - 60) + 1 := by
    have hx : x + 1 - 60 = (x - 60) + 1 := by omega
    have hy : y + 1 - 60 = (y - 60) + 1 := by omega
    rw [hx, hy, Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_one, Int.one_mul]
    omega
  have h10 (x y : Int) :
      (x + 1 - 60) * (y - 60) = (x - 60) * (y - 60) + (y - 60) := by
    have hx : x + 1 - 60 = (x - 60) + 1 := by omega
    rw [hx, Int.add_mul, Int.one_mul]
  have h01 (x y : Int) :
      (x - 60) * (y + 1 - 60) = (x - 60) * (y - 60) + (x - 60) := by
    have hy : y + 1 - 60 = (y - 60) + 1 := by omega
    rw [hy, Int.mul_add, Int.mul_one]
  rw [h11 r0 r1, h10 r0 r1, h01 r0 r1, h10 r1 r2, h01 r5 r0, h11 r5 r0, h10 r5 r0, h01 r4 r5]
  omega

end Konu4VendiDissentKappa

#print axioms Konu4VendiDissentKappa.thm01_kappa_upper_bound_one
#print axioms Konu4VendiDissentKappa.thm02_kappa_eq_one_iff_perfect_diag
#print axioms Konu4VendiDissentKappa.thm03_feinstein_cicchetti_paradox_n30_witness
#print axioms Konu4VendiDissentKappa.thm04_live_30record_kanit_and_pooled90_exact_kappa
#print axioms Konu4VendiDissentKappa.thm05_quad_disagree_nonneg_and_symm
#print axioms Konu4VendiDissentKappa.thm06_quad_disagree_eq_zero_iff
#print axioms Konu4VendiDissentKappa.thm07_quad_disagree_strict_superadditive
#print axioms Konu4VendiDissentKappa.thm08_legacy_leakage_vs_conjunctive_closure
#print axioms Konu4VendiDissentKappa.thm09_universal_drift_and_duplicate_veto
#print axioms Konu4VendiDissentKappa.thm10_universal_evidence_floor_veto
#print axioms Konu4VendiDissentKappa.thm11_receipt_coupled_monotone
#print axioms Konu4VendiDissentKappa.thm12_dissent_sum_kernel_identity
#print axioms Konu4VendiDissentKappa.thm13_gate6ring_exact_anchors_and_live_certificate
#print axioms Konu4VendiDissentKappa.thm14_gate6ring_universal_floor_bound
#print axioms Konu4VendiDissentKappa.thm15_gate6ring_strict_unit_step_r0
#print axioms Konu4VendiDissentKappa.thm16_gate6ring_cyclic_mixed_hessian_eq_two
