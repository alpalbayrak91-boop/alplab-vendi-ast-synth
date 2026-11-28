/-
SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
SPDX-License-Identifier: MIT
Module: ProofGateLean436CountermodelAuditMetrics
Package: FLEX-202611281633-ECD783 (IS-K4-LEAN436-CM-AUDIT-METRICS-20261128)
Toolchain: Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true, 0 sorryAx, 0 chr36, USD only)
-/

set_option autoImplicit false
set_option warningAsError true

namespace ProofGate.CountermodelAuditMetrics

/-! ## 1. Sybil Clone Inflation vs Structural Equivalence-Class Effective Recall (M2) -/

def rawRecallBps (tp fn : Nat) : Nat :=
  if tp + fn == 0 then 0 else (10000 * tp) / (tp + fn)

def classBalancedRecallBps (caughtClasses totalClasses : Nat) : Nat :=
  if totalClasses == 0 then 0 else (10000 * caughtClasses) / totalClasses

theorem thm01_sybil_inflation_witness :
    rawRecallBps 15 5 = 7500 ∧
    classBalancedRecallBps 1 6 = 1666 ∧
    rawRecallBps 15 5 - classBalancedRecallBps 1 6 = 5834 ∧
    15 * 6 > 1 * 20 := by
  decide

/-! ## 2. Clopper-Pearson Zero-Escape Sample Bound: N=5 Illusion vs N=59 Sharp Threshold (M3) -/

theorem thm02_small_sample_n5_fails_5pct_bound :
    20 * (11 ^ 5) > 20 ^ 5 ∧
    11 ^ 5 = 161051 ∧
    20 ^ 4 = 160000 := by
  decide

theorem thm03_clopper_pearson_n59_sharp_threshold :
    19 ^ 58 > 20 ^ 57 ∧
    19 ^ 59 < 20 ^ 58 := by
  decide

/-! ## 3. Exact Rational Arithmetic vs Sequential Basis-Point Rounding Drift (M1) -/

def floorBps (num den : Nat) : Nat :=
  if den == 0 then 0 else (10000 * num) / den

theorem thm04_float_round4_non_idempotent_vs_exact_rat :
    floorBps 1 3 + floorBps 1 3 = 6666 ∧
    floorBps 2 3 = 6666 ∧
    floorBps 1 3 + floorBps 1 3 + floorBps 1 3 = 9999 ∧
    floorBps 3 3 = 10000 ∧
    floorBps 1 3 + floorBps 1 3 + floorBps 1 3 ≠ floorBps 3 3 := by
  decide

theorem thm05_mcc2_numerator_nonneg (tp tn fp fn : Int) :
    0 ≤ (tp * tn - fp * fn) * (tp * tn - fp * fn) := by
  let d := tp * tn - fp * fn
  change 0 ≤ d * d
  by_cases h : 0 ≤ d
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -d := by omega
    have heq : (-d) * (-d) = d * d := by simp [Int.neg_mul, Int.mul_neg]
    rw [← heq]
    exact Int.mul_nonneg hneg hneg

/-! ## 4. Five Structural Vacuity Countermodel Families Missed by v2.4 Naive Regex/DBM -/

theorem thm06_cm1_let_vacuity_unsat (n : Nat) :
    ¬ (let k := 0; n < k) := by
  omega

theorem thm07_cm2_parity_congruence_unsat (n : Nat) :
    ¬ (2 * n = 1) := by
  omega

theorem thm08_cm3_mod_bound_unsat (n : Nat) :
    ¬ (n % 2 = 3) := by
  omega

theorem thm09_cm4_bool_transitive_conflict_unsat (b : Bool) :
    ¬ (b = true ∧ b = false) := by
  cases b <;> decide

theorem thm10_cm5_fin_val_out_of_bounds_unsat (i : Fin 2) :
    ¬ (i.val = 5) := by
  have hi : i.val < 2 := i.isLt
  omega

/-! ## 5. Plausible Shrinking / Witness Minimality Ratio on Euler-41 Countermodel (M5) -/

def eulerPoly (n : Nat) : Nat := n * n + n + 41

def wmrBps (minSize candSize : Nat) : Nat :=
  if candSize < minSize then 0
  else (10000 * (1 + minSize)) / (1 + candSize)

theorem thm11_euler41_minimal_shrunk_countermodel :
    eulerPoly 40 = 1681 ∧
    1681 = 41 * 41 ∧
    eulerPoly 40 % 41 = 0 ∧
    wmrBps 40 40 = 10000 ∧
    wmrBps 40 41040 = 9 ∧
    wmrBps 40 41040 < wmrBps 40 40 := by
  decide

/-! ## 6. Statement Prefix-Freeze Integrity & Fail-Closed Taint Join (M4) -/

structure FrozenStmtDigest where
  binderCount : Nat
  sigHashLo : Nat
  goalHashLo : Nat
  deriving DecidableEq, Repr

def prefixFreezeOk (expected candidate : FrozenStmtDigest) : Bool :=
  decide (expected = candidate)

theorem thm12_prefix_freeze_blocks_statement_tampering
    (expected candidate : FrozenStmtDigest) :
    prefixFreezeOk expected candidate = true ↔ expected = candidate := by
  unfold prefixFreezeOk
  simp

def taintJoin (a b : Nat) : Nat :=
  if decide (a ≤ 4) && decide (b ≤ 4) then
    if decide (a ≤ b) then b else a
  else
    4

theorem thm13_taint_lattice_idempotent_comm_escalates (a b : Nat)
    (ha : a ≤ 4) (hb : b ≤ 4) :
    taintJoin a a = a ∧
    taintJoin a b = taintJoin b a ∧
    taintJoin a 99 = 4 := by
  unfold taintJoin
  have h99 : ¬ (99 ≤ 4) := by decide
  refine ⟨?_, ?_, ?_⟩
  · simp [ha]
  · by_cases hab : a ≤ b
    · by_cases hba : b ≤ a
      · simp [ha, hb, hab, hba]
        omega
      · simp [ha, hb, hab, hba]
    · have hba : b ≤ a := by omega
      simp [ha, hb, hab, hba]
  · simp [ha, h99]

/-! ## 7. Supermodular RCAM-6 Composite Gate Soundness, Monotonicity & Hessian = +2 (M6) -/

def gateRcamBps (ksrOk drsOk rEffPct wmrPct cpSafePct : Int) : Int :=
  if ksrOk != 1 || drsOk != 1 then
    -29000
  else if rEffPct < 60 || rEffPct > 100 || wmrPct < 60 || wmrPct > 100 || cpSafePct < 60 || cpSafePct > 100 then
    -26000
  else
    let u := rEffPct - 60
    let v := wmrPct - 60
    let w := cpSafePct - 60
    5600 + 180 * u + 175 * v + 185 * w + 2 * (u * v + u * w + v * w)

def polyCoreRcam (u v w : Int) : Int :=
  5600 + 180 * u + 175 * v + 185 * w + 2 * (u * v + u * w + v * w)

theorem gateRcamBps_eq_polyCore_on_box
    (r w c : Int)
    (hr0 : 60 ≤ r) (hr1 : r ≤ 100)
    (hw0 : 60 ≤ w) (hw1 : w ≤ 100)
    (hc0 : 60 ≤ c) (hc1 : c ≤ 100) :
    gateRcamBps 1 1 r w c = polyCoreRcam (r - 60) (w - 60) (c - 60) := by
  unfold gateRcamBps polyCoreRcam
  have hcond : (decide (r < 60) || decide (100 < r) || decide (w < 60) || decide (100 < w) || decide (c < 60) || decide (100 < c)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    omega
  simp [gt_iff_lt, hcond]

theorem thm14_gate_rcam_fail_closed_and_anchors (r w c : Int) :
    gateRcamBps 0 1 r w c = -29000 ∧
    gateRcamBps 1 0 r w c = -29000 ∧
    gateRcamBps 1 1 59 80 80 = -26000 ∧
    gateRcamBps 1 1 80 101 80 = -26000 ∧
    gateRcamBps 1 1 60 60 60 = 5600 ∧
    gateRcamBps 1 1 100 100 100 = 36800 ∧
    gateRcamBps 1 1 60 60 60 - (-26000) = 31600 := by
  refine ⟨by simp [gateRcamBps], by simp [gateRcamBps], by decide, by decide, by decide, by decide, by decide⟩

theorem thm15_gate_rcam_strict_monotone_on_box
    (r w c : Int)
    (hr0 : 60 ≤ r) (hr1 : r ≤ 99)
    (hw0 : 60 ≤ w) (hw1 : w ≤ 99)
    (hc0 : 60 ≤ c) (hc1 : c ≤ 99) :
    gateRcamBps 1 1 r w c < gateRcamBps 1 1 (r + 1) w c ∧
    gateRcamBps 1 1 r w c < gateRcamBps 1 1 r (w + 1) c ∧
    gateRcamBps 1 1 r w c < gateRcamBps 1 1 r w (c + 1) := by
  rw [
    gateRcamBps_eq_polyCore_on_box r w c hr0 (by omega) hw0 (by omega) hc0 (by omega),
    gateRcamBps_eq_polyCore_on_box (r + 1) w c (by omega) (by omega) hw0 (by omega) hc0 (by omega),
    gateRcamBps_eq_polyCore_on_box r (w + 1) c hr0 (by omega) (by omega) (by omega) hc0 (by omega),
    gateRcamBps_eq_polyCore_on_box r w (c + 1) hr0 (by omega) hw0 (by omega) (by omega) (by omega)
  ]
  unfold polyCoreRcam
  have hrStep : r + 1 - 60 = (r - 60) + 1 := by omega
  have hwStep : w + 1 - 60 = (w - 60) + 1 := by omega
  have hcStep : c + 1 - 60 = (c - 60) + 1 := by omega
  refine ⟨?_, ?_, ?_⟩
  · rw [hrStep]
    simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
    omega
  · rw [hwStep]
    simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
    omega
  · rw [hcStep]
    simp only [Int.mul_add, Int.mul_one]
    omega

theorem thm16_gate_rcam_supermodular_hessian_const_two (u v w : Int) :
    polyCoreRcam (u + 1) (v + 1) w - polyCoreRcam (u + 1) v w - polyCoreRcam u (v + 1) w + polyCoreRcam u v w = 2 ∧
    polyCoreRcam (u + 1) v (w + 1) - polyCoreRcam (u + 1) v w - polyCoreRcam u v (w + 1) + polyCoreRcam u v w = 2 ∧
    polyCoreRcam u (v + 1) (w + 1) - polyCoreRcam u (v + 1) w - polyCoreRcam u v (w + 1) + polyCoreRcam u v w = 2 := by
  unfold polyCoreRcam
  simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
  omega

#print axioms gateRcamBps_eq_polyCore_on_box
#print axioms thm01_sybil_inflation_witness
#print axioms thm02_small_sample_n5_fails_5pct_bound
#print axioms thm03_clopper_pearson_n59_sharp_threshold
#print axioms thm04_float_round4_non_idempotent_vs_exact_rat
#print axioms thm05_mcc2_numerator_nonneg
#print axioms thm06_cm1_let_vacuity_unsat
#print axioms thm07_cm2_parity_congruence_unsat
#print axioms thm08_cm3_mod_bound_unsat
#print axioms thm09_cm4_bool_transitive_conflict_unsat
#print axioms thm10_cm5_fin_val_out_of_bounds_unsat
#print axioms thm11_euler41_minimal_shrunk_countermodel
#print axioms thm12_prefix_freeze_blocks_statement_tampering
#print axioms thm13_taint_lattice_idempotent_comm_escalates
#print axioms thm14_gate_rcam_fail_closed_and_anchors
#print axioms thm15_gate_rcam_strict_monotone_on_box
#print axioms thm16_gate_rcam_supermodular_hessian_const_two

end ProofGate.CountermodelAuditMetrics
