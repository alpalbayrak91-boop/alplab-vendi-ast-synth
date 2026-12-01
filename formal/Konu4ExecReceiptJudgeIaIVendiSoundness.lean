-- SPDX-License-Identifier: MIT
/-
KONU-4 Oncu Ar-Ge Vitrin + IS-GUNDEM-03 Execution-Receipt Judge Calibration & Depth-Sort-Guarded IaI Soundness
Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true), zero sorryAx, zero ASCII-36.
-/

namespace Konu4ExecReceiptIaI

-- ============================================================================
-- 1. Pure-AST 6-Ring Cyclic Supermodular Gate (1-to-1 Parity with Python)
-- ============================================================================

def konu4GateBps (isBool : Bool) (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  if isBool then -35000
  else if r0 < 0 || r0 > 100 || r1 < 0 || r1 > 100 || r2 < 0 || r2 > 100 ||
          r3 < 0 || r3 > 100 || r4 < 0 || r4 > 100 || r5 < 0 || r5 > 100 then -31000
  else if r0 < 60 || r1 < 60 || r2 < 60 || r3 < 60 || r4 < 60 || r5 < 60 then -28500
  else
    let d0 := r0 - 60
    let d1 := r1 - 60
    let d2 := r2 - 60
    let d3 := r3 - 60
    let d4 := r4 - 60
    let d5 := r5 - 60
    let lin := 200 * (d0 + d1 + d2 + d3 + d4 + d5)
    let quad := 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)
    5200 + lin + quad

theorem t01_bool_fail_closed (r0 r1 r2 r3 r4 r5 : Int) :
    konu4GateBps true r0 r1 r2 r3 r4 r5 = -35000 := by
  rfl

theorem t02_ood_fail_closed :
    konu4GateBps false 101 80 80 80 80 80 = -31000 ∧
    konu4GateBps false (-1) 80 80 80 80 80 = -31000 := by
  decide

theorem t03_floor_violation_fail_closed :
    konu4GateBps false 59 100 100 100 100 100 = -28500 := by
  decide

theorem t04_exact_anchor_corners :
    konu4GateBps false 60 60 60 60 60 60 = 5200 ∧
    konu4GateBps false 80 80 80 80 80 80 = 34000 ∧
    konu4GateBps false 100 100 100 100 100 100 = 72400 ∧
    konu4GateBps false 96 94 98 95 92 97 = 62564 := by
  decide

theorem t05_separation_cliff_33700 :
    konu4GateBps false 60 60 60 60 60 60 - konu4GateBps false 59 100 100 100 100 100 = 33700 := by
  decide

def passBodyBps (d0 d1 d2 d3 d4 d5 : Int) : Int :=
  5200 + 200 * (d0 + d1 + d2 + d3 + d4 + d5) +
    2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)

theorem t06_cyclic_mixed_hessian_eq_two (d0 d1 d2 d3 d4 d5 : Int) :
    passBodyBps (d0 + 1) (d1 + 1) d2 d3 d4 d5 -
    passBodyBps (d0 + 1) d1 d2 d3 d4 d5 -
    passBodyBps d0 (d1 + 1) d2 d3 d4 d5 +
    passBodyBps d0 d1 d2 d3 d4 d5 = 2 := by
  unfold passBodyBps
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

theorem t07_strict_unit_step_ge_200 (d0 d1 d2 d3 d4 d5 : Int)
    (h1 : 0 ≤ d1) (h5 : 0 ≤ d5) :
    passBodyBps (d0 + 1) d1 d2 d3 d4 d5 - passBodyBps d0 d1 d2 d3 d4 d5 ≥ 200 := by
  unfold passBodyBps
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

-- ============================================================================
-- 2. IS-GUNDEM-03 Exact Scaled Cohen Kappa & Execution-Receipt Gate Soundness
-- ============================================================================

def kappaScaledNum (tp fp fn tn : Int) : Int :=
  let n := tp + fp + fn + tn
  n * (tp + tn) - ((tp + fp) * (tp + fn) + (fn + tn) * (fp + tn))

def kappaScaledDen (tp fp fn tn : Int) : Int :=
  let n := tp + fp + fn + tn
  n * n - ((tp + fp) * (tp + fn) + (fn + tn) * (fp + tn))

theorem t08_perfect_agreement_kappa_eq_one (tp tn : Int) :
    kappaScaledNum tp 0 0 tn = kappaScaledDen tp 0 0 tn := by
  unfold kappaScaledNum kappaScaledDen
  dsimp only
  simp only [Int.add_zero, Int.zero_add]

theorem t09_balanced_chance_kappa_zero :
    kappaScaledNum 1 1 1 1 = 0 := by
  decide

-- Concrete 30-item live calibration matrices (r2_aday_count = 12):
-- P1_Additive_T5:      TP=11, FP=7, FN=1, TN=11 -> kappa = 19/39
-- P3_DiskRuleF:        TP=11, FP=4, FN=1, TN=14 -> kappa = 2/3
-- P4_ExecReceiptGate:  TP=11, FP=0, FN=1, TN=18 -> kappa = 66/71
theorem t10_exec_receipt_gate_zero_fp_and_strict_kappa_gain :
    let num1 := kappaScaledNum 11 7 1 11
    let den1 := kappaScaledDen 11 7 1 11
    let num3 := kappaScaledNum 11 4 1 14
    let den3 := kappaScaledDen 11 4 1 14
    let num4 := kappaScaledNum 11 0 1 18
    let den4 := kappaScaledDen 11 0 1 18
    num1 * 39 = den1 * 19 ∧
    num3 * 3 = den3 * 2 ∧
    num4 * 71 = den4 * 66 ∧
    num4 * den1 > num1 * den4 ∧
    num4 * den3 > num3 * den4 := by
  decide

def runnerVerdict (moduleValid sysPathHasRoot testSelfBootstraps : Bool) : Bool :=
  moduleValid && (sysPathHasRoot || testSelfBootstraps)

theorem t11_bare_pytest_false_negative_without_bootstrap :
    runnerVerdict true false false = false ∧
    runnerVerdict true true false = true ∧
    runnerVerdict true false true = true := by
  decide

-- ============================================================================
-- 3. BLG-87336E75 Depth-Sort-Guarded IaI AST Splicer Soundness
-- ============================================================================

inductive AstExpr where
  | var : Nat → AstExpr
  | const : Int → AstExpr
  | bin : Nat → AstExpr → AstExpr → AstExpr
  deriving DecidableEq

def rootTag : AstExpr → Nat
  | .var _ => 0
  | .const _ => 1
  | .bin op _ _ => op + 2

def spliceRightChildAtDepth1 (cand inc : AstExpr) : AstExpr :=
  match cand with
  | .bin op l _ => .bin op l inc
  | other => other

theorem t12_pos_depth_splice_preserves_root_tag (cand inc : AstExpr) :
    rootTag (spliceRightChildAtDepth1 cand inc) = rootTag cand := by
  cases cand <;> rfl

def selectSiteZeroIndexed (seed m : Nat) : Nat :=
  seed % m

theorem t13_zero_indexed_reaches_first_site (m : Nat) (hm : m ≥ 1) :
    selectSiteZeroIndexed 0 m = 0 ∧ selectSiteZeroIndexed 0 m < m := by
  unfold selectSiteZeroIndexed
  have h0 : 0 % m = 0 := Nat.zero_mod m
  exact ⟨h0, by omega⟩

theorem t14_zero_indexed_always_in_bounds (seed m : Nat) (hm : m ≥ 1) :
    selectSiteZeroIndexed seed m < m := by
  unfold selectSiteZeroIndexed
  exact Nat.mod_lt seed (by omega)

def freeVarInSpliced (candUses incReboundUses : Nat → Bool) (v : Nat) : Bool :=
  candUses v || incReboundUses v

theorem t15_rebound_incumbent_introduces_no_unbound_vars
    (candUses incReboundUses inScope : Nat → Bool) (v : Nat)
    (hcand : candUses v = true → inScope v = true)
    (hinc : incReboundUses v = true → inScope v = true) :
    freeVarInSpliced candUses incReboundUses v = true → inScope v = true := by
  unfold freeVarInSpliced
  cases hc : candUses v <;> cases hi : incReboundUses v <;> simp_all

theorem t16_entailment_zero_ambiguity_exact
    (suff intent nec : Nat → Bool) (x : Nat)
    (hsuff : suff x = true → intent x = true)
    (hnec : intent x = true → nec x = true)
    (hzero : ¬(nec x = true ∧ suff x = false)) :
    suff x = intent x ∧ intent x = nec x := by
  cases hs : suff x <;> cases hi : intent x <;> cases hn : nec x <;> simp_all

def directIntervalGuard (x : Int) : Bool :=
  decide (60 ≤ x ∧ x ≤ 100)

def contrapuntalDeMorganGuard (x : Int) : Bool :=
  !(decide (x < 60) || decide (x > 100))

theorem t17_contrapuntal_interval_demorgan_equiv (x : Int) :
    directIntervalGuard x = contrapuntalDeMorganGuard x := by
  unfold directIntervalGuard contrapuntalDeMorganGuard
  by_cases h1 : 60 ≤ x <;> by_cases h2 : x ≤ 100 <;>    by_cases h3 : x < 60 <;> by_cases h4 : x > 100 <;> simp_all <;> omega

theorem t18_ac_add_four_perm_invariant (a b c d : Int) :
    (a + b) + (c + d) = d + (b + (a + c)) := by
  omega

end Konu4ExecReceiptIaI

#print axioms Konu4ExecReceiptIaI.t01_bool_fail_closed
#print axioms Konu4ExecReceiptIaI.t02_ood_fail_closed
#print axioms Konu4ExecReceiptIaI.t03_floor_violation_fail_closed
#print axioms Konu4ExecReceiptIaI.t04_exact_anchor_corners
#print axioms Konu4ExecReceiptIaI.t05_separation_cliff_33700
#print axioms Konu4ExecReceiptIaI.t06_cyclic_mixed_hessian_eq_two
#print axioms Konu4ExecReceiptIaI.t07_strict_unit_step_ge_200
#print axioms Konu4ExecReceiptIaI.t08_perfect_agreement_kappa_eq_one
#print axioms Konu4ExecReceiptIaI.t09_balanced_chance_kappa_zero
#print axioms Konu4ExecReceiptIaI.t10_exec_receipt_gate_zero_fp_and_strict_kappa_gain
#print axioms Konu4ExecReceiptIaI.t11_bare_pytest_false_negative_without_bootstrap
#print axioms Konu4ExecReceiptIaI.t12_pos_depth_splice_preserves_root_tag
#print axioms Konu4ExecReceiptIaI.t13_zero_indexed_reaches_first_site
#print axioms Konu4ExecReceiptIaI.t14_zero_indexed_always_in_bounds
#print axioms Konu4ExecReceiptIaI.t15_rebound_incumbent_introduces_no_unbound_vars
#print axioms Konu4ExecReceiptIaI.t16_entailment_zero_ambiguity_exact
#print axioms Konu4ExecReceiptIaI.t17_contrapuntal_interval_demorgan_equiv
#print axioms Konu4ExecReceiptIaI.t18_ac_add_four_perm_invariant
