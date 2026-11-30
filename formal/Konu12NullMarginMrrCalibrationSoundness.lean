/-
  formal/Konu12NullMarginMrrCalibrationSoundness.lean
  Pure-Init Lean 4.36.0 Universal Soundness Proofs (Zero decide, Zero sorryAx, Zero Classical.choice)
  for Meng-Rosenthal-Rubin (1992) Dependent-Correlation Null-Margin Calibration
  and ExactFarkasConeChecker Contract Preservation (DEVIR-KONU12-FPR-20261130).

  Scientific References:
    1. Karlo Vrancic et al. (2026), arXiv:2611.33786v1 (MRI-free static & cohort-template controls)
    2. Xiao-Li Meng, Robert Rosenthal & Donald B. Rubin (1992), Psychological Bulletin 111(1):172-175
    3. Tobias Philipp (2026), arXiv:2611.28704v1 (Zero-Trust Dual Certificate Checkers)
-/

namespace Konu12NullMarginMrrCalibrationSoundness

/-- Effective calibrated threshold combining minimum effect-size floor (minMargin)
    and Meng-Rosenthal-Rubin finite-sample dependent-correlation floor (mrrFloor). -/
def calibratedFloor (minMargin mrrFloor : Int) : Int :=
  if minMargin >= mrrFloor then minMargin else mrrFloor

/-- Calibrated input-grounded acceptance predicate. -/
def calibratedPass (margin minMargin mrrFloor : Int) : Prop :=
  margin >= calibratedFloor minMargin mrrFloor

/-- Uncalibrated baseline acceptance predicate (v1.0). -/
def uncalibratedPass (margin minMargin : Int) : Prop :=
  margin >= minMargin

/-- Integer-scaled Meng-Rosenthal-Rubin Fisher-z variance numerator `2 * (scale - rMc) * hNum`. -/
def mrrVarianceNumerator (scale rMc hNum : Int) : Int :=
  2 * (scale - rMc) * hNum

theorem thm_01_calibrated_floor_ge_min (minMargin mrrFloor : Int) :
    calibratedFloor minMargin mrrFloor >= minMargin := by
  unfold calibratedFloor
  cases Int.decLe mrrFloor minMargin with
  | isFalse h =>
      rw [ite_eq_right h]
      omega
  | isTrue h =>
      rw [ite_eq_left h]
      exact Int.le_refl minMargin

theorem thm_02_calibrated_floor_ge_mrr (minMargin mrrFloor : Int) :
    calibratedFloor minMargin mrrFloor >= mrrFloor := by
  unfold calibratedFloor
  cases Int.decLe mrrFloor minMargin with
  | isFalse h =>
      rw [ite_eq_right h]
      exact Int.le_refl mrrFloor
  | isTrue h =>
      rw [ite_eq_left h]
      exact h

theorem thm_03_calibrated_pass_iff_both (margin minMargin mrrFloor : Int) :
    calibratedPass margin minMargin mrrFloor ↔ (margin >= minMargin ∧ margin >= mrrFloor) := by
  constructor
  · intro hPass
    unfold calibratedPass at hPass
    have h1 := thm_01_calibrated_floor_ge_min minMargin mrrFloor
    have h2 := thm_02_calibrated_floor_ge_mrr minMargin mrrFloor
    exact ⟨Int.le_trans h1 hPass, Int.le_trans h2 hPass⟩
  · intro ⟨hMin, hMrr⟩
    unfold calibratedPass calibratedFloor
    cases Int.decLe mrrFloor minMargin with
    | isFalse h =>
        rw [ite_eq_right h]
        exact hMrr
    | isTrue h =>
        rw [ite_eq_left h]
        exact hMin

theorem thm_04_calibrated_implies_uncalibrated (margin minMargin mrrFloor : Int)
    (hPass : calibratedPass margin minMargin mrrFloor) :
    uncalibratedPass margin minMargin := by
  exact ((thm_03_calibrated_pass_iff_both margin minMargin mrrFloor).mp hPass).left

theorem thm_05_uncalibrated_false_positive_blocked (margin minMargin mrrFloor : Int)
    (_hAboveBase : margin >= minMargin)
    (hBelowMrr : margin < mrrFloor) :
    ¬ calibratedPass margin minMargin mrrFloor := by
  intro hPass
  have hMrr := ((thm_03_calibrated_pass_iff_both margin minMargin mrrFloor).mp hPass).right
  omega

theorem thm_06_noiseless_clone_preserves_base_floor (minMargin : Int) :
    minMargin >= 0 → calibratedFloor minMargin 0 = minMargin := by
  intro hNonneg
  unfold calibratedFloor
  exact ite_eq_left hNonneg

theorem thm_07_exact_clone_zero_margin_rejected (minMargin mrrFloor : Int)
    (hPos : minMargin > 0) :
    ¬ calibratedPass 0 minMargin mrrFloor := by
  intro hPass
  have hMin := ((thm_03_calibrated_pass_iff_both 0 minMargin mrrFloor).mp hPass).left
  omega

theorem thm_08_mrr_variance_numerator_nonneg (scale rMc hNum : Int)
    (hCorrBound : rMc <= scale)
    (hFactorNonneg : hNum >= 0) :
    mrrVarianceNumerator scale rMc hNum >= 0 := by
  unfold mrrVarianceNumerator
  have hDiff : 0 <= scale - rMc := by omega
  have hTwoDiff : 0 <= 2 * (scale - rMc) := by omega
  exact Int.mul_nonneg hTwoDiff hFactorNonneg

theorem thm_09_mrr_collinearity_antitone (scale rMc1 rMc2 hNum : Int)
    (hOrder : rMc1 <= rMc2)
    (hFactorNonneg : hNum >= 0) :
    mrrVarianceNumerator scale rMc2 hNum <= mrrVarianceNumerator scale rMc1 hNum := by
  unfold mrrVarianceNumerator
  have hDiff : 2 * (scale - rMc2) <= 2 * (scale - rMc1) := by omega
  exact Int.mul_le_mul_of_nonneg_right hDiff hFactorNonneg

theorem thm_10_strict_separation_corridor_soundness
    (maxParrotMargin minGroundMargin minMargin mrrFloor : Int)
    (hParrotBelow : maxParrotMargin < calibratedFloor minMargin mrrFloor)
    (hGroundAbove : calibratedFloor minMargin mrrFloor <= minGroundMargin) :
    (∀ p : Int, p <= maxParrotMargin → ¬ calibratedPass p minMargin mrrFloor) ∧
    (∀ g : Int, minGroundMargin <= g → calibratedPass g minMargin mrrFloor) := by
  unfold calibratedPass
  constructor
  · intro p hp hBad
    omega
  · intro g hg
    exact Int.le_trans hGroundAbove hg

theorem thm_11_fold39_corridor_constructive_witness :
    uncalibratedPass 201 150 ∧
    ¬ calibratedPass 201 150 306 ∧
    calibratedPass 748 150 306 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold uncalibratedPass
    omega
  · exact thm_05_uncalibrated_false_positive_blocked 201 150 306 (by omega) (by omega)
  · exact (thm_03_calibrated_pass_iff_both 748 150 306).mpr ⟨by omega, by omega⟩

theorem thm_12_farkas_two_step_contradiction_soundness
    (w1 w2 c1 c2 b1 b2 x : Int)
    (hw1 : w1 > 0)
    (hw2 : w2 > 0)
    (hCancel : w1 * c1 + w2 * c2 = 0)
    (hNegRhs : w1 * b1 + w2 * b2 < 0) :
    ¬ (c1 * x <= b1 ∧ c2 * x <= b2) := by
  intro ⟨h1, h2⟩
  have hw1_nn : 0 <= w1 := by omega
  have hw2_nn : 0 <= w2 := by omega
  have hm1 : w1 * (c1 * x) <= w1 * b1 := Int.mul_le_mul_of_nonneg_left h1 hw1_nn
  have hm2 : w2 * (c2 * x) <= w2 * b2 := Int.mul_le_mul_of_nonneg_left h2 hw2_nn
  have hsum : w1 * (c1 * x) + w2 * (c2 * x) <= w1 * b1 + w2 * b2 := Int.add_le_add hm1 hm2
  have hfactor : w1 * (c1 * x) + w2 * (c2 * x) = (w1 * c1 + w2 * c2) * x := by
    rw [Int.add_mul, Int.mul_assoc, Int.mul_assoc]
  rw [hfactor, hCancel, Int.zero_mul] at hsum
  omega

#print axioms thm_01_calibrated_floor_ge_min
#print axioms thm_02_calibrated_floor_ge_mrr
#print axioms thm_03_calibrated_pass_iff_both
#print axioms thm_04_calibrated_implies_uncalibrated
#print axioms thm_05_uncalibrated_false_positive_blocked
#print axioms thm_06_noiseless_clone_preserves_base_floor
#print axioms thm_07_exact_clone_zero_margin_rejected
#print axioms thm_08_mrr_variance_numerator_nonneg
#print axioms thm_09_mrr_collinearity_antitone
#print axioms thm_10_strict_separation_corridor_soundness
#print axioms thm_11_fold39_corridor_constructive_witness
#print axioms thm_12_farkas_two_step_contradiction_soundness

end Konu12NullMarginMrrCalibrationSoundness
