-- SPDX-License-Identifier: MIT
/-
  formal/Konu12NullMarginMrrCalibrationSoundness.lean
  Pure-Init Lean 4.36.0 Universal Constructive Soundness Proofs
  (Zero Classical.choice, Zero decide, Zero sorry)
  for Meng-Rosenthal-Rubin (1992) Dependent-Correlation Null-Margin Calibration,
  2D Orthogonal Control-Subspace Cauchy-Schwarz Ceiling, Fail-Closed DoF Guard,
  and ExactFarkasConeChecker Contract Preservation (DEVIR-KONU12-FPR-20261130).

  Scientific References:
    1. Karlo Vrancic et al. (2026), arXiv:2611.33786v1 (MRI-free static & cohort-template controls)
    2. Xiao-Li Meng, Robert Rosenthal & Donald B. Rubin (1992), Psychological Bulletin 111(1):172-175
    3. Tobias Philipp (2026), arXiv:2611.28704v1 (Zero-Trust Dual Certificate Checkers)
-/

set_option autoImplicit false
set_option warningAsError true

namespace Konu12NullMarginMrrCalibrationSoundness

def failClosedFloorBps : Int := 20001

def calibratedFloor (minMargin mrrFloor : Int) : Int :=
  if minMargin >= mrrFloor then minMargin else mrrFloor

def dofGuardedMrrFloor (nCells mrrFloor : Int) : Int :=
  if nCells <= 3 then failClosedFloorBps else mrrFloor

def calibratedPass (margin minMargin mrrFloor : Int) : Prop :=
  margin >= calibratedFloor minMargin mrrFloor

def dualSubspaceCalibratedPass
    (margin subMargin minMargin mrrFloor subMrrFloor : Int) : Prop :=
  calibratedPass margin minMargin mrrFloor ∧
  calibratedPass subMargin minMargin subMrrFloor

def uncalibratedPass (margin minMargin : Int) : Prop :=
  margin >= minMargin

def mrrHNumerator (scale fScaled r2Scaled : Int) : Int :=
  scale * scale - fScaled * r2Scaled

def mrrVarianceNumerator (scale rMc hNum : Int) : Int :=
  2 * (scale - rMc) * hNum

theorem thm_01_calibrated_floor_ge_min (minMargin mrrFloor : Int) :
    calibratedFloor minMargin mrrFloor >= minMargin := by
  unfold calibratedFloor
  omega

theorem thm_02_calibrated_floor_ge_mrr (minMargin mrrFloor : Int) :
    calibratedFloor minMargin mrrFloor >= mrrFloor := by
  unfold calibratedFloor
  omega

theorem thm_03_calibrated_pass_iff_both (margin minMargin mrrFloor : Int) :
    calibratedPass margin minMargin mrrFloor ↔ (margin >= minMargin ∧ margin >= mrrFloor) := by
  constructor
  · intro hPass
    unfold calibratedPass at hPass
    have h1 : minMargin <= calibratedFloor minMargin mrrFloor :=
      thm_01_calibrated_floor_ge_min minMargin mrrFloor
    have h2 : mrrFloor <= calibratedFloor minMargin mrrFloor :=
      thm_02_calibrated_floor_ge_mrr minMargin mrrFloor
    exact ⟨Int.le_trans h1 hPass, Int.le_trans h2 hPass⟩
  · intro ⟨hMin, hMrr⟩
    unfold calibratedPass calibratedFloor
    omega

theorem thm_04_calibrated_implies_uncalibrated (margin minMargin mrrFloor : Int)
    (hPass : calibratedPass margin minMargin mrrFloor) :
    uncalibratedPass margin minMargin := by
  exact (thm_03_calibrated_pass_iff_both margin minMargin mrrFloor).mp hPass |>.1

theorem thm_05_uncalibrated_false_positive_blocked (margin minMargin mrrFloor : Int)
    (_hAboveBase : margin >= minMargin)
    (hBelowMrr : margin < mrrFloor) :
    ¬ calibratedPass margin minMargin mrrFloor := by
  intro hPass
  have hBoth := (thm_03_calibrated_pass_iff_both margin minMargin mrrFloor).mp hPass
  have hMrr : mrrFloor <= margin := hBoth.2
  omega

theorem thm_06_dual_subspace_blocks_blend_parrot
    (margin subMargin minMargin mrrFloor subMrrFloor : Int)
    (hBlendNonPos : subMargin <= 0)
    (hPosMin : minMargin > 0) :
    ¬ dualSubspaceCalibratedPass margin subMargin minMargin mrrFloor subMrrFloor := by
  intro hDual
  have hSubBoth := (thm_03_calibrated_pass_iff_both subMargin minMargin subMrrFloor).mp hDual.2
  have hSubMin : minMargin <= subMargin := hSubBoth.1
  omega

theorem thm_07_noiseless_clone_preserves_base_floor (minMargin : Int)
    (hNonneg : minMargin >= 0) :
    calibratedFloor minMargin 0 = minMargin ∧ ¬ (minMargin > 0 ∧ calibratedPass 0 minMargin 0) := by
  constructor
  · unfold calibratedFloor
    omega
  · intro ⟨hPos, hPass⟩
    have hMin : minMargin <= 0 := (thm_03_calibrated_pass_iff_both 0 minMargin 0).mp hPass |>.1
    omega

theorem thm_08_degenerate_dof_fails_closed
    (nCells margin minMargin mrrFloor : Int)
    (hDeg : nCells <= 3)
    (hValidCorrRange : margin <= 20000) :
    ¬ calibratedPass margin minMargin (dofGuardedMrrFloor nCells mrrFloor) := by
  unfold calibratedPass calibratedFloor dofGuardedMrrFloor failClosedFloorBps
  omega

theorem thm_09_mrr_eq2_h_numerator_nonneg (scale fScaled r2Scaled : Int)
    (hScaleNonneg : 0 <= scale)
    (hfBound : fScaled <= scale)
    (hrNonneg : 0 <= r2Scaled)
    (hrBound : r2Scaled <= scale) :
    mrrHNumerator scale fScaled r2Scaled >= 0 := by
  unfold mrrHNumerator
  have h1 : fScaled * r2Scaled <= scale * r2Scaled :=
    Int.mul_le_mul_of_nonneg_right hfBound hrNonneg
  have h2 : scale * r2Scaled <= scale * scale :=
    Int.mul_le_mul_of_nonneg_left hrBound hScaleNonneg
  omega

theorem thm_10_mrr_variance_numerator_nonneg (scale rMc hNum : Int)
    (hCorrBound : rMc <= scale)
    (hFactorNonneg : hNum >= 0) :
    mrrVarianceNumerator scale rMc hNum >= 0 := by
  unfold mrrVarianceNumerator
  have hTwoDiff : 0 <= 2 * (scale - rMc) := by omega
  exact Int.mul_nonneg hTwoDiff hFactorNonneg

theorem thm_11_mrr_collinearity_antitone (scale rMc1 rMc2 hNum : Int)
    (hOrder : rMc1 <= rMc2)
    (hFactorNonneg : hNum >= 0) :
    mrrVarianceNumerator scale rMc2 hNum <= mrrVarianceNumerator scale rMc1 hNum := by
  unfold mrrVarianceNumerator
  have hDiff : 2 * (scale - rMc2) <= 2 * (scale - rMc1) := by omega
  exact Int.mul_le_mul_of_nonneg_right hDiff hFactorNonneg

private theorem mul_sq_pair (x y : Int) : (x * x) * (y * y) = (x * y) * (x * y) :=
  calc
    (x * x) * (y * y) = x * (x * (y * y)) := Int.mul_assoc x x (y * y)
    _ = x * ((x * y) * y) := by rw [← Int.mul_assoc x y y]
    _ = x * ((y * x) * y) := by rw [Int.mul_comm x y]
    _ = x * (y * (x * y)) := by rw [Int.mul_assoc y x y]
    _ = (x * y) * (x * y) := by rw [← Int.mul_assoc x y (x * y)]

private theorem sq_nonneg (x : Int) : 0 <= x * x := by
  cases Int.decLe 0 x with
  | isTrue h =>
    exact Int.mul_nonneg h h
  | isFalse h =>
    have hn : 0 <= -x := by omega
    have hm : 0 <= (-x) * (-x) := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at hm
    exact hm

theorem thm_12_lagrange_2d_identity (a b r1 r2 : Int) :
    (a * a + b * b) * (r1 * r1 + r2 * r2) =
    (a * r1 + b * r2) * (a * r1 + b * r2) + (a * r2 - b * r1) * (a * r2 - b * r1) := by
  have h_lhs :
      (a * a + b * b) * (r1 * r1 + r2 * r2) =
      (a * r1) * (a * r1) + (a * r2) * (a * r2) + ((b * r1) * (b * r1) + (b * r2) * (b * r2)) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add,
        mul_sq_pair a r1, mul_sq_pair a r2, mul_sq_pair b r1, mul_sq_pair b r2]
  have h_cross : (a * r1) * (b * r2) = (a * r2) * (b * r1) :=
    calc
      (a * r1) * (b * r2) = a * (r1 * (b * r2)) := Int.mul_assoc a r1 (b * r2)
      _ = a * ((r1 * b) * r2) := by rw [← Int.mul_assoc r1 b r2]
      _ = a * ((b * r1) * r2) := by rw [Int.mul_comm r1 b]
      _ = a * (b * (r1 * r2)) := by rw [Int.mul_assoc b r1 r2]
      _ = a * (b * (r2 * r1)) := by rw [Int.mul_comm r1 r2]
      _ = a * ((b * r2) * r1) := by rw [← Int.mul_assoc b r2 r1]
      _ = a * ((r2 * b) * r1) := by rw [Int.mul_comm b r2]
      _ = a * (r2 * (b * r1)) := by rw [Int.mul_assoc r2 b r1]
      _ = (a * r2) * (b * r1) := by rw [← Int.mul_assoc a r2 (b * r1)]
  have h_sq1 :
      (a * r1 + b * r2) * (a * r1 + b * r2) =
      (a * r1) * (a * r1) + 2 * ((a * r2) * (b * r1)) + (b * r2) * (b * r2) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm (b * r2) (a * r1), h_cross]
    omega
  have h_sq2 :
      (a * r2 - b * r1) * (a * r2 - b * r1) =
      (a * r2) * (a * r2) - 2 * ((a * r2) * (b * r1)) + (b * r1) * (b * r1) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm (b * r1) (a * r2)]
    omega
  rw [h_lhs, h_sq1, h_sq2]
  omega

theorem thm_13_subspace_2d_cauchy_schwarz_ceiling (a b r1 r2 : Int) :
    (a * r1 + b * r2) * (a * r1 + b * r2) <= (a * a + b * b) * (r1 * r1 + r2 * r2) := by
  have hLag := thm_12_lagrange_2d_identity a b r1 r2
  have hSqNonneg : 0 <= (a * r2 - b * r1) * (a * r2 - b * r1) := sq_nonneg (a * r2 - b * r1)
  omega

theorem thm_14_strict_separation_corridor_soundness
    (maxParrotMargin minGroundMargin minMargin mrrFloor : Int)
    (hParrotBelow : maxParrotMargin < calibratedFloor minMargin mrrFloor)
    (hGroundAbove : calibratedFloor minMargin mrrFloor <= minGroundMargin) :
    (∀ p : Int, p <= maxParrotMargin → ¬ calibratedPass p minMargin mrrFloor) ∧
    (∀ g : Int, minGroundMargin <= g → calibratedPass g minMargin mrrFloor) := by
  unfold calibratedPass
  constructor
  · intro p _hp hBad
    omega
  · intro g _hg
    omega

theorem thm_15_fold39_corridor_constructive_witness :
    uncalibratedPass 201 150 ∧
    ¬ calibratedPass 201 150 326 ∧
    calibratedPass 748 150 326 := by
  unfold uncalibratedPass calibratedPass calibratedFloor
  refine ⟨?_, ?_, ?_⟩ <;> omega

theorem thm_16_farkas_two_step_contradiction_soundness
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
#print axioms thm_06_dual_subspace_blocks_blend_parrot
#print axioms thm_07_noiseless_clone_preserves_base_floor
#print axioms thm_08_degenerate_dof_fails_closed
#print axioms thm_09_mrr_eq2_h_numerator_nonneg
#print axioms thm_10_mrr_variance_numerator_nonneg
#print axioms thm_11_mrr_collinearity_antitone
#print axioms thm_12_lagrange_2d_identity
#print axioms thm_13_subspace_2d_cauchy_schwarz_ceiling
#print axioms thm_14_strict_separation_corridor_soundness
#print axioms thm_15_fold39_corridor_constructive_witness
#print axioms thm_16_farkas_two_step_contradiction_soundness

end Konu12NullMarginMrrCalibrationSoundness
