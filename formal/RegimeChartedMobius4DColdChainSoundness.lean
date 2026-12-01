-- SPDX-License-Identifier: MIT
set_option autoImplicit false

namespace RegimeChartedMobius4DColdChainSoundness

def boolInd (b : Bool) : Int :=
  if b then 1 else 0

def delta1_0 (f : Bool -> Bool -> Bool -> Bool -> Int) : Int :=
  f true false false false - f false false false false

def delta1_1 (f : Bool -> Bool -> Bool -> Bool -> Int) : Int :=
  f false true false false - f false false false false

def delta1_2 (f : Bool -> Bool -> Bool -> Bool -> Int) : Int :=
  f false false true false - f false false false false

def delta1_3 (f : Bool -> Bool -> Bool -> Bool -> Int) : Int :=
  f false false false true - f false false false false

def delta2_01 (f : Bool -> Bool -> Bool -> Bool -> Int) : Int :=
  f true true false false - f true false false false
    - f false true false false + f false false false false

def delta2_02 (f : Bool -> Bool -> Bool -> Bool -> Int) : Int :=
  f true false true false - f true false false false
    - f false false true false + f false false false false

def delta2_03 (f : Bool -> Bool -> Bool -> Bool -> Int) : Int :=
  f true false false true - f true false false false
    - f false false false true + f false false false false

def delta2_12 (f : Bool -> Bool -> Bool -> Bool -> Int) : Int :=
  f false true true false - f false true false false
    - f false false true false + f false false false false

def delta2_13 (f : Bool -> Bool -> Bool -> Bool -> Int) : Int :=
  f false true false true - f false true false false
    - f false false false true + f false false false false

def delta2_23 (f : Bool -> Bool -> Bool -> Bool -> Int) : Int :=
  f false false true true - f false false true false
    - f false false false true + f false false false false

def delta3_012 (f : Bool -> Bool -> Bool -> Bool -> Int) : Int :=
  f true true true false
    - (f true true false false + f true false true false + f false true true false)
    + (f true false false false + f false true false false + f false false true false)
    - f false false false false

def delta3_013 (f : Bool -> Bool -> Bool -> Bool -> Int) : Int :=
  f true true false true
    - (f true true false false + f true false false true + f false true false true)
    + (f true false false false + f false true false false + f false false false true)
    - f false false false false

def delta3_023 (f : Bool -> Bool -> Bool -> Bool -> Int) : Int :=
  f true false true true
    - (f true false true false + f true false false true + f false false true true)
    + (f true false false false + f false false true false + f false false false true)
    - f false false false false

def delta3_123 (f : Bool -> Bool -> Bool -> Bool -> Int) : Int :=
  f false true true true
    - (f false true true false + f false true false true + f false false true true)
    + (f false true false false + f false false true false + f false false false true)
    - f false false false false

def delta4_0123 (f : Bool -> Bool -> Bool -> Bool -> Int) : Int :=
  f true true true true
    - (f true true true false + f true true false true + f true false true true + f false true true true)
    + (f true true false false + f true false true false + f true false false true
        + f false true true false + f false true false true + f false false true true)
    - (f true false false false + f false true false false + f false false true false + f false false false true)
    + f false false false false

def mobiusSum1Way (f : Bool -> Bool -> Bool -> Bool -> Int) : Int :=
  delta1_0 f + delta1_1 f + delta1_2 f + delta1_3 f

def mobiusSum2Way (f : Bool -> Bool -> Bool -> Bool -> Int) : Int :=
  delta2_01 f + delta2_02 f + delta2_03 f + delta2_12 f + delta2_13 f + delta2_23 f

def mobiusSum3Way (f : Bool -> Bool -> Bool -> Bool -> Int) : Int :=
  delta3_012 f + delta3_013 f + delta3_023 f + delta3_123 f

def mobiusNonEmptySum4D (f : Bool -> Bool -> Bool -> Bool -> Int) : Int :=
  mobiusSum1Way f + mobiusSum2Way f + mobiusSum3Way f + delta4_0123 f

def mobiusEval4D (f : Bool -> Bool -> Bool -> Bool -> Int) (b0 b1 b2 b3 : Bool) : Int :=
  let i0 := boolInd b0
  let i1 := boolInd b1
  let i2 := boolInd b2
  let i3 := boolInd b3
  f false false false false
    + i0 * delta1_0 f + i1 * delta1_1 f + i2 * delta1_2 f + i3 * delta1_3 f
    + i0 * i1 * delta2_01 f + i0 * i2 * delta2_02 f + i0 * i3 * delta2_03 f
    + i1 * i2 * delta2_12 f + i1 * i3 * delta2_13 f + i2 * i3 * delta2_23 f
    + i0 * i1 * i2 * delta3_012 f + i0 * i1 * i3 * delta3_013 f
    + i0 * i2 * i3 * delta3_023 f + i1 * i2 * i3 * delta3_123 f
    + i0 * i1 * i2 * i3 * delta4_0123 f

theorem thm01_mobius4d_full_inversion (f : Bool -> Bool -> Bool -> Bool -> Int) :
    f false false false false + mobiusNonEmptySum4D f = f true true true true := by
  dsimp [mobiusNonEmptySum4D, mobiusSum1Way, mobiusSum2Way, mobiusSum3Way,
    delta1_0, delta1_1, delta1_2, delta1_3,
    delta2_01, delta2_02, delta2_03, delta2_12, delta2_13, delta2_23,
    delta3_012, delta3_013, delta3_023, delta3_123, delta4_0123]
  omega

#print axioms thm01_mobius4d_full_inversion

theorem thm02_mobius4d_pointwise_and_axis_marginal
    (f : Bool -> Bool -> Bool -> Bool -> Int) (g : Bool -> Int) (b0 b1 b2 b3 : Bool) :
    mobiusEval4D f b0 b1 b2 b3 = f b0 b1 b2 b3 ∧
      mobiusNonEmptySum4D (fun x0 _ _ _ => g x0) = g true - g false := by
  constructor
  · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;>
      dsimp [mobiusEval4D, boolInd,
        delta1_0, delta1_1, delta1_2, delta1_3,
        delta2_01, delta2_02, delta2_03, delta2_12, delta2_13, delta2_23,
        delta3_012, delta3_013, delta3_023, delta3_123, delta4_0123] <;>
      omega
  · dsimp [mobiusNonEmptySum4D, mobiusSum1Way, mobiusSum2Way, mobiusSum3Way,
      delta1_0, delta1_1, delta1_2, delta1_3,
      delta2_01, delta2_02, delta2_03, delta2_12, delta2_13, delta2_23,
      delta3_012, delta3_013, delta3_023, delta3_123, delta4_0123]
    omega

#print axioms thm02_mobius4d_pointwise_and_axis_marginal

theorem thm03_mobius4d_additive_2_3_4_way_vanishing (g0 g1 g2 g3 : Bool -> Int) :
    let f := fun b0 b1 b2 b3 => g0 b0 + g1 b1 + g2 b2 + g3 b3
    delta2_01 f = 0 ∧ delta2_02 f = 0 ∧ delta2_03 f = 0 ∧
      delta2_12 f = 0 ∧ delta2_13 f = 0 ∧ delta2_23 f = 0 ∧
      delta3_012 f = 0 ∧ delta3_013 f = 0 ∧ delta3_023 f = 0 ∧ delta3_123 f = 0 ∧
      delta4_0123 f = 0 ∧
      f false false false false + mobiusSum1Way f = f true true true true := by
  dsimp [mobiusSum1Way,
    delta1_0, delta1_1, delta1_2, delta1_3,
    delta2_01, delta2_02, delta2_03, delta2_12, delta2_13, delta2_23,
    delta3_012, delta3_013, delta3_023, delta3_123, delta4_0123]
  omega

#print axioms thm03_mobius4d_additive_2_3_4_way_vanishing

theorem thm04_mobius4d_pairwise_and_threebody_vanishing
    (p01 p02 p03 p12 p13 p23 : Bool -> Bool -> Int)
    (t012 t013 t023 t123 : Bool -> Bool -> Bool -> Int) :
    let f2 := fun b0 b1 b2 b3 =>
      p01 b0 b1 + p02 b0 b2 + p03 b0 b3 + p12 b1 b2 + p13 b1 b3 + p23 b2 b3
    let f3 := fun b0 b1 b2 b3 =>
      t012 b0 b1 b2 + t013 b0 b1 b3 + t023 b0 b2 b3 + t123 b1 b2 b3
    delta3_012 f2 = 0 ∧ delta3_013 f2 = 0 ∧ delta3_023 f2 = 0 ∧ delta3_123 f2 = 0 ∧
      delta4_0123 f2 = 0 ∧ delta4_0123 f3 = 0 := by
  dsimp [delta3_012, delta3_013, delta3_023, delta3_123, delta4_0123]
  omega

#print axioms thm04_mobius4d_pairwise_and_threebody_vanishing

def tariff (d w k m : Int) : Int :=
  if d <= 50 then
    if k <= 2 then
      if m <= 80 then
        1200 + 24 * d + 12 * w + (40 - 20 * k) + 2 * m
      else
        1200 + 24 * d + 12 * w + (40 - 20 * k) + (160 + 500 + 10 * (m - 80))
    else
      if m <= 80 then
        1200 + 24 * d + 12 * w - 150 + 2 * m
      else
        1200 + 24 * d + 12 * w - 150 + (160 + 350 + 8 * (m - 80))
  else
    if k <= 2 then
      if m <= 80 then
        1400 + 18 * d + 16 * w + (40 - 20 * k) + 2 * m
      else
        1400 + 18 * d + 24 * w + (40 - 20 * k) + (160 + 900 + 16 * (m - 80))
    else
      if m <= 80 then
        1400 + 18 * d + 16 * w - 400 + 2 * m
      else
        1400 + 18 * d + 24 * w - 400 + (160 + 250 + 6 * (m - 80))

structure Anchor4D where
  d0 : Int
  w0 : Int
  k0 : Int
  m0 : Int
  deriving Repr, DecidableEq

def singleOriginAnchor : Anchor4D :=
  { d0 := 0, w0 := 0, k0 := 0, m0 := 0 }

def regimeAnchor (d k m : Int) : Anchor4D :=
  { d0 := if d <= 50 then 0 else 51
  , w0 := 0
  , k0 := if k <= 2 then 0 else 3
  , m0 := if m <= 80 then 0 else 81 }

def anchorTargetCube (a : Anchor4D) (d w k m : Int) : Bool -> Bool -> Bool -> Bool -> Int :=
  fun b0 b1 b2 b3 =>
    tariff
      (if b0 then d else a.d0)
      (if b1 then w else a.w0)
      (if b2 then k else a.k0)
      (if b3 then m else a.m0)

def mobiusLinearFromAnchor (a : Anchor4D) (d w k m : Int) : Int :=
  let f := anchorTargetCube a d w k m
  f false false false false + mobiusSum1Way f

def mobiusPairwiseFromAnchor (a : Anchor4D) (d w k m : Int) : Int :=
  let f := anchorTargetCube a d w k m
  f false false false false + mobiusSum1Way f + mobiusSum2Way f

def singleAnchorLinearLeakage (d w k m : Int) : Int :=
  mobiusLinearFromAnchor singleOriginAnchor d w k m - tariff d w k m

def singleAnchorPairwiseLeakage (d w k m : Int) : Int :=
  mobiusPairwiseFromAnchor singleOriginAnchor d w k m - tariff d w k m

def regimeChartedLinearEval (d w k m : Int) : Int :=
  mobiusLinearFromAnchor (regimeAnchor d k m) d w k m

theorem thm05_single_anchor_long_excursion_negative_leakage
    (d w k m : Int) (hd : 51 <= d) (hw : 0 <= w) (hk : k <= 2) (hm : 81 <= m) :
    singleAnchorLinearLeakage d w k m = -400 - 12 * w - 6 * (m - 80) ∧
      singleAnchorLinearLeakage d w k m <= -406 ∧
      singleAnchorLinearLeakage d w k m ≠ 0 := by
  dsimp [singleAnchorLinearLeakage, mobiusLinearFromAnchor, anchorTargetCube,
    singleOriginAnchor, mobiusSum1Way, delta1_0, delta1_1, delta1_2, delta1_3, tariff]
  rw [ite_eq_right (by omega : ¬ d <= 50)]
  rw [ite_eq_left hk]
  rw [ite_eq_right (by omega : ¬ m <= 80)]
  simp
  omega

#print axioms thm05_single_anchor_long_excursion_negative_leakage

theorem thm06_single_anchor_long_excursion_positive_leakage
    (d w k m : Int) (hd : 51 <= d) (hw0 : 0 <= w) (hw1 : w <= 41) (hk : 3 <= k) (hm : 81 <= m) :
    singleAnchorLinearLeakage d w k m = 500 - 12 * w + 4 * (m - 80) ∧
      12 <= singleAnchorLinearLeakage d w k m ∧
      singleAnchorLinearLeakage d w k m ≠ 0 := by
  dsimp [singleAnchorLinearLeakage, mobiusLinearFromAnchor, anchorTargetCube,
    singleOriginAnchor, mobiusSum1Way, delta1_0, delta1_1, delta1_2, delta1_3, tariff]
  rw [ite_eq_right (by omega : ¬ d <= 50)]
  rw [ite_eq_right (by omega : ¬ k <= 2)]
  rw [ite_eq_right (by omega : ¬ m <= 80)]
  simp
  omega

#print axioms thm06_single_anchor_long_excursion_positive_leakage

theorem thm07_single_anchor_pairwise_higher_order_leakage
    (d w k m : Int) (hd : 51 <= d) (hw : 1 <= w) (hk : k <= 2) (hm : 81 <= m) :
    singleAnchorPairwiseLeakage d w k m = -8 * w ∧
      singleAnchorPairwiseLeakage d w k m <= -8 ∧
      singleAnchorPairwiseLeakage d w k m ≠ 0 := by
  dsimp [singleAnchorPairwiseLeakage, mobiusPairwiseFromAnchor, anchorTargetCube,
    singleOriginAnchor, mobiusSum1Way, mobiusSum2Way,
    delta1_0, delta1_1, delta1_2, delta1_3,
    delta2_01, delta2_02, delta2_03, delta2_12, delta2_13, delta2_23, tariff]
  rw [ite_eq_right (by omega : ¬ d <= 50)]
  rw [ite_eq_left hk]
  rw [ite_eq_right (by omega : ¬ m <= 80)]
  simp
  omega

#print axioms thm07_single_anchor_pairwise_higher_order_leakage

theorem thm08_regime_charted_8cell_zero_error_completeness (d w k m : Int) :
    regimeChartedLinearEval d w k m = tariff d w k m ∧
      mobiusPairwiseFromAnchor (regimeAnchor d k m) d w k m = tariff d w k m := by
  dsimp [regimeChartedLinearEval, mobiusLinearFromAnchor, mobiusPairwiseFromAnchor,
    anchorTargetCube, regimeAnchor, mobiusSum1Way, mobiusSum2Way,
    delta1_0, delta1_1, delta1_2, delta1_3,
    delta2_01, delta2_02, delta2_03, delta2_12, delta2_13, delta2_23, tariff]
  by_cases hd : d <= 50 <;> by_cases hk : k <= 2 <;> by_cases hm : m <= 80 <;>
    simp [hd, hk, hm] <;> omega

#print axioms thm08_regime_charted_8cell_zero_error_completeness

def shortKnot (w k m : Int) : Int :=
  tariff 50 w k m

def rawLong (d w k m : Int) : Int :=
  tariff d w k m

def quote (d w k m : Int) : Int :=
  if d <= 50 then
    tariff d w k m
  else
    max (shortKnot w k m) (rawLong d w k m)

theorem thm09_knot_50_to_51_no_arbitrage_and_dist_monotone
    (d1 d2 w k m : Int) (hd0 : 0 <= d1) (hd12 : d1 <= d2) :
    quote 50 w k m <= quote 51 w k m ∧ quote d1 w k m <= quote d2 w k m := by
  dsimp [quote, shortKnot, rawLong, tariff]
  by_cases hd1 : d1 <= 50 <;> by_cases hd2 : d2 <= 50 <;>
    by_cases hk : k <= 2 <;> by_cases hm : m <= 80 <;>
    simp [hd1, hd2, hk, hm] <;> omega

#print axioms thm09_knot_50_to_51_no_arbitrage_and_dist_monotone

theorem thm10_knot_80_to_81_no_arbitrage_and_temp_monotone
    (d w k m1 m2 : Int) (hw : 0 <= w) (hm12 : m1 <= m2) :
    quote d w k 80 + 256 <= quote d w k 81 ∧
      quote d w k 80 <= quote d w k 81 ∧
      quote d w k m1 <= quote d w k m2 := by
  dsimp [quote, shortKnot, rawLong, tariff]
  by_cases hd : d <= 50 <;> by_cases hk : k <= 2 <;>
    by_cases hm1 : m1 <= 80 <;> by_cases hm2 : m2 <= 80 <;>
    simp [hd, hk, hm1, hm2] <;> omega

#print axioms thm10_knot_80_to_81_no_arbitrage_and_temp_monotone

theorem thm11_veron_k3_bft_quorum_discount
    (d w kStd kBft m : Int) (hk0 : 0 <= kStd) (hkStd : kStd <= 2) (hkBft : 3 <= kBft) :
    quote d w kBft m + 150 <= quote d w kStd m ∧ quote d w kBft m < quote d w kStd m := by
  dsimp [quote, shortKnot, rawLong, tariff]
  have hkBftNeg : ¬ kBft <= 2 := by omega
  by_cases hd : d <= 50 <;> by_cases hm : m <= 80 <;>
    simp [hd, hkStd, hkBftNeg, hm] <;> omega

#print axioms thm11_veron_k3_bft_quorum_discount

theorem thm12_quote_weight_monotonicity
    (d w1 w2 k m : Int) (hw12 : w1 <= w2) :
    quote d w1 k m + 12 * (w2 - w1) <= quote d w2 k m ∧
      quote d w1 k m <= quote d w2 k m := by
  dsimp [quote, shortKnot, rawLong, tariff]
  by_cases hd : d <= 50 <;> by_cases hk : k <= 2 <;> by_cases hm : m <= 80 <;>
    simp [hd, hk, hm] <;> omega

#print axioms thm12_quote_weight_monotonicity

theorem thm13_quote_weight_subadditivity_no_arbitrage
    (d w1 w2 k m : Int) (hd : 0 <= d) (hw1 : 0 <= w1) (hw2 : 0 <= w2) (hk : 0 <= k) (hm : 0 <= m) :
    quote d (w1 + w2) k m + 1050 <= quote d w1 k m + quote d w2 k m ∧
      quote d (w1 + w2) k m <= quote d w1 k m + quote d w2 k m := by
  dsimp [quote, shortKnot, rawLong, tariff]
  by_cases hd50 : d <= 50 <;> by_cases hk2 : k <= 2 <;> by_cases hm80 : m <= 80 <;>
    simp [hd50, hk2, hm80] <;> omega

#print axioms thm13_quote_weight_subadditivity_no_arbitrage

def gatePassband (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  let u0 := r0 - 60
  let u1 := r1 - 60
  let u2 := r2 - 60
  let u3 := r3 - 60
  let u4 := r4 - 60
  let u5 := r5 - 60
  6800
    + 180 * (u0 + u1 + u2 + u3 + u4 + u5)
    + 2 * (u0 * u1 + u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u0)

def gateSubThreshold (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  -29000 - 20 * (max 0 (59 - r0) + max 0 (59 - r1) + max 0 (59 - r2)
    + max 0 (59 - r3) + max 0 (59 - r4) + max 0 (59 - r5))

def gate6D (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  if 60 <= r0 ∧ 60 <= r1 ∧ 60 <= r2 ∧ 60 <= r3 ∧ 60 <= r4 ∧ 60 <= r5 then
    gatePassband r0 r1 r2 r3 r4 r5
  else
    gateSubThreshold r0 r1 r2 r3 r4 r5

theorem thm14_gate6d_passband_bounds
    (r0 r1 r2 r3 r4 r5 : Int)
    (h0lo : 60 <= r0) (h0hi : r0 <= 100)
    (h1lo : 60 <= r1) (h1hi : r1 <= 100)
    (h2lo : 60 <= r2) (h2hi : r2 <= 100)
    (h3lo : 60 <= r3) (h3hi : r3 <= 100)
    (h4lo : 60 <= r4) (h4hi : r4 <= 100)
    (h5lo : 60 <= r5) (h5hi : r5 <= 100) :
    6800 <= gate6D r0 r1 r2 r3 r4 r5 ∧ gate6D r0 r1 r2 r3 r4 r5 <= 69200 := by
  dsimp [gate6D, gatePassband]
  rw [ite_eq_left ⟨h0lo, h1lo, h2lo, h3lo, h4lo, h5lo⟩]
  have q01_lo : 0 <= (r0 - 60) * (r1 - 60) := Int.mul_nonneg (by omega) (by omega)
  have q12_lo : 0 <= (r1 - 60) * (r2 - 60) := Int.mul_nonneg (by omega) (by omega)
  have q23_lo : 0 <= (r2 - 60) * (r3 - 60) := Int.mul_nonneg (by omega) (by omega)
  have q34_lo : 0 <= (r3 - 60) * (r4 - 60) := Int.mul_nonneg (by omega) (by omega)
  have q45_lo : 0 <= (r4 - 60) * (r5 - 60) := Int.mul_nonneg (by omega) (by omega)
  have q50_lo : 0 <= (r5 - 60) * (r0 - 60) := Int.mul_nonneg (by omega) (by omega)
  have q01_hi : (r0 - 60) * (r1 - 60) <= 40 * 40 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have q12_hi : (r1 - 60) * (r2 - 60) <= 40 * 40 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have q23_hi : (r2 - 60) * (r3 - 60) <= 40 * 40 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have q34_hi : (r3 - 60) * (r4 - 60) <= 40 * 40 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have q45_hi : (r4 - 60) * (r5 - 60) <= 40 * 40 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  have q50_hi : (r5 - 60) * (r0 - 60) <= 40 * 40 := Int.mul_le_mul (by omega) (by omega) (by omega) (by omega)
  omega

#print axioms thm14_gate6d_passband_bounds

theorem thm15_gate6d_threshold_59_to_60_cliff
    (r1 r2 r3 r4 r5 : Int)
    (h1lo : 60 <= r1) (h1hi : r1 <= 100)
    (h2lo : 60 <= r2) (h2hi : r2 <= 100)
    (h3lo : 60 <= r3) (h3hi : r3 <= 100)
    (h4lo : 60 <= r4) (h4hi : r4 <= 100)
    (h5lo : 60 <= r5) (h5hi : r5 <= 100) :
    35800 <= gate6D 60 r1 r2 r3 r4 r5 - gate6D 59 r1 r2 r3 r4 r5 := by
  have hPass : 6800 <= gate6D 60 r1 r2 r3 r4 r5 ∧ gate6D 60 r1 r2 r3 r4 r5 <= 69200 :=
    thm14_gate6d_passband_bounds 60 r1 r2 r3 r4 r5
      (by omega) (by omega) h1lo h1hi h2lo h2hi h3lo h3hi h4lo h4hi h5lo h5hi
  have hSub : gate6D 59 r1 r2 r3 r4 r5 = -29000 := by
    dsimp [gate6D, gateSubThreshold]
    omega
  omega

#print axioms thm15_gate6d_threshold_59_to_60_cliff

theorem thm16_gate6d_unit_step_monotonicity
    (r0 r1 r2 r3 r4 r5 : Int)
    (h0lo : 60 <= r0) (h0hi : r0 <= 99)
    (h1lo : 60 <= r1) (h1hi : r1 <= 100)
    (h2lo : 60 <= r2) (h2hi : r2 <= 100)
    (h3lo : 60 <= r3) (h3hi : r3 <= 100)
    (h4lo : 60 <= r4) (h4hi : r4 <= 100)
    (h5lo : 60 <= r5) (h5hi : r5 <= 100) :
    180 <= gate6D (r0 + 1) r1 r2 r3 r4 r5 - gate6D r0 r1 r2 r3 r4 r5 ∧
      gate6D (r0 + 1) r1 r2 r3 r4 r5 - gate6D r0 r1 r2 r3 r4 r5 <= 340 ∧
      gate6D (r0 + 1) r1 r2 r3 r4 r5 <= 69200 := by
  have hNextBounds : 6800 <= gate6D (r0 + 1) r1 r2 r3 r4 r5 ∧ gate6D (r0 + 1) r1 r2 r3 r4 r5 <= 69200 :=
    thm14_gate6d_passband_bounds (r0 + 1) r1 r2 r3 r4 r5
      (by omega) (by omega) h1lo h1hi h2lo h2hi h3lo h3hi h4lo h4hi h5lo h5hi
  have hStep : gate6D (r0 + 1) r1 r2 r3 r4 r5 - gate6D r0 r1 r2 r3 r4 r5 =
      180 + 2 * ((r5 - 60) + (r1 - 60)) := by
    dsimp [gate6D, gatePassband]
    rw [ite_eq_left ⟨by omega, h1lo, h2lo, h3lo, h4lo, h5lo⟩]
    rw [ite_eq_left ⟨h0lo, h1lo, h2lo, h3lo, h4lo, h5lo⟩]
    have hshift : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
    rw [hshift]
    rw [Int.add_mul (r0 - 60) 1 (r1 - 60)]
    rw [Int.mul_add (r5 - 60) (r0 - 60) 1]
    simp [Int.one_mul, Int.mul_one]
    omega
  omega

#print axioms thm16_gate6d_unit_step_monotonicity

theorem thm17_gate6d_cyclic_hessian_supermodularity
    (r0 r1 r2 r3 r4 r5 : Int)
    (h0lo : 60 <= r0) (h0hi : r0 <= 99)
    (h1lo : 60 <= r1) (h1hi : r1 <= 99)
    (h2lo : 60 <= r2) (h2hi : r2 <= 100)
    (h3lo : 60 <= r3) (h3hi : r3 <= 100)
    (h4lo : 60 <= r4) (h4hi : r4 <= 100)
    (h5lo : 60 <= r5) (h5hi : r5 <= 99) :
    gate6D (r0 + 1) (r1 + 1) r2 r3 r4 r5
        - gate6D (r0 + 1) r1 r2 r3 r4 r5
        - gate6D r0 (r1 + 1) r2 r3 r4 r5
        + gate6D r0 r1 r2 r3 r4 r5 = 2 ∧
      gate6D (r0 + 1) r1 r2 r3 r4 (r5 + 1)
        - gate6D (r0 + 1) r1 r2 r3 r4 r5
        - gate6D r0 r1 r2 r3 r4 (r5 + 1)
        + gate6D r0 r1 r2 r3 r4 r5 = 2 ∧
      gate6D (r0 + 1) (r1 + 1) r2 r3 r4 (r5 + 1) <= 69200 := by
  have hCorner : 6800 <= gate6D (r0 + 1) (r1 + 1) r2 r3 r4 (r5 + 1) ∧
      gate6D (r0 + 1) (r1 + 1) r2 r3 r4 (r5 + 1) <= 69200 :=
    thm14_gate6d_passband_bounds (r0 + 1) (r1 + 1) r2 r3 r4 (r5 + 1)
      (by omega) (by omega) (by omega) (by omega) h2lo h2hi h3lo h3hi h4lo h4hi (by omega) (by omega)
  constructor
  · dsimp [gate6D, gatePassband]
    rw [ite_eq_left ⟨by omega, by omega, h2lo, h3lo, h4lo, h5lo⟩]
    rw [ite_eq_left ⟨by omega, h1lo, h2lo, h3lo, h4lo, h5lo⟩]
    rw [ite_eq_left ⟨h0lo, by omega, h2lo, h3lo, h4lo, h5lo⟩]
    rw [ite_eq_left ⟨h0lo, h1lo, h2lo, h3lo, h4lo, h5lo⟩]
    have hs0 : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
    have hs1 : r1 + 1 - 60 = (r1 - 60) + 1 := by omega
    rw [hs0, hs1]
    simp [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  · constructor
    · dsimp [gate6D, gatePassband]
      rw [ite_eq_left ⟨by omega, h1lo, h2lo, h3lo, h4lo, by omega⟩]
      rw [ite_eq_left ⟨by omega, h1lo, h2lo, h3lo, h4lo, h5lo⟩]
      rw [ite_eq_left ⟨h0lo, h1lo, h2lo, h3lo, h4lo, by omega⟩]
      rw [ite_eq_left ⟨h0lo, h1lo, h2lo, h3lo, h4lo, h5lo⟩]
      have hs0 : r0 + 1 - 60 = (r0 - 60) + 1 := by omega
      have hs5 : r5 + 1 - 60 = (r5 - 60) + 1 := by omega
      rw [hs0, hs5]
      simp [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
      omega
    · exact hCorner.2

#print axioms thm17_gate6d_cyclic_hessian_supermodularity

inductive TrtDecision where
  | executedFirstLock (chargedAmount : Int)
  | idempotentReplay (cachedAmount : Int) (extraCharged : Int)
  | failClosedConflict (extraCharged : Int)
  deriving Repr, DecidableEq

structure TrtLedgerState where
  locked : Bool
  storedSha : Int
  settledAmount : Int
  totalCharged : Int
  replayCount : Int
  conflictCount : Int
  deriving Repr, DecidableEq

def trtInitLedger : TrtLedgerState :=
  { locked := false
  , storedSha := 0
  , settledAmount := 0
  , totalCharged := 0
  , replayCount := 0
  , conflictCount := 0 }

def trtStep (st : TrtLedgerState) (reqSha reqAmount : Int) : TrtDecision × TrtLedgerState :=
  if st.locked then
    if reqSha = st.storedSha then
      (TrtDecision.idempotentReplay st.settledAmount 0,
        { st with replayCount := st.replayCount + 1 })
    else
      (TrtDecision.failClosedConflict 0,
        { st with conflictCount := st.conflictCount + 1 })
  else
    if 0 < reqAmount then
      (TrtDecision.executedFirstLock reqAmount,
        { locked := true
        , storedSha := reqSha
        , settledAmount := reqAmount
        , totalCharged := st.totalCharged + reqAmount
        , replayCount := st.replayCount
        , conflictCount := st.conflictCount })
    else
      (TrtDecision.failClosedConflict 0,
        { st with conflictCount := st.conflictCount + 1 })

theorem thm18_trt60864e0d_mismatch_fail_closed
    (st : TrtLedgerState) (reqSha reqAmount : Int)
    (hLock : st.locked = true) (hMismatch : reqSha ≠ st.storedSha) :
    (trtStep st reqSha reqAmount).1 = TrtDecision.failClosedConflict 0 ∧
      (trtStep st reqSha reqAmount).2.locked = true ∧
      (trtStep st reqSha reqAmount).2.storedSha = st.storedSha ∧
      (trtStep st reqSha reqAmount).2.settledAmount = st.settledAmount ∧
      (trtStep st reqSha reqAmount).2.totalCharged = st.totalCharged ∧
      (trtStep st reqSha reqAmount).2.conflictCount = st.conflictCount + 1 := by
  dsimp [trtStep]
  rw [hLock]
  simp [hMismatch]

#print axioms thm18_trt60864e0d_mismatch_fail_closed

theorem thm19_trt60864e0d_match_idempotent_single_charge
    (sha0 reqSha amount retryAmount : Int)
    (hAmt : 0 < amount) (hMatch : reqSha = sha0) :
    let step1 := trtStep trtInitLedger sha0 amount
    let step2 := trtStep step1.2 reqSha retryAmount
    step1.1 = TrtDecision.executedFirstLock amount ∧
      step2.1 = TrtDecision.idempotentReplay amount 0 ∧
      step2.2.totalCharged = amount ∧
      step2.2.totalCharged - step1.2.totalCharged = 0 ∧
      step2.2.replayCount = 1 ∧
      step2.2.conflictCount = 0 := by
  dsimp [trtStep, trtInitLedger]
  rw [ite_eq_left hAmt]
  dsimp
  rw [ite_eq_left hMatch]
  simp

#print axioms thm19_trt60864e0d_match_idempotent_single_charge

theorem thm20_trt60864e0d_determinism_and_postlock_invariance
    (st : TrtLedgerState) (shaA amtA shaA2 amtA2 shaB amtB : Int)
    (hLock : st.locked = true) (hEqSha : shaA2 = shaA) (hEqAmt : amtA2 = amtA) :
    trtStep st shaA2 amtA2 = trtStep st shaA amtA ∧
      let s1 := (trtStep st shaA amtA).2
      let s2 := (trtStep s1 shaB amtB).2
      s2.locked = true ∧
        s2.storedSha = st.storedSha ∧
        s2.settledAmount = st.settledAmount ∧
        s2.totalCharged = st.totalCharged ∧
        s2.replayCount + s2.conflictCount = st.replayCount + st.conflictCount + 2 := by
  constructor
  · rw [hEqSha, hEqAmt]
  · dsimp [trtStep]
    rw [hLock]
    by_cases hA : shaA = st.storedSha <;> by_cases hB : shaB = st.storedSha <;>
      simp [hA, hB] <;> omega

#print axioms thm20_trt60864e0d_determinism_and_postlock_invariance

end RegimeChartedMobius4DColdChainSoundness
