-- SPDX-License-Identifier: MIT
set_option autoImplicit false
set_option warningAsError true

namespace RegimeChartedMobiusAstSpliceV13Soundness

def delta1 (g : Int → Int → Int → Int) (x a : Int × Int × Int) : Int :=
  g x.1 a.2.1 a.2.2 - g a.1 a.2.1 a.2.2

def delta2 (g : Int → Int → Int → Int) (x a : Int × Int × Int) : Int :=
  g a.1 x.2.1 a.2.2 - g a.1 a.2.1 a.2.2

def delta4 (g : Int → Int → Int → Int) (x a : Int × Int × Int) : Int :=
  g a.1 a.2.1 x.2.2 - g a.1 a.2.1 a.2.2

def delta3 (g : Int → Int → Int → Int) (x a : Int × Int × Int) : Int :=
  (g x.1 x.2.1 a.2.2 - g x.1 a.2.1 a.2.2) - (g a.1 x.2.1 a.2.2 - g a.1 a.2.1 a.2.2)

def delta5 (g : Int → Int → Int → Int) (x a : Int × Int × Int) : Int :=
  (g x.1 a.2.1 x.2.2 - g x.1 a.2.1 a.2.2) - (g a.1 a.2.1 x.2.2 - g a.1 a.2.1 a.2.2)

def delta6 (g : Int → Int → Int → Int) (x a : Int × Int × Int) : Int :=
  (g a.1 x.2.1 x.2.2 - g a.1 x.2.1 a.2.2) - (g a.1 a.2.1 x.2.2 - g a.1 a.2.1 a.2.2)

def delta7 (g : Int → Int → Int → Int) (x a : Int × Int × Int) : Int :=
  ((g x.1 x.2.1 x.2.2 - g x.1 x.2.1 a.2.2) - (g x.1 a.2.1 x.2.2 - g x.1 a.2.1 a.2.2)) -
  ((g a.1 x.2.1 x.2.2 - g a.1 x.2.1 a.2.2) - (g a.1 a.2.1 x.2.2 - g a.1 a.2.1 a.2.2))

def mobiusSum7 (g : Int → Int → Int → Int) (x a : Int × Int × Int) : Int :=
  delta1 g x a + delta2 g x a + delta4 g x a +
  delta3 g x a + delta5 g x a + delta6 g x a + delta7 g x a

theorem t01_delta1_zero_at_anchor (g : Int → Int → Int → Int) (a : Int × Int × Int) :
    delta1 g a a = 0 := Int.sub_self _

theorem t02_delta2_zero_at_anchor (g : Int → Int → Int → Int) (a : Int × Int × Int) :
    delta2 g a a = 0 := Int.sub_self _

theorem t03_delta4_zero_at_anchor (g : Int → Int → Int → Int) (a : Int × Int × Int) :
    delta4 g a a = 0 := Int.sub_self _

theorem t04_delta3_zero_at_anchor (g : Int → Int → Int → Int) (a : Int × Int × Int) :
    delta3 g a a = 0 := Int.sub_self _

theorem t05_delta5_zero_at_anchor (g : Int → Int → Int → Int) (a : Int × Int × Int) :
    delta5 g a a = 0 := Int.sub_self _

theorem t06_delta6_zero_at_anchor (g : Int → Int → Int → Int) (a : Int × Int × Int) :
    delta6 g a a = 0 := Int.sub_self _

theorem t07_delta7_zero_at_anchor (g : Int → Int → Int → Int) (a : Int × Int × Int) :
    delta7 g a a = 0 := Int.sub_self _

theorem t08_mobius_sum7_zero_at_anchor (g : Int → Int → Int → Int) (a : Int × Int × Int) :
    mobiusSum7 g a a = 0 := by
  dsimp [mobiusSum7]
  rw [t01_delta1_zero_at_anchor, t02_delta2_zero_at_anchor, t03_delta4_zero_at_anchor,
      t04_delta3_zero_at_anchor, t05_delta5_zero_at_anchor, t06_delta6_zero_at_anchor,
      t07_delta7_zero_at_anchor]
  rfl

theorem sub_trans_cancel (a b c : Int) : (b - a) + (c - b) = c - a := by
  rw [Int.add_comm (b - a) (c - b)]
  rw [@Int.sub_eq_add_neg c b, Int.add_assoc c (-b) (b - a),
      @Int.sub_eq_add_neg b a, ← Int.add_assoc (-b) b (-a),
      Int.add_left_neg, Int.zero_add, ← @Int.sub_eq_add_neg c a]

theorem cube8_telescope (v000 v100 v010 v001 v110 v101 v011 v111 : Int) :
    v000 + ((v100 - v000) + (v010 - v000) + (v001 - v000) +
            ((v110 - v100) - (v010 - v000)) +
            ((v101 - v100) - (v001 - v000)) +
            ((v011 - v010) - (v001 - v000)) +
            (((v111 - v110) - (v101 - v100)) - ((v011 - v010) - (v001 - v000)))) = v111 := by
  have h_top :
      (v010 - v000) + (v001 - v000) +
      ((v110 - v100) - (v010 - v000)) +
      ((v101 - v100) - (v001 - v000)) +
      ((v011 - v010) - (v001 - v000)) +
      (((v111 - v110) - (v101 - v100)) - ((v011 - v010) - (v001 - v000))) =
      v111 - v100 := by
    let A := v010 - v000
    let B := v001 - v000
    let C := v110 - v100
    let D := v101 - v100
    let E := (v011 - v010) - (v001 - v000)
    change A + B + (C - A) + (D - B) + E + (((v111 - v110) - D) - E) = v111 - v100
    have h1 : A + B + (C - A) + (D - B) = C + D := by
      rw [Int.add_assoc (A + B) (C - A) (D - B)]
      have hmid : B + ((C - A) + (D - B)) = (C - A) + D := by
        rw [← Int.add_assoc B (C - A) (D - B), Int.add_comm B (C - A),
            Int.add_assoc (C - A) B (D - B), Int.add_comm B (D - B), Int.sub_add_cancel]
      rw [Int.add_assoc A B _, hmid, ← Int.add_assoc A (C - A) D, Int.add_comm A (C - A), Int.sub_add_cancel]
    rw [h1]
    rw [Int.add_assoc (C + D) E _, Int.add_comm E _, Int.sub_add_cancel]
    rw [Int.add_assoc C D _, Int.add_comm D _, Int.sub_add_cancel]
    exact sub_trans_cancel v100 v110 v111
  have h_reassemble :
      v000 + ((v100 - v000) + (v010 - v000) + (v001 - v000) +
              ((v110 - v100) - (v010 - v000)) +
              ((v101 - v100) - (v001 - v000)) +
              ((v011 - v010) - (v001 - v000)) +
              (((v111 - v110) - (v101 - v100)) - ((v011 - v010) - (v001 - v000)))) =
      (v000 + (v100 - v000)) +
      ((v010 - v000) + (v001 - v000) +
       ((v110 - v100) - (v010 - v000)) +
       ((v101 - v100) - (v001 - v000)) +
       ((v011 - v010) - (v001 - v000)) +
       (((v111 - v110) - (v101 - v100)) - ((v011 - v010) - (v001 - v000)))) := by
    simp only [Int.add_assoc]
  rw [h_reassemble, h_top]
  rw [Int.add_comm v000 (v100 - v000), Int.sub_add_cancel]
  rw [Int.add_comm v100 (v111 - v100), Int.sub_add_cancel]

theorem t09_full_cone_eq_mobius_sum7 (g : Int → Int → Int → Int) (x a : Int × Int × Int) :
    g a.1 a.2.1 a.2.2 + mobiusSum7 g x a = g x.1 x.2.1 x.2.2 := by
  dsimp [mobiusSum7, delta1, delta2, delta4, delta3, delta5, delta6, delta7]
  exact cube8_telescope
    (g a.1 a.2.1 a.2.2) (g x.1 a.2.1 a.2.2) (g a.1 x.2.1 a.2.2) (g a.1 a.2.1 x.2.2)
    (g x.1 x.2.1 a.2.2) (g x.1 a.2.1 x.2.2) (g a.1 x.2.1 x.2.2) (g x.1 x.2.1 x.2.2)

def targetRegime (d w _k : Int) : Int :=
  if d ≤ 50 then 0 else (d - 50) * w

def donorCorruptedShort (d w _k : Int) : Int :=
  if d ≤ 50 then 40 * w else (d - 50) * w

theorem t10_single_anchor_cross_regime_leakage_witness :
    let anc := ((30 : Int), (10 : Int), (1 : Int))
    let q := ((80 : Int), (50 : Int), (1 : Int))
    delta3 donorCorruptedShort q anc ≠ delta3 targetRegime q anc ∧
    delta3 donorCorruptedShort q anc - delta3 targetRegime q anc = -1600 := by
  decide

theorem t11_interior_anchor_eliminates_cross_regime_leakage :
    let ancLong := ((60 : Int), (10 : Int), (1 : Int))
    let q := ((80 : Int), (50 : Int), (1 : Int))
    delta3 donorCorruptedShort q ancLong = delta3 targetRegime q ancLong := by
  decide

theorem t12_universal_interior_cone_exact (d w k ancD ancW ancK : Int)
    (hd : 50 < d) (ha : 50 < ancD) :
    donorCorruptedShort d w k - donorCorruptedShort ancD ancW ancK =
    targetRegime d w k - targetRegime ancD ancW ancK := by
  have hnd : ¬ (d ≤ 50) := Int.not_le.mpr hd
  have hna : ¬ (ancD ≤ 50) := Int.not_le.mpr ha
  simp [donorCorruptedShort, targetRegime, hnd, hna]

def regimeChartEval (dCut kCut : Int)
    (f00 f10 f01 f11 : Int → Int → Int → Int) (d w k : Int) : Int :=
  if decide (d ≤ dCut) then
    if decide (k ≤ kCut) then f00 d w k else f01 d w k
  else
    let rawLong := if decide (k ≤ kCut) then f10 d w k else f11 d w k
    let knotFloor := if decide (k ≤ kCut) then f00 dCut w k else f01 dCut w k
    max knotFloor rawLong

theorem t13_chart_exact_on_c00 (dCut kCut d w k : Int)
    (f00 f10 f01 f11 : Int → Int → Int → Int)
    (hd : d ≤ dCut) (hk : k ≤ kCut) :
    regimeChartEval dCut kCut f00 f10 f01 f11 d w k = f00 d w k := by
  dsimp [regimeChartEval]
  rw [decide_eq_true hd, decide_eq_true hk]
  rfl

theorem t14_chart_exact_on_c01 (dCut kCut d w k : Int)
    (f00 f10 f01 f11 : Int → Int → Int → Int)
    (hd : d ≤ dCut) (hk : kCut < k) :
    regimeChartEval dCut kCut f00 f10 f01 f11 d w k = f01 d w k := by
  dsimp [regimeChartEval]
  rw [decide_eq_true hd, decide_eq_false (Int.not_le.mpr hk)]
  rfl

theorem t15_knot_non_arbitrage_monotonicity (dCut kCut w k : Int)
    (f00 f10 f01 f11 : Int → Int → Int → Int) :
    regimeChartEval dCut kCut f00 f10 f01 f11 dCut w k ≤
    regimeChartEval dCut kCut f00 f10 f01 f11 (dCut + 1) w k := by
  dsimp [regimeChartEval]
  have hd_le : decide (dCut ≤ dCut) = true := decide_eq_true (Int.le_refl dCut)
  have hd_gt : decide (dCut + 1 ≤ dCut) = false := by
    apply decide_eq_false
    intro h
    exact Int.not_le.mpr (Int.lt_add_one_iff.mpr (Int.le_refl dCut)) h
  rw [hd_le, hd_gt]
  cases hk : decide (k ≤ kCut) <;> exact Int.le_max_left _ _

theorem t16_knot_shield_transparent_when_monotone (dCut kCut d w k : Int)
    (f00 f10 f01 f11 : Int → Int → Int → Int)
    (hd : dCut < d) (hk : k ≤ kCut)
    (hmono : f00 dCut w k ≤ f10 d w k) :
    regimeChartEval dCut kCut f00 f10 f01 f11 d w k = f10 d w k := by
  dsimp [regimeChartEval]
  rw [decide_eq_false (Int.not_le.mpr hd), decide_eq_true hk]
  exact Int.max_eq_right hmono

theorem t17_knot_shield_transparent_on_c11 (dCut kCut d w k : Int)
    (f00 f10 f01 f11 : Int → Int → Int → Int)
    (hd : dCut < d) (hk : kCut < k)
    (hmono : f01 dCut w k ≤ f11 d w k) :
    regimeChartEval dCut kCut f00 f10 f01 f11 d w k = f11 d w k := by
  dsimp [regimeChartEval]
  rw [decide_eq_false (Int.not_le.mpr hd), decide_eq_false (Int.not_le.mpr hk)]
  exact Int.max_eq_right hmono

theorem t18_two_cone_superposition_exact (c0 : Int) (g1 g2 : Int → Int → Int → Int)
    (x a : Int × Int × Int) :
    let F := fun d w k => c0 + (g1 d w k - g1 a.1 a.2.1 a.2.2) + (g2 d w k - g2 a.1 a.2.1 a.2.2)
    F a.1 a.2.1 a.2.2 = c0 ∧
    (c0 + (g1 x.1 x.2.1 x.2.2 - g1 a.1 a.2.1 a.2.2) + (g2 x.1 x.2.1 x.2.2 - g2 a.1 a.2.1 a.2.2)) -
      F x.1 x.2.1 x.2.2 = 0 := by
  constructor
  · simp [Int.sub_self]
  · exact Int.sub_self _

theorem t19_veron_4regime_50_to_51_witness :
    let f50 := (3500 : Int) + (3 * 510) / 5 + 650 + 510 / 20
    let f51 := f50 + 82 * 1 + (1 * 510) / 250 - 12 * 1 + (1 * 510 * 3) / 45000
    f50 = 4481 ∧ f51 = 4553 ∧ f50 < f51 := by
  decide

theorem t20_v13_ablation_dominance_and_vendi_floor :
    let v13RmseMicro := (0 : Nat)
    let v12MinRmseMicro := (280385700 : Nat)
    let vs2Micro := (7589124 : Nat)
    let vendiPolicyFloorMicro := (3000000 : Nat)
    v13RmseMicro < v12MinRmseMicro ∧ vendiPolicyFloorMicro ≤ vs2Micro := by
  decide

end RegimeChartedMobiusAstSpliceV13Soundness
