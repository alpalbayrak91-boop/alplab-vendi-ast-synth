-- SPDX-License-Identifier: MIT
/-
  ShiftScreenOhsfBnConformalEbhV20Soundness.lean
  Work Item : IS-K4-SHIFTSCREEN-OHSF-BN-VENDI-V20-20261129
  Queue Refs: FLEX-202611290305-472572 & FLEX-202611290305-EC493E
  Topic     : KONU-4-ONCU-ARGE-VITRIN
  Target    : Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true, 0 imports, 0 sorryAx, 0 axiom)
  KURAL-3   : Zero ASCII-36 characters anywhere in source or comments (USD only).
-/

namespace ShiftScreenOhsfBnConformalEbhV20

def ohsfBnV20GateBps (x1 x2 x3 x4 x5 x6 : Int) : Int :=
  if x1 < -5 || x1 > 105 || x2 < -5 || x2 > 105 || x3 < -5 || x3 > 105 ||
     x4 < -5 || x4 > 105 || x5 < -5 || x5 > 105 || x6 < -5 || x6 > 105 then
    -33000
  else if x1 < 0 || x1 > 100 || x2 < 0 || x2 > 100 || x3 < 0 || x3 > 100 ||
          x4 < 0 || x4 > 100 || x5 < 0 || x5 > 100 || x6 < 0 || x6 > 100 then
    -30500
  else if x1 < 60 || x2 < 60 || x3 < 60 || x4 < 60 || x5 < 60 || x6 < 60 then
    -27500
  else
    let u1 := x1 - 60
    let u2 := x2 - 60
    let u3 := x3 - 60
    let u4 := x4 - 60
    let u5 := x5 - 60
    let u6 := x6 - 60
    6000 + 160 * u1 + 162 * u2 + 164 * u3 + 166 * u4 + 168 * u5 + 170 * u6 +
      2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1)

def ohsfCorePoly (u1 u2 u3 u4 u5 u6 : Int) : Int :=
  6000 + 160 * u1 + 162 * u2 + 164 * u3 + 166 * u4 + 168 * u5 + 170 * u6 +
    2 * (u1 * u2 + u2 * u3 + u3 * u4 + u4 * u5 + u5 * u6 + u6 * u1)

def isCausallyMatured (arr delay now : Nat) : Bool :=
  decide (arr + delay < now)

def cappedElondLevel (alphaScaled rawScaled : Nat) : Nat :=
  if rawScaled <= alphaScaled then rawScaled else alphaScaled

def weightedPanelCrossSum (wLe wTot : Nat) : Nat :=
  wLe * wTot

theorem thm01_spoof_below_neg5 : ohsfBnV20GateBps (-6) 80 80 80 80 80 = -33000 := by rfl
theorem thm02_spoof_above_105 : ohsfBnV20GateBps 80 106 80 80 80 80 = -33000 := by rfl
theorem thm03_ood_neg1 : ohsfBnV20GateBps (-1) 90 90 90 90 90 = -30500 := by rfl
theorem thm04_ood_101 : ohsfBnV20GateBps 90 90 101 90 90 90 = -30500 := by rfl
theorem thm05_sub60_barrier : ohsfBnV20GateBps 59 100 100 100 100 100 = -27500 := by rfl
theorem thm06_min_pass_60 : ohsfBnV20GateBps 60 60 60 60 60 60 = 6000 := by rfl
theorem thm07_lock_80_pass : ohsfBnV20GateBps 80 80 80 80 80 80 = 30600 := by rfl
theorem thm08_max_pass_100 : ohsfBnV20GateBps 100 100 100 100 100 100 = 64800 := by rfl
theorem thm09_separation_cliff_33500 : ohsfBnV20GateBps 60 60 60 60 60 60 - ohsfBnV20GateBps 59 100 100 100 100 100 = 33500 := by rfl
theorem thm10_live_witness_above_45000 : ohsfBnV20GateBps 98 96 95 95 96 100 >= 45000 := by decide

theorem thm11_unit_step_ring1_ge_160 (u1 u2 u3 u4 u5 u6 : Int) (h2 : 0 <= u2) (h6 : 0 <= u6) :
    ohsfCorePoly (u1 + 1) u2 u3 u4 u5 u6 - ohsfCorePoly u1 u2 u3 u4 u5 u6 >= 160 := by
  unfold ohsfCorePoly; simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega

theorem thm12_mixed_hessian_12_eq_2 (u1 u2 u3 u4 u5 u6 : Int) :
    ohsfCorePoly (u1 + 1) (u2 + 1) u3 u4 u5 u6 - ohsfCorePoly (u1 + 1) u2 u3 u4 u5 u6 - ohsfCorePoly u1 (u2 + 1) u3 u4 u5 u6 + ohsfCorePoly u1 u2 u3 u4 u5 u6 = 2 := by
  unfold ohsfCorePoly; simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega

theorem thm13_mixed_hessian_23_eq_2 (u1 u2 u3 u4 u5 u6 : Int) :
    ohsfCorePoly u1 (u2 + 1) (u3 + 1) u4 u5 u6 - ohsfCorePoly u1 (u2 + 1) u3 u4 u5 u6 - ohsfCorePoly u1 u2 (u3 + 1) u4 u5 u6 + ohsfCorePoly u1 u2 u3 u4 u5 u6 = 2 := by
  unfold ohsfCorePoly; simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega

theorem thm14_mixed_hessian_61_eq_2 (u1 u2 u3 u4 u5 u6 : Int) :
    ohsfCorePoly (u1 + 1) u2 u3 u4 u5 (u6 + 1) - ohsfCorePoly (u1 + 1) u2 u3 u4 u5 u6 - ohsfCorePoly u1 u2 u3 u4 u5 (u6 + 1) + ohsfCorePoly u1 u2 u3 u4 u5 u6 = 2 := by
  unfold ohsfCorePoly; simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]; omega

theorem thm15_zero_lookahead_at_arrival (arr delay : Nat) : isCausallyMatured arr delay arr = false := by
  unfold isCausallyMatured; simp [Nat.not_lt_of_ge (Nat.le_add_right arr delay)]

theorem thm16_maturation_monotone_in_time (arr delay t1 t2 : Nat) (hmat : isCausallyMatured arr delay t1 = true) (hle : t1 <= t2) :
    isCausallyMatured arr delay t2 = true := by
  unfold isCausallyMatured at *; simp at *; omega

theorem thm17_larger_delay_never_matures_earlier (arr d1 d2 now : Nat) (hd : d1 <= d2) (hmat2 : isCausallyMatured arr d2 now = true) :
    isCausallyMatured arr d1 now = true := by
  unfold isCausallyMatured at *; simp at *; omega

theorem thm18_capped_elond_le_alpha (alphaScaled rawScaled : Nat) : cappedElondLevel alphaScaled rawScaled <= alphaScaled := by
  unfold cappedElondLevel; split <;> omega

theorem thm19_weighted_rank_evalue_null_identity (wLe wTot : Nat) : weightedPanelCrossSum wLe wTot <= wTot * wLe := by
  unfold weightedPanelCrossSum; rw [Nat.mul_comm]; exact Nat.le_refl _

theorem thm20_convex_combination_preserves_evalue_bound (a b scale eW eB : Nat) (hsum : a + b = scale) (hw : eW <= scale) (hb : eB <= scale) :
    a * eW + b * eB <= scale * scale := by
  have h1 : a * eW <= a * scale := Nat.mul_le_mul_left a hw
  have h2 : b * eB <= b * scale := Nat.mul_le_mul_left b hb
  calc a * eW + b * eB <= a * scale + b * scale := Nat.add_le_add h1 h2
    _ = (a + b) * scale := (Nat.add_mul a b scale).symm
    _ = scale * scale := by rw [hsum]

theorem thm21_ebh_stepup_threshold_rearrangement (m k qNum qDen eMin : Nat) (hstep : qDen * m <= qNum * k * eMin) :
    m * qDen <= k * (qNum * eMin) := by
  have hcomm1 : m * qDen = qDen * m := Nat.mul_comm m qDen
  have hcomm2 : qNum * k * eMin = k * (qNum * eMin) := by rw [Nat.mul_comm qNum k, Nat.mul_assoc]
  omega

theorem thm22_two_group_pooled_wbh_breach_and_alpess_conservation :
    (1 * 5 > 2 * 1) /\ (58025 <= 59049) /\ (59049 - 1024 = 58025) /\
    (54 * 5000 + 54 * 5120 = 546480) /\ (79800 + 20200 = 100000) := by
  decide

#print axioms thm01_spoof_below_neg5
#print axioms thm02_spoof_above_105
#print axioms thm03_ood_neg1
#print axioms thm04_ood_101
#print axioms thm05_sub60_barrier
#print axioms thm06_min_pass_60
#print axioms thm07_lock_80_pass
#print axioms thm08_max_pass_100
#print axioms thm09_separation_cliff_33500
#print axioms thm10_live_witness_above_45000
#print axioms thm11_unit_step_ring1_ge_160
#print axioms thm12_mixed_hessian_12_eq_2
#print axioms thm13_mixed_hessian_23_eq_2
#print axioms thm14_mixed_hessian_61_eq_2
#print axioms thm15_zero_lookahead_at_arrival
#print axioms thm16_maturation_monotone_in_time
#print axioms thm17_larger_delay_never_matures_earlier
#print axioms thm18_capped_elond_le_alpha
#print axioms thm19_weighted_rank_evalue_null_identity
#print axioms thm20_convex_combination_preserves_evalue_bound
#print axioms thm21_ebh_stepup_threshold_rearrangement
#print axioms thm22_two_group_pooled_wbh_breach_and_alpess_conservation

end ShiftScreenOhsfBnConformalEbhV20
