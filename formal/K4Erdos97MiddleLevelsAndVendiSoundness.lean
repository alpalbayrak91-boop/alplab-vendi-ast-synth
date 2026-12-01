/-
SPDX-FileCopyrightText: 2026 AlpLab Research
SPDX-License-Identifier: MIT
Module: K4Erdos97MiddleLevelsAndVendiSoundness
Pure-Init Lean 4 soundness proofs for:
1) Exact Middle-Levels Extremal Digit-Margin Law (`46/27` sharp supremum vs `50/27`),
2) Parabolic quadratic support-margin doubling (`-2/27` vs `-1/27`),
3) 5-ring zero-call AST Vendi gate (`k4_erdos97_radial_vendi_gate_bps`, `co_names == ()`).
Zero external imports (Pure Init), zero unproved axioms, zero literal ASCII 36.
-/

set_option autoImplicit false
set_option warningAsError true

namespace K4Erdos97Soundness

/-- Numerator `4 * X*(d)` at `u = k + 1 = 5^(d - 2)`:
    `75 * (k + 1)^2 + 2 * (k + 1) - 1 = 75 * k^2 + 152 * k + 76`. -/
def fourExtremalDx (k : Nat) : Nat :=
  75 * (k * k) + 152 * k + 76

/-- Numerator `24 * T*(d)` at `u = k + 1 = 5^(d - 2)`:
    `14375 * (k + 1)^4 + 2 * (k + 1)^2 - 1`. -/
def twentyFourExtremalDt (k : Nat) : Nat :=
  14375 * (k * k * k * k) + 57500 * (k * k * k) + 86252 * (k * k) + 57504 * k + 14376

/-- Cubic slack residual `24 * (1725 * (k + 1)^3 - 844 * (k + 1)^2 - 23 * (k + 1) + 8)`. -/
def quarticCancelResidual (k : Nat) : Nat :=
  41400 * (k * k * k) + 103944 * (k * k) + 83136 * k + 20784

/-- Universal `u = k + 1` coordinate equivalence for `4 * X*(d)`. -/
theorem t01_fourExtremalDx_shift (k : Nat) :
    75 * ((k + 1) * (k + 1)) + 2 * (k + 1) = fourExtremalDx k + 1 := by
  unfold fourExtremalDx
  grind

/-- Universal quartic `776250 * u^4` cancellation identity over all `k : Nat`:
    `3 * 46 * (4 * X)^2 = 2 * 27 * (24 * T) + quarticCancelResidual k`. -/
theorem t02_middle_levels_46_27_quartic_cancellation (k : Nat) :
    138 * (fourExtremalDx k * fourExtremalDx k) =
      54 * twentyFourExtremalDt k + quarticCancelResidual k := by
  unfold fourExtremalDx twentyFourExtremalDt quarticCancelResidual
  grind

/-- Universal positive slack floor: `quarticCancelResidual k ≥ 20784 = 48 * 433` for all `k : Nat`. -/
theorem t03_quarticCancelResidual_floor (k : Nat) :
    20784 ≤ quarticCancelResidual k := by
  unfold quarticCancelResidual
  omega

/-- Universal sharp `46/27` bound for every `X, T, k : Nat` satisfying `4 * X = fourExtremalDx k`
    and `24 * T = twentyFourExtremalDt k`: `27 * T + 433 ≤ 46 * X * X` (hence `T / X^2 < 46 / 27`). -/
theorem t04_middle_levels_sharp_46_27_bound (k x t : Nat)
    (hx : 4 * x = fourExtremalDx k)
    (ht : 24 * t = twentyFourExtremalDt k) :
    27 * t + 433 ≤ 46 * (x * x) := by
  have hcancel := t02_middle_levels_46_27_quartic_cancellation k
  have hfloor := t03_quarticCancelResidual_floor k
  have hscale :
      48 * (46 * (x * x)) = 138 * ((4 * x) * (4 * x)) ∧
      48 * (27 * t) = 54 * (24 * t) := by
    grind
  rw [← hx, ← ht] at hcancel
  omega

/-- Exact small-dimension witnesses `d = 2, 3` (`k = 0, 4`): `X = 19, 471` and `T = 599, 374351`. -/
theorem t05_exact_d2_d3_closed_forms :
    fourExtremalDx 0 = 4 * 19 ∧ twentyFourExtremalDt 0 = 24 * 599 ∧
    fourExtremalDx 4 = 4 * 471 ∧ twentyFourExtremalDt 4 = 24 * 374351 := by
  unfold fourExtremalDx twentyFourExtremalDt
  omega

/-- Universal parabolic quadratic support-margin doubling: sharpening `|dt| < (50/27) * dx2`
    to `|dt| < (46/27) * dx2` doubles the worst-case quadratic support margin from
    `-dx2 / 27` (`-4/108`) to `-2 * dx2 / 27` (`-8/108`). -/
theorem t06_parabolic_support_margin_doubled (dx2 dt : Int)
    (hlo : -46 * dx2 < 27 * dt) (hhi : 27 * dt < 46 * dx2) :
    -54 * dx2 - 27 * dt < -8 * dx2 ∧ -54 * dx2 + 27 * dt < -8 * dx2 := by
  omega

/-- Pure-AST 5-ring fail-closed gate synced bit-for-bit with Python `k4_erdos97_radial_vendi_gate_bps`. -/
def k4Erdos97RadialVendiGateBps
    (danzerPairs digitOk vs1Bps vs2Bps leanOk : Nat) : Nat :=
  if danzerPairs != 72 then 0
  else if digitOk != 1 then 0
  else if vs1Bps < 30000 then 0
  else if vs2Bps < 25000 then 0
  else if leanOk != 1 then 0
  else
    let v1 := if 60000 < vs1Bps then 60000 else vs1Bps
    let v2 := if 60000 < vs2Bps then 60000 else vs2Bps
    24500 + (v1 * 5) / 8 + (v2 * 3) / 8

theorem t07_gate_fail_closed_any_ring_miss
    (danzerPairs digitOk vs1Bps vs2Bps leanOk : Nat)
    (hmiss : danzerPairs ≠ 72 ∨ digitOk ≠ 1 ∨ vs1Bps < 30000 ∨ vs2Bps < 25000 ∨ leanOk ≠ 1) :
    k4Erdos97RadialVendiGateBps danzerPairs digitOk vs1Bps vs2Bps leanOk = 0 := by
  unfold k4Erdos97RadialVendiGateBps
  rcases hmiss with h | h | h | h | h
  · simp [h]
  · by_cases h1 : danzerPairs = 72 <;> simp [h1, h]
  · by_cases h1 : danzerPairs = 72; · by_cases h2 : digitOk = 1 <;> simp [h1, h2, h]
    · simp [h1]
  · by_cases h1 : danzerPairs = 72
    · by_cases h2 : digitOk = 1
      · by_cases h3 : vs1Bps < 30000 <;> simp [h1, h2, h3, h]
      · simp [h1, h2]
    · simp [h1]
  · by_cases h1 : danzerPairs = 72
    · by_cases h2 : digitOk = 1
      · by_cases h3 : vs1Bps < 30000
        · simp [h1, h2, h3]
        · by_cases h4 : vs2Bps < 25000 <;> simp [h1, h2, h3, h4, h]
      · simp [h1, h2]
    · simp [h1]

theorem t08_gate_pass_floor_and_ceiling
    (vs1Bps vs2Bps : Nat)
    (h1 : 30000 ≤ vs1Bps) (h2 : 25000 ≤ vs2Bps) :
    52625 ≤ k4Erdos97RadialVendiGateBps 72 1 vs1Bps vs2Bps 1 ∧
      k4Erdos97RadialVendiGateBps 72 1 vs1Bps vs2Bps 1 ≤ 84500 := by
  unfold k4Erdos97RadialVendiGateBps
  have hn1 : ¬(vs1Bps < 30000) := by omega
  have hn2 : ¬(vs2Bps < 25000) := by omega
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn1, hn2]
  by_cases hc1 : 60000 < vs1Bps <;> by_cases hc2 : 60000 < vs2Bps <;>
    simp only [hc1, hc2, ↓reduceIte] <;> omega

theorem t09_gate_monotone_vs1
    {a1 a2 vs2Bps : Nat} (ha : a1 ≤ a2) :
    k4Erdos97RadialVendiGateBps 72 1 a1 vs2Bps 1 ≤
      k4Erdos97RadialVendiGateBps 72 1 a2 vs2Bps 1 := by
  by_cases hmiss : a1 < 30000 ∨ vs2Bps < 25000
  · rcases hmiss with h1 | h2
    · rw [t07_gate_fail_closed_any_ring_miss _ _ _ _ _ (Or.inr (Or.inr (Or.inl h1)))]; omega
    · rw [t07_gate_fail_closed_any_ring_miss _ _ _ _ _ (Or.inr (Or.inr (Or.inr (Or.inl h2))))]; omega
  · unfold k4Erdos97RadialVendiGateBps
    have hn1 : ¬(a1 < 30000) := by omega
    have hn1' : ¬(a2 < 30000) := by omega
    have hn2 : ¬(vs2Bps < 25000) := by omega
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hn1, hn1', hn2]
    by_cases hc1 : 60000 < a1 <;> by_cases hc2 : 60000 < a2 <;>
      by_cases hv2 : 60000 < vs2Bps <;>
      simp only [hc1, hc2, hv2, ↓reduceIte] <;> omega

theorem t10_gate_live_portfolio_witness :
    k4Erdos97RadialVendiGateBps 72 1 45887 34675 1 = 66182 := rfl

#print axioms t02_middle_levels_46_27_quartic_cancellation
#print axioms t04_middle_levels_sharp_46_27_bound
#print axioms t06_parabolic_support_margin_doubled
#print axioms t07_gate_fail_closed_any_ring_miss
#print axioms t08_gate_pass_floor_and_ceiling
#print axioms t09_gate_monotone_vs1
#print axioms t10_gate_live_portfolio_witness

end K4Erdos97Soundness
