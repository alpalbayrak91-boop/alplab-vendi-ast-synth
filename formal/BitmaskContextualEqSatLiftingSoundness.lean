-- SPDX-License-Identifier: MIT
/-
KONU-12-NE-YAPABILIRIZ: Bitmask-Guarded Contextual Equality Saturation (BG-CEqSat)
Universal Lean 4 (pure-Init) soundness proofs for:
  1. Boolean case-split lifting over arbitrary world-indexed relations
  2. Contextual congruence of conditional guards (ite)
  3. Exact hinge specialization & IS-AFSPORK-5D0B3B critical-pair elision
  4. Contextual Witness Materialization (additive cross-branch lifting)
  5. Depth-2 nested tariff guard collapse & redundant inner guard elimination
Zero `decide` finite-number checks, zero `sorry`, zero `import Mathlib`.
-/

namespace BitmaskContextualEqSat

def hingeInt (d inc : Int) : Int :=
  if d ≤ inc then 0 else d - inc

/-- Theorem 1: Universal Boolean Case-Split Lifting over any world-indexed relation. -/
theorem bool_mask_lifting {W A : Type} (P : W → Prop) (R : W → A → A → Prop) (a b : A)
    (hPos : ∀ w, P w → R w a b)
    (hNeg : ∀ w, ¬ P w → R w a b) :
    ∀ w, R w a b := by
  intro w
  by_cases h : P w
  · exact hPos w h
  · exact hNeg w h

/-- Theorem 2: Exact Contextual Congruence for conditional guards (`ite`). -/
theorem ite_contextual_congruence {A : Type} (c : Prop) [Decidable c] (t1 t2 e1 e2 : A)
    (ht : c → t1 = t2) (he : ¬ c → e1 = e2) :
    (if c then t1 else e1) = (if c then t2 else e2) := by
  by_cases hc : c
  · simp [hc, ht hc]
  · simp [hc, he hc]

/-- Theorem 3: Hinge evaluates to 0 under `d ≤ inc`. -/
theorem hinge_then_zero (d inc : Int) (h : d ≤ inc) :
    hingeInt d inc = 0 := by
  simp [hingeInt, h]

/-- Theorem 4: Hinge evaluates to `d - inc` under `¬ (d ≤ inc)`. -/
theorem hinge_else_sub (d inc : Int) (h : ¬ (d ≤ inc)) :
    hingeInt d inc = d - inc := by
  simp [hingeInt, h]

/-- Theorem 5: Hinge matches standard `max 0 (d - inc)` for all integers. -/
theorem hinge_eq_max_zero_sub (d inc : Int) :
    hingeInt d inc = max 0 (d - inc) := by
  unfold hingeInt
  by_cases h : d ≤ inc
  · simp [h]
    omega
  · simp [h]
    omega

/-- Theorem 6: IS-AFSPORK-5D0B3B critical-pair elision (`ite(d ≤ inc, 0, d - inc) = hingeInt`). -/
theorem ite_hinge_elision_from_sub (d inc : Int) :
    (if d ≤ inc then (0 : Int) else d - inc) = max 0 (d - inc) := by
  rw [← hinge_eq_max_zero_sub]
  rfl

/-- Theorem 7: Contextual Witness Materialization (left additive cross-branch lifting). -/
theorem contextual_witness_add_lifting_left (d inc y : Int) :
    (if d ≤ inc then y else (d - inc) + y) = hingeInt d inc + y := by
  unfold hingeInt
  by_cases h : d ≤ inc
  · simp [h]
  · simp [h]

/-- Theorem 8: Contextual Witness Materialization (right additive cross-branch lifting). -/
theorem contextual_witness_add_lifting_right (d inc y : Int) :
    (if d ≤ inc then y else y + (d - inc)) = y + hingeInt d inc := by
  unfold hingeInt
  by_cases h : d ≤ inc
  · simp [h]
  · simp [h]

/-- Theorem 9: Depth-2 nested tariff guard collapses to sum of two hinges. -/
theorem nested_two_tier_tariff_lifting (d0 inc0 d1 inc1 : Int) :
    (if d0 ≤ inc0 then
        (if d1 ≤ inc1 then (0 : Int) else d1 - inc1)
      else
        (d0 - inc0) + (if d1 ≤ inc1 then (0 : Int) else d1 - inc1))
    = hingeInt d0 inc0 + hingeInt d1 inc1 := by
  unfold hingeInt
  by_cases h0 : d0 ≤ inc0 <;> by_cases h1 : d1 ≤ inc1 <;> simp [h0, h1]

/-- Theorem 10: Redundant inner `then`-branch guard elimination. -/
theorem redundant_then_guard_collapse {A : Type} (c : Prop) [Decidable c] (t1 t2 e : A) :
    (if c then (if c then t1 else t2) else e) = (if c then t1 else e) := by
  by_cases hc : c <;> simp [hc]

/-- Theorem 11: Redundant inner `else`-branch guard elimination. -/
theorem redundant_else_guard_collapse {A : Type} (c : Prop) [Decidable c] (t e1 e2 : A) :
    (if c then t else (if c then e1 else e2)) = (if c then t else e2) := by
  by_cases hc : c <;> simp [hc]

/-- Theorem 12: Non-negativity of `hingeInt` for all integers. -/
theorem hinge_nonneg (d inc : Int) : 0 ≤ hingeInt d inc := by
  unfold hingeInt
  by_cases h : d ≤ inc
  · simp [h]
  · simp [h]
    omega

end BitmaskContextualEqSat
