-- SPDX-License-Identifier: MIT
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

noncomputable section
open scoped BigOperators

namespace OpenQuantumProblem35

abbrev Config (n d : ℕ) := Fin n → Fin d

abbrev StateVector (n d : ℕ) := EuclideanSpace ℂ (Config n d)

abbrev mkStateVector {n d : ℕ} (ψ : Config n d → ℂ) : StateVector n d :=
  WithLp.toLp 2 ψ

instance {n d : ℕ} :
    CoeFun (StateVector n d) (fun _ => Config n d → ℂ) where
  coe ψ := ψ.ofLp

@[simp]
lemma mkStateVector_apply {n d : ℕ} (ψ : Config n d → ℂ) (x : Config n d) :
    mkStateVector ψ x = ψ x := rfl

def IsNormalized {n d : ℕ} (ψ : StateVector n d) : Prop :=
  ‖ψ‖ = 1

lemma isNormalized_iff_norm_sq_eq_one {n d : ℕ} (ψ : StateVector n d) :
    IsNormalized ψ ↔ ‖ψ‖ ^ 2 = 1 := by
  constructor
  · intro h
    rw [IsNormalized] at h
    calc
      ‖ψ‖ ^ 2 = (1 : ℝ) ^ 2 := by rw [h]
      _ = 1 := by norm_num
  · intro h
    rw [IsNormalized]
    have hsq : ‖ψ‖ ^ 2 = (1 : ℝ) ^ 2 := by simpa using h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hnorm | hnorm
    · exact hnorm
    · have hnonneg : 0 ≤ ‖ψ‖ := norm_nonneg ψ
      linarith

def permuteConfig {n d : ℕ} (π : Equiv.Perm (Fin n)) (x : Config n d) : Config n d :=
  fun i => x (π i)

def permuteState {n d : ℕ} (π : Equiv.Perm (Fin n)) (ψ : StateVector n d) : StateVector n d :=
  mkStateVector fun x => ψ (permuteConfig π x)

@[simp]
lemma permuteState_apply {n d : ℕ} (π : Equiv.Perm (Fin n)) (ψ : StateVector n d) (x : Config n d) :
    permuteState π ψ x = ψ (permuteConfig π x) := by
  rw [permuteState, mkStateVector_apply]

def combineFirst {n d : ℕ} (m : ℕ) (hm : m ≤ n)
    (x : Config m d) (y : Config (n - m) d) : Config n d :=
  fun i =>
    if hi : i.1 < m then
      x ⟨i.1, hi⟩
    else
      y ⟨i.1 - m, by
        have him : m ≤ i.1 := Nat.le_of_not_gt hi
        omega⟩

def leftIndex {m n : ℕ} (hm : m ≤ n) (i : Fin m) : Fin n :=
  ⟨i.1, lt_of_lt_of_le i.2 hm⟩

def rightIndex {m n : ℕ} (hm : m ≤ n) (i : Fin (n - m)) : Fin n :=
  ⟨m + i.1, by omega⟩

@[simp]
lemma combineFirst_leftIndex {n d m : ℕ} (hm : m ≤ n)
    (x : Config m d) (y : Config (n - m) d) (i : Fin m) :
    combineFirst (n := n) (d := d) m hm x y (leftIndex hm i) = x i := by
  simp [combineFirst, leftIndex, i.2]

@[simp]
lemma combineFirst_rightIndex {n d m : ℕ} (hm : m ≤ n)
    (x : Config m d) (y : Config (n - m) d) (i : Fin (n - m)) :
    combineFirst (n := n) (d := d) m hm x y (rightIndex hm i) = y i := by
  have hnot : ¬ m + i.1 < m := by omega
  simp [combineFirst, rightIndex, hnot]

noncomputable def reducedDensityFirst {n d : ℕ} (m : ℕ) (hm : m ≤ n) (ψ : StateVector n d) :
    Matrix (Config m d) (Config m d) ℂ :=
  fun x y =>
    ∑ z : Config (n - m) d,
      ψ (combineFirst (n := n) (d := d) m hm x z) *
        star (ψ (combineFirst (n := n) (d := d) m hm y z))

noncomputable def maximallyMixed (m d : ℕ) :
    Matrix (Config m d) (Config m d) ℂ :=
  ((Fintype.card (Config m d) : ℂ)⁻¹) •
    (1 : Matrix (Config m d) (Config m d) ℂ)

def HasMaximallyMixedFirstReduction {n d : ℕ} (m : ℕ) (hm : m ≤ n)
    (ψ : StateVector n d) : Prop :=
  reducedDensityFirst (n := n) (d := d) m hm ψ = maximallyMixed m d

def IsAME {n d : ℕ} (ψ : StateVector n d) : Prop :=
  IsNormalized ψ ∧
    ∀ π : Equiv.Perm (Fin n),
      HasMaximallyMixedFirstReduction (n := n) (d := d)
        (n / 2) (Nat.div_le_self n 2) (permuteState π ψ)

def ExistsAME (n d : ℕ) : Prop :=
  ∃ ψ : StateVector n d, IsAME (n := n) (d := d) ψ

@[simp]
lemma card_config (m d : ℕ) : Fintype.card (Config m d) = d ^ m := by
  simp [Config]

/-! ## 2. Higuchi--Sudbery No-Go Theorem (`¬ ExistsAME 4 2`) via Rains Shadow Identity -/

lemma rains_complex_shadow_eval (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : ℂ)
    (h_0_0_0 : (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3) = (1 / 4 : ℂ)) (h_0_0_1 : (a0 * b4 + a1 * b5 + a2 * b6 + a3 * b7) = (0 : ℂ)) (h_0_0_2 : (a0 * b8 + a1 * b9 + a2 * b10 + a3 * b11) = (0 : ℂ)) (h_0_0_3 : (a0 * b12 + a1 * b13 + a2 * b14 + a3 * b15) = (0 : ℂ)) (h_0_1_0 : (a4 * b0 + a5 * b1 + a6 * b2 + a7 * b3) = (0 : ℂ)) (h_0_1_1 : (a4 * b4 + a5 * b5 + a6 * b6 + a7 * b7) = (1 / 4 : ℂ)) (h_0_1_2 : (a4 * b8 + a5 * b9 + a6 * b10 + a7 * b11) = (0 : ℂ)) (h_0_1_3 : (a4 * b12 + a5 * b13 + a6 * b14 + a7 * b15) = (0 : ℂ)) (h_0_2_0 : (a8 * b0 + a9 * b1 + a10 * b2 + a11 * b3) = (0 : ℂ)) (h_0_2_1 : (a8 * b4 + a9 * b5 + a10 * b6 + a11 * b7) = (0 : ℂ)) (h_0_2_2 : (a8 * b8 + a9 * b9 + a10 * b10 + a11 * b11) = (1 / 4 : ℂ)) (h_0_2_3 : (a8 * b12 + a9 * b13 + a10 * b14 + a11 * b15) = (0 : ℂ)) (h_0_3_0 : (a12 * b0 + a13 * b1 + a14 * b2 + a15 * b3) = (0 : ℂ)) (h_0_3_1 : (a12 * b4 + a13 * b5 + a14 * b6 + a15 * b7) = (0 : ℂ)) (h_0_3_2 : (a12 * b8 + a13 * b9 + a14 * b10 + a15 * b11) = (0 : ℂ)) (h_0_3_3 : (a12 * b12 + a13 * b13 + a14 * b14 + a15 * b15) = (1 / 4 : ℂ)) (h_1_0_0 : (a0 * b0 + a1 * b1 + a4 * b4 + a5 * b5) = (1 / 4 : ℂ)) (h_1_0_1 : (a0 * b2 + a1 * b3 + a4 * b6 + a5 * b7) = (0 : ℂ)) (h_1_0_2 : (a0 * b8 + a1 * b9 + a4 * b12 + a5 * b13) = (0 : ℂ)) (h_1_0_3 : (a0 * b10 + a1 * b11 + a4 * b14 + a5 * b15) = (0 : ℂ)) (h_1_1_0 : (a2 * b0 + a3 * b1 + a6 * b4 + a7 * b5) = (0 : ℂ)) (h_1_1_1 : (a2 * b2 + a3 * b3 + a6 * b6 + a7 * b7) = (1 / 4 : ℂ)) (h_1_1_2 : (a2 * b8 + a3 * b9 + a6 * b12 + a7 * b13) = (0 : ℂ)) (h_1_1_3 : (a2 * b10 + a3 * b11 + a6 * b14 + a7 * b15) = (0 : ℂ)) (h_1_2_0 : (a8 * b0 + a9 * b1 + a12 * b4 + a13 * b5) = (0 : ℂ)) (h_1_2_1 : (a8 * b2 + a9 * b3 + a12 * b6 + a13 * b7) = (0 : ℂ)) (h_1_2_2 : (a8 * b8 + a9 * b9 + a12 * b12 + a13 * b13) = (1 / 4 : ℂ)) (h_1_2_3 : (a8 * b10 + a9 * b11 + a12 * b14 + a13 * b15) = (0 : ℂ)) (h_1_3_0 : (a10 * b0 + a11 * b1 + a14 * b4 + a15 * b5) = (0 : ℂ)) (h_1_3_1 : (a10 * b2 + a11 * b3 + a14 * b6 + a15 * b7) = (0 : ℂ)) (h_1_3_2 : (a10 * b8 + a11 * b9 + a14 * b12 + a15 * b13) = (0 : ℂ)) (h_1_3_3 : (a10 * b10 + a11 * b11 + a14 * b14 + a15 * b15) = (1 / 4 : ℂ)) (h_2_0_0 : (a0 * b0 + a2 * b2 + a4 * b4 + a6 * b6) = (1 / 4 : ℂ)) (h_2_0_1 : (a0 * b1 + a2 * b3 + a4 * b5 + a6 * b7) = (0 : ℂ)) (h_2_0_2 : (a0 * b8 + a2 * b10 + a4 * b12 + a6 * b14) = (0 : ℂ)) (h_2_0_3 : (a0 * b9 + a2 * b11 + a4 * b13 + a6 * b15) = (0 : ℂ)) (h_2_1_0 : (a1 * b0 + a3 * b2 + a5 * b4 + a7 * b6) = (0 : ℂ)) (h_2_1_1 : (a1 * b1 + a3 * b3 + a5 * b5 + a7 * b7) = (1 / 4 : ℂ)) (h_2_1_2 : (a1 * b8 + a3 * b10 + a5 * b12 + a7 * b14) = (0 : ℂ)) (h_2_1_3 : (a1 * b9 + a3 * b11 + a5 * b13 + a7 * b15) = (0 : ℂ)) (h_2_2_0 : (a8 * b0 + a10 * b2 + a12 * b4 + a14 * b6) = (0 : ℂ)) (h_2_2_1 : (a8 * b1 + a10 * b3 + a12 * b5 + a14 * b7) = (0 : ℂ)) (h_2_2_2 : (a8 * b8 + a10 * b10 + a12 * b12 + a14 * b14) = (1 / 4 : ℂ)) (h_2_2_3 : (a8 * b9 + a10 * b11 + a12 * b13 + a14 * b15) = (0 : ℂ)) (h_2_3_0 : (a9 * b0 + a11 * b2 + a13 * b4 + a15 * b6) = (0 : ℂ)) (h_2_3_1 : (a9 * b1 + a11 * b3 + a13 * b5 + a15 * b7) = (0 : ℂ)) (h_2_3_2 : (a9 * b8 + a11 * b10 + a13 * b12 + a15 * b14) = (0 : ℂ)) (h_2_3_3 : (a9 * b9 + a11 * b11 + a13 * b13 + a15 * b15) = (1 / 4 : ℂ)) :
    (2 * ((a0 * a15) + -(a1 * a14) + -(a2 * a13) + (a3 * a12) + -(a4 * a11) + (a5 * a10) + (a6 * a9) + -(a7 * a8))) * (2 * ((b0 * b15) + -(b1 * b14) + -(b2 * b13) + (b3 * b12) + -(b4 * b11) + (b5 * b10) + (b6 * b9) + -(b7 * b8))) = (-(1 / 2) : ℂ) := by
  let g0_00 : ℂ := (a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3)
  let g0_01 : ℂ := (a0 * b4 + a1 * b5 + a2 * b6 + a3 * b7)
  let g0_02 : ℂ := (a0 * b8 + a1 * b9 + a2 * b10 + a3 * b11)
  let g0_03 : ℂ := (a0 * b12 + a1 * b13 + a2 * b14 + a3 * b15)
  let g0_10 : ℂ := (a4 * b0 + a5 * b1 + a6 * b2 + a7 * b3)
  let g0_11 : ℂ := (a4 * b4 + a5 * b5 + a6 * b6 + a7 * b7)
  let g0_12 : ℂ := (a4 * b8 + a5 * b9 + a6 * b10 + a7 * b11)
  let g0_13 : ℂ := (a4 * b12 + a5 * b13 + a6 * b14 + a7 * b15)
  let g0_20 : ℂ := (a8 * b0 + a9 * b1 + a10 * b2 + a11 * b3)
  let g0_21 : ℂ := (a8 * b4 + a9 * b5 + a10 * b6 + a11 * b7)
  let g0_22 : ℂ := (a8 * b8 + a9 * b9 + a10 * b10 + a11 * b11)
  let g0_23 : ℂ := (a8 * b12 + a9 * b13 + a10 * b14 + a11 * b15)
  let g0_30 : ℂ := (a12 * b0 + a13 * b1 + a14 * b2 + a15 * b3)
  let g0_31 : ℂ := (a12 * b4 + a13 * b5 + a14 * b6 + a15 * b7)
  let g0_32 : ℂ := (a12 * b8 + a13 * b9 + a14 * b10 + a15 * b11)
  let g0_33 : ℂ := (a12 * b12 + a13 * b13 + a14 * b14 + a15 * b15)
  let g1_00 : ℂ := (a0 * b0 + a1 * b1 + a4 * b4 + a5 * b5)
  let g1_01 : ℂ := (a0 * b2 + a1 * b3 + a4 * b6 + a5 * b7)
  let g1_02 : ℂ := (a0 * b8 + a1 * b9 + a4 * b12 + a5 * b13)
  let g1_03 : ℂ := (a0 * b10 + a1 * b11 + a4 * b14 + a5 * b15)
  let g1_10 : ℂ := (a2 * b0 + a3 * b1 + a6 * b4 + a7 * b5)
  let g1_11 : ℂ := (a2 * b2 + a3 * b3 + a6 * b6 + a7 * b7)
  let g1_12 : ℂ := (a2 * b8 + a3 * b9 + a6 * b12 + a7 * b13)
  let g1_13 : ℂ := (a2 * b10 + a3 * b11 + a6 * b14 + a7 * b15)
  let g1_20 : ℂ := (a8 * b0 + a9 * b1 + a12 * b4 + a13 * b5)
  let g1_21 : ℂ := (a8 * b2 + a9 * b3 + a12 * b6 + a13 * b7)
  let g1_22 : ℂ := (a8 * b8 + a9 * b9 + a12 * b12 + a13 * b13)
  let g1_23 : ℂ := (a8 * b10 + a9 * b11 + a12 * b14 + a13 * b15)
  let g1_30 : ℂ := (a10 * b0 + a11 * b1 + a14 * b4 + a15 * b5)
  let g1_31 : ℂ := (a10 * b2 + a11 * b3 + a14 * b6 + a15 * b7)
  let g1_32 : ℂ := (a10 * b8 + a11 * b9 + a14 * b12 + a15 * b13)
  let g1_33 : ℂ := (a10 * b10 + a11 * b11 + a14 * b14 + a15 * b15)
  let g2_00 : ℂ := (a0 * b0 + a2 * b2 + a4 * b4 + a6 * b6)
  let g2_01 : ℂ := (a0 * b1 + a2 * b3 + a4 * b5 + a6 * b7)
  let g2_02 : ℂ := (a0 * b8 + a2 * b10 + a4 * b12 + a6 * b14)
  let g2_03 : ℂ := (a0 * b9 + a2 * b11 + a4 * b13 + a6 * b15)
  let g2_10 : ℂ := (a1 * b0 + a3 * b2 + a5 * b4 + a7 * b6)
  let g2_11 : ℂ := (a1 * b1 + a3 * b3 + a5 * b5 + a7 * b7)
  let g2_12 : ℂ := (a1 * b8 + a3 * b10 + a5 * b12 + a7 * b14)
  let g2_13 : ℂ := (a1 * b9 + a3 * b11 + a5 * b13 + a7 * b15)
  let g2_20 : ℂ := (a8 * b0 + a10 * b2 + a12 * b4 + a14 * b6)
  let g2_21 : ℂ := (a8 * b1 + a10 * b3 + a12 * b5 + a14 * b7)
  let g2_22 : ℂ := (a8 * b8 + a10 * b10 + a12 * b12 + a14 * b14)
  let g2_23 : ℂ := (a8 * b9 + a10 * b11 + a12 * b13 + a14 * b15)
  let g2_30 : ℂ := (a9 * b0 + a11 * b2 + a13 * b4 + a15 * b6)
  let g2_31 : ℂ := (a9 * b1 + a11 * b3 + a13 * b5 + a15 * b7)
  let g2_32 : ℂ := (a9 * b8 + a11 * b10 + a13 * b12 + a15 * b14)
  let g2_33 : ℂ := (a9 * b9 + a11 * b11 + a13 * b13 + a15 * b15)
  have hid : (2 * ((a0 * a15) + -(a1 * a14) + -(a2 * a13) + (a3 * a12) + -(a4 * a11) + (a5 * a10) + (a6 * a9) + -(a7 * a8))) * (2 * ((b0 * b15) + -(b1 * b14) + -(b2 * b13) + (b3 * b12) + -(b4 * b11) + (b5 * b10) + (b6 * b9) + -(b7 * b8))) =
      2 * (g0_00 + g0_11 + g0_22 + g0_33) ^ 2 - 2 * (((g0_00 + g0_11) * (g0_00 + g0_11) + (g0_02 + g0_13) * (g0_20 + g0_31) + (g0_20 + g0_31) * (g0_02 + g0_13) + (g0_22 + g0_33) * (g0_22 + g0_33)) + ((g0_00 + g0_22) * (g0_00 + g0_22) + (g0_01 + g0_23) * (g0_10 + g0_32) + (g0_10 + g0_32) * (g0_01 + g0_23) + (g0_11 + g0_33) * (g0_11 + g0_33)) + ((g1_00 + g1_22) * (g1_00 + g1_22) + (g1_01 + g1_23) * (g1_10 + g1_32) + (g1_10 + g1_32) * (g1_01 + g1_23) + (g1_11 + g1_33) * (g1_11 + g1_33)) + ((g2_00 + g2_22) * (g2_00 + g2_22) + (g2_01 + g2_23) * (g2_10 + g2_32) + (g2_10 + g2_32) * (g2_01 + g2_23) + (g2_11 + g2_33) * (g2_11 + g2_33))) +
        2 * ((g0_00 * g0_00 + g0_01 * g0_10 + g0_02 * g0_20 + g0_03 * g0_30 + g0_10 * g0_01 + g0_11 * g0_11 + g0_12 * g0_21 + g0_13 * g0_31 + g0_20 * g0_02 + g0_21 * g0_12 + g0_22 * g0_22 + g0_23 * g0_32 + g0_30 * g0_03 + g0_31 * g0_13 + g0_32 * g0_23 + g0_33 * g0_33) + (g1_00 * g1_00 + g1_01 * g1_10 + g1_02 * g1_20 + g1_03 * g1_30 + g1_10 * g1_01 + g1_11 * g1_11 + g1_12 * g1_21 + g1_13 * g1_31 + g1_20 * g1_02 + g1_21 * g1_12 + g1_22 * g1_22 + g1_23 * g1_32 + g1_30 * g1_03 + g1_31 * g1_13 + g1_32 * g1_23 + g1_33 * g1_33) + (g2_00 * g2_00 + g2_01 * g2_10 + g2_02 * g2_20 + g2_03 * g2_30 + g2_10 * g2_01 + g2_11 * g2_11 + g2_12 * g2_21 + g2_13 * g2_31 + g2_20 * g2_02 + g2_21 * g2_12 + g2_22 * g2_22 + g2_23 * g2_32 + g2_30 * g2_03 + g2_31 * g2_13 + g2_32 * g2_23 + g2_33 * g2_33)) := by
    dsimp only [g0_00, g0_01, g0_02, g0_03, g0_10, g0_11, g0_12, g0_13, g0_20, g0_21, g0_22, g0_23, g0_30, g0_31, g0_32, g0_33,
      g1_00, g1_01, g1_02, g1_03, g1_10, g1_11, g1_12, g1_13, g1_20, g1_21, g1_22, g1_23, g1_30, g1_31, g1_32, g1_33,
      g2_00, g2_01, g2_02, g2_03, g2_10, g2_11, g2_12, g2_13, g2_20, g2_21, g2_22, g2_23, g2_30, g2_31, g2_32, g2_33]
    ring
  have hg0_00 : g0_00 = (1 / 4 : ℂ) := h_0_0_0
  have hg0_01 : g0_01 = (0 : ℂ) := h_0_0_1
  have hg0_02 : g0_02 = (0 : ℂ) := h_0_0_2
  have hg0_03 : g0_03 = (0 : ℂ) := h_0_0_3
  have hg0_10 : g0_10 = (0 : ℂ) := h_0_1_0
  have hg0_11 : g0_11 = (1 / 4 : ℂ) := h_0_1_1
  have hg0_12 : g0_12 = (0 : ℂ) := h_0_1_2
  have hg0_13 : g0_13 = (0 : ℂ) := h_0_1_3
  have hg0_20 : g0_20 = (0 : ℂ) := h_0_2_0
  have hg0_21 : g0_21 = (0 : ℂ) := h_0_2_1
  have hg0_22 : g0_22 = (1 / 4 : ℂ) := h_0_2_2
  have hg0_23 : g0_23 = (0 : ℂ) := h_0_2_3
  have hg0_30 : g0_30 = (0 : ℂ) := h_0_3_0
  have hg0_31 : g0_31 = (0 : ℂ) := h_0_3_1
  have hg0_32 : g0_32 = (0 : ℂ) := h_0_3_2
  have hg0_33 : g0_33 = (1 / 4 : ℂ) := h_0_3_3
  have hg1_00 : g1_00 = (1 / 4 : ℂ) := h_1_0_0
  have hg1_01 : g1_01 = (0 : ℂ) := h_1_0_1
  have hg1_02 : g1_02 = (0 : ℂ) := h_1_0_2
  have hg1_03 : g1_03 = (0 : ℂ) := h_1_0_3
  have hg1_10 : g1_10 = (0 : ℂ) := h_1_1_0
  have hg1_11 : g1_11 = (1 / 4 : ℂ) := h_1_1_1
  have hg1_12 : g1_12 = (0 : ℂ) := h_1_1_2
  have hg1_13 : g1_13 = (0 : ℂ) := h_1_1_3
  have hg1_20 : g1_20 = (0 : ℂ) := h_1_2_0
  have hg1_21 : g1_21 = (0 : ℂ) := h_1_2_1
  have hg1_22 : g1_22 = (1 / 4 : ℂ) := h_1_2_2
  have hg1_23 : g1_23 = (0 : ℂ) := h_1_2_3
  have hg1_30 : g1_30 = (0 : ℂ) := h_1_3_0
  have hg1_31 : g1_31 = (0 : ℂ) := h_1_3_1
  have hg1_32 : g1_32 = (0 : ℂ) := h_1_3_2
  have hg1_33 : g1_33 = (1 / 4 : ℂ) := h_1_3_3
  have hg2_00 : g2_00 = (1 / 4 : ℂ) := h_2_0_0
  have hg2_01 : g2_01 = (0 : ℂ) := h_2_0_1
  have hg2_02 : g2_02 = (0 : ℂ) := h_2_0_2
  have hg2_03 : g2_03 = (0 : ℂ) := h_2_0_3
  have hg2_10 : g2_10 = (0 : ℂ) := h_2_1_0
  have hg2_11 : g2_11 = (1 / 4 : ℂ) := h_2_1_1
  have hg2_12 : g2_12 = (0 : ℂ) := h_2_1_2
  have hg2_13 : g2_13 = (0 : ℂ) := h_2_1_3
  have hg2_20 : g2_20 = (0 : ℂ) := h_2_2_0
  have hg2_21 : g2_21 = (0 : ℂ) := h_2_2_1
  have hg2_22 : g2_22 = (1 / 4 : ℂ) := h_2_2_2
  have hg2_23 : g2_23 = (0 : ℂ) := h_2_2_3
  have hg2_30 : g2_30 = (0 : ℂ) := h_2_3_0
  have hg2_31 : g2_31 = (0 : ℂ) := h_2_3_1
  have hg2_32 : g2_32 = (0 : ℂ) := h_2_3_2
  have hg2_33 : g2_33 = (1 / 4 : ℂ) := h_2_3_3
  rw [hid, hg0_00, hg0_01, hg0_02, hg0_03, hg0_10, hg0_11, hg0_12, hg0_13, hg0_20, hg0_21, hg0_22, hg0_23, hg0_30, hg0_31, hg0_32, hg0_33, hg1_00, hg1_01, hg1_02, hg1_03, hg1_10, hg1_11, hg1_12, hg1_13, hg1_20, hg1_21, hg1_22, hg1_23, hg1_30, hg1_31, hg1_32, hg1_33, hg2_00, hg2_01, hg2_02, hg2_03, hg2_10, hg2_11, hg2_12, hg2_13, hg2_20, hg2_21, hg2_22, hg2_23, hg2_30, hg2_31, hg2_32, hg2_33]
  norm_num

def cfg2 (b0 b1 : Fin 2) : Config 2 2 :=
  fun k => if k.1 = 0 then b0 else b1

def cfg4 (b0 b1 b2 b3 : Fin 2) : Config 4 2 :=
  fun k => if k.1 = 0 then b0 else if k.1 = 1 then b1 else if k.1 = 2 then b2 else b3

lemma sum_config2 (f : Config (4 - 2) 2 → ℂ) :
    (∑ z : Config (4 - 2) 2, f z) =
      f (cfg2 0 0) + f (cfg2 0 1) + f (cfg2 1 0) + f (cfg2 1 1) := by
  let e : (Fin 2 × Fin 2) ≃ Config (4 - 2) 2 :=
    { toFun := fun p => cfg2 p.1 p.2
      invFun := fun z => (z 0, z 1)
      left_inv := fun ⟨a, b⟩ => by simp [cfg2]
      right_inv := fun z => by funext k; fin_cases k <;> rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, e, Equiv.coe_fn_mk]
  ring

lemma perm0_combine (u0 u1 z0 z1 : Fin 2) :
    permuteConfig (Equiv.refl (Fin 4))
      (combineFirst (n := 4) (d := 2) 2 (by decide) (cfg2 u0 u1) (cfg2 z0 z1)) =
      cfg4 u0 u1 z0 z1 := by
  funext k; fin_cases k <;> rfl

def perm1 : Equiv.Perm (Fin 4) :=
  { toFun := fun k => if k.1 = 0 then 0 else if k.1 = 1 then 2 else if k.1 = 2 then 1 else 3
    invFun := fun k => if k.1 = 0 then 0 else if k.1 = 1 then 2 else if k.1 = 2 then 1 else 3
    left_inv := fun k => by fin_cases k <;> rfl
    right_inv := fun k => by fin_cases k <;> rfl }

def perm2 : Equiv.Perm (Fin 4) :=
  { toFun := fun k => if k.1 = 0 then 0 else if k.1 = 1 then 2 else if k.1 = 2 then 3 else 1
    invFun := fun k => if k.1 = 0 then 0 else if k.1 = 1 then 3 else if k.1 = 2 then 1 else 2
    left_inv := fun k => by fin_cases k <;> rfl
    right_inv := fun k => by fin_cases k <;> rfl }

lemma perm1_combine (u0 u1 z0 z1 : Fin 2) :
    permuteConfig perm1
      (combineFirst (n := 4) (d := 2) 2 (by decide) (cfg2 u0 u1) (cfg2 z0 z1)) =
      cfg4 u0 z0 u1 z1 := by
  funext k; fin_cases k <;> rfl

lemma perm2_combine (u0 u1 z0 z1 : Fin 2) :
    permuteConfig perm2
      (combineFirst (n := 4) (d := 2) 2 (by decide) (cfg2 u0 u1) (cfg2 z0 z1)) =
      cfg4 u0 z0 z1 u1 := by
  funext k; fin_cases k <;> rfl

lemma cfg2_eq_iff (a0 a1 b0 b1 : Fin 2) : cfg2 a0 a1 = cfg2 b0 b1 ↔ (a0 = b0 ∧ a1 = b1) := by
  constructor
  · intro h; exact ⟨congrArg (fun f => f 0) h, congrArg (fun f => f 1) h⟩
  · rintro ⟨rfl, rfl⟩; rfl

lemma mm_diag (u0 u1 : Fin 2) : maximallyMixed 2 2 (cfg2 u0 u1) (cfg2 u0 u1) = (1 / 4 : ℂ) := by
  simp [maximallyMixed]

lemma mm_off {u0 u1 v0 v1 : Fin 2} (h : ¬(u0 = v0 ∧ u1 = v1)) :
    maximallyMixed 2 2 (cfg2 u0 u1) (cfg2 v0 v1) = 0 := by
  have hc : cfg2 u0 u1 ≠ cfg2 v0 v1 := mt (cfg2_eq_iff u0 u1 v0 v1).1 h
  simp [maximallyMixed, hc]

lemma extract_red0_diag (ψ : StateVector 4 2)
    (h : HasMaximallyMixedFirstReduction (n := 4) (d := 2) 2 (by decide) (permuteState (Equiv.refl (Fin 4)) ψ))
    (u0 u1 : Fin 2) :
    ψ (cfg4 u0 u1 0 0) * star (ψ (cfg4 u0 u1 0 0)) +
      ψ (cfg4 u0 u1 0 1) * star (ψ (cfg4 u0 u1 0 1)) +
      ψ (cfg4 u0 u1 1 0) * star (ψ (cfg4 u0 u1 1 0)) +
      ψ (cfg4 u0 u1 1 1) * star (ψ (cfg4 u0 u1 1 1)) = (1 / 4 : ℂ) := by
  have heq := congrArg (fun M => M (cfg2 u0 u1) (cfg2 u0 u1)) h
  rw [reducedDensityFirst, sum_config2] at heq
  simp only [permuteState_apply, perm0_combine] at heq
  exact heq.trans (mm_diag u0 u1)

lemma extract_red0_off (ψ : StateVector 4 2)
    (h : HasMaximallyMixedFirstReduction (n := 4) (d := 2) 2 (by decide) (permuteState (Equiv.refl (Fin 4)) ψ))
    (u0 u1 v0 v1 : Fin 2) (hne : ¬(u0 = v0 ∧ u1 = v1)) :
    ψ (cfg4 u0 u1 0 0) * star (ψ (cfg4 v0 v1 0 0)) +
      ψ (cfg4 u0 u1 0 1) * star (ψ (cfg4 v0 v1 0 1)) +
      ψ (cfg4 u0 u1 1 0) * star (ψ (cfg4 v0 v1 1 0)) +
      ψ (cfg4 u0 u1 1 1) * star (ψ (cfg4 v0 v1 1 1)) = 0 := by
  have heq := congrArg (fun M => M (cfg2 u0 u1) (cfg2 v0 v1)) h
  rw [reducedDensityFirst, sum_config2] at heq
  simp only [permuteState_apply, perm0_combine] at heq
  exact heq.trans (mm_off hne)

lemma extract_red1_diag (ψ : StateVector 4 2)
    (h : HasMaximallyMixedFirstReduction (n := 4) (d := 2) 2 (by decide) (permuteState perm1 ψ))
    (u0 u1 : Fin 2) :
    ψ (cfg4 u0 0 u1 0) * star (ψ (cfg4 u0 0 u1 0)) +
      ψ (cfg4 u0 0 u1 1) * star (ψ (cfg4 u0 0 u1 1)) +
      ψ (cfg4 u0 1 u1 0) * star (ψ (cfg4 u0 1 u1 0)) +
      ψ (cfg4 u0 1 u1 1) * star (ψ (cfg4 u0 1 u1 1)) = (1 / 4 : ℂ) := by
  have heq := congrArg (fun M => M (cfg2 u0 u1) (cfg2 u0 u1)) h
  rw [reducedDensityFirst, sum_config2] at heq
  simp only [permuteState_apply, perm1_combine] at heq
  exact heq.trans (mm_diag u0 u1)

lemma extract_red1_off (ψ : StateVector 4 2)
    (h : HasMaximallyMixedFirstReduction (n := 4) (d := 2) 2 (by decide) (permuteState perm1 ψ))
    (u0 u1 v0 v1 : Fin 2) (hne : ¬(u0 = v0 ∧ u1 = v1)) :
    ψ (cfg4 u0 0 u1 0) * star (ψ (cfg4 v0 0 v1 0)) +
      ψ (cfg4 u0 0 u1 1) * star (ψ (cfg4 v0 0 v1 1)) +
      ψ (cfg4 u0 1 u1 0) * star (ψ (cfg4 v0 1 v1 0)) +
      ψ (cfg4 u0 1 u1 1) * star (ψ (cfg4 v0 1 v1 1)) = 0 := by
  have heq := congrArg (fun M => M (cfg2 u0 u1) (cfg2 v0 v1)) h
  rw [reducedDensityFirst, sum_config2] at heq
  simp only [permuteState_apply, perm1_combine] at heq
  exact heq.trans (mm_off hne)

lemma extract_red2_diag (ψ : StateVector 4 2)
    (h : HasMaximallyMixedFirstReduction (n := 4) (d := 2) 2 (by decide) (permuteState perm2 ψ))
    (u0 u1 : Fin 2) :
    ψ (cfg4 u0 0 0 u1) * star (ψ (cfg4 u0 0 0 u1)) +
      ψ (cfg4 u0 0 1 u1) * star (ψ (cfg4 u0 0 1 u1)) +
      ψ (cfg4 u0 1 0 u1) * star (ψ (cfg4 u0 1 0 u1)) +
      ψ (cfg4 u0 1 1 u1) * star (ψ (cfg4 u0 1 1 u1)) = (1 / 4 : ℂ) := by
  have heq := congrArg (fun M => M (cfg2 u0 u1) (cfg2 u0 u1)) h
  rw [reducedDensityFirst, sum_config2] at heq
  simp only [permuteState_apply, perm2_combine] at heq
  exact heq.trans (mm_diag u0 u1)

lemma extract_red2_off (ψ : StateVector 4 2)
    (h : HasMaximallyMixedFirstReduction (n := 4) (d := 2) 2 (by decide) (permuteState perm2 ψ))
    (u0 u1 v0 v1 : Fin 2) (hne : ¬(u0 = v0 ∧ u1 = v1)) :
    ψ (cfg4 u0 0 0 u1) * star (ψ (cfg4 v0 0 0 v1)) +
      ψ (cfg4 u0 0 1 u1) * star (ψ (cfg4 v0 0 1 v1)) +
      ψ (cfg4 u0 1 0 u1) * star (ψ (cfg4 v0 1 0 v1)) +
      ψ (cfg4 u0 1 1 u1) * star (ψ (cfg4 v0 1 1 v1)) = 0 := by
  have heq := congrArg (fun M => M (cfg2 u0 u1) (cfg2 v0 v1)) h
  rw [reducedDensityFirst, sum_config2] at heq
  simp only [permuteState_apply, perm2_combine] at heq
  exact heq.trans (mm_off hne)

theorem ame_4_2_not_exists : ¬ ExistsAME 4 2 := by
  rintro ⟨ψ, hAME⟩
  have hr0 := hAME.2 (Equiv.refl (Fin 4))
  have hr1 := hAME.2 perm1
  have hr2 := hAME.2 perm2
  have hprod := rains_complex_shadow_eval (ψ (cfg4 0 0 0 0)) (ψ (cfg4 0 0 0 1)) (ψ (cfg4 0 0 1 0)) (ψ (cfg4 0 0 1 1)) (ψ (cfg4 0 1 0 0)) (ψ (cfg4 0 1 0 1)) (ψ (cfg4 0 1 1 0)) (ψ (cfg4 0 1 1 1)) (ψ (cfg4 1 0 0 0)) (ψ (cfg4 1 0 0 1)) (ψ (cfg4 1 0 1 0)) (ψ (cfg4 1 0 1 1)) (ψ (cfg4 1 1 0 0)) (ψ (cfg4 1 1 0 1)) (ψ (cfg4 1 1 1 0)) (ψ (cfg4 1 1 1 1)) (star (ψ (cfg4 0 0 0 0))) (star (ψ (cfg4 0 0 0 1))) (star (ψ (cfg4 0 0 1 0))) (star (ψ (cfg4 0 0 1 1))) (star (ψ (cfg4 0 1 0 0))) (star (ψ (cfg4 0 1 0 1))) (star (ψ (cfg4 0 1 1 0))) (star (ψ (cfg4 0 1 1 1))) (star (ψ (cfg4 1 0 0 0))) (star (ψ (cfg4 1 0 0 1))) (star (ψ (cfg4 1 0 1 0))) (star (ψ (cfg4 1 0 1 1))) (star (ψ (cfg4 1 1 0 0))) (star (ψ (cfg4 1 1 0 1))) (star (ψ (cfg4 1 1 1 0))) (star (ψ (cfg4 1 1 1 1))) (extract_red0_diag ψ hr0 0 0) (extract_red0_off ψ hr0 0 0 0 1 (by decide)) (extract_red0_off ψ hr0 0 0 1 0 (by decide)) (extract_red0_off ψ hr0 0 0 1 1 (by decide)) (extract_red0_off ψ hr0 0 1 0 0 (by decide)) (extract_red0_diag ψ hr0 0 1) (extract_red0_off ψ hr0 0 1 1 0 (by decide)) (extract_red0_off ψ hr0 0 1 1 1 (by decide)) (extract_red0_off ψ hr0 1 0 0 0 (by decide)) (extract_red0_off ψ hr0 1 0 0 1 (by decide)) (extract_red0_diag ψ hr0 1 0) (extract_red0_off ψ hr0 1 0 1 1 (by decide)) (extract_red0_off ψ hr0 1 1 0 0 (by decide)) (extract_red0_off ψ hr0 1 1 0 1 (by decide)) (extract_red0_off ψ hr0 1 1 1 0 (by decide)) (extract_red0_diag ψ hr0 1 1) (extract_red1_diag ψ hr1 0 0) (extract_red1_off ψ hr1 0 0 0 1 (by decide)) (extract_red1_off ψ hr1 0 0 1 0 (by decide)) (extract_red1_off ψ hr1 0 0 1 1 (by decide)) (extract_red1_off ψ hr1 0 1 0 0 (by decide)) (extract_red1_diag ψ hr1 0 1) (extract_red1_off ψ hr1 0 1 1 0 (by decide)) (extract_red1_off ψ hr1 0 1 1 1 (by decide)) (extract_red1_off ψ hr1 1 0 0 0 (by decide)) (extract_red1_off ψ hr1 1 0 0 1 (by decide)) (extract_red1_diag ψ hr1 1 0) (extract_red1_off ψ hr1 1 0 1 1 (by decide)) (extract_red1_off ψ hr1 1 1 0 0 (by decide)) (extract_red1_off ψ hr1 1 1 0 1 (by decide)) (extract_red1_off ψ hr1 1 1 1 0 (by decide)) (extract_red1_diag ψ hr1 1 1) (extract_red2_diag ψ hr2 0 0) (extract_red2_off ψ hr2 0 0 0 1 (by decide)) (extract_red2_off ψ hr2 0 0 1 0 (by decide)) (extract_red2_off ψ hr2 0 0 1 1 (by decide)) (extract_red2_off ψ hr2 0 1 0 0 (by decide)) (extract_red2_diag ψ hr2 0 1) (extract_red2_off ψ hr2 0 1 1 0 (by decide)) (extract_red2_off ψ hr2 0 1 1 1 (by decide)) (extract_red2_off ψ hr2 1 0 0 0 (by decide)) (extract_red2_off ψ hr2 1 0 0 1 (by decide)) (extract_red2_diag ψ hr2 1 0) (extract_red2_off ψ hr2 1 0 1 1 (by decide)) (extract_red2_off ψ hr2 1 1 0 0 (by decide)) (extract_red2_off ψ hr2 1 1 0 1 (by decide)) (extract_red2_off ψ hr2 1 1 1 0 (by decide)) (extract_red2_diag ψ hr2 1 1)
  let Z : ℂ := 2 * (
    (ψ (cfg4 0 0 0 0) * ψ (cfg4 1 1 1 1)) +
    -(ψ (cfg4 0 0 0 1) * ψ (cfg4 1 1 1 0)) +
    -(ψ (cfg4 0 0 1 0) * ψ (cfg4 1 1 0 1)) +
    (ψ (cfg4 0 0 1 1) * ψ (cfg4 1 1 0 0)) +
    -(ψ (cfg4 0 1 0 0) * ψ (cfg4 1 0 1 1)) +
    (ψ (cfg4 0 1 0 1) * ψ (cfg4 1 0 1 0)) +
    (ψ (cfg4 0 1 1 0) * ψ (cfg4 1 0 0 1)) +
    -(ψ (cfg4 0 1 1 1) * ψ (cfg4 1 0 0 0)))
  have hstarZ : star Z = 2 * (
    (star (ψ (cfg4 0 0 0 0)) * star (ψ (cfg4 1 1 1 1))) +
    -(star (ψ (cfg4 0 0 0 1)) * star (ψ (cfg4 1 1 1 0))) +
    -(star (ψ (cfg4 0 0 1 0)) * star (ψ (cfg4 1 1 0 1))) +
    (star (ψ (cfg4 0 0 1 1)) * star (ψ (cfg4 1 1 0 0))) +
    -(star (ψ (cfg4 0 1 0 0)) * star (ψ (cfg4 1 0 1 1))) +
    (star (ψ (cfg4 0 1 0 1)) * star (ψ (cfg4 1 0 1 0))) +
    (star (ψ (cfg4 0 1 1 0)) * star (ψ (cfg4 1 0 0 1))) +
    -(star (ψ (cfg4 0 1 1 1)) * star (ψ (cfg4 1 0 0 0)))) := by
    change star (2 * (
    (ψ (cfg4 0 0 0 0) * ψ (cfg4 1 1 1 1)) +
    -(ψ (cfg4 0 0 0 1) * ψ (cfg4 1 1 1 0)) +
    -(ψ (cfg4 0 0 1 0) * ψ (cfg4 1 1 0 1)) +
    (ψ (cfg4 0 0 1 1) * ψ (cfg4 1 1 0 0)) +
    -(ψ (cfg4 0 1 0 0) * ψ (cfg4 1 0 1 1)) +
    (ψ (cfg4 0 1 0 1) * ψ (cfg4 1 0 1 0)) +
    (ψ (cfg4 0 1 1 0) * ψ (cfg4 1 0 0 1)) +
    -(ψ (cfg4 0 1 1 1) * ψ (cfg4 1 0 0 0)))) = _
    simp only [star_mul, star_add, star_neg, star_ofNat]
    ring
  have hZ : Z * star Z = (-(1 / 2) : ℂ) := by
    rw [hstarZ]
    exact hprod
  have hre0 : 0 ≤ (Z * star Z).re := by
    have : Z * star Z = (Complex.normSq Z : ℂ) := Complex.mul_conj Z
    rw [this, Complex.ofReal_re]
    exact Complex.normSq_nonneg Z
  have hre_neg : (Z * star Z).re = -(1 / 2 : ℝ) := by
    rw [hZ]
    norm_num
  linarith

end OpenQuantumProblem35
end
