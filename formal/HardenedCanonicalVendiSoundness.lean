import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Fin

/-!
SPDX-License-Identifier: MIT
# Hardened Canonical Vendi-2 Soundness & Quality-Gated CreativeDC Dominance

Package: `KONU-4-ONCU-ARGE-VITRIN` (`KOMUTAN-DALGA-20261203-08-keremp309`)
Closes item 6 of `DEADEND-K4-NAIVE-VENDI-AST-ALPHA-DEADCODE-JACOBI-SPECGAMING-20261202`
("lean_lines=15 trivial wrappers") with universal algebraic, order-theoretic, and
kernel-invariance theorems over `ℕ`, `ℝ`, and arbitrary types `α, β`.

## What This File Proves (Universal Theorems, Zero `sorry`, Zero `decide` Enumeration)
1. `vendi_vs2_lower_bound`: Universally for all `n ≥ 1` and `0 < F ≤ n²`, `1 ≤ n² / F`.
2. `vendi_vs2_upper_bound`: Universally for all `n ≥ 1` and `n ≤ F`, `n² / F ≤ n`.
3. `vendi_vs2_clone_collapse`: Universally for all `n ≥ 1`, `n² / n² = 1`.
4. `vendi_vs2_orthogonal_max`: Universally for all `n ≥ 1`, `n² / n = n`.
5. `vendi_vs2_antitone_in_frobenius`: Universally for all `n : ℕ` and `0 < F₁ ≤ F₂`,
   `n² / F₂ ≤ n² / F₁` (order-2 Vendi Score is antitone in squared Frobenius norm).
6. `canonical_kernel_entry_invariant`, `canonical_equiv_matrix_invariant`, and
   `canonical_equiv_kernel_invariant`: For ANY canonicalizer `canon : α → β` and ANY
   similarity kernel `κ : β → β → ℝ`:
   - Kernel entries and full Frobenius sums are invariant under `canon`-equivalence.
   - If all `n ≥ 1` candidates collapse to a single canonical equivalence class
     (`∀ i j, canon (xs i) = canon (xs j)`) and `κ` is unit-diagonal (`∀ b, κ b b = 1`),
     then `∑ i, ∑ j, (κ (canon (xs i)) (canon (xs j)))² = n²` and `VS₂ = 1`.
7. `quality_floor_dominance`: For the quality-gated CreativeDC objective
   `gatedObjective q_min α q v := if q < q_min then 0 else q * (1 + α * (v - 1))`,
   whenever `0 < q_min`, `0 ≤ α`, `1 ≤ v_good`, and `q_junk < q_min ≤ q_good`,
   the passing candidate strictly dominates the sub-floor junk candidate regardless of
   how large `v_junk` is (eliminating diversity-only spec-gaming).
8. `centered_residual_vs2_gt_three`: Universally for all `n : ℕ` and `0 < F`,
   `3 * F < n² → 3 < n² / F`.

## What This File Does NOT Prove
- Does NOT formalize the spectral theorem for real symmetric positive semi-definite
  matrices or prove `∑ λᵢ² = ‖K‖_F²` from linear-algebraic eigendecompositions; it
  operates on the exact algebraic order-2 Vendi formula `VS₂ = n² / F` where `F = ‖K‖_F²`.
- Does NOT formalize a concrete Python AST parser, α-renaming pass, or dead-code
  elimination compiler pass; `canon : α → β` is an abstract canonicalizer, so soundness
  of any specific implementation depends on it faithfully collapsing equivalent ASTs.
- Does NOT formalize Vendi Scores of order `q ≠ 2` (e.g., `q = 1` Shannon entropy)
  or IEEE-754 floating-point rounding / Jacobi eigensolver convergence error.
- Does NOT certify empirical benchmark numbers (e.g., that a particular dataset achieves
  `3 * F < n²` or `q_junk < q_min ≤ q_good`); it proves the universal implications
  whenever those preconditions hold.
-/

namespace HardenedCanonicalVendiSoundness

open scoped BigOperators

/-- Universal lower bound for order-2 Vendi Score: `1 ≤ n² / F` whenever `0 < F ≤ n²`. -/
theorem vendi_vs2_lower_bound (n : ℕ) (F : ℝ)
    (_hn : 1 ≤ n) (hF : 0 < F) (hF_le : F ≤ (n : ℝ) ^ 2) :
    (1 : ℝ) ≤ (n : ℝ) ^ 2 / F :=
  (one_le_div hF).mpr hF_le

/-- Universal upper bound for order-2 Vendi Score: `n² / F ≤ n` whenever `1 ≤ n` and `n ≤ F`. -/
theorem vendi_vs2_upper_bound (n : ℕ) (F : ℝ)
    (hn : 1 ≤ n) (hF_ge : (n : ℝ) ≤ F) :
    (n : ℝ) ^ 2 / F ≤ (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hF_pos : 0 < F := lt_of_lt_of_le hn_pos hF_ge
  rw [div_le_iff₀ hF_pos, sq]
  exact mul_le_mul_of_nonneg_left hF_ge (le_of_lt hn_pos)

/-- Clone collapse exactness: when `F = n²` (`n ≥ 1`), `VS₂ = n² / n² = 1`. -/
theorem vendi_vs2_clone_collapse (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 / ((n : ℝ) ^ 2) = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  exact div_self (pow_ne_zero 2 hn_ne)

/-- Orthogonal maximum exactness: when `F = n` (`n ≥ 1`), `VS₂ = n² / n = n`. -/
theorem vendi_vs2_orthogonal_max (n : ℕ) (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 / (n : ℝ) = (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn))
  rw [sq, mul_div_cancel_right₀ (n : ℝ) hn_ne]

/-- Monotonicity (antitonicity): larger squared Frobenius norm `F` implies smaller `VS₂ = n² / F`. -/
theorem vendi_vs2_antitone_in_frobenius (n : ℕ) (F₁ F₂ : ℝ)
    (hF₁ : 0 < F₁) (hle : F₁ ≤ F₂) :
    (n : ℝ) ^ 2 / F₂ ≤ (n : ℝ) ^ 2 / F₁ :=
  div_le_div_of_nonneg_left (sq_nonneg (n : ℝ)) hF₁ hle

/-- Pairwise kernel invariance under any canonicalizer `canon : α → β`. -/
theorem canonical_kernel_entry_invariant {α β : Type*}
    (canon : α → β) (κ : β → β → ℝ)
    (x₁ x₂ y₁ y₂ : α)
    (hx : canon x₁ = canon x₂) (hy : canon y₁ = canon y₂) :
    κ (canon x₁) (canon y₁) = κ (canon x₂) (canon y₂) := by
  rw [hx, hy]

/-- Full kernel matrix and squared Frobenius norm invariance under pointwise `canon`-equivalence. -/
theorem canonical_equiv_matrix_invariant {α β : Type*} {n : ℕ}
    (canon : α → β) (κ : β → β → ℝ)
    (xs ys : Fin n → α)
    (hequiv : ∀ i : Fin n, canon (xs i) = canon (ys i)) :
    (∀ i j : Fin n, κ (canon (xs i)) (canon (xs j)) = κ (canon (ys i)) (canon (ys j))) ∧
    (∑ i : Fin n, ∑ j : Fin n, (κ (canon (xs i)) (canon (xs j))) ^ 2) =
      (∑ i : Fin n, ∑ j : Fin n, (κ (canon (ys i)) (canon (ys j))) ^ 2) := by
  constructor
  · intro i j
    exact canonical_kernel_entry_invariant canon κ (xs i) (ys i) (xs j) (ys j) (hequiv i) (hequiv j)
  · refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hequiv i, hequiv j]

/--
Canonical equivalence kernel invariance and single-class collapse:
For any canonicalizer `canon : α → β` and unit-diagonal similarity kernel `κ : β → β → ℝ`,
if all `n ≥ 1` candidates map to the same canonical class (`∀ i j, canon (xs i) = canon (xs j)`)
and `∀ b, κ b b = 1`, then the squared Frobenius norm equals `n²` and `VS₂ = 1`.
-/
theorem canonical_equiv_kernel_invariant {α β : Type*} (n : ℕ) (hn : 1 ≤ n)
    (canon : α → β) (κ : β → β → ℝ) (xs : Fin n → α)
    (hsingle : ∀ i j : Fin n, canon (xs i) = canon (xs j))
    (hdiag : ∀ b : β, κ b b = 1) :
    (∑ i : Fin n, ∑ j : Fin n, (κ (canon (xs i)) (canon (xs j))) ^ 2) = (n : ℝ) ^ 2 ∧
    (n : ℝ) ^ 2 / (∑ i : Fin n, ∑ j : Fin n, (κ (canon (xs i)) (canon (xs j))) ^ 2) = 1 := by
  have hF : (∑ i : Fin n, ∑ j : Fin n, (κ (canon (xs i)) (canon (xs j))) ^ 2) = (n : ℝ) ^ 2 := by
    have hterm : ∀ i j : Fin n, (κ (canon (xs i)) (canon (xs j))) ^ 2 = (1 : ℝ) := by
      intro i j
      rw [hsingle i j, hdiag (canon (xs j)), one_pow]
    simp_rw [hterm]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
  exact ⟨hF, by rw [hF]; exact vendi_vs2_clone_collapse n hn⟩

/-- Quality-gated CreativeDC objective function. -/
noncomputable def gatedObjective (q_min α q v : ℝ) : ℝ :=
  if q < q_min then 0 else q * (1 + α * (v - 1))

/--
Quality-floor dominance theorem:
Whenever `0 < q_min`, `0 ≤ α`, `1 ≤ v_good`, and `q_junk < q_min ≤ q_good`,
the quality-gated objective strictly prefers the passing candidate over the junk
candidate regardless of how large `v_junk` is.
-/
theorem quality_floor_dominance (q_min α q_junk v_junk q_good v_good : ℝ)
    (hq_min_pos : 0 < q_min)
    (hα : 0 ≤ α)
    (hv_good : 1 ≤ v_good)
    (hq_junk : q_junk < q_min)
    (hq_good : q_min ≤ q_good) :
    gatedObjective q_min α q_junk v_junk < gatedObjective q_min α q_good v_good := by
  have hjunk : gatedObjective q_min α q_junk v_junk = 0 := by
    simp [gatedObjective, hq_junk]
  have hgood : gatedObjective q_min α q_good v_good = q_good * (1 + α * (v_good - 1)) := by
    simp [gatedObjective, not_lt.mpr hq_good]
  rw [hjunk, hgood]
  have hq_good_pos : 0 < q_good := lt_of_lt_of_le hq_min_pos hq_good
  have hbonus_nonneg : 0 ≤ α * (v_good - 1) := mul_nonneg hα (sub_nonneg.mpr hv_good)
  have hfactor_pos : 0 < 1 + α * (v_good - 1) := add_pos_of_pos_of_nonneg zero_lt_one hbonus_nonneg
  exact mul_pos hq_good_pos hfactor_pos

/-- Centered residual threshold: `3 * F < n²` with `0 < F` implies `3 < n² / F`. -/
theorem centered_residual_vs2_gt_three (n : ℕ) (F : ℝ)
    (hF : 0 < F) (hlt : 3 * F < (n : ℝ) ^ 2) :
    (3 : ℝ) < (n : ℝ) ^ 2 / F :=
  (lt_div_iff₀ hF).mpr hlt

end HardenedCanonicalVendiSoundness

#print axioms HardenedCanonicalVendiSoundness.vendi_vs2_lower_bound
#print axioms HardenedCanonicalVendiSoundness.vendi_vs2_upper_bound
#print axioms HardenedCanonicalVendiSoundness.vendi_vs2_clone_collapse
#print axioms HardenedCanonicalVendiSoundness.vendi_vs2_orthogonal_max
#print axioms HardenedCanonicalVendiSoundness.vendi_vs2_antitone_in_frobenius
#print axioms HardenedCanonicalVendiSoundness.canonical_kernel_entry_invariant
#print axioms HardenedCanonicalVendiSoundness.canonical_equiv_matrix_invariant
#print axioms HardenedCanonicalVendiSoundness.canonical_equiv_kernel_invariant
#print axioms HardenedCanonicalVendiSoundness.quality_floor_dominance
#print axioms HardenedCanonicalVendiSoundness.centered_residual_vs2_gt_three
