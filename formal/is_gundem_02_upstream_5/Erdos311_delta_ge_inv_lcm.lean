-- SPDX-License-Identifier: MIT
/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Erdős Problem 311

*References:*
- [erdosproblems.com/311](https://www.erdosproblems.com/311)
- [ErGr80] P. Erdős and R. L. Graham, *Old and new problems and results in combinatorial number
  theory*. Monographies de L'Enseignement Mathématique (1980), p. 40.
-/

@[expose] public section

namespace Erdos311

open Finset Filter Topology

/--
`delta N` is the minimal non-zero value of `|1 - ∑ n ∈ A, (1 : ℝ) / n|` as `A`
ranges over all subsets of `Icc 1 N`. The empty set gives the value `1`, so the set
below is nonempty for every `N`.
-/
noncomputable def delta (N : ℕ) : ℝ :=
  sInf {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Icc 1 N, x = |1 - ∑ n ∈ A, (1 : ℝ) / n|}

/--
The trivial lower bound: every non-zero value of `1 - ∑ n ∈ A, (1 : ℝ) / n` is a non-zero rational
with denominator dividing `(Icc 1 N).lcm id`, so `1 / ((Icc 1 N).lcm id) ≤ delta N`.
-/
@[category textbook, AMS 11]
theorem delta_ge_inv_lcm (N : ℕ) : 1 / (((Icc 1 N).lcm id : ℕ) : ℝ) ≤ delta N := by
  set L : ℕ := (Icc 1 N).lcm id
  have hL0 : L ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    intro n hn
    simp only [mem_Icc, id_eq] at hn ⊢
    omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hL0)
  unfold delta
  apply le_csInf
  · exact ⟨1, one_ne_zero, ∅, empty_subset _, by simp⟩
  · rintro x ⟨hx0, A, hA, rfl⟩
    set k : ℤ := (L : ℤ) - ∑ n ∈ A, ((L / n : ℕ) : ℤ) with hk_def
    have hsum : (L : ℝ) * (1 - ∑ n ∈ A, (1 : ℝ) / n) = (k : ℝ) := by
      rw [hk_def, mul_sub, mul_one, Finset.mul_sum]
      push_cast
      congr 1
      apply Finset.sum_congr rfl
      intro n hn
      have hn_mem : n ∈ Icc 1 N := hA hn
      have hn0 : (n : ℝ) ≠ 0 := by
        have := (mem_Icc.mp hn_mem).1
        exact Nat.cast_ne_zero.mpr (by omega)
      have hdvd : n ∣ L := (Finset.dvd_lcm hn_mem : id n ∣ (Icc 1 N).lcm id)
      have hmul : ((L / n : ℕ) : ℝ) * (n : ℝ) = (L : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdvd
      rw [mul_one_div, div_eq_iff hn0]
      exact hmul.symm
    have habs : (L : ℝ) * |1 - ∑ n ∈ A, (1 : ℝ) / n| = |(k : ℝ)| := by
      rw [← abs_of_pos hL_pos, ← abs_mul, hsum]
    have hk0 : k ≠ 0 := by
      intro hk
      rw [hk, Int.cast_zero, abs_zero] at habs
      exact mul_ne_zero hL_pos.ne' hx0 habs
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rcases le_total 0 k with hk_nonneg | hk_nonpos
      · rw [abs_of_nonneg (by exact_mod_cast hk_nonneg)]
        exact_mod_cast (by omega : (1 : ℤ) ≤ k)
      · rw [abs_of_nonpos (by exact_mod_cast hk_nonpos)]
        exact_mod_cast (by omega : (1 : ℤ) ≤ -k)
    rw [div_le_iff₀ hL_pos, mul_comm]
    linarith

/-- For `N = 1` the only non-zero value is `|1 - 0| = 1` (from `A = ∅`),
so `delta 1 = 1`. -/
@[category test, AMS 11]
theorem delta_one : delta 1 = 1 := by
  have hset : {x : ℝ | x ≠ 0 ∧ ∃ A ⊆ Icc (1 : ℕ) 1, x = |1 - ∑ n ∈ A, (1 : ℝ) / n|} = {1} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, A, hA, rfl⟩
      rw [Icc_self, subset_singleton_iff] at hA
      rcases hA with rfl | rfl
      · simp
      · simp at hx
    · rintro rfl
      exact ⟨one_ne_zero, ∅, empty_subset _, by simp⟩
  unfold delta
  rw [hset, csInf_singleton]

end Erdos311

#print axioms Erdos311.delta_ge_inv_lcm
