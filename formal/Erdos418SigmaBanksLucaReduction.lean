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

public import FormalConjecturesForMathlib.NumberTheory.Untouchable
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos418

open Finset

/-- Aliquot sum `s(n) = sum_{d in properDivisors n} d`. -/
def aliquotSum (n : ℕ) : ℕ :=
  ∑ d ∈ n.properDivisors, d

/-- Every natural number outside `aliquotSum '' univ` is `Nat.IsUntouchable`. -/
theorem isUntouchable_iff_forall_aliquotSum_ne (m : ℕ) :
    m.IsUntouchable ↔ ∀ n : ℕ, aliquotSum n ≠ m := by
  simp [Nat.IsUntouchable, aliquotSum]

/-- Banks-Luca (2005) main-branch divisor-sum inequality: for every `n > 48` divisible by `48`,
the nine proper divisors `n/2, n/3, n/4, n/6, n/8, n/12, n/16, n/24, n/48` are pairwise distinct
and sum to `19 * n / 12`, proving `19 * n <= 12 * aliquotSum n`. -/
theorem banks_luca_aliquot_ge_of_dvd_fortyeight {n : ℕ} (hdvd : 48 ∣ n) (hgt : 48 < n) :
    19 * n ≤ 12 * aliquotSum n := by
  unfold aliquotSum
  obtain ⟨k, rfl⟩ := hdvd
  have hk : 2 ≤ k := by omega
  let B : Finset ℕ := ({24, 16, 12, 8, 6, 4, 3, 2, 1} : Finset ℕ).image (fun c => c * k)
  have hsub : B ⊆ (48 * k).properDivisors := by
    intro x hx
    simp only [B, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with ⟨c, rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl, rfl⟩ <;>
      rw [Nat.mem_properDivisors]
    · exact ⟨⟨2, by ring⟩, by omega⟩
    · exact ⟨⟨3, by ring⟩, by omega⟩
    · exact ⟨⟨4, by ring⟩, by omega⟩
    · exact ⟨⟨6, by ring⟩, by omega⟩
    · exact ⟨⟨8, by ring⟩, by omega⟩
    · exact ⟨⟨12, by ring⟩, by omega⟩
    · exact ⟨⟨16, by ring⟩, by omega⟩
    · exact ⟨⟨24, by ring⟩, by omega⟩
    · exact ⟨⟨48, by ring⟩, by omega⟩
  have hinj : Function.Injective (fun c : ℕ => c * k) := by
    intro a b hab
    have hk0 : 0 < k := by omega
    exact Nat.eq_of_mul_eq_mul_right hk0 hab
  have hsumB : ∑ d ∈ B, d = 76 * k := by
    dsimp only [B]
    rw [Finset.sum_image (fun a _ b _ h => hinj h)]
    have hconst : ∑ c ∈ ({24, 16, 12, 8, 6, 4, 3, 2, 1} : Finset ℕ), c * k =
        (∑ c ∈ ({24, 16, 12, 8, 6, 4, 3, 2, 1} : Finset ℕ), c) * k := by
      rw [Finset.sum_mul]
    rw [hconst]
    have h76 : (∑ c ∈ ({24, 16, 12, 8, 6, 4, 3, 2, 1} : Finset ℕ), c) = 76 := by decide
    rw [h76]
  have hle : ∑ d ∈ B, d ≤ ∑ d ∈ (48 * k).properDivisors, d :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  rw [hsumB] at hle
  omega

/-- Consequently, every `n` with `48 | n` and `aliquotSum n < N` satisfies `n <= 48` or
`19 * n < 12 * N` (consuming at most `12/19` of the `N/48` multiples of `48`, leaving net
density margin `7 / (19 * 48)` once `48`-nondivisible preimages are bounded by Wirsing/sieve). -/
theorem banks_luca_main_branch_upper {n N : ℕ} (hdvd : 48 ∣ n)
    (hsum : aliquotSum n < N) : n ≤ 48 ∨ 19 * n < 12 * N := by
  by_cases hle : n ≤ 48
  · exact Or.inl hle
  · right
    have hbound := banks_luca_aliquot_ge_of_dvd_fortyeight hdvd (by omega)
    omega

open scoped Classical in
/-- Finite pigeonhole bridge on multiples of `48`: if `S` is a finite superset of all `n` whose
`aliquotSum n` is a multiple of `48` in `[0, N)`, then at least
`#{m < N : 48 | m} - #S` elements of `[0, N)` are `Nat.IsUntouchable`. -/
theorem untouchable_card_ge_multiples_fortyeight_sub (N : ℕ) (S : Finset ℕ)
    (hcover : ∀ n : ℕ, aliquotSum n < N → 48 ∣ aliquotSum n → n ∈ S) :
    ((Finset.range N).filter (fun m => 48 ∣ m)).card - S.card ≤
      ((Finset.range N).filter Nat.IsUntouchable).card := by
  let M48 := (Finset.range N).filter (fun m => 48 ∣ m)
  let img := S.image aliquotSum
  have hcov_union : M48 ⊆ (M48 \ img) ∪ img := by
    intro m hm
    by_cases himg : m ∈ img
    · exact Finset.mem_union_right _ himg
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hm, himg⟩)
  have hcard1 : M48.card ≤ (M48 \ img).card + img.card :=
    (Finset.card_le_card hcov_union).trans (Finset.card_union_le _ _)
  have hcard2 : img.card ≤ S.card := Finset.card_image_le
  have hsub_unt : M48 \ img ⊆ (Finset.range N).filter Nat.IsUntouchable := by
    intro m hm
    rw [Finset.mem_sdiff] at hm
    rcases hm with ⟨hm48, hnotimg⟩
    simp only [M48, Finset.mem_filter, Finset.mem_range] at hm48 ⊢
    refine ⟨hm48.1, ?_⟩
    rw [isUntouchable_iff_forall_aliquotSum_ne]
    intro n hsum
    apply hnotimg
    rw [← hsum]
    exact Finset.mem_image.mpr ⟨n, hcover n (by simpa [hsum] using hm48.1) (by simpa [hsum] using hm48.2), rfl⟩
  have hcard3 : (M48 \ img).card ≤ ((Finset.range N).filter Nat.IsUntouchable).card :=
    Finset.card_le_card hsub_unt
  dsimp only [M48, img] at hcard1 hcard2 hcard3
  omega

end Erdos418
