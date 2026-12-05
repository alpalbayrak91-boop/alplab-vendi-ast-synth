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
# Erdős Problem 954

*References:*
- [erdosproblems.com/954](https://www.erdosproblems.com/954)
- [Er77c] Erdős, P., *Problems and results on combinatorial number theory. III*. Number theory
  day (Proc. Conf., Rockefeller Univ., New York, 1976), Lecture Notes in Math. 626, Springer
  (1977), 43-72. [PDF](https://www.renyi.hu/~p_erdos/1977-27.pdf)
-/

@[expose] public section

namespace Erdos954

/-- `pairCount a m n` is the number of pairs `(i, j)` with `0 ≤ i ≤ j ≤ m`, `1 ≤ j` and
`a i + a j ≤ n`. -/
def pairCount (a : ℕ → ℕ) (m n : ℕ) : ℕ :=
  ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ a p.1 + a p.2 ≤ n).card

/-- Stage `k` of the construction of Rosen's sequence: `rosenAux k i = a_i` for `i ≤ k + 1`.

Stage `0` holds `a_0 = 0` and `a_1 = 1` (the value `1` at the unused indices `i ≥ 2` is a
placeholder). Stage `k + 1` appends `a_{k+2}`, the least `n` such that the number of pairs
`(i, j)` with `0 ≤ i ≤ j ≤ k + 1`, `1 ≤ j` and `a_i + a_j ≤ n` is less than `n`. This count is
below `(k + 2) ^ 2`, so the set is nonempty and `sInf` is a genuine minimum. -/
noncomputable def rosenAux : ℕ → ℕ → ℕ
  | 0 => fun i => if i = 0 then 0 else 1
  | k + 1 => fun i =>
      if i = k + 2 then sInf {n : ℕ | pairCount (rosenAux k) (k + 1) n < n} else rosenAux k i

/-- Rosen's sequence `a_0 = 0`, `a_1 = 1`, and `a_{k+1}` is the least `n` with fewer than `n`
pairs `(i, j)` satisfying `0 ≤ i ≤ j ≤ k`, `1 ≤ j`, and `a_i + a_j ≤ n`. -/
noncomputable def rosen (k : ℕ) : ℕ := rosenAux k k

/-- The number of solutions of `a_i + a_j ≤ x` with `0 ≤ i ≤ j` and `1 ≤ j`, over the whole
sequence `rosen`. -/
noncomputable def solutionCount (x : ℕ) : ℕ := pairCount rosen x x

@[category test, AMS 11]
theorem rosen_zero : rosen 0 = 0 := by
  decide

@[category test, AMS 11]
theorem rosen_one : rosen 1 = 1 := by
  decide

@[category API, AMS 11]
lemma rosenAux_succ_of_le {m i : ℕ} (hi : i ≤ m + 1) :
    rosenAux (m + 1) i = rosenAux m i := by
  have hne : i ≠ m + 2 := by omega
  simp [rosenAux, hne]

@[category API, AMS 11]
lemma rosenAux_eq_of_le {k m i : ℕ} (hi : i ≤ k + 1) (hkm : k ≤ m) :
    rosenAux m i = rosenAux k i := by
  induction m with
  | zero =>
    have hk0 : k = 0 := by omega
    subst hk0
    rfl
  | succ m ih =>
    rcases eq_or_lt_of_le hkm with rfl | hlt
    · rfl
    · rw [rosenAux_succ_of_le (by omega), ih (by omega)]

@[category API, AMS 11]
lemma rosenAux_eq_rosen {k i : ℕ} (hi : i ≤ k + 1) :
    rosenAux k i = rosen i := by
  unfold rosen
  rcases eq_or_lt_of_le hi with rfl | hlt
  · exact (rosenAux_succ_of_le (le_refl (k + 1))).symm
  · exact rosenAux_eq_of_le (by omega) (by omega)

@[category API, AMS 11]
lemma pairCount_congr {a b : ℕ → ℕ} {m n : ℕ} (h : ∀ i ≤ m, a i = b i) :
    pairCount a m n = pairCount b m n := by
  unfold pairCount
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨hp1, hp2⟩, hle, h1, hsum⟩
    refine ⟨⟨hp1, hp2⟩, hle, h1, ?_⟩
    rwa [← h p.1 (by omega), ← h p.2 (by omega)]
  · rintro ⟨⟨hp1, hp2⟩, hle, h1, hsum⟩
    refine ⟨⟨hp1, hp2⟩, hle, h1, ?_⟩
    rwa [h p.1 (by omega), h p.2 (by omega)]

@[category API, AMS 11]
lemma rosen_add_two (k : ℕ) :
    rosen (k + 2) = sInf {n : ℕ | pairCount rosen (k + 1) n < n} := by
  have h1 : rosen (k + 2) = rosenAux (k + 1) (k + 2) := by
    unfold rosen
    exact rosenAux_succ_of_le (le_refl (k + 2))
  have h2 : rosenAux (k + 1) (k + 2) =
      sInf {n : ℕ | pairCount (rosenAux k) (k + 1) n < n} := by
    simp [rosenAux]
  rw [h1, h2]
  congr 1
  ext n
  show pairCount (rosenAux k) (k + 1) n < n ↔ pairCount rosen (k + 1) n < n
  rw [pairCount_congr (fun i hi => rosenAux_eq_rosen hi)]

@[category API, AMS 11]
lemma pairCount_le_mul (a : ℕ → ℕ) (m n : ℕ) :
    pairCount a m n ≤ (m + 1) * (m + 1) := by
  unfold pairCount
  calc
    ((Finset.range (m + 1) ×ˢ Finset.range (m + 1)).filter _).card
      ≤ (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).card := Finset.card_filter_le _ _
    _ = (m + 1) * (m + 1) := by simp [Finset.card_product]

@[category API, AMS 11]
lemma rosen_add_two_spec (k : ℕ) :
    pairCount rosen (k + 1) (rosen (k + 2)) < rosen (k + 2) := by
  have hne : ({n : ℕ | pairCount rosen (k + 1) n < n}).Nonempty := by
    refine ⟨(k + 1 + 1) * (k + 1 + 1) + 1, ?_⟩
    exact Nat.lt_succ_of_le (pairCount_le_mul rosen (k + 1) ((k + 1 + 1) * (k + 1 + 1) + 1))
  have hmem := Nat.sInf_mem hne
  rwa [← rosen_add_two k] at hmem

@[category API, AMS 11]
lemma le_pairCount_of_lt_rosen_add_two {k n : ℕ} (hn : n < rosen (k + 2)) :
    n ≤ pairCount rosen (k + 1) n := by
  apply Nat.not_lt.mp
  intro hlt
  have hmem : n ∈ {x : ℕ | pairCount rosen (k + 1) x < x} := hlt
  have hle : rosen (k + 2) ≤ n := by
    rw [rosen_add_two k]
    exact Nat.sInf_le hmem
  omega

@[category API, AMS 11]
lemma pairCount_mono {a : ℕ → ℕ} {m₁ m₂ n₁ n₂ : ℕ} (hm : m₁ ≤ m₂) (hn : n₁ ≤ n₂) :
    pairCount a m₁ n₁ ≤ pairCount a m₂ n₂ := by
  unfold pairCount
  apply Finset.card_le_card
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
  rcases hp with ⟨⟨hp1, hp2⟩, hle, h1, hsum⟩
  exact ⟨⟨by omega, by omega⟩, hle, h1, by omega⟩

@[category API, AMS 11]
lemma one_le_pairCount_one : 1 ≤ pairCount rosen 1 1 := by
  unfold pairCount
  change 0 < _
  refine Finset.card_pos.mpr ⟨(0, 1), ?_⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, rosen_zero, rosen_one]
  omega

@[category API, AMS 11]
lemma pairCount_succ_step (k : ℕ) :
    pairCount rosen (k + 1) (rosen (k + 2) - 1) + 1 ≤
      pairCount rosen (k + 2) (rosen (k + 2)) := by
  unfold pairCount
  set F₁ := (Finset.range (k + 2) ×ˢ Finset.range (k + 2)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ rosen (k + 2) - 1
  set F₂ := (Finset.range (k + 3) ×ˢ Finset.range (k + 3)).filter
    fun p : ℕ × ℕ => p.1 ≤ p.2 ∧ 1 ≤ p.2 ∧ rosen p.1 + rosen p.2 ≤ rosen (k + 2)
  have hnotMem : (0, k + 2) ∉ F₁ := by
    simp only [F₁, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  have hsub : insert (0, k + 2) F₁ ⊆ F₂ := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp₁
    · simp only [F₂, Finset.mem_filter, Finset.mem_product, Finset.mem_range, rosen_zero]
      omega
    · simp only [F₁, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp₁
      simp only [F₂, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      rcases hp₁ with ⟨⟨hp1, hp2⟩, hle, h1, hsum⟩
      exact ⟨⟨by omega, by omega⟩, hle, h1, by omega⟩
  calc
    F₁.card + 1 = (insert (0, k + 2) F₁).card := (Finset.card_insert_of_notMem hnotMem).symm
    _ ≤ F₂.card := Finset.card_le_card hsub

@[category API, AMS 11]
lemma rosen_invariant (m : ℕ) :
    (∀ n ≤ rosen (m + 1), n ≤ pairCount rosen (m + 1) n) ∧ rosen m < rosen (m + 1) := by
  induction m with
  | zero =>
    refine ⟨?_, ?_⟩
    · intro n hn
      rw [rosen_one] at hn
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exact Nat.zero_le _
      · have hn1 : n = 1 := by omega
        subst hn1
        exact one_le_pairCount_one
    · rw [rosen_zero, rosen_one]
      omega
  | succ m ih =>
    rcases ih with ⟨ih_le, _⟩
    have hlt : rosen (m + 1) < rosen (m + 2) := by
      by_contra hge
      have h1 : rosen (m + 2) ≤ rosen (m + 1) := by omega
      have h2 : rosen (m + 2) ≤ pairCount rosen (m + 1) (rosen (m + 2)) := ih_le _ h1
      have h3 : pairCount rosen (m + 1) (rosen (m + 2)) < rosen (m + 2) := rosen_add_two_spec m
      omega
    refine ⟨?_, hlt⟩
    intro n hn
    change n ≤ rosen (m + 2) at hn
    show n ≤ pairCount rosen (m + 2) n
    rcases lt_or_eq_of_le hn with hn_lt | rfl
    · exact (le_pairCount_of_lt_rosen_add_two hn_lt).trans
        (pairCount_mono (by omega) (le_refl n))
    · have hpos : 1 ≤ rosen (m + 2) := by omega
      have hprev : rosen (m + 2) - 1 ≤ pairCount rosen (m + 1) (rosen (m + 2) - 1) :=
        le_pairCount_of_lt_rosen_add_two (by omega)
      have hstep := pairCount_succ_step m
      omega

@[category API, AMS 11]
lemma id_le_rosen (k : ℕ) : k ≤ rosen k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have hlt : rosen k < rosen (k + 1) := (rosen_invariant k).2
    omega

/--
The number of solutions to `a_i + a_j ≤ x` is always at least `x` by construction
[Er77c, p. 71].
-/
@[category textbook, AMS 11]
theorem erdos_954.variants.lower : ∀ x : ℕ, x ≤ solutionCount x := by
  intro x
  cases x with
  | zero => exact Nat.zero_le _
  | succ m =>
    unfold solutionCount
    exact (rosen_invariant m).1 (m + 1) (id_le_rosen (m + 1))

end Erdos954

#print axioms Erdos954.erdos_954.variants.lower
