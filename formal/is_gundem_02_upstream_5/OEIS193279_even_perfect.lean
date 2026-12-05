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
# Number of distinct sums of distinct proper divisors of `n`

The sequence `a(n)` counts the number of distinct sums of non-empty subsets of the proper divisors
of `n`.

*References:*
- [A193279](https://oeis.org/A193279)
-/

@[expose] public section

namespace OeisA193279

/--
Number of distinct sums of distinct proper divisors of `n` (excluding the empty sum `0`).
-/
def a (n : ℕ) : ℕ :=
  (n.properDivisors.powerset.image (fun s : Finset ℕ => ∑ x ∈ s, x)).card - 1

/-- The subset sums of a disjoint union are the sums of a subset sum of each part. -/
@[category API, AMS 11]
private lemma image_sum_powerset_union {s t : Finset ℕ} (h : Disjoint s t) :
    (s ∪ t).powerset.image (fun u => ∑ x ∈ u, x) =
      Finset.image₂ (· + ·) (s.powerset.image fun u => ∑ x ∈ u, x)
        (t.powerset.image fun u => ∑ x ∈ u, x) := by
  ext m
  simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_image₂]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨_, ⟨u ∩ s, Finset.inter_subset_right, rfl⟩, _,
      ⟨u ∩ t, Finset.inter_subset_right, rfl⟩, ?_⟩
    rw [← Finset.sum_union (h.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hu]
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u ∪ v, Finset.union_subset_union hu hv, Finset.sum_union (h.mono hu hv)⟩

@[category API, AMS 11]
private lemma sigma_two_pow_eq_mersenne_succ (k : ℕ) :
    ArithmeticFunction.sigma 1 (2 ^ k) = mersenne (k + 1) := by
  simp_rw [ArithmeticFunction.sigma_one_apply, mersenne, ← one_add_one_eq_two,
    ← geom_sum_mul_add 1 (k + 1)]
  norm_num

@[category API, AMS 11]
private lemma eq_two_pow_mul_odd {n : ℕ} (hpos : 0 < n) :
    ∃ k m : ℕ, n = 2 ^ k * m ∧ ¬Even m := by
  have h := Nat.finiteMultiplicity_iff.2 ⟨Nat.prime_two.ne_one, hpos⟩
  obtain ⟨m, hm⟩ := pow_multiplicity_dvd 2 n
  use multiplicity 2 n, m
  refine ⟨hm, ?_⟩
  rw [even_iff_two_dvd]
  have hg := h.not_pow_dvd_of_multiplicity_lt (Nat.lt_succ_self _)
  contrapose hg
  rcases hg with ⟨k, rfl⟩
  apply Dvd.intro k
  rw [pow_succ, mul_assoc, ← hm]

@[category API, AMS 11]
private lemma eq_two_pow_mul_prime_mersenne_of_even_perfect {n : ℕ}
    (ev : Even n) (perf : Nat.Perfect n) :
    ∃ k : ℕ, Nat.Prime (mersenne (k + 1)) ∧ n = 2 ^ k * mersenne (k + 1) := by
  open ArithmeticFunction in
  open scoped ArithmeticFunction.sigma in
  have hpos := perf.2
  rcases eq_two_pow_mul_odd hpos with ⟨k, m, rfl, hm⟩
  use k
  rw [even_iff_two_dvd] at hm
  rw [Nat.perfect_iff_sum_divisors_eq_two_mul hpos, ← sigma_one_apply,
    isMultiplicative_sigma.map_mul_of_coprime (Nat.prime_two.coprime_pow_of_not_dvd hm).symm,
    sigma_two_pow_eq_mersenne_succ, ← mul_assoc, ← pow_succ'] at perf
  obtain ⟨j, rfl⟩ := ((Odd.coprime_two_right (by simp)).pow_right _).dvd_of_dvd_mul_left
    (Dvd.intro _ perf)
  rw [← mul_assoc, mul_comm _ (mersenne _), mul_assoc] at perf
  have h := mul_left_cancel₀ (by positivity) perf
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self, ← succ_mersenne, add_mul,
    one_mul, add_comm] at h
  have hj := add_left_cancel h
  cases Nat.sum_properDivisors_dvd (by rw [hj]; apply Dvd.intro_left (mersenne (k + 1)) rfl) with
  | inl h_1 =>
    have j1 : j = 1 := Eq.trans hj.symm h_1
    rw [j1, mul_one, Nat.sum_properDivisors_eq_one_iff_prime] at h_1
    simp [h_1, j1]
  | inr h_1 =>
    have jcon := Eq.trans hj.symm h_1
    rw [← one_mul j, ← mul_assoc, mul_one] at jcon
    have jcon2 := mul_right_cancel₀ ?_ jcon
    · exfalso
      match k with
      | 0 =>
        apply hm
        rw [← jcon2, pow_zero, one_mul, one_mul] at ev
        rw [← jcon2, one_mul]
        exact even_iff_two_dvd.mp ev
      | .succ k =>
        apply ne_of_lt _ jcon2
        rw [mersenne, ← Nat.pred_eq_sub_one, Nat.lt_pred_iff, ← pow_one (Nat.succ 1)]
        apply pow_lt_pow_right₀ (Nat.lt_succ_self 1) (Nat.succ_lt_succ k.succ_pos)
    contrapose hm
    simp [hm]

@[category API, AMS 11]
private lemma image_sum_powerset_two_pow_mul (m : ℕ) {c : ℕ} (hc : 0 < c) :
    ((Finset.range m).image (fun i => 2 ^ i * c)).powerset.image (fun u => ∑ x ∈ u, x) =
      (Finset.range (2 ^ m)).image (· * c) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hrange : (Finset.range (m + 1)).image (fun i => 2 ^ i * c) =
        (Finset.range m).image (fun i => 2 ^ i * c) ∪ {2 ^ m * c} := by
      ext x
      simp [Finset.range_add_one]
    have hdisj : Disjoint ((Finset.range m).image (fun i => 2 ^ i * c)) {2 ^ m * c} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_image]
      rintro ⟨i, hi, heq⟩
      rw [Finset.mem_range] at hi
      have hlt : 2 ^ i * c < 2 ^ m * c :=
        Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) hi) hc
      exact hlt.ne heq
    have hsing : ({2 ^ m * c} : Finset ℕ).powerset.image (fun u => ∑ x ∈ u, x) =
        {0, 2 ^ m * c} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_powerset, Finset.subset_singleton_iff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨u, rfl | rfl, rfl⟩ <;> simp
      · rintro (rfl | rfl)
        · exact ⟨∅, Or.inl rfl, by simp⟩
        · exact ⟨{2 ^ m * c}, Or.inr rfl, by simp⟩
    rw [hrange, image_sum_powerset_union hdisj, ih, hsing]
    ext y
    simp only [Finset.mem_image₂, Finset.mem_image, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩, z, rfl | rfl, rfl⟩
      · refine ⟨j, ?_, by simp⟩
        rw [pow_succ]
        omega
      · refine ⟨j + 2 ^ m, ?_, by ring⟩
        rw [pow_succ]
        omega
    · rintro ⟨j, hj, rfl⟩
      rw [pow_succ] at hj
      by_cases hjm : j < 2 ^ m
      · exact ⟨j * c, ⟨j, hjm, rfl⟩, 0, Or.inl rfl, by simp⟩
      · refine ⟨(j - 2 ^ m) * c, ⟨j - 2 ^ m, by omega, rfl⟩, 2 ^ m * c, Or.inr rfl, ?_⟩
        have hle : 2 ^ m ≤ j := by omega
        calc
          (j - 2 ^ m) * c + 2 ^ m * c = (j - 2 ^ m + 2 ^ m) * c := by ring
          _ = j * c := by rw [Nat.sub_add_cancel hle]

/--
If `n` is an even perfect number, then `a(n) = n`.
- _Michael Engling_, Jul 20 2011
-/
@[category textbook, AMS 11]
theorem a_eq_self_of_perfect_of_even (n : ℕ) (hperf : n.Perfect) (heven : Even n) :
    a n = n := by
  obtain ⟨k, hp, hneq⟩ := eq_two_pow_mul_prime_mersenne_of_even_perfect heven hperf
  set p := mersenne (k + 1)
  have hk_ne : k ≠ 0 := by
    rintro rfl
    simp [p, mersenne, Nat.not_prime_one] at hp
  have hp_gt_two : 2 < p := by
    have hk1 : 2 ≤ k + 1 := by omega
    have hm2 : mersenne 2 ≤ p := mersenne_le_mersenne.mpr hk1
    have hm2_eq : mersenne 2 = 3 := by decide
    omega
  set s : Finset ℕ := (Finset.range (k + 1)).image (fun i => 2 ^ i * 1)
  set t : Finset ℕ := (Finset.range k).image (fun i => 2 ^ i * p)
  have hs_sub : s ⊆ n.properDivisors := by
    intro x hx
    simp only [s, Finset.mem_image, Finset.mem_range, mul_one] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [Nat.mem_properDivisors, hneq]
    refine ⟨dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) p, ?_⟩
    have hpow : 2 ^ i ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    calc
      2 ^ i ≤ 2 ^ k * 1 := by simp [hpow]
      _ < 2 ^ k * p := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  have ht_sub : t ⊆ n.properDivisors := by
    intro x hx
    simp only [t, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with ⟨i, hi, rfl⟩
    rw [Nat.mem_properDivisors, hneq]
    refine ⟨mul_dvd_mul_right (Nat.pow_dvd_pow 2 hi.le) p, ?_⟩
    exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide) hi) hp.pos
  have hdisj : Disjoint s t := by
    rw [Finset.disjoint_left]
    intro x hxs hxt
    simp only [s, t, Finset.mem_image, Finset.mem_range, mul_one] at hxs hxt
    rcases hxs with ⟨i, _, rfl⟩
    rcases hxt with ⟨j, _, hxj⟩
    have hdvd : p ∣ 2 ^ i := ⟨2 ^ j, by rw [← hxj, mul_comm]⟩
    have hdvd2 : p ∣ 2 := hp.dvd_of_dvd_pow hdvd
    have hple : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
    omega
  have hsums_eq : n.properDivisors.powerset.image (fun u : Finset ℕ => ∑ x ∈ u, x) =
      Finset.range (n + 1) := by
    apply Finset.Subset.antisymm
    · intro m hm
      simp only [Finset.mem_image, Finset.mem_powerset] at hm
      rcases hm with ⟨u, hu, rfl⟩
      rw [Finset.mem_range]
      have hsum_all : ∑ x ∈ n.properDivisors, x = n :=
        (Nat.perfect_iff_sum_properDivisors hperf.2).mp hperf
      have hle : ∑ x ∈ u, x ≤ ∑ x ∈ n.properDivisors, x := Finset.sum_le_sum_of_subset hu
      omega
    · have hsub_union : (s ∪ t).powerset.image (fun u : Finset ℕ => ∑ x ∈ u, x) ⊆
          n.properDivisors.powerset.image (fun u : Finset ℕ => ∑ x ∈ u, x) :=
        Finset.image_subset_image (Finset.powerset_mono.mpr (Finset.union_subset hs_sub ht_sub))
      refine Finset.Subset.trans ?_ hsub_union
      rw [image_sum_powerset_union hdisj,
        image_sum_powerset_two_pow_mul (k + 1) (by decide),
        image_sum_powerset_two_pow_mul k hp.pos]
      have hid : (Finset.range (2 ^ (k + 1))).image (· * 1) = Finset.range (p + 1) := by
        have hp1 : p + 1 = 2 ^ (k + 1) := succ_mersenne (k + 1)
        ext x
        simp [hp1]
      rw [hid]
      intro m hm
      rw [Finset.mem_range] at hm
      simp only [Finset.mem_image₂, Finset.mem_range, Finset.mem_image]
      by_cases hlt : m < n
      · refine ⟨m % p, ?_, (m / p) * p, ⟨m / p, ?_, rfl⟩, ?_⟩
        · have hmod : m % p < p := Nat.mod_lt m hp.pos
          omega
        · rw [hneq] at hlt
          exact (Nat.div_lt_iff_lt_mul hp.pos).mpr hlt
        · calc
            m % p + m / p * p = m % p + p * (m / p) := by ring
            _ = m := Nat.mod_add_div m p
      · have hmeq : m = n := by omega
        subst hmeq
        refine ⟨p, by omega, (2 ^ k - 1) * p, ⟨2 ^ k - 1, ?_, rfl⟩, ?_⟩
        · have h2k : 0 < 2 ^ k := by positivity
          omega
        · have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          rw [hneq]
          calc
            p + (2 ^ k - 1) * p = (1 + (2 ^ k - 1)) * p := by ring
            _ = 2 ^ k * p := by rw [Nat.add_sub_of_le h2k]
  rw [a, hsums_eq, Finset.card_range, Nat.add_sub_cancel]

end OeisA193279

#print axioms OeisA193279.a_eq_self_of_perfect_of_even
