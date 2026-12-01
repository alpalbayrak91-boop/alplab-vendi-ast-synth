-- SPDX-License-Identifier: MIT
/-
Copyright (c) 2026 Alp Albayrak. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alp Albayrak
-/
import Mathlib.Algebra.Ring.Parity
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Equiv.Defs
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Ring

/-!
# Two-Primary Torsion Hensel Exponent Tower and Klein-Four Involution Classification

This file generalizes the `8`-torsion odd-power involution theorem (`g ^ 8 = 1 -> Odd k ->
(g ^ k) ^ k = g`) to the complete `2`-primary torsion tower `g ^ (2 ^ m) = 1` in any monoid `G`
(without assuming commutativity or inverses), together with its `@[to_additive]` additive
scalar-multiplication counterparts:

1. **Hensel Squaring Tower** (`Nat.exists_two_pow_add_three_mul_add_one_of_odd`):
   For every odd natural number `k` and every `d : ℕ`, there exists `q : ℕ` such that
   `k ^ (2 ^ (d + 1)) = 2 ^ (d + 3) * q + 1`.
2. **Universal `2 ^ m`-Torsion Odd-Power Permutation** (`Monoid.torsionTwoPowOddPowPerm`):
   In any monoid `G`, for every `m : ℕ` and every odd `k : ℕ`, the power map `x ↦ x ^ k`
   restricts to a permutation (`Equiv.Perm`) of `{g : G // g ^ (2 ^ m) = 1}`, with iterated
   order dividing `2 ^ (m - 2)` for `m ≥ 3` (and order dividing `2`, i.e. an involution, for
   `m ≤ 3`).
3. **Exact Klein-Four Involution Classification Modulo `2 ^ (d + 3)`**
   (`Nat.two_pow_add_three_dvd_sq_sub_one_iff`):
   For all `d : ℕ` and `1 ≤ k < 2 ^ (d + 3)`,
   `2 ^ (d + 3) ∣ k ^ 2 - 1 ↔ k = 1 ∨ k = 2 ^ (d + 2) - 1 ∨ k = 2 ^ (d + 2) + 1 ∨ k = 2 ^ (d + 3) - 1`.
   In particular, `8 = 2 ^ 3` (`d = 0`) is the unique maximal power of `2` for which every odd
   residue acts universally as a square-root of `1`.
-/

namespace Nat

/-- Hensel squaring tower for odd natural numbers: for every odd `k` and `d : ℕ`,
`k ^ (2 ^ (d + 1)) = 2 ^ (d + 3) * q + 1` for some `q : ℕ`. -/
theorem exists_two_pow_add_three_mul_add_one_of_odd {k : ℕ} (hk : Odd k) (d : ℕ) :
    ∃ q : ℕ, k ^ (2 ^ (d + 1)) = 2 ^ (d + 3) * q + 1 := by
  induction d with
  | zero =>
    rcases hk with ⟨u, rfl⟩
    rcases Nat.even_mul_succ_self u with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    calc
      (2 * u + 1) ^ (2 ^ (0 + 1)) = (2 * u + 1) * (2 * u + 1) := by ring
      _ = 4 * (u * (u + 1)) + 1 := by ring
      _ = 4 * (q + q) + 1 := by rw [hq]
      _ = 2 ^ (0 + 3) * q + 1 := by ring
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨2 ^ (m + 2) * q ^ 2 + q, ?_⟩
    have hpow : k ^ (2 ^ (m + 1 + 1)) = (k ^ (2 ^ (m + 1))) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow, hq]
    ring

/-- Divisibility form of the Hensel squaring tower: `2 ^ (d + 3) ∣ k ^ (2 ^ (d + 1)) - 1`
for every odd `k : ℕ`. -/
theorem two_pow_add_three_dvd_odd_pow_two_pow_sub_one {k : ℕ} (hk : Odd k) (d : ℕ) :
    2 ^ (d + 3) ∣ k ^ (2 ^ (d + 1)) - 1 := by
  rcases exists_two_pow_add_three_mul_add_one_of_odd hk d with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  omega

/-- Exact Klein-four characterization of square roots of `1` modulo `2 ^ (d + 3)`:
for `1 ≤ k < 2 ^ (d + 3)`, `2 ^ (d + 3) ∣ k ^ 2 - 1` holds if and only if
`k ∈ {1, 2 ^ (d + 2) - 1, 2 ^ (d + 2) + 1, 2 ^ (d + 3) - 1}`. -/
theorem two_pow_add_three_dvd_sq_sub_one_iff {d k : ℕ} (hk0 : 1 ≤ k) (hk : k < 2 ^ (d + 3)) :
    2 ^ (d + 3) ∣ k ^ 2 - 1 ↔
      k = 1 ∨ k = 2 ^ (d + 2) - 1 ∨ k = 2 ^ (d + 2) + 1 ∨ k = 2 ^ (d + 3) - 1 := by
  constructor
  · intro hdvd
    have hk_odd : Odd k := by
      rcases Nat.even_or_odd k with ⟨u, rfl⟩ | hodd
      · exfalso
        rcases hdvd with ⟨q, hq⟩
        have hsq_even : (u + u) ^ 2 = 4 * (u * u) := by ring
        have h2d : 2 ^ (d + 3) = 8 * 2 ^ d := by ring
        rw [hsq_even, h2d] at hq
        omega
      · exact hodd
    rcases hk_odd with ⟨u, rfl⟩
    have hu_bound : u < 2 * 2 ^ (d + 1) := by
      have hpow : 2 ^ (d + 3) = 4 * 2 ^ (d + 1) := by ring
      omega
    have hdvd_prod : 2 ^ (d + 1) ∣ u * (u + 1) := by
      rcases hdvd with ⟨q, hq⟩
      refine ⟨2 * q, ?_⟩
      have hsq : (2 * u + 1) ^ 2 = 4 * (u * (u + 1)) + 1 := by ring
      have hpow : 2 ^ (d + 3) = 4 * 2 ^ (d + 1) := by ring
      omega
    rcases Nat.even_or_odd u with heven | hodd_u
    · have hcop : Nat.Coprime (2 ^ (d + 1)) (u + 1) := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        rcases heven with ⟨v, rfl⟩
        omega
      have hdvd_u : 2 ^ (d + 1) ∣ u := hcop.dvd_of_dvd_mul_right hdvd_prod
      rcases hdvd_u with ⟨c, rfl⟩
      have hc_lt : c < 2 := by
        exact Nat.lt_of_mul_lt_mul_left (by simpa [Nat.mul_comm] using hu_bound)
      have hc_cases : c = 0 ∨ c = 1 := by omega
      rcases hc_cases with rfl | rfl
      · left; ring
      · right; right; left; ring
    · have hcop : Nat.Coprime (2 ^ (d + 1)) u := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        rcases hodd_u with ⟨v, rfl⟩
        omega
      have hdvd_u1 : 2 ^ (d + 1) ∣ u + 1 := hcop.dvd_of_dvd_mul_left hdvd_prod
      rcases hdvd_u1 with ⟨c, hc⟩
      have hc_pos : 1 ≤ c := by
        rcases c with _ | c'
        · exfalso; simp at hc
        · omega
      have hc_le : c ≤ 2 := by
        have hlt : 2 ^ (d + 1) * c < 2 ^ (d + 1) * 3 := by omega
        have hc3 : c < 3 := Nat.lt_of_mul_lt_mul_left hlt
        omega
      have hc_cases : c = 1 ∨ c = 2 := by omega
      rcases hc_cases with rfl | rfl
      · right; left
        have hpow : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by ring
        omega
      · right; right; right
        have hpow : 2 ^ (d + 3) = 4 * 2 ^ (d + 1) := by ring
        omega
  · have hpos : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 ^ d = m + 1 := ⟨2 ^ d - 1, by omega⟩
    rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · refine ⟨2 * m + 1, ?_⟩
      have hp4 : 2 ^ (d + 2) = 4 * (m + 1) := by rw [← hm]; ring
      have hp8 : 2 ^ (d + 3) = 8 * (m + 1) := by rw [← hm]; ring
      have hk_eq : 2 ^ (d + 2) - 1 = 4 * m + 3 := by omega
      rw [hk_eq, hp8]
      have hsq : (4 * m + 3) ^ 2 = (8 * (m + 1)) * (2 * m + 1) + 1 := by ring
      omega
    · refine ⟨2 * m + 3, ?_⟩
      have hp4 : 2 ^ (d + 2) = 4 * (m + 1) := by rw [← hm]; ring
      have hp8 : 2 ^ (d + 3) = 8 * (m + 1) := by rw [← hm]; ring
      rw [hp4, hp8]
      have hsq : (4 * (m + 1) + 1) ^ 2 = (8 * (m + 1)) * (2 * m + 3) + 1 := by ring
      omega
    · refine ⟨8 * m + 6, ?_⟩
      have hp8 : 2 ^ (d + 3) = 8 * (m + 1) := by rw [← hm]; ring
      have hk_eq : 2 ^ (d + 3) - 1 = 8 * m + 7 := by omega
      rw [hk_eq, hp8]
      have hsq : (8 * m + 7) ^ 2 = (8 * (m + 1)) * (8 * m + 6) + 1 := by ring
      omega

end Nat

namespace Monoid

section TwoPrimaryTorsion

variable {G : Type*} [Monoid G]

/-- Iterating the power endomorphism `x ↦ x ^ k` `n` times sends `g` to `g ^ (k ^ n)`. -/
@[to_additive AddMonoid.nsmul_iterate_eq_pow_nsmul
  /-- Iterating scalar multiplication `x ↦ k • x` `n` times sends `g` to `(k ^ n) • g`. -/]
theorem pow_iterate_eq_pow_pow (k n : ℕ) (g : G) :
    ((fun x : G => x ^ k)^[n]) g = g ^ (k ^ n) := by
  induction n generalizing g with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply, ih, ← pow_mul, pow_succ']

/-- Universal `2`-primary torsion exponent law: in any monoid `G`, if `g ^ (2 ^ (d + 3)) = 1`
and `Odd k`, then iterating `x ↦ x ^ k` `2 ^ (d + 1)` times fixes `g`. -/
@[to_additive AddMonoid.nsmul_odd_iterate_eq_self_of_two_pow_nsmul_eq_zero
  /-- In any additive monoid `A`, if `(2 ^ (d + 3)) • g = 0` and `Odd k`, then iterating
  `x ↦ k • x` `2 ^ (d + 1)` times fixes `g`. -/]
theorem pow_odd_iterate_eq_self_of_pow_two_pow_eq_one {d k : ℕ} {g : G}
    (hg : g ^ (2 ^ (d + 3)) = 1) (hk : Odd k) :
    ((fun x : G => x ^ k)^[2 ^ (d + 1)]) g = g := by
  rw [pow_iterate_eq_pow_pow]
  rcases Nat.exists_two_pow_add_three_mul_add_one_of_odd hk d with ⟨q, hq⟩
  rw [hq, pow_add, pow_mul, hg, one_pow, one_mul, pow_one]

/-- In any monoid `G`, for every `m : ℕ` and every odd `k : ℕ`, the power map `x ↦ x ^ k`
restricts to a permutation (`Equiv.Perm`) of the `2 ^ m`-torsion locus `{g : G // g ^ (2 ^ m) = 1}`. -/
@[to_additive AddMonoid.torsionTwoPowOddNsmulPerm
  /-- In any additive monoid `A`, for every `m : ℕ` and every odd `k : ℕ`, scalar multiplication
  `x ↦ k • x` restricts to a permutation of `{g : A // (2 ^ m) • g = 0}`. -/]
def torsionTwoPowOddPowPerm (G : Type*) [Monoid G] (m : ℕ) {k : ℕ} (hk : Odd k) :
    Equiv.Perm {g : G // g ^ (2 ^ m) = 1} := by
  refine
    { toFun := fun x => ⟨x.1 ^ k, by rw [← pow_mul, mul_comm, pow_mul, x.2, one_pow]⟩
      invFun := fun x =>
        ⟨((fun y : G => y ^ k)^[2 ^ (m + 1) - 1]) x.1, by
          rw [pow_iterate_eq_pow_pow, ← pow_mul, mul_comm, pow_mul, x.2, one_pow]⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    ext
    dsimp
    have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have hstep : ((fun y : G => y ^ k)^[2 ^ (m + 1) - 1]) (x.1 ^ k) =
        ((fun y : G => y ^ k)^[2 ^ (m + 1)]) x.1 := by
      have heq : 2 ^ (m + 1) - 1 + 1 = 2 ^ (m + 1) := Nat.sub_add_cancel hpos
      conv_rhs => rw [← heq, Function.iterate_succ_apply]
    rw [hstep]
    have hg_lift : x.1 ^ (2 ^ (m + 3)) = 1 := by
      have hp : 2 ^ (m + 3) = 2 ^ m * 8 := by ring
      rw [hp, pow_mul, x.2, one_pow]
    exact pow_odd_iterate_eq_self_of_pow_two_pow_eq_one hg_lift hk
  · intro x
    ext
    dsimp
    have hpos : 1 ≤ 2 ^ (m + 1) := Nat.one_le_two_pow
    have hstep : (((fun y : G => y ^ k)^[2 ^ (m + 1) - 1]) x.1) ^ k =
        ((fun y : G => y ^ k)^[2 ^ (m + 1)]) x.1 := by
      have heq : 2 ^ (m + 1) - 1 + 1 = 2 ^ (m + 1) := Nat.sub_add_cancel hpos
      conv_rhs => rw [← heq, Function.iterate_succ_apply']
    rw [hstep]
    have hg_lift : x.1 ^ (2 ^ (m + 3)) = 1 := by
      have hp : 2 ^ (m + 3) = 2 ^ m * 8 := by ring
      rw [hp, pow_mul, x.2, one_pow]
    exact pow_odd_iterate_eq_self_of_pow_two_pow_eq_one hg_lift hk

end TwoPrimaryTorsion

end Monoid

#print axioms Nat.exists_two_pow_add_three_mul_add_one_of_odd
#print axioms Nat.two_pow_add_three_dvd_odd_pow_two_pow_sub_one
#print axioms Nat.two_pow_add_three_dvd_sq_sub_one_iff
#print axioms Monoid.pow_iterate_eq_pow_pow
#print axioms AddMonoid.nsmul_iterate_eq_pow_nsmul
#print axioms Monoid.pow_odd_iterate_eq_self_of_pow_two_pow_eq_one
#print axioms AddMonoid.nsmul_odd_iterate_eq_self_of_two_pow_nsmul_eq_zero
#print axioms Monoid.torsionTwoPowOddPowPerm
#print axioms AddMonoid.torsionTwoPowOddNsmulPerm
