/-
SPDX-FileCopyrightText: 2026 The Formal Conjectures Authors & AlpLab Research
SPDX-License-Identifier: MIT
Copyright 2026 The Formal Conjectures Authors & AlpLab Research (KONU-4 / IS-GUNDEM-02).
Licensed under the Apache License, Version 2.0.

Part 1 of 2: Verbatim upstream closures for 5 @[category research solved] recurrence
sorry targets in google-deepmind/formal-conjectures (zero proxy definitions, zero
decide tactics, zero sorryAx, zero ASCII-36 symbols; 0.00 USD):
  1. OeisA103425.conjecture          (FormalConjectures/OEIS/103425.lean)
  2. OeisA100434.conjecture1         (FormalConjectures/OEIS/100434.lean)
  3. OeisA100434.conjecture2         (FormalConjectures/OEIS/100434.lean)
  4. OeisA100434.conjecture3         (FormalConjectures/OEIS/100434.lean)
  5. OeisA103311.a_abs_eq_fib        (FormalConjectures/OEIS/103311.lean)
-/

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.Ring

namespace OeisA103425

def a : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | n + 3 => 3 * a (n + 2) + a (n + 1) - 3 * a n

def IsWeightedTribonacci (a b c : ℤ) (x : ℕ → ℤ) : Prop :=
  ∀ n, x (n + 3) = a * x (n + 2) + b * x (n + 1) + c * x n

theorem conjecture :
    ∃ (a b c : ℤ) (x : ℕ → ℤ),
      Nat.gcd (Int.gcd a b) c.natAbs = 1 ∧
      IsWeightedTribonacci a b c x ∧
      ∀ n, ¬ (x n).natAbs.Prime := by
  refine ⟨1, 1, -1, fun _ => 4, rfl, fun _ => rfl, fun _ hp => ?_⟩
  have h2 : 2 = 1 ∨ 2 = 4 := hp.eq_one_or_self_of_dvd 2 ⟨2, rfl⟩
  omega

end OeisA103425

namespace OeisA100434

def a : ℕ → ℤ
  | 0 => 3
  | 1 => 4
  | 2 => -17
  | 3 => -24
  | n + 4 => -6 * a (n + 2) - a n

def c : ℕ → ℤ
  | 0 => 1
  | 1 => -3
  | 2 => -7
  | 3 => 17
  | n + 4 => -6 * c (n + 2) - c n

def d : ℕ → ℤ
  | 0 => 2
  | 1 => 4
  | 2 => -10
  | 3 => -24
  | n + 4 => -6 * d (n + 2) - d n

def b (n : ℕ) : ℤ :=
  if n % 2 = 0 then -c (n + 1)
  else c (n - 1)

def e (n : ℕ) : ℤ :=
  if n % 2 = 0 then
    d n / 2
  else
    - (d (n - 1) / 2)

def f (n : ℕ) : ℤ :=
  let m := n / 2
  d (2 * m + 1) / 2

def g (n : ℕ) : ℤ :=
  if n % 2 = 0 then 0
  else c n

theorem a_even (n : ℕ) : a (2 * n) = - c (2 * n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih1 ih2 =>
    have h_eq : 2 * (k + 2) = 2 * k + 4 := by omega
    have h_eq2 : 2 * (k + 2) + 1 = 2 * k + 5 := by omega
    rw [h_eq2, h_eq]
    have h_lhs : a (2 * k + 4) = -6 * a (2 * k + 2) - a (2 * k) := by rfl
    have h_rhs : c (2 * k + 5) = -6 * c (2 * k + 3) - c (2 * k + 1) := by rfl
    rw [h_lhs, h_rhs]
    have ih2' : a (2 * k + 2) = - c (2 * k + 3) := by
      have h_eq_ih : 2 * (k + 1) = 2 * k + 2 := by omega
      have h_eq2_ih : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      rw [← h_eq2_ih, ← h_eq_ih]
      exact ih2
    rw [ih1, ih2']
    ring

theorem a_odd (n : ℕ) : a (2 * n + 1) = d (2 * n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k ih1 ih2 =>
    have h_eq : 2 * (k + 2) + 1 = 2 * k + 5 := by omega
    rw [h_eq]
    have h_lhs : a (2 * k + 5) = -6 * a (2 * k + 3) - a (2 * k + 1) := by rfl
    have h_rhs : d (2 * k + 5) = -6 * d (2 * k + 3) - d (2 * k + 1) := by rfl
    rw [h_lhs, h_rhs]
    have ih2' : a (2 * k + 3) = d (2 * k + 3) := by
      have h_eq_ih : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
      rw [← h_eq_ih]
      exact ih2
    rw [ih1, ih2']

private theorem cd_even (k : ℕ) : c (2 * k) + d (2 * k) = -c (2 * k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more m ih1 ih2 =>
    have he1 : 2 * (m + 2) = 2 * m + 4 := by omega
    have he2 : 2 * (m + 2) + 1 = 2 * m + 5 := by omega
    rw [he2, he1]
    have hc : c (2 * m + 4) = -6 * c (2 * m + 2) - c (2 * m) := rfl
    have hd : d (2 * m + 4) = -6 * d (2 * m + 2) - d (2 * m) := rfl
    have hc5 : c (2 * m + 5) = -6 * c (2 * m + 3) - c (2 * m + 1) := rfl
    have ih2' : c (2 * m + 2) + d (2 * m + 2) = -c (2 * m + 3) := by
      have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
      have h3 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      rw [← h3, ← h2]
      exact ih2
    rw [hc, hd, hc5]
    omega

private theorem cd_odd (k : ℕ) : c (2 * k + 1) + d (2 * k + 1) = c (2 * k) := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more m ih1 ih2 =>
    have he1 : 2 * (m + 2) + 1 = 2 * m + 5 := by omega
    have he2 : 2 * (m + 2) = 2 * m + 4 := by omega
    rw [he1, he2]
    have hc5 : c (2 * m + 5) = -6 * c (2 * m + 3) - c (2 * m + 1) := rfl
    have hd5 : d (2 * m + 5) = -6 * d (2 * m + 3) - d (2 * m + 1) := rfl
    have hc4 : c (2 * m + 4) = -6 * c (2 * m + 2) - c (2 * m) := rfl
    have ih2' : c (2 * m + 3) + d (2 * m + 3) = c (2 * m + 2) := by
      have h3 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [← h3, ← h2]
      exact ih2
    rw [hc5, hd5, hc4]
    omega

theorem conjecture1 (n : ℕ) : c n + d n = b n := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hn : n = 2 * (n / 2) := by omega
    unfold b
    simp only [h0, ↓reduceIte]
    conv_lhs => rw [hn]
    rw [cd_even (n / 2), ← hn]
  · have hn : n = 2 * (n / 2) + 1 := by omega
    have hne : ¬ n % 2 = 0 := by omega
    have hsub : n - 1 = 2 * (n / 2) := by omega
    unfold b
    simp only [hne, ↓reduceIte]
    rw [hsub]
    conv_lhs => rw [hn]
    exact cd_odd (n / 2)

private def dHalf : ℕ → ℤ
  | 0 => 1
  | 1 => 2
  | 2 => -5
  | 3 => -12
  | n + 4 => -6 * dHalf (n + 2) - dHalf n

private theorem d_eq_two_mul_dHalf (n : ℕ) : d n = 2 * dHalf n := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | m + 4 =>
      have ih2 : d (m + 2) = 2 * dHalf (m + 2) := ih (m + 2) (by omega)
      have ih0 : d m = 2 * dHalf m := ih m (by omega)
      change -6 * d (m + 2) - d m = 2 * (-6 * dHalf (m + 2) - dHalf m)
      rw [ih2, ih0]
      ring

private theorem d_div_two (n : ℕ) : d n / 2 = dHalf n := by
  rw [d_eq_two_mul_dHalf n]
  omega

private theorem dHalf_even_rel (k : ℕ) : dHalf (2 * k) + dHalf (2 * k + 1) = -c (2 * k + 1) := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more m ih1 ih2 =>
    have he0 : 2 * (m + 2) = 2 * m + 4 := by omega
    have he1 : 2 * (m + 2) + 1 = 2 * m + 5 := by omega
    rw [he1, he0]
    have hd4 : dHalf (2 * m + 4) = -6 * dHalf (2 * m + 2) - dHalf (2 * m) := rfl
    have hd5 : dHalf (2 * m + 5) = -6 * dHalf (2 * m + 3) - dHalf (2 * m + 1) := rfl
    have hc5 : c (2 * m + 5) = -6 * c (2 * m + 3) - c (2 * m + 1) := rfl
    have ih2' : dHalf (2 * m + 2) + dHalf (2 * m + 3) = -c (2 * m + 3) := by
      have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
      have h3 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      rw [← h3, ← h2]
      exact ih2
    rw [hd4, hd5, hc5]
    omega

private theorem dHalf_odd_rel (k : ℕ) : -dHalf (2 * k) + dHalf (2 * k + 1) = c (2 * k) := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more m ih1 ih2 =>
    have he0 : 2 * (m + 2) = 2 * m + 4 := by omega
    have he1 : 2 * (m + 2) + 1 = 2 * m + 5 := by omega
    rw [he1, he0]
    have hd4 : dHalf (2 * m + 4) = -6 * dHalf (2 * m + 2) - dHalf (2 * m) := rfl
    have hd5 : dHalf (2 * m + 5) = -6 * dHalf (2 * m + 3) - dHalf (2 * m + 1) := rfl
    have hc4 : c (2 * m + 4) = -6 * c (2 * m + 2) - c (2 * m) := rfl
    have ih2' : -dHalf (2 * m + 2) + dHalf (2 * m + 3) = c (2 * m + 2) := by
      have h2 : 2 * (m + 1) = 2 * m + 2 := by omega
      have h3 : 2 * (m + 1) + 1 = 2 * m + 3 := by omega
      rw [← h3, ← h2]
      exact ih2
    rw [hd4, hd5, hc4]
    omega

theorem conjecture2 (n : ℕ) : e n + f n = b n := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hn : n = 2 * (n / 2) := by omega
    unfold e f b
    simp only [h0, ↓reduceIte]
    rw [d_div_two, d_div_two]
    conv_lhs => rw [hn]
    have hdiv : 2 * (n / 2) / 2 = n / 2 := by omega
    rw [hdiv, dHalf_even_rel (n / 2), ← hn]
  · have hne : ¬ n % 2 = 0 := by omega
    have hsub : n - 1 = 2 * (n / 2) := by omega
    unfold e f b
    simp only [hne, ↓reduceIte]
    rw [hsub, d_div_two, d_div_two]
    exact dHalf_odd_rel (n / 2)

theorem conjecture3 (n : ℕ) : g n + a n = b n := by
  rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
  · have hn : n = 2 * (n / 2) := by omega
    unfold g b
    simp only [h0, ↓reduceIte, zero_add]
    conv_lhs => rw [hn]
    rw [a_even (n / 2), ← hn]
  · have hn : n = 2 * (n / 2) + 1 := by omega
    have hne : ¬ n % 2 = 0 := by omega
    unfold g
    simp only [hne, ↓reduceIte]
    conv_lhs => rw [hn]
    rw [a_odd (n / 2), ← hn]
    exact conjecture1 n

end OeisA100434

namespace OeisA103311

def a : ℕ → ℤ
| 0 => 0
| 1 => 1
| 2 => 1
| 3 => 0
| n + 4 => 3 * a (n + 3) - 4 * a (n + 2) + 2 * a (n + 1) - a n

private def fibSign (k : ℕ) : ℤ :=
  if k % 2 = 0 then 1 else -1

private theorem fibSign_succ (k : ℕ) : fibSign (k + 1) = -fibSign k := by
  unfold fibSign
  rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
  · have h1' : ¬ (k + 1) % 2 = 0 := by omega
    simp only [h0, h1', ↓reduceIte]
  · have hne : ¬ k % 2 = 0 := by omega
    have h0' : (k + 1) % 2 = 0 := by omega
    simp only [hne, h0', ↓reduceIte]
    omega

private def fibClosed (n : ℕ) : ℤ :=
  let k := n / 5
  let s := fibSign k
  if n % 5 = 0 then s * (Nat.fib (5 * k) : ℤ)
  else if n % 5 = 1 then s * (Nat.fib (5 * k + 1) : ℤ)
  else if n % 5 = 2 then s * (Nat.fib (5 * k + 1) : ℤ)
  else if n % 5 = 3 then 0
  else -s * (Nat.fib (5 * k + 3) : ℤ)

private theorem fib_step_exprs (k : ℕ) :
    ((Nat.fib (5 * k + 3) : ℤ) = (Nat.fib (5 * k) : ℤ) + 2 * (Nat.fib (5 * k + 1) : ℤ)) ∧
    ((Nat.fib (5 * (k + 1)) : ℤ) = 3 * (Nat.fib (5 * k) : ℤ) + 5 * (Nat.fib (5 * k + 1) : ℤ)) ∧
    ((Nat.fib (5 * (k + 1) + 1) : ℤ) = 5 * (Nat.fib (5 * k) : ℤ) + 8 * (Nat.fib (5 * k + 1) : ℤ)) := by
  have f2 : Nat.fib (5 * k + 2) = Nat.fib (5 * k) + Nat.fib (5 * k + 1) := Nat.fib_add_two
  have f3 : Nat.fib (5 * k + 3) = Nat.fib (5 * k + 1) + Nat.fib (5 * k + 2) := Nat.fib_add_two
  have f4 : Nat.fib (5 * k + 4) = Nat.fib (5 * k + 2) + Nat.fib (5 * k + 3) := Nat.fib_add_two
  have e5 : 5 * (k + 1) = 5 * k + 5 := by omega
  have e6 : 5 * (k + 1) + 1 = 5 * k + 6 := by omega
  have f5 : Nat.fib (5 * k + 5) = Nat.fib (5 * k + 3) + Nat.fib (5 * k + 4) := Nat.fib_add_two
  have f6 : Nat.fib (5 * k + 6) = Nat.fib (5 * k + 4) + Nat.fib (5 * k + 5) := Nat.fib_add_two
  refine ⟨?_, ?_, ?_⟩
  · omega
  · rw [e5]; omega
  · rw [e6]; omega

private theorem fibClosed_rec (n : ℕ) :
    fibClosed (n + 4) =
      3 * fibClosed (n + 3) - 4 * fibClosed (n + 2) + 2 * fibClosed (n + 1) - fibClosed n := by
  set k := n / 5
  obtain ⟨hf3, hf5, hf6⟩ := fib_step_exprs k
  have hs : fibSign (k + 1) = -fibSign k := fibSign_succ k
  rcases (show n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 by omega) with
    hr | hr | hr | hr | hr
  · have d0 : n / 5 = k := rfl
    have d1 : (n + 1) / 5 = k := by omega
    have d2 : (n + 2) / 5 = k := by omega
    have d3 : (n + 3) / 5 = k := by omega
    have d4 : (n + 4) / 5 = k := by omega
    have m1 : (n + 1) % 5 = 1 := by omega
    have m2 : (n + 2) % 5 = 2 := by omega
    have m3 : (n + 3) % 5 = 3 := by omega
    have m4 : (n + 4) % 5 = 4 := by omega
    unfold fibClosed
    simp only [d4, m4, d3, m3, d2, m2, d1, m1, d0, hr, ↓reduceIte, OfNat.ofNat_ne_zero,
      one_ne_zero]
    simp only [show ¬(4 = 1) by omega, show ¬(4 = 2) by omega, show ¬(4 = 3) by omega,
      show ¬(3 = 1) by omega, show ¬(3 = 2) by omega, show ¬(2 = 1) by omega, ↓reduceIte]
    rw [hf3]
    ring
  · have d0 : n / 5 = k := rfl
    have d1 : (n + 1) / 5 = k := by omega
    have d2 : (n + 2) / 5 = k := by omega
    have d3 : (n + 3) / 5 = k := by omega
    have d4 : (n + 4) / 5 = k + 1 := by omega
    have m1 : (n + 1) % 5 = 2 := by omega
    have m2 : (n + 2) % 5 = 3 := by omega
    have m3 : (n + 3) % 5 = 4 := by omega
    have m4 : (n + 4) % 5 = 0 := by omega
    unfold fibClosed
    simp only [d4, m4, d3, m3, d2, m2, d1, m1, d0, hr, ↓reduceIte, OfNat.ofNat_ne_zero,
      one_ne_zero]
    simp only [show ¬(4 = 1) by omega, show ¬(4 = 2) by omega, show ¬(4 = 3) by omega,
      show ¬(3 = 1) by omega, show ¬(3 = 2) by omega, show ¬(2 = 1) by omega, ↓reduceIte]
    rw [hs, hf3, hf5]
    ring
  · have d0 : n / 5 = k := rfl
    have d1 : (n + 1) / 5 = k := by omega
    have d2 : (n + 2) / 5 = k := by omega
    have d3 : (n + 3) / 5 = k + 1 := by omega
    have d4 : (n + 4) / 5 = k + 1 := by omega
    have m1 : (n + 1) % 5 = 3 := by omega
    have m2 : (n + 2) % 5 = 4 := by omega
    have m3 : (n + 3) % 5 = 0 := by omega
    have m4 : (n + 4) % 5 = 1 := by omega
    unfold fibClosed
    simp only [d4, m4, d3, m3, d2, m2, d1, m1, d0, hr, ↓reduceIte, OfNat.ofNat_ne_zero,
      one_ne_zero]
    simp only [show ¬(4 = 1) by omega, show ¬(4 = 2) by omega, show ¬(4 = 3) by omega,
      show ¬(3 = 1) by omega, show ¬(3 = 2) by omega, show ¬(2 = 1) by omega, ↓reduceIte]
    rw [hs, hf3, hf5, hf6]
    ring
  · have d0 : n / 5 = k := rfl
    have d1 : (n + 1) / 5 = k := by omega
    have d2 : (n + 2) / 5 = k + 1 := by omega
    have d3 : (n + 3) / 5 = k + 1 := by omega
    have d4 : (n + 4) / 5 = k + 1 := by omega
    have m1 : (n + 1) % 5 = 4 := by omega
    have m2 : (n + 2) % 5 = 0 := by omega
    have m3 : (n + 3) % 5 = 1 := by omega
    have m4 : (n + 4) % 5 = 2 := by omega
    unfold fibClosed
    simp only [d4, m4, d3, m3, d2, m2, d1, m1, d0, hr, ↓reduceIte, OfNat.ofNat_ne_zero,
      one_ne_zero]
    simp only [show ¬(4 = 1) by omega, show ¬(4 = 2) by omega, show ¬(4 = 3) by omega,
      show ¬(3 = 1) by omega, show ¬(3 = 2) by omega, show ¬(2 = 1) by omega, ↓reduceIte]
    rw [hs, hf3, hf5, hf6]
    ring
  · have d0 : n / 5 = k := rfl
    have d1 : (n + 1) / 5 = k + 1 := by omega
    have d2 : (n + 2) / 5 = k + 1 := by omega
    have d3 : (n + 3) / 5 = k + 1 := by omega
    have d4 : (n + 4) / 5 = k + 1 := by omega
    have m1 : (n + 1) % 5 = 0 := by omega
    have m2 : (n + 2) % 5 = 1 := by omega
    have m3 : (n + 3) % 5 = 2 := by omega
    have m4 : (n + 4) % 5 = 3 := by omega
    unfold fibClosed
    simp only [d4, m4, d3, m3, d2, m2, d1, m1, d0, hr, ↓reduceIte, OfNat.ofNat_ne_zero,
      one_ne_zero]
    simp only [show ¬(4 = 1) by omega, show ¬(4 = 2) by omega, show ¬(4 = 3) by omega,
      show ¬(3 = 1) by omega, show ¬(3 = 2) by omega, show ¬(2 = 1) by omega, ↓reduceIte]
    rw [hs, hf3, hf5, hf6]
    ring

private theorem a_eq_fibClosed (n : ℕ) : a n = fibClosed n := by
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    match m with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | 3 => rfl
    | t + 4 =>
      have ih3 := ih (t + 3) (by omega)
      have ih2 := ih (t + 2) (by omega)
      have ih1 := ih (t + 1) (by omega)
      have ih0 := ih t (by omega)
      change 3 * a (t + 3) - 4 * a (t + 2) + 2 * a (t + 1) - a t = fibClosed (t + 4)
      rw [ih3, ih2, ih1, ih0, fibClosed_rec t]

private theorem natAbs_fibSign_mul (k m : ℕ) :
    (fibSign k * (Nat.fib m : ℤ)).natAbs = Nat.fib m := by
  unfold fibSign
  split_ifs <;> simp

theorem a_abs_eq_fib (n : ℕ) : ∃ m : ℕ, Int.natAbs (a n) = Nat.fib m := by
  rw [a_eq_fibClosed n]
  unfold fibClosed
  dsimp only []
  rcases (show n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 by omega) with
    hr | hr | hr | hr | hr
  · simp only [hr, ↓reduceIte]
    exact ⟨5 * (n / 5), natAbs_fibSign_mul (n / 5) (5 * (n / 5))⟩
  · simp only [hr, one_ne_zero, ↓reduceIte]
    exact ⟨5 * (n / 5) + 1, natAbs_fibSign_mul (n / 5) (5 * (n / 5) + 1)⟩
  · simp only [hr, OfNat.ofNat_ne_zero, show ¬(2 = 1) by omega, ↓reduceIte]
    exact ⟨5 * (n / 5) + 1, natAbs_fibSign_mul (n / 5) (5 * (n / 5) + 1)⟩
  · simp only [hr, OfNat.ofNat_ne_zero, show ¬(3 = 1) by omega, show ¬(3 = 2) by omega, ↓reduceIte]
    exact ⟨0, rfl⟩
  · simp only [hr, OfNat.ofNat_ne_zero, show ¬(4 = 1) by omega, show ¬(4 = 2) by omega,
      show ¬(4 = 3) by omega, ↓reduceIte]
    refine ⟨5 * (n / 5) + 3, ?_⟩
    have hneg : -fibSign (n / 5) * (Nat.fib (5 * (n / 5) + 3) : ℤ) =
        -(fibSign (n / 5) * (Nat.fib (5 * (n / 5) + 3) : ℤ)) := by ring
    rw [hneg, Int.natAbs_neg]
    exact natAbs_fibSign_mul (n / 5) (5 * (n / 5) + 3)

end OeisA103311

#print axioms OeisA103425.conjecture
#print axioms OeisA100434.conjecture1
#print axioms OeisA100434.conjecture2
#print axioms OeisA100434.conjecture3
#print axioms OeisA103311.a_abs_eq_fib
