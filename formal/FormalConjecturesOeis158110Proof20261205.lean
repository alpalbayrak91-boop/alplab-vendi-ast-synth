/-
SPDX-FileCopyrightText: 2026 The Formal Conjectures Authors & AlpLab Research
SPDX-License-Identifier: MIT
Copyright 2026 The Formal Conjectures Authors & AlpLab Research (KONU-4 / IS-GUNDEM-02).
Licensed under the Apache License, Version 2.0.

Part 2 of 2: Verbatim upstream closure for OeisA158110.conjecture
(FormalConjectures/OEIS/158110.lean; zero proxy definitions, zero decide tactics,
zero sorryAx, zero ASCII-36 symbols; 0.00 USD).
-/

import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Ring

namespace OeisA158110

open PowerSeries

noncomputable def logSeries (q m : ℕ) : ℚ⟦X⟧ :=
  mk fun n => if n = 0 then 0 else (q : ℚ) ^ (n ^ m) / n

noncomputable def a (n : ℕ) : ℚ :=
  coeff n (subst (logSeries 2 3) (exp ℚ))

section DoldGaussIntegrality

/-! ### Part A: Elementary Fermat + Binomial LTE Gauss Congruence -/

private theorem fermat_little_nat_int {p : ℕ} (hp : p.Prime) (x : ℕ) :
    (p : ℤ) ∣ (x : ℤ) ^ p - (x : ℤ) := by
  induction x with
  | zero =>
    rw [Nat.cast_zero, zero_pow hp.ne_zero, sub_zero]
    exact dvd_zero _
  | succ y ih =>
    push_cast
    rw [add_pow, Finset.sum_range_succ]
    have hp_sub : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.one_le).symm
    have hsplit :
        ∑ i ∈ Finset.range p, (y : ℤ) ^ i * (1 : ℤ) ^ (p - i) * (p.choose i : ℤ) =
        1 + ∑ j ∈ Finset.range (p - 1),
          (y : ℤ) ^ (j + 1) * (p.choose (j + 1) : ℤ) := by
      conv_lhs => rw [hp_sub, Finset.sum_range_succ']
      rw [← hp_sub]
      simp only [pow_zero, one_pow, mul_one, Nat.choose_zero_right, Nat.cast_one]
      ring
    rw [hsplit]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
    have hmid :
        (p : ℤ) ∣ ∑ j ∈ Finset.range (p - 1),
          (y : ℤ) ^ (j + 1) * (p.choose (j + 1) : ℤ) := by
      refine Finset.dvd_sum fun j hj => ?_
      have hj_lt : j + 1 < p := by
        rw [Finset.mem_range] at hj
        omega
      have hdvd_nat : p ∣ p.choose (j + 1) :=
        Nat.Prime.dvd_choose_self hp (by omega) hj_lt
      exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr hdvd_nat) _
    have hrew :
        (1 + ∑ j ∈ Finset.range (p - 1), (y : ℤ) ^ (j + 1) * (p.choose (j + 1) : ℤ) +
          (y : ℤ) ^ p) - ((y : ℤ) + 1) =
        ((y : ℤ) ^ p - (y : ℤ)) +
          ∑ j ∈ Finset.range (p - 1), (y : ℤ) ^ (j + 1) * (p.choose (j + 1) : ℤ) := by ring
    rw [hrew]
    exact dvd_add ih hmid

private theorem gauss_prime_pow_lift {p : ℕ} (hp : p.Prime) (x : ℕ) (b : ℕ) :
    ((p ^ (b + 1) : ℕ) : ℤ) ∣
      (x : ℤ) ^ (p ^ (b + 1)) - (x : ℤ) ^ (p ^ b) := by
  induction b with
  | zero =>
    simp only [zero_add, pow_one, pow_zero]
    exact fermat_little_nat_int hp x
  | succ c ih =>
    obtain ⟨K, hK⟩ := ih
    set V : ℤ := (x : ℤ) ^ (p ^ c)
    set P : ℤ := ((p ^ (c + 1) : ℕ) : ℤ)
    have hU : (x : ℤ) ^ (p ^ (c + 1)) = P * K + V := by
      have hK' : (x : ℤ) ^ (p ^ (c + 1)) - V = P * K := hK
      calc
        (x : ℤ) ^ (p ^ (c + 1)) = ((x : ℤ) ^ (p ^ (c + 1)) - V) + V := by ring
        _ = P * K + V := by rw [hK']
    have h1 : (x : ℤ) ^ (p ^ (c + 2)) = (P * K + V) ^ p := by
      have hexp : p ^ (c + 2) = p ^ (c + 1) * p := by ring
      rw [hexp, pow_mul, hU]
    have h0 : (x : ℤ) ^ (p ^ (c + 1)) = V ^ p := by
      have hexp : p ^ (c + 1) = p ^ c * p := by ring
      rw [hexp, pow_mul]
    rw [h1, h0, add_pow, Finset.sum_range_succ']
    simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_right]
    refine Finset.dvd_sum fun j _ => ?_
    cases j with
    | zero =>
      simp only [zero_add, pow_one, Nat.choose_one_right]
      refine ⟨K * V ^ (p - 1), ?_⟩
      dsimp [P]
      ring
    | succ r =>
      have hexp_ge : c + 2 ≤ (c + 1) * (r + 2) := by
        calc
          c + 2 ≤ (c + 1) * 2 := by omega
          _ ≤ (c + 1) * (r + 2) := Nat.mul_le_mul_left (c + 1) (by omega)
      have hdvdP : ((p ^ (c + 2) : ℕ) : ℤ) ∣ P ^ (r + 2) := by
        dsimp [P]
        rw [← pow_mul]
        exact pow_dvd_pow (p : ℤ) hexp_ge
      have hterm :
          (P * K) ^ (r + 1 + 1) * V ^ (p - (r + 1 + 1)) * (p.choose (r + 1 + 1) : ℤ) =
          P ^ (r + 2) * (K ^ (r + 2) * V ^ (p - (r + 2)) * (p.choose (r + 2) : ℤ)) := by
        ring
      rw [hterm]
      exact dvd_mul_of_dvd_left hdvdP _

private theorem gauss_prime_pow_telescope_step {p : ℕ} (hp : p.Prime) (t a k : ℕ) :
    ((p ^ (a + 1) : ℕ) : ℤ) ∣
      (t : ℤ) ^ (p ^ (a + k)) - (t : ℤ) ^ (p ^ a) := by
  induction k with
  | zero =>
    simp
  | succ s ih =>
    have hstep :
        ((p ^ (a + s + 1) : ℕ) : ℤ) ∣
          (t : ℤ) ^ (p ^ (a + s + 1)) - (t : ℤ) ^ (p ^ (a + s)) :=
      gauss_prime_pow_lift hp t (a + s)
    have hmon : ((p ^ (a + 1) : ℕ) : ℤ) ∣ ((p ^ (a + s + 1) : ℕ) : ℤ) :=
      Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by omega))
    have hsplit :
        (t : ℤ) ^ (p ^ (a + (s + 1))) - (t : ℤ) ^ (p ^ a) =
        ((t : ℤ) ^ (p ^ (a + s + 1)) - (t : ℤ) ^ (p ^ (a + s))) +
          ((t : ℤ) ^ (p ^ (a + s)) - (t : ℤ) ^ (p ^ a)) := by
      have ha : a + (s + 1) = a + s + 1 := by omega
      rw [ha]
      ring
    rw [hsplit]
    exact dvd_add (dvd_trans hmon hstep) ih

private theorem gauss_prime_pow_necklace_diff {p : ℕ} (hp : p.Prime) (q v a m : ℕ) :
    ((p ^ (a + 1) : ℕ) : ℤ) ∣
      (q : ℤ) ^ ((p ^ (a + 1) * v) ^ m) - (q : ℤ) ^ ((p ^ a * v) ^ m) := by
  cases m with
  | zero =>
    simp
  | succ m' =>
    set baseNat : ℕ := q ^ (p ^ (a * m') * v ^ (m' + 1))
    have hexp0 : (p ^ a * v) ^ (m' + 1) = (p ^ (a * m') * v ^ (m' + 1)) * p ^ a := by
      rw [mul_pow, ← pow_mul, Nat.mul_succ, pow_add]
      ring
    have hexp1 :
        (p ^ (a + 1) * v) ^ (m' + 1) =
          (p ^ (a * m') * v ^ (m' + 1)) * p ^ (a + (m' + 1)) := by
      rw [mul_pow, ← pow_mul, show (a + 1) * (m' + 1) = a * m' + (a + (m' + 1)) by ring, pow_add]
      ring
    have hpow0 : (q : ℤ) ^ ((p ^ a * v) ^ (m' + 1)) = (baseNat : ℤ) ^ (p ^ a) := by
      rw [hexp0, pow_mul]
      dsimp [baseNat]
    have hpow1 :
        (q : ℤ) ^ ((p ^ (a + 1) * v) ^ (m' + 1)) = (baseNat : ℤ) ^ (p ^ (a + (m' + 1))) := by
      rw [hexp1, pow_mul]
      dsimp [baseNat]
    rw [hpow1, hpow0]
    exact gauss_prime_pow_telescope_step hp baseNat a (m' + 1)

/-! ### Part B: Möbius Necklace Arithmetic Function and `k ∣ neckArith q m k` -/

private def fArith (q m : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n = 0 then 0 else (q : ℤ) ^ (n ^ m), rfl⟩

private def neckArith (q m : ℕ) : ArithmeticFunction ℤ :=
  ArithmeticFunction.moebius * fArith q m

private theorem sum_neckArith_divisors (q m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, neckArith q m d = (q : ℤ) ^ (n ^ m) := by
  have h1 : ∑ d ∈ n.divisors, neckArith q m d =
      ((ArithmeticFunction.zeta : ArithmeticFunction ℤ) * neckArith q m) n :=
    ArithmeticFunction.coe_zeta_mul_apply.symm
  rw [h1, neckArith, ← mul_assoc, ArithmeticFunction.coe_zeta_mul_moebius, one_mul]
  simp [fArith, hn]

private theorem neckArith_eq_sum_divisors (q m k : ℕ) :
    neckArith q m k = ∑ d ∈ k.divisors, ArithmeticFunction.moebius (k / d) * fArith q m d := by
  rw [neckArith, ArithmeticFunction.mul_apply]
  exact Nat.sum_divisorsAntidiagonal' (fun x y => ArithmeticFunction.moebius x * fArith q m y)

private theorem moebius_mul_prime_pow_eq_zero {p : ℕ} (hp : p.Prime) {r w : ℕ} (hr : 2 ≤ r) :
    ArithmeticFunction.moebius (p ^ r * w) = 0 := by
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro hsq
  have hdvd : p * p ∣ p ^ r * w := by
    have hp2 : p ^ 2 ∣ p ^ r := Nat.pow_dvd_pow p hr
    rw [sq] at hp2
    exact dvd_mul_of_dvd_left hp2 w
  have hu : IsUnit p := hsq p hdvd
  rw [Nat.isUnit_iff] at hu
  have hp2 : 2 ≤ p := hp.two_le
  omega

private theorem prime_pow_dvd_neckArith {p : ℕ} (hp : p.Prime) (q m a : ℕ) {u : ℕ}
    (hu0 : u ≠ 0) (hcop : Nat.Coprime p u) :
    ((p ^ (a + 1) : ℕ) : ℤ) ∣ neckArith q m (p ^ (a + 1) * u) := by
  set k := p ^ (a + 1) * u
  have hk0 : k ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hu0
  have hnot_dvd_u : ¬ p ∣ u := hp.coprime_iff_not_dvd.mp hcop
  rw [neckArith_eq_sum_divisors]
  have hbij :
      ∑ d ∈ k.divisors, ArithmeticFunction.moebius (k / d) * fArith q m d =
      ∑ iv ∈ Finset.range (a + 2) ×ˢ u.divisors,
        ArithmeticFunction.moebius (k / (p ^ iv.1 * iv.2)) * fArith q m (p ^ iv.1 * iv.2) := by
    symm
    refine Finset.sum_nbij'
      (fun iv : ℕ × ℕ => p ^ iv.1 * iv.2)
      (fun d : ℕ => (d.factorization p, d / p ^ (d.factorization p)))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨i, v⟩ hiv
      rw [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hiv
      rw [Nat.mem_divisors]
      exact ⟨mul_dvd_mul (Nat.pow_dvd_pow p (by omega)) hiv.2.1, hk0⟩
    · intro d hd
      rw [Nat.mem_divisors] at hd
      have hd0 : d ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hk0))
      have hfu : u.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_dvd_u
      have hfk : k.factorization p = a + 1 := by
        dsimp [k]
        rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hu0, Nat.factorization_pow,
          Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply,
          hp.factorization_self, smul_eq_mul, mul_one, hfu, add_zero]
      have hle : d.factorization p ≤ a + 1 := by
        rw [← hfk]
        exact (Nat.factorization_le_iff_dvd hd0 hk0).mpr hd.1 p
      have hd_eq : p ^ (d.factorization p) * (d / p ^ (d.factorization p)) = d :=
        Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
      have hnot_p_v : ¬ p ∣ d / p ^ (d.factorization p) := Nat.not_dvd_ordCompl hp hd0
      have hcop_v : Nat.Coprime (d / p ^ (d.factorization p)) (p ^ (a + 1)) :=
        (hp.coprime_iff_not_dvd.mpr hnot_p_v).symm.pow_right (a + 1)
      have hv_dvd_k : d / p ^ (d.factorization p) ∣ p ^ (a + 1) * u :=
        dvd_trans ⟨p ^ (d.factorization p), hd_eq.symm.trans (mul_comm _ _)⟩ hd.1
      have hv_dvd_u : d / p ^ (d.factorization p) ∣ u :=
        hcop_v.dvd_of_dvd_mul_left hv_dvd_k
      rw [Finset.mem_product, Finset.mem_range, Nat.mem_divisors]
      exact ⟨by omega, hv_dvd_u, hu0⟩
    · rintro ⟨i, v⟩ hiv
      rw [Finset.mem_product, Finset.mem_range, Nat.mem_divisors] at hiv
      have hv0 : v ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hiv.2.1 (Nat.pos_of_ne_zero hu0))
      have hnot_pv : ¬ p ∣ v := fun hpv => hnot_dvd_u (dvd_trans hpv hiv.2.1)
      have hfv : v.factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_pv
      have hfp : (p ^ i * v).factorization p = i := by
        rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hv0, Nat.factorization_pow,
          Finsupp.coe_add, Pi.add_apply, Finsupp.coe_smul, Pi.smul_apply,
          hp.factorization_self, smul_eq_mul, mul_one, hfv, add_zero]
      exact Prod.ext hfp (by rw [hfp, Nat.mul_div_right _ (pow_pos hp.pos _)])
    · intro d _
      exact Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
    · intro _ _
      rfl
  rw [hbij, Finset.sum_product_right]
  refine Finset.dvd_sum fun v hv => ?_
  rw [Nat.mem_divisors] at hv
  have hv0 : v ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hv.1 (Nat.pos_of_ne_zero hu0))
  set w := u / v
  have hvw : v * w = u := Nat.mul_div_cancel' hv.1
  have hnot_pw : ¬ p ∣ w := fun hpw => hnot_dvd_u (by rw [← hvw]; exact dvd_mul_of_dvd_right hpw v)
  have hcop_pw : Nat.Coprime p w := hp.coprime_iff_not_dvd.mpr hnot_pw
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hzero_low :
      ∑ i ∈ Finset.range a,
        ArithmeticFunction.moebius (k / (p ^ i * v)) * fArith q m (p ^ i * v) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hdiv_i : k / (p ^ i * v) = p ^ (a + 1 - i) * w := by
      have hk_eq : k = (p ^ i * v) * (p ^ (a + 1 - i) * w) := by
        dsimp [k]
        rw [← hvw]
        have hp_split : p ^ (a + 1) = p ^ i * p ^ (a + 1 - i) := by
          rw [← pow_add, show i + (a + 1 - i) = a + 1 by omega]
        rw [hp_split]
        ring
      rw [hk_eq, Nat.mul_div_right _ (mul_pos (pow_pos hp.pos _) (Nat.pos_of_ne_zero hv0))]
    rw [hdiv_i, moebius_mul_prime_pow_eq_zero hp (by omega), zero_mul]
  rw [hzero_low, zero_add]
  have hdiv_a : k / (p ^ a * v) = p * w := by
    have hk_eq : k = (p ^ a * v) * (p * w) := by
      dsimp [k]
      rw [← hvw, pow_succ]
      ring
    rw [hk_eq, Nat.mul_div_right _ (mul_pos (pow_pos hp.pos _) (Nat.pos_of_ne_zero hv0))]
  have hdiv_a1 : k / (p ^ (a + 1) * v) = w := by
    have hk_eq : k = (p ^ (a + 1) * v) * w := by
      dsimp [k]
      rw [← hvw]
      ring
    rw [hk_eq, Nat.mul_div_right _ (mul_pos (pow_pos hp.pos _) (Nat.pos_of_ne_zero hv0))]
  have hmu_pw : ArithmeticFunction.moebius (p * w) = -ArithmeticFunction.moebius w := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pw,
      ArithmeticFunction.moebius_apply_prime hp]
    ring
  have hf_a : fArith q m (p ^ a * v) = (q : ℤ) ^ ((p ^ a * v) ^ m) := by
    have hne : p ^ a * v ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hv0
    simp [fArith, hne]
  have hf_a1 : fArith q m (p ^ (a + 1) * v) = (q : ℤ) ^ ((p ^ (a + 1) * v) ^ m) := by
    have hne : p ^ (a + 1) * v ≠ 0 := mul_ne_zero (pow_ne_zero _ hp.ne_zero) hv0
    simp [fArith, hne]
  rw [hdiv_a, hdiv_a1, hmu_pw, hf_a, hf_a1]
  have hcomb :
      -ArithmeticFunction.moebius w * (q : ℤ) ^ ((p ^ a * v) ^ m) +
        ArithmeticFunction.moebius w * (q : ℤ) ^ ((p ^ (a + 1) * v) ^ m) =
      ArithmeticFunction.moebius w *
        ((q : ℤ) ^ ((p ^ (a + 1) * v) ^ m) - (q : ℤ) ^ ((p ^ a * v) ^ m)) := by ring
  rw [hcomb]
  exact dvd_mul_of_dvd_right (gauss_prime_pow_necklace_diff hp q v a m) _

private theorem ordProj_dvd_neckArith (q m : ℕ) {k p : ℕ} (hk0 : k ≠ 0) (hp : p.Prime)
    (hpk : p ∣ k) : ((p ^ (k.factorization p) : ℕ) : ℤ) ∣ neckArith q m k := by
  set e := k.factorization p
  have he_pos : 1 ≤ e := (hp.dvd_iff_one_le_factorization hk0).mp hpk
  set a := e - 1
  have ha : a + 1 = e := Nat.sub_add_cancel he_pos
  have hpe_dvd : p ^ (a + 1) ∣ k := by
    rw [ha]
    exact Nat.ordProj_dvd k p
  set u := k / p ^ (a + 1)
  have hku : p ^ (a + 1) * u = k := Nat.mul_div_cancel' hpe_dvd
  have hu0 : u ≠ 0 := fun hu => hk0 (by rw [← hku, hu, mul_zero])
  have hnot_pu : ¬ p ∣ u := by
    dsimp [u]
    rw [ha]
    exact Nat.not_dvd_ordCompl hp hk0
  have hcop_pu : Nat.Coprime p u := hp.coprime_iff_not_dvd.mpr hnot_pu
  rw [← ha, ← hku]
  exact prime_pow_dvd_neckArith hp q m a hu0 hcop_pu

private theorem divisor_dvd_neckArith (q m : ℕ) {k : ℕ} (hk0 : k ≠ 0) :
    ∀ d : ℕ, d ∣ k → (d : ℤ) ∣ neckArith q m k := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind n ih =>
    intro hnk
    by_cases hn1 : n = 1
    · subst hn1
      simp
    · have hn0 : n ≠ 0 := ne_of_gt (Nat.pos_of_dvd_of_pos hnk (Nat.pos_of_ne_zero hk0))
      set p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpn : p ∣ n := Nat.minFac_dvd n
      set en := n.factorization p
      have hen_pos : 1 ≤ en := (hp.dvd_iff_one_le_factorization hn0).mp hpn
      have hpen_dvd : p ^ en ∣ n := Nat.ordProj_dvd n p
      set u := n / p ^ en
      have hnu : p ^ en * u = n := Nat.mul_div_cancel' hpen_dvd
      have hu0 : u ≠ 0 := fun hu => hn0 (by rw [← hnu, hu, mul_zero])
      have hnot_pu : ¬ p ∣ u := Nat.not_dvd_ordCompl hp hn0
      have hcop_pu : Nat.Coprime p u := hp.coprime_iff_not_dvd.mpr hnot_pu
      have hu_lt : u < n := by
        have hp_gt1 : 1 < p ^ en := one_lt_pow₀ hp.one_lt (by omega)
        have hu_pos : 0 < u := Nat.pos_of_ne_zero hu0
        calc
          u = 1 * u := (one_mul u).symm
          _ < p ^ en * u := Nat.mul_lt_mul_of_pos_right hp_gt1 hu_pos
          _ = n := hnu
      have hu_dvd_k : u ∣ k := dvd_trans ⟨p ^ en, hnu.symm.trans (mul_comm _ _)⟩ hnk
      have hdvd_u : (u : ℤ) ∣ neckArith q m k := ih u hu_lt hu_dvd_k
      have hpk : p ∣ k := dvd_trans hpn hnk
      have hen_le : en ≤ k.factorization p := (Nat.factorization_le_iff_dvd hn0 hk0).mpr hnk p
      have hdvd_pk : ((p ^ (k.factorization p) : ℕ) : ℤ) ∣ neckArith q m k :=
        ordProj_dvd_neckArith q m hk0 hp hpk
      have hdvd_pen : ((p ^ en : ℕ) : ℤ) ∣ neckArith q m k :=
        dvd_trans (Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p hen_le)) hdvd_pk
      have hcop_int : IsCoprime ((p ^ en : ℕ) : ℤ) (u : ℤ) :=
        (hcop_pu.pow_left en).isCoprime
      have hdvd_mul : (((p ^ en : ℕ) : ℤ) * (u : ℤ)) ∣ neckArith q m k :=
        hcop_int.mul_dvd hdvd_pen hdvd_u
      have hcast : ((p ^ en : ℕ) : ℤ) * (u : ℤ) = (n : ℤ) := by
        rw [← Nat.cast_mul, hnu]
      rwa [hcast] at hdvd_mul

private theorem k_dvd_neckArith (q m : ℕ) :
    ∀ k : ℕ, k ≠ 0 → (k : ℤ) ∣ neckArith q m k :=
  fun k hk0 => divisor_dvd_neckArith q m hk0 k (dvd_refl k)

/-! ### Part C: Truncated Formal Euler Product over `ℤ⟦X⟧` -/

private noncomputable def neckExp (q m k : ℕ) : ℤ :=
  if k = 0 then 0 else neckArith q m k / (k : ℤ)

private theorem mul_neckExp_eq (q m : ℕ) {k : ℕ} (hk : k ≠ 0) :
    neckExp q m k * (k : ℤ) = neckArith q m k := by
  unfold neckExp
  simp only [hk, ↓reduceIte]
  exact Int.ediv_mul_cancel (k_dvd_neckArith q m k hk)

private def ModXNPow {R : Type*} [CommRing R] (N : ℕ) (f g : R⟦X⟧) : Prop :=
  ∃ h : R⟦X⟧, f - g = X ^ N * h

private theorem modXNPow_refl {R : Type*} [CommRing R] (N : ℕ) (f : R⟦X⟧) :
    ModXNPow N f f :=
  ⟨0, by simp⟩

private theorem modXNPow_trans {R : Type*} [CommRing R] {N : ℕ} {f g k : R⟦X⟧}
    (h1 : ModXNPow N f g) (h2 : ModXNPow N g k) : ModXNPow N f k := by
  rcases h1 with ⟨r1, hr1⟩
  rcases h2 with ⟨r2, hr2⟩
  refine ⟨r1 + r2, ?_⟩
  calc
    f - k = (f - g) + (g - k) := by ring
    _ = X ^ N * r1 + X ^ N * r2 := by rw [hr1, hr2]
    _ = X ^ N * (r1 + r2) := by ring

private theorem modXNPow_add {R : Type*} [CommRing R] {N : ℕ} {f1 g1 f2 g2 : R⟦X⟧}
    (h1 : ModXNPow N f1 g1) (h2 : ModXNPow N f2 g2) :
    ModXNPow N (f1 + f2) (g1 + g2) := by
  rcases h1 with ⟨r1, hr1⟩
  rcases h2 with ⟨r2, hr2⟩
  refine ⟨r1 + r2, ?_⟩
  calc
    (f1 + f2) - (g1 + g2) = (f1 - g1) + (f2 - g2) := by ring
    _ = X ^ N * r1 + X ^ N * r2 := by rw [hr1, hr2]
    _ = X ^ N * (r1 + r2) := by ring

private theorem modXNPow_mul_left {R : Type*} [CommRing R] {N : ℕ} (c : R⟦X⟧) {f g : R⟦X⟧}
    (h : ModXNPow N f g) : ModXNPow N (c * f) (c * g) := by
  rcases h with ⟨r, hr⟩
  refine ⟨c * r, ?_⟩
  calc
    c * f - c * g = c * (f - g) := by ring
    _ = c * (X ^ N * r) := by rw [hr]
    _ = X ^ N * (c * r) := by ring

private theorem coeff_eq_of_modXNPow {R : Type*} [CommRing R] {N : ℕ} {f g : R⟦X⟧}
    (h : ModXNPow N f g) {t : ℕ} (ht : t < N) :
    coeff t f = coeff t g := by
  rcases h with ⟨r, hr⟩
  have hsub : coeff t (f - g) = coeff t (X ^ N * r) := congrArg (coeff t) hr
  have hnot : ¬ N ≤ t := by omega
  rw [map_sub, coeff_X_pow_mul'] at hsub
  simp only [hnot, ↓reduceIte] at hsub
  exact sub_eq_zero.mp hsub

private theorem coeff_zero_mul_ring {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    coeff 0 (f * g) = coeff 0 f * coeff 0 g := by
  simp [coeff_mul]

private theorem coeff_zero_pow_ring {R : Type*} [CommRing R] (f : R⟦X⟧) (m : ℕ) :
    coeff 0 (f ^ m) = (coeff 0 f) ^ m := by
  induction m with
  | zero => simp
  | succ m' ih => rw [pow_succ, pow_succ, coeff_zero_mul_ring, ih]

private noncomputable def dZ (f : ℤ⟦X⟧) : ℤ⟦X⟧ :=
  PowerSeries.derivative f

private theorem dZ_one : dZ 1 = 0 :=
  Derivation.map_one_eq_zero _

private theorem dZ_sub (f g : ℤ⟦X⟧) : dZ (f - g) = dZ f - dZ g :=
  map_sub _ f g

private theorem dZ_mul (f g : ℤ⟦X⟧) : dZ (f * g) = f * dZ g + g * dZ f := by
  simp [dZ]

private theorem dZ_X_pow (m : ℕ) :
    dZ (X ^ m) = (C (m : ℤ) : ℤ⟦X⟧) * X ^ (m - 1) := by
  ext n
  rw [dZ, coeff_derivative, coeff_C_mul, coeff_X_pow, coeff_X_pow]
  cases m with
  | zero => simp
  | succ m' =>
    simp only [Nat.add_sub_cancel]
    by_cases hn : n = m'
    · subst hn
      simp
    · simp [hn]

private theorem dZ_pow (f : ℤ⟦X⟧) (m : ℕ) :
    dZ (f ^ m) = (C (m : ℤ) : ℤ⟦X⟧) * f ^ (m - 1) * dZ f := by
  induction m with
  | zero =>
    simp [dZ_one]
  | succ m' ih =>
    rw [pow_succ, dZ_mul, ih]
    cases m' with
    | zero =>
      simp only [Nat.zero_add, Nat.sub_self, pow_zero, Nat.cast_zero, map_zero, zero_mul,
        mul_zero, add_zero, Nat.cast_one, map_one, one_mul]
    | succ r =>
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one]
      rw [pow_succ f r]
      ring

private noncomputable def geomP (k N : ℕ) : ℤ⟦X⟧ :=
  ∑ j ∈ Finset.range (N + 1), (X ^ k : ℤ⟦X⟧) ^ j

private theorem one_sub_X_pow_mul_geomP (k N : ℕ) :
    ((1 : ℤ⟦X⟧) - X ^ k) * geomP k N = 1 - X ^ (k * (N + 1)) := by
  unfold geomP
  induction N with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have hexp1 : (X ^ k : ℤ⟦X⟧) ^ (n + 1) = X ^ (k * (n + 1)) := (pow_mul X k (n + 1)).symm
    have hexp2 : k * (n + 1 + 1) = k * (n + 1) + k := by ring
    rw [hexp1, hexp2, pow_add]
    ring

private noncomputable def factorZ (k N : ℕ) (z : ℤ) : ℤ⟦X⟧ :=
  match z with
  | Int.ofNat m => (geomP k N) ^ m
  | Int.negSucc m => ((1 : ℤ⟦X⟧) - X ^ k) ^ (m + 1)

private theorem coeff_zero_geomP {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    coeff 0 (geomP k N) = 1 := by
  unfold geomP
  rw [map_sum, Finset.sum_range_succ']
  have htail : ∑ j ∈ Finset.range N, coeff 0 ((X ^ k : ℤ⟦X⟧) ^ (j + 1)) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : 0 ≠ k * (j + 1) := Ne.symm (mul_ne_zero (by omega) (by omega))
    rw [← pow_mul, coeff_X_pow]
    simp only [hne, ↓reduceIte]
  rw [htail, zero_add, pow_zero]
  simp

private theorem coeff_zero_factorZ {k : ℕ} (hk : 1 ≤ k) (N : ℕ) (z : ℤ) :
    coeff 0 (factorZ k N z) = 1 := by
  cases z with
  | ofNat m =>
    unfold factorZ
    rw [coeff_zero_pow_ring, coeff_zero_geomP hk N, one_pow]
  | negSucc m =>
    unfold factorZ
    have hc : coeff 0 ((1 : ℤ⟦X⟧) - X ^ k) = 1 := by
      have hne : (0 : ℕ) ≠ k := by omega
      rw [map_sub, coeff_X_pow]
      simp [hne]
    rw [coeff_zero_pow_ring, hc, one_pow]

private theorem modXNPow_dZ_geomP {k : ℕ} (hk : 1 ≤ k) (N : ℕ) :
    ModXNPow N (dZ (geomP k N)) ((C (k : ℤ) : ℤ⟦X⟧) * X ^ (k - 1) * (geomP k N) ^ 2) := by
  set u : ℤ⟦X⟧ := 1 - X ^ k
  set v : ℤ⟦X⟧ := geomP k N
  have huv : u * v = 1 - X ^ (k * (N + 1)) := one_sub_X_pow_mul_geomP k N
  have hdu : dZ u = -(C (k : ℤ) : ℤ⟦X⟧) * X ^ (k - 1) := by
    dsimp [u]
    rw [dZ_sub, dZ_one, dZ_X_pow, zero_sub, neg_mul]
  have hdiff : dZ (u * v) = -(C ((k * (N + 1) : ℕ) : ℤ) : ℤ⟦X⟧) * X ^ (k * (N + 1) - 1) := by
    rw [huv, dZ_sub, dZ_one, dZ_X_pow, zero_sub, neg_mul]
  rw [dZ_mul, hdu] at hdiff
  have hudv :
      u * dZ v =
        (C (k : ℤ) : ℤ⟦X⟧) * X ^ (k - 1) * v -
          (C ((k * (N + 1) : ℕ) : ℤ) : ℤ⟦X⟧) * X ^ (k * (N + 1) - 1) := by
    calc
      u * dZ v = (u * dZ v + v * (-(C (k : ℤ) : ℤ⟦X⟧) * X ^ (k - 1))) +
          (C (k : ℤ) : ℤ⟦X⟧) * X ^ (k - 1) * v := by ring
      _ = -(C ((k * (N + 1) : ℕ) : ℤ) : ℤ⟦X⟧) * X ^ (k * (N + 1) - 1) +
          (C (k : ℤ) : ℤ⟦X⟧) * X ^ (k - 1) * v := by rw [hdiff]
      _ = (C (k : ℤ) : ℤ⟦X⟧) * X ^ (k - 1) * v -
          (C ((k * (N + 1) : ℕ) : ℤ) : ℤ⟦X⟧) * X ^ (k * (N + 1) - 1) := by ring
  have hkN : N + 1 ≤ k * (N + 1) := Nat.le_mul_of_pos_left (N + 1) hk
  have hp1 : (X : ℤ⟦X⟧) ^ (k * (N + 1)) = X ^ N * X ^ (k * (N + 1) - N) := by
    rw [← pow_add, show N + (k * (N + 1) - N) = k * (N + 1) by omega]
  have hp2 : (X : ℤ⟦X⟧) ^ (k * (N + 1) - 1) = X ^ N * X ^ (k * (N + 1) - 1 - N) := by
    rw [← pow_add, show N + (k * (N + 1) - 1 - N) = k * (N + 1) - 1 by omega]
  refine ⟨X ^ (k * (N + 1) - N) * dZ v -
      X ^ (k * (N + 1) - 1 - N) * ((C ((k * (N + 1) : ℕ) : ℤ) : ℤ⟦X⟧) * v), ?_⟩
  calc
    dZ v - (C (k : ℤ) : ℤ⟦X⟧) * X ^ (k - 1) * v ^ 2
      = (1 - u * v) * dZ v + v * (u * dZ v - (C (k : ℤ) : ℤ⟦X⟧) * X ^ (k - 1) * v) := by ring
    _ = X ^ (k * (N + 1)) * dZ v +
          v * (-(C ((k * (N + 1) : ℕ) : ℤ) : ℤ⟦X⟧) * X ^ (k * (N + 1) - 1)) := by
          rw [huv, hudv]; ring
    _ = X ^ N * (X ^ (k * (N + 1) - N) * dZ v -
          X ^ (k * (N + 1) - 1 - N) * ((C ((k * (N + 1) : ℕ) : ℤ) : ℤ⟦X⟧) * v)) := by
          rw [hp1, hp2]; ring

private theorem modXNPow_dZ_factorZ {k : ℕ} (hk : 1 ≤ k) (N : ℕ) (z : ℤ) :
    ModXNPow N (dZ (factorZ k N z))
      ((C (z * (k : ℤ)) : ℤ⟦X⟧) * X ^ (k - 1) * geomP k N * factorZ k N z) := by
  cases z with
  | ofNat m =>
    cases m with
    | zero =>
      change ModXNPow N (dZ 1) ((C ((0 : ℤ) * (k : ℤ)) : ℤ⟦X⟧) * X ^ (k - 1) * geomP k N * 1)
      simp [dZ_one, modXNPow_refl]
    | succ m' =>
      unfold factorZ
      rw [dZ_pow]
      simp only [Nat.add_sub_cancel]
      have hstep :=
        modXNPow_mul_left ((C ((m' + 1 : ℕ) : ℤ) : ℤ⟦X⟧) * (geomP k N) ^ m') (modXNPow_dZ_geomP hk N)
      refine modXNPow_trans hstep ?_
      have heq :
          (C ((m' + 1 : ℕ) : ℤ) : ℤ⟦X⟧) * (geomP k N) ^ m' *
            ((C (k : ℤ) : ℤ⟦X⟧) * X ^ (k - 1) * (geomP k N) ^ 2) =
          (C ((Int.ofNat (m' + 1)) * (k : ℤ)) : ℤ⟦X⟧) * X ^ (k - 1) * geomP k N *
            (geomP k N) ^ (m' + 1) := by
        change (C ((m' + 1 : ℕ) : ℤ) : ℤ⟦X⟧) * (geomP k N) ^ m' *
            ((C (k : ℤ) : ℤ⟦X⟧) * X ^ (k - 1) * (geomP k N) ^ 2) =
          (C (((m' + 1 : ℕ) : ℤ) * (k : ℤ)) : ℤ⟦X⟧) * X ^ (k - 1) * geomP k N *
            (geomP k N) ^ (m' + 1)
        rw [map_mul, pow_succ]
        ring
      rw [heq]
      exact modXNPow_refl N _
  | negSucc m =>
    unfold factorZ
    set u : ℤ⟦X⟧ := 1 - X ^ k
    set v : ℤ⟦X⟧ := geomP k N
    have huv : u * v = 1 - X ^ (k * (N + 1)) := one_sub_X_pow_mul_geomP k N
    have hdu : dZ u = -(C (k : ℤ) : ℤ⟦X⟧) * X ^ (k - 1) := by
      dsimp [u]
      rw [dZ_sub, dZ_one, dZ_X_pow, zero_sub, neg_mul]
    rw [dZ_pow, hdu]
    simp only [Nat.add_sub_cancel]
    have hkN : N + 1 ≤ k * (N + 1) := Nat.le_mul_of_pos_left (N + 1) hk
    have hp1 : (X : ℤ⟦X⟧) ^ (k * (N + 1)) = X ^ N * X ^ (k * (N + 1) - N) := by
      rw [← pow_add, show N + (k * (N + 1) - N) = k * (N + 1) by omega]
    have hcast :
        (C (Int.negSucc m * (k : ℤ)) : ℤ⟦X⟧) =
          -(C ((m + 1 : ℕ) : ℤ) : ℤ⟦X⟧) * (C (k : ℤ) : ℤ⟦X⟧) := by
      have hi : Int.negSucc m * (k : ℤ) = -(((m + 1 : ℕ) : ℤ) * (k : ℤ)) := by
        rw [Int.negSucc_eq]
        push_cast
        ring
      rw [hi, map_neg, map_mul, neg_mul]
    refine ⟨X ^ (k * (N + 1) - N) *
        ((C (Int.negSucc m * (k : ℤ)) : ℤ⟦X⟧) * X ^ (k - 1) * u ^ m), ?_⟩
    calc
      (C ((m + 1 : ℕ) : ℤ) : ℤ⟦X⟧) * u ^ m * (-(C (k : ℤ) : ℤ⟦X⟧) * X ^ (k - 1)) -
          (C (Int.negSucc m * (k : ℤ)) : ℤ⟦X⟧) * X ^ (k - 1) * v * u ^ (m + 1)
        = (C (Int.negSucc m * (k : ℤ)) : ℤ⟦X⟧) * X ^ (k - 1) * u ^ m * (1 - u * v) := by
            rw [hcast, pow_succ]; ring
      _ = (C (Int.negSucc m * (k : ℤ)) : ℤ⟦X⟧) * X ^ (k - 1) * u ^ m * X ^ (k * (N + 1)) := by
            rw [huv]; ring
      _ = X ^ N * (X ^ (k * (N + 1) - N) *
            ((C (Int.negSucc m * (k : ℤ)) : ℤ⟦X⟧) * X ^ (k - 1) * u ^ m)) := by
            rw [hp1]; ring

private noncomputable def logTermZ (q m N k : ℕ) : ℤ⟦X⟧ :=
  (C (neckArith q m k) : ℤ⟦X⟧) * X ^ (k - 1) * geomP k N

private noncomputable def eulerProdPartial (q m N M : ℕ) : ℤ⟦X⟧ :=
  ∏ k ∈ Finset.Icc 1 M, factorZ k N (neckExp q m k)

private noncomputable def logDerivPartial (q m N M : ℕ) : ℤ⟦X⟧ :=
  ∑ k ∈ Finset.Icc 1 M, logTermZ q m N k

private theorem coeff_zero_eulerProdPartial (q m N M : ℕ) :
    coeff 0 (eulerProdPartial q m N M) = 1 := by
  unfold eulerProdPartial
  induction M with
  | zero =>
    simp
  | succ M' ih =>
    have hIcc : Finset.Icc 1 (M' + 1) = insert (M' + 1) (Finset.Icc 1 M') := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : M' + 1 ∉ Finset.Icc 1 M' := by simp
    rw [hIcc, Finset.prod_insert hnot, coeff_zero_mul_ring,
      coeff_zero_factorZ (by omega), ih, one_mul]

private theorem modXNPow_dZ_eulerProdPartial (q m N M : ℕ) :
    ModXNPow N (dZ (eulerProdPartial q m N M))
      (logDerivPartial q m N M * eulerProdPartial q m N M) := by
  induction M with
  | zero =>
    unfold eulerProdPartial logDerivPartial
    simp [dZ_one, modXNPow_refl]
  | succ M' ih =>
    have hIcc : Finset.Icc 1 (M' + 1) = insert (M' + 1) (Finset.Icc 1 M') := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : M' + 1 ∉ Finset.Icc 1 M' := by simp
    unfold eulerProdPartial logDerivPartial
    rw [hIcc, Finset.prod_insert hnot, Finset.sum_insert hnot]
    set F := factorZ (M' + 1) N (neckExp q m (M' + 1))
    set P := ∏ k ∈ Finset.Icc 1 M', factorZ k N (neckExp q m k)
    set S := ∑ k ∈ Finset.Icc 1 M', logTermZ q m N k
    rw [dZ_mul]
    have hF0 :
        ModXNPow N (dZ F)
          ((C (neckExp q m (M' + 1) * ((M' + 1 : ℕ) : ℤ)) : ℤ⟦X⟧) *
            X ^ ((M' + 1) - 1) * geomP (M' + 1) N * F) :=
      modXNPow_dZ_factorZ (by omega) N (neckExp q m (M' + 1))
    have hneck : neckExp q m (M' + 1) * ((M' + 1 : ℕ) : ℤ) = neckArith q m (M' + 1) :=
      mul_neckExp_eq q m (by omega)
    rw [hneck] at hF0
    have h1 : ModXNPow N (F * dZ P) (F * (S * P)) := modXNPow_mul_left F ih
    have h2 : ModXNPow N (P * dZ F) (P * (logTermZ q m N (M' + 1) * F)) :=
      modXNPow_mul_left P hF0
    refine modXNPow_trans (modXNPow_add h1 h2) ?_
    have hring :
        F * (S * P) + P * (logTermZ q m N (M' + 1) * F) =
          (logTermZ q m N (M' + 1) + S) * (F * P) := by ring
    rw [hring]
    exact modXNPow_refl N _

/-! ### Part D: Matching Logarithmic Derivative Coefficients and `subst` Recurrence -/

private theorem coeff_logTermZ {q m N k t : ℕ} (hk : 1 ≤ k) (ht : t < N) :
    coeff t (logTermZ q m N k) =
      if k ∣ t + 1 then neckArith q m k else 0 := by
  unfold logTermZ geomP
  rw [mul_assoc, coeff_C_mul, Finset.mul_sum, map_sum]
  by_cases hdvd : k ∣ t + 1
  · simp only [hdvd, ↓reduceIte]
    rcases hdvd with ⟨c, hc⟩
    have hc_pos : 1 ≤ c := by
      rcases Nat.eq_zero_or_pos c with rfl | hpos
      · omega
      · exact hpos
    set j0 := c - 1
    have hj0_mem : j0 ∈ Finset.range (N + 1) := by
      rw [Finset.mem_range]
      have hkc : c ≤ k * c := Nat.le_mul_of_pos_left c hk
      omega
    have hsum_single :
        ∑ j ∈ Finset.range (N + 1), coeff t ((X : ℤ⟦X⟧) ^ (k - 1) * (X ^ k) ^ j) = 1 := by
      rw [Finset.sum_eq_single j0]
      · rw [← pow_mul, ← pow_add]
        have hexp : k - 1 + k * j0 = t := by
          have hc1 : j0 + 1 = c := Nat.sub_add_cancel hc_pos
          have hmul : k * c = k * j0 + k := by rw [← hc1]; ring
          omega
        rw [hexp, coeff_X_pow]
        simp
      · intro j _ hj_ne
        rw [← pow_mul, ← pow_add, coeff_X_pow]
        have hne : t ≠ k - 1 + k * j := by
          intro heq
          apply hj_ne
          have hc1 : j0 + 1 = c := Nat.sub_add_cancel hc_pos
          have hmul : k * (j + 1) = k * j + k := by ring
          have h1 : k * (j + 1) = t + 1 := by omega
          have h2 : k * (j + 1) = k * (j0 + 1) := by rw [h1, hc, hc1]
          have h3 : j + 1 = j0 + 1 := Nat.eq_of_mul_eq_mul_left hk h2
          omega
        simp only [hne, ↓reduceIte]
      · intro hnot
        exact absurd hj0_mem hnot
    rw [hsum_single, mul_one]
  · simp only [hdvd, ↓reduceIte]
    have hzero :
        ∑ j ∈ Finset.range (N + 1), coeff t ((X : ℤ⟦X⟧) ^ (k - 1) * (X ^ k) ^ j) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← pow_mul, ← pow_add, coeff_X_pow]
      have hne : t ≠ k - 1 + k * j := by
        intro heq
        apply hdvd
        refine ⟨j + 1, ?_⟩
        have hmul : k * (j + 1) = k * j + k := by ring
        omega
      simp only [hne, ↓reduceIte]
    rw [hzero, mul_zero]

private theorem coeff_logDerivPartial_lt (q m N : ℕ) {t : ℕ} (ht : t < N) :
    coeff t (logDerivPartial q m N N) = (q : ℤ) ^ ((t + 1) ^ m) := by
  unfold logDerivPartial
  rw [map_sum]
  have hterm :
      ∑ k ∈ Finset.Icc 1 N, coeff t (logTermZ q m N k) =
      ∑ k ∈ Finset.Icc 1 N, (if k ∣ t + 1 then neckArith q m k else 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    exact coeff_logTermZ hk.1 ht
  rw [hterm, ← Finset.sum_filter]
  have hfilt :
      Finset.filter (fun k => k ∣ t + 1) (Finset.Icc 1 N) = (t + 1).divisors := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hdvd⟩
      exact ⟨hdvd, by omega⟩
    · rintro ⟨hdvd, _⟩
      have hk_pos : 1 ≤ k := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hk_le : k ≤ t + 1 := Nat.le_of_dvd (by omega) hdvd
      exact ⟨⟨hk_pos, by omega⟩, hdvd⟩
  rw [hfilt]
  exact sum_neckArith_divisors q m (by omega)

private theorem constantCoeff_logSeries (q m : ℕ) :
    PowerSeries.constantCoeff (logSeries q m) = 0 := by
  simp [logSeries]

private theorem hasSubst_logSeries (q m : ℕ) : HasSubst (logSeries q m) :=
  HasSubst.of_constantCoeff_zero (constantCoeff_logSeries q m)

private theorem coeff_zero_subst_exp (q m : ℕ) :
    coeff 0 (subst (logSeries q m) (exp ℚ)) = 1 := by
  change MvPowerSeries.coeff (Finsupp.single () 0) (subst (logSeries q m) (exp ℚ)) = 1
  rw [PowerSeries.coeff_subst (hasSubst_logSeries q m)]
  rw [finsum_eq_single _ 0]
  · simp [coeff_exp]
  · intro d hd
    change coeff d (exp ℚ) • coeff 0 (logSeries q m ^ d) = 0
    rw [coeff_zero_pow_ring]
    have hc0 : coeff 0 (logSeries q m) = 0 := by
      simp [logSeries, coeff_mk]
    rw [hc0, zero_pow hd, smul_zero]

private theorem coeff_deriv_logSeries (q m t : ℕ) :
    coeff t (PowerSeries.derivative (logSeries q m)) = (q : ℚ) ^ ((t + 1) ^ m) := by
  have hne_nat : t + 1 ≠ 0 := by omega
  rw [coeff_derivative, logSeries, coeff_mk]
  simp only [hne_nat, ↓reduceIte]
  have hne : ((t + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hne_nat
  have hcast : ((t : ℚ) + 1) = ((t + 1 : ℕ) : ℚ) := by push_cast; ring
  rw [hcast]
  exact div_mul_cancel₀ _ hne

private theorem coeff_subst_eq_eulerProd (q m N : ℕ) :
    ∀ n ≤ N,
      coeff n (subst (logSeries q m) (exp ℚ)) =
        ((coeff n (eulerProdPartial q m N N) : ℤ) : ℚ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    intro hk_le
    cases k with
    | zero =>
      rw [coeff_zero_subst_exp, coeff_zero_eulerProdPartial, Int.cast_one]
    | succ t =>
      have ht_lt : t < N := by omega
      set G : ℚ⟦X⟧ := subst (logSeries q m) (exp ℚ)
      set P : ℤ⟦X⟧ := eulerProdPartial q m N N
      set S : ℤ⟦X⟧ := logDerivPartial q m N N
      have hcast_q : ((t : ℚ) + 1) = ((t + 1 : ℕ) : ℚ) := by push_cast; ring
      have hG_deriv : PowerSeries.derivative G = G * PowerSeries.derivative (logSeries q m) := by
        dsimp [G]
        rw [PowerSeries.derivative_subst (hasSubst_logSeries q m), PowerSeries.derivative_exp]
      have hG_coeff :
          coeff (t + 1) G * ((t + 1 : ℕ) : ℚ) =
            coeff t (PowerSeries.derivative (logSeries q m) * G) := by
        have hd := coeff_derivative G t
        rw [hcast_q] at hd
        rw [← hd, hG_deriv, mul_comm]
      have hP_mod : coeff t (dZ P) = coeff t (S * P) :=
        coeff_eq_of_modXNPow (modXNPow_dZ_eulerProdPartial q m N N) ht_lt
      have hP_coeff :
          ((coeff (t + 1) P : ℤ) : ℚ) * ((t + 1 : ℕ) : ℚ) =
            ((coeff t (S * P) : ℤ) : ℚ) := by
        have h1 : coeff t (dZ P) = coeff (t + 1) P * ((t : ℤ) + 1) :=
          coeff_derivative P t
        have h2 : coeff (t + 1) P * ((t : ℤ) + 1) = coeff t (S * P) := by
          rw [← h1, hP_mod]
        have h3 := congrArg (Int.cast : ℤ → ℚ) h2
        push_cast at h3
        rw [hcast_q] at h3
        exact h3
      have hconv_eq :
          coeff t (PowerSeries.derivative (logSeries q m) * G) =
            ((coeff t (S * P) : ℤ) : ℚ) := by
        rw [coeff_mul, coeff_mul, Int.cast_sum]
        refine Finset.sum_congr rfl fun uv huv => ?_
        rw [Finset.mem_antidiagonal] at huv
        have huv1_lt : uv.1 < N := by omega
        have huv2_lt : uv.2 < t + 1 := by omega
        have huv2_le : uv.2 ≤ N := by omega
        rw [Int.cast_mul, coeff_deriv_logSeries, coeff_logDerivPartial_lt q m N huv1_lt,
          Int.cast_pow, Int.cast_natCast, ih uv.2 huv2_lt huv2_le]
      have hmul_eq :
          coeff (t + 1) G * ((t + 1 : ℕ) : ℚ) =
            ((coeff (t + 1) P : ℤ) : ℚ) * ((t + 1 : ℕ) : ℚ) := by
        rw [hG_coeff, hconv_eq, ← hP_coeff]
      have hne : ((t + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_right_cancel₀ hne hmul_eq

end DoldGaussIntegrality

theorem conjecture (q m n : ℕ) : ∃ z : ℤ, coeff n (subst (logSeries q m) (exp ℚ)) = z :=
  ⟨coeff n (eulerProdPartial q m n n), coeff_subst_eq_eulerProd q m n n le_rfl⟩

end OeisA158110

#print axioms OeisA158110.conjecture
