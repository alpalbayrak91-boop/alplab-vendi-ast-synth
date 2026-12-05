/-
AlpLab IS-GUNDEM-02 Upstream FormalConjectures Proof Module 1/3 (2026-12-05)
Target upstream HEAD: google-deepmind/formal-conjectures @ 4cd9f908559b43f5c381bd90efdee87d94377ad2

WHAT THIS FILE PROVES (KANITLANANLAR):
1. `Hilbert17.f_not_sum_of_squares` (`FormalConjectures/HilbertProblems/17.lean`, blob eda79c34f714):
   Motzkin's bivariate polynomial `f = X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 + 1`
   cannot be written as a finite sum of squares in `MvPolynomial (Fin 2) Real`, proved via a
   tie-broken linear half-space functional `phi B u v a b = B^2 * (u*a + v*b) + (B*a + b)`.
2. `OeisA105751.prime_divides_some_term` (`FormalConjectures/OEIS/105751.lean`, blob a9499e222af9):
   For every prime `p`, there exists `n : Nat` with `a n != 0` and `(p : Int) | a n`, where
   `a n = Int.floor ((prod_{k=0}^n (1 + k * I)).im)`, proved via Gaussian-integer conjugation
   modulo `p` and norm positivity `1 <= re(P_n)^2 + im(P_n)^2`.

WHAT THIS FILE DOES NOT PROVE (KANITLANMAYANLAR):
- Does NOT prove Artin's general rational-function theorem `Hilbert17.hilbert_17th_problem` or the
  full `(n, 2d)` classification `Hilbert17.hilbert_17th_problem_poly`.
- Does NOT prove Moll's asymptotic p-adic valuation conjectures `OeisA105751.conjecture` or
  `OeisA105751.conjecture.variants.moll_p_mod_4_eq_1`.
- Uses zero `sorry`, zero `decide` / `native_decide`, and zero proxy definitions.
-/
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

section Hilbert17Section

open Real MvPolynomial

namespace Hilbert17

noncomputable def f : MvPolynomial (Fin 2) ℝ :=
  X 0 ^ 4 * X 1 ^ 2 + X 0 ^ 2 * X 1 ^ 4 - 3 * X 0 ^ 2 * X 1 ^ 2 + 1

private noncomputable def m (a b : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b

private lemma eq_m (d : Fin 2 →₀ ℕ) : d = m (d 0) (d 1) := by
  ext i
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [m]

private lemma m_inj {a₁ b₁ a₂ b₂ : ℕ} : m a₁ b₁ = m a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨ha, hb⟩ ↦ by rw [ha, hb]⟩
  · simpa [m] using congrArg (fun d ↦ d 0) h
  · simpa [m] using congrArg (fun d ↦ d 1) h

private lemma f_eq_monomial :
    f = monomial (m 4 2) 1 + monomial (m 2 4) 1 - monomial (m 2 2) 3 + monomial (m 0 0) 1 := by
  have hX (i : Fin 2) (k : ℕ) : (X i : MvPolynomial (Fin 2) ℝ) ^ k = monomial (Finsupp.single i k) 1 := by
    simp [X_pow_eq_monomial]
  have h3 : (3 : MvPolynomial (Fin 2) ℝ) = monomial 0 3 := rfl
  have h1 : (1 : MvPolynomial (Fin 2) ℝ) = monomial (m 0 0) 1 := by
    have hm0 : m 0 0 = 0 := by simp [m]
    rw [hm0]; rfl
  rw [f, hX 0 4, hX 1 2, hX 0 2, hX 1 4, h3, h1]
  simp only [monomial_mul_monomial, zero_add, mul_one, m]

private def IsMotzkinExp (a b : ℕ) : Prop :=
  (a = 4 ∧ b = 2) ∨ (a = 2 ∧ b = 4) ∨ (a = 2 ∧ b = 2) ∨ (a = 0 ∧ b = 0)

private lemma coeff_f_22 : f.coeff (m 2 2) = -3 := by
  rw [f_eq_monomial]
  simp [m_inj]

private lemma coeff_f_of_not_exp {d : Fin 2 →₀ ℕ} (hd : ¬IsMotzkinExp (d 0) (d 1)) :
    f.coeff d = 0 := by
  rw [eq_m d, f_eq_monomial]
  unfold IsMotzkinExp at hd
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub]
  dsimp
  simp only [coeff_monomial, m_inj]
  split_ifs <;> first | omega | linarith

private lemma int_div_mod_unique {K x₁ y₁ x₂ y₂ : ℤ}
    (hy₁ : 0 ≤ y₁ ∧ y₁ < K) (hy₂ : 0 ≤ y₂ ∧ y₂ < K)
    (h : K * x₁ + y₁ = K * x₂ + y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have hx : x₁ = x₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : K * (x₁ + 1) ≤ K * x₂ := mul_le_mul_of_nonneg_left (by omega) (by omega)
      linarith
    · have : K * (x₂ + 1) ≤ K * x₁ := mul_le_mul_of_nonneg_left (by omega) (by omega)
      linarith
  exact ⟨hx, by subst hx; linarith⟩

private def phi (B u v : ℤ) (a b : ℕ) : ℤ :=
  B ^ 2 * (u * a + v * b) + (B * a + b)

private lemma rem_bounds {B : ℤ} {a b : ℕ} (hB : 1 ≤ B) (hab : (a : ℤ) + b < B) :
    0 ≤ B * a + b ∧ B * a + b < B ^ 2 := by
  have ha : (0 : ℤ) ≤ a := by omega
  have hb : (0 : ℤ) ≤ b := by omega
  exact ⟨by nlinarith, by nlinarith⟩

private lemma phi_inj {B u v : ℤ} {a₁ b₁ a₂ b₂ : ℕ}
    (hB : 1 ≤ B) (h1 : (a₁ : ℤ) + b₁ < B) (h2 : (a₂ : ℤ) + b₂ < B)
    (heq : phi B u v a₁ b₁ = phi B u v a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  obtain ⟨_, hr⟩ := int_div_mod_unique (rem_bounds hB h1) (rem_bounds hB h2) heq
  obtain ⟨ha, hb⟩ := int_div_mod_unique ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hr
  exact ⟨Int.ofNat.inj ha, Int.ofNat.inj hb⟩

private lemma sq_coeff_single {p : MvPolynomial (Fin 2) ℝ} {t : Fin 2 →₀ ℕ}
    (huniq : ∀ x ∈ Finset.antidiagonal (t + t),
      x.1 ∈ p.support → x.2 ∈ p.support → x = (t, t)) :
    (p ^ 2).coeff (t + t) = (p.coeff t) ^ 2 := by
  rw [sq, MvPolynomial.coeff_mul, Finset.sum_eq_single (t, t)]
  · rw [sq]
  · intro x hx hx_ne
    by_contra hnz
    rcases mul_ne_zero_iff.mp hnz with ⟨h1, h2⟩
    exact hx_ne (huniq x hx (mem_support_iff.mpr h1) (mem_support_iff.mpr h2))
  · intro hnot
    exact False.elim (hnot (Finset.mem_antidiagonal.mpr rfl))

private lemma support_halfspace {n : ℕ} {S : Fin n → MvPolynomial (Fin 2) ℝ}
    (hf : f = ∑ i, S i ^ 2) {u v M : ℤ}
    (hexp : ∀ a b : ℕ, IsMotzkinExp a b → u * a + v * b ≤ 2 * M) :
    ∀ i, ∀ d ∈ (S i).support, u * (d 0 : ℤ) + v * (d 1 : ℤ) ≤ M := by
  classical
  intro i₀ d₀ hd₀
  by_contra! hgt
  obtain ⟨U, hU⟩ : ∃ U : Finset (Fin 2 →₀ ℕ), ∀ d, d ∈ U ↔ ∃ i, d ∈ (S i).support :=
    ⟨Finset.univ.biUnion (fun i ↦ (S i).support), fun d ↦ by simp⟩
  have hd₀U : d₀ ∈ U := (hU d₀).mpr ⟨i₀, hd₀⟩
  obtain ⟨B, hB1, hB_bd⟩ : ∃ B : ℤ, 1 ≤ B ∧ ∀ d ∈ U, (d 0 : ℤ) + (d 1 : ℤ) < B := by
    refine ⟨↑(U.sup (fun d ↦ d 0 + d 1)) + 1, by omega, fun d hd ↦ ?_⟩
    have hsup := Finset.le_sup (f := fun x : Fin 2 →₀ ℕ ↦ x 0 + x 1) hd
    omega
  obtain ⟨dm, hdmU, hdm_max⟩ :=
    Finset.exists_max_image U (fun d ↦ phi B u v (d 0) (d 1)) ⟨d₀, hd₀U⟩
  have hW_dm : M + 1 ≤ u * (dm 0 : ℤ) + v * (dm 1 : ℤ) := by
    by_contra! hbad
    have hle := hdm_max d₀ hd₀U
    have ⟨hr0, _⟩ := rem_bounds hB1 (hB_bd d₀ hd₀U)
    have ⟨_, hrm⟩ := rem_bounds hB1 (hB_bd dm hdmU)
    have hBsq : 0 ≤ B ^ 2 := sq_nonneg B
    have hw_le : B ^ 2 * (u * dm 0 + v * dm 1) ≤ B ^ 2 * M :=
      mul_le_mul_of_nonneg_left (by omega) hBsq
    have hw_ge : B ^ 2 * (M + 1) ≤ B ^ 2 * (u * d₀ 0 + v * d₀ 1) :=
      mul_le_mul_of_nonneg_left (by omega) hBsq
    unfold phi at hle
    linarith
  have hcf0 : f.coeff (dm + dm) = 0 := by
    refine coeff_f_of_not_exp (fun hm ↦ ?_)
    have hle := hexp ((dm + dm) 0) ((dm + dm) 1) hm
    simp only [Finsupp.add_apply, Nat.cast_add] at hle
    linarith
  have hsq : ∀ i, (S i ^ 2).coeff (dm + dm) = ((S i).coeff dm) ^ 2 := by
    intro i
    refine sq_coeff_single (fun x hx hx1 hx2 ↦ ?_)
    have hx1U : x.1 ∈ U := (hU x.1).mpr ⟨i, hx1⟩
    have hx2U : x.2 ∈ U := (hU x.2).mpr ⟨i, hx2⟩
    have hx_add := Finset.mem_antidiagonal.mp hx
    have hx0 : (x.1 0 : ℤ) + x.2 0 = 2 * dm 0 := by
      simpa [Finsupp.add_apply, two_mul] using congrArg (fun d ↦ (d 0 : ℤ)) hx_add
    have hx1' : (x.1 1 : ℤ) + x.2 1 = 2 * dm 1 := by
      simpa [Finsupp.add_apply, two_mul] using congrArg (fun d ↦ (d 1 : ℤ)) hx_add
    have hsum : phi B u v (x.1 0) (x.1 1) + phi B u v (x.2 0) (x.2 1) =
        2 * phi B u v (dm 0) (dm 1) := by
      calc phi B u v (x.1 0) (x.1 1) + phi B u v (x.2 0) (x.2 1)
          = (B ^ 2 * u + B) * ((x.1 0 : ℤ) + x.2 0) +
            (B ^ 2 * v + 1) * ((x.1 1 : ℤ) + x.2 1) := by unfold phi; ring
        _ = (B ^ 2 * u + B) * (2 * dm 0) + (B ^ 2 * v + 1) * (2 * dm 1) := by rw [hx0, hx1']
        _ = 2 * phi B u v (dm 0) (dm 1) := by unfold phi; ring
    have heq1 : phi B u v (x.1 0) (x.1 1) = phi B u v (dm 0) (dm 1) := by
      linarith [hdm_max x.1 hx1U, hdm_max x.2 hx2U]
    obtain ⟨ha, hb⟩ := phi_inj hB1 (hB_bd x.1 hx1U) (hB_bd dm hdmU) heq1
    have hx1_eq : x.1 = dm := by rw [eq_m x.1, eq_m dm, ha, hb]
    have hx2_eq : x.2 = dm := by rw [eq_m x.2, eq_m dm]; congr 1 <;> omega
    exact Prod.ext hx1_eq hx2_eq
  obtain ⟨i₁, hi₁⟩ := (hU dm).mp hdmU
  have hsum_zero : ∑ i, ((S i).coeff dm) ^ 2 = 0 := by
    have h1 := congrArg (fun q ↦ q.coeff (dm + dm)) hf
    rw [hcf0, coeff_sum] at h1
    simpa [hsq] using h1.symm
  have hpos : 0 < ((S i₁).coeff dm) ^ 2 := sq_pos_of_ne_zero (mem_support_iff.mp hi₁)
  have hle_sum := Finset.single_le_sum (fun i _ ↦ sq_nonneg ((S i).coeff dm)) (Finset.mem_univ i₁)
  linarith

set_option linter.unusedVariables false in
theorem f_not_sum_of_squares :
    ¬∃ (n : ℕ) (hn : 0 < n) (S : Fin n → MvPolynomial (Fin 2) ℝ), f = ∑ i, S i ^ 2 := by
  rintro ⟨n, _, S, hf⟩
  have hb1 := support_halfspace hf (u := 1) (v := 1) (M := 3) (by unfold IsMotzkinExp; omega)
  have hb2 := support_halfspace hf (u := 1) (v := -2) (M := 0) (by unfold IsMotzkinExp; omega)
  have hb3 := support_halfspace hf (u := -2) (v := 1) (M := 0) (by unfold IsMotzkinExp; omega)
  have hm22 : m 1 1 + m 1 1 = m 2 2 := by
    ext j; rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> simp [m]
  have hsq22 : ∀ i, (S i ^ 2).coeff (m 2 2) = ((S i).coeff (m 1 1)) ^ 2 := by
    intro i
    rw [← hm22]
    refine sq_coeff_single (fun x hx hx1 hx2 ↦ ?_)
    have h_add := Finset.mem_antidiagonal.mp hx
    have hx0 : x.1 0 + x.2 0 = 2 := by simpa [hm22, m] using congrArg (fun d ↦ d 0) h_add
    have hx1' : x.1 1 + x.2 1 = 2 := by simpa [hm22, m] using congrArg (fun d ↦ d 1) h_add
    have h1a := hb1 i x.1 hx1
    have h1b := hb2 i x.1 hx1
    have h1c := hb3 i x.1 hx1
    have h2a := hb1 i x.2 hx2
    have h2b := hb2 i x.2 hx2
    have h2c := hb3 i x.2 hx2
    have e1 : x.1 = m 1 1 := by rw [eq_m x.1]; congr 1 <;> omega
    have e2 : x.2 = m 1 1 := by rw [eq_m x.2]; congr 1 <;> omega
    exact Prod.ext e1 e2
  have h22 := congrArg (fun q ↦ q.coeff (m 2 2)) hf
  rw [coeff_f_22, coeff_sum] at h22
  simp only [hsq22] at h22
  linarith [Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg ((S i).coeff (m 1 1)))]

end Hilbert17

end Hilbert17Section

section OeisSection

open Complex Nat

namespace OeisA105751

noncomputable def a (n : ℕ) : ℤ :=
  let productTerm (k : ℕ) : ℂ := 1 + (k : ℂ) * I
  Int.floor (((Finset.range (n + 1)).prod productTerm).im)

@[ext]
private structure GI where
  re : ℤ
  im : ℤ

private instance : One GI := ⟨⟨1, 0⟩⟩
private instance : Mul GI := ⟨fun u v ↦ ⟨u.re * v.re - u.im * v.im, u.re * v.im + u.im * v.re⟩⟩

@[simp] private lemma GI_one_re : (1 : GI).re = 1 := rfl
@[simp] private lemma GI_one_im : (1 : GI).im = 0 := rfl
@[simp] private lemma GI_mul_re (u v : GI) : (u * v).re = u.re * v.re - u.im * v.im := rfl
@[simp] private lemma GI_mul_im (u v : GI) : (u * v).im = u.re * v.im + u.im * v.re := rfl

private instance : CommMonoid GI where
  mul := (· * ·)
  one := 1
  mul_assoc u v w := by ext <;> simp <;> ring
  one_mul u := by ext <;> simp
  mul_one u := by ext <;> simp
  mul_comm u v := by ext <;> simp <;> ring

private def conjG (u : GI) : GI := ⟨u.re, -u.im⟩

private lemma conjG_prod {α : Type*} (s : Finset α) (f : α → GI) :
    conjG (∏ x ∈ s, f x) = ∏ x ∈ s, conjG (f x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    ext <;> simp [conjG]
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, ← ih]
    ext
    · simp [conjG]
    · simp [conjG]; ring

private noncomputable def toC (u : GI) : ℂ := (u.re : ℂ) + (u.im : ℂ) * I

private lemma toC_prod (n : ℕ) :
    (Finset.range n).prod (fun k : ℕ ↦ (1 : ℂ) + (k : ℂ) * I) =
      toC ((Finset.range n).prod (fun k : ℕ ↦ (⟨1, (k : ℤ)⟩ : GI))) := by
  induction n with
  | zero =>
    simp [toC]
  | succ m ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ, ih]
    set u := (Finset.range m).prod (fun k : ℕ ↦ (⟨1, (k : ℤ)⟩ : GI))
    simp only [toC, GI_mul_re, GI_mul_im]
    push_cast
    linear_combination ((u.im : ℂ) * (m : ℂ)) * Complex.I_sq

private def P (n : ℕ) : GI :=
  (Finset.range (n + 1)).prod (fun k : ℕ ↦ ⟨1, (k : ℤ)⟩)

private lemma a_eq_P_im (n : ℕ) : a n = (P n).im := by
  unfold a P
  dsimp only
  rw [toC_prod (n + 1)]
  have him : (toC ((Finset.range (n + 1)).prod (fun k : ℕ ↦ (⟨1, (k : ℤ)⟩ : GI)))).im =
      (((Finset.range (n + 1)).prod (fun k : ℕ ↦ (⟨1, (k : ℤ)⟩ : GI))).im : ℝ) := by
    simp [toC]
  rw [him, Int.floor_intCast]

private lemma P_norm_pos (n : ℕ) : 1 ≤ (P n).re ^ 2 + (P n).im ^ 2 := by
  unfold P
  induction n with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.prod_range_succ]
    set u := (Finset.range (m + 1)).prod (fun k : ℕ ↦ (⟨1, (k : ℤ)⟩ : GI))
    simp only [GI_mul_re, GI_mul_im]
    have h_id : (u.re * 1 - u.im * (m + 1 : ℕ)) ^ 2 + (u.re * (m + 1 : ℕ) + u.im * 1) ^ 2 =
        (u.re ^ 2 + u.im ^ 2) * (1 + ((m + 1 : ℕ) : ℤ) ^ 2) := by ring
    rw [h_id]
    have h1 : (1 : ℤ) ≤ 1 + ((m + 1 : ℕ) : ℤ) ^ 2 := by
      have : (0 : ℤ) ≤ ((m + 1 : ℕ) : ℤ) ^ 2 := sq_nonneg _
      omega
    calc (1 : ℤ) = 1 * 1 := by ring
      _ ≤ (u.re ^ 2 + u.im ^ 2) * (1 + ((m + 1 : ℕ) : ℤ) ^ 2) :=
        mul_le_mul ih h1 (by omega) (by omega)

private def CongP (p : ℤ) (u v : GI) : Prop :=
  p ∣ (u.re - v.re) ∧ p ∣ (u.im - v.im)

private lemma congP_mul {p : ℤ} {u₁ v₁ u₂ v₂ : GI}
    (h1 : CongP p u₁ v₁) (h2 : CongP p u₂ v₂) : CongP p (u₁ * u₂) (v₁ * v₂) := by
  rcases h1 with ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩
  rcases h2 with ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩
  refine ⟨⟨a1 * u₂.re + v₁.re * a2 - b1 * u₂.im - v₁.im * b2, ?_⟩,
          ⟨a1 * u₂.im + v₁.re * b2 + b1 * u₂.re + v₁.im * a2, ?_⟩⟩
  · simp only [GI_mul_re]
    linear_combination u₂.re * ha1 + v₁.re * ha2 - u₂.im * hb1 - v₁.im * hb2
  · simp only [GI_mul_im]
    linear_combination u₂.im * ha1 + v₁.re * hb2 + u₂.re * hb1 + v₁.im * ha2

private lemma congP_prod {α : Type*} (p : ℤ) (s : Finset α) (f g : α → GI)
    (h : ∀ x ∈ s, CongP p (f x) (g x)) : CongP p (∏ x ∈ s, f x) (∏ x ∈ s, g x) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨by simp, by simp⟩
  | @insert x t hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    exact congP_mul (h x (Finset.mem_insert_self x t))
      (ih (fun y hy ↦ h y (Finset.mem_insert_of_mem hy)))

theorem prime_divides_some_term (p : ℕ) (hp : p.Prime) :
    ∃ n : ℕ, a n ≠ 0 ∧ (p : ℤ) ∣ a n := by
  by_cases hp2 : p = 2
  · subst hp2
    have hP4 : (P 4).im = -40 := by
      unfold P
      have hr : Finset.range 5 = {0, 1, 2, 3, 4} := by
        ext x
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        omega
      rw [hr]
      norm_num
    refine ⟨4, ?_, ?_⟩
    · rw [a_eq_P_im, hP4]; norm_num
    · rw [a_eq_P_im, hP4]; exact ⟨-20, by norm_num⟩
  · have hp_ge3 : 3 ≤ p := by
      have := hp.two_le
      omega
    have h_range_eq : Finset.range ((p - 1) + 1) = insert 0 (Finset.Icc 1 (p - 1)) := by
      ext x
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    have hP_pm1 : P (p - 1) = ∏ k ∈ Finset.Icc 1 (p - 1), (⟨1, (k : ℤ)⟩ : GI) := by
      unfold P
      rw [h_range_eq, Finset.prod_insert (by simp)]
      change (1 : GI) * _ = _
      rw [one_mul]
    have h_conj_cong : CongP (p : ℤ) (conjG (P (p - 1)))
        (∏ k ∈ Finset.Icc 1 (p - 1), (⟨1, ((p - k : ℕ) : ℤ)⟩ : GI)) := by
      rw [hP_pm1, conjG_prod]
      refine congP_prod (p : ℤ) (Finset.Icc 1 (p - 1)) _ _ fun k hk ↦ ?_
      rw [Finset.mem_Icc] at hk
      refine ⟨by simp [conjG], ?_⟩
      simp only [conjG]
      refine ⟨-1, ?_⟩
      have hsub : ((p - k : ℕ) : ℤ) = (p : ℤ) - (k : ℤ) := Int.ofNat_sub (by omega)
      rw [hsub]
      ring
    have h_bij : (∏ k ∈ Finset.Icc 1 (p - 1), (⟨1, ((p - k : ℕ) : ℤ)⟩ : GI)) = P (p - 1) := by
      rw [hP_pm1]
      refine Finset.prod_bij (fun k _ ↦ p - k) ?_ ?_ ?_ ?_
      · intro k hk
        rw [Finset.mem_Icc] at hk ⊢
        omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rw [Finset.mem_Icc] at hk₁ hk₂
        omega
      · intro j hj
        rw [Finset.mem_Icc] at hj
        exact ⟨p - j, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro _ _
        rfl
    rw [h_bij] at h_conj_cong
    have hp_dvd_two_im : (p : ℤ) ∣ 2 * (P (p - 1)).im := by
      rcases h_conj_cong.2 with ⟨c, hc⟩
      simp only [conjG] at hc
      refine ⟨-c, ?_⟩
      linarith
    have hp_dvd_apm1 : (p : ℤ) ∣ a (p - 1) := by
      rw [a_eq_P_im]
      have h_nat : p ∣ 2 * ((P (p - 1)).im).natAbs := by
        rcases hp_dvd_two_im with ⟨d, hd⟩
        refine ⟨d.natAbs, ?_⟩
        have h_abs := congrArg Int.natAbs hd
        simpa [Int.natAbs_mul] using h_abs
      have hnot_p2 : ¬ p ∣ 2 := by
        intro hd
        have := Nat.le_of_dvd (by omega) hd
        omega
      have h_abs_dvd : p ∣ ((P (p - 1)).im).natAbs :=
        (hp.coprime_iff_not_dvd.mpr hnot_p2).dvd_of_dvd_mul_left h_nat
      exact Int.natCast_dvd.mpr h_abs_dvd
    have hP_p : P p = P (p - 1) * ⟨1, (p : ℤ)⟩ := by
      unfold P
      have h_eq : p + 1 = (p - 1 + 1) + 1 := by omega
      have h_eq2 : p - 1 + 1 = p := by omega
      rw [h_eq, Finset.prod_range_succ, h_eq2]
    have ha_p_eq : a p = a (p - 1) + (p : ℤ) * (P (p - 1)).re := by
      rw [a_eq_P_im p, a_eq_P_im (p - 1), hP_p, GI_mul_im]
      ring
    have hp_dvd_ap : (p : ℤ) ∣ a p := by
      rw [ha_p_eq]
      exact dvd_add hp_dvd_apm1 (dvd_mul_right (p : ℤ) _)
    by_cases h_nz : a (p - 1) ≠ 0
    · exact ⟨p - 1, h_nz, hp_dvd_apm1⟩
    · push Not at h_nz
      refine ⟨p, ?_, hp_dvd_ap⟩
      intro hap0
      rw [h_nz, zero_add] at ha_p_eq
      rw [ha_p_eq] at hap0
      have hpz_ne : (p : ℤ) ≠ 0 := by omega
      have hre0 : (P (p - 1)).re = 0 := (mul_eq_zero.mp hap0).resolve_left hpz_ne
      have him0 : (P (p - 1)).im = 0 := by rwa [← a_eq_P_im]
      have hnorm := P_norm_pos (p - 1)
      rw [hre0, him0] at hnorm
      norm_num at hnorm

end OeisA105751

end OeisSection

#print axioms Hilbert17.f_not_sum_of_squares
#print axioms OeisA105751.prime_divides_some_term
