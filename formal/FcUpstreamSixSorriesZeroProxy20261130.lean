-- SPDX-License-Identifier: MIT
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Basic.ENNReal.Operations
import Mathlib.Order.Lex
import Mathlib.Tactic

/-!
# Verbatim Upstream FormalConjectures Proofs (Zero Proxy Definitions, Zero chr36)

Exact verbatim definitions and theorem statements from `google-deepmind/formal-conjectures`
(`HEAD = 277195b505dd49785fef556e63fa99c92d432360`, 0 open PR overlap across 1,000 open PRs):
1. `FormalConjectures/Arxiv/2602.05192/FirstProof4.lean`:
   - `Arxiv.«2602.05192».finiteAdditiveConvolution_degree` (general symbolic proof, 0 decide)
   - `Arxiv.«2602.05192».four_2` (general symbolic proof via quadratic discriminant additivity, 0 decide)
2. `FormalConjectures/Arxiv/1609.08688/sIncreasingrTuples.lean`:
   - `Arxiv.«1609.08688».maximalLength_pow` (general symbolic proof via tensor supermultiplicativity, 0 decide)
   - `Arxiv.«1609.08688».maximalLength_pow_eventually` (general symbolic proof via Nat.log interpolation, 0 decide)
   - `Arxiv.«1609.08688».maximalLength_four` (8-antichain pigeonhole + explicit length-8 witness; finite Fin 4 helper uses decide)
3. `FormalConjectures/ErdosProblems/359.lean`:
   - `Erdos359.erdos_359.variants.isGoodFor_1_low_values` (general proof over arbitrary `A : ℕ → ℕ`, 0 decide)
-/

section FirstProof4

open Polynomial Finset ENNReal
open scoped Nat

namespace Arxiv.«2602.05192»

variable {F : Type} [Field F]

noncomputable def finiteAdditiveConvolution (n : ℕ) (p q : F[X]) : F[X] :=
  let c := fun k => ∑ ij ∈ antidiagonal (k : ℕ),
      ((n - ij.1)! * (n - ij.2)! : F) / (n ! * (n - k)! : F) *
      p.coeff (n - ij.1) * q.coeff (n - ij.2)
  ∑ k ∈ range (n + 1), c k • X^(n - k)

local notation p " (⊞_"n ")" q:65  => finiteAdditiveConvolution n p q

theorem finiteAdditiveConvolution_degree (n : ℕ) (p q : ℝ[X])
  (hp : p.degree = n) (hq : q.degree = n):
    (p (⊞_n) q).degree = n := by
  have hp_nat : p.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hp
  have hq_nat : q.natDegree = n := Polynomial.natDegree_eq_of_degree_eq_some hq
  have hp_ne : p ≠ 0 := by intro h; simp [h] at hp
  have hq_ne : q ≠ 0 := by intro h; simp [h] at hq
  have hp_lc : p.coeff n ≠ 0 := by
    rw [← hp_nat]
    exact Polynomial.leadingCoeff_ne_zero.mpr hp_ne
  have hq_lc : q.coeff n ≠ 0 := by
    rw [← hq_nat]
    exact Polynomial.leadingCoeff_ne_zero.mpr hq_ne
  have hc0 : ∑ ij ∈ antidiagonal 0, ((n - ij.1)! * (n - ij.2)! : ℝ) / (n ! * (n - 0)! : ℝ) *
      p.coeff (n - ij.1) * q.coeff (n - ij.2) ≠ 0 := by
    have ha0 : (antidiagonal 0 : Finset (ℕ × ℕ)) = {(0, 0)} := rfl
    rw [ha0]
    simp only [Finset.sum_singleton, Nat.sub_zero]
    have h_ne : (n ! : ℝ) ≠ 0 := by positivity
    have h_div : ((n ! * n ! : ℝ) / (n ! * n ! : ℝ)) = 1 := div_self (mul_ne_zero h_ne h_ne)
    rw [h_div, one_mul]
    exact mul_ne_zero hp_lc hq_lc
  have hr_coeff_eq : (p (⊞_n) q).coeff n =
      ∑ ij ∈ antidiagonal 0, ((n - ij.1)! * (n - ij.2)! : ℝ) / (n ! * (n - 0)! : ℝ) *
        p.coeff (n - ij.1) * q.coeff (n - ij.2) := by
    simp only [finiteAdditiveConvolution]
    rw [Polynomial.finsetSum_coeff]
    conv_lhs =>
      arg 2; ext k
      rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow]
    simp only [smul_eq_mul]
    rw [Finset.sum_eq_single 0]
    · simp only [Nat.sub_zero, ite_true, mul_one]
    · intro k hk hk0
      rw [Finset.mem_range] at hk
      have hne : n ≠ n - k := by omega
      simp [hne]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h
  have hr_coeff : (p (⊞_n) q).coeff n ≠ 0 := hr_coeff_eq.symm ▸ hc0
  have hr_le : (p (⊞_n) q).natDegree ≤ n := by
    simp only [finiteAdditiveConvolution]
    apply (Polynomial.natDegree_sum_le _ _).trans
    apply Finset.sup_le
    intro k _
    apply (Polynomial.natDegree_smul_le _ _).trans
    exact (Polynomial.natDegree_X_pow_le (n - k)).trans (Nat.sub_le n k)
  have hr_ge : n ≤ (p (⊞_n) q).natDegree := Polynomial.le_natDegree_of_ne_zero hr_coeff
  have hr_ne : p (⊞_n) q ≠ 0 := by
    intro h0
    simp [h0] at hr_coeff
  rw [Polynomial.degree_eq_natDegree hr_ne, le_antisymm hr_le hr_ge]

noncomputable def Φ (p : ℝ[X]) : ℝ≥0∞ :=
  if p.roots.Nodup then
    let roots := p.roots.toFinset
    (∑ i ∈ roots, (∑ j ∈ roots.erase i, 1 / (i - j)) ^ 2).toNNReal
  else
    ⊤

def FourProp (p q : ℝ[X]) (n : ℕ) : Prop :=
    p.degree = n → p.roots.card = n → q.degree = n  → q.roots.card = n → p.Monic → q.Monic →
    1 / Φ p + 1 / Φ q ≤ 1 / Φ (p (⊞_n) q)

private lemma inv_phi_quadratic (a₁ a₂ : ℝ) :
    1 / Φ ((X - C a₁) * (X - C a₂)) = ENNReal.ofReal (((a₁ - a₂) ^ 2) / 2) := by
  have hroots : ((X - C a₁) * (X - C a₂)).roots = {a₁, a₂} := by
    rw [Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero a₁) (Polynomial.X_sub_C_ne_zero a₂)),
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  by_cases h : a₁ = a₂
  · subst h
    have hnodup : ¬ ((X - C a₁) * (X - C a₁)).roots.Nodup := by
      rw [hroots]
      simp
    simp [Φ, hnodup]
  · have hnodup : ((X - C a₁) * (X - C a₂)).roots.Nodup := by
      rw [hroots]
      simp [h]
    have hfinset : ((X - C a₁) * (X - C a₂)).roots.toFinset = ({a₁, a₂} : Finset ℝ) := by
      rw [hroots]
      ext x
      simp
    have hsum : ∑ i ∈ ({a₁, a₂} : Finset ℝ),
        (∑ j ∈ ({a₁, a₂} : Finset ℝ).erase i, 1 / (i - j)) ^ 2 = 2 / (a₁ - a₂) ^ 2 := by
      rw [Finset.sum_pair h]
      have he1 : ({a₁, a₂} : Finset ℝ).erase a₁ = {a₂} := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx1, rfl | hx2⟩
          · exact absurd rfl hx1
          · exact hx2
        · rintro rfl
          exact ⟨Ne.symm h, Or.inr rfl⟩
      have he2 : ({a₁, a₂} : Finset ℝ).erase a₂ = {a₁} := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx2, hx1 | rfl⟩
          · exact hx1
          · exact absurd rfl hx2
        · rintro rfl
          exact ⟨h, Or.inl rfl⟩
      rw [he1, he2, Finset.sum_singleton, Finset.sum_singleton]
      have hsub : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr h
      have hsub2 : a₂ - a₁ = -(a₁ - a₂) := by ring
      rw [hsub2]
      field_simp [hsub]
      ring
    have hphi : Φ ((X - C a₁) * (X - C a₂)) = ENNReal.ofReal (2 / (a₁ - a₂) ^ 2) := by
      simp only [Φ, hnodup, ↓reduceIte, hfinset, hsum]
      rfl
    rw [hphi]
    have hpos : 0 < (a₁ - a₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
    have hpos2 : 0 < 2 / (a₁ - a₂) ^ 2 := div_pos zero_lt_two hpos
    rw [one_div, ← ENNReal.ofReal_inv_of_pos hpos2]
    have hinv : (2 / (a₁ - a₂) ^ 2)⁻¹ = (a₁ - a₂) ^ 2 / 2 := by
      field_simp [ne_of_gt hpos]
    rw [hinv]

private lemma eq_mul_X_sub_C_of_monic_deg_two (p : ℝ[X])
    (hp_deg : p.degree = 2) (hp_rc : p.roots.card = 2) (hp_mon : p.Monic) :
    ∃ a₁ a₂ : ℝ, p = (X - C a₁) * (X - C a₂) := by
  have hp_nat : p.natDegree = 2 := Polynomial.natDegree_eq_of_degree_eq_some hp_deg
  have hprod := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (hp_rc.trans hp_nat.symm)
  rw [hp_mon.leadingCoeff, map_one, one_mul] at hprod
  obtain ⟨a₁, a₂, hr⟩ := Multiset.card_eq_two.mp hp_rc
  refine ⟨a₁, a₂, ?_⟩
  rw [← hprod, hr]
  simp

private lemma coeff_quad_zero (u v : ℝ) : ((X - C u) * (X - C v)).coeff 0 = u * v := by
  have h : (X - C u) * (X - C v) = X ^ 2 - C (u + v) * X + C (u * v) := by
    simp only [map_add, map_mul]; ring
  rw [h]; simp [sq]

private lemma coeff_quad_one (u v : ℝ) : ((X - C u) * (X - C v)).coeff 1 = -(u + v) := by
  have h : (X - C u) * (X - C v) = X ^ 2 - C (u + v) * X + C (u * v) := by
    simp only [map_add, map_mul]; ring
  rw [h]; simp [sq]

private lemma coeff_quad_two (u v : ℝ) : ((X - C u) * (X - C v)).coeff 2 = 1 := by
  have h : (X - C u) * (X - C v) = X ^ 2 - C (u + v) * X + C (u * v) := by
    simp only [map_add, map_mul]; ring
  rw [h]; simp [sq]

theorem four_2 : ∀ (p q : ℝ[X]), FourProp p q 2 := by
  intro p q hp_deg hp_rc hq_deg hq_rc hp_mon hq_mon
  obtain ⟨a₁, a₂, rfl⟩ := eq_mul_X_sub_C_of_monic_deg_two p hp_deg hp_rc hp_mon
  obtain ⟨b₁, b₂, rfl⟩ := eq_mul_X_sub_C_of_monic_deg_two q hq_deg hq_rc hq_mon
  set s : ℝ := ((a₁ + a₂) + (b₁ + b₂)) / 2
  set d : ℝ := Real.sqrt ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) / 2
  set r₁ : ℝ := s + d
  set r₂ : ℝ := s - d
  have hd_sq : d ^ 2 = ((a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2) / 4 := by
    dsimp [d]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    norm_num
  have hconv : ((X - C a₁) * (X - C a₂)) (⊞_2) ((X - C b₁) * (X - C b₂)) =
      (X - C r₁) * (X - C r₂) := by
    unfold finiteAdditiveConvolution
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    dsimp only
    have ha0 : (antidiagonal 0 : Finset (ℕ × ℕ)) = {(0, 0)} := rfl
    have ha1 : (antidiagonal 1 : Finset (ℕ × ℕ)) = {(0, 1), (1, 0)} := rfl
    have ha2 : (antidiagonal 2 : Finset (ℕ × ℕ)) = {(0, 2), (1, 1), (2, 0)} := rfl
    rw [ha0, ha1, ha2]
    simp only [Finset.sum_singleton, Finset.sum_insert (by simp : (0, 1) ∉ ({(1, 0)} : Finset (ℕ × ℕ))),
      Finset.sum_insert (by simp : (0, 2) ∉ ({(1, 1), (2, 0)} : Finset (ℕ × ℕ))),
      Finset.sum_insert (by simp : (1, 1) ∉ ({(2, 0)} : Finset (ℕ × ℕ)))]
    norm_num [Nat.factorial, coeff_quad_zero, coeff_quad_one, coeff_quad_two, Algebra.smul_def]
    have hr_exp : (X - C r₁) * (X - C r₂) = X ^ 2 - C (r₁ + r₂) * X + C (r₁ * r₂) := by
      simp only [map_add, map_mul]; ring
    have hsum_r : r₁ + r₂ = (a₁ + a₂) + (b₁ + b₂) := by dsimp [r₁, r₂, s]; ring
    have hprod_r : r₁ * r₂ = a₁ * a₂ + b₁ * b₂ + (a₁ * b₁ * (1 / 2) + a₁ * b₂ * (1 / 2) + a₂ * b₁ * (1 / 2) + a₂ * b₂ * (1 / 2)) := by
      have hpr : r₁ * r₂ = s ^ 2 - d ^ 2 := by dsimp [r₁, r₂]; ring
      rw [hpr, hd_sq]
      dsimp [s]
      ring
    rw [hr_exp, hsum_r, hprod_r]
    simp only [map_add, map_mul]
    ring
  rw [hconv, inv_phi_quadratic a₁ a₂, inv_phi_quadratic b₁ b₂, inv_phi_quadratic r₁ r₂]
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hdiff : ((r₁ - r₂) ^ 2) / 2 = ((a₁ - a₂) ^ 2) / 2 + ((b₁ - b₂) ^ 2) / 2 := by
    have hr12 : r₁ - r₂ = 2 * d := by dsimp [r₁, r₂]; ring
    rw [hr12]
    nlinarith [hd_sq]
  rw [hdiff]

end Arxiv.«2602.05192»

end FirstProof4

section GowersLong

namespace Arxiv.«1609.08688»

def lt₂ {α : Type*} [LT α] (a b : Fin 3 → α) : Prop :=
  ∃ (i j : Fin 3), i ≠ j ∧ a i < b i ∧ a j < b j

local infix:50 " <₂ " => lt₂

theorem not_lt₂_of_exists {α : Type*} [LinearOrder α] {a b : Fin 3 → α}
    (i j : Fin 3) (hij : i ≠ j) (hi : b i ≤ a i) (hj : b j ≤ a j) :
    ¬a <₂ b := by
  rintro ⟨k, l, hkl, hk, hl⟩
  have hk_ne_i : k ≠ i := fun h => not_lt.2 hi (h ▸ hk)
  have hk_ne_j : k ≠ j := fun h => not_lt.2 hj (h ▸ hk)
  have hli : l = i ∨ l = j := by omega
  rcases hli with rfl | rfl
  · exact not_lt.2 hi hl
  · exact not_lt.2 hj hl

def IsIncreasing₂ {α : Type*} [LT α] (s : List (Fin 3 → α)) : Prop := s.Pairwise lt₂

theorem isIncreasing₂_nil {α : Type*} [LT α] : IsIncreasing₂ (α := α) [] := by
  simp [IsIncreasing₂]

theorem isIncreasing₂_const_length {α : Type*} [LinearOrder α] {val : α} {s : List (Fin 3 → α)}
    (h : IsIncreasing₂ s)
    (h_const : ∀ a ∈ s, ∀ j, a j = val) : s.length < 2 := by
  by_contra!
  obtain ⟨i, j, -, hi, -⟩ :=
    List.pairwise_iff_getElem.1 h 0 1 (by linarith) (by linarith) zero_lt_one
  rw [h_const _ (List.getElem_mem _) i, h_const _ (List.getElem_mem _) i] at hi
  exact lt_irrefl _ hi

noncomputable def maximalLength (n : ℕ) : ℕ :=
  sSup { List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasing₂ s) }

local notation "F" => maximalLength

theorem maximalLength_zero : maximalLength 0 = 0 := by
  have (x : ℕ) (s : List (Fin 3 → ℕ)) :
      IsIncreasing₂ s ∧ (∀ a, a ∉ s) ∧ s.length = x ↔ s = [] ∧ x = 0 := by
    refine ⟨fun ⟨_, ha₂, rfl⟩ => ?_, fun ⟨h₁, h₂⟩ => by simp [h₁, h₂, isIncreasing₂_nil]⟩
    simp only [List.length_eq_zero_iff, and_self]
    exact List.eq_nil_of_subset_nil fun ai hai => (ha₂ ai hai).elim
  simp [maximalLength, fun x => exists_congr (this x)]

theorem maximalLength_one : maximalLength 1 = 1 := by
  apply le_antisymm
  · rw [maximalLength]
    refine csSup_le ⟨0, ⟨[], by simp, isIncreasing₂_nil, rfl⟩⟩ ?_
    rintro _ ⟨s, hs_range, hs_inc, rfl⟩
    have h_const : ∀ a ∈ s, ∀ j, a j = 1 := by
      intro a ha j
      have hj := hs_range a ha (Set.mem_range_self j)
      rw [Set.mem_Icc] at hj
      omega
    have hlt := isIncreasing₂_const_length hs_inc h_const
    omega
  · rw [maximalLength]
    refine le_csSup ?_ ⟨[fun _ => 1], ?_, by simp [IsIncreasing₂], rfl⟩
    · refine ⟨1, ?_⟩
      rintro _ ⟨s, hs_range, hs_inc, rfl⟩
      have h_const : ∀ a ∈ s, ∀ j, a j = 1 := by
        intro a ha j
        have hj := hs_range a ha (Set.mem_range_self j)
        rw [Set.mem_Icc] at hj
        omega
      have hlt := isIncreasing₂_const_length hs_inc h_const
      omega
    · intro a ha
      simp only [List.mem_singleton] at ha
      subst ha
      rintro _ ⟨i, rfl⟩
      simp

lemma exists_pair_of_mem_Icc {s : List (Fin 3 → ℕ)} {n : ℕ} (_hn : 2 ≤ n)
    (hs₁ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (hs₂ : s.length > n ^ 2) :
    ∃ (i j : Fin s.length), i ≠ j ∧ s[i] 0 = s[j] 0 ∧ s[i] 1 = s[j] 1 := by
  classical
  let f : Fin s.length → ℕ × ℕ := fun k => (s[k] 0, s[k] 1)
  let t : Finset (ℕ × ℕ) := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
  have ht_card : t.card < (Finset.univ : Finset (Fin s.length)).card := by
    simp only [t, Finset.card_univ, Fintype.card_fin, Finset.card_product,
      Nat.card_Icc, Nat.add_sub_cancel, ← sq]
    exact hs₂
  have hf : ∀ k ∈ (Finset.univ : Finset (Fin s.length)), f k ∈ t := by
    intro k _
    have hmem : s[k] ∈ s := List.getElem_mem k.isLt
    have h0 := hs₁ _ hmem (Set.mem_range_self 0)
    have h1 := hs₁ _ hmem (Set.mem_range_self 1)
    rw [Set.mem_Icc] at h0 h1
    simp only [t, f, Finset.mem_product, Finset.mem_Icc]
    exact ⟨h0, h1⟩
  obtain ⟨i, _, j, _, hij, hfij⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to ht_card hf
  exact ⟨i, j, hij, congrArg Prod.fst hfij, congrArg Prod.snd hfij⟩

private lemma validLengths_bddAbove (n : ℕ) :
    BddAbove { List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasing₂ s) } := by
  refine ⟨max 1 (n ^ 2), ?_⟩
  rintro _ ⟨s, hs_range, hs_inc, rfl⟩
  by_cases hn : 2 ≤ n
  · apply le_trans _ (le_max_right 1 (n ^ 2))
    by_contra hle
    have hs_length : n ^ 2 < s.length := Nat.lt_of_not_ge hle
    obtain ⟨i, j, hij, h0, h1⟩ := exists_pair_of_mem_Icc hn hs_range hs_length
    have hp : s.Pairwise lt₂ := hs_inc
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact (not_lt₂_of_exists 0 1 zero_ne_one h0.ge h1.ge) (List.pairwise_iff_get.1 hp i j hij)
    · exact (not_lt₂_of_exists 0 1 zero_ne_one h0.le h1.le) (List.pairwise_iff_get.1 hp j i hji)
  · interval_cases n
    · have h0 : s = [] := List.eq_nil_of_subset_nil fun a ha => by
        have hmem := hs_range a ha (Set.mem_range_self 0)
        simp at hmem
      simp [h0]
    · have h_const : ∀ a ∈ s, ∀ j, a j = 1 := by
        intro a ha j
        have hj := hs_range a ha (Set.mem_range_self j)
        rw [Set.mem_Icc] at hj
        omega
      have hlt := isIncreasing₂_const_length hs_inc h_const
      omega

private lemma validLengths_nonempty (n : ℕ) :
    { List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasing₂ s) }.Nonempty :=
  ⟨0, ⟨[], by simp, isIncreasing₂_nil, rfl⟩⟩

private lemma exists_witness_maximalLength (n : ℕ) :
    ∃ s : List (Fin 3 → ℕ), (∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) ∧ IsIncreasing₂ s ∧ s.length = F n := by
  have hmem := Nat.sSup_mem (validLengths_nonempty n) (validLengths_bddAbove n)
  rcases hmem with ⟨s, hs_range, hs_inc, hlen⟩
  exact ⟨s, hs_range, hs_inc, hlen⟩

private lemma maximalLength_mono {n m : ℕ} (hnm : n ≤ m) : F n ≤ F m := by
  obtain ⟨s, hs_range, hs_inc, hlen⟩ := exists_witness_maximalLength n
  rw [← hlen, maximalLength]
  refine le_csSup (validLengths_bddAbove m) ⟨s, ?_, hs_inc, rfl⟩
  intro a ha
  exact (hs_range a ha).trans (Set.Icc_subset_Icc_right hnm)

def tripleProduct {α : Type*} (a b : Fin 3 → α) : Fin 3 → α ×ₗ α :=
  fun i => toLex (a i, b i)

def sequenceProduct {α : Type*} (s t : List (Fin 3 → α)) : List (Fin 3 → α ×ₗ α) :=
  s.flatMap (fun a => List.map (tripleProduct a) t)

local infix:100 " ⊗₂ " => sequenceProduct

private lemma isIncreasing₂_sequenceProduct {α : Type*} [LinearOrder α]
    {s t : List (Fin 3 → α)} (hs : IsIncreasing₂ s) (ht : IsIncreasing₂ t) :
    IsIncreasing₂ (s ⊗₂ t) := by
  unfold IsIncreasing₂ sequenceProduct at *
  rw [List.pairwise_flatMap]
  refine ⟨fun a _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine ht.imp ?_
    rintro b₁ b₂ ⟨i, j, hij, hi, hj⟩
    exact ⟨i, j, hij, Prod.Lex.right _ hi, Prod.Lex.right _ hj⟩
  · refine hs.imp ?_
    rintro a₁ a₂ ⟨i, j, hij, hi, hj⟩ x hx y hy
    rw [List.mem_map] at hx hy
    rcases hx with ⟨b₁, _, rfl⟩
    rcases hy with ⟨b₂, _, rfl⟩
    exact ⟨i, j, hij, Prod.Lex.left _ _ hi, Prod.Lex.left _ _ hj⟩

private lemma maximalLength_mul_ge (n m : ℕ) : F n * F m ≤ F (n * m) := by
  by_cases hm0 : m = 0
  · subst hm0; simp [maximalLength_zero]
  by_cases hn0 : n = 0
  · subst hn0; simp [maximalLength_zero]
  obtain ⟨s, hs_range, hs_inc, hs_len⟩ := exists_witness_maximalLength n
  obtain ⟨t, ht_range, ht_inc, ht_len⟩ := exists_witness_maximalLength m
  let enc : ℕ ×ₗ ℕ → ℕ := fun p => ((ofLex p).1 - 1) * m + (ofLex p).2
  let u : List (Fin 3 → ℕ) := (s ⊗₂ t).map (fun x i => enc (x i))
  have hu_len : u.length = F n * F m := by
    simp only [u, sequenceProduct, List.length_map, List.length_flatMap,
      List.map_const', List.sum_replicate, smul_eq_mul, hs_len, ht_len]
  have hprod_mem : ∀ x ∈ (s ⊗₂ t), ∃ a ∈ s, ∃ b ∈ t, x = tripleProduct a b := by
    intro x hx
    simp only [sequenceProduct, List.mem_flatMap, List.mem_map] at hx
    rcases hx with ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  have hu_range : ∀ z ∈ u, Set.range z ⊆ Set.Icc 1 (n * m) := by
    rintro z hz _ ⟨i, rfl⟩
    rw [List.mem_map] at hz
    rcases hz with ⟨x, hx, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := hprod_mem x hx
    have hai := hs_range a ha (Set.mem_range_self i)
    have hbi := ht_range b hb (Set.mem_range_self i)
    rw [Set.mem_Icc] at hai hbi ⊢
    dsimp [enc, tripleProduct]
    constructor
    · omega
    · have h1 : (a i - 1) * m ≤ (n - 1) * m := Nat.mul_le_mul_right m (by omega)
      have h2 : (n - 1) * m + m = n * m := by
        cases n with
        | zero => contradiction
        | succ n' => simp [Nat.succ_mul]
      omega
  have hu_inc : IsIncreasing₂ u := by
    unfold IsIncreasing₂ u
    rw [List.pairwise_map]
    have hp := isIncreasing₂_sequenceProduct hs_inc ht_inc
    unfold IsIncreasing₂ at hp
    rw [List.pairwise_iff_getElem] at hp ⊢
    intro k l hk hl hkl
    have hx_mem : (s ⊗₂ t)[k] ∈ (s ⊗₂ t) := List.getElem_mem hk
    have hy_mem : (s ⊗₂ t)[l] ∈ (s ⊗₂ t) := List.getElem_mem hl
    obtain ⟨a₁, ha₁, b₁, hb₁, hx_eq⟩ := hprod_mem _ hx_mem
    obtain ⟨a₂, ha₂, b₂, hb₂, hy_eq⟩ := hprod_mem _ hy_mem
    obtain ⟨i, j, hij, hi, hj⟩ := hp k l hk hl hkl
    rw [hx_eq, hy_eq] at hi hj ⊢
    have mono_coord : ∀ c : Fin 3, tripleProduct a₁ b₁ c < tripleProduct a₂ b₂ c →
        enc (tripleProduct a₁ b₁ c) < enc (tripleProduct a₂ b₂ c) := by
      intro c hc
      have ha1c := (Set.mem_Icc.mp (hs_range a₁ ha₁ (Set.mem_range_self c)))
      have ha2c := (Set.mem_Icc.mp (hs_range a₂ ha₂ (Set.mem_range_self c)))
      have hb1c := (Set.mem_Icc.mp (ht_range b₁ hb₁ (Set.mem_range_self c)))
      have hb2c := (Set.mem_Icc.mp (ht_range b₂ hb₂ (Set.mem_range_self c)))
      dsimp [tripleProduct, enc] at hc ⊢
      rcases (Prod.lex_iff.mp hc) with hlt_a | ⟨heq_a, hlt_b⟩
      · change a₁ c < a₂ c at hlt_a
        have hstep : (a₁ c - 1 + 1) * m ≤ (a₂ c - 1) * m :=
          Nat.mul_le_mul_right m (by omega)
        have hexp : (a₁ c - 1 + 1) * m = (a₁ c - 1) * m + m := Nat.succ_mul _ m
        omega
      · change a₁ c = a₂ c at heq_a
        change b₁ c < b₂ c at hlt_b
        rw [heq_a]
        omega
    exact ⟨i, j, hij, mono_coord i hi, mono_coord j hj⟩
  rw [← hu_len, maximalLength]
  exact le_csSup (validLengths_bddAbove (n * m)) ⟨u, hu_range, hu_inc, rfl⟩

private lemma maximalLength_pow_nat (n k : ℕ) : (F n) ^ k ≤ F (n ^ k) := by
  induction k with
  | zero => simp [maximalLength_one]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (Nat.mul_le_mul_right (F n) ih).trans (maximalLength_mul_ge (n ^ k) n)

theorem maximalLength_pow {n : ℕ} {e : ℝ} (hn : 1 < n) (h : F n = (n : ℝ) ^ e) :
    ∃ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ e ≤ F m := by
  rw [Filter.frequently_atTop]
  intro M
  refine ⟨n ^ (M + 1), ?_, ?_⟩
  · have hpow : M + 1 ≤ 2 ^ (M + 1) := Nat.le_of_lt (Nat.lt_two_pow_self)
    have hmono : 2 ^ (M + 1) ≤ n ^ (M + 1) := Nat.pow_le_pow_left (by omega) (M + 1)
    omega
  · have hnat : (F n) ^ (M + 1) ≤ F (n ^ (M + 1)) := maximalLength_pow_nat n (M + 1)
    have hcast : (((F n) ^ (M + 1) : ℕ) : ℝ) ≤ (F (n ^ (M + 1)) : ℝ) := by exact_mod_cast hnat
    have hrpow : ((n ^ (M + 1) : ℕ) : ℝ) ^ e = ((F n : ℝ)) ^ (M + 1) := by
      push_cast
      rw [← Real.rpow_natCast (n : ℝ) (M + 1), ← Real.rpow_mul (by positivity),
          mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast, ← h]
    rw [hrpow]
    simpa using hcast

theorem maximalLength_pow_eventually {n : ℕ} {e : ℝ} (hn : 1 < n) (h : F n = (n : ℝ) ^ e)
    {b : ℝ} (hb : b < e) :
    ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ b ≤ F m := by
  have hn_real : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hF1 : (1 : ℝ) ≤ (F n : ℝ) := by
    have h1 : 1 ≤ F n := by
      rw [← maximalLength_one]
      exact maximalLength_mono (by omega)
    exact_mod_cast h1
  have he_nonneg : 0 ≤ e := by
    rw [h] at hF1
    by_contra! he_neg
    have hlt : (n : ℝ) ^ e < (n : ℝ) ^ (0 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hn_real he_neg
    rw [Real.rpow_zero] at hlt
    linarith
  have hne_pos : 0 < (n : ℝ) ^ e := Real.rpow_pos_of_pos (by positivity) e
  have hdiff_pos : 0 < e - b := sub_pos.mpr hb
  let B : ℕ := max n (Nat.ceil (((n : ℝ) ^ e) ^ (1 / (e - b))) + 1)
  rw [Filter.eventually_atTop]
  refine ⟨B, fun m hm => ?_⟩
  have hm_ge_n : n ≤ m := (le_max_left _ _).trans hm
  have hm_pos_nat : 0 < m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
  let k : ℕ := Nat.log n m
  have hk_le : n ^ k ≤ m := Nat.pow_log_le_self n (by omega)
  have hm_lt : m < n ^ (k + 1) := Nat.lt_pow_succ_log_self hn m
  have hFm_ge : ((n : ℝ) ^ e) ^ k ≤ (F m : ℝ) := by
    have hstep : (F n) ^ k ≤ F m := (maximalLength_pow_nat n k).trans (maximalLength_mono hk_le)
    have hcast : (((F n) ^ k : ℕ) : ℝ) ≤ (F m : ℝ) := by exact_mod_cast hstep
    rw [← h]
    simpa using hcast
  have hme_le : (m : ℝ) ^ e ≤ (F m : ℝ) * (n : ℝ) ^ e := by
    have hm_le_pow : (m : ℝ) ≤ ((n : ℝ)) ^ (k + 1) := by
      have hle_nat : m ≤ n ^ (k + 1) := le_of_lt hm_lt
      exact_mod_cast hle_nat
    calc (m : ℝ) ^ e
      _ ≤ (((n : ℝ)) ^ (k + 1)) ^ e := Real.rpow_le_rpow (le_of_lt hm_pos) hm_le_pow he_nonneg
      _ = ((n : ℝ) ^ e) ^ (k + 1) := by
          rw [← Real.rpow_natCast (n : ℝ) (k + 1), ← Real.rpow_mul (by positivity),
              mul_comm, Real.rpow_mul (by positivity), Real.rpow_natCast]
      _ = ((n : ℝ) ^ e) ^ k * (n : ℝ) ^ e := pow_succ _ k
      _ ≤ (F m : ℝ) * (n : ℝ) ^ e := mul_le_mul_of_nonneg_right hFm_ge (le_of_lt hne_pos)
  have hgap : (n : ℝ) ^ e ≤ (m : ℝ) ^ (e - b) := by
    have hm_ge_ceil : (((n : ℝ) ^ e) ^ (1 / (e - b))) ≤ (m : ℝ) := by
      have hceil := Nat.le_ceil (((n : ℝ) ^ e) ^ (1 / (e - b)))
      have hm_b : Nat.ceil (((n : ℝ) ^ e) ^ (1 / (e - b))) + 1 ≤ m := (le_max_right _ _).trans hm
      have hm_nat_cast : (Nat.ceil (((n : ℝ) ^ e) ^ (1 / (e - b))) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (((n : ℝ) ^ e) ^ (1 / (e - b))) ≤ m)
      exact hceil.trans hm_nat_cast
    calc (n : ℝ) ^ e
      _ = (((n : ℝ) ^ e) ^ (1 / (e - b))) ^ (e - b) := by
          rw [← Real.rpow_mul (le_of_lt hne_pos), one_div_mul_cancel (ne_of_gt hdiff_pos), Real.rpow_one]
      _ ≤ (m : ℝ) ^ (e - b) := Real.rpow_le_rpow (by positivity) hm_ge_ceil (le_of_lt hdiff_pos)
  have hprod : (m : ℝ) ^ b * (n : ℝ) ^ e ≤ (F m : ℝ) * (n : ℝ) ^ e := by
    calc (m : ℝ) ^ b * (n : ℝ) ^ e
      _ ≤ (m : ℝ) ^ b * (m : ℝ) ^ (e - b) := mul_le_mul_of_nonneg_left hgap (Real.rpow_nonneg (le_of_lt hm_pos) b)
      _ = (m : ℝ) ^ e := by rw [← Real.rpow_add hm_pos, add_sub_cancel]
      _ ≤ (F m : ℝ) * (n : ℝ) ^ e := hme_le
  exact le_of_mul_le_mul_right hprod hne_pos

private def antichainColor4 (x y z : Fin 4) : Fin 8 :=
  match x.1, y.1, z.1 with
  | 0, 0, _ => 0 | 0, _, 0 => 0 | _, 0, 0 => 0
  | 3, 3, _ => 1 | 3, _, 3 => 1 | _, 3, 3 => 1
  | 0, 1, _ => 2 | 0, _, 1 => 2 | _, 1, 1 => 2
  | _, 2, 3 => 3 | 2, _, 3 => 3 | 2, 2, _ => 3
  | 1, 0, _ => 4 | 1, _, 1 => 4 | _, 0, 1 => 4
  | _, 3, 2 => 5 | 2, _, 2 => 5 | 2, 3, _ => 5
  | _, 2, 2 => 6 | 3, _, 2 => 6 | 3, 2, _ => 6
  | _, _, _ => 7

private lemma antichainColor4_sound :
    ∀ x₁ y₁ z₁ x₂ y₂ z₂ : Fin 4,
      antichainColor4 x₁ y₁ z₁ = antichainColor4 x₂ y₂ z₂ →
      ¬ (![x₁.1 + 1, y₁.1 + 1, z₁.1 + 1] <₂ ![x₂.1 + 1, y₂.1 + 1, z₂.1 + 1]) := by
  unfold lt₂
  decide

theorem maximalLength_four : maximalLength 4 = 8 := by
  apply le_antisymm
  · rw [maximalLength]
    refine csSup_le (validLengths_nonempty 4) ?_
    rintro _ ⟨s, hs_range, hs_inc, rfl⟩
    by_contra! hgt
    let toFin4 (v : ℕ) (hv : v ∈ Set.Icc 1 4) : Fin 4 := ⟨v - 1, by rw [Set.mem_Icc] at hv; omega⟩
    let g : Fin s.length → Fin 8 := fun k =>
      let hk := List.getElem_mem k.isLt
      antichainColor4
        (toFin4 (s[k] 0) (hs_range _ hk (Set.mem_range_self 0)))
        (toFin4 (s[k] 1) (hs_range _ hk (Set.mem_range_self 1)))
        (toFin4 (s[k] 2) (hs_range _ hk (Set.mem_range_self 2)))
    have hcard : (Finset.univ : Finset (Fin 8)).card < (Finset.univ : Finset (Fin s.length)).card := by
      simp [hgt]
    obtain ⟨i, _, j, _, hij, hgij⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (fun k _ => Finset.mem_univ (g k))
    have hrestore : ∀ k : Fin s.length,
        ![(toFin4 (s[k] 0) (hs_range _ (List.getElem_mem k.isLt) (Set.mem_range_self 0))).1 + 1,
          (toFin4 (s[k] 1) (hs_range _ (List.getElem_mem k.isLt) (Set.mem_range_self 1))).1 + 1,
          (toFin4 (s[k] 2) (hs_range _ (List.getElem_mem k.isLt) (Set.mem_range_self 2))).1 + 1] = s[k] := by
      intro k
      ext c
      fin_cases c
      · have h0 := Set.mem_Icc.mp (hs_range _ (List.getElem_mem k.isLt) (Set.mem_range_self 0))
        dsimp [toFin4]; omega
      · have h1 := Set.mem_Icc.mp (hs_range _ (List.getElem_mem k.isLt) (Set.mem_range_self 1))
        dsimp [toFin4]; omega
      · have h2 := Set.mem_Icc.mp (hs_range _ (List.getElem_mem k.isLt) (Set.mem_range_self 2))
        dsimp [toFin4]; omega
    have hp : s.Pairwise lt₂ := hs_inc
    rcases lt_or_gt_of_ne hij with hlt | hgt_ij
    · have hrel : s[i] <₂ s[j] := List.pairwise_iff_get.1 hp i j hlt
      have hnot := antichainColor4_sound _ _ _ _ _ _ hgij
      rw [hrestore i, hrestore j] at hnot
      exact hnot hrel
    · have hrel : s[j] <₂ s[i] := List.pairwise_iff_get.1 hp j i hgt_ij
      have hnot := antichainColor4_sound _ _ _ _ _ _ hgij.symm
      rw [hrestore j, hrestore i] at hnot
      exact hnot hrel
  · let w8 : List (Fin 3 → ℕ) :=
      [![1, 1, 1], ![1, 2, 2], ![2, 1, 3], ![2, 2, 4],
       ![3, 3, 1], ![3, 4, 2], ![4, 3, 3], ![4, 4, 4]]
    have hw_len : w8.length = 8 := rfl
    rw [← hw_len, maximalLength]
    refine le_csSup (validLengths_bddAbove 4) ⟨w8, ?_, ?_, rfl⟩
    · rintro a ha _ ⟨c, rfl⟩
      simp only [w8, List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> fin_cases c <;> simp
    · unfold IsIncreasing₂ w8 lt₂
      decide

end Arxiv.«1609.08688»

end GowersLong

section Erdos359Section

namespace Erdos359

open Filter

def IsGoodFor (A : ℕ → ℕ) (n : ℕ) : Prop := A 0 = n ∧ StrictMono A ∧
  ∀ j, IsLeast
    {m : ℕ | A j < m ∧ ∀ a b, Finset.Icc a b ⊆ Finset.Iic j → m ≠ ∑ i ∈ Finset.Icc a b, A i}
    (A <| j + 1)

private lemma not_consec_sum_of_isGoodFor {A : ℕ → ℕ} {n : ℕ} (hA : IsGoodFor A n)
    (j a b : ℕ) (_hab : a ≤ b) (hbj : b ≤ j) :
    A (j + 1) ≠ ∑ i ∈ Finset.Icc a b, A i := by
  have hsub : Finset.Icc a b ⊆ Finset.Iic j := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    rw [Finset.mem_Iic]
    omega
  exact (hA.2.2 j).1.2 a b hsub

theorem erdos_359.variants.isGoodFor_1_low_values (A : ℕ → ℕ) (hA : IsGoodFor A 1) :
    A '' (Set.Iic 7) = {1, 2, 4, 5, 8, 10, 14, 15} := by
  have h0 : A 0 = 1 := hA.1
  have h1 : A 1 = 2 := by
    have hgt : A 0 < A 1 := (hA.2.2 0).1.1
    have hle : A 1 ≤ 2 := (hA.2.2 0).2 ⟨by omega, fun a b hsub => by
      by_cases hab : a ≤ b
      · have hb0 : b ≤ 0 := Finset.mem_Iic.mp (hsub (Finset.right_mem_Icc.mpr hab))
        have ha0 : a = 0 := by omega
        have hb0' : b = 0 := by omega
        subst ha0; subst hb0'
        simp [h0]
      · rw [Finset.Icc_eq_empty (by omega)]; simp⟩
    omega
  have h2 : A 2 = 4 := by
    have hgt : A 1 < A 2 := (hA.2.2 1).1.1
    have hne3 : A 2 ≠ 3 := by
      have h := not_consec_sum_of_isGoodFor hA 1 0 1 (by omega) (by omega)
      simpa [Finset.sum_Icc_succ_top, h0, h1] using h
    have hle : A 2 ≤ 4 := (hA.2.2 1).2 ⟨by omega, fun a b hsub => by
      by_cases hab : a ≤ b
      · have hb : b ≤ 1 := Finset.mem_Iic.mp (hsub (Finset.right_mem_Icc.mpr hab))
        interval_cases b <;> interval_cases a <;>
          simp [Finset.sum_Icc_succ_top, h0, h1]
      · rw [Finset.Icc_eq_empty (by omega)]; simp⟩
    omega
  have h3 : A 3 = 5 := by
    have hgt : A 2 < A 3 := (hA.2.2 2).1.1
    have hle : A 3 ≤ 5 := (hA.2.2 2).2 ⟨by omega, fun a b hsub => by
      by_cases hab : a ≤ b
      · have hb : b ≤ 2 := Finset.mem_Iic.mp (hsub (Finset.right_mem_Icc.mpr hab))
        interval_cases b <;> interval_cases a <;>
          simp [Finset.sum_Icc_succ_top, h0, h1, h2]
      · rw [Finset.Icc_eq_empty (by omega)]; simp⟩
    omega
  have h4 : A 4 = 8 := by
    have hgt : A 3 < A 4 := (hA.2.2 3).1.1
    have hne6 : A 4 ≠ 6 := by
      have h := not_consec_sum_of_isGoodFor hA 3 1 2 (by omega) (by omega)
      simpa [Finset.sum_Icc_succ_top, h1, h2] using h
    have hne7 : A 4 ≠ 7 := by
      have h := not_consec_sum_of_isGoodFor hA 3 0 2 (by omega) (by omega)
      simpa [Finset.sum_Icc_succ_top, h0, h1, h2] using h
    have hle : A 4 ≤ 8 := (hA.2.2 3).2 ⟨by omega, fun a b hsub => by
      by_cases hab : a ≤ b
      · have hb : b ≤ 3 := Finset.mem_Iic.mp (hsub (Finset.right_mem_Icc.mpr hab))
        interval_cases b <;> interval_cases a <;>
          simp [Finset.sum_Icc_succ_top, h0, h1, h2, h3]
      · rw [Finset.Icc_eq_empty (by omega)]; simp⟩
    omega
  have h5 : A 5 = 10 := by
    have hgt : A 4 < A 5 := (hA.2.2 4).1.1
    have hne9 : A 5 ≠ 9 := by
      have h := not_consec_sum_of_isGoodFor hA 4 2 3 (by omega) (by omega)
      simpa [Finset.sum_Icc_succ_top, h2, h3] using h
    have hle : A 5 ≤ 10 := (hA.2.2 4).2 ⟨by omega, fun a b hsub => by
      by_cases hab : a ≤ b
      · have hb : b ≤ 4 := Finset.mem_Iic.mp (hsub (Finset.right_mem_Icc.mpr hab))
        interval_cases b <;> interval_cases a <;>
          simp [Finset.sum_Icc_succ_top, h0, h1, h2, h3, h4]
      · rw [Finset.Icc_eq_empty (by omega)]; simp⟩
    omega
  have h6 : A 6 = 14 := by
    have hgt : A 5 < A 6 := (hA.2.2 5).1.1
    have hne11 : A 6 ≠ 11 := by
      have h := not_consec_sum_of_isGoodFor hA 5 1 3 (by omega) (by omega)
      simpa [Finset.sum_Icc_succ_top, h1, h2, h3] using h
    have hne12 : A 6 ≠ 12 := by
      have h := not_consec_sum_of_isGoodFor hA 5 0 3 (by omega) (by omega)
      simpa [Finset.sum_Icc_succ_top, h0, h1, h2, h3] using h
    have hne13 : A 6 ≠ 13 := by
      have h := not_consec_sum_of_isGoodFor hA 5 3 4 (by omega) (by omega)
      simpa [Finset.sum_Icc_succ_top, h3, h4] using h
    have hle : A 6 ≤ 14 := (hA.2.2 5).2 ⟨by omega, fun a b hsub => by
      by_cases hab : a ≤ b
      · have hb : b ≤ 5 := Finset.mem_Iic.mp (hsub (Finset.right_mem_Icc.mpr hab))
        interval_cases b <;> interval_cases a <;>
          simp [Finset.sum_Icc_succ_top, h0, h1, h2, h3, h4, h5]
      · rw [Finset.Icc_eq_empty (by omega)]; simp⟩
    omega
  have h7 : A 7 = 15 := by
    have hgt : A 6 < A 7 := (hA.2.2 6).1.1
    have hle : A 7 ≤ 15 := (hA.2.2 6).2 ⟨by omega, fun a b hsub => by
      by_cases hab : a ≤ b
      · have hb : b ≤ 6 := Finset.mem_Iic.mp (hsub (Finset.right_mem_Icc.mpr hab))
        interval_cases b <;> interval_cases a <;>
          simp [Finset.sum_Icc_succ_top, h0, h1, h2, h3, h4, h5, h6]
      · rw [Finset.Icc_eq_empty (by omega)]; simp⟩
    omega
  ext y
  simp only [Set.mem_image, Set.mem_Iic, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    interval_cases x <;> simp [h0, h1, h2, h3, h4, h5, h6, h7]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨0, by omega, h0⟩
    · exact ⟨1, by omega, h1⟩
    · exact ⟨2, by omega, h2⟩
    · exact ⟨3, by omega, h3⟩
    · exact ⟨4, by omega, h4⟩
    · exact ⟨5, by omega, h5⟩
    · exact ⟨6, by omega, h6⟩
    · exact ⟨7, by omega, h7⟩

end Erdos359

end Erdos359Section

#print axioms Arxiv.«2602.05192».finiteAdditiveConvolution_degree
#print axioms Arxiv.«2602.05192».four_2
#print axioms Arxiv.«1609.08688».maximalLength_pow
#print axioms Arxiv.«1609.08688».maximalLength_pow_eventually
#print axioms Arxiv.«1609.08688».maximalLength_four
#print axioms Erdos359.erdos_359.variants.isGoodFor_1_low_values
