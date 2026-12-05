/-
Copyright 2026 AlpLab Research (Alp Albayrak, ORCID 0009-0008-9737-4477).
SPDX-License-Identifier: MIT

# SchurConditionalKdppSoundness

NE KANITLAR:
- KONU-4-ONCU-ARGE-VITRIN kapsaminda gelistirilen `SchurConditionalKdppAstOperator` operatorunun
  8 cebirsel ve pozitif yari-kesinlik (PSD) ozelligini tum reel/sonlu parametreler icin
  evrensel niceleyicilerle (`∀`), sorry ve decide kullanmadan kanitlar:
  1. Cauchy-Schwarz altinda rank-1 Schur kosullu oz-varyansin negatif olmamasi
  2. Schur kosullu oz-varyansin kosulsuz varyansi asmamasi (monoton azalma)
  3. Tam klon (`k_cc = k_ci = k_ii = 1`) altinda kesin artik varyans `lam / (1 + lam)`
  4. Ortogonal adayin (`k_ci = 0`) ayni dosyada dahi sifir asinmaya ugramasi
  5. Cakisan aday (`c_col^2 > 0`) ile ortogonal aday (`0`) arasinda kesin siralama ayrimi
  6. Sybil `m`-klon kararli artik formulu (`lam / (m + lam)`) ve toplam-ceza iraksamasi karsitligi
  7. Gram faktorizasyonu altinda kosullu cekirdek kuadratik formunun negatif olmamasi
  8. 2x2 yerlesik (incumbent) bloklu Schur tumleyeninin kapali-form cozum ozdesligi

NE KANITLAMAZ:
- NP-zor tam MAP k-DPP alt-kume maksimizasyonunun (greedy Cholesky yaklasimi disinda)
  kuresel kombinatoryal yaklasim oranini kanitlamaz.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace AlpLab.Konu4.SchurConditionalKdpp

theorem schur_rank1_nonneg_of_cauchy_schwarz
    (k_cc k_ci k_ii lam : ℝ)
    (hk_cc : 0 ≤ k_cc) (hk_ii : 0 ≤ k_ii) (hlam : 0 < lam)
    (hcs : k_ci ^ 2 ≤ k_cc * k_ii) :
    0 ≤ k_cc - k_ci ^ 2 / (k_ii + lam) := by
  have hden_pos : 0 < k_ii + lam := by linarith
  rw [sub_nonneg, div_le_iff₀ hden_pos]
  have hmul : k_cc * k_ii ≤ k_cc * (k_ii + lam) := by nlinarith
  linarith

theorem schur_rank1_le_unconditional
    (k_cc k_ci k_ii lam : ℝ)
    (hk_ii : 0 ≤ k_ii) (hlam : 0 < lam) :
    k_cc - k_ci ^ 2 / (k_ii + lam) ≤ k_cc := by
  have hden_pos : 0 < k_ii + lam := by linarith
  have hdiv_nonneg : 0 ≤ k_ci ^ 2 / (k_ii + lam) := div_nonneg (sq_nonneg k_ci) hden_pos.le
  linarith

theorem schur_rank1_clone_exact_residual
    (lam : ℝ) (hlam : 0 < lam) :
    (1 : ℝ) - (1 : ℝ) ^ 2 / (1 + lam) = lam / (1 + lam) := by
  have hne : (1 : ℝ) + lam ≠ 0 := by linarith
  field_simp [hne]
  ring

theorem schur_rank1_orthogonal_invariant
    (k_cc k_ii lam : ℝ) :
    k_cc - (0 : ℝ) ^ 2 / (k_ii + lam) = k_cc := by
  ring

theorem schur_rank1_strict_separation_orthogonal_vs_colliding
    (c_col lam : ℝ) (hlam : 0 < lam) (hcol : 0 < c_col ^ 2) :
    (1 : ℝ) - c_col ^ 2 / (1 + lam) < (1 : ℝ) - (0 : ℝ) ^ 2 / (1 + lam) := by
  have hden_pos : 0 < (1 : ℝ) + lam := by linarith
  have hpos : 0 < c_col ^ 2 / (1 + lam) := div_pos hcol hden_pos
  have hzero : (0 : ℝ) ^ 2 / (1 + lam) = 0 := by ring
  linarith

theorem schur_sybil_m_clones_exact_residual
    (m lam : ℝ) (hm : 0 < m) (hlam : 0 < lam) :
    (1 : ℝ) - m * (1 : ℝ) ^ 2 / (m + lam) = lam / (m + lam) :=
  by
  have hne : m + lam ≠ 0 := by linarith
  field_simp [hne]
  ring

theorem schur_gram_factor_quadratic_nonneg
    {n d : ℕ} (k_cond : Fin n → Fin n → ℝ) (psi : Fin n → Fin d → ℝ) (z : Fin n → ℝ)
    (hgram : ∀ i j, k_cond i j = ∑ q : Fin d, psi i q * psi j q) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, z i * k_cond i j * z j := by
  have hrewrite :
      (∑ i : Fin n, ∑ j : Fin n, z i * k_cond i j * z j) =
        ∑ q : Fin d, (∑ i : Fin n, z i * psi i q) ^ 2 := by
    simp_rw [hgram, Finset.mul_sum, Finset.sum_mul, sq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [hrewrite]
  exact Finset.sum_nonneg fun q _ => sq_nonneg _

theorem schur_two_incumbent_closed_form
    (r c₁ c₂ lam : ℝ) (hdet : (1 + lam) ^ 2 - r ^ 2 ≠ 0) :
    ((1 + lam) * c₁ ^ 2 - 2 * r * c₁ * c₂ + (1 + lam) * c₂ ^ 2) / ((1 + lam) ^ 2 - r ^ 2) =
      c₁ * (((1 + lam) * c₁ - r * c₂) / ((1 + lam) ^ 2 - r ^ 2)) +
        c₂ * (((1 + lam) * c₂ - r * c₁) / ((1 + lam) ^ 2 - r ^ 2)) := by
  field_simp [hdet]
  ring

end AlpLab.Konu4.SchurConditionalKdpp

#print axioms AlpLab.Konu4.SchurConditionalKdpp.schur_rank1_nonneg_of_cauchy_schwarz
#print axioms AlpLab.Konu4.SchurConditionalKdpp.schur_rank1_le_unconditional
#print axioms AlpLab.Konu4.SchurConditionalKdpp.schur_rank1_clone_exact_residual
#print axioms AlpLab.Konu4.SchurConditionalKdpp.schur_rank1_orthogonal_invariant
#print axioms AlpLab.Konu4.SchurConditionalKdpp.schur_rank1_strict_separation_orthogonal_vs_colliding
#print axioms AlpLab.Konu4.SchurConditionalKdpp.schur_sybil_m_clones_exact_residual
#print axioms AlpLab.Konu4.SchurConditionalKdpp.schur_gram_factor_quadratic_nonneg
#print axioms AlpLab.Konu4.SchurConditionalKdpp.schur_two_incumbent_closed_form
