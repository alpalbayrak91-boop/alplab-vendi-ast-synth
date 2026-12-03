-- SPDX-License-Identifier: MIT
/-
Shifted-Cosine PSD Kernel + Moving-Centroid Residual MAP k-DPP Soundness
AlpLab Bulut v15 | Paket: KOMUTAN-DALGA-20261203-12-keremp309 | Konu: KONU-4-ONCU-ARGE-VITRIN
Tarih: 2026-12-03

================================================================================
NEYI KANITLAR (What This File Proves)
================================================================================
1. `shifted_cosine_bounds`:
   Her reel s in [-1, 1] icin kaydirilmis kosinus cekirdegi k_+(s) = (1 + s) / 2
   degerinin [0, 1] araliginda kaldigini evrensel olarak kanitlar.
2. `shifted_cosine_psd_quadratic_form`:
   Herhangi boyut n, d : Nat, herhangi vektor ailesi u : Fin n -> Fin d -> Real
   ve herhangi agirlik vektoru w : Fin n -> Real icin kaydirilmis kosinus Gram
   formunun (1/2) * (sum_i w_i)^2 + (1/2) * sum_t (sum_i w_i u_{i,t})^2 >= 0
   ozdesligi uzerinden pozitif yari-belirli (PSD) oldugunu kanitlar.
3. `antipodal_signed_cosine_det_zero`:
   Isaretli kosinuste (signed cosine) zit yonlu ciftler icin (s = -1) 2x2 Gram
   determinantinin 1 * 1 - s * s = 0 olarak coktugunu kanitlar.
4. `antipodal_shifted_cosine_det_one`:
   Kaydirilmis kosinuste (shifted cosine) zit yonlu ciftler icin (s = -1)
   k_+ = 0 ve 2x2 Gram determinantinin 1 * 1 - k_+ * k_+ = 1 olarak korundugunu
   kanitlar.
5. `cholesky_d2_antipodal_preserved`:
   Her pozitif kalite skoru q > 0 icin isaretli Cholesky artik karesinin
   antipodal ciftte 0'a coktugunu, buna karsilik kaydirilmis Cholesky artik
   karesinin q^2 > 0 degerini tam olarak korudugunu kanitlar.
6. `centroid_residual_translation_invariance`:
   Her n > 0, her vektor v : Fin n -> Real, her sabit oteleme c : Real ve her
   indis i : Fin n icin hareketli merkez (centroid) artiginin sabit eklemeli
   otelemelere karsi degismez (translation-invariant) oldugunu kanitlar.
7. `unit_diag_trace_normalized`:
   Her n > 0 ve birim kosegenli (K i i = 1) her cekirdek matrisi K icin
   normalize iz degerinin (sum_i K i i) / n = 1 oldugunu kanitlar.

================================================================================
NEYI KANITLAMAZ (What This File Does Not Prove)
================================================================================
- Kayan nokta (IEEE 754 float32/float64) yuvarlama hatalarini veya sonlu
  hassasiyetli Cholesky sayisal kararliligini kanitlamaz; tum teoremler gercek
  sayilar (Real) uzerindedir.
- Acgozlu (greedy) MAP k-DPP seciminin NP-zor global optimuma olan yaklasim
  oranini (approximation ratio) veya istatistiksel genelleme sinirlarini
  kanitlamaz.
- Vektorlerin gercek veri kumelerinde birim normda (||u_i|| = 1) oldugunu veya
  belirli bir gomme (embedding) modelinin ampirik performansini kanitlamaz.
- Dis Python/C++ uygulama kodunun bu formal tanimlarla birebir eslestigini
  (program refinement / code extraction) kanitlamaz.
-/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace ShiftedCosineCentroidKdpp

/-- 1. Shifted-cosine cekirdegi [-1, 1] araligini [0, 1] araligina tasir. -/
theorem shifted_cosine_bounds (s : ℝ) (hlo : -1 ≤ s) (hhi : s ≤ 1) :
    0 ≤ (1 + s) / 2 ∧ (1 + s) / 2 ≤ 1 := by
  have h2pos : (0 : ℝ) < 2 := by
    rw [← one_add_one_eq_two]
    exact add_pos zero_lt_one zero_lt_one
  constructor
  · have h1 : (0 : ℝ) ≤ 1 + s := by
      have h := add_le_add_left hlo 1
      rw [add_comm]
      simpa using h
    exact div_nonneg h1 (le_of_lt h2pos)
  · have hle : 1 + s ≤ 2 := by
      have h := add_le_add_left hhi 1
      rw [add_comm]
      rwa [one_add_one_eq_two] at h
    exact (div_le_one h2pos).mpr hle

/-- 2. Shifted-cosine cekirdeginin her n, d, u, w icin PSD kuadratik form ispati. -/
theorem shifted_cosine_psd_quadratic_form (n d : ℕ)
    (u : Fin n → Fin d → ℝ) (w : Fin n → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n,
          w i * w j * ((1 + ∑ t : Fin d, u i t * u j t) / 2) := by
  have h_eq :
      (∑ i : Fin n, ∑ j : Fin n,
          w i * w j * ((1 + ∑ t : Fin d, u i t * u j t) / 2)) =
        (1 / 2 : ℝ) * (∑ i : Fin n, w i) ^ 2 +
        (1 / 2 : ℝ) * ∑ t : Fin d, (∑ i : Fin n, w i * u i t) ^ 2 := by
    have h_split :
        (∑ i : Fin n, ∑ j : Fin n,
            w i * w j * ((1 + ∑ t : Fin d, u i t * u j t) / 2)) =
          (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n, w i * w j) +
          (1 / 2 : ℝ) * (∑ i : Fin n, ∑ j : Fin n,
              w i * w j * ∑ t : Fin d, u i t * u j t) := by
      have h_term : ∀ i j : Fin n,
          w i * w j * ((1 + ∑ t : Fin d, u i t * u j t) / 2) =
            (1 / 2 : ℝ) * (w i * w j) +
            (1 / 2 : ℝ) * (w i * w j * ∑ t : Fin d, u i t * u j t) := by
        intro i j
        ring
      simp_rw [h_term, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h_sq1 :
        (∑ i : Fin n, w i) ^ 2 = ∑ i : Fin n, ∑ j : Fin n, w i * w j := by
      rw [sq, Finset.sum_mul_sum]
    have h_sq2 :
        (∑ t : Fin d, (∑ i : Fin n, w i * u i t) ^ 2) =
          ∑ i : Fin n, ∑ j : Fin n, w i * w j * ∑ t : Fin d, u i t * u j t := by
      calc
        ∑ t : Fin d, (∑ i : Fin n, w i * u i t) ^ 2
            = ∑ t : Fin d, ∑ i : Fin n, ∑ j : Fin n,
                (w i * u i t) * (w j * u j t) := by
              refine Finset.sum_congr rfl fun t _ => ?_
              rw [sq, Finset.sum_mul_sum]
        _ = ∑ i : Fin n, ∑ t : Fin d, ∑ j : Fin n,
                (w i * u i t) * (w j * u j t) := by
              rw [Finset.sum_comm]
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin d,
                (w i * u i t) * (w j * u j t) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Finset.sum_comm]
        _ = ∑ i : Fin n, ∑ j : Fin n, ∑ t : Fin d,
                w i * w j * (u i t * u j t) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              refine Finset.sum_congr rfl fun j _ => ?_
              refine Finset.sum_congr rfl fun t _ => ?_
              ring
        _ = ∑ i : Fin n, ∑ j : Fin n,
                w i * w j * ∑ t : Fin d, u i t * u j t := by
              refine Finset.sum_congr rfl fun i _ => ?_
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
    rw [h_split, h_sq1, h_sq2]
  rw [h_eq]
  have h2nonneg : (0 : ℝ) ≤ 2 := by
    rw [← one_add_one_eq_two]
    exact add_nonneg zero_le_one zero_le_one
  have hhalf : (0 : ℝ) ≤ 1 / 2 := div_nonneg zero_le_one h2nonneg
  apply add_nonneg
  · exact mul_nonneg hhalf (sq_nonneg _)
  · exact mul_nonneg hhalf (Finset.sum_nonneg fun t _ => sq_nonneg _)

/-- 3. Signed cosine cekirdeginde antipodal cift (s = -1) 2x2 Gram determinanti 0 olur. -/
theorem antipodal_signed_cosine_det_zero (s : ℝ) (hs : s = -1) :
    (1 : ℝ) * 1 - s * s = 0 := by
  subst hs
  ring

/-- 4. Shifted cosine cekirdeginde antipodal cift (s = -1) k_+ = 0 ve 2x2 det = 1 olur. -/
theorem antipodal_shifted_cosine_det_one (s : ℝ) (hs : s = -1) :
    (1 + s) / 2 = 0 ∧ (1 : ℝ) * 1 - ((1 + s) / 2) * ((1 + s) / 2) = 1 := by
  subst hs
  constructor <;> ring

/-- 5. Antipodal ciftte signed Cholesky artik karesi 0'a cokerken shifted q^2 > 0 korunur. -/
theorem cholesky_d2_antipodal_preserved (q : ℝ) (hq : 0 < q) :
    q ^ 2 * (1 - (-1 : ℝ) ^ 2) = 0 ∧
    q ^ 2 * (1 - ((1 + (-1 : ℝ)) / 2) ^ 2) = q ^ 2 ∧
    0 < q ^ 2 * (1 - ((1 + (-1 : ℝ)) / 2) ^ 2) := by
  have h1 : q ^ 2 * (1 - (-1 : ℝ) ^ 2) = 0 := by ring
  have h2 : q ^ 2 * (1 - ((1 + (-1 : ℝ)) / 2) ^ 2) = q ^ 2 := by ring
  refine ⟨h1, h2, ?_⟩
  rw [h2, sq]
  exact mul_pos hq hq

/-- 6. Hareketli merkez artigi sabit eklemeli otelemelere karsi degismezdir. -/
theorem centroid_residual_translation_invariance (n : ℕ) (hn : 0 < n)
    (v : Fin n → ℝ) (c : ℝ) (i : Fin n) :
    (v i + c) - (∑ j : Fin n, (v j + c)) / (n : ℝ) =
      v i - (∑ j : Fin n, v j) / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [add_div, mul_div_cancel_left₀ c hn_ne]
  ring

/-- 7. Birim kosegenli her cekirdek matrisinin normalize izi 1'e esittir. -/
theorem unit_diag_trace_normalized (n : ℕ) (hn : 0 < n)
    (K : Fin n → Fin n → ℝ) (hdiag : ∀ i : Fin n, K i i = 1) :
    (∑ i : Fin n, K i i) / (n : ℝ) = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  simp_rw [hdiag]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, div_self hn_ne]

end ShiftedCosineCentroidKdpp

#print axioms ShiftedCosineCentroidKdpp.shifted_cosine_bounds
#print axioms ShiftedCosineCentroidKdpp.shifted_cosine_psd_quadratic_form
#print axioms ShiftedCosineCentroidKdpp.antipodal_signed_cosine_det_zero
#print axioms ShiftedCosineCentroidKdpp.antipodal_shifted_cosine_det_one
#print axioms ShiftedCosineCentroidKdpp.cholesky_d2_antipodal_preserved
#print axioms ShiftedCosineCentroidKdpp.centroid_residual_translation_invariance
#print axioms ShiftedCosineCentroidKdpp.unit_diag_trace_normalized
