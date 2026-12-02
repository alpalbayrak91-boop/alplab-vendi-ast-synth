/-
  SPDX-License-Identifier: MIT
  IS-GUNDEM-03 & KIMI-AA257E2BF9 / STRAT-ED52289B7D:
  Mathlib4 Uzerinde Kural-5, Kural-5v2 ve Kural-5v3 Hakem-Odul Kalibrasyonu,
  Kesin Rasyonel (Rat) Cohen's Kappa Monotonlugu, Precision/F1 Kesin Ustunlugu
  ve 1 Aralik 2026 Dalga-3 (30 Bulgu) Sonlu Kohort Dogrulamasi.
  Not: Evrensel cebirsel/yapisal teoremler (div_lt_div, linarith, omega, tumevarim)
  ile sonlu tablo kontrolleri (decide, norm_num) acikca ayrilmistir.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace IsGundem03Kural5Mathlib4Soundness

/-! ## Bolum 1: Mathlib4 Rasyonel (Rat) Cohen's Kappa, Precision ve F1 Evrensel Teoremleri -/

/-- Rasyonel gozlenen uyum po ve beklenen uyum pe icin Cohen's kappa tanimi. -/
def cohenKappaQ (po pe : ℚ) : ℚ := (po - pe) / (1 - pe)

/-- Evrensel teorem (Mathlib cebiri, decide yok): po = pe iken Cohen's kappa sifirdir. -/
theorem cohenKappaQ_self_zero (pe : ℚ) : cohenKappaQ pe pe = 0 := by
  unfold cohenKappaQ
  simp

/-- Evrensel teorem (Mathlib cebiri, decide yok): pe != 1 ve tam uyum po = 1 iken kappa = 1. -/
theorem cohenKappaQ_one_eq_one (pe : ℚ) (hpe : pe ≠ 1) : cohenKappaQ 1 pe = 1 := by
  unfold cohenKappaQ
  have hsub : (1 : ℚ) - pe ≠ 0 := sub_ne_zero.mpr (Ne.symm hpe)
  exact div_self hsub

/-- Evrensel teorem (Mathlib sirali cisim ozelligi, decide yok):
    Sabit pe < 1 altinda gozlenen uyum po arttikca Cohen's kappa kesin artar. -/
theorem cohenKappaQ_strictMono_po {po1 po2 pe : ℚ} (hpe : pe < 1) (hpo : po1 < po2) :
    cohenKappaQ po1 pe < cohenKappaQ po2 pe := by
  unfold cohenKappaQ
  have hden : (0 : ℚ) < 1 - pe := by linarith
  have hnum : po1 - pe < po2 - pe := by linarith
  exact div_lt_div_of_pos_right hnum hden

/-- Rasyonel kesinlik (Precision = TP / (TP + FP)). -/
def precisionQ (tp fp : ℚ) : ℚ := tp / (tp + fp)

/-- Evrensel teorem (Mathlib sirali cisim ozelligi, decide yok):
    Sabit TP > 0 altinda yanlis pozitif FP azaldikca rasyonel Precision kesin artar. -/
theorem precisionQ_strict_anti_fp {tp fp1 fp2 : ℚ}
    (htp : 0 < tp) (hfp1 : 0 ≤ fp1) (hfp : fp1 < fp2) :
    precisionQ tp fp2 < precisionQ tp fp1 := by
  unfold precisionQ
  have hd1 : 0 < tp + fp1 := by linarith
  have hd2 : tp + fp1 < tp + fp2 := by linarith
  exact div_lt_div_of_pos_left htp hd1 hd2

/-- Rasyonel F1 skoru: 2*TP / (2*TP + FP + FN). -/
def f1Q (tp fp fn : ℚ) : ℚ := (2 * tp) / (2 * tp + fp + fn)

/-- Evrensel teorem (Mathlib sirali cisim ozelligi, decide yok):
    Sabit TP > 0 ve FN >= 0 altinda FP azaldikca rasyonel F1 skoru kesin artar. -/
theorem f1Q_strict_anti_fp {tp fp1 fp2 fn : ℚ}
    (htp : 0 < tp) (hfp1 : 0 ≤ fp1) (hfn : 0 ≤ fn) (hfp : fp1 < fp2) :
    f1Q tp fp2 fn < f1Q tp fp1 fn := by
  unfold f1Q
  have hnum : 0 < 2 * tp := by linarith
  have hd1 : 0 < 2 * tp + fp1 + fn := by linarith
  have hd2 : 2 * tp + fp1 + fn < 2 * tp + fp2 + fn := by linarith
  exact div_lt_div_of_pos_left hnum hd1 hd2

/-! ## Bolum 2: Kural-5, Kural-5v2 ve Kural-5v3 Evrensel Yapisal Tumevarim Teoremleri -/

/-- Kalibrasyon satiri veri yapisi (Dalga-1..3 birlesik semasi). -/
structure BulguRow where
  id : Nat
  k1 : Nat
  y1 : Nat
  u1 : Nat
  sapma1 : Bool
  muk1 : Bool
  mukBirlestirildi : Bool := false
  engelliVeyaKesik : Bool := false
  diskOk : Bool
  makbuzOk : Bool
  r2Aday : Bool

/-- R1 toplam puani. -/
def toplam1 (r : BulguRow) : Nat := r.k1 + r.y1 + r.u1

/-- Etkin mukerrerlik bayragi. -/
def mukEtkin (r : BulguRow) : Bool := r.muk1 || r.mukBirlestirildi

/-- Kural-0: !sapma1 && !muk1 && T1 >= 5. -/
def kural0MevcutT5 (r : BulguRow) : Bool :=
  (!r.sapma1) && (!r.muk1) && decide (toplam1 r >= 5)

/-- Kural-1: !sapma1 && !muk1 && T1 >= 6. -/
def kural1ToplamT6 (r : BulguRow) : Bool :=
  (!r.sapma1) && (!r.muk1) && decide (toplam1 r >= 6)

/-- Kural-5 (v1): !sapma1 && !muk1 && makbuzOk && k1>=2 && u1>=2 && T1>=6. -/
def kural5MakbuzVeU2 (r : BulguRow) : Bool :=
  (!r.sapma1) && (!r.muk1) && r.makbuzOk &&
    decide (r.k1 >= 2) && decide (r.u1 >= 2) && decide (toplam1 r >= 6)

/-- Kural-5v2: !sapma1 && !mukEtkin && makbuzOk && k1>=2 && u1>=2 && T1>=6. -/
def kural5v2MakbuzU2MukEtkin (r : BulguRow) : Bool :=
  (!r.sapma1) && (!mukEtkin r) && r.makbuzOk &&
    decide (r.k1 >= 2) && decide (r.u1 >= 2) && decide (toplam1 r >= 6)

/-- Kural-5v3 (Nihai Kapi): !sapma1 && !mukEtkin && !engelliVeyaKesik && makbuzOk && k1>=2 && y1>=2 && u1>=2 && T1>=6. -/
def kural5v3TamKapali (r : BulguRow) : Bool :=
  (!r.sapma1) && (!mukEtkin r) && (!r.engelliVeyaKesik) && r.makbuzOk &&
    decide (r.k1 >= 2) && decide (r.y1 >= 2) && decide (r.u1 >= 2) && decide (toplam1 r >= 6)

/-- Evrensel aritmetik lemma (omega, decide yok): uc eksenin her biri >= 2 ise toplam >= 6. -/
theorem allAxesGe2_implies_sumGe6 (k y u : Nat) (hk : 2 ≤ k) (hy : 2 ≤ y) (hu : 2 ≤ u) :
    6 ≤ k + y + u := by
  omega

/-- Evrensel gerektirme (decide yok): Kural-5v3 kabulu Kural-5v2 kabulunu gerektirir. -/
theorem kural5v3_imp_kural5v2 (r : BulguRow) (h : kural5v3TamKapali r = true) :
    kural5v2MakbuzU2MukEtkin r = true := by
  unfold kural5v3TamKapali at h
  unfold kural5v2MakbuzU2MukEtkin
  simp only [Bool.and_eq_true] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hs, hm⟩, _⟩, hmak⟩, hk⟩, _⟩, hu⟩, ht⟩
  exact ⟨⟨⟨⟨⟨hs, hm⟩, hmak⟩, hk⟩, hu⟩, ht⟩

/-- Evrensel gerektirme (decide yok): Kural-5v2 kabulu Kural-5v1 kabulunu gerektirir. -/
theorem kural5v2_imp_kural5 (r : BulguRow) (h : kural5v2MakbuzU2MukEtkin r = true) :
    kural5MakbuzVeU2 r = true := by
  unfold kural5v2MakbuzU2MukEtkin mukEtkin at h
  unfold kural5MakbuzVeU2
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h ⊢
  rcases h with ⟨⟨⟨⟨⟨hs, ⟨hm1, _⟩⟩, hmak⟩, hk⟩, hu⟩, ht⟩
  exact ⟨⟨⟨⟨⟨hs, hm1⟩, hmak⟩, hk⟩, hu⟩, ht⟩

/-- Evrensel red teoremi (decide yok): BLOCKED/kesik veya y1 < 2 olan her kayit Kural-5v3'ten doner. -/
theorem kural5v3_rejects_blocked_or_low_novelty (r : BulguRow)
    (h : r.engelliVeyaKesik = true ∨ r.y1 < 2) :
    kural5v3TamKapali r = false := by
  unfold kural5v3TamKapali
  rcases h with hb | hy
  · simp [hb]
  · have hny : decide (r.y1 >= 2) = false := decide_eq_false (by omega)
    simp [hny]

/-- Liste uzerinde yanlis pozitif sayaci. -/
def countFp (rule : BulguRow -> Bool) (xs : List BulguRow) : Nat :=
  (xs.filter (fun r => rule r && (!r.r2Aday))).length

/-- Evrensel filtre uzunlugu monotonlugu (yapisal liste tumevarimi, decide yok). -/
theorem filter_length_le_of_imp {α : Type} (p q : α -> Bool)
    (himp : ∀ x, p x = true -> q x = true) :
    ∀ (xs : List α), (xs.filter p).length ≤ (xs.filter q).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.filter]
    cases hp : p x with
    | false =>
      cases hq : q x with
      | false => exact filter_length_le_of_imp p q himp xs
      | true =>
        simp only [List.length]
        exact Nat.le_succ_of_le (filter_length_le_of_imp p q himp xs)
    | true =>
      have hq : q x = true := himp x hp
      rw [hq]
      simp only [List.length]
      exact Nat.succ_le_succ (filter_length_le_of_imp p q himp xs)

/-- Evrensel teorem (yapisal liste tumevarimi, decide yok):
    Herhangi bir kohort xs icin FP(Kural-5v3) <= FP(Kural-5v2) <= FP(Kural-5) <= FP(Kural-1) <= FP(Kural-0). -/
theorem evrensel_fp_zinciri_v3 (xs : List BulguRow) :
    countFp kural5v3TamKapali xs ≤ countFp kural5v2MakbuzU2MukEtkin xs ∧
    countFp kural5v2MakbuzU2MukEtkin xs ≤ countFp kural5MakbuzVeU2 xs ∧
    countFp kural5MakbuzVeU2 xs ≤ countFp kural1ToplamT6 xs ∧
    countFp kural1ToplamT6 xs ≤ countFp kural0MevcutT5 xs := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply filter_length_le_of_imp
    intro r hr
    simp only [Bool.and_eq_true] at hr ⊢
    exact ⟨kural5v3_imp_kural5v2 r hr.1, hr.2⟩
  · apply filter_length_le_of_imp
    intro r hr
    simp only [Bool.and_eq_true] at hr ⊢
    exact ⟨kural5v2_imp_kural5 r hr.1, hr.2⟩
  · apply filter_length_le_of_imp
    intro r hr
    unfold kural5MakbuzVeU2 at hr
    unfold kural1ToplamT6
    simp only [Bool.and_eq_true] at hr ⊢
    exact ⟨⟨⟨hr.1.1.1.1.1.1, hr.1.1.1.1.1.2⟩, hr.1.2⟩, hr.2⟩
  · apply filter_length_le_of_imp
    intro r hr
    unfold kural1ToplamT6 at hr
    unfold kural0MevcutT5
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    exact ⟨⟨⟨hr.1.1.1, hr.1.1.2⟩, by omega⟩, hr.2⟩

/-! ## Bolum 3: Sonlu Sayisal Dogrulamalar (norm_num ve decide ile acik sonlu kontrol) -/

/-- Sonlu rasyonel kontrol (norm_num): 90-bulgu 3-dalga kohortunda ikili Cohen's kappa merdiveni. -/
theorem tamgun90_rasyonel_kappa_merdiveni :
    ((344 : ℚ) / 719 < 533 / 1073) ∧
    ((533 : ℚ) / 1073 < 412 / 697) ∧
    ((412 : ℚ) / 697 < 127 / 208) ∧
    ((127 : ℚ) / 208 < 839 / 974) ∧
    ((839 : ℚ) / 974 < 1712 / 1937) ∧
    ((1712 : ℚ) / 1937 < 616 / 631) := by
  norm_num

/-- Sonlu rasyonel kontrol (norm_num): Dalga-3 tam ayristirma kappa(1, 319/900) = 1. -/
theorem dalga3_kural5v3_kappa_tam_bir :
    cohenKappaQ 1 (319 / 900) = 1 ∧
    f1Q 33 4 1 < f1Q 33 0 1 ∧
    f1Q 33 0 1 = 66 / 67 := by
  unfold cohenKappaQ f1Q
  norm_num

/-- 1 Aralik 2026 Dalga-3 (21:26..23:28 UTC) 30 bulguluk canli kohort. -/
def kohort30Dalga3 : List BulguRow := [
  { id := 61, k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  r2Aday := true },
  { id := 62, k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  r2Aday := true },
  { id := 63, k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  r2Aday := true },
  { id := 64, k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  r2Aday := true },
  { id := 65, k1 := 3, y1 := 1, u1 := 2, sapma1 := false, muk1 := false, engelliVeyaKesik := true, diskOk := false, makbuzOk := true, r2Aday := false },
  { id := 66, k1 := 2, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, engelliVeyaKesik := true, diskOk := false, makbuzOk := true, r2Aday := false },
  { id := 67, k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  r2Aday := true },
  { id := 68, k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := true,  r2Aday := true },
  { id := 69, k1 := 3, y1 := 3, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  r2Aday := true },
  { id := 70, k1 := 3, y1 := 1, u1 := 3, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := true,  r2Aday := false },
  { id := 71, k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  r2Aday := true },
  { id := 72, k1 := 2, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, engelliVeyaKesik := true, diskOk := true, makbuzOk := true, r2Aday := false },
  { id := 73, k1 := 3, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  r2Aday := true },
  { id := 74, k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  r2Aday := true },
  { id := 75, k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := true,  r2Aday := true },
  { id := 76, k1 := 2, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := false, r2Aday := false },
  { id := 77, k1 := 3, y1 := 3, u1 := 2, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, r2Aday := false },
  { id := 78, k1 := 3, y1 := 2, u1 := 3, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, r2Aday := false },
  { id := 79, k1 := 2, y1 := 1, u1 := 2, sapma1 := false, muk1 := false, engelliVeyaKesik := true, diskOk := false, makbuzOk := true, r2Aday := false },
  { id := 80, k1 := 2, y1 := 2, u1 := 1, sapma1 := true,  muk1 := false, diskOk := false, makbuzOk := true,  r2Aday := false },
  { id := 81, k1 := 1, y1 := 1, u1 := 1, sapma1 := false, muk1 := false, engelliVeyaKesik := true, diskOk := true, makbuzOk := true, r2Aday := false },
  { id := 82, k1 := 2, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := false, r2Aday := false },
  { id := 83, k1 := 1, y1 := 1, u1 := 0, sapma1 := false, muk1 := false, engelliVeyaKesik := true, diskOk := true, makbuzOk := false, r2Aday := false },
  { id := 84, k1 := 3, y1 := 3, u1 := 3, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, r2Aday := false },
  { id := 85, k1 := 2, y1 := 2, u1 := 2, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, r2Aday := false },
  { id := 86, k1 := 1, y1 := 1, u1 := 1, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, r2Aday := false },
  { id := 87, k1 := 1, y1 := 1, u1 := 1, sapma1 := true,  muk1 := false, diskOk := false, makbuzOk := false, r2Aday := false },
  { id := 88, k1 := 2, y1 := 1, u1 := 2, sapma1 := true,  muk1 := false, diskOk := false, makbuzOk := false, r2Aday := false },
  { id := 89, k1 := 0, y1 := 0, u1 := 0, sapma1 := false, muk1 := false, diskOk := false, makbuzOk := false, r2Aday := false },
  { id := 90, k1 := 3, y1 := 3, u1 := 2, sapma1 := false, muk1 := false, diskOk := true,  makbuzOk := false, r2Aday := false }
]

/-- Sonlu tablo kontrolu (decide): Dalga-3 kohortunda FP sayilari (12 -> 11 -> 4 -> 0) ve TP = 11. -/
theorem dalga3_sonlu_fp_ve_tp_kontrolu :
    kohort30Dalga3.length = 30 ∧
    countFp kural0MevcutT5 kohort30Dalga3 = 12 ∧
    countFp kural1ToplamT6 kohort30Dalga3 = 11 ∧
    countFp kural5v2MakbuzU2MukEtkin kohort30Dalga3 = 4 ∧
    countFp kural5v3TamKapali kohort30Dalga3 = 0 ∧
    (kohort30Dalga3.filter (fun r => kural5v3TamKapali r && r.r2Aday)).length = 11 := by
  decide

#print axioms cohenKappaQ_self_zero
#print axioms cohenKappaQ_one_eq_one
#print axioms cohenKappaQ_strictMono_po
#print axioms precisionQ_strict_anti_fp
#print axioms f1Q_strict_anti_fp
#print axioms allAxesGe2_implies_sumGe6
#print axioms kural5v3_imp_kural5v2
#print axioms kural5v2_imp_kural5
#print axioms kural5v3_rejects_blocked_or_low_novelty
#print axioms evrensel_fp_zinciri_v3
#print axioms tamgun90_rasyonel_kappa_merdiveni
#print axioms dalga3_kural5v3_kappa_tam_bir
#print axioms dalga3_sonlu_fp_ve_tp_kontrolu

end IsGundem03Kural5Mathlib4Soundness
