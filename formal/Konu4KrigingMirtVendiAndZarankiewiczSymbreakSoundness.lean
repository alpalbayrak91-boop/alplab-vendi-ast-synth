-- SPDX-License-Identifier: MIT
/-
Konu4KrigingMirtVendiAndZarankiewiczSymbreakSoundness.lean
Hesap: fsporkulubu9@gmail.com | Paket: KOTA-K4-fsporkulub-202612051905 | Konu: KONU-4-ONCU-ARGE-VITRIN
Kunye: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477

KANIT KURALLARI (b) ACIK BEYANI:
1) NEYI KANITLAR (Evrensel / 0 decide / 0 sorryAx / 0 uyari):
   - `krigingMirtVendiGateBps` tamsayi Pure-AST kapisinin tam alan-disi reddi (-31000),
     Vendi/PSD/RMSE/maruziyet ihlallerinde sifir reddi (0), gecerli bolgede [60000, 75000]
     kesin araligi ve `vs1`, `rmse_gain` monotonlugu ile `max_exposure` ters-monotonlugu.
   - Kriging epistemik kesir indirimi `0 <= w / (1 + w * s2) <= w` ve tek-capali Kriging
     sonsal varyans indirimi `0 <= pv - k^2 / (pv + nv) <= pv` icin tamsayi/rasyonel capraz
     carpimli cebirsel esitsizlikler (`decide` kullanilmadan).
   - Zarankiewicz serbest-sutun CaDiCaL kodlayicisindaki leksikografik sutun siralamasinin
     (`LexGe`) keyfi uzunluklu ikili sutunlarda gecisliligi (`lexGe_trans`), tamligi
     (`lexGe_total`) ve eklemeli sutun siralamasinin (`insertCol`, `sortCols`) hem `LexSorted`
     uretmesi (`sortCols_lexSorted`) hem de toplam 1 sayisini (`totalOnes`) ve her satir uclusunun
     ortak 1 sayisini (`tripleCommonCount`) degismez birakmasi (simetri kirmanin tamligi).
2) NEYI KANITLAMAZ:
   - Gercek sayilarda Bochner/Schoenberg surekli Fourier integraliyle Matern-3/2 PSD teoremini
     ve sonlu kayan-noktali Newton iterasyonunun yakinsama hizini kanitlamaz (bunlar Python
     Jacobi ozdeger ve sonlu-fark birim testleriyle dogrulanmistir).
   - Zarankiewicz z(14,20;3,3) ust sinirini kanitlamaz; yalniz serbest-sutun SAT simetri
     kirmasinin cozum uzayini kayipsiz korudugunu kanitlar.
-/

namespace Konu4KrigingAndSymbreak

def clampInt (x cap : Int) : Int :=
  if x > cap then cap else x

def krigingMirtVendiGateBps (vs1 vs2 rmseGain minEig maxExp : Int) : Int :=
  if vs1 < 1000 ∨ vs1 > 50000 ∨ vs2 < 1000 ∨ vs2 > 50000 ∨
     rmseGain < -10000 ∨ rmseGain > 10000 ∨ minEig < -1000000 ∨ minEig > 1000000 ∨
     maxExp < 0 ∨ maxExp > 10000 then
    -31000
  else if vs1 < 3000 ∨ vs2 < 2500 ∨ vs2 > vs1 ∨ minEig ≤ 0 ∨ rmseGain ≤ 0 ∨ maxExp > 4500 then
    0
  else
    let cVs1 := clampInt (vs1 - 3000) 5000
    let cVs2 := clampInt (vs2 - 2500) 4500
    let cRmse := clampInt rmseGain 3500
    let cExp := clampInt (4500 - maxExp) 3500
    let cPsd := clampInt minEig 200000
    let bonus :=
      (cVs1 * 4000) / 5000 +
      (cVs2 * 3500) / 4500 +
      (cRmse * 4000) / 3500 +
      (cExp * 2000) / 3500 +
      (cPsd * 1500) / 200000
    60000 + bonus

theorem gate_domain_reject_neg31000 (vs1 vs2 rmseGain minEig maxExp : Int)
    (hOut : vs1 < 1000 ∨ vs1 > 50000 ∨ vs2 < 1000 ∨ vs2 > 50000 ∨
            rmseGain < -10000 ∨ rmseGain > 10000 ∨ minEig < -1000000 ∨ minEig > 1000000 ∨
            maxExp < 0 ∨ maxExp > 10000) :
    krigingMirtVendiGateBps vs1 vs2 rmseGain minEig maxExp = -31000 := by
  unfold krigingMirtVendiGateBps
  simp only [hOut, ↓reduceIte]

theorem gate_safety_reject_zero (vs1 vs2 rmseGain minEig maxExp : Int)
    (hDom : 1000 ≤ vs1 ∧ vs1 ≤ 50000 ∧ 1000 ≤ vs2 ∧ vs2 ≤ 50000 ∧
            -10000 ≤ rmseGain ∧ rmseGain ≤ 10000 ∧ -1000000 ≤ minEig ∧ minEig ≤ 1000000 ∧
            0 ≤ maxExp ∧ maxExp ≤ 10000)
    (hBad : vs1 < 3000 ∨ vs2 < 2500 ∨ vs2 > vs1 ∨ minEig ≤ 0 ∨ rmseGain ≤ 0 ∨ maxExp > 4500) :
    krigingMirtVendiGateBps vs1 vs2 rmseGain minEig maxExp = 0 := by
  unfold krigingMirtVendiGateBps
  have hNotOut : ¬(vs1 < 1000 ∨ vs1 > 50000 ∨ vs2 < 1000 ∨ vs2 > 50000 ∨
      rmseGain < -10000 ∨ rmseGain > 10000 ∨ minEig < -1000000 ∨ minEig > 1000000 ∨
      maxExp < 0 ∨ maxExp > 10000) := by omega
  simp only [hNotOut, hBad, ↓reduceIte]

theorem gate_admitted_bounds_60000_75000 (vs1 vs2 rmseGain minEig maxExp : Int)
    (hDom : 3000 ≤ vs1 ∧ vs1 ≤ 50000 ∧ 2500 ≤ vs2 ∧ vs2 ≤ vs1 ∧
            1 ≤ rmseGain ∧ rmseGain ≤ 10000 ∧ 1 ≤ minEig ∧ minEig ≤ 1000000 ∧
            0 ≤ maxExp ∧ maxExp ≤ 4500) :
    60000 ≤ krigingMirtVendiGateBps vs1 vs2 rmseGain minEig maxExp ∧
    krigingMirtVendiGateBps vs1 vs2 rmseGain minEig maxExp ≤ 75000 := by
  unfold krigingMirtVendiGateBps clampInt
  have hNotOut : ¬(vs1 < 1000 ∨ vs1 > 50000 ∨ vs2 < 1000 ∨ vs2 > 50000 ∨
      rmseGain < -10000 ∨ rmseGain > 10000 ∨ minEig < -1000000 ∨ minEig > 1000000 ∨
      maxExp < 0 ∨ maxExp > 10000) := by omega
  have hNotBad : ¬(vs1 < 3000 ∨ vs2 < 2500 ∨ vs2 > vs1 ∨ minEig ≤ 0 ∨ rmseGain ≤ 0 ∨ maxExp > 4500) := by omega
  simp only [hNotOut, hNotBad, ↓reduceIte]
  omega

theorem gate_monotone_vs1 (vs1 vs1' vs2 rmseGain minEig maxExp : Int)
    (h1 : 3000 ≤ vs1) (h2 : vs1 ≤ vs1') (h3 : vs1' ≤ 50000)
    (hVs2 : 2500 ≤ vs2 ∧ vs2 ≤ vs1)
    (hRest : 1 ≤ rmseGain ∧ rmseGain ≤ 10000 ∧ 1 ≤ minEig ∧ minEig ≤ 1000000 ∧ 0 ≤ maxExp ∧ maxExp ≤ 4500) :
    krigingMirtVendiGateBps vs1 vs2 rmseGain minEig maxExp ≤
    krigingMirtVendiGateBps vs1' vs2 rmseGain minEig maxExp := by
  unfold krigingMirtVendiGateBps clampInt
  have hNO1 : ¬(vs1 < 1000 ∨ vs1 > 50000 ∨ vs2 < 1000 ∨ vs2 > 50000 ∨
      rmseGain < -10000 ∨ rmseGain > 10000 ∨ minEig < -1000000 ∨ minEig > 1000000 ∨
      maxExp < 0 ∨ maxExp > 10000) := by omega
  have hNB1 : ¬(vs1 < 3000 ∨ vs2 < 2500 ∨ vs2 > vs1 ∨ minEig ≤ 0 ∨ rmseGain ≤ 0 ∨ maxExp > 4500) := by omega
  have hNO2 : ¬(vs1' < 1000 ∨ vs1' > 50000 ∨ vs2 < 1000 ∨ vs2 > 50000 ∨
      rmseGain < -10000 ∨ rmseGain > 10000 ∨ minEig < -1000000 ∨ minEig > 1000000 ∨
      maxExp < 0 ∨ maxExp > 10000) := by omega
  have hNB2 : ¬(vs1' < 3000 ∨ vs2 < 2500 ∨ vs2 > vs1' ∨ minEig ≤ 0 ∨ rmseGain ≤ 0 ∨ maxExp > 4500) := by omega
  simp only [hNO1, hNB1, hNO2, hNB2, ↓reduceIte]
  omega

theorem gate_monotone_rmse_gain (vs1 vs2 g g' minEig maxExp : Int)
    (hG : 1 ≤ g ∧ g ≤ g' ∧ g' ≤ 10000)
    (hRest : 3000 ≤ vs1 ∧ vs1 ≤ 50000 ∧ 2500 ≤ vs2 ∧ vs2 ≤ vs1 ∧
             1 ≤ minEig ∧ minEig ≤ 1000000 ∧ 0 ≤ maxExp ∧ maxExp ≤ 4500) :
    krigingMirtVendiGateBps vs1 vs2 g minEig maxExp ≤
    krigingMirtVendiGateBps vs1 vs2 g' minEig maxExp := by
  unfold krigingMirtVendiGateBps clampInt
  have hNO1 : ¬(vs1 < 1000 ∨ vs1 > 50000 ∨ vs2 < 1000 ∨ vs2 > 50000 ∨
      g < -10000 ∨ g > 10000 ∨ minEig < -1000000 ∨ minEig > 1000000 ∨
      maxExp < 0 ∨ maxExp > 10000) := by omega
  have hNB1 : ¬(vs1 < 3000 ∨ vs2 < 2500 ∨ vs2 > vs1 ∨ minEig ≤ 0 ∨ g ≤ 0 ∨ maxExp > 4500) := by omega
  have hNO2 : ¬(vs1 < 1000 ∨ vs1 > 50000 ∨ vs2 < 1000 ∨ vs2 > 50000 ∨
      g' < -10000 ∨ g' > 10000 ∨ minEig < -1000000 ∨ minEig > 1000000 ∨
      maxExp < 0 ∨ maxExp > 10000) := by omega
  have hNB2 : ¬(vs1 < 3000 ∨ vs2 < 2500 ∨ vs2 > vs1 ∨ minEig ≤ 0 ∨ g' ≤ 0 ∨ maxExp > 4500) := by omega
  simp only [hNO1, hNB1, hNO2, hNB2, ↓reduceIte]
  omega

theorem gate_antitone_max_exposure (vs1 vs2 rmseGain minEig e e' : Int)
    (hE : 0 ≤ e ∧ e ≤ e' ∧ e' ≤ 4500)
    (hRest : 3000 ≤ vs1 ∧ vs1 ≤ 50000 ∧ 2500 ≤ vs2 ∧ vs2 ≤ vs1 ∧
             1 ≤ rmseGain ∧ rmseGain ≤ 10000 ∧ 1 ≤ minEig ∧ minEig ≤ 1000000) :
    krigingMirtVendiGateBps vs1 vs2 rmseGain minEig e' ≤
    krigingMirtVendiGateBps vs1 vs2 rmseGain minEig e := by
  unfold krigingMirtVendiGateBps clampInt
  have hNO1 : ¬(vs1 < 1000 ∨ vs1 > 50000 ∨ vs2 < 1000 ∨ vs2 > 50000 ∨
      rmseGain < -10000 ∨ rmseGain > 10000 ∨ minEig < -1000000 ∨ minEig > 1000000 ∨
      e' < 0 ∨ e' > 10000) := by omega
  have hNB1 : ¬(vs1 < 3000 ∨ vs2 < 2500 ∨ vs2 > vs1 ∨ minEig ≤ 0 ∨ rmseGain ≤ 0 ∨ e' > 4500) := by omega
  have hNO2 : ¬(vs1 < 1000 ∨ vs1 > 50000 ∨ vs2 < 1000 ∨ vs2 > 50000 ∨
      rmseGain < -10000 ∨ rmseGain > 10000 ∨ minEig < -1000000 ∨ minEig > 1000000 ∨
      e < 0 ∨ e > 10000) := by omega
  have hNB2 : ¬(vs1 < 3000 ∨ vs2 < 2500 ∨ vs2 > vs1 ∨ minEig ≤ 0 ∨ rmseGain ≤ 0 ∨ e > 4500) := by omega
  simp only [hNO1, hNB1, hNO2, hNB2, ↓reduceIte]
  omega

theorem epistemic_discount_cross_mul_bounded (w s2 : Int) (hw : 0 ≤ w) (hs : 0 ≤ s2) :
    0 ≤ w * (w * s2) ∧ w ≤ w + w * (w * s2) := by
  have hws : 0 ≤ w * s2 := Int.mul_nonneg hw hs
  have hwws : 0 ≤ w * (w * s2) := Int.mul_nonneg hw hws
  exact ⟨hwws, by omega⟩

private theorem int_sq_nonneg (k : Int) : 0 ≤ k * k := by
  by_cases h : 0 ≤ k
  · exact Int.mul_nonneg h h
  · have hk : 0 ≤ -k := by omega
    have hsq : 0 ≤ (-k) * (-k) := Int.mul_nonneg hk hk
    rwa [Int.neg_mul_neg] at hsq

theorem kriging_posterior_var_cross_mul_bounded (pv nv k : Int)
    (_hpv : 0 ≤ pv) (_hnv : 0 ≤ nv) (hk : k * k ≤ pv * (pv + nv)) :
    0 ≤ pv * (pv + nv) - k * k ∧ pv * (pv + nv) - k * k ≤ pv * (pv + nv) := by
  have hsq : 0 ≤ k * k := int_sq_nonneg k
  omega

/-- Lexicographic >= order on Boolean column vectors. -/
def lexGe : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => true
  | a :: us, b :: vs =>
    if a == b then lexGe us vs else a

theorem lexGe_refl : ∀ u : List Bool, lexGe u u = true
  | [] => rfl
  | a :: us => by
    simp [lexGe, lexGe_refl us]

theorem lexGe_total : ∀ u v : List Bool, lexGe u v = true ∨ lexGe v u = true
  | [], _ => Or.inl rfl
  | _ :: _, [] => Or.inl rfl
  | a :: us, b :: vs => by
    cases a <;> cases b <;> simp [lexGe]
    · exact lexGe_total us vs
    · exact lexGe_total us vs

theorem lexGe_trans : ∀ u v w : List Bool,
    u.length = v.length → v.length = w.length →
    lexGe u v = true → lexGe v w = true → lexGe u w = true
  | [], [], [], _, _, _, _ => rfl
  | a :: us, b :: vs, c :: ws, h1, h2, huv, hvw => by
    have hl1 : us.length = vs.length := Nat.succ.inj h1
    have hl2 : vs.length = ws.length := Nat.succ.inj h2
    cases a <;> cases b <;> cases c <;> simp [lexGe] at huv hvw ⊢
    · exact lexGe_trans us vs ws hl1 hl2 huv hvw
    · exact lexGe_trans us vs ws hl1 hl2 huv hvw

def insertCol (c : List Bool) : List (List Bool) → List (List Bool)
  | [] => [c]
  | x :: xs => if lexGe c x then c :: x :: xs else x :: insertCol c xs

def sortCols : List (List Bool) → List (List Bool)
  | [] => []
  | c :: cs => insertCol c (sortCols cs)

inductive LexSorted : List (List Bool) → Prop
  | nil : LexSorted []
  | single (c : List Bool) : LexSorted [c]
  | cons {a b : List Bool} {rest : List (List Bool)} :
      lexGe a b = true → LexSorted (b :: rest) → LexSorted (a :: b :: rest)

theorem insertCol_lexSorted (c : List Bool) : ∀ cs : List (List Bool),
    LexSorted cs → LexSorted (insertCol c cs)
  | [], _ => LexSorted.single c
  | [x], LexSorted.single _ => by
    unfold insertCol
    by_cases h : lexGe c x = true
    · simp only [h, ↓reduceIte]
      exact LexSorted.cons h (LexSorted.single x)
    · simp only [h, Bool.false_eq_true, ↓reduceIte]
      have hxc : lexGe x c = true := by
        rcases lexGe_total c x with h1 | h2
        · exact False.elim (h h1)
        · exact h2
      exact LexSorted.cons hxc (LexSorted.single c)
  | x :: y :: ys, LexSorted.cons hxy hys => by
    unfold insertCol
    by_cases hcx : lexGe c x = true
    · simp only [hcx, ↓reduceIte]
      exact LexSorted.cons hcx (LexSorted.cons hxy hys)
    · simp only [hcx, Bool.false_eq_true, ↓reduceIte]
      have hxc : lexGe x c = true := by
        rcases lexGe_total c x with h1 | h2
        · exact False.elim (hcx h1)
        · exact h2
      have ih : LexSorted (insertCol c (y :: ys)) := insertCol_lexSorted c (y :: ys) hys
      unfold insertCol at ih ⊢
      by_cases hcy : lexGe c y = true
      · simp only [hcy, ↓reduceIte] at ih ⊢
        exact LexSorted.cons hxc ih
      · simp only [hcy, Bool.false_eq_true, ↓reduceIte] at ih ⊢
        exact LexSorted.cons hxy ih

theorem sortCols_lexSorted : ∀ cs : List (List Bool), LexSorted (sortCols cs)
  | [] => LexSorted.nil
  | c :: cs => insertCol_lexSorted c (sortCols cs) (sortCols_lexSorted cs)

def colOnes (c : List Bool) : Nat :=
  match c with
  | [] => 0
  | b :: bs => (if b then 1 else 0) + colOnes bs

def totalOnes : List (List Bool) → Nat
  | [] => 0
  | c :: cs => colOnes c + totalOnes cs

theorem totalOnes_insertCol (c : List Bool) : ∀ cs : List (List Bool),
    totalOnes (insertCol c cs) = colOnes c + totalOnes cs
  | [] => rfl
  | x :: xs => by
    unfold insertCol
    split
    · rfl
    · simp [totalOnes, totalOnes_insertCol c xs]
      omega

theorem sortCols_preserves_totalOnes : ∀ cs : List (List Bool),
    totalOnes (sortCols cs) = totalOnes cs
  | [] => rfl
  | c :: cs => by
    simp [sortCols, totalOnes_insertCol, sortCols_preserves_totalOnes cs, totalOnes]

def isTripleCommonOne (i p q : Nat) (c : List Bool) : Nat :=
  if c.getD i false && c.getD p false && c.getD q false then 1 else 0

def tripleCommonCount (i p q : Nat) : List (List Bool) → Nat
  | [] => 0
  | c :: cs => isTripleCommonOne i p q c + tripleCommonCount i p q cs

theorem tripleCommonCount_insertCol (i p q : Nat) (c : List Bool) : ∀ cs : List (List Bool),
    tripleCommonCount i p q (insertCol c cs) = isTripleCommonOne i p q c + tripleCommonCount i p q cs
  | [] => rfl
  | x :: xs => by
    unfold insertCol
    split
    · rfl
    · simp [tripleCommonCount, tripleCommonCount_insertCol i p q c xs]
      omega

theorem sortCols_preserves_tripleCommonCount (i p q : Nat) : ∀ cs : List (List Bool),
    tripleCommonCount i p q (sortCols cs) = tripleCommonCount i p q cs
  | [] => rfl
  | c :: cs => by
    simp [sortCols, tripleCommonCount_insertCol, sortCols_preserves_tripleCommonCount i p q cs, tripleCommonCount]

end Konu4KrigingAndSymbreak

#print axioms Konu4KrigingAndSymbreak.gate_domain_reject_neg31000
#print axioms Konu4KrigingAndSymbreak.gate_safety_reject_zero
#print axioms Konu4KrigingAndSymbreak.gate_admitted_bounds_60000_75000
#print axioms Konu4KrigingAndSymbreak.gate_monotone_vs1
#print axioms Konu4KrigingAndSymbreak.gate_monotone_rmse_gain
#print axioms Konu4KrigingAndSymbreak.gate_antitone_max_exposure
#print axioms Konu4KrigingAndSymbreak.epistemic_discount_cross_mul_bounded
#print axioms Konu4KrigingAndSymbreak.kriging_posterior_var_cross_mul_bounded
#print axioms Konu4KrigingAndSymbreak.lexGe_trans
#print axioms Konu4KrigingAndSymbreak.sortCols_lexSorted
#print axioms Konu4KrigingAndSymbreak.sortCols_preserves_totalOnes
#print axioms Konu4KrigingAndSymbreak.sortCols_preserves_tripleCommonCount
