-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Research
-- SPDX-License-Identifier: MIT
/-!
================================================================================
Konu4RefereeCalibrationGateSoundness.lean
Package: FLEX-202612052047-D3ECC0 | Task: IS-GUNDEM-03 / KONU-4-ONCU-ARGE-VITRIN
Pure-Init Lean 4.36.0 (zero Mathlib imports, zero incomplete proofs)
================================================================================
-/

namespace Konu4RefereeCalibrationGateSoundness

structure CoiRecord6 where
  kaynakAjan : Nat
  atananHesap : Nat
  paketOwner : Nat
  kanitOwner : Nat
  ureticiAjan : Nat
  ciktiOwner : Nat
  deriving DecidableEq, Repr

def coi6Clean (rev : Nat) (r : CoiRecord6) : Bool :=
  (rev != r.kaynakAjan) &&
  (rev != r.atananHesap) &&
  (rev != r.paketOwner) &&
  (rev != r.kanitOwner) &&
  (rev != r.ureticiAjan) &&
  (rev != r.ciktiOwner)

inductive Decision where
  | zayif
  | zayifAltMukerrer
  | adayMakbuzDogrula
  | adayUstunDevir
  | aday
  deriving DecidableEq, Repr

def kural5v5
    (s k y u tau : Nat)
    (engelli sapma mukerrer makbuz : Bool)
    (inc : Option Nat) : Decision :=
  if engelli || sapma || mukerrer then
    Decision.zayif
  else if s < tau then
    Decision.zayif
  else if k < 2 then
    Decision.zayif
  else if u < 2 then
    Decision.zayif
  else if y < 1 then
    Decision.zayif
  else
    match inc with
    | some incScore =>
      if s <= incScore then
        Decision.zayifAltMukerrer
      else if !makbuz then
        Decision.adayMakbuzDogrula
      else
        Decision.adayUstunDevir
    | none =>
      if !makbuz then
        Decision.adayMakbuzDogrula
      else
        Decision.aday

def isPromotedOrReprobe : Decision -> Bool
  | Decision.zayif => false
  | Decision.zayifAltMukerrer => false
  | Decision.adayMakbuzDogrula => true
  | Decision.adayUstunDevir => true
  | Decision.aday => true

def l1BinaryShiftLoss (nZero nPos : Nat) (stepOne : Bool) : Nat :=
  if stepOne then nZero else nPos

def clampInt (x hi : Int) : Int :=
  if x > hi then hi else x

def validDomainProp (qwk ac2 vs1 vs2 eig gain : Int) : Prop :=
  -10000 ≤ qwk ∧ qwk ≤ 10000 ∧
  -10000 ≤ ac2 ∧ ac2 ≤ 10000 ∧
  1000 ≤ vs1 ∧ vs1 ≤ 50000 ∧
  1000 ≤ vs2 ∧ vs2 ≤ 50000 ∧
  -1000000 ≤ eig ∧ eig ≤ 1000000 ∧
  -10000 ≤ gain ∧ gain ≤ 10000

def certifiedFloorProp (qwk ac2 vs1 vs2 eig gain : Int) : Prop :=
  7500 ≤ qwk ∧
  7500 ≤ ac2 ∧
  4000 ≤ vs1 ∧
  3000 ≤ vs2 ∧
  vs2 ≤ vs1 ∧
  0 < eig ∧
  0 < gain

def gateBaseBps (qwk ac2 vs1 vs2 eig : Int) : Int :=
  let cQwk := clampInt (qwk - 7500) 2500
  let cAc2 := clampInt (ac2 - 7500) 2500
  let cVs1 := clampInt (vs1 - 4000) 10000
  let cVs2 := clampInt (vs2 - 3000) 8000
  let cPsd := clampInt eig 200000
  60000 +
    (cQwk * 3500) / 2500 +
    (cAc2 * 2500) / 2500 +
    (cVs1 * 2500) / 10000 +
    (cVs2 * 2500) / 8000 +
    (cPsd * 1500) / 200000

def gateBps (qwk ac2 vs1 vs2 eig gain : Int) : Int :=
  if qwk < -10000 || qwk > 10000 || ac2 < -10000 || ac2 > 10000 ||
     vs1 < 1000 || vs1 > 50000 || vs2 < 1000 || vs2 > 50000 ||
     eig < -1000000 || eig > 1000000 || gain < -10000 || gain > 10000 then
    -31000
  else if qwk < 7500 || ac2 < 7500 || vs1 < 4000 || vs2 < 3000 ||
          vs1 < vs2 || eig ≤ 0 || gain ≤ 0 then
    0
  else
    gateBaseBps qwk ac2 vs1 vs2 eig + ((clampInt gain 4000) * 2500) / 4000

private theorem gateBps_eq_certified
    (qwk ac2 vs1 vs2 eig gain : Int)
    (hdom : validDomainProp qwk ac2 vs1 vs2 eig gain)
    (hcert : certifiedFloorProp qwk ac2 vs1 vs2 eig gain) :
    gateBps qwk ac2 vs1 vs2 eig gain =
      gateBaseBps qwk ac2 vs1 vs2 eig + ((clampInt gain 4000) * 2500) / 4000 := by
  rcases hdom with ⟨hq1, hq2, ha1, ha2, hv1a, hv1b, hv2a, hv2b, he1, he2, hg1, hg2⟩
  rcases hcert with ⟨hcq, hca, hcv1, hcv2, hcvs, hce, hcg⟩
  unfold gateBps
  split
  · rename_i hbadDom
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hbadDom
    omega
  · split
    · rename_i _ hbadCert
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hbadCert
      omega
    · rfl

theorem coi6Clean_soundness (rev : Nat) (r : CoiRecord6)
    (h : coi6Clean rev r = true) :
    rev ≠ r.kaynakAjan ∧
    rev ≠ r.atananHesap ∧
    rev ≠ r.paketOwner ∧
    rev ≠ r.kanitOwner ∧
    rev ≠ r.ureticiAjan ∧
    rev ≠ r.ciktiOwner := by
  unfold coi6Clean at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩

theorem coi6Clean_blocks_proxy_leak (rev : Nat) (r : CoiRecord6)
    (hself : r.atananHesap = rev) :
    coi6Clean rev r = false := by
  unfold coi6Clean
  subst hself
  simp

theorem kural5v5_rejects_integrity_flags
    (s k y u tau : Nat) (engelli sapma mukerrer makbuz : Bool) (inc : Option Nat)
    (hflag : engelli = true ∨ sapma = true ∨ mukerrer = true) :
    kural5v5 s k y u tau engelli sapma mukerrer makbuz inc = Decision.zayif := by
  unfold kural5v5
  cases hflag with
  | inl h1 => simp [h1]
  | inr h23 =>
    cases h23 with
    | inl h2 => simp [h2]
    | inr h3 => simp [h3]

theorem kural5v5_rejects_subthreshold
    (s k y u tau : Nat) (engelli sapma mukerrer makbuz : Bool) (inc : Option Nat)
    (hsub : s < tau ∨ k < 2 ∨ u < 2 ∨ y < 1) :
    kural5v5 s k y u tau engelli sapma mukerrer makbuz inc = Decision.zayif := by
  unfold kural5v5
  by_cases hf : (engelli || sapma || mukerrer) = true
  · simp [hf]
  · simp only [hf]
    rcases hsub with hs | hk | hu | hy
    · simp [hs]
    · by_cases hs : s < tau <;> simp [hs, hk]
    · by_cases hs : s < tau
      · simp [hs]
      · by_cases hk : k < 2 <;> simp [hs, hk, hu]
    · by_cases hs : s < tau
      · simp [hs]
      · by_cases hk : k < 2
        · simp [hs, hk]
        · by_cases hu : u < 2 <;> simp [hs, hk, hu, hy]

theorem kural5v5_incumbent_upgrade_sound
    (s k y u tau incScore : Nat)
    (hs : tau ≤ s) (hk : 2 ≤ k) (hu : 2 ≤ u) (hy : 1 ≤ y) (hgt : incScore < s) :
    kural5v5 s k y u tau false false false true (some incScore) = Decision.adayUstunDevir := by
  unfold kural5v5
  have hns : ¬ (s < tau) := by omega
  have hnk : ¬ (k < 2) := by omega
  have hnu : ¬ (u < 2) := by omega
  have hny : ¬ (y < 1) := by omega
  have hnle : ¬ (s ≤ incScore) := by omega
  simp [hns, hnk, hnu, hny, hnle]

theorem kural5v5_incumbent_blocks_nonimproving
    (s k y u tau incScore : Nat)
    (hs : tau ≤ s) (hk : 2 ≤ k) (hu : 2 ≤ u) (hy : 1 ≤ y) (hle : s ≤ incScore) :
    kural5v5 s k y u tau false false false true (some incScore) = Decision.zayifAltMukerrer := by
  unfold kural5v5
  have hns : ¬ (s < tau) := by omega
  have hnk : ¬ (k < 2) := by omega
  have hnu : ¬ (u < 2) := by omega
  have hny : ¬ (y < 1) := by omega
  simp [hns, hnk, hnu, hny, hle]

theorem kural5v5_makbuz_decoupled_reprobe
    (s k y u tau : Nat)
    (hs : tau ≤ s) (hk : 2 ≤ k) (hu : 2 ≤ u) (hy : 1 ≤ y) :
    kural5v5 s k y u tau false false false false none = Decision.adayMakbuzDogrula := by
  unfold kural5v5
  have hns : ¬ (s < tau) := by omega
  have hnk : ¬ (k < 2) := by omega
  have hnu : ¬ (u < 2) := by omega
  have hny : ¬ (y < 1) := by omega
  simp [hns, hnk, hnu, hny]

theorem kural5v5_monotone_in_score
    (s1 s2 k y u tau : Nat) (makbuz : Bool)
    (hle : s1 ≤ s2)
    (h1 : isPromotedOrReprobe (kural5v5 s1 k y u tau false false false makbuz none) = true) :
    isPromotedOrReprobe (kural5v5 s2 k y u tau false false false makbuz none) = true := by
  unfold kural5v5 at h1 ⊢
  by_cases hs1 : s1 < tau
  · simp [hs1, isPromotedOrReprobe] at h1
  · have hs2 : ¬ (s2 < tau) := by omega
    by_cases hk : k < 2
    · simp [hs1, hk, isPromotedOrReprobe] at h1
    · by_cases hu : u < 2
      · simp [hs1, hk, hu, isPromotedOrReprobe] at h1
      · by_cases hy : y < 1
        · simp [hs1, hk, hu, hy, isPromotedOrReprobe] at h1
        · cases makbuz <;> simp [hs2, hk, hu, hy, isPromotedOrReprobe]

theorem subhalf_deadzone_inflates_l1_loss
    (nZero nPos : Nat) (hmaj : nPos < nZero) :
    l1BinaryShiftLoss nZero nPos false < l1BinaryShiftLoss nZero nPos true := by
  unfold l1BinaryShiftLoss
  simpa using hmaj

theorem gateBps_rejects_invalid_or_noncertified
    (qwk ac2 vs1 vs2 eig gain : Int)
    (hbad : eig ≤ 0 ∨ gain ≤ 0 ∨ vs1 < vs2) :
    gateBps qwk ac2 vs1 vs2 eig gain ≤ 0 := by
  unfold gateBps
  split
  · omega
  · have hrej : (decide (qwk < 7500) || decide (ac2 < 7500) || decide (vs1 < 4000) ||
                 decide (vs2 < 3000) || decide (vs1 < vs2) || decide (eig ≤ 0) ||
                 decide (gain ≤ 0)) = true := by
      rcases hbad with heig | hgain | hvs
      · simp [heig]
      · simp [hgain]
      · simp [hvs]
    simp [hrej]

theorem gateBps_certified_range
    (qwk ac2 vs1 vs2 eig gain : Int)
    (hdom : validDomainProp qwk ac2 vs1 vs2 eig gain)
    (hcert : certifiedFloorProp qwk ac2 vs1 vs2 eig gain) :
    60000 ≤ gateBps qwk ac2 vs1 vs2 eig gain ∧
    gateBps qwk ac2 vs1 vs2 eig gain ≤ 75000 := by
  rw [gateBps_eq_certified qwk ac2 vs1 vs2 eig gain hdom hcert]
  rcases hdom with ⟨hq1, hq2, ha1, ha2, hv1a, hv1b, hv2a, hv2b, he1, he2, hg1, hg2⟩
  rcases hcert with ⟨hcq, hca, hcv1, hcv2, hcvs, hce, hcg⟩
  unfold gateBaseBps clampInt
  dsimp only
  split <;> split <;> split <;> split <;> split <;> split <;> omega

theorem gateBps_monotone_in_loo_gain
    (qwk ac2 vs1 vs2 eig g1 g2 : Int)
    (hle : g1 ≤ g2)
    (hdom1 : validDomainProp qwk ac2 vs1 vs2 eig g1)
    (hdom2 : validDomainProp qwk ac2 vs1 vs2 eig g2)
    (hcert1 : certifiedFloorProp qwk ac2 vs1 vs2 eig g1)
    (hcert2 : certifiedFloorProp qwk ac2 vs1 vs2 eig g2) :
    gateBps qwk ac2 vs1 vs2 eig g1 ≤ gateBps qwk ac2 vs1 vs2 eig g2 := by
  rw [gateBps_eq_certified qwk ac2 vs1 vs2 eig g1 hdom1 hcert1]
  rw [gateBps_eq_certified qwk ac2 vs1 vs2 eig g2 hdom2 hcert2]
  unfold clampInt
  have hdiv : ((if g1 > 4000 then 4000 else g1) * 2500) / 4000 ≤
              ((if g2 > 4000 then 4000 else g2) * 2500) / 4000 := by
    split <;> split <;> omega
  omega

end Konu4RefereeCalibrationGateSoundness

#print axioms Konu4RefereeCalibrationGateSoundness.coi6Clean_soundness
#print axioms Konu4RefereeCalibrationGateSoundness.coi6Clean_blocks_proxy_leak
#print axioms Konu4RefereeCalibrationGateSoundness.kural5v5_rejects_integrity_flags
#print axioms Konu4RefereeCalibrationGateSoundness.kural5v5_rejects_subthreshold
#print axioms Konu4RefereeCalibrationGateSoundness.kural5v5_incumbent_upgrade_sound
#print axioms Konu4RefereeCalibrationGateSoundness.kural5v5_incumbent_blocks_nonimproving
#print axioms Konu4RefereeCalibrationGateSoundness.kural5v5_makbuz_decoupled_reprobe
#print axioms Konu4RefereeCalibrationGateSoundness.kural5v5_monotone_in_score
#print axioms Konu4RefereeCalibrationGateSoundness.subhalf_deadzone_inflates_l1_loss
#print axioms Konu4RefereeCalibrationGateSoundness.gateBps_rejects_invalid_or_noncertified
#print axioms Konu4RefereeCalibrationGateSoundness.gateBps_certified_range
#print axioms Konu4RefereeCalibrationGateSoundness.gateBps_monotone_in_loo_gain
