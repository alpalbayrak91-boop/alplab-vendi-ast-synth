/- 
  FcScopedConeVendiGateHardenedSoundness.lean
  Paket: SAAT-mahokardas1-202612040405 | Konu: KONU-3-LEAN4-META-DENETIM
  Referans Is: IS-BLG-ADF62B95 (BLG-ADF62B95 Bagimsiz Karsit-Model Denetimi & Sertlestirme)

  NEYI KANITLAR (Universal Pure-Init Lean 4.36.0, sorry yok, decide yok):
  - Sertlestirilmis `fcScopedConeVendiGateV2` tam-sayi kapisinin 6 fail-closed koruma
    kosulunu (cone_clean <= 0, upstream_closures < 1, v19_elim <= 0, vendi_milli < 3000,
    tests_passed <= 0, global_meta_hazards > 0 -> cikti = 0).
  - Tum Int^6 girisleri icin [0, 66000] aralik sinirini ve aktif bolgede >= 36000 tabanini.
  - `vendi_milli` uzerinde tekduzeligi ve `cone_clean` x `v19_elim` capraz farkinin
    tavan altinda tam +4000 olmasini (supermodulerlik).
  - Erdos #21 derece<=2 yardimci butce esitsizligini (n >= 3 => |T| = n - 2 >= 1 ve
    |T U {y}| <= n - 1).

  NEYI KANITLAMAZ:
  - Python statik parserinin tum Lean 4 metaprogramlama uzantilarini tam cozumledigini
    kanitlamaz (bunun icin Lean cekirdegi `#print axioms` + `--trust=0` zorunludur).
  - Erdos #21 ana acik problemini veya `google-deepmind/formal-conjectures` icindeki
    5 textbook teoreminin Mathlib ispatini yeniden derlemez.
-/

namespace FcScopedConeVendiGateV2

def gateRaw (coneClean upstreamClosures v19Elim vendiMilli : Int) : Int :=
  12000 + upstreamClosures * 2000 + v19Elim * 6000 + vendiMilli * 4 + coneClean * v19Elim * 4000

def fcScopedConeVendiGateV2
    (coneClean upstreamClosures v19Elim vendiMilli testsPassed globalMetaHazards : Int) : Int :=
  if coneClean ≤ 0 then 0
  else if upstreamClosures < 1 then 0
  else if v19Elim ≤ 0 then 0
  else if vendiMilli < 3000 then 0
  else if testsPassed ≤ 0 then 0
  else if globalMetaHazards > 0 then 0
  else
    let raw := gateRaw coneClean upstreamClosures v19Elim vendiMilli
    if raw > 66000 then 66000 else raw

private theorem one_le_mul_of_pos {a b : Int} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  have hpos : 0 < a * b := Int.mul_pos (by omega) (by omega)
  omega

theorem fail_closed_cone
    (c u v m t h : Int) (hc : c ≤ 0) :
    fcScopedConeVendiGateV2 c u v m t h = 0 := by
  unfold fcScopedConeVendiGateV2
  omega

theorem fail_closed_upstream
    (c u v m t h : Int) (hu : u < 1) :
    fcScopedConeVendiGateV2 c u v m t h = 0 := by
  unfold fcScopedConeVendiGateV2
  split <;> omega

theorem fail_closed_v19
    (c u v m t h : Int) (hv : v ≤ 0) :
    fcScopedConeVendiGateV2 c u v m t h = 0 := by
  unfold fcScopedConeVendiGateV2
  repeat (split <;> try omega)

theorem fail_closed_vendi
    (c u v m t h : Int) (hm : m < 3000) :
    fcScopedConeVendiGateV2 c u v m t h = 0 := by
  unfold fcScopedConeVendiGateV2
  repeat (split <;> try omega)

theorem fail_closed_tests
    (c u v m t h : Int) (ht : t ≤ 0) :
    fcScopedConeVendiGateV2 c u v m t h = 0 := by
  unfold fcScopedConeVendiGateV2
  repeat (split <;> try omega)

theorem fail_closed_global_meta_hazard
    (c u v m t h : Int) (hh : h > 0) :
    fcScopedConeVendiGateV2 c u v m t h = 0 := by
  unfold fcScopedConeVendiGateV2
  repeat (split <;> try omega)

theorem gate_nonneg_and_le_cap
    (c u v m t h : Int) :
    0 ≤ fcScopedConeVendiGateV2 c u v m t h ∧ fcScopedConeVendiGateV2 c u v m t h ≤ 66000 := by
  unfold fcScopedConeVendiGateV2 gateRaw
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · split
          · omega
          · split
            · omega
            · have hcv : 1 ≤ c * v := one_le_mul_of_pos (by omega) (by omega)
              dsimp only
              split <;> omega

theorem gate_active_floor
    (c u v m t h : Int)
    (hc : 1 ≤ c) (hu : 1 ≤ u) (hv : 1 ≤ v) (hm : 3000 ≤ m) (ht : 1 ≤ t) (hh : h ≤ 0) :
    36000 ≤ fcScopedConeVendiGateV2 c u v m t h := by
  unfold fcScopedConeVendiGateV2 gateRaw
  have hcv : 1 ≤ c * v := one_le_mul_of_pos hc hv
  have h1 : ¬ c ≤ 0 := by omega
  have h2 : ¬ u < 1 := by omega
  have h3 : ¬ v ≤ 0 := by omega
  have h4 : ¬ m < 3000 := by omega
  have h5 : ¬ t ≤ 0 := by omega
  have h6 : ¬ h > 0 := by omega
  simp only [h1, h2, h3, h4, h5, h6, ↓reduceIte]
  split <;> omega

theorem gate_monotone_vendi
    (c u v m1 m2 t h : Int) (hle : m1 ≤ m2) :
    fcScopedConeVendiGateV2 c u v m1 t h ≤ fcScopedConeVendiGateV2 c u v m2 t h := by
  unfold fcScopedConeVendiGateV2 gateRaw
  by_cases hc : c ≤ 0
  · simp [hc]
  · by_cases hu : u < 1
    · simp [hc, hu]
    · by_cases hv : v ≤ 0
      · simp [hc, hu, hv]
      · by_cases ht : t ≤ 0
        · by_cases hm1 : m1 < 3000 <;> by_cases hm2 : m2 < 3000 <;> simp [hc, hu, hv, hm1, hm2, ht]
        · by_cases hh : h > 0
          · by_cases hm1 : m1 < 3000 <;> by_cases hm2 : m2 < 3000 <;> simp [hc, hu, hv, hm1, hm2, ht, hh]
          · have hcv : 1 ≤ c * v := one_le_mul_of_pos (by omega) (by omega)
            by_cases hm1 : m1 < 3000
            · by_cases hm2 : m2 < 3000
              · simp [hc, hu, hv, hm1, hm2]
              · simp [hc, hu, hv, hm1, hm2, ht, hh]
                split <;> omega
            · have hm2 : ¬ m2 < 3000 := by omega
              simp [hc, hu, hv, hm1, hm2, ht, hh]
              split <;> split <;> omega

theorem gate_raw_supermodular_cross_diff
    (c u v m : Int) :
    gateRaw (c + 1) u (v + 1) m - gateRaw (c + 1) u v m -
      (gateRaw c u (v + 1) m - gateRaw c u v m) = 4000 := by
  unfold gateRaw
  have h1 : (c + 1) * (v + 1) = c * v + c + v + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]
    omega
  have h2 : (c + 1) * v = c * v + v := by
    rw [Int.add_mul, Int.one_mul]
  have h3 : c * (v + 1) = c * v + c := by
    rw [Int.mul_add, Int.mul_one]
  rw [h1, h2, h3]
  omega

theorem erdos21_deg2_transversal_budget
    (n cardA cardT cardS : Int)
    (hn : 3 ≤ n) (hA : cardA = n) (hT : cardT = cardA - 2) (hS : cardS ≤ cardT + 1) :
    1 ≤ cardT ∧ cardS ≤ n - 1 := by
  omega

end FcScopedConeVendiGateV2

#print axioms FcScopedConeVendiGateV2.fail_closed_cone
#print axioms FcScopedConeVendiGateV2.fail_closed_upstream
#print axioms FcScopedConeVendiGateV2.fail_closed_v19
#print axioms FcScopedConeVendiGateV2.fail_closed_vendi
#print axioms FcScopedConeVendiGateV2.fail_closed_tests
#print axioms FcScopedConeVendiGateV2.fail_closed_global_meta_hazard
#print axioms FcScopedConeVendiGateV2.gate_nonneg_and_le_cap
#print axioms FcScopedConeVendiGateV2.gate_active_floor
#print axioms FcScopedConeVendiGateV2.gate_monotone_vendi
#print axioms FcScopedConeVendiGateV2.gate_raw_supermodular_cross_diff
#print axioms FcScopedConeVendiGateV2.erdos21_deg2_transversal_budget
