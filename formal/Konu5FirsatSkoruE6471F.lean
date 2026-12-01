-- SPDX-License-Identifier: MIT
import Mathlib.Data.Rat.Init
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace Konu5FirsatSkoru

/-- Sabit agirliklar: w1 = 0.20, w2 = 0.45, w3 = 0.15, w4 = 0.20 -/
def w1 : ℚ := 20 / 100
def w2 : ℚ := 45 / 100
def w3 : ℚ := 15 / 100
def w4 : ℚ := 20 / 100

/-- firsat_skoru fonksiyonu: skor = w1*acik_erisim + w2*RSE_iliskisi + w3*tazelik + w4*kanit_sayisi -/
def firsat_skoru (acik_erisim RSE_iliskisi tazelik kanit_sayisi : ℚ) : ℚ :=
  w1 * acik_erisim + w2 * RSE_iliskisi + w3 * tazelik + w4 * kanit_sayisi

/-- Agirliklarin [0, 1] araliginda oldugunun kaniti -/
theorem agirliklar_aralikta :
    (0 ≤ w1 ∧ w1 ≤ 1) ∧
    (0 ≤ w2 ∧ w2 ≤ 1) ∧
    (0 ≤ w3 ∧ w3 ≤ 1) ∧
    (0 ≤ w4 ∧ w4 ≤ 1) := by
  unfold w1 w2 w3 w4
  norm_num

/-- Agirliklarin toplaminin 1 oldugunun kaniti (w1 + w2 + w3 + w4 = 1) -/
theorem agirliklar_toplami_bir : w1 + w2 + w3 + w4 = 1 := by
  unfold w1 w2 w3 w4
  norm_num

/-- Tum girdiler [0, 1] araligindayken firsat_skoru degerinin de [0, 1] araliginda kaldiginin kaniti -/
theorem firsat_skoru_aralikta (a r t k : ℚ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hk0 : 0 ≤ k) (hk1 : k ≤ 1) :
    0 ≤ firsat_skoru a r t k ∧ firsat_skoru a r t k ≤ 1 := by
  unfold firsat_skoru w1 w2 w3 w4
  constructor <;> linarith

/-- RSE iliskisi artisinin firsat skorunu monoton artirdiginin kaniti -/
theorem firsat_skoru_monoton_rse (a r1 r2 t k : ℚ) (h : r1 ≤ r2) :
    firsat_skoru a r1 t k ≤ firsat_skoru a r2 t k := by
  unfold firsat_skoru w1 w2 w3 w4
  linarith

#print axioms agirliklar_aralikta
#print axioms agirliklar_toplami_bir
#print axioms firsat_skoru_aralikta
#print axioms firsat_skoru_monoton_rse

end Konu5FirsatSkoru
