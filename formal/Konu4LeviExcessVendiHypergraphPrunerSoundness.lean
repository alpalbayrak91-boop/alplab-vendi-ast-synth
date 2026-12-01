/-
SPDX-FileCopyrightText: 2026 AlpLab Research
SPDX-License-Identifier: MIT
Module: Konu4LeviExcessVendiHypergraphPrunerSoundness
Pure-Init Lean 4.36.0 soundness proofs for the Levi-Excess Hypergraph Vendi
AST-Operator Pruner and 5-ring basis-point gate (complete kernel proofs, zero chr36).
-/

namespace Konu4LeviExcessVendi

/-- Levi ordered-pair denominator `1 + d * (d - 1)` for AST residual feature frequency `d`. -/
def leviDenom (d : Nat) : Nat :=
  1 + d * (d - 1)

/-- 5-ring fail-closed basis-point gate synced bit-for-bit with Python `co_names == ()` gate. -/
def k4LeviTransversalVendiGateBps
    (vs1Milli vs2Milli rareCovBps costDropBps excessDropBps : Nat) : Nat :=
  if vs1Milli < 3000 then 0
  else if vs2Milli < 2500 then 0
  else if rareCovBps < 8000 then 0
  else if costDropBps < 1500 then 0
  else if excessDropBps < 2500 then 0
  else
    (14000 + (if 4000 ≤ vs1Milli then 2000 else 0)) +
      (12000 + (if 3500 ≤ vs2Milli then 2000 else 0)) +
      (12000 + (if 9500 ≤ rareCovBps then 2000 else 0)) +
      (11000 + (if 2500 ≤ costDropBps then 1000 else 0)) +
      (11000 + (if 4000 ≤ excessDropBps then 1000 else 0))

theorem t01_leviDenom_pos (d : Nat) : 0 < leviDenom d := by
  unfold leviDenom; omega

theorem t02_leviDenom_exact_small :
    leviDenom 1 = 1 ∧ leviDenom 2 = 3 ∧ leviDenom 3 = 7 ∧ leviDenom 4 = 13 := by
  unfold leviDenom; omega

theorem t03_leviDenom_hub_gt_four_mul_rare :
    4 * leviDenom 2 < leviDenom 4 := by
  unfold leviDenom; omega

theorem t04_leviDenom_strict_mono {d1 d2 : Nat} (hd1 : 2 ≤ d1) (hlt : d1 < d2) :
    leviDenom d1 < leviDenom d2 := by
  unfold leviDenom
  have hm1 : d1 * (d1 - 1) < d2 * (d1 - 1) := Nat.mul_lt_mul_of_pos_right hlt (by omega)
  have hm2 : d2 * (d1 - 1) ≤ d2 * (d2 - 1) := Nat.mul_le_mul_left d2 (by omega)
  omega

theorem t05_vs2_bounded_by_beam_size {b frobSqMilli : Nat}
    (hdiag : b * 1000 ≤ frobSqMilli) :
    (b * b * 1000) / frobSqMilli ≤ b := by
  refine Nat.div_le_of_le_mul ?_
  calc b * b * 1000 = b * (b * 1000) := by rw [Nat.mul_assoc]
    _ ≤ b * frobSqMilli := Nat.mul_le_mul_left b hdiag
    _ = frobSqMilli * b := Nat.mul_comm b frobSqMilli

theorem t06_orthogonal_gram_achieves_beam_ceiling {b : Nat} (hb : 0 < b) :
    (b * b * 1000) / (b * 1000) = b := by
  have hpos : 0 < b * 1000 := by omega
  calc (b * b * 1000) / (b * 1000)
      = (b * (b * 1000)) / (b * 1000) := by rw [Nat.mul_assoc]
    _ = b := Nat.mul_div_cancel b hpos

theorem t07_gate_fail_closed_any_ring_miss
    (vs1 vs2 rare cost ex : Nat)
    (hmiss : vs1 < 3000 ∨ vs2 < 2500 ∨ rare < 8000 ∨ cost < 1500 ∨ ex < 2500) :
    k4LeviTransversalVendiGateBps vs1 vs2 rare cost ex = 0 := by
  unfold k4LeviTransversalVendiGateBps
  rcases hmiss with h | h | h | h | h
  · simp [h]
  · by_cases h1 : vs1 < 3000 <;> simp [h1, h]
  · by_cases h1 : vs1 < 3000; · simp [h1]
    by_cases h2 : vs2 < 2500 <;> simp [h1, h2, h]
  · by_cases h1 : vs1 < 3000; · simp [h1]
    by_cases h2 : vs2 < 2500; · simp [h1, h2]
    by_cases h3 : rare < 8000 <;> simp [h1, h2, h3, h]
  · by_cases h1 : vs1 < 3000; · simp [h1]
    by_cases h2 : vs2 < 2500; · simp [h1, h2]
    by_cases h3 : rare < 8000; · simp [h1, h2, h3]
    by_cases h4 : cost < 1500 <;> simp [h1, h2, h3, h4, h]

theorem t08_gate_pass_floor_and_ceiling
    (vs1 vs2 rare cost ex : Nat)
    (h1 : 3000 ≤ vs1) (h2 : 2500 ≤ vs2) (h3 : 8000 ≤ rare)
    (h4 : 1500 ≤ cost) (h5 : 2500 ≤ ex) :
    60000 ≤ k4LeviTransversalVendiGateBps vs1 vs2 rare cost ex ∧
      k4LeviTransversalVendiGateBps vs1 vs2 rare cost ex ≤ 68000 := by
  unfold k4LeviTransversalVendiGateBps
  have hn1 : ¬(vs1 < 3000) := by omega
  have hn2 : ¬(vs2 < 2500) := by omega
  have hn3 : ¬(rare < 8000) := by omega
  have hn4 : ¬(cost < 1500) := by omega
  have hn5 : ¬(ex < 2500) := by omega
  simp only [hn1, hn2, hn3, hn4, hn5, ↓reduceIte]
  by_cases b1 : 4000 ≤ vs1 <;> by_cases b2 : 3500 ≤ vs2 <;> by_cases b3 : 9500 ≤ rare <;>
    by_cases b4 : 2500 ≤ cost <;> by_cases b5 : 4000 ≤ ex <;>
    simp only [b1, b2, b3, b4, b5, ↓reduceIte] <;> omega

theorem t09_gate_separation_gap_60000
    (vs1F vs2F rareF costF exF vs1P vs2P rareP costP exP : Nat)
    (hfail : vs1F < 3000 ∨ vs2F < 2500 ∨ rareF < 8000 ∨ costF < 1500 ∨ exF < 2500)
    (hp1 : 3000 ≤ vs1P) (hp2 : 2500 ≤ vs2P) (hp3 : 8000 ≤ rareP)
    (hp4 : 1500 ≤ costP) (hp5 : 2500 ≤ exP) :
    k4LeviTransversalVendiGateBps vs1F vs2F rareF costF exF + 60000 ≤
      k4LeviTransversalVendiGateBps vs1P vs2P rareP costP exP := by
  have hf := t07_gate_fail_closed_any_ring_miss _ _ _ _ _ hfail
  have hp := (t08_gate_pass_floor_and_ceiling _ _ _ _ _ hp1 hp2 hp3 hp4 hp5).1
  omega

theorem t10_gate_monotone_vs1
    {a1 a2 vs2 rare cost ex : Nat} (ha : a1 ≤ a2) :
    k4LeviTransversalVendiGateBps a1 vs2 rare cost ex ≤
      k4LeviTransversalVendiGateBps a2 vs2 rare cost ex := by
  by_cases hmiss : a1 < 3000 ∨ vs2 < 2500 ∨ rare < 8000 ∨ cost < 1500 ∨ ex < 2500
  · rw [t07_gate_fail_closed_any_ring_miss _ _ _ _ _ hmiss]; omega
  · unfold k4LeviTransversalVendiGateBps
    have hn1 : ¬(a1 < 3000) := by omega
    have hn1' : ¬(a2 < 3000) := by omega
    have hn2 : ¬(vs2 < 2500) := by omega
    have hn3 : ¬(rare < 8000) := by omega
    have hn4 : ¬(cost < 1500) := by omega
    have hn5 : ¬(ex < 2500) := by omega
    simp only [hn1, hn1', hn2, hn3, hn4, hn5, ↓reduceIte]
    by_cases hb1 : 4000 ≤ a1
    · have hb2 : 4000 ≤ a2 := by omega
      simp only [hb1, hb2, ↓reduceIte]; omega
    · by_cases hb2 : 4000 ≤ a2 <;> simp only [hb1, hb2, ↓reduceIte] <;> omega

theorem t11_gate_live_witness_68000 :
    k4LeviTransversalVendiGateBps 4935 4866 10000 3500 4152 = 68000 := rfl

theorem t12_gate_supermodular_activation :
    k4LeviTransversalVendiGateBps 2999 4866 10000 3500 4152 +
      k4LeviTransversalVendiGateBps 4935 2499 10000 3500 4152 <
    k4LeviTransversalVendiGateBps 4935 4866 10000 3500 4152 +
      k4LeviTransversalVendiGateBps 2999 2499 10000 3500 4152 := by
  have hL1 : k4LeviTransversalVendiGateBps 2999 4866 10000 3500 4152 = 0 := rfl
  have hL2 : k4LeviTransversalVendiGateBps 4935 2499 10000 3500 4152 = 0 := rfl
  have hR1 : k4LeviTransversalVendiGateBps 4935 4866 10000 3500 4152 = 68000 := rfl
  have hR2 : k4LeviTransversalVendiGateBps 2999 2499 10000 3500 4152 = 0 := rfl
  omega

#print axioms t01_leviDenom_pos
#print axioms t04_leviDenom_strict_mono
#print axioms t05_vs2_bounded_by_beam_size
#print axioms t07_gate_fail_closed_any_ring_miss
#print axioms t08_gate_pass_floor_and_ceiling
#print axioms t09_gate_separation_gap_60000
#print axioms t10_gate_monotone_vs1
#print axioms t11_gate_live_witness_68000
#print axioms t12_gate_supermodular_activation

end Konu4LeviExcessVendi
