/-
SPDX-FileCopyrightText: 2026 AlpLab Research
SPDX-License-Identifier: MIT

KONU-4 Quadruple-Incidence & Hub-Cooccurrence Vendi AST-Operator Soundness
Pure-Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`, zero unproven-axiom, zero `decide`, zero ASCII-36).
-/

namespace Konu4QuadrupleCooccurVendi

def k4QuadrupleCooccurVendiGateBps
    (vs1Milli vs2Milli hubPairCovBps quadDropBps costDropBps : Nat) : Nat :=
  if vs1Milli < 3200 ∨ vs1Milli > 12000 then 0
  else if vs2Milli < 2800 ∨ vs2Milli > 12000 then 0
  else if hubPairCovBps < 7500 ∨ hubPairCovBps > 10000 then 0
  else if quadDropBps < 3000 ∨ quadDropBps > 10000 then 0
  else if costDropBps < 2000 ∨ costDropBps > 10000 then 0
  else
    (13000 + (if 4200 <= vs1Milli then 2000 else 0)) +
    (12000 + (if 4000 <= vs2Milli then 2000 else 0)) +
    (12000 + (if 9000 <= hubPairCovBps then 2000 else 0)) +
    (12000 + (if 5000 <= quadDropBps then 2000 else 0)) +
    (11000 + (if 3500 <= costDropBps then 2000 else 0)) +
    (if 4000 <= vs2Milli ∧ 9000 <= hubPairCovBps ∧ 5000 <= quadDropBps then 1000 else 0)

theorem cooccur_one_or_two_quad_eq {c : Nat} (hge : 1 <= c) (hle : c <= 2) :
    c * (c - 1) + 2 = 2 * c := by
  match c with
  | 0 => omega
  | 1 => rfl
  | 2 => rfl
  | _ + 3 => omega

theorem two_mul_add_excess_le_mul_pred (m : Nat) :
    2 * m + (if 3 <= m then 2 else 0) <= m * (m - 1) + 2 * (if m = 0 then 0 else 1) := by
  match m with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | k + 3 =>
    have hm : (k + 3) * 2 <= (k + 3) * (k + 2) := Nat.mul_le_mul_left (k + 3) (by omega)
    have hs : k + 3 - 1 = k + 2 := by omega
    split <;> split <;> rw [hs] <;> omega

theorem four_mul_add_gap_le_mul_pred_add_six (d : Nat) :
    4 * d + (if d ≠ 2 ∧ d ≠ 3 then 2 else 0) <= d * (d - 1) + 6 := by
  match d with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | 4 => simp
  | k + 5 =>
    have hm : (k + 5) * 4 <= (k + 5) * (k + 4) := Nat.mul_le_mul_left (k + 5) (by omega)
    have hs : k + 5 - 1 = k + 4 := by omega
    split <;> rw [hs] <;> omega

theorem two_mul_add_zero_pen_le_of_le_two {m : Nat} (hm : m <= 2) :
    2 * m + (if m = 0 then 2 else 0) <= m * (m - 1) + 2 := by
  match m with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | _ + 3 => omega

theorem f4_pigeonhole_contradiction {eCard n1 n2 n3 v4Card : Nat}
    (he : eCard = 4) (hn1 : n1 = 2) (hn2 : n2 = 2) (hn3 : n3 = 2)
    (hv4 : v4Card = 9) (hsub : eCard + (n1 + n2 + n3) <= v4Card) : False := by
  omega

theorem gate_fail_closed_vs1_low {v1 v2 hp qd cd : Nat} (h : v1 < 3200) :
    k4QuadrupleCooccurVendiGateBps v1 v2 hp qd cd = 0 := by
  unfold k4QuadrupleCooccurVendiGateBps
  have hc : v1 < 3200 ∨ v1 > 12000 := Or.inl h
  simp only [hc, ↓reduceIte]

theorem gate_fail_closed_vs2_low {v1 v2 hp qd cd : Nat} (h : v2 < 2800) :
    k4QuadrupleCooccurVendiGateBps v1 v2 hp qd cd = 0 := by
  unfold k4QuadrupleCooccurVendiGateBps
  have hc : v2 < 2800 ∨ v2 > 12000 := Or.inl h
  simp only [hc, ↓reduceIte, ite_self]

theorem gate_fail_closed_hub_cov_low {v1 v2 hp qd cd : Nat} (h : hp < 7500) :
    k4QuadrupleCooccurVendiGateBps v1 v2 hp qd cd = 0 := by
  unfold k4QuadrupleCooccurVendiGateBps
  have hc : hp < 7500 ∨ hp > 10000 := Or.inl h
  simp only [hc, ↓reduceIte, ite_self]

theorem gate_fail_closed_quad_drop_low {v1 v2 hp qd cd : Nat} (h : qd < 3000) :
    k4QuadrupleCooccurVendiGateBps v1 v2 hp qd cd = 0 := by
  unfold k4QuadrupleCooccurVendiGateBps
  have hc : qd < 3000 ∨ qd > 10000 := Or.inl h
  simp only [hc, ↓reduceIte, ite_self]

theorem gate_fail_closed_cost_drop_low {v1 v2 hp qd cd : Nat} (h : cd < 2000) :
    k4QuadrupleCooccurVendiGateBps v1 v2 hp qd cd = 0 := by
  unfold k4QuadrupleCooccurVendiGateBps
  have hc : cd < 2000 ∨ cd > 10000 := Or.inl h
  simp only [hc, ↓reduceIte, ite_self]

private theorem bonus_le (p : Prop) [Decidable p] (k : Nat) : (if p then k else 0) <= k := by
  split <;> omega

theorem gate_admissible_bounds {v1 v2 hp qd cd : Nat}
    (hv1 : 3200 <= v1 ∧ v1 <= 12000)
    (hv2 : 2800 <= v2 ∧ v2 <= 12000)
    (hhp : 7500 <= hp ∧ hp <= 10000)
    (hqd : 3000 <= qd ∧ qd <= 10000)
    (hcd : 2000 <= cd ∧ cd <= 10000) :
    60000 <= k4QuadrupleCooccurVendiGateBps v1 v2 hp qd cd ∧
      k4QuadrupleCooccurVendiGateBps v1 v2 hp qd cd <= 71000 := by
  unfold k4QuadrupleCooccurVendiGateBps
  have h1 : ¬(v1 < 3200 ∨ v1 > 12000) := by omega
  have h2 : ¬(v2 < 2800 ∨ v2 > 12000) := by omega
  have h3 : ¬(hp < 7500 ∨ hp > 10000) := by omega
  have h4 : ¬(qd < 3000 ∨ qd > 10000) := by omega
  have h5 : ¬(cd < 2000 ∨ cd > 10000) := by omega
  simp only [h1, h2, h3, h4, h5, ↓reduceIte]
  have b1 := bonus_le (4200 <= v1) 2000
  have b2 := bonus_le (4000 <= v2) 2000
  have b3 := bonus_le (9000 <= hp) 2000
  have b4 := bonus_le (5000 <= qd) 2000
  have b5 := bonus_le (3500 <= cd) 2000
  have bs := bonus_le (4000 <= v2 ∧ 9000 <= hp ∧ 5000 <= qd) 1000
  omega

theorem gate_separation_gap {v1f v2f hpf qdf cdf v1p v2p hpp qdp cdp : Nat}
    (hfail : k4QuadrupleCooccurVendiGateBps v1f v2f hpf qdf cdf = 0)
    (hv1 : 3200 <= v1p ∧ v1p <= 12000)
    (hv2 : 2800 <= v2p ∧ v2p <= 12000)
    (hhp : 7500 <= hpp ∧ hpp <= 10000)
    (hqd : 3000 <= qdp ∧ qdp <= 10000)
    (hcd : 2000 <= cdp ∧ cdp <= 10000) :
    k4QuadrupleCooccurVendiGateBps v1f v2f hpf qdf cdf + 60000 <=
      k4QuadrupleCooccurVendiGateBps v1p v2p hpp qdp cdp := by
  have hb := (gate_admissible_bounds hv1 hv2 hhp hqd hcd).1
  omega

theorem gate_supermodular_synergy (v1 cd : Nat)
    (hv1 : 3200 <= v1 ∧ v1 <= 12000) (hcd : 2000 <= cd ∧ cd <= 10000) :
    k4QuadrupleCooccurVendiGateBps v1 4500 9500 6000 cd +
      k4QuadrupleCooccurVendiGateBps v1 3500 8000 6000 cd >=
    k4QuadrupleCooccurVendiGateBps v1 4500 8000 6000 cd +
      k4QuadrupleCooccurVendiGateBps v1 3500 9500 6000 cd + 1000 := by
  unfold k4QuadrupleCooccurVendiGateBps
  have h1 : ¬(v1 < 3200 ∨ v1 > 12000) := by omega
  have h5 : ¬(cd < 2000 ∨ cd > 10000) := by omega
  simp [h1, h5]
  omega

theorem gate_live_benchmark_witness :
    k4QuadrupleCooccurVendiGateBps 4826 4655 9835 6835 3226 = 69000 := rfl

#print axioms cooccur_one_or_two_quad_eq
#print axioms two_mul_add_excess_le_mul_pred
#print axioms four_mul_add_gap_le_mul_pred_add_six
#print axioms two_mul_add_zero_pen_le_of_le_two
#print axioms f4_pigeonhole_contradiction
#print axioms gate_fail_closed_vs1_low
#print axioms gate_fail_closed_vs2_low
#print axioms gate_fail_closed_hub_cov_low
#print axioms gate_fail_closed_quad_drop_low
#print axioms gate_fail_closed_cost_drop_low
#print axioms gate_admissible_bounds
#print axioms gate_separation_gap
#print axioms gate_supermodular_synergy
#print axioms gate_live_benchmark_witness

end Konu4QuadrupleCooccurVendi
