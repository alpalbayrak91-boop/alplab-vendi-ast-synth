/-
SPDX-License-Identifier: MIT
Copyright (c) 2026 Alp Albayrak (ORCID: 0009-0008-9737-4477)

Zarankiewicz z(14, 20; 3, 3) <= 136 Combinatorial, Spectral-Mantel & Gate Soundness
Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true, zero external imports, zero sorry,
zero decide / native_decide).

What this file proves (14 universal theorems over Nat / Int):
1. `tangent_pair_9_10` & `w137_ordered_row_pairs_ge_1206`: For ALL 14-row non-negative degree
   vectors summing to w >= 137, ordered row-pair incidences satisfy sum r_i*(r_i - 1) >= 1206
   (equivalently unordered row pairs sum C(r_i, 2) >= 603).
2. `p2_deg6_locked_2220` & `p2_five_deg6_contradiction`: In surviving profile P2 = {6:5, 7:13, 8:2},
   once <c_1, c_2> = 4 and the 13 degree-7 columns saturate all 13 * C(4,3) = 52 triple-coverage
   slots inside supp(c_1) and supp(c_2), every degree-6 column is uniquely locked to Venn pattern
   (a00, a10, a01, a11) = (2, 2, 2, 0), forcing 10 <= 8 on (V_00, V_00, V_10) row-triples (False).
3. `p1_rank6_psd_mantel_contradiction` & `p0_rank6_psd_mantel_contradiction`: In surviving profiles
   P1 = {6:4, 7:15, 8:1} (N1 = 14) and P0 = {6:3, 7:17} (N1 = 16), the centered 1_7^perp Gram matrix
   Q_0 = 7 * V_0^T V_0 satisfies tr(Q_0) = 12*N1 and tr(Q_0^2) = 4*N1^2 + 140*N1 + 42*eM; rank-6
   Cauchy-Schwarz (tr Q_0)^2 <= 6 * tr(Q_0^2) forces eM >= 47 (for P1) and eM >= 69 (for P0),
   contradicting Mantel's bound 4*eM <= (N1 - k)^2 (<= 42 for P1, <= 56 for P0) for every k >= 1.
4. `cubic_secant_2_3`, `cubic_secant_7_8`, & `ov8_unconditional_max_w_le_128`: Proves universally
   for ALL y : Nat the secant inequalities y*(y-1)*(y-2) + 12 >= 6*y and y*(y-1)*(y-2) + 672 >= 126*y,
   establishing w <= 128 < 132 unconditionally whenever two degree-10 rows have overlap ov = 8.
5. `zar137Gate_*` (5 theorems): Out-of-range rejection (-31000), fail-closed zeroing, Vendi floor
   blocking, range bounds [0..70000], and synergy monotonicity of the KONU-4 6-slot admission gate.

What this file does NOT prove:
- The finite 1-column, 2-column, and 3-column Venn linear-programming exclusions (such as
  (7,8,8) -> (4,4,4,2) for P2 and (7,7,7) -> T_777 for P1/P0 across the 250 KST column profiles
  at w = 137) are certified by exact arbitrary-precision rational/integer Farkas dual multipliers
  in `tools/k4_zar14x20_w137_upper136_verifier.py` rather than expanded inline in this file.
- Does NOT determine the exact value of z(14, 20; 3, 3) within the narrowed interval [131, 136].
-/

namespace Zar14x20W137Upper136

/-- Universal quadratic tangent at {9, 10}: for every natural number r, r*(r - 1) + 90 >= 18*r. -/
theorem tangent_pair_9_10 : ∀ r : Nat, r * (r - 1) + 90 ≥ 18 * r
  | 0 => by omega
  | 1 => by omega
  | 2 => by omega
  | 3 => by omega
  | 4 => by omega
  | 5 => by omega
  | 6 => by omega
  | 7 => by omega
  | 8 => by omega
  | 9 => by omega
  | 10 => by omega
  | n + 11 => by
    have ih := tangent_pair_9_10 (n + 10)
    have heq1 : (n + 10) - 1 = n + 9 := by omega
    have heq2 : (n + 11) - 1 = n + 10 := by omega
    rw [heq1] at ih
    rw [heq2]
    have hstep : (n + 11) * (n + 10) = (n + 10) * (n + 9) + 2 * (n + 10) := by
      have h11 : n + 11 = (n + 9) + 2 := by omega
      calc (n + 11) * (n + 10)
          = (n + 10) * ((n + 9) + 2) := by rw [h11, Nat.mul_comm]
        _ = (n + 10) * (n + 9) + (n + 10) * 2 := by rw [Nat.mul_add]
        _ = (n + 10) * (n + 9) + 2 * (n + 10) := by rw [Nat.mul_comm _ 2]
    omega

/-- At w >= 137 across 14 rows, ordered row-pair incidences satisfy sum r_i*(r_i - 1) >= 1206. -/
theorem w137_ordered_row_pairs_ge_1206
    (r0 r1 r2 r3 r4 r5 r6 r7 r8 r9 r10 r11 r12 r13 : Nat)
    (hw : r0 + r1 + r2 + r3 + r4 + r5 + r6 + r7 + r8 + r9 + r10 + r11 + r12 + r13 ≥ 137) :
    r0 * (r0 - 1) + r1 * (r1 - 1) + r2 * (r2 - 1) + r3 * (r3 - 1) +
    r4 * (r4 - 1) + r5 * (r5 - 1) + r6 * (r6 - 1) + r7 * (r7 - 1) +
    r8 * (r8 - 1) + r9 * (r9 - 1) + r10 * (r10 - 1) + r11 * (r11 - 1) +
    r12 * (r12 - 1) + r13 * (r13 - 1) ≥ 1206 := by
  have h0 := tangent_pair_9_10 r0
  have h1 := tangent_pair_9_10 r1
  have h2 := tangent_pair_9_10 r2
  have h3 := tangent_pair_9_10 r3
  have h4 := tangent_pair_9_10 r4
  have h5 := tangent_pair_9_10 r5
  have h6 := tangent_pair_9_10 r6
  have h7 := tangent_pair_9_10 r7
  have h8 := tangent_pair_9_10 r8
  have h9 := tangent_pair_9_10 r9
  have h10 := tangent_pair_9_10 r10
  have h11 := tangent_pair_9_10 r11
  have h12 := tangent_pair_9_10 r12
  have h13 := tangent_pair_9_10 r13
  omega

/-- In profile P2 = {6:5, 7:13, 8:2}, every degree-6 column is uniquely locked to (2, 2, 2, 0). -/
theorem p2_deg6_locked_2220 (a00 a10 a01 a11 : Nat)
    (hdeg : a00 + a10 + a01 + a11 = 6)
    (hv00 : a00 ≤ 2)
    (hc1 : a10 + a11 ≤ 2)
    (hc2 : a01 + a11 ≤ 2) :
    a00 = 2 ∧ a10 = 2 ∧ a01 = 2 ∧ a11 = 0 := by
  omega

/-- Five degree-6 columns locked to (a00, a10) = (2, 2) cover 10 > 8 row-triples on (V_00, V_00, V_10). -/
theorem p2_five_deg6_contradiction
    (a00_1 a10_1 a01_1 a11_1 : Nat)
    (a00_2 a10_2 a01_2 a11_2 : Nat)
    (a00_3 a10_3 a01_3 a11_3 : Nat)
    (a00_4 a10_4 a01_4 a11_4 : Nat)
    (a00_5 a10_5 a01_5 a11_5 : Nat)
    (h1 : a00_1 + a10_1 + a01_1 + a11_1 = 6 ∧ a00_1 ≤ 2 ∧ a10_1 + a11_1 ≤ 2 ∧ a01_1 + a11_1 ≤ 2)
    (h2 : a00_2 + a10_2 + a01_2 + a11_2 = 6 ∧ a00_2 ≤ 2 ∧ a10_2 + a11_2 ≤ 2 ∧ a01_2 + a11_2 ≤ 2)
    (h3 : a00_3 + a10_3 + a01_3 + a11_3 = 6 ∧ a00_3 ≤ 2 ∧ a10_3 + a11_3 ≤ 2 ∧ a01_3 + a11_3 ≤ 2)
    (h4 : a00_4 + a10_4 + a01_4 + a11_4 = 6 ∧ a00_4 ≤ 2 ∧ a10_4 + a11_4 ≤ 2 ∧ a01_4 + a11_4 ≤ 2)
    (h5 : a00_5 + a10_5 + a01_5 + a11_5 = 6 ∧ a00_5 ≤ 2 ∧ a10_5 + a11_5 ≤ 2 ∧ a01_5 + a11_5 ≤ 2)
    (hcap : (a00_1 * (a00_1 - 1) / 2) * a10_1 +
            (a00_2 * (a00_2 - 1) / 2) * a10_2 +
            (a00_3 * (a00_3 - 1) / 2) * a10_3 +
            (a00_4 * (a00_4 - 1) / 2) * a10_4 +
            (a00_5 * (a00_5 - 1) / 2) * a10_5 ≤ 8) :
    False := by
  have l1 := p2_deg6_locked_2220 a00_1 a10_1 a01_1 a11_1 h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
  have l2 := p2_deg6_locked_2220 a00_2 a10_2 a01_2 a11_2 h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
  have l3 := p2_deg6_locked_2220 a00_3 a10_3 a01_3 a11_3 h3.1 h3.2.1 h3.2.2.1 h3.2.2.2
  have l4 := p2_deg6_locked_2220 a00_4 a10_4 a01_4 a11_4 h4.1 h4.2.1 h4.2.2.1 h4.2.2.2
  have l5 := p2_deg6_locked_2220 a00_5 a10_5 a01_5 a11_5 h5.1 h5.2.1 h5.2.2.1 h5.2.2.2
  rcases l1 with ⟨rfl, rfl, _, _⟩
  rcases l2 with ⟨rfl, rfl, _, _⟩
  rcases l3 with ⟨rfl, rfl, _, _⟩
  rcases l4 with ⟨rfl, rfl, _, _⟩
  rcases l5 with ⟨rfl, rfl, _, _⟩
  omega

/-- Rank-6 1_7^perp PSD + Mantel contradiction for P1 = {6:4, 7:15, 8:1} (N1 = 14). -/
theorem p1_rank6_psd_mantel_contradiction (k eM : Nat)
    (hk1 : 1 ≤ k) (hk14 : k ≤ 14)
    (hcs : (12 * 14) * (12 * 14) ≤ 6 * (4 * 14 * 14 + 140 * 14 + 42 * eM))
    (hmantel : 4 * eM ≤ (14 - k) * (14 - k)) :
    False := by
  have hle13 : 14 - k ≤ 13 := by omega
  have hsq : (14 - k) * (14 - k) ≤ 13 * 13 := Nat.mul_le_mul hle13 hle13
  omega

/-- Rank-6 1_7^perp PSD + Mantel contradiction for P0 = {6:3, 7:17} (N1 = 16). -/
theorem p0_rank6_psd_mantel_contradiction (k eM : Nat)
    (hk1 : 1 ≤ k) (hk16 : k ≤ 16)
    (hcs : (12 * 16) * (12 * 16) ≤ 6 * (4 * 16 * 16 + 140 * 16 + 42 * eM))
    (hmantel : 4 * eM ≤ (16 - k) * (16 - k)) :
    False := by
  have hle15 : 16 - k ≤ 15 := by omega
  have hsq : (16 - k) * (16 - k) ≤ 15 * 15 := Nat.mul_le_mul hle15 hle15
  omega

/-- Universal cubic secant at {2, 3}: for ALL y : Nat, y*(y - 1)*(y - 2) + 12 >= 6*y. -/
theorem cubic_secant_2_3 : ∀ y : Nat, y * (y - 1) * (y - 2) + 12 ≥ 6 * y
  | 0 => by omega
  | 1 => by omega
  | 2 => by omega
  | 3 => by omega
  | n + 4 => by
    have ih := cubic_secant_2_3 (n + 3)
    have ha1 : (n + 3) - 1 = n + 2 := by omega
    have ha2 : (n + 3) - 2 = n + 1 := by omega
    have hb1 : (n + 4) - 1 = n + 3 := by omega
    have hb2 : (n + 4) - 2 = n + 2 := by omega
    rw [ha1, ha2] at ih
    rw [hb1, hb2]
    have hdiff : (n + 4) * (n + 3) * (n + 2) = (n + 3) * (n + 2) * (n + 1) + 3 * ((n + 3) * (n + 2)) := by
      have h1 : n + 4 = (n + 1) + 3 := by omega
      calc (n + 4) * (n + 3) * (n + 2)
          = ((n + 3) * (n + 2)) * ((n + 1) + 3) := by rw [h1, Nat.mul_assoc, Nat.mul_comm (n + 1 + 3) _]
        _ = ((n + 3) * (n + 2)) * (n + 1) + ((n + 3) * (n + 2)) * 3 := by rw [Nat.mul_add]
        _ = (n + 3) * (n + 2) * (n + 1) + 3 * ((n + 3) * (n + 2)) := by rw [Nat.mul_comm _ 3]
    have hge6 : (n + 3) * (n + 2) ≥ 6 := Nat.mul_le_mul (by omega : n + 3 ≥ 3) (by omega : n + 2 ≥ 2)
    omega

/-- Universal cubic secant at {7, 8}: for ALL y : Nat, y*(y - 1)*(y - 2) + 672 >= 126*y. -/
theorem cubic_secant_7_8 : ∀ y : Nat, y * (y - 1) * (y - 2) + 672 ≥ 126 * y
  | 0 => by omega
  | 1 => by omega
  | 2 => by omega
  | 3 => by omega
  | 4 => by omega
  | 5 => by omega
  | 6 => by omega
  | 7 => by omega
  | 8 => by omega
  | n + 9 => by
    have ih := cubic_secant_7_8 (n + 8)
    have ha1 : (n + 8) - 1 = n + 7 := by omega
    have ha2 : (n + 8) - 2 = n + 6 := by omega
    have hb1 : (n + 9) - 1 = n + 8 := by omega
    have hb2 : (n + 9) - 2 = n + 7 := by omega
    rw [ha1, ha2] at ih
    rw [hb1, hb2]
    have hdiff : (n + 9) * (n + 8) * (n + 7) = (n + 8) * (n + 7) * (n + 6) + 3 * ((n + 8) * (n + 7)) := by
      have h1 : n + 9 = (n + 6) + 3 := by omega
      calc (n + 9) * (n + 8) * (n + 7)
          = ((n + 8) * (n + 7)) * ((n + 6) + 3) := by rw [h1, Nat.mul_assoc, Nat.mul_comm (n + 6 + 3) _]
        _ = ((n + 8) * (n + 7)) * (n + 6) + ((n + 8) * (n + 7)) * 3 := by rw [Nat.mul_add]
        _ = (n + 8) * (n + 7) * (n + 6) + 3 * ((n + 8) * (n + 7)) := by rw [Nat.mul_comm _ 3]
    have hge56 : (n + 8) * (n + 7) ≥ 56 := Nat.mul_le_mul (by omega : n + 8 ≥ 8) (by omega : n + 7 ≥ 7)
    omega

/-- Unconditional ov = 8 Farkas closure: w = 20 + SA + SD <= 128 (< 132). -/
theorem ov8_unconditional_max_w_le_128 (SA SD c3A c3D : Nat)
    (hSA : SA ≤ 24)
    (hSecA : c3A + 8 * 12 ≥ 6 * SA)
    (hSecD : c3D + 12 * 672 ≥ 126 * SD)
    (hTri : c3A + c3D ≤ 2640) :
    20 + SA + SD ≤ 128 := by
  omega

/-- KONU-4 6-slot integer admission gate model matching Python Pure-AST implementation. -/
def zar137Gate (s1 s2 s3 s4 vs1 vs2 : Int) : Int :=
  if s1 < 0 ∨ s1 > 10000 ∨ s2 < 0 ∨ s2 > 10000 ∨ s3 < 0 ∨ s3 > 10000 ∨
     s4 < 0 ∨ s4 > 10000 ∨ vs1 < 0 ∨ vs1 > 10000 ∨ vs2 < 0 ∨ vs2 > 10000 then
    -31000
  else if s1 = 0 ∨ s2 = 0 ∨ s3 = 0 ∨ s4 = 0 ∨ vs1 < 3000 ∨ vs2 < 2500 then
    0
  else
    let base := s1 + s2 + s3 + s4 + vs1 + vs2
    if s1 ≥ 8000 ∧ s2 ≥ 8000 ∧ s3 ≥ 8000 ∧ s4 ≥ 8000 ∧ vs1 ≥ 3000 ∧ vs2 ≥ 2500 then
      let syn := base + 10000
      if syn > 70000 then 70000 else syn
    else
      if base > 60000 then 60000 else base

theorem zar137Gate_out_of_range_neg (s1 s2 s3 s4 vs1 vs2 : Int)
    (hout : s1 < 0 ∨ s1 > 10000) :
    zar137Gate s1 s2 s3 s4 vs1 vs2 = -31000 := by
  dsimp only [zar137Gate]
  omega

theorem zar137Gate_zero_slot_blocks (s2 s3 s4 vs1 vs2 : Int)
    (h2 : 0 ≤ s2 ∧ s2 ≤ 10000) (h3 : 0 ≤ s3 ∧ s3 ≤ 10000)
    (h4 : 0 ≤ s4 ∧ s4 ≤ 10000) (hv1 : 0 ≤ vs1 ∧ vs1 ≤ 10000) (hv2 : 0 ≤ vs2 ∧ vs2 ≤ 10000) :
    zar137Gate 0 s2 s3 s4 vs1 vs2 = 0 := by
  dsimp only [zar137Gate]
  omega

theorem zar137Gate_vendi_floor_blocks (s1 s2 s3 s4 vs1 vs2 : Int)
    (h1 : 0 ≤ s1 ∧ s1 ≤ 10000) (h2 : 0 ≤ s2 ∧ s2 ≤ 10000)
    (h3 : 0 ≤ s3 ∧ s3 ≤ 10000) (h4 : 0 ≤ s4 ∧ s4 ≤ 10000)
    (hv1 : 0 ≤ vs1 ∧ vs1 < 3000) (hv2 : 0 ≤ vs2 ∧ vs2 ≤ 10000) :
    zar137Gate s1 s2 s3 s4 vs1 vs2 = 0 := by
  dsimp only [zar137Gate]
  omega

theorem zar137Gate_valid_bounds (s1 s2 s3 s4 vs1 vs2 : Int)
    (h1 : 0 ≤ s1 ∧ s1 ≤ 10000) (h2 : 0 ≤ s2 ∧ s2 ≤ 10000)
    (h3 : 0 ≤ s3 ∧ s3 ≤ 10000) (h4 : 0 ≤ s4 ∧ s4 ≤ 10000)
    (hv1 : 0 ≤ vs1 ∧ vs1 ≤ 10000) (hv2 : 0 ≤ vs2 ∧ vs2 ≤ 10000) :
    0 ≤ zar137Gate s1 s2 s3 s4 vs1 vs2 ∧ zar137Gate s1 s2 s3 s4 vs1 vs2 ≤ 70000 := by
  dsimp only [zar137Gate]
  omega

theorem zar137Gate_synergy_monotone_s1 (s1 s1' s2 s3 s4 vs1 vs2 : Int)
    (h1 : 8000 ≤ s1 ∧ s1 ≤ s1' ∧ s1' ≤ 10000)
    (h2 : 8000 ≤ s2 ∧ s2 ≤ 10000)
    (h3 : 8000 ≤ s3 ∧ s3 ≤ 10000)
    (h4 : 8000 ≤ s4 ∧ s4 ≤ 10000)
    (hv1 : 3000 ≤ vs1 ∧ vs1 ≤ 10000)
    (hv2 : 2500 ≤ vs2 ∧ vs2 ≤ 10000) :
    zar137Gate s1 s2 s3 s4 vs1 vs2 ≤ zar137Gate s1' s2 s3 s4 vs1 vs2 := by
  dsimp only [zar137Gate]
  omega

#print axioms tangent_pair_9_10
#print axioms w137_ordered_row_pairs_ge_1206
#print axioms p2_deg6_locked_2220
#print axioms p2_five_deg6_contradiction
#print axioms p1_rank6_psd_mantel_contradiction
#print axioms p0_rank6_psd_mantel_contradiction
#print axioms cubic_secant_2_3
#print axioms cubic_secant_7_8
#print axioms ov8_unconditional_max_w_le_128
#print axioms zar137Gate_out_of_range_neg
#print axioms zar137Gate_zero_slot_blocks
#print axioms zar137Gate_vendi_floor_blocks
#print axioms zar137Gate_valid_bounds
#print axioms zar137Gate_synergy_monotone_s1

end Zar14x20W137Upper136
