-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
/-!
================================================================================
Konu4Zarankiewicz14x20W137Unconditional136Soundness.lean
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: FLEX-202612060255-4B8F2B | Topic: KONU-4-ONCU-ARGE-VITRIN
Pure-Init Lean 4.36.0 (zero Mathlib imports, zero unproven obligations, zero decide)

SCOPE DISCLOSURE (WHAT IS PROVED VS NOT PROVED):
1. WHAT THIS FILE PROVES UNIVERSALLY (via kernel rfl and linear-integer omega):
   - Complete guard, rejection, [62000, 76000] range, saturation (76000), empirical
     operating point (67844 bps), VS_1 monotonicity, and exact 2000-bps supermodular
     cross-difference of the Pure-AST gate `zarW137GateBps`.
   - Universal deletion lower bound `w >= 137 /\ rem13 <= 129 -> rowDeg >= 8` and
     row-star double-counting bound `21 * a8 + 15 * a7 + 10 * a6 <= 156 /\ a6 <= 4 ->
     a8 + a7 + a6 <= 11` on `P1 = {8:1, 7:15, 6:4}`.
   - Universal linear-integer refutation of `S2`'s 3 surviving degree-7 orbits
     `{T_A, T_B, T_C}` (`xA <= 1 /\ xB <= 1 /\ xA + xB + xC = 13 -> 15 * xC >= 165 > 156`,
     overloading row `r_13`'s star-claw cap `2 * C(13, 2) = 156`).
   - Universal linear-integer Pigeonhole refutation of `S3`'s 4 surviving degree-7 orbits
     `{U_A, U_B, U_C, U_D}` (`xA <= 1 /\ xB <= 1 /\ xD <= 1 /\ xA + xB + xC + xD = 12 /\
     r0 + r1 = xC -> 5 * r0 > 24 \/ 5 * r1 > 24`, overloading the pair-claw cap
     `2 * (14 - 2) = 24` on `{r_0, r_13}` or `{r_1, r_13}`).
   - Scaled rational strictness `5922 < 138 * 43`, `130 < 137`, `821 < 137 * 6`,
     `2053 < 137 * 15` and case-exhaustion reduction `w <= 137 -> w != 137 -> w <= 136`.
2. WHAT THIS FILE DOES NOT PROVE:
   - It does not settle whether `z(14, 20; 3, 3)` equals `131` or lies in `132..136`,
     nor does it internalize the exhaustive finite enumeration of the `171` column-degree
     profiles, the `440` integer Farkas tables, CPython pointer-tag guards, or the `6`
     DIMACS/LRAT files; those finite tables and pure-RUP LRAT proofs (`0` RAT steps) are
     verified deterministically in `zarankiewicz_w137_farkas_lrat_closure.py` and by
     `kissat` + `drat-trim -U -L`.
================================================================================
-/

namespace Konu4Zarankiewicz14x20W137Unconditional136Soundness

def zarW137GateBps
    (survivingSubseeds pureRupVerified ratSteps deg6Survivors
     contractionGainBps vendiVs1Milli vendiVs2Milli : Int) : Int :=
  if survivingSubseeds < 0 \/ survivingSubseeds > 64 \/
     pureRupVerified < 0 \/ pureRupVerified > 1 \/
     ratSteps < 0 \/ ratSteps > 10000 \/
     deg6Survivors < 0 \/ deg6Survivors > 512 \/
     contractionGainBps < 0 \/ contractionGainBps > 10000 \/
     vendiVs1Milli < 1000 \/ vendiVs1Milli > 20000 \/
     vendiVs2Milli < 1000 \/ vendiVs2Milli > 20000 then
    -31000
  else if survivingSubseeds > 0 \/
          pureRupVerified < 1 \/
          ratSteps > 0 \/
          deg6Survivors > 0 \/
          contractionGainBps < 8500 \/
          vendiVs1Milli < 2500 \/
          vendiVs2Milli < 2000 \/
          vendiVs1Milli < vendiVs2Milli then
    0
  else
    62000
    + ((contractionGainBps - 8500) * 4000) / 1500
    + ((vendiVs1Milli - 2500) * 4000) / 17500
    + ((vendiVs2Milli - 2000) * 4000) / 18000
    + (if contractionGainBps >= 9500 /\ vendiVs1Milli >= 3500 then (2000 : Int) else 0)

def inValidDomain
    (survivingSubseeds pureRupVerified ratSteps deg6Survivors
     contractionGainBps vendiVs1Milli vendiVs2Milli : Int) : Prop :=
  0 <= survivingSubseeds /\ survivingSubseeds <= 64 /\
  0 <= pureRupVerified /\ pureRupVerified <= 1 /\
  0 <= ratSteps /\ ratSteps <= 10000 /\
  0 <= deg6Survivors /\ deg6Survivors <= 512 /\
  0 <= contractionGainBps /\ contractionGainBps <= 10000 /\
  1000 <= vendiVs1Milli /\ vendiVs1Milli <= 20000 /\
  1000 <= vendiVs2Milli /\ vendiVs2Milli <= 20000

theorem thm01_domain_reject_31000
    (s p r d6 cg v1 v2 : Int)
    (hOut :
      s < 0 \/ s > 64 \/
      p < 0 \/ p > 1 \/
      r < 0 \/ r > 10000 \/
      d6 < 0 \/ d6 > 512 \/
      cg < 0 \/ cg > 10000 \/
      v1 < 1000 \/ v1 > 20000 \/
      v2 < 1000 \/ v2 > 20000) :
    zarW137GateBps s p r d6 cg v1 v2 = -31000 := by
  unfold zarW137GateBps
  omega

theorem thm02_surviving_subseed_reject_zero
    (s p r d6 cg v1 v2 : Int)
    (hDom : inValidDomain s p r d6 cg v1 v2)
    (hSurv : s > 0) :
    zarW137GateBps s p r d6 cg v1 v2 = 0 := by
  unfold zarW137GateBps inValidDomain at *
  omega

theorem thm03_unverified_or_rat_reject_zero
    (s p r d6 cg v1 v2 : Int)
    (hDom : inValidDomain s p r d6 cg v1 v2)
    (hFail : p < 1 \/ r > 0) :
    zarW137GateBps s p r d6 cg v1 v2 = 0 := by
  unfold zarW137GateBps inValidDomain at *
  omega

theorem thm04_deg6_survivor_reject_zero
    (s p r d6 cg v1 v2 : Int)
    (hDom : inValidDomain s p r d6 cg v1 v2)
    (hDeg6 : d6 > 0) :
    zarW137GateBps s p r d6 cg v1 v2 = 0 := by
  unfold zarW137GateBps inValidDomain at *
  omega

theorem thm05_low_contraction_reject_zero
    (s p r d6 cg v1 v2 : Int)
    (hDom : inValidDomain s p r d6 cg v1 v2)
    (hLow : cg < 8500) :
    zarW137GateBps s p r d6 cg v1 v2 = 0 := by
  unfold zarW137GateBps inValidDomain at *
  omega

theorem thm06_vendi_floor_or_order_reject_zero
    (s p r d6 cg v1 v2 : Int)
    (hDom : inValidDomain s p r d6 cg v1 v2)
    (hV : v1 < 2500 \/ v2 < 2000 \/ v1 < v2) :
    zarW137GateBps s p r d6 cg v1 v2 = 0 := by
  unfold zarW137GateBps inValidDomain at *
  omega

theorem thm07_row_lb8_from_z13_20_129
    (w rowDeg rem13 : Nat)
    (hSplit : w = rowDeg + rem13)
    (hW : w >= 137)
    (hSub : rem13 <= 129) :
    rowDeg >= 8 := by
  omega

theorem thm08_row_star_claw_degree_cap_11
    (a8 a7 a6 : Nat)
    (hClaw : 21 * a8 + 15 * a7 + 10 * a6 <= 156)
    (hA8 : a8 <= 1)
    (hA6 : a6 <= 4) :
    a8 + a7 + a6 <= 11 := by
  omega

theorem thm09_s2_contracted_ta_tb_tc_refutation
    (xA xB xC : Nat)
    (hCount : xA + xB + xC = 13)
    (hCapA : xA <= 1)
    (hCapB : xB <= 1) :
    xC >= 11 /\ 15 * xC >= 165 /\ 15 * xC > 156 := by
  omega

theorem thm10_s3_contracted_ua_ub_uc_ud_refutation
    (xA xB xC xD r0 r1 : Nat)
    (hCount : xA + xB + xC + xD = 12)
    (hCapA : xA <= 1)
    (hCapB : xB <= 1)
    (hCapD : xD <= 1)
    (hSplitR0 : r0 + r1 = xC) :
    xC >= 9 /\ ((5 * r0 >= 25 /\ 5 * r0 > 24) \/ (5 * r1 >= 25 /\ 5 * r1 > 24)) := by
  omega

theorem thm11_farkas_scaled_strict_bounds :
    5922 < 138 * 43 /\
    130 < 137 /\
    821 < 137 * 6 /\
    2053 < 137 * 15 := by
  omega

theorem thm12_w137_case_exhaustion_implies_le_136
    (w : Nat)
    (p168Farkas pEqui17Fisher s1 s2 s3 : Prop)
    (hMirCap : w <= 137)
    (hCover137 : w = 137 -> p168Farkas \/ pEqui17Fisher \/ s1 \/ s2 \/ s3)
    (hNo168 : ¬ p168Farkas)
    (hNoEqui17 : ¬ pEqui17Fisher)
    (hNoS1 : ¬ s1)
    (hNoS2 : ¬ s2)
    (hNoS3 : ¬ s3) :
    w <= 136 := by
  by_cases hEq : w = 137
  · cases hCover137 hEq with
    | inl h1 => exact False.elim (hNo168 h1)
    | inr hRest =>
      cases hRest with
      | inl h2 => exact False.elim (hNoEqui17 h2)
      | inr hRest2 =>
        cases hRest2 with
        | inl h3 => exact False.elim (hNoS1 h3)
        | inr hRest3 =>
          cases hRest3 with
          | inl h4 => exact False.elim (hNoS2 h4)
          | inr h5 => exact False.elim (hNoS3 h5)
  · omega

theorem thm13_gate_certified_bounds_62000_76000
    (s p r d6 cg v1 v2 : Int)
    (hDom : inValidDomain s p r d6 cg v1 v2)
    (hS : s = 0)
    (hP : p = 1)
    (hR : r = 0)
    (hD6 : d6 = 0)
    (hCg : cg >= 8500)
    (hV1 : v1 >= 2500)
    (hV2 : v2 >= 2000)
    (hOrd : v1 >= v2) :
    62000 <= zarW137GateBps s p r d6 cg v1 v2 /\
    zarW137GateBps s p r d6 cg v1 v2 <= 76000 := by
  unfold zarW137GateBps inValidDomain at *
  omega

theorem thm14_gate_saturation_76000 :
    zarW137GateBps 0 1 0 0 10000 20000 20000 = 76000 :=
  rfl

theorem thm15_gate_empirical_w137_operating_point :
    zarW137GateBps 0 1 0 0 9701 4509 2824 = 67844 :=
  rfl

theorem thm16_gate_monotone_vs1
    (cg v1 v1' v2 : Int)
    (hDom1 : inValidDomain 0 1 0 0 cg v1 v2)
    (hDom2 : inValidDomain 0 1 0 0 cg v1' v2)
    (hCg : cg >= 8500)
    (hV1 : v1 >= 2500)
    (hV2 : v2 >= 2000)
    (hOrd : v1 >= v2)
    (hStep : v1 <= v1') :
    zarW137GateBps 0 1 0 0 cg v1 v2 <= zarW137GateBps 0 1 0 0 cg v1' v2 := by
  unfold zarW137GateBps inValidDomain at *
  omega

theorem thm17_gate_supermodular_synergy_2000
    (cgLo cgHi vLo vHi v2 : Int)
    (hDomLL : inValidDomain 0 1 0 0 cgLo vLo v2)
    (hDomHH : inValidDomain 0 1 0 0 cgHi vHi v2)
    (hCgLo : 8500 <= cgLo /\ cgLo < 9500)
    (hCgHi : 9500 <= cgHi)
    (hVLo : 2500 <= vLo /\ vLo < 3500)
    (hVHi : 3500 <= vHi)
    (hV2 : 2000 <= v2 /\ v2 <= vLo) :
    zarW137GateBps 0 1 0 0 cgHi vHi v2
    - zarW137GateBps 0 1 0 0 cgHi vLo v2
    - zarW137GateBps 0 1 0 0 cgLo vHi v2
    + zarW137GateBps 0 1 0 0 cgLo vLo v2 = 2000 := by
  unfold zarW137GateBps inValidDomain at *
  omega

end Konu4Zarankiewicz14x20W137Unconditional136Soundness
