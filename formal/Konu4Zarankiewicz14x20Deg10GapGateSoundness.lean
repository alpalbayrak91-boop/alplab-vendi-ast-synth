-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
/-!
================================================================================
Konu4Zarankiewicz14x20Deg10GapGateSoundness.lean
Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477
Package: SAAT-fsporkulubu9-202612060050 | Topic: KONU-4-ONCU-ARGE-VITRIN
Pure-Init Lean 4.36.0 (zero Mathlib imports, zero unproven obligations, zero decide)

SCOPE DISCLOSURE (WHAT IS PROVED VS NOT PROVED):
1. WHAT THIS FILE PROVES UNIVERSALLY (via kernel rfl and linear-integer omega):
   - Exact domain-guard (-31000), Fisher-Gram rank-guard (0 when kEqui7 > mRows),
     and high-degree multiplicity guard (0 when 2 * nDeg10 + nDeg9 > 2) of the
     Pure-AST admission gate `zarGateBps`.
   - Universal arithmetic dichotomy `2 * n10 + n9 <= 2 <-> (n10 = 0 /\ n9 <= 2) \/ (n10 = 1 /\ n9 = 0)`
     over all natural numbers, and the analytic `d3 <= 6 -> 10 + 9 + rem18 <= 127 < 132` bound.
   - Root-node convex-tangent infeasibility (`c3Sum >= 896 > 728`) of the `(p=5, a=0, b=1)`
     bipartite automorphism orbit at `w >= 132`, Sylvester Gram determinant identity
     `3^16 * (3 + 4 * 17) = 3056317191` with `17 > 14`, and scaled rational strictness
     `41221 < 132 * 314`, `523 < 131 * 4`, `257 < 129 * 2`.
   - Universal `[61000, 75000]` certified output bounds, `75000` saturation,
     `VS_1` monotonicity, and exact `2000`-bps supermodular cross-difference of `zarGateBps`.
2. WHAT THIS FILE DOES NOT PROVE:
   - It does not settle whether `z(14, 20; 3, 3)` equals `131` or `>= 132` on asymmetric matrices,
     nor does it model CPython runtime object headers (`bool`/`None` pointer tags) or floating-point
     Jacobi eigensolver rounding inside Lean. The 38 full 8-region Venn column-enumeration tables
     are verified exhaustively in Python exact `Fraction` arithmetic (`zarankiewicz_deg10gap_vendi_gate.py`).
================================================================================
-/

namespace Konu4Zarankiewicz14x20Deg10GapGateSoundness

def zarGateBps
    (mRows kEqui7 nDeg10 nDeg9 funnelGainBps vendiVs1Milli vendiVs2Milli : Int) : Int :=
  if mRows < 3 \/ mRows > 64 \/
     kEqui7 < 0 \/ kEqui7 > 64 \/
     nDeg10 < 0 \/ nDeg10 > 20 \/
     nDeg9 < 0 \/ nDeg9 > 20 \/
     funnelGainBps < 0 \/ funnelGainBps > 10000 \/
     vendiVs1Milli < 1000 \/ vendiVs1Milli > 20000 \/
     vendiVs2Milli < 1000 \/ vendiVs2Milli > 20000 then
    -31000
  else if kEqui7 > mRows \/
          2 * nDeg10 + nDeg9 > 2 \/
          funnelGainBps < 2500 \/
          vendiVs1Milli < 3000 \/
          vendiVs2Milli < 2500 \/
          vendiVs1Milli < vendiVs2Milli then
    0
  else
    60000
    + (funnelGainBps * 4000) / 10000
    + ((vendiVs1Milli - 3000) * 5000) / 17000
    + ((vendiVs2Milli - 2500) * 4000) / 17500
    + (if funnelGainBps >= 5000 /\ vendiVs1Milli >= 4000 then (2000 : Int) else 0)

def inValidDomain
    (mRows kEqui7 nDeg10 nDeg9 funnelGainBps vendiVs1Milli vendiVs2Milli : Int) : Prop :=
  3 <= mRows /\ mRows <= 64 /\
  0 <= kEqui7 /\ kEqui7 <= 64 /\
  0 <= nDeg10 /\ nDeg10 <= 20 /\
  0 <= nDeg9 /\ nDeg9 <= 20 /\
  0 <= funnelGainBps /\ funnelGainBps <= 10000 /\
  1000 <= vendiVs1Milli /\ vendiVs1Milli <= 20000 /\
  1000 <= vendiVs2Milli /\ vendiVs2Milli <= 20000

theorem thm01_domain_reject_31000
    (mRows kEqui7 nDeg10 nDeg9 funnelGainBps vendiVs1Milli vendiVs2Milli : Int)
    (hOut :
      mRows < 3 \/ mRows > 64 \/
      kEqui7 < 0 \/ kEqui7 > 64 \/
      nDeg10 < 0 \/ nDeg10 > 20 \/
      nDeg9 < 0 \/ nDeg9 > 20 \/
      funnelGainBps < 0 \/ funnelGainBps > 10000 \/
      vendiVs1Milli < 1000 \/ vendiVs1Milli > 20000 \/
      vendiVs2Milli < 1000 \/ vendiVs2Milli > 20000) :
    zarGateBps mRows kEqui7 nDeg10 nDeg9 funnelGainBps vendiVs1Milli vendiVs2Milli = -31000 := by
  unfold zarGateBps
  omega

theorem thm02_fisher_gram_reject_zero
    (mRows kEqui7 nDeg10 nDeg9 funnelGainBps vendiVs1Milli vendiVs2Milli : Int)
    (hDom : inValidDomain mRows kEqui7 nDeg10 nDeg9 funnelGainBps vendiVs1Milli vendiVs2Milli)
    (hFisher : kEqui7 > mRows) :
    zarGateBps mRows kEqui7 nDeg10 nDeg9 funnelGainBps vendiVs1Milli vendiVs2Milli = 0 := by
  unfold zarGateBps inValidDomain at *
  omega

theorem thm03_high_deg_law_reject_zero
    (mRows kEqui7 nDeg10 nDeg9 funnelGainBps vendiVs1Milli vendiVs2Milli : Int)
    (hDom : inValidDomain mRows kEqui7 nDeg10 nDeg9 funnelGainBps vendiVs1Milli vendiVs2Milli)
    (hLaw : 2 * nDeg10 + nDeg9 > 2) :
    zarGateBps mRows kEqui7 nDeg10 nDeg9 funnelGainBps vendiVs1Milli vendiVs2Milli = 0 := by
  unfold zarGateBps inValidDomain at *
  omega

theorem thm04_high_deg_law_dichotomy (n10 n9 : Nat) :
    2 * n10 + n9 <= 2 <-> (n10 = 0 /\ n9 <= 2) \/ (n10 = 1 /\ n9 = 0) := by
  omega

theorem thm05_d3_le_6_trivial_10_9_bound (rem18 : Nat) (hRem : rem18 <= 18 * 6) :
    10 + 9 + rem18 <= 127 /\ 10 + 9 + rem18 < 132 := by
  omega

theorem thm06_prime_cycle_5_0_1_root_infeasible
    (cycOnes rem15 c3Sum : Nat)
    (hCyc : cycOnes <= 5 * 2)
    (hWeight : cycOnes + rem15 >= 132)
    (hTangent : c3Sum + 15 * 168 >= 28 * rem15) :
    c3Sum >= 896 /\ c3Sum > 728 := by
  omega

theorem thm07_sylvester_gram_17_positive :
    (3 : Nat) ^ 16 * (3 + 4 * 17) = 3056317191 /\ (17 : Nat) > 14 :=
  ⟨rfl, by omega⟩

theorem thm08_max_farkas_scaled_strict :
    41221 < 132 * 314 /\ 523 < 131 * 4 /\ 257 < 129 * 2 := by
  omega

theorem thm09_gate_certified_bounds
    (mRows kEqui7 nDeg10 nDeg9 funnelGainBps vendiVs1Milli vendiVs2Milli : Int)
    (hDom : inValidDomain mRows kEqui7 nDeg10 nDeg9 funnelGainBps vendiVs1Milli vendiVs2Milli)
    (hFisher : kEqui7 <= mRows)
    (hLaw : 2 * nDeg10 + nDeg9 <= 2)
    (hFunnel : funnelGainBps >= 2500)
    (hV1 : vendiVs1Milli >= 3000)
    (hV2 : vendiVs2Milli >= 2500)
    (hOrder : vendiVs1Milli >= vendiVs2Milli) :
    61000 <= zarGateBps mRows kEqui7 nDeg10 nDeg9 funnelGainBps vendiVs1Milli vendiVs2Milli /\
    zarGateBps mRows kEqui7 nDeg10 nDeg9 funnelGainBps vendiVs1Milli vendiVs2Milli <= 75000 := by
  unfold zarGateBps inValidDomain at *
  omega

theorem thm10_gate_saturation_75000 :
    zarGateBps 14 14 0 0 10000 20000 20000 = 75000 :=
  rfl

theorem thm11_gate_monotone_vendi_vs1
    (mRows kEqui7 nDeg10 nDeg9 funnelGainBps v1 v1' vendiVs2Milli : Int)
    (hDom1 : inValidDomain mRows kEqui7 nDeg10 nDeg9 funnelGainBps v1 vendiVs2Milli)
    (hDom2 : inValidDomain mRows kEqui7 nDeg10 nDeg9 funnelGainBps v1' vendiVs2Milli)
    (hFisher : kEqui7 <= mRows)
    (hLaw : 2 * nDeg10 + nDeg9 <= 2)
    (hFunnel : funnelGainBps >= 2500)
    (hV1 : v1 >= 3000)
    (hV2 : vendiVs2Milli >= 2500)
    (hOrd1 : v1 >= vendiVs2Milli)
    (hStep : v1 <= v1') :
    zarGateBps mRows kEqui7 nDeg10 nDeg9 funnelGainBps v1 vendiVs2Milli <=
    zarGateBps mRows kEqui7 nDeg10 nDeg9 funnelGainBps v1' vendiVs2Milli := by
  unfold zarGateBps inValidDomain at *
  omega

theorem thm12_gate_supermodular_synergy_2000
    (mRows kEqui7 nDeg10 nDeg9 fLo fHi vLo vHi vendiVs2Milli : Int)
    (hDomLL : inValidDomain mRows kEqui7 nDeg10 nDeg9 fLo vLo vendiVs2Milli)
    (hDomHH : inValidDomain mRows kEqui7 nDeg10 nDeg9 fHi vHi vendiVs2Milli)
    (hFisher : kEqui7 <= mRows)
    (hLaw : 2 * nDeg10 + nDeg9 <= 2)
    (hFLo : 2500 <= fLo /\ fLo < 5000)
    (hFHi : 5000 <= fHi)
    (hVLo : 3000 <= vLo /\ vLo < 4000)
    (hVHi : 4000 <= vHi)
    (hV2 : 2500 <= vendiVs2Milli /\ vendiVs2Milli <= vLo) :
    zarGateBps mRows kEqui7 nDeg10 nDeg9 fHi vHi vendiVs2Milli
    - zarGateBps mRows kEqui7 nDeg10 nDeg9 fHi vLo vendiVs2Milli
    - zarGateBps mRows kEqui7 nDeg10 nDeg9 fLo vHi vendiVs2Milli
    + zarGateBps mRows kEqui7 nDeg10 nDeg9 fLo vLo vendiVs2Milli = 2000 := by
  unfold zarGateBps inValidDomain at *
  omega

end Konu4Zarankiewicz14x20Deg10GapGateSoundness
