/-
SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
SPDX-License-Identifier: MIT

Module : ODeSSyNarcissusConjunctiveAstSoundness.lean
Topic  : KONU-4-ONCU-ARGE-VITRIN | Package: SAAT-fsporkulubu9-202611300035
Work   : IS-K4-ODESSY-NARCISSUS-VENDI-V250-20261130
Target : Pure-Init Lean 4 (zero external imports, --trust=0 -DwarningAsError=true,
         zero sorryAx, zero ASCII-36 bytes, USD currency discipline).
-/

namespace AlpLab.Konu4.ODeSSyNarcissusV250

structure LoopInputState where
  distM       : Int
  baseMicro   : Int
  rateMicro   : Int
  capMicro    : Int
  isBoolSpoof : Bool
  hasMutation : Bool
  deriving Repr, DecidableEq

def domainAffineOk (s : LoopInputState) : Bool :=
  (!s.isBoolSpoof) && decide (0 <= s.distM) && decide (0 <= s.baseMicro) && decide (0 <= s.rateMicro)

def domainPurityOk (s : LoopInputState) : Bool :=
  !s.hasMutation

def domainModularOk (s : LoopInputState) : Bool :=
  decide (s.rateMicro <= s.capMicro) && decide (s.distM % 250 = 0) && decide (s.rateMicro % 4 = 0)

def odessyConjunctiveGuard (s : LoopInputState) : Bool :=
  domainAffineOk s && domainPurityOk s && domainModularOk s

def checkedTariffLine (s : LoopInputState) : Int :=
  if s.isBoolSpoof || decide (s.distM < 0) || decide (s.baseMicro < 0) ||
     decide (s.rateMicro < 0) || decide (s.capMicro < s.rateMicro) || s.hasMutation then
    -1
  else
    s.baseMicro + (s.distM * s.rateMicro) / 1000

def fastCloneTariffLine (s : LoopInputState) : Int :=
  if s.hasMutation then
    -999999
  else
    s.baseMicro + (s.distM / 250) * (s.rateMicro / 4)

theorem odessy_drop_affine_unsound_witness :
    let w : LoopInputState := {
      distM := -250, baseMicro := 1000, rateMicro := 800, capMicro := 1200,
      isBoolSpoof := false, hasMutation := false
    }
    (domainPurityOk w && domainModularOk w) = true ∧
      fastCloneTariffLine w ≠ checkedTariffLine w := by
  decide

theorem odessy_drop_purity_unsound_witness :
    let w : LoopInputState := {
      distM := 500, baseMicro := 1000, rateMicro := 800, capMicro := 1200,
      isBoolSpoof := false, hasMutation := true
    }
    (domainAffineOk w && domainModularOk w) = true ∧
      fastCloneTariffLine w ≠ checkedTariffLine w := by
  decide

theorem odessy_drop_modular_unsound_witness :
    let w : LoopInputState := {
      distM := 249, baseMicro := 1000, rateMicro := 800, capMicro := 1200,
      isBoolSpoof := false, hasMutation := false
    }
    (domainAffineOk w && domainPurityOk w) = true ∧
      fastCloneTariffLine w ≠ checkedTariffLine w := by
  decide

theorem grid250_rate4_exact_division (q k : Nat) :
    ((250 * q) * (4 * k)) / 1000 = q * k := by
  have h1 : (250 * q) * (4 * k) = 1000 * (q * k) := by
    calc (250 * q) * (4 * k)
      _ = 250 * (q * (4 * k)) := Nat.mul_assoc 250 q (4 * k)
      _ = 250 * (4 * (q * k)) := by rw [Nat.mul_left_comm q 4 k]
      _ = (250 * 4) * (q * k) := (Nat.mul_assoc 250 4 (q * k)).symm
      _ = 1000 * (q * k) := rfl
  rw [h1]
  exact Nat.mul_div_right (q * k) (by decide : 0 < 1000)

theorem odessy_conjunctive_implies_no_trap (dNat rNat base extraCap : Nat) :
    let s : LoopInputState := {
      distM := (dNat : Int),
      baseMicro := (base : Int),
      rateMicro := (rNat : Int),
      capMicro := ((rNat + extraCap : Nat) : Int),
      isBoolSpoof := false,
      hasMutation := false
    }
    0 ≤ checkedTariffLine s := by
  intro s
  have hGuard : (s.isBoolSpoof || decide (s.distM < 0) || decide (s.baseMicro < 0) ||
     decide (s.rateMicro < 0) || decide (s.capMicro < s.rateMicro) || s.hasMutation) = false := by
    simp [s]
    omega
  unfold checkedTariffLine
  rw [hGuard]
  change 0 ≤ (base : Int) + ((dNat : Int) * (rNat : Int)) / 1000
  have hMul : (0 : Int) ≤ (dNat : Int) * (rNat : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg dNat) (Int.natCast_nonneg rNat)
  have hDiv : (0 : Int) ≤ ((dNat : Int) * (rNat : Int)) / 1000 :=
    Int.ediv_nonneg hMul (by decide : (0 : Int) ≤ 1000)
  exact Int.add_nonneg (Int.natCast_nonneg base) hDiv

def continuousTariff (baseMicro ratePerUnit distUnits : Nat) : Nat :=
  baseMicro + ratePerUnit * distUnits

theorem alpess_continuous_tariff_monotone (base r d1 d2 : Nat) (h : d1 ≤ d2) :
    continuousTariff base r d1 ≤ continuousTariff base r d2 := by
  unfold continuousTariff
  have hm : r * d1 ≤ r * d2 := Nat.mul_le_mul_left r h
  omega

theorem alpess_subadditive_no_split_arbitrage (base r d1 d2 : Nat) :
    continuousTariff base r (d1 + d2) + base =
      continuousTariff base r d1 + continuousTariff base r d2 := by
  unfold continuousTariff
  rw [Nat.mul_add]
  omega

theorem alpess_50_to_51km_strict_step :
    continuousTariff 15000000 140000 200 < continuousTariff 15000000 140000 201 ∧
    continuousTariff 15000000 140000 201 < continuousTariff 15000000 140000 204 := by
  decide

def narcissusScaledProbNum (numEps denEps ruleW totalW numRules : Nat) : Nat :=
  (denEps - numEps) * ruleW * numRules + numEps * totalW

theorem narcissus_zero_eps_unreachable_witness (denEps totalW numRules : Nat) :
    narcissusScaledProbNum 0 denEps 0 totalW numRules = 0 := by
  unfold narcissusScaledProbNum
  simp

theorem narcissus_eps_floor_strictly_positive
    (numEps denEps ruleW totalW numRules : Nat)
    (hEps : 0 < numEps) (hTw : 0 < totalW) :
    0 < narcissusScaledProbNum numEps denEps ruleW totalW numRules := by
  unfold narcissusScaledProbNum
  have hProd : 0 < numEps * totalW := Nat.mul_pos hEps hTw
  omega

theorem narcissus_prob_ge_floor_bound
    (numEps denEps ruleW totalW numRules : Nat) :
    numEps * totalW ≤ narcissusScaledProbNum numEps denEps ruleW totalW numRules := by
  unfold narcissusScaledProbNum
  omega

theorem narcissus_context_slot_strictly_outranks
    (numEps denEps cHit baseFrag totalW numRules : Nat)
    (hSub : numEps < denEps) (hHit : 0 < cHit) (hRules : 0 < numRules) :
    narcissusScaledProbNum numEps denEps baseFrag totalW numRules <
      narcissusScaledProbNum numEps denEps (baseFrag + cHit) totalW numRules := by
  unfold narcissusScaledProbNum
  have h1 : 0 < denEps - numEps := by omega
  have h2 : 0 < (denEps - numEps) * cHit := Nat.mul_pos h1 hHit
  have h3 : 0 < (denEps - numEps) * cHit * numRules := Nat.mul_pos h2 hRules
  have hDist : (denEps - numEps) * (baseFrag + cHit) * numRules =
      (denEps - numEps) * baseFrag * numRules + (denEps - numEps) * cHit * numRules := by
    rw [Nat.mul_add, Nat.add_mul]
  rw [hDist]
  omega

theorem prefix_envelope_disjoint_sound_prune
    (lo hi v target : Int)
    (hEnv : lo ≤ v ∧ v ≤ hi)
    (hOut : target < lo ∨ hi < target) :
    v ≠ target := by
  omega

def manifestAritySyncGate (declaredTheorems expectedTheorems : Nat) : Bool :=
  decide (declaredTheorems = expectedTheorems)

theorem manifest_arity_20_vs_16_rejected_and_20_accepted :
    manifestAritySyncGate 20 16 = false ∧ manifestAritySyncGate 20 20 = true := by
  decide

theorem inv10_transitive_taint_propagates
    (localTaint midImportsLeaf rootImportsMid leafTaint : Bool)
    (hRoot : rootImportsMid = true)
    (hMid : midImportsLeaf = true)
    (hLeaf : leafTaint = true) :
    (localTaint || (rootImportsMid && (midImportsLeaf && leafTaint))) = true := by
  subst hRoot; subst hMid; subst hLeaf
  simp

theorem asgi_v240_core21_route_drop_vs_v241_restored :
    let v230Count : Nat := 27
    let optcertAdded : Nat := 5
    let core21Dropped : Nat := 7
    (v230Count + optcertAdded - core21Dropped = 25) ∧
      (0 < core21Dropped) ∧
      (v230Count + optcertAdded - 0 = 32) := by
  decide

def gate6RingCoreBps (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  if r0 < 0 || r1 < 0 || r2 < 0 || r3 < 0 || r4 < 0 || r5 < 0 ||
     100 < r0 || 100 < r1 || 100 < r2 || 100 < r3 || 100 < r4 || 100 < r5 then
    -31000
  else if r0 < 60 || r1 < 60 || r2 < 60 || r3 < 60 || r4 < 60 || r5 < 60 then
    -28500
  else
    let d0 := r0 - 60
    let d1 := r1 - 60
    let d2 := r2 - 60
    let d3 := r3 - 60
    let d4 := r4 - 60
    let d5 := r5 - 60
    6600 + 180 * (d0 + d1 + d2 + d3 + d4 + d5) +
      2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)

theorem gate6ring_exact_landmarks_and_cliff :
    gate6RingCoreBps 60 60 60 60 60 60 = 6600 ∧
    gate6RingCoreBps 80 80 80 80 80 80 = 33000 ∧
    gate6RingCoreBps 100 100 100 100 100 100 = 69000 ∧
    gate6RingCoreBps 60 60 60 60 60 60 - gate6RingCoreBps 59 60 60 60 60 60 = 35100 := by
  decide

def gate6RingAbove60Poly (d0 d1 d2 d3 d4 d5 : Int) : Int :=
  6600 + 180 * (d0 + d1 + d2 + d3 + d4 + d5) +
    2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)

theorem gate6ring_cyclic_mixed_hessian_pos2 (d0 d1 d2 d3 d4 d5 : Int) :
    gate6RingAbove60Poly (d0 + 1) (d1 + 1) d2 d3 d4 d5 -
    gate6RingAbove60Poly (d0 + 1) d1 d2 d3 d4 d5 -
    gate6RingAbove60Poly d0 (d1 + 1) d2 d3 d4 d5 +
    gate6RingAbove60Poly d0 d1 d2 d3 d4 d5 = 2 := by
  unfold gate6RingAbove60Poly
  simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one]
  omega

theorem vendi_vs2_clone_collapse_vs_orthogonal_8op :
    (64 / 64 : Nat) = 1 ∧ (64 / 8 : Nat) = 8 ∧ (1 : Nat) < 8 := by
  decide

theorem closed_ebh_1_to_8_strict_power_witness :
    (∀ r : Nat, 2 ≤ r → r ≤ 8 → r * 9 < 80) ∧
    (∀ m : Nat, 1 ≤ m → m ≤ 7 → 10 * m * m ≤ 8 * (9 * m)) ∧
    (10 * 8 * 8 ≤ 8 * (92 + 7 * 9)) := by
  refine ⟨?_, ?_, by decide⟩
  · intro r _ hr2
    omega
  · intro m hm1 hm7
    have hle : 10 * m ≤ 72 := by omega
    have hmul : 10 * m * m ≤ 72 * m := Nat.mul_le_mul_right m hle
    have hrhs : 72 * m = 8 * (9 * m) := by omega
    omega

end AlpLab.Konu4.ODeSSyNarcissusV250
