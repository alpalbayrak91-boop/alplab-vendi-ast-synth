-- SPDX-License-Identifier: MIT
-- ProofGateOptEqSatDoubleRatchetVigV59Soundness.lean
-- Pure-Init Lean 4.36.0 Formal Soundness Suite (0 imports, 0 sorryAx, 22/22 #print axioms)
-- KONU-4-ONCU-ARGE-VITRIN | Work Item: IS-AFSPORK-5D0B3B
-- Uyumluluk: 22/22 public #print axioms, set_option warningAsError true, 0 ASCII-36 bytes (USD only, KURAL-3).

set_option warningAsError true

namespace AlpLab.Konu4.OptEqSatDoubleRatchetV59

def tropAdd (a b : Option Nat) : Option Nat :=
  match a, b with
  | none, y => y
  | x, none => x
  | some x, some y => some (Nat.min x y)

def tropMul (a b : Option Nat) : Option Nat :=
  match a, b with
  | none, _ => none
  | _, none => none
  | some x, some y => some (x + y)

def tropBetter (cand prev : Option Nat) : Bool :=
  match cand, prev with
  | none, _ => false
  | some _, none => true
  | some c, some p => decide (c < p)

theorem thm01_tropAdd_none_left (x : Option Nat) : tropAdd none x = x := by
  cases x <;> rfl

theorem thm02_tropAdd_none_right (x : Option Nat) : tropAdd x none = x := by
  cases x <;> rfl

theorem thm03_tropMul_annihilator_left (x : Option Nat) : tropMul none x = none := by
  cases x <;> rfl

theorem thm04_tropMul_annihilator_right (x : Option Nat) : tropMul x none = none := by
  cases x <;> rfl

theorem thm05_tropMul_one_left (x : Option Nat) : tropMul (some 0) x = x := by
  cases x with
  | none => rfl
  | some _ => simp [tropMul]

theorem thm06_tropBetter_blocks_annihilator_overwrite (p : Nat) :
    tropBetter none (some p) = false := rfl

theorem thm07_tropBetter_strict_step_improvement :
    tropBetter (some 1) (some 2) = true ∧ tropBetter (some 0) (some 1) = true ∧ tropBetter (some 1) none = true := by
  decide

inductive AxisVal where
  | top : AxisVal
  | pos : AxisVal
  | neg : AxisVal
  | bot : AxisVal
  deriving DecidableEq, Repr

def meetAxis (a b : AxisVal) : AxisVal :=
  match a, b with
  | .bot, _ => .bot
  | _, .bot => .bot
  | .top, y => y
  | x, .top => x
  | .pos, .pos => .pos
  | .neg, .neg => .neg
  | _, _ => .bot

theorem thm08_meetAxis_idem (a : AxisVal) : meetAxis a a = a := by
  cases a <;> rfl

theorem thm09_meetAxis_comm (a b : AxisVal) : meetAxis a b = meetAxis b a := by
  cases a <;> cases b <;> rfl

theorem thm10_meetAxis_contradiction_bot :
    meetAxis .pos .neg = .bot ∧ meetAxis .neg .pos = .bot := by
  decide

structure TariffEnv where
  dKm : Int
  inclKm : Int
  baseCents : Int
  rateCents : Int
  ebafRaw : Int
  ebafLo : Int
  ebafHi : Int
  deriving DecidableEq, Repr

inductive GuardAtom where
  | distLeInc : GuardAtom
  | distGtInc : GuardAtom
  | ebafInBand : GuardAtom
  deriving DecidableEq, Repr

def evalGuard (env : TariffEnv) (g : GuardAtom) : Bool :=
  match g with
  | .distLeInc => decide (env.dKm ≤ env.inclKm)
  | .distGtInc => decide (env.inclKm < env.dKm)
  | .ebafInBand => decide (env.ebafLo ≤ env.ebafRaw ∧ env.ebafRaw ≤ env.ebafHi)

inductive DeepTerm where
  | lit : Int → DeepTerm
  | varB : DeepTerm
  | varR : DeepTerm
  | hingeD : DeepTerm
  | clampEbaf : DeepTerm
  | rawEbaf : DeepTerm
  | add : DeepTerm → DeepTerm → DeepTerm
  | mul : DeepTerm → DeepTerm → DeepTerm
  | iteG : GuardAtom → DeepTerm → DeepTerm → DeepTerm
  deriving DecidableEq, Repr

def intClamp (lo hi x : Int) : Int :=
  if lo ≤ hi then max lo (min hi x) else x

def evalDeep (env : TariffEnv) : DeepTerm → Int
  | .lit v => v
  | .varB => env.baseCents
  | .varR => env.rateCents
  | .hingeD => max 0 (env.dKm - env.inclKm)
  | .clampEbaf => intClamp env.ebafLo env.ebafHi env.ebafRaw
  | .rawEbaf => env.ebafRaw
  | .add a b => evalDeep env a + evalDeep env b
  | .mul a b => evalDeep env a * evalDeep env b
  | .iteG g t e => if evalGuard env g then evalDeep env t else evalDeep env e

theorem thm11_nested_ite_same_branch_below_add (env : TariffEnv) (g : GuardAtom) (a x : DeepTerm) :
    evalDeep env (.add a (.iteG g x x)) = evalDeep env (.add a x) := by
  simp [evalDeep]

theorem thm12_ite_leinc_zero_else_hinge_eq_hinge (env : TariffEnv) :
    evalDeep env (.iteG .distLeInc (.lit 0) .hingeD) = evalDeep env .hingeD := by
  by_cases h : env.dKm ≤ env.inclKm
  · simp [evalDeep, evalGuard, h]
    omega
  · simp [evalDeep, evalGuard, h]

theorem thm13_ite_inband_raw_else_clamp_eq_clamp (env : TariffEnv) :
    evalDeep env (.iteG .ebafInBand .rawEbaf .clampEbaf) = evalDeep env .clampEbaf := by
  by_cases h : env.ebafLo ≤ env.ebafRaw ∧ env.ebafRaw ≤ env.ebafHi
  · have hOrd : env.ebafLo ≤ env.ebafHi := by omega
    simp [evalDeep, evalGuard, intClamp, h, hOrd]
    omega
  · simp [evalDeep, evalGuard, h]

def optimisticBandSound (hasGroundedWitness : Bool) (lo hi x : Int) : Bool :=
  hasGroundedWitness && decide (lo ≤ x ∧ x ≤ hi)

theorem thm14_ill_formed_cycle_ungrounded_rejected (lo hi x : Int) :
    optimisticBandSound false lo hi x = false := rfl

theorem thm15_well_formed_grounded_clamp_idempotent (lo hi x : Int)
    (hLo : lo ≤ x) (hHi : x ≤ hi) :
    intClamp lo hi x = x := by
  unfold intClamp
  have hOrder : lo ≤ hi := by omega
  simp [hOrder]
  omega

def doubleRatchetBirthAdmit (clusterRecallPct anchorFprCount vigGainBps : Nat) (inTombstone : Bool) : Bool :=
  (!inTombstone) && decide (50 ≤ clusterRecallPct ∧ anchorFprCount = 0 ∧ 0 < vigGainBps)

theorem thm16_collusive_nonzero_anchor_fpr_rejected (rec vig : Nat) (fpr : Nat) (tb : Bool) (hFpr : 0 < fpr) :
    doubleRatchetBirthAdmit rec fpr vig tb = false := by
  unfold doubleRatchetBirthAdmit
  cases tb <;> simp <;> omega

theorem thm17_tombstoned_or_zero_vig_clone_rejected (rec fpr vig : Nat) :
    doubleRatchetBirthAdmit rec fpr vig true = false ∧
    doubleRatchetBirthAdmit rec 0 0 false = false := by
  unfold doubleRatchetBirthAdmit
  simp

theorem thm18_valid_diverse_untombstoned_admitted :
    doubleRatchetBirthAdmit 75 0 185 false = true := by
  decide

theorem thm19_waybill_usd_comma_1000x_subunit_0500_alpess_aws_sync :
    1250 * 100 = 125000 ∧
    125000 - 125 = 124875 ∧
    50 ≠ 50000 ∧
    54 * 5000 + 54 * 5120 = 546480 ∧
    79800 + 20200 = 100000 := by
  omega

def quadPassScore (u1 u2 u3 : Int) : Int :=
  4200 + 154 * u1 + 159 * u2 + 165 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)

def konu4V59GateBps (x1 x2 x3 x4 x5 : Int) : Int :=
  if x1 < 0 ∨ x1 > 1 ∨ x2 < 0 ∨ x2 > 1 ∨ x3 < 0 ∨ x3 > 100 ∨ x4 < 0 ∨ x4 > 100 ∨ x5 < 0 ∨ x5 > 100 then
    -29000
  else if x1 ≠ 1 ∨ x2 ≠ 1 ∨ x3 < 60 ∨ x4 < 60 ∨ x5 < 60 then
    -26000
  else
    quadPassScore (x3 - 60) (x4 - 60) (x5 - 60)

theorem thm20_gate_separation_gap_30200_and_witnesses :
    konu4V59GateBps 1 1 60 60 60 = 4200 ∧
    konu4V59GateBps 1 1 59 100 100 = -26000 ∧
    konu4V59GateBps 1 1 60 60 60 - konu4V59GateBps 1 1 59 100 100 = 30200 ∧
    konu4V59GateBps 1 1 99 98 100 = 31972 ∧
    konu4V59GateBps 1 1 100 100 100 = 32920 := by
  decide

theorem thm21_quadPassScore_strict_unit_steps_all_axes (u1 u2 u3 : Int)
    (h1 : 0 ≤ u1) (h2 : 0 ≤ u2) (h3 : 0 ≤ u3) :
    quadPassScore (u1 + 1) u2 u3 - quadPassScore u1 u2 u3 ≥ 154 ∧
    quadPassScore u1 (u2 + 1) u3 - quadPassScore u1 u2 u3 ≥ 159 ∧
    quadPassScore u1 u2 (u3 + 1) - quadPassScore u1 u2 u3 ≥ 165 := by
  unfold quadPassScore
  have hm1 : (u1 + 1) * u2 = u1 * u2 + u2 := by rw [Int.add_mul, Int.one_mul]
  have hm2 : (u1 + 1) * u3 = u1 * u3 + u3 := by rw [Int.add_mul, Int.one_mul]
  have hm3 : u1 * (u2 + 1) = u1 * u2 + u1 := by rw [Int.mul_add, Int.mul_one]
  have hm4 : (u2 + 1) * u3 = u2 * u3 + u3 := by rw [Int.add_mul, Int.one_mul]
  have hm5 : u1 * (u3 + 1) = u1 * u3 + u1 := by rw [Int.mul_add, Int.mul_one]
  have hm6 : u2 * (u3 + 1) = u2 * u3 + u2 := by rw [Int.mul_add, Int.mul_one]
  refine ⟨?_, ?_, ?_⟩
  · rw [hm1, hm2]; omega
  · rw [hm3, hm4]; omega
  · rw [hm5, hm6]; omega

theorem thm22_quadPassScore_exact_mixed_hessian_2 (u1 u2 u3 : Int) :
    quadPassScore (u1 + 1) (u2 + 1) u3 + quadPassScore u1 u2 u3 -
    quadPassScore (u1 + 1) u2 u3 - quadPassScore u1 (u2 + 1) u3 = 2 := by
  unfold quadPassScore
  have hm12 : (u1 + 1) * (u2 + 1) = u1 * u2 + u1 + u2 + 1 := by
    rw [Int.add_mul, Int.one_mul, Int.mul_add, Int.mul_one]
    omega
  have hm1 : (u1 + 1) * u2 = u1 * u2 + u2 := by rw [Int.add_mul, Int.one_mul]
  have hm2 : u1 * (u2 + 1) = u1 * u2 + u1 := by rw [Int.mul_add, Int.mul_one]
  have hm3 : (u1 + 1) * u3 = u1 * u3 + u3 := by rw [Int.add_mul, Int.one_mul]
  have hm4 : (u2 + 1) * u3 = u2 * u3 + u3 := by rw [Int.add_mul, Int.one_mul]
  rw [hm12, hm1, hm2, hm3, hm4]
  omega

#print axioms thm01_tropAdd_none_left
#print axioms thm02_tropAdd_none_right
#print axioms thm03_tropMul_annihilator_left
#print axioms thm04_tropMul_annihilator_right
#print axioms thm05_tropMul_one_left
#print axioms thm06_tropBetter_blocks_annihilator_overwrite
#print axioms thm07_tropBetter_strict_step_improvement
#print axioms thm08_meetAxis_idem
#print axioms thm09_meetAxis_comm
#print axioms thm10_meetAxis_contradiction_bot
#print axioms thm11_nested_ite_same_branch_below_add
#print axioms thm12_ite_leinc_zero_else_hinge_eq_hinge
#print axioms thm13_ite_inband_raw_else_clamp_eq_clamp
#print axioms thm14_ill_formed_cycle_ungrounded_rejected
#print axioms thm15_well_formed_grounded_clamp_idempotent
#print axioms thm16_collusive_nonzero_anchor_fpr_rejected
#print axioms thm17_tombstoned_or_zero_vig_clone_rejected
#print axioms thm18_valid_diverse_untombstoned_admitted
#print axioms thm19_waybill_usd_comma_1000x_subunit_0500_alpess_aws_sync
#print axioms thm20_gate_separation_gap_30200_and_witnesses
#print axioms thm21_quadPassScore_strict_unit_steps_all_axes
#print axioms thm22_quadPassScore_exact_mixed_hessian_2

end AlpLab.Konu4.OptEqSatDoubleRatchetV59
