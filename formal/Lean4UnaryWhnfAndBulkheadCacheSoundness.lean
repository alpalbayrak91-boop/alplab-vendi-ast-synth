-- SPDX-FileCopyrightText: 2026 Alp Albayrak
-- SPDX-License-Identifier: MIT
set_option autoImplicit false

/-
  Lean4UnaryWhnfAndBulkheadCacheSoundness.lean
  Package: STRAT-0A93C6FB38 | Topic: KONU-4-ONCU-ARGE-VITRIN | Action: EYLEM-95146

  Pure-Init Lean 4 soundness proofs (8 universal theorems, 0 sorry, 0 decide) for:
  1. 4-way sandbox outcome classification preventing positive-cache poisoning on
     MESGUL global flock contention, exit_code = 137 Docker OOM kills, and
     timed_out = true / exit_code = -9 SIGKILL timeouts.
  2. Adaptive PURE_INIT lane capacity clamping under high host load1 and
     post-RPC zombie lock overhang bounds.
  3. Monotonicity of C++ kernel unary whnf literal hazard detection.
-/

namespace Lean4UnaryWhnfAndBulkheadCacheSoundness

inductive SandboxOutcomeClass where
  | positiveCache
  | negativeQuarantine
  | transientRetry
  | compileError
  deriving DecidableEq, Repr

def classifySandboxOutcome
    (isTransientMarker isMesgul isTimedOut : Bool)
    (exitCode : Int)
    (hasValidJson : Bool) : SandboxOutcomeClass :=
  if isTransientMarker || isMesgul then
    SandboxOutcomeClass.transientRetry
  else if isTimedOut || exitCode = 137 || exitCode = -9 || exitCode = -15 then
    SandboxOutcomeClass.negativeQuarantine
  else if !hasValidJson then
    SandboxOutcomeClass.transientRetry
  else if exitCode = 0 then
    SandboxOutcomeClass.positiveCache
  else
    SandboxOutcomeClass.compileError

theorem mesgul_never_poisons_positive_cache
    (isTrans isTo : Bool) (ec : Int) (validJson : Bool) :
    classifySandboxOutcome isTrans true isTo ec validJson ≠
      SandboxOutcomeClass.positiveCache := by
  unfold classifySandboxOutcome
  cases isTrans <;> simp

theorem oom137_never_poisons_positive_cache
    (isTrans isMesgul isTo : Bool) (validJson : Bool) :
    classifySandboxOutcome isTrans isMesgul isTo 137 validJson ≠
      SandboxOutcomeClass.positiveCache := by
  unfold classifySandboxOutcome
  cases isTrans <;> cases isMesgul <;> cases isTo <;> simp

theorem timed_out_flag_never_poisons_positive_cache
    (isTrans isMesgul : Bool) (ec : Int) (validJson : Bool) :
    classifySandboxOutcome isTrans isMesgul true ec validJson ≠
      SandboxOutcomeClass.positiveCache := by
  unfold classifySandboxOutcome
  cases isTrans <;> cases isMesgul <;> simp

theorem sigkill_neg9_quarantined_unless_transient
    (isTo : Bool) (validJson : Bool) :
    classifySandboxOutcome false false isTo (-9) validJson =
      SandboxOutcomeClass.negativeQuarantine := by
  unfold classifySandboxOutcome
  cases isTo <;> simp

theorem positive_cache_iff_clean_zero_exit
    (isTrans isMesgul isTo : Bool) (ec : Int) (validJson : Bool) :
    classifySandboxOutcome isTrans isMesgul isTo ec validJson =
      SandboxOutcomeClass.positiveCache ↔
    (isTrans = false ∧ isMesgul = false ∧ isTo = false ∧
     validJson = true ∧ ec = 0) := by
  unfold classifySandboxOutcome
  cases isTrans <;> cases isMesgul <;> cases isTo <;> cases validJson
  all_goals try simp
  all_goals repeat split
  all_goals try simp_all
  all_goals try omega

def pureInitAdaptiveCap (memAvailMb loadPct cpuCount : Nat) : Nat :=
  let cpu := if cpuCount = 0 then 1 else cpuCount
  if memAvailMb ≥ 4096 ∧ loadPct ≤ cpu * 125 then
    3
  else if memAvailMb ≥ 2048 ∧ loadPct ≤ cpu * 175 then
    2
  else
    1

theorem high_load_clamps_pure_init_to_single_slot
    (memAvailMb loadPct cpuCount : Nat)
    (hCpu : 1 ≤ cpuCount)
    (hOverload : cpuCount * 175 < loadPct) :
    pureInitAdaptiveCap memAvailMb loadPct cpuCount = 1 := by
  unfold pureInitAdaptiveCap
  have hNe : cpuCount ≠ 0 := by omega
  have hNot125 : ¬ (memAvailMb ≥ 4096 ∧ loadPct ≤ cpuCount * 125) := by omega
  have hNot175 : ¬ (memAvailMb ≥ 2048 ∧ loadPct ≤ cpuCount * 175) := by omega
  simp [hNe, hNot125, hNot175]

def zombieLockOverhangMs (containerTimeoutMs rpcTimeoutMs : Nat) : Nat :=
  containerTimeoutMs - rpcTimeoutMs

theorem zombie_overhang_positive_when_container_exceeds_rpc
    (containerTimeoutMs rpcTimeoutMs : Nat)
    (hGt : rpcTimeoutMs < containerTimeoutMs) :
    1 ≤ zombieLockOverhangMs containerTimeoutMs rpcTimeoutMs ∧
    rpcTimeoutMs + zombieLockOverhangMs containerTimeoutMs rpcTimeoutMs =
      containerTimeoutMs := by
  unfold zombieLockOverhangMs
  omega

def isUnaryWhnfHazard (hasSymbolicAddend : Bool) (literalK thresholdK : Nat) : Bool :=
  hasSymbolicAddend && Nat.ble thresholdK literalK

theorem unary_whnf_hazard_monotone_in_literal
    (k1 k2 thresh : Nat)
    (hLe : k1 ≤ k2)
    (hHaz : isUnaryWhnfHazard true k1 thresh = true) :
    isUnaryWhnfHazard true k2 thresh = true := by
  unfold isUnaryWhnfHazard at *
  simp [Nat.ble_eq] at *
  omega

#print axioms mesgul_never_poisons_positive_cache
#print axioms oom137_never_poisons_positive_cache
#print axioms timed_out_flag_never_poisons_positive_cache
#print axioms sigkill_neg9_quarantined_unless_transient
#print axioms positive_cache_iff_clean_zero_exit
#print axioms high_load_clamps_pure_init_to_single_slot
#print axioms zombie_overhang_positive_when_container_exceeds_rpc
#print axioms unary_whnf_hazard_monotone_in_literal

end Lean4UnaryWhnfAndBulkheadCacheSoundness
