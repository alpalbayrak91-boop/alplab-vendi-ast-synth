-- SPDX-License-Identifier: MIT
namespace AlpLab.BayesWhittleResetRouter

def exactSkewNumSq (beta : Nat) : Nat :=
  (2 + beta) * (2 + beta)

def legacyDraftSkewNumSq (beta : Nat) : Nat :=
  (3 + beta) * (3 + beta)

theorem t01_legacy_draft_skewness_inflation_gap (beta : Nat) :
    legacyDraftSkewNumSq beta = exactSkewNumSq beta + (2 * beta + 5) := by
  unfold legacyDraftSkewNumSq exactSkewNumSq
  have h1 : (2 + beta) * (2 + beta) = 4 + 4 * beta + beta * beta := by
    calc
      (2 + beta) * (2 + beta) = 2 * (2 + beta) + beta * (2 + beta) := Nat.add_mul 2 beta (2 + beta)
      _ = (4 + 2 * beta) + (beta * 2 + beta * beta) := by rw [Nat.mul_add, Nat.mul_add]
      _ = 4 + 4 * beta + beta * beta := by omega
  have h2 : (3 + beta) * (3 + beta) = 9 + 6 * beta + beta * beta := by
    calc
      (3 + beta) * (3 + beta) = 3 * (3 + beta) + beta * (3 + beta) := Nat.add_mul 3 beta (3 + beta)
      _ = (9 + 3 * beta) + (beta * 3 + beta * beta) := by rw [Nat.mul_add, Nat.mul_add]
      _ = 9 + 6 * beta + beta * beta := by omega
  omega

theorem t02_beta_one_sixteen_vs_nine :
    legacyDraftSkewNumSq 1 = 16 ∧ exactSkewNumSq 1 = 9 := by
  unfold legacyDraftSkewNumSq exactSkewNumSq
  omega

def syncInflightFixed (inflight settledInWindow : Nat) : Nat :=
  inflight - settledInWindow

theorem t03_snapshot_delta_preserves_post_snapshot_leases
    (settledInWindow postSnapshotLeases : Nat) :
    syncInflightFixed (settledInWindow + postSnapshotLeases) settledInWindow = postSnapshotLeases := by
  unfold syncInflightFixed
  omega

def postDispatchResidual (stale inflight projected q95 : Int) : Int :=
  stale - inflight - projected - q95

theorem t04_pre_dispatch_residual_strictly_decreases
    (stale inflight projected q95 : Int) (hproj : 0 < projected) :
    postDispatchResidual stale inflight projected q95 < postDispatchResidual stale inflight 0 q95 := by
  unfold postDispatchResidual
  omega

def routeOTelSink
    (isSemantic : Bool)
    (lfUsed addUnits lfLock80 axUsedBytes addBytes axLock80Bytes : Nat) : Nat :=
  if isSemantic && decide (lfUsed + addUnits ≤ lfLock80) then 0
  else if decide (axUsedBytes + addBytes ≤ axLock80Bytes) then 1
  else 2

def nextLangfuseUnits
    (isSemantic : Bool)
    (lfUsed addUnits lfLock80 axUsedBytes addBytes axLock80Bytes : Nat) : Nat :=
  if routeOTelSink isSemantic lfUsed addUnits lfLock80 axUsedBytes addBytes axLock80Bytes = 0 then
    lfUsed + addUnits
  else
    lfUsed

theorem t05_langfuse_lock80_invariant
    (isSemantic : Bool)
    (lfUsed addUnits lfLock80 axUsedBytes addBytes axLock80Bytes : Nat)
    (hInit : lfUsed ≤ lfLock80) :
    nextLangfuseUnits isSemantic lfUsed addUnits lfLock80 axUsedBytes addBytes axLock80Bytes ≤ lfLock80 := by
  unfold nextLangfuseUnits routeOTelSink
  cases isSemantic with
  | false =>
    by_cases hAx : axUsedBytes + addBytes ≤ axLock80Bytes <;> simp [hAx, hInit]
  | true =>
    by_cases hLf : lfUsed + addUnits ≤ lfLock80
    · simp [hLf]
    · by_cases hAx : axUsedBytes + addBytes ≤ axLock80Bytes <;> simp [hLf, hAx, hInit]

theorem t06_infra_telemetry_never_consumes_langfuse
    (lfUsed addUnits lfLock80 axUsedBytes addBytes axLock80Bytes : Nat) :
    nextLangfuseUnits false lfUsed addUnits lfLock80 axUsedBytes addBytes axLock80Bytes = lfUsed := by
  unfold nextLangfuseUnits routeOTelSink
  by_cases hAx : axUsedBytes + addBytes ≤ axLock80Bytes <;> simp [hAx]

def gateCoreBps (d0 d1 d2 d3 d4 : Int) : Int :=
  4600
    + 170 * (d0 + d1 + d2 + d3 + d4)
    + ((d0 * d0) / 2 + (d1 * d1) / 2 + (d2 * d2) / 2 + (d3 * d3) / 2 + (d4 * d4) / 2)
    + 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d0)

theorem t07_gate_anchor_parity :
    gateCoreBps 0 0 0 0 0 = 4600
    ∧ gateCoreBps 20 20 20 20 20 = 26600
    ∧ gateCoreBps 40 40 40 40 40 = 58600 := by
  unfold gateCoreBps
  omega

theorem t08_gate_adjacent_mixed_hessian_eq_two (d0 d1 d2 d3 d4 : Int) :
    gateCoreBps (d0 + 1) (d1 + 1) d2 d3 d4
      - gateCoreBps (d0 + 1) d1 d2 d3 d4
      - gateCoreBps d0 (d1 + 1) d2 d3 d4
      + gateCoreBps d0 d1 d2 d3 d4 = 2 := by
  unfold gateCoreBps
  have h01 : (d0 + 1) * (d1 + 1) = d0 * d1 + d0 + d1 + 1 := by
    calc
      (d0 + 1) * (d1 + 1) = d0 * (d1 + 1) + 1 * (d1 + 1) := Int.add_mul d0 1 (d1 + 1)
      _ = (d0 * d1 + d0 * 1) + (d1 + 1) := by rw [Int.mul_add, Int.one_mul]
      _ = d0 * d1 + d0 + d1 + 1 := by omega
  have h10 : (d0 + 1) * d1 = d0 * d1 + d1 := by
    calc
      (d0 + 1) * d1 = d0 * d1 + 1 * d1 := Int.add_mul d0 1 d1
      _ = d0 * d1 + d1 := by omega
  have h02 : d0 * (d1 + 1) = d0 * d1 + d0 := by
    calc
      d0 * (d1 + 1) = d0 * d1 + d0 * 1 := Int.mul_add d0 d1 1
      _ = d0 * d1 + d0 := by omega
  have h12 : (d1 + 1) * d2 = d1 * d2 + d2 := by
    calc
      (d1 + 1) * d2 = d1 * d2 + 1 * d2 := Int.add_mul d1 1 d2
      _ = d1 * d2 + d2 := by omega
  have h40 : d4 * (d0 + 1) = d4 * d0 + d4 := by
    calc
      d4 * (d0 + 1) = d4 * d0 + d4 * 1 := Int.mul_add d4 d0 1
      _ = d4 * d0 + d4 := by omega
  omega

theorem t09_gate_nonadjacent_mixed_hessian_eq_zero (d0 d1 d2 d3 d4 : Int) :
    gateCoreBps (d0 + 1) d1 (d2 + 1) d3 d4
      - gateCoreBps (d0 + 1) d1 d2 d3 d4
      - gateCoreBps d0 d1 (d2 + 1) d3 d4
      + gateCoreBps d0 d1 d2 d3 d4 = 0 := by
  unfold gateCoreBps
  have h10 : (d0 + 1) * d1 = d0 * d1 + d1 := by
    calc
      (d0 + 1) * d1 = d0 * d1 + 1 * d1 := Int.add_mul d0 1 d1
      _ = d0 * d1 + d1 := by omega
  have h40 : d4 * (d0 + 1) = d4 * d0 + d4 := by
    calc
      d4 * (d0 + 1) = d4 * d0 + d4 * 1 := Int.mul_add d4 d0 1
      _ = d4 * d0 + d4 := by omega
  have h12 : d1 * (d2 + 1) = d1 * d2 + d1 := by
    calc
      d1 * (d2 + 1) = d1 * d2 + d1 * 1 := Int.mul_add d1 d2 1
      _ = d1 * d2 + d1 := by omega
  have h23 : (d2 + 1) * d3 = d2 * d3 + d3 := by
    calc
      (d2 + 1) * d3 = d2 * d3 + 1 * d3 := Int.add_mul d2 1 d3
      _ = d2 * d3 + d3 := by omega
  omega

theorem t10_gate_strict_unit_step_ge_170
    (d0 d1 d2 d3 d4 : Int)
    (h0 : 0 ≤ d0) (h1 : 0 ≤ d1) (h4 : 0 ≤ d4) :
    gateCoreBps d0 d1 d2 d3 d4 + 170 ≤ gateCoreBps (d0 + 1) d1 d2 d3 d4 := by
  unfold gateCoreBps
  have hsq : (d0 * d0) / 2 ≤ ((d0 + 1) * (d0 + 1)) / 2 := by
    have hle : d0 * d0 ≤ (d0 + 1) * (d0 + 1) := by
      have hexp : (d0 + 1) * (d0 + 1) = d0 * d0 + 2 * d0 + 1 := by
        calc
          (d0 + 1) * (d0 + 1) = d0 * (d0 + 1) + 1 * (d0 + 1) := Int.add_mul d0 1 (d0 + 1)
          _ = (d0 * d0 + d0 * 1) + (d0 + 1) := by rw [Int.mul_add, Int.one_mul]
          _ = d0 * d0 + 2 * d0 + 1 := by omega
      omega
    exact Int.ediv_le_ediv (by omega) hle
  have h10 : (d0 + 1) * d1 = d0 * d1 + d1 := by
    calc
      (d0 + 1) * d1 = d0 * d1 + 1 * d1 := Int.add_mul d0 1 d1
      _ = d0 * d1 + d1 := by omega
  have h40 : d4 * (d0 + 1) = d4 * d0 + d4 := by
    calc
      d4 * (d0 + 1) = d4 * d0 + d4 * 1 := Int.mul_add d4 d0 1
      _ = d4 * d0 + d4 := by omega
  omega

#print axioms t01_legacy_draft_skewness_inflation_gap
#print axioms t02_beta_one_sixteen_vs_nine
#print axioms t03_snapshot_delta_preserves_post_snapshot_leases
#print axioms t04_pre_dispatch_residual_strictly_decreases
#print axioms t05_langfuse_lock80_invariant
#print axioms t06_infra_telemetry_never_consumes_langfuse
#print axioms t07_gate_anchor_parity
#print axioms t08_gate_adjacent_mixed_hessian_eq_two
#print axioms t09_gate_nonadjacent_mixed_hessian_eq_zero
#print axioms t10_gate_strict_unit_step_ge_170

end AlpLab.BayesWhittleResetRouter
