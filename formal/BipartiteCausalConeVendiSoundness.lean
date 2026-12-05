/-
SPDX-FileCopyrightText: 2026 Alp Albayrak, Independent researcher, Istanbul, Turkiye (ORCID 0009-0008-9737-4477)
SPDX-License-Identifier: MIT

Pure-Init Lean 4.36.0 Universal Soundness Module:
Bipartite Causal-Cone Differential Equivalence Gate, HeadStart Joint-Verdict Speculative
Stream Equivalence, and Dual-Slack 2-Cut-Connected Interval Transversal Matroid Identity.

WHAT IS PROVED UNIVERSALLY (12 theorems, zero unproved obligations, zero finite-eval tactics):
  1. `tautological_dual_append_iff`: For all token lists `xs, ys, emitted`,
     `xs ++ emitted = ys ++ emitted <-> xs = ys`, proving that appending an identical
     block to both streams carries zero information about candidate correctness (TRT-29A649C0).
  2. `dual_append_run_tautological`: Iterating shared-sink dual append over `n` arbitrary steps
     yields identical left and right lists for ANY arbitrary generator `emit : Nat -> List Nat`.
  3. `headstart_guarded_step_eq_sequential`: When the speculative continuation bank reuses a
     pre-drafted block ONLY upon joint `(rHat, cHat) = (r, c)` verdict equality, both the
     emitted token block and the next active draft proposal match sequential greedy decoding.
  4. `headstart_guarded_run_eq_sequential`: By induction over `steps : Nat`, the multi-step
     joint-guarded HeadStart decoder emits the exact token stream of sequential greedy decoding.
  5. `position_only_reuse_diverges`: For any accepted prefix `acc` and distinct tokens
     `cHat != cTrue`, `acc ++ [cHat] != acc ++ [cTrue]` (refuting position-only probe reuse).
  6. `dual_slack_straddle_identity`: For any size-`n` interval basis partitioned at cut `k <= n`
     (`cLeft + cRight + strad = n`, `cLeft <= k`, `cRight <= n - k`),
     `strad = (k - cLeft) + ((n - k) - cRight)`.
  7. `zero_straddle_iff_both_slacks_zero`: Under Hall capacities (`k <= n`), `strad = 0` holds iff
     both prefix slack `k - cLeft = 0` and suffix slack `(n - k) - cRight = 0`.
  8. `two_cut_connected_iff_slack_sum_ge_two`: Under Hall capacities (`k <= n`), `strad >= 2` holds iff
     `(k - cLeft) + ((n - k) - cRight) >= 2`, and `k - cLeft >= 2 -> strad >= 2`.
  9. `naive_slack_cap_unsound_family`: For every `m : Nat`, capping slack `m + 4` down to
     `m + 2` flips feasibility under single-step consumption `d = m + 3` from true to false.
  10. `headstart_speedup_iff_crossover`: Exact integer renewal inequality proving
      `tHs < tSeq <-> (packedMult - pHit) * tDraft < (scale - phi) * tVerify` in the
      compute-dominated overlap regime (`phi <= scale`, `pHit <= scale <= packedMult`).
  11. `bipartite_cone_gate_rejects_faults`: Every T1..T5 causal-cone fault, Vendi shortfall,
      bridge-cut violation (`straddleMin < 2`), or negative crossover forces `gateAcceptedPure = false`.
  12. `bipartite_cone_gate_sound_iff`: Exact necessary and sufficient characterization of
      `gateAcceptedPure cfg = true`.

WHAT IS NOT CLAIMED:
  - Hardware GPU kernel latency on H200 tensor cores and floating-point softmax tie-breaking
    noise are NOT formalized here; timing theorems apply to the discrete renewal model, and
    stream equivalence applies to deterministic argmax target verification.
  - Empirical sequence values `P2(1..11)` are computed and cross-checked in Python/C++17,
    not claimed as closed-form formulas in Lean.

Zero external imports. Zero ASCII-36 bytes. Cost: 0.0000 USD.
Package: KOTA-K4-fsporkulub-202612051005 | Topic: KONU-4-ONCU-ARGE-VITRIN
-/

namespace BipartiteCausalConeVendiSoundness

theorem list_append_cancel_right_nat (xs ys emitted : List Nat) :
    xs ++ emitted = ys ++ emitted → xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => intro _; rfl
    | cons y yt =>
      intro h
      have hlen := congrArg List.length h
      simp at hlen
      omega
  | cons x xt ih =>
    cases ys with
    | nil =>
      intro h
      have hlen := congrArg List.length h
      simp at hlen
      omega
    | cons y yt =>
      intro h
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨hxy, htail⟩
      rw [hxy, ih yt htail]

theorem tautological_dual_append_iff (xs ys emitted : List Nat) :
    xs ++ emitted = ys ++ emitted ↔ xs = ys := by
  constructor
  · exact list_append_cancel_right_nat xs ys emitted
  · intro h
    rw [h]

def dualAppendRun : Nat → (Nat → List Nat) → List Nat × List Nat
  | 0, _ => ([], [])
  | n + 1, emit =>
    let prev := dualAppendRun n emit
    (prev.1 ++ emit n, prev.2 ++ emit n)

theorem dual_append_run_tautological (n : Nat) (emit : Nat → List Nat) :
    (dualAppendRun n emit).1 = (dualAppendRun n emit).2 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    dsimp [dualAppendRun]
    rw [ih]

structure ProbeBankEntry where
  rHat : Nat
  cHat : Nat
  contDraft : List Nat

structure SeqState where
  ctx : Nat
  tokens : List Nat

structure HsState where
  ctx : Nat
  tokens : List Nat
  activeDraft : List Nat

def emitVerifiedBlock (draft : List Nat) (r : Nat) (c : Nat) : List Nat :=
  draft.take r ++ [c]

def seqStep
    (drafter : Nat → Nat → List Nat)
    (rejPos : Nat → List Nat → Nat)
    (corrTok : Nat → List Nat → Nat)
    (advance : Nat → List Nat → Nat)
    (stepIdx : Nat)
    (st : SeqState) : SeqState :=
  let draft := drafter stepIdx st.ctx
  let r := rejPos st.ctx draft
  let c := corrTok st.ctx draft
  let blk := emitVerifiedBlock draft r c
  { ctx := advance st.ctx blk, tokens := st.tokens ++ blk }

def hsGuardedStep
    (drafter : Nat → Nat → List Nat)
    (rejPos : Nat → List Nat → Nat)
    (corrTok : Nat → List Nat → Nat)
    (advance : Nat → List Nat → Nat)
    (probe : Nat → Nat → List Nat → ProbeBankEntry)
    (stepIdx : Nat)
    (st : HsState) : HsState :=
  let entry := probe stepIdx st.ctx st.activeDraft
  let r := rejPos st.ctx st.activeDraft
  let c := corrTok st.ctx st.activeDraft
  let blk := emitVerifiedBlock st.activeDraft r c
  let nextCtx := advance st.ctx blk
  let nextDraft :=
    if entry.rHat == r && entry.cHat == c then
      entry.contDraft
    else
      drafter (stepIdx + 1) nextCtx
  { ctx := nextCtx, tokens := st.tokens ++ blk, activeDraft := nextDraft }

def BankSound
    (drafter : Nat → Nat → List Nat)
    (advance : Nat → List Nat → Nat)
    (probe : Nat → Nat → List Nat → ProbeBankEntry) : Prop :=
  ∀ stepIdx ctx draft,
    let e := probe stepIdx ctx draft
    e.contDraft = drafter (stepIdx + 1) (advance ctx (emitVerifiedBlock draft e.rHat e.cHat))

theorem headstart_guarded_step_eq_sequential
    (drafter : Nat → Nat → List Nat)
    (rejPos : Nat → List Nat → Nat)
    (corrTok : Nat → List Nat → Nat)
    (advance : Nat → List Nat → Nat)
    (probe : Nat → Nat → List Nat → ProbeBankEntry)
    (hBank : BankSound drafter advance probe)
    (stepIdx : Nat)
    (sSeq : SeqState)
    (sHs : HsState)
    (hCtx : sHs.ctx = sSeq.ctx)
    (hTok : sHs.tokens = sSeq.tokens)
    (hDraft : sHs.activeDraft = drafter stepIdx sSeq.ctx) :
    let sSeq' := seqStep drafter rejPos corrTok advance stepIdx sSeq
    let sHs' := hsGuardedStep drafter rejPos corrTok advance probe stepIdx sHs
    sHs'.ctx = sSeq'.ctx ∧
    sHs'.tokens = sSeq'.tokens ∧
    sHs'.activeDraft = drafter (stepIdx + 1) sSeq'.ctx := by
  dsimp [seqStep, hsGuardedStep]
  rw [hCtx, hTok, hDraft]
  refine ⟨rfl, rfl, ?_⟩
  have hSpec := hBank stepIdx sSeq.ctx (drafter stepIdx sSeq.ctx)
  dsimp at hSpec
  cases hHit :
      ((probe stepIdx sSeq.ctx (drafter stepIdx sSeq.ctx)).rHat ==
        rejPos sSeq.ctx (drafter stepIdx sSeq.ctx) &&
       (probe stepIdx sSeq.ctx (drafter stepIdx sSeq.ctx)).cHat ==
        corrTok sSeq.ctx (drafter stepIdx sSeq.ctx)) with
  | false =>
    simp
  | true =>
    simp only [ite_true]
    simp only [Bool.and_eq_true, beq_iff_eq] at hHit
    rcases hHit with ⟨hr, hc⟩
    rw [hSpec, hr, hc]

def seqRun
    (drafter : Nat → Nat → List Nat)
    (rejPos : Nat → List Nat → Nat)
    (corrTok : Nat → List Nat → Nat)
    (advance : Nat → List Nat → Nat)
    (initCtx : Nat) : Nat → SeqState
  | 0 => { ctx := initCtx, tokens := [] }
  | n + 1 => seqStep drafter rejPos corrTok advance n (seqRun drafter rejPos corrTok advance initCtx n)

def hsGuardedRun
    (drafter : Nat → Nat → List Nat)
    (rejPos : Nat → List Nat → Nat)
    (corrTok : Nat → List Nat → Nat)
    (advance : Nat → List Nat → Nat)
    (probe : Nat → Nat → List Nat → ProbeBankEntry)
    (initCtx : Nat) : Nat → HsState
  | 0 => { ctx := initCtx, tokens := [], activeDraft := drafter 0 initCtx }
  | n + 1 =>
    hsGuardedStep drafter rejPos corrTok advance probe n
      (hsGuardedRun drafter rejPos corrTok advance probe initCtx n)

theorem headstart_guarded_run_eq_sequential
    (drafter : Nat → Nat → List Nat)
    (rejPos : Nat → List Nat → Nat)
    (corrTok : Nat → List Nat → Nat)
    (advance : Nat → List Nat → Nat)
    (probe : Nat → Nat → List Nat → ProbeBankEntry)
    (hBank : BankSound drafter advance probe)
    (initCtx : Nat)
    (steps : Nat) :
    let sSeq := seqRun drafter rejPos corrTok advance initCtx steps
    let sHs := hsGuardedRun drafter rejPos corrTok advance probe initCtx steps
    sHs.ctx = sSeq.ctx ∧
    sHs.tokens = sSeq.tokens ∧
    sHs.activeDraft = drafter steps sSeq.ctx := by
  induction steps with
  | zero =>
    dsimp [seqRun, hsGuardedRun]
    exact ⟨rfl, rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hCtx, hTok, hDraft⟩
    dsimp [seqRun, hsGuardedRun]
    exact headstart_guarded_step_eq_sequential
      drafter rejPos corrTok advance probe hBank k
      (seqRun drafter rejPos corrTok advance initCtx k)
      (hsGuardedRun drafter rejPos corrTok advance probe initCtx k)
      hCtx hTok hDraft

theorem position_only_reuse_diverges (accepted : List Nat) (cHat cTrue : Nat) (hNe : cHat ≠ cTrue) :
    accepted ++ [cHat] ≠ accepted ++ [cTrue] := by
  induction accepted with
  | nil =>
    intro h
    simp at h
    exact hNe h
  | cons a tail ih =>
    intro h
    simp only [List.cons_append, List.cons.injEq] at h
    exact ih h.2

theorem dual_slack_straddle_identity
    (n k cLeft cRight strad : Nat)
    (hCut : k ≤ n)
    (hPart : cLeft + cRight + strad = n)
    (hHallL : cLeft ≤ k)
    (hHallR : cRight ≤ n - k) :
    strad = (k - cLeft) + ((n - k) - cRight) := by
  omega

theorem zero_straddle_iff_both_slacks_zero
    (n k cLeft cRight strad : Nat)
    (hCut : k ≤ n)
    (hPart : cLeft + cRight + strad = n)
    (hHallL : cLeft ≤ k)
    (hHallR : cRight ≤ n - k) :
    strad = 0 ↔ (k - cLeft = 0 ∧ (n - k) - cRight = 0) := by
  omega

theorem two_cut_connected_iff_slack_sum_ge_two
    (n k cLeft cRight strad : Nat)
    (hCut : k ≤ n)
    (hPart : cLeft + cRight + strad = n)
    (hHallL : cLeft ≤ k)
    (hHallR : cRight ≤ n - k) :
    (strad ≥ 2 ↔ (k - cLeft) + ((n - k) - cRight) ≥ 2) ∧
    (k - cLeft ≥ 2 → strad ≥ 2) := by
  omega

theorem naive_slack_cap_unsound_family (m : Nat) :
    let trueSlack := m + 4
    let cappedSlack := if trueSlack ≤ m + 2 then trueSlack else m + 2
    let singleStepConsumption := m + 3
    trueSlack ≥ singleStepConsumption ∧ ¬ (cappedSlack ≥ singleStepConsumption) := by
  dsimp
  split <;> omega

theorem headstart_speedup_iff_crossover
    (scale phi packedMult pHit tVerify tDraft : Nat)
    (hPhi : phi ≤ scale)
    (hProb : pHit ≤ scale)
    (hPack : scale ≤ packedMult) :
    phi * tVerify + packedMult * tDraft + (scale - pHit) * tDraft < scale * (tVerify + tDraft) ↔
      (packedMult - pHit) * tDraft < (scale - phi) * tVerify := by
  have hHitPack : pHit ≤ packedMult := Nat.le_trans hProb hPack
  have h1 : (packedMult - pHit) * tDraft + pHit * tDraft = packedMult * tDraft := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hHitPack]
  have h2 : (scale - phi) * tVerify + phi * tVerify = scale * tVerify := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hPhi]
  have h3 : (scale - pHit) * tDraft + pHit * tDraft = scale * tDraft := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hProb]
  have h4 : scale * (tVerify + tDraft) = scale * tVerify + scale * tDraft :=
    Nat.mul_add scale tVerify tDraft
  omega

structure GateConfig where
  coneUnion : Nat
  coneSymdiff : Nat
  candParamWired : Nat
  sharedSinkTautology : Nat
  hardcodedWitness : Nat
  jointVerdictEnforced : Nat
  vendiVs1X10 : Nat
  vendiVs2X10 : Nat
  straddleMin : Nat
  phiPct : Nat
  packedMultPct : Nat
  pHitPct : Nat
  tVerifyDg : Nat
  tDraftDg : Nat

def gateAcceptedPure (c : GateConfig) : Bool :=
  Nat.blt 0 c.coneUnion &&
  Nat.ble c.coneSymdiff c.coneUnion &&
  Nat.ble (2000 * c.coneUnion) (c.coneSymdiff * 10000) &&
  (c.candParamWired == 1) &&
  (c.sharedSinkTautology == 0) &&
  (c.hardcodedWitness == 0) &&
  (c.jointVerdictEnforced == 1) &&
  Nat.ble 30 c.vendiVs1X10 &&
  Nat.ble 25 c.vendiVs2X10 &&
  Nat.ble 2 c.straddleMin &&
  Nat.ble c.phiPct 100 &&
  Nat.ble c.pHitPct c.packedMultPct &&
  Nat.blt ((c.packedMultPct - c.pHitPct) * c.tDraftDg) ((100 - c.phiPct) * c.tVerifyDg)

theorem bipartite_cone_gate_rejects_faults (c : GateConfig)
    (hFault :
      c.coneSymdiff = 0 ∨
      c.candParamWired ≠ 1 ∨
      c.sharedSinkTautology ≠ 0 ∨
      c.hardcodedWitness ≠ 0 ∨
      c.jointVerdictEnforced ≠ 1 ∨
      c.vendiVs1X10 < 30 ∨
      c.vendiVs2X10 < 25 ∨
      c.straddleMin < 2 ∨
      (100 - c.phiPct) * c.tVerifyDg ≤ (c.packedMultPct - c.pHitPct) * c.tDraftDg) :
    gateAcceptedPure c = false := by
  unfold gateAcceptedPure
  cases h :
      (Nat.blt 0 c.coneUnion &&
       Nat.ble c.coneSymdiff c.coneUnion &&
       Nat.ble (2000 * c.coneUnion) (c.coneSymdiff * 10000) &&
       (c.candParamWired == 1) &&
       (c.sharedSinkTautology == 0) &&
       (c.hardcodedWitness == 0) &&
       (c.jointVerdictEnforced == 1) &&
       Nat.ble 30 c.vendiVs1X10 &&
       Nat.ble 25 c.vendiVs2X10 &&
       Nat.ble 2 c.straddleMin &&
       Nat.ble c.phiPct 100 &&
       Nat.ble c.pHitPct c.packedMultPct &&
       Nat.blt ((c.packedMultPct - c.pHitPct) * c.tDraftDg) ((100 - c.phiPct) * c.tVerifyDg)) with
  | false => rfl
  | true =>
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
    omega

theorem bipartite_cone_gate_sound_iff (c : GateConfig) :
    gateAcceptedPure c = true ↔
      (0 < c.coneUnion ∧
       c.coneSymdiff ≤ c.coneUnion ∧
       2000 * c.coneUnion ≤ c.coneSymdiff * 10000 ∧
       c.candParamWired = 1 ∧
       c.sharedSinkTautology = 0 ∧
       c.hardcodedWitness = 0 ∧
       c.jointVerdictEnforced = 1 ∧
       30 ≤ c.vendiVs1X10 ∧
       25 ≤ c.vendiVs2X10 ∧
       2 ≤ c.straddleMin ∧
       c.phiPct ≤ 100 ∧
       c.pHitPct ≤ c.packedMultPct ∧
       (c.packedMultPct - c.pHitPct) * c.tDraftDg < (100 - c.phiPct) * c.tVerifyDg) := by
  unfold gateAcceptedPure
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, beq_iff_eq, and_assoc]

#print axioms tautological_dual_append_iff
#print axioms dual_append_run_tautological
#print axioms headstart_guarded_step_eq_sequential
#print axioms headstart_guarded_run_eq_sequential
#print axioms position_only_reuse_diverges
#print axioms dual_slack_straddle_identity
#print axioms zero_straddle_iff_both_slacks_zero
#print axioms two_cut_connected_iff_slack_sum_ge_two
#print axioms naive_slack_cap_unsound_family
#print axioms headstart_speedup_iff_crossover
#print axioms bipartite_cone_gate_rejects_faults
#print axioms bipartite_cone_gate_sound_iff

end BipartiteCausalConeVendiSoundness
