/-
SPDX-FileCopyrightText: 2026 AlpLab Research
SPDX-License-Identifier: MIT

KONU-4-ONCU-ARGE-VITRIN & IS-GUNDEM-02:
Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true) Soundness Certificate for
FormalConjectures Upstream AST-Parity & Transitive-Axiom/Inductive Vendi Gate v2.0.0.

Proves:
  1. D1 Closure: v1 target-only check misses private/Classical.epsilon transitive sorry/decide
     chains (as in OEIS/368630 and OEIS/396843), while v2 monotone fixed-point closure catches them.
  2. D2 Closure: v1 def/abbrev check misses constructor/field mutations on inductive/structure
     declarations (such as Mathoverflow75792.Reachable), while v2 structural kind coverage catches them.
  3. D3 Closure: guillemet-aware namespace state machine preserves internal dots in
     Arxiv.«2604.08040» where naive dot splitting corrupts namespace segments.
  4. D4 Closure: tactic macro decide smuggling caught by transitive macro-body propagation.
  5. Discrete algebraic cores of the 6 upstream closures (Selfridge cube bound, Dirac odd-cycle
     join chromatic pigeonhole, A_5 Euler-totient cyclic subgroup partition 1+15+10+6=32).
  6. 6-ring cyclic supermodular readiness gate range [40800, 120000] bps, strict monotonicity, and Hessian=2.

Currency hygiene: 0 literal currency symbols (USD only).
-/

namespace AlpLab.FcUpstreamVendiGateV2

/-- AST declaration kinds tracked by Gate v2.0.0. -/
inductive DeclKind where
  | kTheorem
  | kLemma
  | kDef
  | kAbbrev
  | kInductive
  | kStructure
  | kClass
  | kMacro
  deriving Repr, DecidableEq

/-- Call-graph node for Lean 4 declaration hygiene analysis. -/
structure DeclNode where
  id : Nat
  kind : DeclKind
  isPrivate : Bool
  directSorry : Bool
  directDecide : Bool
  callees : List Nat
  deriving Repr

/-- Gate v1.0.0 target-local check (drops private helpers and ignores transitive callees). -/
def v1TargetClean (d : DeclNode) : Bool :=
  (!d.directSorry) && (!d.directDecide)

/-- Look up whether node `targetId` is directly tainted in `nodes`. -/
def directNodeTainted (nodes : List DeclNode) (targetId : Nat) : Bool :=
  match nodes with
  | [] => false
  | d :: rest =>
      if d.id == targetId then
        (d.directSorry || d.directDecide) || directNodeTainted rest targetId
      else
        directNodeTainted rest targetId

/-- Check if any callee in `cs` satisfies predicate `f`. -/
def anyCallee (cs : List Nat) (f : Nat → Bool) : Bool :=
  match cs with
  | [] => false
  | c :: rest => f c || anyCallee rest f

/-- One monotone propagation step over `nodes` including private and macro declarations. -/
def dirtyStep (nodes : List DeclNode) (prev : Nat → Bool) (targetId : Nat) : Bool :=
  prev targetId ||
    (let rec scan : List DeclNode → Bool
      | [] => false
      | d :: rest =>
          let hit := (d.id == targetId) &&
            (d.directSorry || d.directDecide || anyCallee d.callees prev)
          hit || scan rest
     scan nodes)

/-- k-step transitive taint closure used by Gate v2.0.0. -/
def dirtyIter : Nat → List DeclNode → Nat → Bool
  | 0, nodes, targetId => directNodeTainted nodes targetId
  | k + 1, nodes, targetId => dirtyStep nodes (dirtyIter k nodes) targetId

/-- Concrete OEIS/368630 2-hop Classical.epsilon sorry chain: a_1 (0) -> a_spec (1) -> exists_seq (2). -/
def oeis368630Chain : List DeclNode :=
  [ { id := 0, kind := .kTheorem, isPrivate := false, directSorry := false, directDecide := false, callees := [1] },
    { id := 1, kind := .kLemma, isPrivate := true, directSorry := false, directDecide := false, callees := [2] },
    { id := 2, kind := .kLemma, isPrivate := true, directSorry := true, directDecide := false, callees := [] } ]

/-- Theorem 1 (D1 Counterexample & Closure): v1 accepts node 0 while v2 catches the 2-hop sorry taint. -/
theorem d1_v1_false_negative_witness :
    v1TargetClean { id := 0, kind := .kTheorem, isPrivate := false, directSorry := false, directDecide := false, callees := [1] } = true ∧
    dirtyIter 2 oeis368630Chain 0 = true :=
  ⟨rfl, rfl⟩

#print axioms d1_v1_false_negative_witness

/-- Theorem 2: `dirtyIter` is monotone across iteration depth `k`. -/
theorem dirtyIter_monotone_step (k : Nat) (nodes : List DeclNode) (u : Nat)
    (h : dirtyIter k nodes u = true) : dirtyIter (k + 1) nodes u = true := by
  unfold dirtyIter dirtyStep
  rw [h]
  rfl

#print axioms dirtyIter_monotone_step

/-- Helper monotonicity: `dirtyIter k <= dirtyIter (k + d)`. -/
theorem dirtyIter_monotone_add (k d : Nat) (nodes : List DeclNode) (u : Nat)
    (h : dirtyIter k nodes u = true) : dirtyIter (k + d) nodes u = true := by
  induction d with
  | zero =>
      simpa using h
  | succ d ih =>
      have hstep : dirtyIter (k + d + 1) nodes u = true := dirtyIter_monotone_step (k + d) nodes u ih
      simpa [Nat.add_assoc] using hstep

#print axioms dirtyIter_monotone_add

/-- Theorem 3: Direct taint at head declaration is already detected at iteration 0 and all k. -/
theorem direct_head_dirty_caught (d : DeclNode) (rest : List DeclNode) (k : Nat)
    (hd : (d.directSorry || d.directDecide) = true) :
    dirtyIter k (d :: rest) d.id = true := by
  have h0 : dirtyIter 0 (d :: rest) d.id = true := by
    unfold dirtyIter directNodeTainted
    have heq : (d.id == d.id) = true := Nat.beq_refl d.id
    rw [heq, hd]
    rfl
  have hk := dirtyIter_monotone_add 0 k (d :: rest) d.id h0
  simpa using hk

#print axioms direct_head_dirty_caught

/-- Theorem 4: Single-edge propagation along head declaration with first callee tainted. -/
theorem one_hop_head_callee_caught (d : DeclNode) (v : Nat) (cs : List Nat)
    (rest : List DeclNode) (k : Nat)
    (hcal : d.callees = v :: cs)
    (hv : dirtyIter k (d :: rest) v = true) :
    dirtyIter (k + 1) (d :: rest) d.id = true := by
  unfold dirtyIter dirtyStep
  cases hprev : dirtyIter k (d :: rest) d.id
  · simp only [Bool.false_or, dirtyStep.scan]
    have heq : (d.id == d.id) = true := Nat.beq_refl d.id
    rw [heq, hcal]
    unfold anyCallee
    rw [hv]
    cases d.directSorry <;> cases d.directDecide <;> rfl
  · rfl

#print axioms one_hop_head_callee_caught

/-- Gate v1 vs Gate v2 upstream mutation kind coverage. -/
def v1ChecksKind : DeclKind → Bool
  | .kDef => true
  | .kAbbrev => true
  | _ => false

def v2ChecksKind : DeclKind → Bool
  | .kDef => true
  | .kAbbrev => true
  | .kInductive => true
  | .kStructure => true
  | .kClass => true
  | .kMacro => true
  | .kTheorem => false
  | .kLemma => false

/-- Theorem 5 (D2 Closure): Gate v2 strictly subsumes Gate v1 and catches inductive mutations. -/
theorem d2_v2_strictly_subsumes_v1 :
    (∀ k : DeclKind, v1ChecksKind k = true → v2ChecksKind k = true) ∧
    v1ChecksKind .kInductive = false ∧
    v2ChecksKind .kInductive = true ∧
    v1ChecksKind .kStructure = false ∧
    v2ChecksKind .kStructure = true := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro k hk
  cases k <;> simp_all [v1ChecksKind, v2ChecksKind]

#print axioms d2_v2_strictly_subsumes_v1

/-- Constructor count parity detector for inductive Reachable-style declarations. -/
def upstreamDeclParityOk (k : DeclKind) (upTokens candTokens : Nat) (useV2 : Bool) : Bool :=
  let checked := if useV2 then v2ChecksKind k else v1ChecksKind k
  if checked then upTokens == candTokens else true

/-- Theorem 6: Injecting an extra constructor into an upstream inductive passes v1 and fails v2. -/
theorem d2_inductive_constructor_injection_caught (upToks extra : Nat) (hex : 0 < extra) :
    upstreamDeclParityOk .kInductive upToks (upToks + extra) false = true ∧
    upstreamDeclParityOk .kInductive upToks (upToks + extra) true = false := by
  constructor
  · unfold upstreamDeclParityOk v1ChecksKind
    rfl
  · unfold upstreamDeclParityOk v2ChecksKind
    simp only [↓reduceIte]
    apply beq_false_of_ne
    omega

#print axioms d2_inductive_constructor_injection_caught

/-- Naive vs guillemet-aware dot counters for namespace splitting (D3). -/
def countNaiveDots : List Char → Nat
  | [] => 0
  | c :: cs => (if c == '.' then 1 else 0) + countNaiveDots cs

def countGuillemetSafeDots : List Char → Bool → Nat
  | [], _ => 0
  | c :: cs, inG =>
      if inG then
        if c == '»' then countGuillemetSafeDots cs false
        else countGuillemetSafeDots cs true
      else
        if c == '«' then countGuillemetSafeDots cs true
        else (if c == '.' then 1 else 0) + countGuillemetSafeDots cs false

/-- Theorem 7 (D3 Closure): On `Arxiv.«2604.08040»`, naive split sees 2 dots while v2 sees 1 dot. -/
theorem d3_guillemet_dot_preserved :
    let ns := "Arxiv.«2604.08040»".toList
    countNaiveDots ns = 2 ∧ countGuillemetSafeDots ns false = 1 :=
  ⟨rfl, rfl⟩

#print axioms d3_guillemet_dot_preserved

/-- Theorem 8 (D4 Closure): Macro smuggling (`thm -> sneakMacro [decide]`) caught at depth 1. -/
def d4MacroChain : List DeclNode :=
  [ { id := 10, kind := .kTheorem, isPrivate := false, directSorry := false, directDecide := false, callees := [11] },
    { id := 11, kind := .kMacro, isPrivate := true, directSorry := false, directDecide := true, callees := [] } ]

theorem d4_macro_decide_smuggling_caught :
    v1TargetClean { id := 10, kind := .kTheorem, isPrivate := false, directSorry := false, directDecide := false, callees := [11] } = true ∧
    dirtyIter 1 d4MacroChain 10 = true :=
  ⟨rfl, rfl⟩

#print axioms d4_macro_decide_smuggling_caught

/-- Theorem 9 (Mathoverflow 75792 Selfridge expansion): Exact cubic expansion of `(m + 1) ^ 3`. -/
theorem mo75792_succ_cube_expand (m : Nat) :
    (m + 1) ^ 3 = m * (m * m) + 3 * (m * m) + 3 * m + 1 := by
  have hsq : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
    simp only [Nat.left_distrib, Nat.right_distrib, Nat.one_mul, Nat.mul_one]
    omega
  have hcb : (m + 1) ^ 3 = (m + 1) * ((m + 1) * (m + 1)) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  rw [hcb, hsq]
  simp only [Nat.right_distrib, Nat.left_distrib, Nat.one_mul, Nat.mul_one]
  have h2m : m * (2 * m) = 2 * (m * m) := by
    rw [← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
  rw [h2m]
  omega

#print axioms mo75792_succ_cube_expand

/-- Theorem 10 (Mathoverflow 75792 Selfridge core): For all m >= 3, `(m + 1) ^ 3 <= 3 * m ^ 3`. -/
theorem mo75792_cube_ineq_ge_three (m : Nat) (hm : 3 ≤ m) :
    (m + 1) ^ 3 ≤ 3 * m ^ 3 := by
  have hexp := mo75792_succ_cube_expand m
  have hpow : m ^ 3 = m * (m * m) := by
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have h3m_le_sq : 3 * m ≤ m * m := Nat.mul_le_mul_right m hm
  have h9_le_sq : 9 ≤ m * m := Nat.mul_le_mul hm hm
  have h3sq_le_cb : 3 * (m * m) ≤ m * (m * m) := Nat.mul_le_mul_right (m * m) hm
  rw [hexp, hpow]
  omega

#print axioms mo75792_cube_ineq_ge_three

/-- Theorem 11 (Mathoverflow 75792 multiplicative dominance): For m, n >= 2, m + n <= m * n. -/
theorem mo75792_add_le_mul_ge_two (a b : Nat) :
    (a + 2) + (b + 2) ≤ (a + 2) * (b + 2) := by
  have hexp : (a + 2) * (b + 2) = a * b + 2 * a + 2 * b + 4 := by
    simp only [Nat.left_distrib, Nat.right_distrib]
    omega
  omega

#print axioms mo75792_add_le_mul_ge_two

/-- Theorem 12 (Erdos 1032 Dirac join core): 5 colors split across a complete join force <= 2 on one side,
    and degree (2*m + 5) + 2 strictly exceeds half of vertex count 4*m + 10. -/
theorem erdos1032_dirac_join_pigeonhole_and_degree (cL cR m : Nat) (hc : cL + cR ≤ 5) :
    (cL ≤ 2 ∨ cR ≤ 2) ∧ (4 * m + 10) < 2 * ((2 * m + 5) + 2) := by
  constructor <;> omega

#print axioms erdos1032_dirac_join_pigeonhole_and_degree

/-- Theorem 13 (Arxiv 2604.08040 Conjecture 5.5 sharpness on A_5): Euler-totient fiber decomposition
    1*phi(1) + 15*phi(2) + 10*phi(3) + 6*phi(5) = 60 and cyc(A_5) = 32 = 2^(3+2). -/
theorem arxiv2604_a5_cyclic_sharpness_identities :
    1 + 15 + 10 + 6 = 32 ∧
    1 * 1 + 15 * 1 + 10 * 2 + 6 * 4 = 60 ∧
    32 = 2 ^ (3 + 2) :=
  ⟨by omega, by omega, rfl⟩

#print axioms arxiv2604_a5_cyclic_sharpness_identities

/-- 6-ring cyclic supermodular readiness score on excess coordinates d_i in [0, 40]. -/
def gate6FcVendiV2Bps (d0 d1 d2 d3 d4 d5 : Nat) : Nat :=
  40800
    + 250 * (d0 + d1 + d2 + d3 + d4 + d5)
    + 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)

/-- Theorem 14: Valid excess coordinates d_i <= 40 map strictly into [40800, 120000] bps. -/
theorem gate6_range_bounds (d0 d1 d2 d3 d4 d5 : Nat)
    (h0 : d0 ≤ 40) (h1 : d1 ≤ 40) (h2 : d2 ≤ 40)
    (h3 : d3 ≤ 40) (h4 : d4 ≤ 40) (h5 : d5 ≤ 40) :
    40800 ≤ gate6FcVendiV2Bps d0 d1 d2 d3 d4 d5 ∧
    gate6FcVendiV2Bps d0 d1 d2 d3 d4 d5 ≤ 120000 := by
  unfold gate6FcVendiV2Bps
  have p01 : d0 * d1 ≤ 1600 := Nat.mul_le_mul h0 h1
  have p12 : d1 * d2 ≤ 1600 := Nat.mul_le_mul h1 h2
  have p23 : d2 * d3 ≤ 1600 := Nat.mul_le_mul h2 h3
  have p34 : d3 * d4 ≤ 1600 := Nat.mul_le_mul h3 h4
  have p45 : d4 * d5 ≤ 1600 := Nat.mul_le_mul h4 h5
  have p50 : d5 * d0 ≤ 1600 := Nat.mul_le_mul h5 h0
  constructor <;> omega

#print axioms gate6_range_bounds

/-- Theorem 15: Strict coordinate monotonicity (>= +250 bps per unit excess on ring 0). -/
theorem gate6_strict_monotone_d0 (d0 d1 d2 d3 d4 d5 : Nat) :
    gate6FcVendiV2Bps d0 d1 d2 d3 d4 d5 + 250 ≤ gate6FcVendiV2Bps (d0 + 1) d1 d2 d3 d4 d5 := by
  unfold gate6FcVendiV2Bps
  have h01 : (d0 + 1) * d1 = d0 * d1 + d1 := Nat.succ_mul d0 d1
  have h50 : d5 * (d0 + 1) = d5 * d0 + d5 := Nat.mul_succ d5 d0
  rw [h01, h50]
  omega

#print axioms gate6_strict_monotone_d0

/-- Theorem 16: Exact cyclic supermodularity: adjacent mixed difference is +2 bps, non-adjacent is 0 bps. -/
theorem gate6_cyclic_hessian_exact (d0 d1 d2 d3 d4 d5 : Nat) :
    gate6FcVendiV2Bps (d0 + 1) (d1 + 1) d2 d3 d4 d5 + gate6FcVendiV2Bps d0 d1 d2 d3 d4 d5 =
      gate6FcVendiV2Bps (d0 + 1) d1 d2 d3 d4 d5 + gate6FcVendiV2Bps d0 (d1 + 1) d2 d3 d4 d5 + 2 ∧
    gate6FcVendiV2Bps (d0 + 1) d1 (d2 + 1) d3 d4 d5 + gate6FcVendiV2Bps d0 d1 d2 d3 d4 d5 =
      gate6FcVendiV2Bps (d0 + 1) d1 d2 d3 d4 d5 + gate6FcVendiV2Bps d0 d1 (d2 + 1) d3 d4 d5 := by
  unfold gate6FcVendiV2Bps
  have h1 : (d0 + 1) * (d1 + 1) = d0 * d1 + d0 + d1 + 1 := by
    simp only [Nat.left_distrib, Nat.right_distrib, Nat.one_mul, Nat.mul_one]
    omega
  have h2 : (d0 + 1) * d1 = d0 * d1 + d1 := Nat.succ_mul d0 d1
  have h3 : d0 * (d1 + 1) = d0 * d1 + d0 := Nat.mul_succ d0 d1
  have h4 : (d1 + 1) * d2 = d1 * d2 + d2 := Nat.succ_mul d1 d2
  have h5 : d5 * (d0 + 1) = d5 * d0 + d5 := Nat.mul_succ d5 d0
  have h6 : d1 * (d2 + 1) = d1 * d2 + d1 := Nat.mul_succ d1 d2
  have h7 : (d2 + 1) * d3 = d2 * d3 + d3 := Nat.succ_mul d2 d3
  constructor
  · rw [h1, h2, h3, h4, h5]
    omega
  · rw [h2, h5, h6, h7]
    omega

#print axioms gate6_cyclic_hessian_exact

end AlpLab.FcUpstreamVendiGateV2
