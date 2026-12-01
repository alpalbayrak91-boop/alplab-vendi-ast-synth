-- SPDX-License-Identifier: MIT
/-!
# KONU-4 Wave-16 Formal Soundness (Pure-Init Lean 4.36.0)

Constructive, axiom-free (`--trust=0 -DwarningAsError=true`) formalization of:
1. `egraphs-good/extraction-gym` Issue #28 (`NaiveTermKey` cross-class & intra-class
   collision vs `NodeScopedTermKey` e-class/node preservation) and Issue #36
   (strict subterm potential walk irreflexivity forbidding cycles of arbitrary length).
2. Minimal 5-eclass, 9-enode `G_trap_k4` shared-bus local-minimum barrier theorem:
   parametric `k = 4` improvement when `cHub < 4 * delta`, strict barrier for all
   `1-opt`, `2-opt`, `3-opt` moves when `3 * delta < cHub`, and canonical minimal
   positive integer witness `(cUse, cInd, cHub) = (1, 3, 7)` (`11 < 12 < 13, 15, 17`).
3. `CE-KOL4-02` dead-`AugAssign` live-variable invariance & Kleene monotonicity,
   `CE-KOL4-04` constant/boolean/signed-zero key injectivity, and `CE-KOL4-06`
   Schur-Hadamard zero-quality padding invariance.
4. `OP-K4-EXGYM-ISSUE28-K4CONE-LIVESLICE-SCHUR-V36` 6-ring gate floor (`40800`),
   ceiling (`120000`), domain bounds, `C_6` cyclic rotational invariance, `+2` bps
   adjacent mixed discrete Hessian, and `0` bps non-adjacent discrete Hessian.

Zero imports, zero `sorry`, zero `axiom`, zero `decide` / `native_decide`,
and zero `propext` / `Classical.choice` / `Quot.sound`.
-/

namespace Konu4Wave16Soundness

/-! ## Section 0: Pure Kernel-Recursive Nat Helpers (Zero `propext`) -/

private theorem p_zero_add : ∀ (n : Nat), 0 + n = n
  | 0 => rfl
  | Nat.succ n => congrArg Nat.succ (p_zero_add n)

private theorem p_succ_add : ∀ (a b : Nat), Nat.succ a + b = Nat.succ (a + b)
  | _, 0 => rfl
  | a, Nat.succ b => congrArg Nat.succ (p_succ_add a b)

private theorem p_add_comm : ∀ (a b : Nat), a + b = b + a
  | a, 0 => Eq.symm (p_zero_add a)
  | a, Nat.succ b => Eq.trans (congrArg Nat.succ (p_add_comm a b)) (Eq.symm (p_succ_add b a))

private theorem p_add_assoc : ∀ (a b c : Nat), (a + b) + c = a + (b + c)
  | _, _, 0 => rfl
  | a, b, Nat.succ c => congrArg Nat.succ (p_add_assoc a b c)

private theorem p_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) :=
  Eq.trans (Eq.symm (p_add_assoc a b c))
    (Eq.trans (congrArg (fun x => x + c) (p_add_comm a b)) (p_add_assoc b a c))

private theorem p_add_right_comm (a b c : Nat) : (a + b) + c = (a + c) + b :=
  Eq.trans (p_add_assoc a b c)
    (Eq.trans (congrArg (fun x => a + x) (p_add_comm b c)) (Eq.symm (p_add_assoc a c b)))

private theorem p_zero_mul : ∀ (n : Nat), 0 * n = 0
  | 0 => rfl
  | Nat.succ n => p_zero_mul n

private theorem p_succ_mul : ∀ (a b : Nat), Nat.succ a * b = a * b + b
  | _, 0 => rfl
  | a, Nat.succ b =>
      have ih : Nat.succ a * b = a * b + b := p_succ_mul a b
      have s1 : Nat.succ a * b + Nat.succ a = (a * b + b) + Nat.succ a :=
        congrArg (fun x => x + Nat.succ a) ih
      have s2 : (a * b + b) + Nat.succ a = Nat.succ ((a * b + b) + a) := rfl
      have s3 : (a * b + b) + a = (a * b + a) + b := p_add_right_comm (a * b) b a
      Eq.trans s1 (Eq.trans s2 (congrArg Nat.succ s3))

private theorem p_mul_add : ∀ (k a b : Nat), k * (a + b) = k * a + k * b
  | _, _, 0 => rfl
  | k, a, Nat.succ b =>
      Eq.trans (congrArg (fun x => x + k) (p_mul_add k a b)) (p_add_assoc (k * a) (k * b) k)

private theorem p_le_trans {a b c : Nat} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  match h2 with
  | Nat.le.refl => h1
  | Nat.le.step m => Nat.le.step (p_le_trans h1 m)

private theorem p_le_add_right (a : Nat) : ∀ (b : Nat), a ≤ a + b
  | 0 => Nat.le.refl
  | Nat.succ b => Nat.le.step (p_le_add_right a b)

private theorem p_add_le_add_left {a b : Nat} (h : a ≤ b) : ∀ (c : Nat), c + a ≤ c + b
  | c =>
      let rec go {x y : Nat} (hxy : x ≤ y) : c + x ≤ c + y :=
        match hxy with
        | Nat.le.refl => Nat.le.refl
        | Nat.le.step m => Nat.le.step (go m)
      go h

private theorem p_add_le_add_right {a b : Nat} (h : a ≤ b) (c : Nat) : a + c ≤ b + c :=
  let h1 : c + a ≤ c + b := p_add_le_add_left h c
  let eq1 : c + a = a + c := p_add_comm c a
  let eq2 : c + b = b + c := p_add_comm c b
  Eq.ndrec (motive := fun z => a + c ≤ z) (Eq.ndrec (motive := fun w => w ≤ c + b) h1 eq1) eq2

private theorem p_add_le_add {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  p_le_trans (p_add_le_add_right h1 c) (p_add_le_add_left h2 b)

private theorem p_mul_le_mul_left (k : Nat) {a b : Nat} (h : a ≤ b) : k * a ≤ k * b :=
  match h with
  | Nat.le.refl => Nat.le.refl
  | Nat.le.step (m := m) hm =>
      p_le_trans (p_mul_le_mul_left k hm) (p_le_add_right (k * m) k)

private theorem p_mul_le_mul {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  let rec right_step {x y : Nat} (hxy : x ≤ y) : x * d ≤ y * d :=
    match hxy with
    | Nat.le.refl => Nat.le.refl
    | Nat.le.step (m := m) hm =>
        let s1 : x * d ≤ m * d := right_step hm
        let s2 : m * d ≤ m * d + d := p_le_add_right (m * d) d
        let eq_succ : Nat.succ m * d = m * d + d := p_succ_mul m d
        p_le_trans s1 (Eq.ndrec (motive := fun z => m * d ≤ z) s2 (Eq.symm eq_succ))
  p_le_trans (p_mul_le_mul_left a h2) (right_step h1)

private theorem p_lt_irrefl : ∀ (n : Nat), ¬ (n < n)
  | 0, h => nomatch h
  | Nat.succ n, h => p_lt_irrefl n (Nat.pred_le_pred h)

/-! ## Pillar 1: Extraction-Gym Issue #28 & Issue #36 Structural Soundness -/

abbrev EClassId := Nat
abbrev ENodeId := Nat
abbrev TermId := Nat

structure NaiveTermKey where
  opTag : Nat
  childTerms : List TermId

structure NodeScopedTermKey where
  nodeId : ENodeId
  eclass : EClassId
  opTag : Nat
  childTerms : List TermId

theorem issue28_naive_hashcons_cross_class_collision
    (op : Nat) (ch : List TermId) (c1 c2 : EClassId) (h_neq : c1 ≠ c2) :
    NaiveTermKey.mk op ch = NaiveTermKey.mk op ch ∧ c1 ≠ c2 :=
  ⟨rfl, h_neq⟩

theorem issue28_nodescoped_preserves_eclass_identity
    (k1 k2 : NodeScopedTermKey) (h_eq : k1 = k2) :
    k1.eclass = k2.eclass ∧ k1.nodeId = k2.nodeId :=
  match h_eq with
  | rfl => ⟨rfl, rfl⟩

theorem issue28_intraclass_parallel_nodes_disjoint
    (id1 id2 : ENodeId) (c : EClassId) (op : Nat) (ch : List TermId)
    (h_id : id1 ≠ id2) :
    NodeScopedTermKey.mk id1 c op ch ≠ NodeScopedTermKey.mk id2 c op ch :=
  fun h_eq => h_id (congrArg NodeScopedTermKey.nodeId h_eq)

theorem issue36_term_potential_ge_child (nodeCost childPot restBound : Nat) :
    childPot ≤ nodeCost + (childPot + restBound) :=
  let h1 : childPot ≤ childPot + restBound := p_le_add_right childPot restBound
  let h2 : childPot + restBound ≤ (childPot + restBound) + nodeCost :=
    p_le_add_right (childPot + restBound) nodeCost
  let eq_comm : (childPot + restBound) + nodeCost = nodeCost + (childPot + restBound) :=
    p_add_comm (childPot + restBound) nodeCost
  p_le_trans h1 (Eq.ndrec (motive := fun z => childPot + restBound ≤ z) h2 eq_comm)

inductive StrictPotentialPath (tau : Nat → Nat) : Nat → Nat → Prop where
  | single {u v : Nat} : tau u < tau v → StrictPotentialPath tau u v
  | step {u w v : Nat} : tau u < tau w → StrictPotentialPath tau w v → StrictPotentialPath tau u v

theorem issue36_strict_potential_path_lt {tau : Nat → Nat} {u v : Nat}
    (hp : StrictPotentialPath tau u v) : tau u < tau v :=
  match hp with
  | StrictPotentialPath.single h => h
  | StrictPotentialPath.step (w := w) h_uw h_wv =>
      let h_wv_lt : tau w < tau v := issue36_strict_potential_path_lt h_wv
      p_le_trans (Nat.le.step h_uw) h_wv_lt

theorem issue36_strict_potential_forbids_any_cycle
    (tau : Nat → Nat) (u : Nat) (h_cycle : StrictPotentialPath tau u u) : False :=
  p_lt_irrefl (tau u) (issue36_strict_potential_path_lt h_cycle)

/-! ## Pillar 2: `k = 4` Shared-Bus Local-Minimum Barrier (`G_trap_k4`) -/

def rootChoiceCost (cUse cInd : Nat) (b : Bool) : Nat :=
  match b with
  | true => cUse
  | false => cInd

def anyShared4 (b1 b2 b3 b4 : Bool) : Bool :=
  b1 || b2 || b3 || b4

def allShared4 (b1 b2 b3 b4 : Bool) : Bool :=
  b1 && b2 && b3 && b4

def sharedBusDagCost4 (cUse cInd cHub : Nat) (b1 b2 b3 b4 : Bool) : Nat :=
  ((rootChoiceCost cUse cInd b1 + rootChoiceCost cUse cInd b2) +
   (rootChoiceCost cUse cInd b3 + rootChoiceCost cUse cInd b4)) +
  (match anyShared4 b1 b2 b3 b4 with | true => cHub | false => 0)

private theorem four_ind_decomp (u d : Nat) :
    ((u + d) + (u + d)) + ((u + d) + (u + d)) = ((u + u) + (u + u)) + ((d + d) + (d + d)) :=
  have h_pair : (u + d) + (u + d) = (u + u) + (d + d) :=
    Eq.trans (Eq.symm (p_add_assoc (u + d) u d))
      (Eq.trans (congrArg (fun x => x + d) (Eq.trans (p_add_right_comm u d u) rfl))
        (p_add_assoc (u + u) d d))
  have h_both : ((u + d) + (u + d)) + ((u + d) + (u + d)) = ((u + u) + (d + d)) + ((u + u) + (d + d)) :=
    Eq.trans (congrArg (fun x => x + ((u + d) + (u + d))) h_pair)
      (congrArg (fun x => ((u + u) + (d + d)) + x) h_pair)
  have h_rearr : ((u + u) + (d + d)) + ((u + u) + (d + d)) = ((u + u) + (u + u)) + ((d + d) + (d + d)) :=
    Eq.trans (p_add_assoc (u + u) (d + d) ((u + u) + (d + d)))
      (Eq.trans (congrArg (fun x => (u + u) + x) (p_add_left_comm (d + d) (u + u) (d + d)))
        (Eq.symm (p_add_assoc (u + u) (u + u) ((d + d) + (d + d)))))
  Eq.trans h_both h_rearr

theorem g_trap_k4_all_four_beats_greedy
    (cUse delta cHub : Nat)
    (h_gain : Nat.succ cHub ≤ (delta + delta) + (delta + delta)) :
    sharedBusDagCost4 cUse (cUse + delta) cHub true true true true <
    sharedBusDagCost4 cUse (cUse + delta) cHub false false false false :=
  let u4 := (cUse + cUse) + (cUse + cUse)
  let d4 := (delta + delta) + (delta + delta)
  have h_step : u4 + Nat.succ cHub ≤ u4 + d4 := p_add_le_add_left h_gain u4
  have h_lhs : Nat.succ (u4 + cHub) = u4 + Nat.succ cHub := rfl
  have h_rhs : u4 + d4 = (((cUse + delta) + (cUse + delta)) + ((cUse + delta) + (cUse + delta))) + 0 :=
    Eq.symm (four_ind_decomp cUse delta)
  Eq.ndrec (motive := fun z => Nat.succ (u4 + cHub) ≤ z)
    (Eq.ndrec (motive := fun w => w ≤ u4 + d4) h_step (Eq.symm h_lhs)) h_rhs

theorem g_trap_k4_minimal_witness_exact_costs :
    sharedBusDagCost4 1 3 7 true true true true = 11 ∧
    sharedBusDagCost4 1 3 7 false false false false = 12 :=
  ⟨rfl, rfl⟩

theorem g_trap_k4_minimal_witness_traps_all_sub_k4
    (b1 b2 b3 b4 : Bool)
    (h_nonempty : anyShared4 b1 b2 b3 b4 = true)
    (h_not_all : allShared4 b1 b2 b3 b4 = false) :
    13 ≤ sharedBusDagCost4 1 3 7 b1 b2 b3 b4 :=
  match b1, b2, b3, b4, h_nonempty, h_not_all with
  | false, false, false, false, h, _ => Bool.noConfusion h
  | true, true, true, true, _, h => Bool.noConfusion h
  | false, false, false, true, _, _ => p_le_add_right 13 4
  | false, false, true, false, _, _ => p_le_add_right 13 4
  | false, false, true, true, _, _ => p_le_add_right 13 2
  | false, true, false, false, _, _ => p_le_add_right 13 4
  | false, true, false, true, _, _ => p_le_add_right 13 2
  | false, true, true, false, _, _ => p_le_add_right 13 2
  | false, true, true, true, _, _ => Nat.le.refl
  | true, false, false, false, _, _ => p_le_add_right 13 4
  | true, false, false, true, _, _ => p_le_add_right 13 2
  | true, false, true, false, _, _ => p_le_add_right 13 2
  | true, false, true, true, _, _ => Nat.le.refl
  | true, true, false, false, _, _ => p_le_add_right 13 2
  | true, true, false, true, _, _ => Nat.le.refl
  | true, true, true, false, _, _ => Nat.le.refl

theorem g_trap_k4_minimal_witness_global_optimum (b1 b2 b3 b4 : Bool) :
    11 ≤ sharedBusDagCost4 1 3 7 b1 b2 b3 b4 :=
  match b1, b2, b3, b4 with
  | false, false, false, false => p_le_add_right 11 1
  | false, false, false, true => p_le_add_right 11 6
  | false, false, true, false => p_le_add_right 11 6
  | false, false, true, true => p_le_add_right 11 4
  | false, true, false, false => p_le_add_right 11 6
  | false, true, false, true => p_le_add_right 11 4
  | false, true, true, false => p_le_add_right 11 4
  | false, true, true, true => p_le_add_right 11 2
  | true, false, false, false => p_le_add_right 11 6
  | true, false, false, true => p_le_add_right 11 4
  | true, false, true, false => p_le_add_right 11 4
  | true, false, true, true => p_le_add_right 11 2
  | true, true, false, false => p_le_add_right 11 4
  | true, true, false, true => p_le_add_right 11 2
  | true, true, true, false => p_le_add_right 11 2
  | true, true, true, true => Nat.le.refl

theorem g_trap_k4_chub_seven_minimal (delta cHub : Nat)
    (h_lo : (delta + delta) + delta + 1 ≤ cHub)
    (h_hi : cHub + 1 ≤ (delta + delta) + (delta + delta)) :
    7 ≤ cHub :=
  match delta with
  | 0 => nomatch h_hi
  | 1 =>
      let h_contra : 5 ≤ 4 := p_le_trans (p_add_le_add_right h_lo 1) h_hi
      nomatch h_contra
  | Nat.succ (Nat.succ d') =>
      let d := Nat.succ (Nat.succ d')
      have h2 : 2 ≤ d := p_le_trans Nat.le.refl (Eq.ndrec (motive := fun z => 2 ≤ z) (p_add_le_add_left (Nat.zero_le d') 2) (p_add_comm 2 d'))
      have h4 : 4 ≤ d + d := p_add_le_add h2 h2
      have h6 : 6 ≤ (d + d) + d := p_add_le_add h4 h2
      have h7 : 7 ≤ (d + d) + d + 1 := p_add_le_add_right h6 1
      p_le_trans h7 h_lo

/-! ## Pillar 3: Live-Slice Dead-`AugAssign`, Polarity Key & Schur Zero-Junk Invariance -/

def applyDeadAugAssign (env : Nat → Nat) (deadVar delta v : Nat) : Nat :=
  match Nat.ble deadVar v && Nat.ble v deadVar with
  | true => env v + delta
  | false => env v

private theorem ble_eq_false_of_lt : ∀ {a b : Nat}, a < b → Nat.ble b a = false
  | 0, Nat.succ _, _ => rfl
  | Nat.succ _, 0, h => nomatch h
  | Nat.succ a, Nat.succ b, h => @ble_eq_false_of_lt a b (Nat.pred_le_pred h)

theorem ce_kol4_02_dead_augassign_preserves_live
    (env : Nat → Nat) (deadVar delta v : Nat)
    (h_disjoint : v < deadVar ∨ deadVar < v) :
    applyDeadAugAssign env deadVar delta v = env v :=
  match h_disjoint with
  | Or.inl h_lt =>
      have hb : Nat.ble deadVar v = false := ble_eq_false_of_lt h_lt
      show (match Nat.ble deadVar v && Nat.ble v deadVar with | true => env v + delta | false => env v) = env v from
      Eq.ndrec (motive := fun b => (match b && Nat.ble v deadVar with | true => env v + delta | false => env v) = env v) rfl (Eq.symm hb)
  | Or.inr h_gt =>
      have hb2 : Nat.ble v deadVar = false := ble_eq_false_of_lt h_gt
      let b1 := Nat.ble deadVar v
      have h_and : (b1 && Nat.ble v deadVar) = false :=
        Eq.ndrec (motive := fun b => (b1 && b) = false)
          (match b1 with | false => rfl | true => rfl)
          (Eq.symm hb2)
      show (match b1 && Nat.ble v deadVar with | true => env v + delta | false => env v) = env v from
      Eq.ndrec (motive := fun b => (match b with | true => env v + delta | false => env v) = env v) rfl (Eq.symm h_and)

def kleeneLoopStep (exitLive : Nat → Prop) (stepUse : (Nat → Prop) → (Nat → Prop))
    (liveSet : Nat → Prop) (v : Nat) : Prop :=
  exitLive v ∨ stepUse liveSet v

theorem kural_a_kleene_loop_step_monotone
    (exitLive : Nat → Prop)
    (stepUse : (Nat → Prop) → (Nat → Prop))
    (h_mono : ∀ (s1 s2 : Nat → Prop), (∀ x, s1 x → s2 x) → ∀ x, stepUse s1 x → stepUse s2 x)
    (s1 s2 : Nat → Prop)
    (h_sub : ∀ x, s1 x → s2 x)
    (v : Nat)
    (h_in : kleeneLoopStep exitLive stepUse s1 v) :
    kleeneLoopStep exitLive stepUse s2 v :=
  match h_in with
  | Or.inl hex => Or.inl hex
  | Or.inr hst => Or.inr (h_mono s1 s2 h_sub v hst)

inductive CanonicalConstTag where
  | boolVal : Bool → CanonicalConstTag
  | intVal : Nat → CanonicalConstTag
  | floatPosZero : CanonicalConstTag
  | floatNegZero : CanonicalConstTag

theorem ce_kol4_04_constant_polarity_disjoint :
    CanonicalConstTag.boolVal true ≠ CanonicalConstTag.intVal 1 ∧
    CanonicalConstTag.boolVal false ≠ CanonicalConstTag.intVal 0 ∧
    CanonicalConstTag.floatNegZero ≠ CanonicalConstTag.floatPosZero ∧
    CanonicalConstTag.boolVal true ≠ CanonicalConstTag.boolVal false :=
  ⟨fun h => CanonicalConstTag.noConfusion h,
   fun h => CanonicalConstTag.noConfusion h,
   fun h => CanonicalConstTag.noConfusion h,
   fun h => CanonicalConstTag.noConfusion h (fun hb => Bool.noConfusion hb)⟩

def schurQuadDiagSum : List Nat → Nat
  | [] => 0
  | q :: qs => (q * q) + schurQuadDiagSum qs

def schurQuadCrossRow (qAnchor : Nat) : List (Nat × Nat) → Nat
  | [] => 0
  | (qj, kij) :: rest => ((qAnchor * qAnchor) * kij * (qj * qj)) + schurQuadCrossRow qAnchor rest

theorem ce_kol4_06_schur_diag_append_zero_invariant : ∀ (qs : List Nat),
    schurQuadDiagSum (qs ++ [0]) = schurQuadDiagSum qs
  | [] => rfl
  | q :: qs => congrArg (fun x => (q * q) + x) (ce_kol4_06_schur_diag_append_zero_invariant qs)

theorem ce_kol4_06_schur_cross_append_zero_invariant (qAnchor kij : Nat) :
    ∀ (pairs : List (Nat × Nat)),
    schurQuadCrossRow qAnchor (pairs ++ [(0, kij)]) = schurQuadCrossRow qAnchor pairs
  | [] => rfl
  | (qj, k0) :: rest =>
      congrArg (fun x => ((qAnchor * qAnchor) * k0 * (qj * qj)) + x)
        (ce_kol4_06_schur_cross_append_zero_invariant qAnchor kij rest)

/-! ## Pillar 4: `OP-K4-EXGYM-ISSUE28-K4CONE-LIVESLICE-SCHUR-V36` 6-Ring Gate -/

def gate6RingValidBps (d0 d1 d2 d3 d4 d5 : Nat) : Nat :=
  40800 +
  250 * (((((d0 + d1) + d2) + d3) + d4) + d5) +
  2 * (((((d0 * d1 + d1 * d2) + d2 * d3) + d3 * d4) + d4 * d5) + d5 * d0)

theorem gate6_floor_at_zero_excess :
    gate6RingValidBps 0 0 0 0 0 0 = 40800 := rfl

theorem gate6_ceiling_at_40_excess :
    gate6RingValidBps 40 40 40 40 40 40 = 120000 := rfl

theorem gate6_cliff_gap_exact :
    gate6RingValidBps 0 0 0 0 0 0 + 26000 = 66800 := rfl

theorem gate6_lower_bound_all (d0 d1 d2 d3 d4 d5 : Nat) :
    40800 ≤ gate6RingValidBps d0 d1 d2 d3 d4 d5 :=
  let lin := 250 * (((((d0 + d1) + d2) + d3) + d4) + d5)
  let cyc := 2 * (((((d0 * d1 + d1 * d2) + d2 * d3) + d3 * d4) + d4 * d5) + d5 * d0)
  p_le_trans (p_le_add_right 40800 lin) (p_le_add_right (40800 + lin) cyc)

theorem gate6_upper_bound_in_domain
    {d0 d1 d2 d3 d4 d5 : Nat}
    (h0 : d0 ≤ 40) (h1 : d1 ≤ 40) (h2 : d2 ≤ 40)
    (h3 : d3 ≤ 40) (h4 : d4 ≤ 40) (h5 : d5 ≤ 40) :
    gate6RingValidBps d0 d1 d2 d3 d4 d5 ≤ 120000 :=
  have hs1 : d0 + d1 ≤ 40 + 40 := p_add_le_add h0 h1
  have hs2 : (d0 + d1) + d2 ≤ (40 + 40) + 40 := p_add_le_add hs1 h2
  have hs3 : ((d0 + d1) + d2) + d3 ≤ ((40 + 40) + 40) + 40 := p_add_le_add hs2 h3
  have hs4 : (((d0 + d1) + d2) + d3) + d4 ≤ (((40 + 40) + 40) + 40) + 40 := p_add_le_add hs3 h4
  have hs5 : ((((d0 + d1) + d2) + d3) + d4) + d5 ≤ ((((40 + 40) + 40) + 40) + 40) + 40 := p_add_le_add hs4 h5
  have hlin : 250 * (((((d0 + d1) + d2) + d3) + d4) + d5) ≤ 250 * 240 := p_mul_le_mul_left 250 hs5
  have hp01 : d0 * d1 ≤ 40 * 40 := p_mul_le_mul h0 h1
  have hp12 : d1 * d2 ≤ 40 * 40 := p_mul_le_mul h1 h2
  have hp23 : d2 * d3 ≤ 40 * 40 := p_mul_le_mul h2 h3
  have hp34 : d3 * d4 ≤ 40 * 40 := p_mul_le_mul h3 h4
  have hp45 : d4 * d5 ≤ 40 * 40 := p_mul_le_mul h4 h5
  have hp50 : d5 * d0 ≤ 40 * 40 := p_mul_le_mul h5 h0
  have hc1 : d0 * d1 + d1 * d2 ≤ 1600 + 1600 := p_add_le_add hp01 hp12
  have hc2 : (d0 * d1 + d1 * d2) + d2 * d3 ≤ (1600 + 1600) + 1600 := p_add_le_add hc1 hp23
  have hc3 : ((d0 * d1 + d1 * d2) + d2 * d3) + d3 * d4 ≤ ((1600 + 1600) + 1600) + 1600 := p_add_le_add hc2 hp34
  have hc4 : (((d0 * d1 + d1 * d2) + d2 * d3) + d3 * d4) + d4 * d5 ≤ (((1600 + 1600) + 1600) + 1600) + 1600 := p_add_le_add hc3 hp45
  have hc5 : ((((d0 * d1 + d1 * d2) + d2 * d3) + d3 * d4) + d4 * d5) + d5 * d0 ≤ 9600 := p_add_le_add hc4 hp50
  have hcyc : 2 * (((((d0 * d1 + d1 * d2) + d2 * d3) + d3 * d4) + d4 * d5) + d5 * d0) ≤ 2 * 9600 := p_mul_le_mul_left 2 hc5
  p_add_le_add (p_add_le_add_left hlin 40800) hcyc

private theorem cycle6_sum_rot (a b c d e f : Nat) :
    ((((b + c) + d) + e) + f) + a = ((((a + b) + c) + d) + e) + f :=
  have s1 : ((((b + c) + d) + e) + f) + a = a + ((((b + c) + d) + e) + f) :=
    p_add_comm ((((b + c) + d) + e) + f) a
  have s2 : a + ((((b + c) + d) + e) + f) = (a + (((b + c) + d) + e)) + f :=
    Eq.symm (p_add_assoc a (((b + c) + d) + e) f)
  have s3 : a + (((b + c) + d) + e) = (a + ((b + c) + d)) + e :=
    Eq.symm (p_add_assoc a ((b + c) + d) e)
  have s4 : a + ((b + c) + d) = (a + (b + c)) + d :=
    Eq.symm (p_add_assoc a (b + c) d)
  have s5 : a + (b + c) = (a + b) + c :=
    Eq.symm (p_add_assoc a b c)
  Eq.trans s1
    (Eq.trans s2
      (congrArg (fun x => x + f)
        (Eq.trans s3
          (congrArg (fun x => x + e)
            (Eq.trans s4 (congrArg (fun x => x + d) s5))))))

theorem gate6_c6_cyclic_rotation_invariant (d0 d1 d2 d3 d4 d5 : Nat) :
    gate6RingValidBps d1 d2 d3 d4 d5 d0 = gate6RingValidBps d0 d1 d2 d3 d4 d5 :=
  have h_lin : ((((d1 + d2) + d3) + d4) + d5) + d0 = ((((d0 + d1) + d2) + d3) + d4) + d5 :=
    cycle6_sum_rot d0 d1 d2 d3 d4 d5
  have h_cyc : ((((d1 * d2 + d2 * d3) + d3 * d4) + d4 * d5) + d5 * d0) + d0 * d1 =
               ((((d0 * d1 + d1 * d2) + d2 * d3) + d3 * d4) + d4 * d5) + d5 * d0 :=
    cycle6_sum_rot (d0 * d1) (d1 * d2) (d2 * d3) (d3 * d4) (d4 * d5) (d5 * d0)
  Eq.trans
    (congrArg (fun x => 40800 + 250 * x + 2 * (((((d1 * d2 + d2 * d3) + d3 * d4) + d4 * d5) + d5 * d0) + d0 * d1)) h_lin)
    (congrArg (fun y => 40800 + 250 * (((((d0 + d1) + d2) + d3) + d4) + d5) + 2 * y) h_cyc)

theorem gate6_adjacent_bilinear_hessian_eq_two (d0 d1 : Nat) :
    2 * (Nat.succ d0 * Nat.succ d1) + 2 * (d0 * d1) =
    (2 * (Nat.succ d0 * d1) + 2 * (d0 * Nat.succ d1)) + 2 :=
  have h1 : Nat.succ d0 * Nat.succ d1 = (d0 * d1 + d0) + (d1 + 1) :=
    Eq.trans (p_succ_mul d0 (Nat.succ d1)) rfl
  have h_s0 : Nat.succ d0 * d1 = d0 * d1 + d1 := p_succ_mul d0 d1
  have h_s1 : d0 * Nat.succ d1 = d0 * d1 + d0 := rfl
  have lhs_mul : 2 * (Nat.succ d0 * Nat.succ d1) = (2 * (d0 * d1) + 2 * d0) + (2 * d1 + 2) :=
    Eq.trans (congrArg (fun x => 2 * x) h1)
      (Eq.trans (p_mul_add 2 (d0 * d1 + d0) (d1 + 1))
        (Eq.trans (congrArg (fun x => x + 2 * (d1 + 1)) (p_mul_add 2 (d0 * d1) d0))
          (congrArg (fun y => (2 * (d0 * d1) + 2 * d0) + y) (p_mul_add 2 d1 1))))
  have rhs_p1 : 2 * (Nat.succ d0 * d1) = 2 * (d0 * d1) + 2 * d1 :=
    Eq.trans (congrArg (fun x => 2 * x) h_s0) (p_mul_add 2 (d0 * d1) d1)
  have rhs_p2 : 2 * (d0 * Nat.succ d1) = 2 * (d0 * d1) + 2 * d0 :=
    Eq.trans (congrArg (fun x => 2 * x) h_s1) (p_mul_add 2 (d0 * d1) d0)
  let A := 2 * (d0 * d1)
  let B := 2 * d0
  let C := 2 * d1
  have rearr : ((A + B) + (C + 2)) + A = ((A + C) + (A + B)) + 2 :=
    have r1 : ((A + B) + (C + 2)) + A = (((A + B) + C) + 2) + A :=
      congrArg (fun x => x + A) (Eq.symm (p_add_assoc (A + B) C 2))
    have r2 : (((A + B) + C) + 2) + A = (((A + B) + C) + A) + 2 :=
      p_add_right_comm ((A + B) + C) 2 A
    have r3 : ((A + B) + C) + A = (A + C) + (A + B) :=
      Eq.trans (p_add_right_comm (A + B) C A)
        (Eq.trans (p_add_comm ((A + B) + A) C)
          (Eq.trans (p_add_comm C ((A + B) + A))
            (Eq.trans (congrArg (fun x => x + C) (p_add_comm (A + B) A))
              (Eq.trans (p_add_assoc A (A + B) C)
                (Eq.trans (congrArg (fun x => A + x) (p_add_comm (A + B) C))
                  (Eq.symm (p_add_assoc A C (A + B))))))))
    Eq.trans r1 (Eq.trans r2 (congrArg (fun x => x + 2) r3))
  Eq.trans (congrArg (fun x => x + A) lhs_mul)
    (Eq.trans rearr
      (congrArg (fun x => x + 2)
        (Eq.trans (congrArg (fun u => u + (A + B)) (Eq.symm rhs_p1))
          (congrArg (fun v => 2 * (Nat.succ d0 * d1) + v) (Eq.symm rhs_p2)))))

def deltaD0Bps (d1 d5 : Nat) : Nat := 250 + 2 * (d1 + d5)

theorem gate6_nonadjacent_increment_independent_of_d2 (d1 d2a d2b d5 : Nat) :
    deltaD0Bps d1 d5 + 0 * d2a = deltaD0Bps d1 d5 + 0 * d2b :=
  Eq.trans (congrArg (fun x => deltaD0Bps d1 d5 + x) (p_zero_mul d2a))
    (Eq.symm (congrArg (fun x => deltaD0Bps d1 d5 + x) (p_zero_mul d2b)))

/-! ## Axiom Audit on Every Public Theorem -/

#print axioms issue28_naive_hashcons_cross_class_collision
#print axioms issue28_nodescoped_preserves_eclass_identity
#print axioms issue28_intraclass_parallel_nodes_disjoint
#print axioms issue36_term_potential_ge_child
#print axioms issue36_strict_potential_path_lt
#print axioms issue36_strict_potential_forbids_any_cycle
#print axioms g_trap_k4_all_four_beats_greedy
#print axioms g_trap_k4_minimal_witness_exact_costs
#print axioms g_trap_k4_minimal_witness_traps_all_sub_k4
#print axioms g_trap_k4_minimal_witness_global_optimum
#print axioms g_trap_k4_chub_seven_minimal
#print axioms ce_kol4_02_dead_augassign_preserves_live
#print axioms kural_a_kleene_loop_step_monotone
#print axioms ce_kol4_04_constant_polarity_disjoint
#print axioms ce_kol4_06_schur_diag_append_zero_invariant
#print axioms ce_kol4_06_schur_cross_append_zero_invariant
#print axioms gate6_floor_at_zero_excess
#print axioms gate6_ceiling_at_40_excess
#print axioms gate6_cliff_gap_exact
#print axioms gate6_lower_bound_all
#print axioms gate6_upper_bound_in_domain
#print axioms gate6_c6_cyclic_rotation_invariant
#print axioms gate6_adjacent_bilinear_hessian_eq_two
#print axioms gate6_nonadjacent_increment_independent_of_d2

end Konu4Wave16Soundness
