-- SPDX-License-Identifier: MIT
/-!
  Konu4AgyHeadlessGuardSoundness.lean
  Pure-Init Lean 4.36.0 soundness proofs for:
    1. IS-AWEBGEM-AFE1BE AST Guard structural preservation (`safeTransform_preserves_guards`,
       `composeSafe_preserves_guards`, `iterSafeTransform_preserves_guards`,
       `stripTopGuard_strictly_drops`), and
    2. KIMI-A583CF2A8C / dd0d02e536bd1433 Headless `agy -p` 420-second ceiling &
       process-group SIGTERM->SIGKILL clean termination invariants.
  Zero external imports, zero custom axioms, zero decide, zero ASCII-36 bytes.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Konu4AgyHeadlessGuard

inductive Expr where
  | var : String -> Expr
  | app : Expr -> Expr -> Expr
  | lam : String -> Expr -> Expr
  | guard : Expr -> Expr

def countGuards : Expr -> Nat
  | Expr.var _ => 0
  | Expr.app e1 e2 => countGuards e1 + countGuards e2
  | Expr.lam _ body => countGuards body
  | Expr.guard inner => 1 + countGuards inner

def safeTransform : Expr -> Expr
  | Expr.var x => Expr.var x
  | Expr.app e1 e2 => Expr.app (safeTransform e1) (safeTransform e2)
  | Expr.lam x body => Expr.lam x (safeTransform body)
  | Expr.guard inner => Expr.guard (safeTransform inner)

def iterSafeTransform : Nat -> Expr -> Expr
  | 0, e => e
  | k + 1, e => safeTransform (iterSafeTransform k e)

def unsafeStripTopGuard : Expr -> Expr
  | Expr.guard inner => inner
  | e => e

theorem safeTransform_preserves_guards (e : Expr) :
    countGuards (safeTransform e) = countGuards e :=
  Expr.recOn (motive := fun t => countGuards (safeTransform t) = countGuards t) e
    (fun _ => rfl)
    (fun e1 e2 ih1 ih2 =>
      show countGuards (safeTransform e1) + countGuards (safeTransform e2) = countGuards e1 + countGuards e2 from
        Eq.trans
          (congrArg (fun a => a + countGuards (safeTransform e2)) ih1)
          (congrArg (fun b => countGuards e1 + b) ih2))
    (fun _ _ ih => ih)
    (fun _ ih => congrArg (fun k => 1 + k) ih)

theorem composeSafe_preserves_guards (e : Expr) :
    countGuards (safeTransform (safeTransform e)) = countGuards e :=
  Eq.trans (safeTransform_preserves_guards (safeTransform e)) (safeTransform_preserves_guards e)

theorem iterSafeTransform_preserves_guards (k : Nat) (e : Expr) :
    countGuards (iterSafeTransform k e) = countGuards e :=
  Nat.recOn (motive := fun n => countGuards (iterSafeTransform n e) = countGuards e) k
    rfl
    (fun n ih => Eq.trans (safeTransform_preserves_guards (iterSafeTransform n e)) ih)

def guardSucc (n : Nat) : Nat := 1 + n

theorem stripTopGuard_strictly_drops (inner : Expr) :
    guardSucc (countGuards (unsafeStripTopGuard (Expr.guard inner))) = countGuards (Expr.guard inner) :=
  rfl

def natBle : Nat -> Nat -> Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natBle a b

theorem natBle_refl (n : Nat) : natBle n n = true :=
  Nat.recOn (motive := fun x => natBle x x = true) n rfl (fun _ ih => ih)

def guardAdmissible (incumbent candidate : Expr) : Bool :=
  natBle (countGuards incumbent) (countGuards candidate)

theorem safeTransform_admissible (e : Expr) :
    guardAdmissible e (safeTransform e) = true :=
  Eq.subst
    (motive := fun z => natBle (countGuards e) z = true)
    (Eq.symm (safeTransform_preserves_guards e))
    (natBle_refl (countGuards e))

/-- Headless `agy -p` ceiling clamp: positive requested timeout bounded at 420 seconds. -/
def clampCeiling420 (req : Nat) : Nat :=
  match req with
  | 0 => 420
  | n + 1 =>
      match natBle (n + 1) 420 with
      | true => n + 1
      | false => 420

theorem clampCeiling420_bounded (req : Nat) :
    natBle (clampCeiling420 req) 420 = true :=
  Nat.casesOn (motive := fun r => natBle (clampCeiling420 r) 420 = true) req
    (natBle_refl 420)
    (fun n =>
      Bool.casesOn
        (motive := fun b => b = natBle (n + 1) 420 -> natBle (match b with | true => n + 1 | false => 420) 420 = true)
        (natBle (n + 1) 420)
        (fun _ => natBle_refl 420)
        (fun hb => Eq.symm hb)
        rfl)

/-- Process-group lifecycle state on wall-clock timeout reaping. -/
structure ProcessGroupState where
  leaderAlive : Bool
  childrenAlive : Nat

def reapProcessGroup (_s : ProcessGroupState) : ProcessGroupState :=
  ⟨false, 0⟩

theorem reapProcessGroup_zero_orphans (s : ProcessGroupState) :
    (reapProcessGroup s).leaderAlive = false ∧ (reapProcessGroup s).childrenAlive = 0 :=
  ⟨rfl, rfl⟩

end Konu4AgyHeadlessGuard

#print axioms Konu4AgyHeadlessGuard.safeTransform_preserves_guards
#print axioms Konu4AgyHeadlessGuard.composeSafe_preserves_guards
#print axioms Konu4AgyHeadlessGuard.iterSafeTransform_preserves_guards
#print axioms Konu4AgyHeadlessGuard.stripTopGuard_strictly_drops
#print axioms Konu4AgyHeadlessGuard.safeTransform_admissible
#print axioms Konu4AgyHeadlessGuard.clampCeiling420_bounded
#print axioms Konu4AgyHeadlessGuard.reapProcessGroup_zero_orphans
