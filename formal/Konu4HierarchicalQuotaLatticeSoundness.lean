-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
-- SPDX-License-Identifier: MIT
/-!
  Konu4HierarchicalQuotaLatticeSoundness.lean
  Pure-Init Lean 4 soundness proofs for hierarchical (account, provider, model)
  quota-gate cooldown join, HTTP 402 / account-daily-quota wildcard propagation,
  per-model rate-limit isolation, and fail-closed DB-vs-memory cap meet.
  Closes counterexamples CE-1a, CE-1b, CE-2, CE-3, and CE-4 audited in BLG-4360A77B.
  Zero external imports, zero axioms, zero unproved holes, zero decide, zero ASCII-36 bytes.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Konu4HierarchicalQuotaLattice

def natBle : Nat -> Nat -> Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natBle a b

def natBlt (a b : Nat) : Bool :=
  natBle (a + 1) b

def natMax : Nat -> Nat -> Nat
  | 0, b => b
  | a + 1, 0 => a + 1
  | a + 1, b + 1 => (natMax a b) + 1

def natMin : Nat -> Nat -> Nat
  | 0, _ => 0
  | _ + 1, 0 => 0
  | a + 1, b + 1 => (natMin a b) + 1

theorem natBle_left_max (a b : Nat) : natBle a (natMax a b) = true :=
  Nat.recOn (motive := fun x => ∀ y : Nat, natBle x (natMax x y) = true) a
    (fun _ => rfl)
    (fun x ih y =>
      Nat.casesOn (motive := fun z => natBle (x + 1) (natMax (x + 1) z) = true) y
        (Nat.recOn (motive := fun u => natBle u u = true) (x + 1) rfl (fun _ ihu => ihu))
        (fun z => ih z))
    b

theorem natBle_right_max (a b : Nat) : natBle b (natMax a b) = true :=
  Nat.recOn (motive := fun x => ∀ y : Nat, natBle y (natMax x y) = true) a
    (fun y => Nat.recOn (motive := fun u => natBle u u = true) y rfl (fun _ ihu => ihu))
    (fun _ ih y =>
      Nat.casesOn (motive := fun z => natBle z (natMax (_ + 1) z) = true) y
        rfl
        (fun z => ih z))
    b

theorem natBle_trans {a b c : Nat} : natBle a b = true -> natBle b c = true -> natBle a c = true :=
  Nat.recOn (motive := fun x => ∀ y z : Nat, natBle x y = true -> natBle y z = true -> natBle x z = true) a
    (fun _ _ _ _ => rfl)
    (fun x ih y z =>
      Nat.casesOn (motive := fun u => natBle (x + 1) u = true -> natBle u z = true -> natBle (x + 1) z = true) y
        (fun hxy _ => Bool.noConfusion hxy)
        (fun u =>
          Nat.casesOn (motive := fun v => natBle (x + 1) (u + 1) = true -> natBle (u + 1) v = true -> natBle (x + 1) v = true) z
            (fun _ hyz => Bool.noConfusion hyz)
            (fun v hxy hyz => ih u v hxy hyz)))
    b c

theorem natMin_ble_left (a b : Nat) : natBle (natMin a b) a = true :=
  Nat.recOn (motive := fun x => ∀ y : Nat, natBle (natMin x y) x = true) a
    (fun _ => rfl)
    (fun _ ih y =>
      Nat.casesOn (motive := fun z => natBle (natMin (_ + 1) z) (_ + 1) = true) y
        rfl
        (fun z => ih z))
    b

theorem natMin_ble_right (a b : Nat) : natBle (natMin a b) b = true :=
  Nat.recOn (motive := fun x => ∀ y : Nat, natBle (natMin x y) y = true) a
    (fun _ => rfl)
    (fun _ ih y =>
      Nat.casesOn (motive := fun z => natBle (natMin (_ + 1) z) z = true) y
        rfl
        (fun z => ih z))
    b

theorem natMin_zero_right (a : Nat) : natMin a 0 = 0 :=
  Nat.casesOn (motive := fun x => natMin x 0 = 0) a rfl (fun _ => rfl)

/-- Unpatched lookup model: returns model entry unconditionally when row exists, shadowing '*'. -/
def buggyShadowCooldown (cdStar cdModel : Option Nat) (hasModelRow : Bool) : Option Nat :=
  match hasModelRow with
  | true => cdModel
  | false => cdStar

/-- Patched hierarchical join over Option Nat: max over active (some) timestamps. -/
def effectiveCooldown (cdStar cdModel : Option Nat) : Option Nat :=
  match cdStar, cdModel with
  | none, none => none
  | some s, none => some s
  | none, some m => some m
  | some s, some m => some (natMax s m)

/-- Strict timestamp blocking predicate: blocked iff some u with now < u. -/
def isBlocked (now : Nat) (cd : Option Nat) : Bool :=
  match cd with
  | none => false
  | some u => natBlt now u

/-- Fail-closed cap meet between in-memory policy and optional DB row cap. -/
def effectiveCap (memCap : Nat) (dbCap : Option Nat) : Nat :=
  match dbCap with
  | none => memCap
  | some d => natMin memCap d

inductive ErrorClass where
  | localInfra : ErrorClass
  | perModelQuota429 : ErrorClass
  | accountCredit402 : ErrorClass
  | accountDailyQuota : ErrorClass

structure TwoModelPolicyState where
  cdStar : Option Nat
  cdM1 : Option Nat
  cdM2 : Option Nat

def applyFailureCooldown
    (st : TwoModelPolicyState)
    (onModel1 : Bool)
    (err : ErrorClass)
    (untilTs : Nat) : TwoModelPolicyState :=
  match err with
  | ErrorClass.localInfra => st
  | ErrorClass.perModelQuota429 =>
      match onModel1 with
      | true => { st with cdM1 := effectiveCooldown st.cdM1 (some untilTs) }
      | false => { st with cdM2 := effectiveCooldown st.cdM2 (some untilTs) }
  | ErrorClass.accountCredit402 =>
      { st with cdStar := effectiveCooldown st.cdStar (some untilTs) }
  | ErrorClass.accountDailyQuota =>
      { st with cdStar := effectiveCooldown st.cdStar (some untilTs) }

/-- Theorem 1 (CE-1a witness): A NULL model row completely drops an active '*' quarantine in the unpatched lookup. -/
theorem ce1a_null_model_row_bypasses_star_quarantine (now extra : Nat) :
    buggyShadowCooldown (some (now + 1 + extra)) none true = none :=
  rfl

/-- Theorem 2 (CE-1b witness): An expired model cooldown shadows a strictly later '*' quarantine in the unpatched lookup. -/
theorem ce1b_expired_model_row_bypasses_star_quarantine (m extra : Nat) :
    buggyShadowCooldown (some (m + 1 + extra)) (some m) true = some m :=
  rfl

/-- Theorem 3: Patched effectiveCooldown preserves '*' quarantine when model cooldown is NULL. -/
theorem effectiveCooldown_dominates_star_none (s : Nat) :
    effectiveCooldown (some s) none = some s :=
  rfl

/-- Theorem 4: Patched effectiveCooldown upper-bounds both '*' and model timestamps when both exist. -/
theorem effectiveCooldown_dominates_both_some (s m : Nat) :
    effectiveCooldown (some s) (some m) = some (natMax s m) ∧
    natBle s (natMax s m) = true ∧
    natBle m (natMax s m) = true :=
  ⟨rfl, ⟨natBle_left_max s m, natBle_right_max s m⟩⟩

/-- Theorem 5: Active '*' quarantine (natBlt now s = true) blocks reservation regardless of cdModel. -/
theorem effectiveCooldown_blocks_whenever_star_active
    (now s : Nat) (cdModel : Option Nat) (h : natBlt now s = true) :
    isBlocked now (effectiveCooldown (some s) cdModel) = true :=
  match cdModel with
  | none => h
  | some m => natBle_trans h (natBle_left_max s m)

/-- Theorem 6: Per-model 429 cooldown on Model 1 blocks Model 1 while leaving sibling Model 2 unblocked when cdStar = none. -/
theorem perModelQuota429_isolates_sibling (now untilTs : Nat) (h : natBlt now untilTs = true) :
    let st0 : TwoModelPolicyState := ⟨none, none, none⟩
    let st1 := applyFailureCooldown st0 true ErrorClass.perModelQuota429 untilTs
    isBlocked now (effectiveCooldown st1.cdStar st1.cdM1) = true ∧
    isBlocked now (effectiveCooldown st1.cdStar st1.cdM2) = false :=
  ⟨h, rfl⟩

/-- Theorem 7 (Closes CE-2): HTTP 402 credit exhaustion blocks ALL models under (account, provider). -/
theorem http402_quarantines_all_models
    (st : TwoModelPolicyState) (onModel1 : Bool) (now untilTs : Nat) (h : natBlt now untilTs = true) :
    let st' := applyFailureCooldown st onModel1 ErrorClass.accountCredit402 untilTs
    isBlocked now (effectiveCooldown st'.cdStar st'.cdM1) = true ∧
    isBlocked now (effectiveCooldown st'.cdStar st'.cdM2) = true :=
  let hStar : ∀ (prev : Option Nat) (cdM : Option Nat),
      isBlocked now (effectiveCooldown (effectiveCooldown prev (some untilTs)) cdM) = true :=
    fun prev cdM =>
      match prev with
      | none => effectiveCooldown_blocks_whenever_star_active now untilTs cdM h
      | some p =>
          effectiveCooldown_blocks_whenever_star_active now (natMax p untilTs) cdM
            (natBle_trans h (natBle_right_max p untilTs))
  ⟨hStar st.cdStar st.cdM1, hStar st.cdStar st.cdM2⟩

/-- Theorem 8 (Closes CE-3): Account-wide daily_quota breach quarantines ALL models via '*' across day boundaries. -/
theorem accountDailyQuota_quarantines_all_models
    (st : TwoModelPolicyState) (onModel1 : Bool) (now untilTs : Nat) (h : natBlt now untilTs = true) :
    let st' := applyFailureCooldown st onModel1 ErrorClass.accountDailyQuota untilTs
    isBlocked now (effectiveCooldown st'.cdStar st'.cdM1) = true ∧
    isBlocked now (effectiveCooldown st'.cdStar st'.cdM2) = true :=
  http402_quarantines_all_models st onModel1 now untilTs h

/-- Theorem 9: Local infrastructure errors never mutate '*' or per-model cooldown state. -/
theorem localInfra_preserves_state
    (st : TwoModelPolicyState) (onModel1 : Bool) (untilTs : Nat) :
    applyFailureCooldown st onModel1 ErrorClass.localInfra untilTs = st :=
  rfl

/-- Theorem 10 (Closes CE-4): Fail-closed cap meet respects both memory and DB caps, and DB cap 0 enforces total quarantine. -/
theorem effectiveCap_le_both_and_zero_quarantine (memCap d : Nat) :
    (natBle (effectiveCap memCap (some d)) memCap = true ∧
     natBle (effectiveCap memCap (some d)) d = true) ∧
    effectiveCap memCap (some 0) = 0 :=
  ⟨⟨natMin_ble_left memCap d, natMin_ble_right memCap d⟩, natMin_zero_right memCap⟩

end Konu4HierarchicalQuotaLattice
