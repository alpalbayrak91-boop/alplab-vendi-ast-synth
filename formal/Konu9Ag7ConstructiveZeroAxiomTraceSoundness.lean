-- SPDX-License-Identifier: MIT
/-!
KONU-4-ONCU-ARGE-VITRIN & KONU-9-MIKRO-URUN-KREDI | EYLEM-818-11301350
Modul: formal/Konu9Ag7ConstructiveZeroAxiomTraceSoundness.lean
Kaynak Referans: formal/Konu9Ag7AutoTopupCircuitBreaker.lean (IS-AVEIRA8-C88E80, 18 teorem)
Hedef Derleyici: Lean 4.36.0 (Saf Init, autoImplicit=false, warningAsError=true, 0 aksiyom, 0 ASCII-36)
Birim: 1 USD = 1,000,000 mikro_usd (1 cent = 10,000 mikro_usd)

Bicimsel Kanit Kapsami (20 Teorem — 15 Temel + 3 AG7-D1..D5 + 2 Reclaim/Iz-Tumevarim):
  OP-K4-IAI-AXIOM-VENDI-DEFLATOR ile mevcut AG7 modulundeki @ite, joker match, decide ve
  omega/by_cases yapilari Bool-cond, acik 4-kurucu match ve yapisal Nat mikro-cekirdegine
  indirgenmistir. Tum 20 teorem 'does not depend on any axioms' (propext yok,
  Classical.choice yok, Quot.sound yok, sorryAx yok) ciktisi verir.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Konu9Ag7ConstructiveZeroAxiom

/-- 4-durumlu fail-closed odeme devre kesici durumlari -/
inductive BreakerState where
  | closed
  | openState
  | halfOpen
  | hardLocked
  deriving Repr, DecidableEq

/-- Stripe 2-sinifli odeme reddi -/
inductive DeclineClass where
  | soft
  | hard
  deriving Repr, DecidableEq

/-- Outbox niyet yasam dongusu durumlari -/
inductive IntentStatus where
  | pending
  | dispatched
  | settled
  | failedSoft
  | failedHard
  | cancelled
  deriving Repr, DecidableEq

def isTerminal (st : IntentStatus) : Bool :=
  match st with
  | .pending    => false
  | .dispatched => false
  | .settled    => true
  | .failedSoft => true
  | .failedHard => true
  | .cancelled  => true

/-- Yapici (0-aksiyom) Bool karsilastirma mikro-cekirdegi -/
def natBle : Nat -> Nat -> Bool
  | 0, _         => true
  | _ + 1, 0     => false
  | a + 1, b + 1 => natBle a b

def natBlt (a b : Nat) : Bool := natBle (a + 1) b

def natBeq : Nat -> Nat -> Bool
  | 0, 0         => true
  | a + 1, b + 1 => natBeq a b
  | 0, _ + 1     => false
  | _ + 1, 0     => false

def isHalfOpenBool (b : BreakerState) : Bool :=
  match b with
  | .closed     => false
  | .openState  => false
  | .halfOpen   => true
  | .hardLocked => false

def shouldTripOnSoft (b : BreakerState) (maxSoft newSoft : Nat) : Bool :=
  match isHalfOpenBool b with
  | true  => true
  | false => natBle maxSoft newSoft

/-- Yapici cond-tabanli minimum (propext/Classical.choice kullanmaz) -/
def natMin (a b : Nat) : Nat := cond (natBle a b) a b

/-- Deterministik 2^k ustel carpan -/
def pow2 : Nat -> Nat
  | 0     => 1
  | n + 1 => 2 * pow2 n

/-- Cap-bounded ustel devre kesici bekleme suresi -/
def computeCooldown (base maxCap trips : Nat) : Nat :=
  natMin (base * pow2 (trips - 1)) maxCap

/-- Hesap bazli birlesik AG7 Auto-Topup + Devre Kesici + AG5 Korunum Durumu -/
structure AutoTopupState where
  avail                  : Nat
  threshold              : Nat
  topupAmount            : Nat
  monthlyCap             : Nat
  monthlySettled         : Nat
  inflightCount          : Nat
  inflightAmount         : Nat
  breaker                : BreakerState
  consecSoftFails        : Nat
  maxSoftFails           : Nat
  tripCount              : Nat
  maxTripsBeforeHardLock : Nat
  cooldownUntil          : Nat
  baseCooldown           : Nat
  maxCooldown            : Nat
  spendFrozen            : Bool
  fenceEpoch             : Nat
  ag5SettledExternal     : Nat
  deriving Repr, DecidableEq

/-- Master AG7 Degismezi (CE-T1..CE-T4 + AG7-D1..AG7-D5) -/
def Ag7Inv (s : AutoTopupState) : Prop :=
  s.inflightCount <= 1 ∧
  (s.inflightCount = 0 -> s.inflightAmount = 0) ∧
  (s.inflightCount = 1 -> s.inflightAmount = s.topupAmount) ∧
  s.monthlySettled + s.inflightAmount <= s.monthlyCap ∧
  (s.breaker = .closed -> s.consecSoftFails < s.maxSoftFails) ∧
  (s.breaker = .halfOpen -> s.inflightCount = 1) ∧
  s.monthlySettled = s.ag5SettledExternal ∧
  s.maxSoftFails >= 1 ∧
  s.baseCooldown <= s.maxCooldown

/-- Fail-closed tetikleme kapisi (cond + acik 4-kol match ile 0-aksiyom indirgeme) -/
def canTrigger (s : AutoTopupState) (now : Nat) : Bool :=
  cond s.spendFrozen false
    (cond (natBlt 0 s.inflightCount) false
      (cond (natBle s.threshold s.avail) false
        (cond (natBlt s.monthlyCap (s.monthlySettled + s.topupAmount)) false
          (match s.breaker with
            | .hardLocked => false
            | .halfOpen   => false
            | .openState  => cond (natBlt now s.cooldownUntil) false true
            | .closed     => true))))

/-- Joker kol icermeyen 4-durumlu enqueue gecisi -/
def nextBreakerOnEnqueue (b : BreakerState) : BreakerState :=
  match b with
  | .closed     => .closed
  | .openState  => .halfOpen
  | .halfOpen   => .halfOpen
  | .hardLocked => .hardLocked

/-- Joker kol icermeyen 4-durumlu claim-iptal geri donusu -/
def revertBreakerOnCancel (b : BreakerState) : BreakerState :=
  match b with
  | .closed     => .closed
  | .openState  => .openState
  | .halfOpen   => .openState
  | .hardLocked => .hardLocked

/-- AG7-F2: Esik altinda tekil-inflight outbox kaydi -/
def enqueueTopup (s : AutoTopupState) (now : Nat) : AutoTopupState :=
  cond (canTrigger s now)
    { s with
      inflightCount  := 1,
      inflightAmount := s.topupAmount,
      breaker        := nextBreakerOnEnqueue s.breaker,
      fenceEpoch     := s.fenceEpoch + 1 }
    s

/-- AG7-D1: Claim-time iptalde HALF_OPEN yoklamasini OPEN durumuna geri cevirir -/
def cancelAtClaim (s : AutoTopupState) : AutoTopupState :=
  cond (natBeq s.inflightCount 1)
    { s with
      inflightCount  := 0,
      inflightAmount := 0,
      breaker        := revertBreakerOnCancel s.breaker }
    s

/-- Lease suresi dolan DISPATCHED niyetin fenceEpoch artirilarak geri alinmasi -/
def reclaimStaleDispatch (s : AutoTopupState) : AutoTopupState :=
  cond (natBeq s.inflightCount 1)
    { s with fenceEpoch := s.fenceEpoch + 1 }
    s

/-- AG7-F5a: AG5 webhook SETTLED geri bildirimi -/
def applyWebhookSettled (s : AutoTopupState) : AutoTopupState :=
  cond (natBeq s.inflightCount 1)
    { s with
      avail              := s.avail + s.inflightAmount,
      monthlySettled     := s.monthlySettled + s.inflightAmount,
      ag5SettledExternal := s.ag5SettledExternal + s.inflightAmount,
      inflightCount      := 0,
      inflightAmount     := 0,
      breaker            := .closed,
      consecSoftFails    := 0,
      tripCount          := 0,
      cooldownUntil      := 0 }
    s

/-- AG7-D2: Mukerrer canonical_payment_ref ile 2-to-1 SETTLED cogalma engeli -/
def applyWebhookSettledDedup (s : AutoTopupState) (refAlreadyUsed : Bool) : AutoTopupState :=
  cond refAlreadyUsed s (applyWebhookSettled s)

/-- AG7-F5b: HARD_DECLINE sonucu (0 otomatik tekrar -> HARD_LOCKED) -/
def applyHardDecline (s : AutoTopupState) : AutoTopupState :=
  cond (natBeq s.inflightCount 1)
    { s with
      inflightCount  := 0,
      inflightAmount := 0,
      breaker        := .hardLocked,
      cooldownUntil  := 0 }
    s

/-- AG7-F5c: SOFT_DECLINE sonucu (esik veya HALF_OPEN red -> OPEN / HARD_LOCKED) -/
def applySoftDecline (s : AutoTopupState) (now : Nat) : AutoTopupState :=
  cond (natBeq s.inflightCount 1)
    (cond (shouldTripOnSoft s.breaker s.maxSoftFails (s.consecSoftFails + 1))
      (cond (natBle s.maxTripsBeforeHardLock (s.tripCount + 1))
        { s with
          inflightCount   := 0,
          inflightAmount  := 0,
          breaker         := .hardLocked,
          consecSoftFails := s.consecSoftFails + 1,
          tripCount       := s.tripCount + 1,
          cooldownUntil   := 0 }
        { s with
          inflightCount   := 0,
          inflightAmount  := 0,
          breaker         := .openState,
          consecSoftFails := s.consecSoftFails + 1,
          tripCount       := s.tripCount + 1,
          cooldownUntil   := now + computeCooldown s.baseCooldown s.maxCooldown (s.tripCount + 1) })
      { s with
        inflightCount   := 0,
        inflightAmount  := 0,
        breaker         := .closed,
        consecSoftFails := s.consecSoftFails + 1 })
    s

/-- AG7-D4 & CE-T4: NULL (none) veya stale fence_epoch + terminal-latch korumasi -/
def applyDeclineGuarded
    (s : AutoTopupState)
    (st : IntentStatus)
    (expectedFence : Option Nat)
    (cls : DeclineClass)
    (now : Nat) : AutoTopupState :=
  cond (isTerminal st) s
    (match expectedFence with
      | none   => s
      | some f =>
        cond (natBlt f s.fenceEpoch) s
          (match cls with
            | .hard => applyHardDecline s
            | .soft => applySoftDecline s now))

/-- AG7-D5 & AG7-F6: On-session 3DS/SCA kart guncellemesi (yalniz inflightCount = 0 iken) -/
def resetHardLockAfterSca (s : AutoTopupState) : AutoTopupState :=
  cond (natBeq s.inflightCount 0)
    { s with
      breaker         := .closed,
      consecSoftFails := 0,
      tripCount       := 0,
      cooldownUntil   := 0 }
    s

/-- Cok-adimli olay izi tumevarimi icin kapali AG7 olay alfabesi -/
inductive Ag7Event where
  | enqueue (now : Nat)
  | cancelClaim
  | reclaimLease
  | webhookSettled (refAlreadyUsed : Bool)
  | declineGuarded (st : IntentStatus) (expectedFence : Option Nat) (cls : DeclineClass) (now : Nat)
  | scaReset
  | spendAvail (delta : Nat)
  deriving Repr, DecidableEq

def stepAg7Event (s : AutoTopupState) (ev : Ag7Event) : AutoTopupState :=
  match ev with
  | .enqueue now => enqueueTopup s now
  | .cancelClaim => cancelAtClaim s
  | .reclaimLease => reclaimStaleDispatch s
  | .webhookSettled dup => applyWebhookSettledDedup s dup
  | .declineGuarded st ef cls now => applyDeclineGuarded s st ef cls now
  | .scaReset => resetHardLockAfterSca s
  | .spendAvail delta => { s with avail := s.avail - delta }

def runAg7Trace : AutoTopupState -> List Ag7Event -> AutoTopupState
  | s, []      => s
  | s, e :: es => runAg7Trace (stepAg7Event s e) es

/-! ### Yapici Nat Mikro-Cekirdek Yardimcilari (0 propext, 0 Classical.choice, 0 Quot.sound) -/

private def natPred : Nat -> Nat
  | 0     => 0
  | k + 1 => k

private theorem zero_le_k : (n : Nat) -> 0 <= n
  | 0     => Nat.le.refl
  | k + 1 => Nat.le.step (zero_le_k k)

private theorem succ_le_succ_k {a b : Nat} (h : a <= b) : a + 1 <= b + 1 :=
  match h with
  | .refl    => .refl
  | .step h' => .step (succ_le_succ_k h')

private theorem le_trans_k {a b c : Nat} (h1 : a <= b) (h2 : b <= c) : a <= c :=
  match h2 with
  | .refl    => h1
  | .step h' => .step (le_trans_k h1 h')

private theorem natPred_le_self : (y : Nat) -> natPred y <= y
  | 0     => .refl
  | _ + 1 => .step .refl

private theorem pred_mono_k {x : Nat} : {y : Nat} -> x <= y -> natPred x <= natPred y
  | _, .refl        => .refl
  | m + 1, .step h' => le_trans_k (pred_mono_k h') (natPred_le_self m)

private theorem pred_le_pred_k {a b : Nat} (h : a + 1 <= b + 1) : a <= b :=
  pred_mono_k h

private theorem not_succ_le_zero_k {a : Nat} (h : a + 1 <= 0) : False :=
  nomatch h

private theorem ble_true_imp_le : (a b : Nat) -> natBle a b = true -> a <= b
  | 0, b, _         => zero_le_k b
  | _ + 1, 0, h     => Bool.noConfusion h
  | a + 1, b + 1, h => succ_le_succ_k (ble_true_imp_le a b h)

private theorem le_imp_ble_true : (a b : Nat) -> a <= b -> natBle a b = true
  | 0, _, _         => rfl
  | _ + 1, 0, h     => False.elim (not_succ_le_zero_k h)
  | a + 1, b + 1, h => le_imp_ble_true a b (pred_le_pred_k h)

private theorem ble_false_imp_gt : (a b : Nat) -> natBle a b = false -> b + 1 <= a
  | 0, _, h         => Bool.noConfusion h
  | a + 1, 0, _     => succ_le_succ_k (zero_le_k a)
  | a + 1, b + 1, h => succ_le_succ_k (ble_false_imp_gt a b h)

private theorem beq_true_imp_eq : (a b : Nat) -> natBeq a b = true -> a = b
  | 0, 0, _         => rfl
  | a + 1, b + 1, h => congrArg Nat.succ (beq_true_imp_eq a b h)
  | 0, _ + 1, h     => Bool.noConfusion h
  | _ + 1, 0, h     => Bool.noConfusion h

private theorem zero_ne_one_k (h : (0 : Nat) = 1) : False := Nat.noConfusion h
private theorem one_ne_zero_k (h : (1 : Nat) = 0) : False := Nat.noConfusion h

private theorem le_add_right_local (a : Nat) : (b : Nat) -> a <= a + b
  | 0     => Nat.le.refl
  | k + 1 => Nat.le.step (le_add_right_local a k)

/-! ### 20 Ana Teorem (Tamami 0-Aksiyom Yapici Kanitlar) -/

theorem initial_ag7Inv
    (avail thresh topup cap maxSoft maxTrips baseCool maxCool : Nat)
    (hSoft : maxSoft >= 1)
    (hCool : baseCool <= maxCool) :
    Ag7Inv {
      avail := avail, threshold := thresh, topupAmount := topup,
      monthlyCap := cap, monthlySettled := 0, inflightCount := 0, inflightAmount := 0,
      breaker := .closed, consecSoftFails := 0, maxSoftFails := maxSoft,
      tripCount := 0, maxTripsBeforeHardLock := maxTrips, cooldownUntil := 0,
      baseCooldown := baseCool, maxCooldown := maxCool, spendFrozen := false,
      fenceEpoch := 0, ag5SettledExternal := 0
    } :=
  ⟨zero_le_k 1,
   fun _ => rfl,
   fun h01 => False.elim (zero_ne_one_k h01),
   zero_le_k cap,
   fun _ => hSoft,
   fun hBr => BreakerState.noConfusion hBr,
   rfl,
   hSoft,
   hCool⟩

theorem canTrigger_blocks_when_inflight (s : AutoTopupState) (now : Nat)
    (hInf : s.inflightCount > 0) : canTrigger s now = false := by
  unfold canTrigger
  have hBlt : natBlt 0 s.inflightCount = true := le_imp_ble_true 1 s.inflightCount hInf
  cases s.spendFrozen with
  | true  => rfl
  | false =>
    dsimp [cond]
    rw [hBlt]

theorem canTrigger_blocks_when_frozen (s : AutoTopupState) (now : Nat)
    (hFrz : s.spendFrozen = true) : canTrigger s now = false := by
  unfold canTrigger
  rw [hFrz]
  rfl

theorem canTrigger_blocks_when_hardLocked (s : AutoTopupState) (now : Nat)
    (hLock : s.breaker = .hardLocked) : canTrigger s now = false := by
  unfold canTrigger
  rw [hLock]
  cases s.spendFrozen with
  | true => rfl
  | false =>
    cases natBlt 0 s.inflightCount with
    | true => rfl
    | false =>
      cases natBle s.threshold s.avail with
      | true => rfl
      | false =>
        cases natBlt s.monthlyCap (s.monthlySettled + s.topupAmount) with
        | true => rfl
        | false => rfl

theorem canTrigger_blocks_when_open_before_cooldown (s : AutoTopupState) (now : Nat)
    (hOpen : s.breaker = .openState) (hCool : now < s.cooldownUntil) :
    canTrigger s now = false := by
  unfold canTrigger
  have hCoolB : natBlt now s.cooldownUntil = true := le_imp_ble_true (now + 1) s.cooldownUntil hCool
  rw [hOpen, hCoolB]
  cases s.spendFrozen with
  | true => rfl
  | false =>
    cases natBlt 0 s.inflightCount with
    | true => rfl
    | false =>
      cases natBle s.threshold s.avail with
      | true => rfl
      | false =>
        cases natBlt s.monthlyCap (s.monthlySettled + s.topupAmount) with
        | true => rfl
        | false => rfl

theorem canTrigger_blocks_when_monthlyCap_exceeded (s : AutoTopupState) (now : Nat)
    (hCap : s.monthlySettled + s.topupAmount > s.monthlyCap) :
    canTrigger s now = false := by
  unfold canTrigger
  have hCapB : natBlt s.monthlyCap (s.monthlySettled + s.topupAmount) = true :=
    le_imp_ble_true (s.monthlyCap + 1) (s.monthlySettled + s.topupAmount) hCap
  rw [hCapB]
  cases s.spendFrozen with
  | true => rfl
  | false =>
    cases natBlt 0 s.inflightCount with
    | true => rfl
    | false =>
      cases natBle s.threshold s.avail with
      | true => rfl
      | false => rfl

private theorem canTrigger_true_imp_cap_ok (s : AutoTopupState) (now : Nat)
    (hTrig : canTrigger s now = true) :
    s.monthlySettled + s.topupAmount <= s.monthlyCap := by
  cases hCapB : natBlt s.monthlyCap (s.monthlySettled + s.topupAmount) with
  | false =>
    have h1 : (s.monthlySettled + s.topupAmount) + 1 <= s.monthlyCap + 1 :=
      ble_false_imp_gt (s.monthlyCap + 1) (s.monthlySettled + s.topupAmount) hCapB
    exact pred_le_pred_k h1
  | true =>
    have hFalse : canTrigger s now = false := by
      unfold canTrigger
      rw [hCapB]
      cases s.spendFrozen with
      | true => rfl
      | false =>
        cases natBlt 0 s.inflightCount with
        | true => rfl
        | false =>
          cases natBle s.threshold s.avail with
          | true => rfl
          | false => rfl
    exact Bool.noConfusion (Eq.trans (Eq.symm hFalse) hTrig)

theorem enqueueTopup_preserves_ag7Inv (s : AutoTopupState) (now : Nat)
    (hInv : Ag7Inv s) : Ag7Inv (enqueueTopup s now) := by
  match hInv with
  | ⟨hInf1, hInf0, hInfAmt, hCap, hClosed, hHalf, hExt, hMaxSoft, hCool⟩ =>
    unfold enqueueTopup
    cases hTrig : canTrigger s now with
    | false =>
      exact ⟨hInf1, hInf0, hInfAmt, hCap, hClosed, hHalf, hExt, hMaxSoft, hCool⟩
    | true =>
      have hCapOk : s.monthlySettled + s.topupAmount <= s.monthlyCap :=
        canTrigger_true_imp_cap_ok s now hTrig
      cases hBr : s.breaker with
      | closed =>
        exact ⟨Nat.le.refl,
               fun h10 => False.elim (one_ne_zero_k h10),
               fun _ => rfl,
               hCapOk,
               fun _ => hClosed hBr,
               fun hH => BreakerState.noConfusion hH,
               hExt, hMaxSoft, hCool⟩
      | openState =>
        exact ⟨Nat.le.refl,
               fun h10 => False.elim (one_ne_zero_k h10),
               fun _ => rfl,
               hCapOk,
               fun hC => BreakerState.noConfusion hC,
               fun _ => rfl,
               hExt, hMaxSoft, hCool⟩
      | halfOpen =>
        exact ⟨Nat.le.refl,
               fun h10 => False.elim (one_ne_zero_k h10),
               fun _ => rfl,
               hCapOk,
               fun hC => BreakerState.noConfusion hC,
               fun _ => rfl,
               hExt, hMaxSoft, hCool⟩
      | hardLocked =>
        exact ⟨Nat.le.refl,
               fun h10 => False.elim (one_ne_zero_k h10),
               fun _ => rfl,
               hCapOk,
               fun hC => BreakerState.noConfusion hC,
               fun _ => rfl,
               hExt, hMaxSoft, hCool⟩

theorem enqueueTopup_idempotent_under_herd (s : AutoTopupState) (now : Nat) :
    enqueueTopup (enqueueTopup s now) now = enqueueTopup s now := by
  unfold enqueueTopup
  cases hTrig : canTrigger s now with
  | false =>
    dsimp [cond]
    rw [hTrig]
  | true =>
    dsimp [cond]
    let s1 : AutoTopupState := {
      s with
      inflightCount  := 1,
      inflightAmount := s.topupAmount,
      breaker        := nextBreakerOnEnqueue s.breaker,
      fenceEpoch     := s.fenceEpoch + 1
    }
    have hBlock : canTrigger s1 now = false :=
      canTrigger_blocks_when_inflight s1 now Nat.le.refl
    change cond (canTrigger s1 now) _ s1 = s1
    rw [hBlock]
    rfl

theorem cancelAtClaim_preserves_ag7Inv (s : AutoTopupState)
    (hInv : Ag7Inv s) :
    Ag7Inv (cancelAtClaim s) ∧ (cancelAtClaim s).breaker ≠ .halfOpen := by
  match hInv with
  | ⟨hInf1, hInf0, hInfAmt, hCap, hClosed, hHalf, hExt, hMaxSoft, hCool⟩ =>
    unfold cancelAtClaim
    cases hEqB : natBeq s.inflightCount 1 with
    | false =>
      have hNe1 : s.inflightCount = 1 -> False := fun h1 => by
        have hTrue : natBeq s.inflightCount 1 = true := by rw [h1]; rfl
        exact Bool.noConfusion (Eq.trans (Eq.symm hEqB) hTrue)
      have hNotHalf : s.breaker ≠ .halfOpen := fun hH => hNe1 (hHalf hH)
      exact ⟨⟨hInf1, hInf0, hInfAmt, hCap, hClosed, hHalf, hExt, hMaxSoft, hCool⟩, hNotHalf⟩
    | true =>
      have hCap0 : s.monthlySettled + 0 <= s.monthlyCap :=
        le_trans_k (le_add_right_local s.monthlySettled s.inflightAmount) hCap
      cases hBr : s.breaker with
      | closed =>
        exact ⟨⟨zero_le_k 1, fun _ => rfl, fun h01 => False.elim (zero_ne_one_k h01),
                hCap0, fun _ => hClosed hBr, fun hH => BreakerState.noConfusion hH,
                hExt, hMaxSoft, hCool⟩,
               fun hH => BreakerState.noConfusion hH⟩
      | openState =>
        exact ⟨⟨zero_le_k 1, fun _ => rfl, fun h01 => False.elim (zero_ne_one_k h01),
                hCap0, fun hC => BreakerState.noConfusion hC, fun hH => BreakerState.noConfusion hH,
                hExt, hMaxSoft, hCool⟩,
               fun hH => BreakerState.noConfusion hH⟩
      | halfOpen =>
        exact ⟨⟨zero_le_k 1, fun _ => rfl, fun h01 => False.elim (zero_ne_one_k h01),
                hCap0, fun hC => BreakerState.noConfusion hC, fun hH => BreakerState.noConfusion hH,
                hExt, hMaxSoft, hCool⟩,
               fun hH => BreakerState.noConfusion hH⟩
      | hardLocked =>
        exact ⟨⟨zero_le_k 1, fun _ => rfl, fun h01 => False.elim (zero_ne_one_k h01),
                hCap0, fun hC => BreakerState.noConfusion hC, fun hH => BreakerState.noConfusion hH,
                hExt, hMaxSoft, hCool⟩,
               fun hH => BreakerState.noConfusion hH⟩

theorem applyWebhookSettled_preserves_ag7Inv (s : AutoTopupState)
    (hInv : Ag7Inv s) :
    Ag7Inv (applyWebhookSettled s) ∧
    (s.inflightCount = 1 -> (applyWebhookSettled s).breaker = .closed) := by
  match hInv with
  | ⟨hInf1, hInf0, hInfAmt, hCap, hClosed, hHalf, hExt, hMaxSoft, hCool⟩ =>
    unfold applyWebhookSettled
    cases hEqB : natBeq s.inflightCount 1 with
    | false =>
      exact ⟨⟨hInf1, hInf0, hInfAmt, hCap, hClosed, hHalf, hExt, hMaxSoft, hCool⟩,
             fun h1 => by
               have hTrue : natBeq s.inflightCount 1 = true := by rw [h1]; rfl
               exact False.elim (Bool.noConfusion (Eq.trans (Eq.symm hEqB) hTrue))⟩
    | true =>
      have hExt' : s.monthlySettled + s.inflightAmount = s.ag5SettledExternal + s.inflightAmount :=
        congrArg (fun x => x + s.inflightAmount) hExt
      exact ⟨⟨zero_le_k 1,
              fun _ => rfl,
              fun h01 => False.elim (zero_ne_one_k h01),
              hCap,
              fun _ => hMaxSoft,
              fun hH => BreakerState.noConfusion hH,
              hExt', hMaxSoft, hCool⟩,
             fun _ => rfl⟩

theorem applyWebhookSettledDedup_blocks_duplicate_ref (s : AutoTopupState) :
    applyWebhookSettledDedup s true = s :=
  rfl

private theorem applyHardDecline_preserves_ag7Inv_any (s : AutoTopupState)
    (hInv : Ag7Inv s) : Ag7Inv (applyHardDecline s) := by
  match hInv with
  | ⟨hInf1, hInf0, hInfAmt, hCap, hClosed, hHalf, hExt, hMaxSoft, hCool⟩ =>
    unfold applyHardDecline
    cases hEqB : natBeq s.inflightCount 1 with
    | false =>
      exact ⟨hInf1, hInf0, hInfAmt, hCap, hClosed, hHalf, hExt, hMaxSoft, hCool⟩
    | true =>
      have hCap0 : s.monthlySettled + 0 <= s.monthlyCap :=
        le_trans_k (le_add_right_local s.monthlySettled s.inflightAmount) hCap
      exact ⟨zero_le_k 1,
             fun _ => rfl,
             fun h01 => False.elim (zero_ne_one_k h01),
             hCap0,
             fun hC => BreakerState.noConfusion hC,
             fun hH => BreakerState.noConfusion hH,
             hExt, hMaxSoft, hCool⟩

theorem applyHardDecline_forces_hardLocked (s : AutoTopupState)
    (hInv : Ag7Inv s) (hInf : s.inflightCount = 1) :
    Ag7Inv (applyHardDecline s) ∧ (applyHardDecline s).breaker = .hardLocked := by
  have hPres : Ag7Inv (applyHardDecline s) := applyHardDecline_preserves_ag7Inv_any s hInv
  have hBeq1 : natBeq s.inflightCount 1 = true := by rw [hInf]; rfl
  have hBr : (applyHardDecline s).breaker = .hardLocked := by
    unfold applyHardDecline
    rw [hBeq1]
    rfl
  exact ⟨hPres, hBr⟩

theorem applySoftDecline_preserves_ag7Inv (s : AutoTopupState) (now : Nat)
    (hInv : Ag7Inv s) : Ag7Inv (applySoftDecline s now) := by
  match hInv with
  | ⟨hInf1, hInf0, hInfAmt, hCap, hClosed, hHalf, hExt, hMaxSoft, hCool⟩ =>
    unfold applySoftDecline
    cases hEqB : natBeq s.inflightCount 1 with
    | false =>
      exact ⟨hInf1, hInf0, hInfAmt, hCap, hClosed, hHalf, hExt, hMaxSoft, hCool⟩
    | true =>
      dsimp [cond]
      have hCap0 : s.monthlySettled + 0 <= s.monthlyCap :=
        le_trans_k (le_add_right_local s.monthlySettled s.inflightAmount) hCap
      cases hTrip : shouldTripOnSoft s.breaker s.maxSoftFails (s.consecSoftFails + 1) with
      | true =>
        dsimp [cond]
        cases natBle s.maxTripsBeforeHardLock (s.tripCount + 1) with
        | true =>
          exact ⟨zero_le_k 1,
                 fun _ => rfl,
                 fun h01 => False.elim (zero_ne_one_k h01),
                 hCap0,
                 fun hC => BreakerState.noConfusion hC,
                 fun hH => BreakerState.noConfusion hH,
                 hExt, hMaxSoft, hCool⟩
        | false =>
          exact ⟨zero_le_k 1,
                 fun _ => rfl,
                 fun h01 => False.elim (zero_ne_one_k h01),
                 hCap0,
                 fun hC => BreakerState.noConfusion hC,
                 fun hH => BreakerState.noConfusion hH,
                 hExt, hMaxSoft, hCool⟩
      | false =>
        dsimp [cond]
        have hBleFalse : natBle s.maxSoftFails (s.consecSoftFails + 1) = false := by
          unfold shouldTripOnSoft at hTrip
          cases hH : isHalfOpenBool s.breaker with
          | true =>
            rw [hH] at hTrip
            exact Bool.noConfusion hTrip
          | false =>
            rw [hH] at hTrip
            exact hTrip
        have hLtMax : s.consecSoftFails + 1 < s.maxSoftFails :=
          ble_false_imp_gt s.maxSoftFails (s.consecSoftFails + 1) hBleFalse
        exact ⟨zero_le_k 1,
               fun _ => rfl,
               fun h01 => False.elim (zero_ne_one_k h01),
               hCap0,
               fun _ => hLtMax,
               fun hH => BreakerState.noConfusion hH,
               hExt, hMaxSoft, hCool⟩

theorem halfOpen_softDecline_never_closes (s : AutoTopupState) (now : Nat)
    (hInf : s.inflightCount = 1) (hHalf : s.breaker = .halfOpen) :
    (applySoftDecline s now).breaker ≠ .closed := by
  unfold applySoftDecline
  rw [hInf, hHalf]
  dsimp [natBeq, shouldTripOnSoft, isHalfOpenBool, cond]
  cases natBle s.maxTripsBeforeHardLock (s.tripCount + 1) with
  | true  => intro hC; exact BreakerState.noConfusion hC
  | false => intro hC; exact BreakerState.noConfusion hC

theorem stale_or_null_fence_or_terminal_latch_noop
    (s : AutoTopupState) (st : IntentStatus) (expectedFence : Option Nat)
    (cls : DeclineClass) (now : Nat)
    (hGuard : isTerminal st = true ∨ expectedFence = none ∨ (∃ f, expectedFence = some f ∧ f < s.fenceEpoch)) :
    applyDeclineGuarded s st expectedFence cls now = s := by
  unfold applyDeclineGuarded
  match hGuard with
  | .inl hTerm =>
    rw [hTerm]
    rfl
  | .inr (.inl hNone) =>
    rw [hNone]
    cases isTerminal st with
    | true  => rfl
    | false => rfl
  | .inr (.inr ⟨f, hSome, hLt⟩) =>
    have hBlt : natBlt f s.fenceEpoch = true := le_imp_ble_true (f + 1) s.fenceEpoch hLt
    rw [hSome]
    cases isTerminal st with
    | true  => rfl
    | false =>
      dsimp [cond]
      rw [hBlt]

theorem computeCooldown_le_max (base maxCap trips : Nat) :
    computeCooldown base maxCap trips <= maxCap := by
  unfold computeCooldown natMin
  cases hBle : natBle (base * pow2 (trips - 1)) maxCap with
  | true  => exact ble_true_imp_le (base * pow2 (trips - 1)) maxCap hBle
  | false => exact Nat.le.refl

theorem resetHardLockAfterSca_preserves_ag7Inv (s : AutoTopupState)
    (hInv : Ag7Inv s) :
    Ag7Inv (resetHardLockAfterSca s) ∧
    (s.inflightCount = 0 -> (resetHardLockAfterSca s).breaker = .closed) := by
  match hInv with
  | ⟨hInf1, hInf0, hInfAmt, hCap, hClosed, hHalf, hExt, hMaxSoft, hCool⟩ =>
    unfold resetHardLockAfterSca
    cases hZeroB : natBeq s.inflightCount 0 with
    | false =>
      exact ⟨⟨hInf1, hInf0, hInfAmt, hCap, hClosed, hHalf, hExt, hMaxSoft, hCool⟩,
             fun h0 => by
               have hTrue : natBeq s.inflightCount 0 = true := by rw [h0]; rfl
               exact False.elim (Bool.noConfusion (Eq.trans (Eq.symm hZeroB) hTrue))⟩
    | true =>
      have hZero : s.inflightCount = 0 := beq_true_imp_eq s.inflightCount 0 hZeroB
      exact ⟨⟨hInf1,
              hInf0,
              fun h1 => False.elim (zero_ne_one_k (Eq.trans (Eq.symm hZero) h1)),
              hCap,
              fun _ => hMaxSoft,
              fun hH => BreakerState.noConfusion hH,
              hExt, hMaxSoft, hCool⟩,
             fun _ => rfl⟩

theorem resetHardLockAfterSca_blocked_when_inflight (s : AutoTopupState)
    (hInf : s.inflightCount > 0) : resetHardLockAfterSca s = s := by
  unfold resetHardLockAfterSca
  have hBeqFalse : natBeq s.inflightCount 0 = false := by
    cases hC : s.inflightCount with
    | zero =>
      have hBad : 1 <= 0 := by rw [hC] at hInf; exact hInf
      exact False.elim (not_succ_le_zero_k hBad)
    | succ _ => rfl
  rw [hBeqFalse]
  rfl

theorem reclaimStaleDispatch_preserves_ag7Inv_and_invalidates_old_fence
    (s : AutoTopupState) (st : IntentStatus) (cls : DeclineClass) (now : Nat)
    (hInv : Ag7Inv s) (hInf : s.inflightCount = 1) :
    Ag7Inv (reclaimStaleDispatch s) ∧
    applyDeclineGuarded (reclaimStaleDispatch s) st (some s.fenceEpoch) cls now = reclaimStaleDispatch s := by
  match hInv with
  | ⟨hInf1, hInf0, hInfAmt, hCap, hClosed, hHalf, hExt, hMaxSoft, hCool⟩ =>
    have hBeq1 : natBeq s.inflightCount 1 = true := by rw [hInf]; rfl
    have hRecEq : reclaimStaleDispatch s = { s with fenceEpoch := s.fenceEpoch + 1 } := by
      unfold reclaimStaleDispatch
      rw [hBeq1]
      rfl
    have hPres : Ag7Inv (reclaimStaleDispatch s) := by
      rw [hRecEq]
      exact ⟨hInf1, hInf0, hInfAmt, hCap, hClosed, hHalf, hExt, hMaxSoft, hCool⟩
    have hStaleNoop :
        applyDeclineGuarded (reclaimStaleDispatch s) st (some s.fenceEpoch) cls now = reclaimStaleDispatch s := by
      apply stale_or_null_fence_or_terminal_latch_noop
      exact Or.inr (Or.inr ⟨s.fenceEpoch, rfl, by rw [hRecEq]; exact Nat.le.refl⟩)
    exact ⟨hPres, hStaleNoop⟩

private theorem applyDeclineGuarded_preserves_ag7Inv
    (s : AutoTopupState) (st : IntentStatus) (ef : Option Nat) (cls : DeclineClass) (now : Nat)
    (hInv : Ag7Inv s) : Ag7Inv (applyDeclineGuarded s st ef cls now) := by
  unfold applyDeclineGuarded
  cases isTerminal st with
  | true => exact hInv
  | false =>
    dsimp [cond]
    cases ef with
    | none => exact hInv
    | some f =>
      dsimp
      cases natBlt f s.fenceEpoch with
      | true => exact hInv
      | false =>
        dsimp [cond]
        cases cls with
        | hard => exact applyHardDecline_preserves_ag7Inv_any s hInv
        | soft => exact applySoftDecline_preserves_ag7Inv s now hInv

private theorem stepAg7Event_preserves_ag7Inv
    (s : AutoTopupState) (ev : Ag7Event) (hInv : Ag7Inv s) :
    Ag7Inv (stepAg7Event s ev) := by
  cases ev with
  | enqueue now => exact enqueueTopup_preserves_ag7Inv s now hInv
  | cancelClaim => exact (cancelAtClaim_preserves_ag7Inv s hInv).1
  | reclaimLease =>
    match hInv with
    | ⟨hInf1, hInf0, hInfAmt, hCap, hClosed, hHalf, hExt, hMaxSoft, hCool⟩ =>
      unfold stepAg7Event reclaimStaleDispatch
      cases natBeq s.inflightCount 1 with
      | false => exact ⟨hInf1, hInf0, hInfAmt, hCap, hClosed, hHalf, hExt, hMaxSoft, hCool⟩
      | true  => exact ⟨hInf1, hInf0, hInfAmt, hCap, hClosed, hHalf, hExt, hMaxSoft, hCool⟩
  | webhookSettled dup =>
    unfold stepAg7Event applyWebhookSettledDedup
    cases dup with
    | true  => exact hInv
    | false => exact (applyWebhookSettled_preserves_ag7Inv s hInv).1
  | declineGuarded st ef cls now =>
    exact applyDeclineGuarded_preserves_ag7Inv s st ef cls now hInv
  | scaReset =>
    exact (resetHardLockAfterSca_preserves_ag7Inv s hInv).1
  | spendAvail _ =>
    match hInv with
    | ⟨hInf1, hInf0, hInfAmt, hCap, hClosed, hHalf, hExt, hMaxSoft, hCool⟩ =>
      exact ⟨hInf1, hInf0, hInfAmt, hCap, hClosed, hHalf, hExt, hMaxSoft, hCool⟩

theorem runAg7Trace_preserves_ag7Inv
    (s : AutoTopupState) (trace : List Ag7Event) (hInv : Ag7Inv s) :
    Ag7Inv (runAg7Trace s trace) := by
  match trace with
  | []      => exact hInv
  | e :: es => exact runAg7Trace_preserves_ag7Inv (stepAg7Event s e) es (stepAg7Event_preserves_ag7Inv s e hInv)

#print axioms initial_ag7Inv
#print axioms canTrigger_blocks_when_inflight
#print axioms canTrigger_blocks_when_frozen
#print axioms canTrigger_blocks_when_hardLocked
#print axioms canTrigger_blocks_when_open_before_cooldown
#print axioms canTrigger_blocks_when_monthlyCap_exceeded
#print axioms enqueueTopup_preserves_ag7Inv
#print axioms enqueueTopup_idempotent_under_herd
#print axioms cancelAtClaim_preserves_ag7Inv
#print axioms applyWebhookSettled_preserves_ag7Inv
#print axioms applyWebhookSettledDedup_blocks_duplicate_ref
#print axioms applyHardDecline_forces_hardLocked
#print axioms applySoftDecline_preserves_ag7Inv
#print axioms halfOpen_softDecline_never_closes
#print axioms stale_or_null_fence_or_terminal_latch_noop
#print axioms computeCooldown_le_max
#print axioms resetHardLockAfterSca_preserves_ag7Inv
#print axioms resetHardLockAfterSca_blocked_when_inflight
#print axioms reclaimStaleDispatch_preserves_ag7Inv_and_invalidates_old_fence
#print axioms runAg7Trace_preserves_ag7Inv

end Konu9Ag7ConstructiveZeroAxiom
