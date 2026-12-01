-- SPDX-License-Identifier: MIT
/-!
KONU-4-ONCU-ARGE-VITRIN | EYLEM-818-11301350
Modul: formal/Konu4LeanIaIAxiomVendiDeflatorSoundness.lean
Operator: OP-K4-IAI-AXIOM-VENDI-DEFLATOR
Hedef Derleyici: Lean 4.36.0 (Saf Init, autoImplicit=false, warningAsError=true, 0 aksiyom, 0 ASCII-36)

Kapsam (12 Yapici Sifir-Aksiyom Teoremi):
  Incumbent-as-Ingredient (IaI) yapici AST indirgeme operatorunun (Prop @ite -> Bool cond,
  joker match -> tam 4-kurucu esleme, omega/by_cases -> yapisal Nat mikro-cekirdek) ve
  fail-closed sorryAx/aksiyom kalite olceginin (4x olcekli tam sayi aritmetigiyle)
  bicimsel dogrulugu. Tum 12 teorem 'does not depend on any axioms' uretir.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Konu4LeanIaIAxiomDeflator

/-- Lean 4 #print axioms ciktisindaki 4 standart aksiyom bayragi -/
structure AxiomFootprint where
  hasSorry   : Bool
  hasPropext : Bool
  hasChoice  : Bool
  hasQuot    : Bool
  deriving Repr, DecidableEq

/-- 4-durumlu devre kesici kuruculari -/
inductive BreakerMode where
  | closed
  | openState
  | halfOpen
  | hardLocked
  deriving Repr, DecidableEq

def boolPenalty (b : Bool) : Nat := cond b 1 0

/-- 4x olcekli yapici kalite puani: sorryAx varsa 0, aksi halde 4 - |aksiyomlar| -/
def scaledQuality4 (fp : AxiomFootprint) : Nat :=
  cond fp.hasSorry 0
    (4 - (boolPenalty fp.hasPropext + boolPenalty fp.hasChoice + boolPenalty fp.hasQuot))

def isZeroAxiom (fp : AxiomFootprint) : Bool :=
  match fp.hasSorry, fp.hasPropext, fp.hasChoice, fp.hasQuot with
  | false, false, false, false => true
  | true,  _,     _,     _     => false
  | false, true,  _,     _     => false
  | false, false, true,  _     => false
  | false, false, false, true  => false

def allSorryFree : List AxiomFootprint -> Bool
  | []      => true
  | x :: xs => cond x.hasSorry false (allSorryFree xs)

def allZeroAxiom : List AxiomFootprint -> Bool
  | []      => true
  | x :: xs => cond (isZeroAxiom x) (allZeroAxiom xs) false

def sumScaledQuality4 : List AxiomFootprint -> Nat
  | []      => 0
  | x :: xs => scaledQuality4 x + sumScaledQuality4 xs

def natBleK4 : Nat -> Nat -> Bool
  | 0, _         => true
  | _ + 1, 0     => false
  | a + 1, b + 1 => natBleK4 a b

def natBeqK4 : Nat -> Nat -> Bool
  | 0, 0         => true
  | a + 1, b + 1 => natBeqK4 a b
  | 0, _ + 1     => false
  | _ + 1, 0     => false

/-- IaI birlesik kabul kapisi: strictHeader=true, mismatches=0 ve tum teoremler sorryAx-siz -/
def iaiParityGate (strictHeader : Bool) (mismatches : Nat) (xs : List AxiomFootprint) : Bool :=
  cond strictHeader
    (cond (natBeqK4 mismatches 0) (allSorryFree xs) false)
    false

def isOpenMode (b : BreakerMode) : Bool :=
  match b with
  | .closed     => false
  | .openState  => true
  | .halfOpen   => false
  | .hardLocked => false

def isHalfOpenMode (b : BreakerMode) : Bool :=
  match b with
  | .closed     => false
  | .openState  => false
  | .halfOpen   => true
  | .hardLocked => false

/-- Bool-kapili referans gecisi ve 4-kurucu acik esleme gecisi -/
def gatedEnqueueSpec (b : BreakerMode) : BreakerMode :=
  cond (isOpenMode b) .halfOpen b

def constructiveEnqueue (b : BreakerMode) : BreakerMode :=
  match b with
  | .closed     => .closed
  | .openState  => .halfOpen
  | .halfOpen   => .halfOpen
  | .hardLocked => .hardLocked

def gatedCancelSpec (b : BreakerMode) : BreakerMode :=
  cond (isHalfOpenMode b) .openState b

def constructiveCancel (b : BreakerMode) : BreakerMode :=
  match b with
  | .closed     => .closed
  | .openState  => .openState
  | .halfOpen   => .openState
  | .hardLocked => .hardLocked

def boolImpLe (a b : Bool) : Prop :=
  (a = true -> b = true)

def footprintSubset (f1 f2 : AxiomFootprint) : Prop :=
  boolImpLe f1.hasSorry f2.hasSorry ∧
  boolImpLe f1.hasPropext f2.hasPropext ∧
  boolImpLe f1.hasChoice f2.hasChoice ∧
  boolImpLe f1.hasQuot f2.hasQuot

/-! ### Yapici Nat Yardimcilari -/

private def natPredK4 : Nat -> Nat
  | 0     => 0
  | k + 1 => k

private theorem zero_le_k4 : (n : Nat) -> 0 <= n
  | 0     => .refl
  | k + 1 => .step (zero_le_k4 k)

private theorem succ_le_succ_k4 {a b : Nat} (h : a <= b) : a + 1 <= b + 1 :=
  match h with
  | .refl    => .refl
  | .step h' => .step (succ_le_succ_k4 h')

private theorem le_trans_k4 {a b c : Nat} (h1 : a <= b) (h2 : b <= c) : a <= c :=
  match h2 with
  | .refl    => h1
  | .step h' => .step (le_trans_k4 h1 h')

private theorem natPred_le_self_k4 : (y : Nat) -> natPredK4 y <= y
  | 0     => .refl
  | _ + 1 => .step .refl

private theorem pred_mono_k4 {x : Nat} : {y : Nat} -> x <= y -> natPredK4 x <= natPredK4 y
  | _, .refl        => .refl
  | m + 1, .step h' => le_trans_k4 (pred_mono_k4 h') (natPred_le_self_k4 m)

private theorem not_succ_le_zero_k4 {a : Nat} (h : a + 1 <= 0) : False :=
  nomatch h

private theorem ble_true_imp_le_k4 : (a b : Nat) -> natBleK4 a b = true -> a <= b
  | 0, b, _         => zero_le_k4 b
  | _ + 1, 0, h     => Bool.noConfusion h
  | a + 1, b + 1, h => succ_le_succ_k4 (ble_true_imp_le_k4 a b h)

private theorem le_imp_ble_true_k4 : (a b : Nat) -> a <= b -> natBleK4 a b = true
  | 0, _, _         => rfl
  | _ + 1, 0, h     => False.elim (not_succ_le_zero_k4 h)
  | a + 1, b + 1, h => le_imp_ble_true_k4 a b (pred_mono_k4 h)

private theorem beq_zero_imp_eq_zero : (n : Nat) -> natBeqK4 n 0 = true -> n = 0
  | 0, _     => rfl
  | _ + 1, h => Bool.noConfusion h

/-! ### AG7 18-Teorem Temel (9x1 + 1x2 + 7x3 + 1x4 = 36) ve 20-Teorem Yapici (20x4 = 80) -/

def fpZero : AxiomFootprint := ⟨false, false, false, false⟩
def fpPropext : AxiomFootprint := ⟨false, true, false, false⟩
def fpPropChoice : AxiomFootprint := ⟨false, true, true, false⟩
def fpClassical3 : AxiomFootprint := ⟨false, true, true, true⟩

def ag7Baseline18 : List AxiomFootprint :=
  [fpClassical3, fpPropext, fpPropext, fpPropext, fpPropext, fpPropext,
   fpClassical3, fpPropChoice, fpClassical3, fpClassical3, fpZero,
   fpClassical3, fpClassical3, fpPropext, fpPropext, fpClassical3,
   fpClassical3, fpClassical3]

def ag7Deflated20 : List AxiomFootprint :=
  [fpZero, fpZero, fpZero, fpZero, fpZero, fpZero, fpZero, fpZero, fpZero, fpZero,
   fpZero, fpZero, fpZero, fpZero, fpZero, fpZero, fpZero, fpZero, fpZero, fpZero]

/-! ### 12 Ana Teorem (0 Aksiyom) -/

theorem k4_t01_sorryAx_forces_zero_quality (p c q : Bool) :
    scaledQuality4 ⟨true, p, c, q⟩ = 0 :=
  rfl

theorem k4_t02_zero_axiom_achieves_max_quality_four :
    scaledQuality4 fpZero = 4 :=
  rfl

theorem k4_t03_deflation_strictly_improves_classical_triple :
    scaledQuality4 fpClassical3 < scaledQuality4 fpZero :=
  Nat.le.step (Nat.le.step Nat.le.refl)

theorem k4_t04_axiom_penalty_monotone_subset (f1 f2 : AxiomFootprint)
    (hSub : footprintSubset f1 f2) :
    scaledQuality4 f2 <= scaledQuality4 f1 := by
  match f1, f2, hSub with
  | ⟨s1, p1, c1, q1⟩, ⟨s2, p2, c2, q2⟩, ⟨hs, hp, hc, hq⟩ =>
    cases s1 with
    | true =>
      have hs2 : s2 = true := hs rfl
      rw [hs2]
      exact Nat.le.refl
    | false =>
      cases s2 with
      | true =>
        exact zero_le_k4 _
      | false =>
        dsimp [scaledQuality4, cond]
        cases p1 <;> cases p2 <;> cases c1 <;> cases c2 <;> cases q1 <;> cases q2
        all_goals
          try (exact False.elim (Bool.noConfusion (hp rfl)))
          try (exact False.elim (Bool.noConfusion (hc rfl)))
          try (exact False.elim (Bool.noConfusion (hq rfl)))
          try (exact Nat.le.refl)
          try (exact Nat.le.step Nat.le.refl)
          try (exact Nat.le.step (Nat.le.step Nat.le.refl))
          try (exact Nat.le.step (Nat.le.step (Nat.le.step Nat.le.refl)))

theorem k4_t05_cond_bool_gate_equiv {α : Type} (b : Bool) (t e : α) :
    cond b t e = (match b with | true => t | false => e) := by
  cases b <;> rfl

theorem k4_t06_exhaustive_breaker_enqueue_eq_gated_spec (b : BreakerMode) :
    constructiveEnqueue b = gatedEnqueueSpec b := by
  cases b <;> rfl

theorem k4_t07_exhaustive_breaker_cancel_eq_gated_spec (b : BreakerMode) :
    constructiveCancel b = gatedCancelSpec b := by
  cases b <;> rfl

theorem k4_t08_natBle_sound_and_complete_lt (a b : Nat) :
    (natBleK4 (a + 1) b = true -> a + 1 <= b) ∧
    (a + 1 <= b -> natBleK4 (a + 1) b = true) :=
  ⟨ble_true_imp_le_k4 (a + 1) b, le_imp_ble_true_k4 (a + 1) b⟩

theorem k4_t09_batch_sorry_gate_rejects_head_and_tail
    (p c q : Bool) (xs : List AxiomFootprint) :
    allSorryFree (⟨true, p, c, q⟩ :: xs) = false :=
  rfl

theorem k4_t10_batch_zero_axiom_implies_sorry_free :
    (xs : List AxiomFootprint) -> allZeroAxiom xs = true -> allSorryFree xs = true
  | [], _ => rfl
  | x :: xs, h => by
    unfold allZeroAxiom at h
    cases x with
    | mk s p c q =>
      cases s with
      | true =>
        exact Bool.noConfusion h
      | false =>
        cases p with
        | true => exact Bool.noConfusion h
        | false =>
          cases c with
          | true => exact Bool.noConfusion h
          | false =>
            cases q with
            | true => exact Bool.noConfusion h
            | false =>
              dsimp [isZeroAxiom, cond] at h
              unfold allSorryFree
              dsimp [cond]
              exact k4_t10_batch_zero_axiom_implies_sorry_free xs h

theorem k4_t11_ag7_quality_sum_strictly_increases_36_to_80 :
    sumScaledQuality4 ag7Baseline18 = 36 ∧
    sumScaledQuality4 ag7Deflated20 = 80 ∧
    allZeroAxiom ag7Deflated20 = true ∧
    allSorryFree ag7Baseline18 = true :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem k4_t12_iai_parity_gate_iff_exact
    (strictHeader : Bool) (mismatches : Nat) (xs : List AxiomFootprint) :
    (iaiParityGate strictHeader mismatches xs = true ->
      strictHeader = true ∧ mismatches = 0 ∧ allSorryFree xs = true) ∧
    (strictHeader = true ∧ mismatches = 0 ∧ allSorryFree xs = true ->
      iaiParityGate strictHeader mismatches xs = true) := by
  refine ⟨?_, ?_⟩
  · intro hGate
    unfold iaiParityGate at hGate
    cases strictHeader with
    | false => exact Bool.noConfusion hGate
    | true =>
      dsimp [cond] at hGate
      cases hM : natBeqK4 mismatches 0 with
      | false =>
        rw [hM] at hGate
        exact Bool.noConfusion hGate
      | true =>
        rw [hM] at hGate
        dsimp [cond] at hGate
        exact ⟨rfl, beq_zero_imp_eq_zero mismatches hM, hGate⟩
  · intro hConj
    match hConj with
    | ⟨hSh, hMm, hSf⟩ =>
      unfold iaiParityGate
      rw [hSh, hMm, hSf]
      rfl

#print axioms k4_t01_sorryAx_forces_zero_quality
#print axioms k4_t02_zero_axiom_achieves_max_quality_four
#print axioms k4_t03_deflation_strictly_improves_classical_triple
#print axioms k4_t04_axiom_penalty_monotone_subset
#print axioms k4_t05_cond_bool_gate_equiv
#print axioms k4_t06_exhaustive_breaker_enqueue_eq_gated_spec
#print axioms k4_t07_exhaustive_breaker_cancel_eq_gated_spec
#print axioms k4_t08_natBle_sound_and_complete_lt
#print axioms k4_t09_batch_sorry_gate_rejects_head_and_tail
#print axioms k4_t10_batch_zero_axiom_implies_sorry_free
#print axioms k4_t11_ag7_quality_sum_strictly_increases_36_to_80
#print axioms k4_t12_iai_parity_gate_iff_exact

end Konu4LeanIaIAxiomDeflator
