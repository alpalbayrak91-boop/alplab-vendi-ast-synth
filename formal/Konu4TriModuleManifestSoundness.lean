namespace Konu4TriModuleManifest

theorem muhur_domain_sep_disjoint
    (leafBytes leftHash rightHash : List UInt8) :
    ((0x00 : UInt8) :: leafBytes) ≠ ((0x01 : UInt8) :: (leftHash ++ rightHash)) := by
  intro h
  injection h with hhead _
  cases hhead

theorem tastetwin_allergen_gate_sound
    (userMask itemMask bit : Nat)
    (hGate : (userMask &&& itemMask) = 0)
    (hUser : Nat.testBit userMask bit = true) :
    Nat.testBit itemMask bit = false := by
  have hBit : Nat.testBit (userMask &&& itemMask) bit = Nat.testBit 0 bit := by
    rw [hGate]
  rw [Nat.testBit_and, hUser, Bool.true_and, Nat.zero_testBit] at hBit
  exact hBit

theorem tastetwin_budget_gate_sound
    (priceMicroUsd maxBudgetMicroUsd : Nat)
    (hBudget : priceMicroUsd ≤ maxBudgetMicroUsd) :
    ¬ (maxBudgetMicroUsd < priceMicroUsd) := by
  omega

theorem leakspec_embargo_gap_pairwise_sound
    (trainTs maxTrainTs minTestTs testTs embargoSec : Int)
    (hTrainMax : trainTs ≤ maxTrainTs)
    (hTestMin : minTestTs ≤ testTs)
    (hGap : maxTrainTs + embargoSec ≤ minTestTs) :
    trainTs + embargoSec ≤ testTs := by
  omega

def leakspecExitCode (inputValid : Bool) (findingCount : Nat) : Nat :=
  if !inputValid then 3
  else if findingCount == 0 then 0
  else 2

theorem leakspec_clean_iff_zero (valid : Bool) (n : Nat) :
    leakspecExitCode valid n = 0 ↔ (valid = true ∧ n = 0) := by
  unfold leakspecExitCode
  cases valid <;> cases n <;> simp

theorem leakspec_leak_iff_two (valid : Bool) (n : Nat) :
    leakspecExitCode valid n = 2 ↔ (valid = true ∧ 0 < n) := by
  unfold leakspecExitCode
  cases valid <;> cases n <;> simp

theorem leakspec_invalid_iff_three (valid : Bool) (n : Nat) :
    leakspecExitCode valid n = 3 ↔ valid = false := by
  unfold leakspecExitCode
  cases valid <;> cases n <;> simp

def manifestVerified
    (hashMatch chr36Zero : Bool)
    (mExit tExit lClean lLeak lErr : Nat) : Bool :=
  hashMatch && chr36Zero && (mExit == 0) && (tExit == 0) &&
  (lClean == 0) && (lLeak == 2) && (lErr == 3)

theorem manifest_reverify_sound
    (hashMatch chr36Zero : Bool)
    (mExit tExit lClean lLeak lErr : Nat)
    (hVer : manifestVerified hashMatch chr36Zero mExit tExit lClean lLeak lErr = true) :
    hashMatch = true ∧ chr36Zero = true ∧
    mExit = 0 ∧ tExit = 0 ∧ lClean = 0 ∧ lLeak = 2 ∧ lErr = 3 := by
  unfold manifestVerified at hVer
  simp [Bool.and_eq_true, beq_iff_eq] at hVer
  rcases hVer with ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

#print axioms muhur_domain_sep_disjoint
#print axioms tastetwin_allergen_gate_sound
#print axioms leakspec_embargo_gap_pairwise_sound
#print axioms leakspec_clean_iff_zero
#print axioms manifest_reverify_sound

end Konu4TriModuleManifest
