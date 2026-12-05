import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.LCM
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push
-- SPDX-License-Identifier: MIT
/-!
# External Formal Proof for `EswarathasanLevineConjecture.harmonicNumDivisibleSet_two_empty`

Standalone kernel-checked Lean 4 + Mathlib4 proof matching upstream
`google-deepmind/formal-conjectures` (`FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean`,
blob SHA `9f2d9f7306e88de200a127f58b221b63a8182a8d`) verbatim for external `@[formal_proof using lean4 at ...]`
citation per `PROOFS.md`.

Axioms: `[propext, Classical.choice, Quot.sound]` (no `sorryAx`, no `decide`, no `native_decide`).
-/

namespace EswarathasanLevineConjecture

/-- Indices `n >= 1` whose `n`-th harmonic sum `H_n` has reduced numerator divisible by `p`.
Matches `FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean` verbatim. -/
def harmonicNumDivisibleSet (p : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num}

private lemma not_two_pow_dvd_lcm (r : ℕ) (hr : 1 ≤ r) (T : Finset ℕ)
    (hT : ∀ k ∈ T, ¬ 2 ^ r ∣ k) : ¬ 2 ^ r ∣ T.lcm id := by
  induction T using Finset.induction_on with
  | empty =>
    simp only [Finset.lcm_empty, Nat.dvd_one]
    have h2 : 2 ≤ 2 ^ r := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hr)
    omega
  | @insert a s has ih =>
    rw [Finset.lcm_insert]
    have ha : ¬ 2 ^ r ∣ a := hT a (Finset.mem_insert_self a s)
    have hs : ¬ 2 ^ r ∣ s.lcm id := ih (fun k hk => hT k (Finset.mem_insert_of_mem hk))
    intro hdvd
    have ha0 : a ≠ 0 := fun h => ha (by simp [h])
    have hs0 : s.lcm id ≠ 0 := fun h => hs (by simp [h])
    have hlcm0 : Nat.lcm a (s.lcm id) ≠ 0 := Nat.lcm_ne_zero ha0 hs0
    have hfac := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hlcm0).mp hdvd
    rw [Nat.factorization_lcm ha0 hs0, Finsupp.sup_apply] at hfac
    rcases le_sup_iff.mp hfac with h1 | h2
    · exact ha ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two ha0).mpr h1)
    · exact hs ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hs0).mpr h2)

/-- Every `H_n` with `n >= 1` has odd reduced numerator, hence `J_2` is empty. -/
theorem harmonicNumDivisibleSet_two_empty : harmonicNumDivisibleSet 2 = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro n ⟨hn1, hdvd⟩
  by_cases hn_eq : n = 1
  · subst hn_eq
    norm_num [harmonic] at hdvd
  · have hn2 : 2 ≤ n := by omega
    set r := Nat.log 2 n
    have hr1 : 1 ≤ r := Nat.log_pos (by norm_num) hn2
    have hpow_le : 2 ^ r ≤ n := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : n < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
    set S := (Finset.Icc 1 n).erase (2 ^ r)
    set L := S.lcm id
    have hS_ndvd : ∀ k ∈ S, ¬ 2 ^ r ∣ k := by
      intro k hk ⟨c, hc⟩
      have hk_ne : k ≠ 2 ^ r := (Finset.mem_erase.mp hk).1
      have hk_Icc := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
      have hc1 : 1 ≤ c := by
        by_contra h
        push Not at h
        interval_cases c
        omega
      have hc2 : c < 2 := by
        rw [Nat.pow_succ'] at hlt_pow
        nlinarith
      have : c = 1 := by omega
      subst this
      exact hk_ne (by omega)
    have hL_ndvd : ¬ 2 ^ r ∣ L := not_two_pow_dvd_lcm r hr1 S hS_ndvd
    have hL_ne : L ≠ 0 := fun h => hL_ndvd (by simp [h])
    set v := L.factorization 2
    have hv_lt : v < r := by
      by_contra h
      push Not at h
      exact hL_ndvd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hL_ne).mpr h)
    have hpow_v_dvd : 2 ^ v ∣ L := Nat.ordProj_dvd L 2
    set u := L / 2 ^ v
    have hu_mul : 2 ^ v * u = L := Nat.mul_div_cancel' hpow_v_dvd
    have hu_odd : ¬ 2 ∣ u := by
      rintro ⟨t, ht⟩
      have h1 : 2 ^ (v + 1) ∣ L := ⟨t, by rw [← hu_mul, ht, pow_succ]; ring⟩
      have h2 := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hL_ne).mp h1
      omega
    set M := 2 ^ (r - 1) * u
    have hL_dvd_M : L ∣ M := by
      rw [← hu_mul]
      exact Nat.mul_dvd_mul_right (Nat.pow_dvd_pow 2 (by omega)) u
    have hharm : harmonic n = ∑ k ∈ Finset.Icc 1 n, ((k : ℚ)⁻¹) := by
      unfold harmonic
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_range] at hi
        simp only [Finset.mem_Icc]
        omega
      · intro i₁ _ i₂ _ h
        omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i _
        simp
    have hmem : 2 ^ r ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨Nat.one_le_two_pow, hpow_le⟩
    have hsplit : harmonic n = ((2 ^ r : ℕ) : ℚ)⁻¹ + ∑ k ∈ S, ((k : ℚ)⁻¹) := by
      rw [hharm, ← Finset.add_sum_erase _ _ hmem]
    set K : ℕ := u + 2 * ∑ k ∈ S, M / k
    have h2M : (2 : ℚ) * (M : ℚ) * harmonic n = (K : ℚ) := by
      rw [hsplit, mul_add, Finset.mul_sum]
      have hterm1 : (2 : ℚ) * (M : ℚ) * ((2 ^ r : ℕ) : ℚ)⁻¹ = (u : ℚ) := by
        have h2r : (2 : ℚ) * (2 ^ (r - 1) : ℕ) = ((2 ^ r : ℕ) : ℚ) := by
          have : 2 * 2 ^ (r - 1) = 2 ^ r := by
            conv_rhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
          exact_mod_cast this
        have h2r_ne : ((2 ^ r : ℕ) : ℚ) ≠ 0 := by positivity
        simp only [M, Nat.cast_mul]
        rw [← mul_assoc, h2r, mul_comm ((2 ^ r : ℕ) : ℚ) (u : ℚ), mul_assoc,
            mul_inv_cancel₀ h2r_ne, mul_one]
      have hterm2 : ∑ k ∈ S, (2 : ℚ) * (M : ℚ) * ((k : ℚ)⁻¹) =
          (2 : ℚ) * ((∑ k ∈ S, M / k : ℕ) : ℚ) := by
        rw [Nat.cast_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k hk
        have hk_Icc := Finset.mem_Icc.mp (Finset.mem_erase.mp hk).2
        have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hk_dvd : k ∣ M := dvd_trans (Finset.dvd_lcm hk) hL_dvd_M
        have hmul_k : ((M / k : ℕ) : ℚ) * (k : ℚ) = (M : ℚ) := by
          exact_mod_cast Nat.div_mul_cancel hk_dvd
        have hdiv_k : (M : ℚ) * (k : ℚ)⁻¹ = ((M / k : ℕ) : ℚ) := by
          rw [← hmul_k, mul_assoc, mul_inv_cancel₀ hk_ne, mul_one]
        rw [mul_assoc, hdiv_k]
      rw [hterm1, hterm2]
      simp only [K, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    have hrat : (2 : ℚ) * (M : ℚ) * ((harmonic n).num : ℚ) =
        (K : ℚ) * ((harmonic n).den : ℚ) := by
      have := congrArg (fun q => q * ((harmonic n).den : ℚ)) h2M
      rw [mul_assoc, Rat.mul_den_eq_num] at this
      exact this
    have hint : (2 : ℤ) * (M : ℤ) * (harmonic n).num = (K : ℤ) * ((harmonic n).den : ℤ) := by
      have hq : (((2 : ℤ) * (M : ℤ) * (harmonic n).num : ℤ) : ℚ) =
          (((K : ℤ) * ((harmonic n).den : ℤ) : ℤ) : ℚ) := by
        push_cast
        exact hrat
      exact_mod_cast hq
    have hnat_eq : 2 * M * (harmonic n).num.natAbs = K * (harmonic n).den := by
      have := congrArg Int.natAbs hint
      simpa [Int.natAbs_mul, mul_assoc] using this
    have h2_dvd_prod : 2 ∣ K * (harmonic n).den :=
      ⟨M * (harmonic n).num.natAbs, by linarith⟩
    have h2_ndvd_odd : ¬ 2 ∣ K := fun h =>
      hu_odd ((Nat.dvd_add_left (dvd_mul_right 2 _)).mp h)
    have h2_dvd_den : 2 ∣ (harmonic n).den :=
      (Nat.prime_two.dvd_mul.mp h2_dvd_prod).resolve_left h2_ndvd_odd
    have h2_dvd_num : 2 ∣ (harmonic n).num.natAbs := by
      rcases hdvd with ⟨c, hc⟩
      refine ⟨c.natAbs, ?_⟩
      have := congrArg Int.natAbs hc
      simpa [Int.natAbs_mul] using this
    have h2_dvd_gcd : 2 ∣ Nat.gcd (harmonic n).num.natAbs (harmonic n).den :=
      Nat.dvd_gcd h2_dvd_num h2_dvd_den
    rw [(harmonic n).reduced] at h2_dvd_gcd
    norm_num at h2_dvd_gcd

#print axioms EswarathasanLevineConjecture.harmonicNumDivisibleSet_two_empty

end EswarathasanLevineConjecture
