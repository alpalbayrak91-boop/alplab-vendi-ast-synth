import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace RamanujanTau

open PowerSeries PowerSeries.WithPiTopology

noncomputable def Δ : PowerSeries ℤ := X * ∏' (n : ℕ+), (1 - X ^ (n : ℕ)) ^ 24

noncomputable def τ (n : ℕ) : ℤ := PowerSeries.coeff n Δ

lemma multipliable : Multipliable fun n : ℕ+ ↦ ((1 - X ^ (n : ℕ)) ^ 24 : PowerSeries ℤ) :=
  multipliable_pnat_iff_multipliable_succ (f := fun n : ℕ ↦ ((1 - X ^ n) ^ 24 : PowerSeries ℤ))
    |>.mpr ((multipliable_one_sub_X_pow ℤ).pow 24)

private lemma coeff_one_mul_eq (A B : PowerSeries ℤ) :
    coeff 1 (A * B) = constantCoeff A * coeff 1 B + coeff 1 A * constantCoeff B := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero]
  simp only [Finset.sum_singleton, PowerSeries.coeff_zero_eq_constantCoeff]

private lemma coeff_one_one_sub_X_pow (k : ℕ) :
    constantCoeff ((1 - X : PowerSeries ℤ) ^ k) = 1 ∧
      coeff 1 ((1 - X : PowerSeries ℤ) ^ k) = -(k : ℤ) := by
  have hc0 : constantCoeff (1 - X : PowerSeries ℤ) = 1 := by simp
  have hc1 : coeff 1 (1 - X : PowerSeries ℤ) = -1 := by simp [PowerSeries.coeff_X]
  refine ⟨by rw [map_pow, hc0, one_pow], ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : constantCoeff ((1 - X : PowerSeries ℤ) ^ k) = 1 := by rw [map_pow, hc0, one_pow]
    rw [pow_succ, coeff_one_mul_eq, hpow, ih, hc0, hc1]
    omega

private lemma coeff_one_one_sub_X_pow_ge_two {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    constantCoeff ((1 - X ^ m : PowerSeries ℤ) ^ k) = 1 ∧
      coeff 1 ((1 - X ^ m : PowerSeries ℤ) ^ k) = 0 := by
  have hm0 : m ≠ 0 := by omega
  have hm1 : 1 ≠ m := by omega
  have hc0 : constantCoeff (1 - X ^ m : PowerSeries ℤ) = 1 := by
    simp [map_sub, map_pow, zero_pow hm0]
  have hc1 : coeff 1 (1 - X ^ m : PowerSeries ℤ) = 0 := by
    simp [PowerSeries.coeff_X_pow, hm1]
  refine ⟨by rw [map_pow, hc0, one_pow], ?_⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : constantCoeff ((1 - X ^ m : PowerSeries ℤ) ^ k) = 1 := by rw [map_pow, hc0, one_pow]
    rw [pow_succ, coeff_one_mul_eq, hpow, ih, hc0, hc1]
    simp

private lemma coeff_one_prod_erase_one (s : Finset ℕ+) (hs : (1 : ℕ+) ∉ s) :
    constantCoeff (∏ n ∈ s, ((1 - X ^ (n : ℕ)) ^ 24 : PowerSeries ℤ)) = 1 ∧
      coeff 1 (∏ n ∈ s, ((1 - X ^ (n : ℕ)) ^ 24 : PowerSeries ℤ)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have ha1 : a ≠ 1 := fun h => hs (h ▸ Finset.mem_insert_self a t)
    have ht1 : (1 : ℕ+) ∉ t := fun h => hs (Finset.mem_insert_of_mem h)
    have ha2 : 2 ≤ (a : ℕ) := by
      have hpos : 0 < (a : ℕ) := a.2
      have hne : (a : ℕ) ≠ 1 := fun h => ha1 (Subtype.ext h)
      omega
    obtain ⟨ih0, ih1⟩ := ih ht1
    obtain ⟨fa0, fa1⟩ := coeff_one_one_sub_X_pow_ge_two ha2 24
    rw [Finset.prod_insert hat, map_mul, coeff_one_mul_eq, fa0, fa1, ih0, ih1]
    simp

lemma τ_two : τ 2 = -24 := by
  classical
  obtain ⟨s, hs⟩ := by
    simpa using ((continuous_coeff ℤ 1).tendsto _).comp multipliable.hasProd
  let t : Finset ℕ+ := s.erase 1
  have ht1 : (1 : ℕ+) ∉ t := by simp [t]
  have hsub : s ⊆ insert (1 : ℕ+) t := by
    intro x hx
    by_cases hx1 : x = 1
    · subst hx1; exact Finset.mem_insert_self 1 t
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hx1, hx⟩)
  have h_lim := (hs (insert 1 t) hsub).symm
  rw [τ, Δ, show (2 : ℕ) = 1 + 1 from rfl, PowerSeries.coeff_succ_X_mul, h_lim]
  rw [Finset.prod_insert ht1, coeff_one_mul_eq]
  simp only [PNat.val_ofNat, pow_one]
  obtain ⟨c0, c1⟩ := coeff_one_one_sub_X_pow 24
  obtain ⟨p0, p1⟩ := coeff_one_prod_erase_one t ht1
  rw [c0, c1, p0, p1]
  norm_num

end RamanujanTau
