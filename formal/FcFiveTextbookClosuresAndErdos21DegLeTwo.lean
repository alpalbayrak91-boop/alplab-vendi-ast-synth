import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Harmonic.Defs
import Mathlib.NumberTheory.Divisors
import Mathlib.Data.Finset.NAry
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

def IsZNumber (ξ : ℝ) : Prop := 0 < ξ ∧ ∀ n : ℕ, 1 ≤ n → Int.fract (ξ * (3 / 2 : ℝ) ^ n) < 1 / 2
noncomputable def primeGap (n : ℕ) : ℕ := (n + 1).nth Nat.Prime - n.nth Nat.Prime
@[mk_iff] structure IsWieferichPrimeBase (a p : ℕ) : Prop where
  prime : p.Prime
  sq_dvd_pow_sub_one : p ^ 2 ∣ a ^ (p - 1) - 1
abbrev IsWieferichPrime (p : ℕ) : Prop := IsWieferichPrimeBase 2 p
def mersenne (p : ℕ) : ℕ := 2 ^ p - 1

namespace Mahler32

noncomputable def Ω (α : ℝ) : ℝ :=
  sInf {Filter.atTop.limsup (fun (n : ℕ) ↦ Int.fract (θ * α ^ n))
    - Filter.atTop.liminf (fun (n : ℕ) ↦ Int.fract (θ * α ^ n)) | (θ : ℝ) (_ : 0 < θ)}

theorem mahler_conjecture.variants.consequence (H : 1 / 2 < Ω (3 / 2))
    (x : ℝ) (hx : IsZNumber x) : False := by
  let u : ℕ → ℝ := fun n ↦ Int.fract (x * (3 / 2 : ℝ) ^ n)
  have hcob_le : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop u :=
    Filter.isCoboundedUnder_le_of_eventually_le Filter.atTop (x := 0)
      (Filter.Eventually.of_forall fun n ↦ Int.fract_nonneg (x * (3 / 2 : ℝ) ^ n))
  have hcob_ge : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop u :=
    Filter.isCoboundedUnder_ge_of_eventually_le Filter.atTop (x := 1)
      (Filter.Eventually.of_forall fun n ↦ (Int.fract_lt_one (x * (3 / 2 : ℝ) ^ n)).le)
  have hsup : Filter.atTop.limsup u ≤ 1 / 2 :=
    Filter.limsup_le_of_le hcob_le
      (Filter.eventually_atTop.2 ⟨1, fun n hn ↦ (hx.2 n hn).le⟩)
  have hinf : 0 ≤ Filter.atTop.liminf u :=
    Filter.le_liminf_of_le hcob_ge
      (Filter.Eventually.of_forall fun n ↦ Int.fract_nonneg (x * (3 / 2 : ℝ) ^ n))
  have hbdd_S : BddBelow {Filter.atTop.limsup (fun (n : ℕ) ↦ Int.fract (θ * (3 / 2 : ℝ) ^ n))
      - Filter.atTop.liminf (fun (n : ℕ) ↦ Int.fract (θ * (3 / 2 : ℝ) ^ n)) | (θ : ℝ) (_ : 0 < θ)} := by
    refine ⟨-1, ?_⟩
    rintro _ ⟨θ, -, rfl⟩
    let v : ℕ → ℝ := fun n ↦ Int.fract (θ * (3 / 2 : ℝ) ^ n)
    have hb_le : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop v :=
      Filter.isBoundedUnder_of ⟨1, fun n ↦ (Int.fract_lt_one (θ * (3 / 2 : ℝ) ^ n)).le⟩
    have hb_ge : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop v :=
      Filter.isBoundedUnder_of ⟨0, fun n ↦ Int.fract_nonneg (θ * (3 / 2 : ℝ) ^ n)⟩
    have h1 : 0 ≤ Filter.atTop.limsup v :=
      Filter.le_limsup_of_frequently_le
        (Filter.Eventually.frequently
          (Filter.Eventually.of_forall fun (n : ℕ) ↦ Int.fract_nonneg (θ * (3 / 2 : ℝ) ^ n)))
        hb_le
    have h2 : Filter.atTop.liminf v ≤ 1 :=
      Filter.liminf_le_of_frequently_le
        (Filter.Eventually.frequently
          (Filter.Eventually.of_forall fun (n : ℕ) ↦ (Int.fract_lt_one (θ * (3 / 2 : ℝ) ^ n)).le))
        hb_ge
    change -1 ≤ Filter.atTop.limsup v - Filter.atTop.liminf v
    linarith
  have hle : Ω (3 / 2) ≤ Filter.atTop.limsup u - Filter.atTop.liminf u :=
    csInf_le hbdd_S ⟨x, hx.1, rfl⟩
  linarith

end Mahler32
#print axioms Mahler32.mahler_conjecture.variants.consequence


namespace MaximalPrimeGap

def IsMaximalPrimeGapIndex (n : ℕ) : Prop :=
  ∀ m : ℕ, m < n → primeGap m < primeGap n

theorem infinite_maximalPrimeGapIndex :
    {n : ℕ | IsMaximalPrimeGapIndex n}.Infinite := by
  classical
  refine Set.infinite_of_forall_exists_gt fun N ↦ ?_
  let B := (Finset.range (N + 1)).sup primeGap
  have hB_le : ∀ m ≤ N, primeGap m ≤ B := fun m hm ↦
    Finset.le_sup (f := primeGap) (Finset.mem_range.2 (by omega))
  have hEx : ∃ k : ℕ, B < primeGap k := by
    let M := (B + 2).factorial + 2
    have hcomp : ∀ j, M ≤ j → j ≤ M + B → ¬ j.Prime := by
      intro j hj1 hj2 hjp
      set i := j - (B + 2).factorial
      have hi_ge : 2 ≤ i := by omega
      have hi_le : i ≤ B + 2 := by omega
      have hj_eq : j = (B + 2).factorial + i := by omega
      have hdvd_fact : i ∣ (B + 2).factorial := Nat.dvd_factorial (by omega) hi_le
      have hdvd_j : i ∣ j := by rw [hj_eq]; exact dvd_add hdvd_fact dvd_rfl
      have hpos : 0 < (B + 2).factorial := Nat.factorial_pos _
      rcases hjp.eq_one_or_self_of_dvd i hdvd_j with h1 | hself <;> omega
    have hinf_p : {p : ℕ | p.Prime}.Infinite := Nat.infinite_setOfPred_prime
    have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono hinf_p
    have hp_nth : ∀ i, (Nat.nth Nat.Prime i).Prime := Nat.nth_mem_of_infinite hinf_p
    let k := Nat.findGreatest (fun i ↦ Nat.nth Nat.Prime i ≤ M) M
    have hk0 : Nat.nth Nat.Prime 0 ≤ M := by
      rw [Nat.nth_prime_zero_eq_two]
      have : 1 ≤ (B + 2).factorial := Nat.factorial_pos _
      omega
    have hk_le : Nat.nth Nat.Prime k ≤ M :=
      Nat.findGreatest_spec (P := fun i ↦ Nat.nth Nat.Prime i ≤ M) (Nat.zero_le M) hk0
    have hk_lt_M : Nat.nth Nat.Prime k < M := by
      rcases lt_or_eq_of_le hk_le with hlt | heq
      · exact hlt
      · exfalso
        exact hcomp M le_rfl (by omega) (heq ▸ hp_nth k)
    have hk1_gt_M : M < Nat.nth Nat.Prime (k + 1) := by
      by_cases hkM : k + 1 ≤ M
      · have hnot := Nat.findGreatest_is_greatest
          (P := fun i ↦ Nat.nth Nat.Prime i ≤ M) (by omega : k < k + 1) hkM
        omega
      · have hid : k + 1 ≤ Nat.nth Nat.Prime (k + 1) := hmono.id_le (k + 1)
        omega
    have hk1_gt_MB : M + B < Nat.nth Nat.Prime (k + 1) := by
      by_contra hle
      exact hcomp (Nat.nth Nat.Prime (k + 1)) (by omega) (not_lt.1 hle) (hp_nth (k + 1))
    refine ⟨k, ?_⟩
    unfold primeGap
    omega
  let n := Nat.find hEx
  have hn_gt : B < primeGap n := Nat.find_spec hEx
  have hn_max : IsMaximalPrimeGapIndex n := by
    intro m hm
    have hle : ¬ B < primeGap m := Nat.find_min hEx hm
    omega
  have hN_lt : N < n := by
    by_contra hle
    have := hB_le n (by omega)
    omega
  exact ⟨n, hn_max, hN_lt⟩

end MaximalPrimeGap
#print axioms MaximalPrimeGap.infinite_maximalPrimeGapIndex


namespace Mersenne

private lemma geom_sum_nat_mul_sub_one (a m : ℕ) (ha : 1 ≤ a) :
    (a - 1) * (∑ j ∈ Finset.range m, a ^ j) = a ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 : 1 ≤ a ^ m := Nat.one_le_pow m a ha
    have h2 : (a - 1) * a ^ m + a ^ m = a ^ (m + 1) := by
      calc (a - 1) * a ^ m + a ^ m = ((a - 1) + 1) * a ^ m := by ring
        _ = a * a ^ m := by rw [Nat.sub_add_cancel ha]
        _ = a ^ (m + 1) := by rw [pow_succ']
    omega

private lemma modEq_pow_two_gcd {p : ℕ} :
    ∀ a b : ℕ, 2 ^ a ≡ 1 [MOD p] → 2 ^ b ≡ 1 [MOD p] → 2 ^ Nat.gcd a b ≡ 1 [MOD p]
  | 0, _, _, hb => by simpa using hb
  | a + 1, b, ha, hb => by
    rw [Nat.gcd_succ]
    have hdiv : 2 ^ b = (2 ^ (a + 1)) ^ (b / (a + 1)) * 2 ^ (b % (a + 1)) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    have hpow1 : (2 ^ (a + 1)) ^ (b / (a + 1)) ≡ 1 [MOD p] := by
      simpa using ha.pow (b / (a + 1))
    have hmul : 1 * 2 ^ (b % (a + 1)) ≡ 2 ^ b [MOD p] := by
      calc 1 * 2 ^ (b % (a + 1))
          ≡ (2 ^ (a + 1)) ^ (b / (a + 1)) * 2 ^ (b % (a + 1)) [MOD p] :=
            hpow1.symm.mul_right _
        _ = 2 ^ b := hdiv.symm
    have hrem : 2 ^ (b % (a + 1)) ≡ 1 [MOD p] := by
      rw [one_mul] at hmul
      exact hmul.trans hb
    exact modEq_pow_two_gcd (b % (a + 1)) (a + 1) hrem ha
termination_by a _ => a
decreasing_by exact Nat.mod_lt b (Nat.succ_pos a)

theorem sq_dvd_mersenne_iff_isWieferichPrime
    {q p : ℕ} (hq : q.Prime) (hp : p.Prime) (hdvd : p ∣ mersenne q) :
    p ^ 2 ∣ mersenne q ↔ IsWieferichPrime p := by
  have : Fact p.Prime := ⟨hp⟩
  have hmers : mersenne q = 2 ^ q - 1 := rfl
  rw [hmers] at hdvd ⊢
  have hp_ne_two : p ≠ 2 := by
    intro hp2
    subst hp2
    rcases hdvd with ⟨k, hk⟩
    have h2q_even : 2 ∣ 2 ^ q := dvd_pow_self 2 hq.ne_zero
    rcases h2q_even with ⟨t, ht⟩
    have hpos : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
    omega
  have hp_gt2 : 2 < p := lt_of_le_of_ne hp.two_le hp_ne_two.symm
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using h0)
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) hdvd2
    omega
  have hflt_zmod : ((2 ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    push_cast
    exact ZMod.pow_card_sub_one_eq_one h2_ne0
  have hflt : 2 ^ (p - 1) ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff _ _ p).1 hflt_zmod
  have h2q_mod : 2 ^ q ≡ 1 [MOD p] := by
    rcases hdvd with ⟨k, hk⟩
    have hpos : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by omega)
    have heq : 2 ^ q = p * k + 1 := by omega
    rw [Nat.ModEq, heq, Nat.mul_add_mod_self_left]
  have hgcd_mod : 2 ^ Nat.gcd q (p - 1) ≡ 1 [MOD p] := modEq_pow_two_gcd q (p - 1) h2q_mod hflt
  have hq_dvd_pm1 : q ∣ p - 1 := by
    rcases hq.eq_one_or_self_of_dvd (Nat.gcd q (p - 1)) (Nat.gcd_dvd_left q (p - 1)) with h1 | hq_eq
    · rw [h1, pow_one] at hgcd_mod
      have hdvd1 : p ∣ 2 - 1 := (Nat.modEq_iff_dvd' (by omega)).1 hgcd_mod.symm
      exact False.elim (hp.not_dvd_one hdvd1)
    · rw [← hq_eq]
      exact Nat.gcd_dvd_right q (p - 1)
  rcases hq_dvd_pm1 with ⟨m, hm⟩
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    omega
  have hm_lt_p : m < p := by
    have hq2 : 2 ≤ q := hq.two_le
    have hqm : 2 * m ≤ q * m := Nat.mul_le_mul_right m hq2
    omega
  let a := 2 ^ q
  let S := ∑ j ∈ Finset.range m, a ^ j
  have hS_mod : S ≡ m [MOD p] := by
    have hsum : ∑ j ∈ Finset.range m, (a : ZMod p) ^ j = ∑ _j ∈ Finset.range m, (1 : ZMod p) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have ha1 : ((a : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff a 1 p).2 h2q_mod
      push_cast at ha1
      rw [ha1, one_pow]
    have hcast : ((S : ℕ) : ZMod p) = (m : ZMod p) := by
      dsimp [S]
      rw [Nat.cast_sum]
      simp only [Nat.cast_pow]
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact (ZMod.natCast_eq_natCast_iff S m p).1 hcast
  have hp_not_dvd_S : ¬ p ∣ S := by
    intro hdS
    have hd_m : p ∣ m := (Nat.ModEq.dvd_iff hS_mod dvd_rfl).1 hdS
    have : p ≤ m := Nat.le_of_dvd (by omega) hd_m
    omega
  have hcop : Nat.Coprime p S := hp.coprime_iff_not_dvd.2 hp_not_dvd_S
  have hfact : 2 ^ (p - 1) - 1 = (a - 1) * S := by
    have hpm1 : 2 ^ (p - 1) = a ^ m := by
      dsimp [a]
      rw [hm, pow_mul]
    have ha1 : 1 ≤ a := Nat.one_le_pow q 2 (by omega)
    rw [hpm1, geom_sum_nat_mul_sub_one a m ha1]
  rcases hdvd with ⟨k, hk⟩
  unfold IsWieferichPrime
  rw [isWieferichPrimeBase_iff, sq, hk, hfact, hk]
  constructor
  · intro hsq
    refine ⟨hp, ?_⟩
    rcases hsq with ⟨t, ht⟩
    exact ⟨t * S, by rw [ht]; ring⟩
  · rintro ⟨-, hsq⟩
    have hmul : p * p ∣ p * (k * S) := by simpa [mul_assoc] using hsq
    have hp_ks : p ∣ k * S := (mul_dvd_mul_iff_left hp.ne_zero).1 hmul
    have hp_k : p ∣ k := hcop.dvd_of_dvd_mul_right hp_ks
    exact mul_dvd_mul_left p hp_k

end Mersenne
#print axioms Mersenne.sq_dvd_mersenne_iff_isWieferichPrime


namespace EswarathasanLevineConjecture

def harmonicNumDivisibleSet (p : ℕ) : Set ℕ :=
  {n : ℕ | 1 ≤ n ∧ (p : ℤ) ∣ (harmonic n).num}

private lemma rat_cross_add (r s : ℚ) :
    (r + s).num * (r.den : ℤ) * (s.den : ℤ) =
      (r.num * (s.den : ℤ) + s.num * (r.den : ℤ)) * ((r + s).den : ℤ) := by
  have hq : (((r + s).num * (r.den : ℤ) * (s.den : ℤ) : ℤ) : ℚ) =
      (((r.num * (s.den : ℤ) + s.num * (r.den : ℤ)) * ((r + s).den : ℤ) : ℤ) : ℚ) := by
    push_cast
    have h1 : (r + s) * ((r + s).den : ℚ) = ((r + s).num : ℚ) := Rat.mul_den_eq_num (r + s)
    have h2 : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
    have h3 : s * (s.den : ℚ) = (s.num : ℚ) := Rat.mul_den_eq_num s
    calc ((r + s).num : ℚ) * (r.den : ℚ) * (s.den : ℚ)
        = ((r + s) * ((r + s).den : ℚ)) * (r.den : ℚ) * (s.den : ℚ) := by rw [h1]
      _ = ((r * (r.den : ℚ)) * (s.den : ℚ) + (s * (s.den : ℚ)) * (r.den : ℚ)) * ((r + s).den : ℚ) := by ring
      _ = ((r.num : ℚ) * (s.den : ℚ) + (s.num : ℚ) * (r.den : ℚ)) * ((r + s).den : ℚ) := by rw [h2, h3]
  exact Int.cast_inj.1 hq

private lemma odd_den_add {r s : ℚ} (hr : Odd r.den) (hs : Odd s.den) : Odd (r + s).den := by
  have hcross := rat_cross_add r s
  have hdvd_int : ((r + s).den : ℤ) ∣ (r + s).num * ((r.den * s.den : ℕ) : ℤ) :=
    ⟨r.num * (s.den : ℤ) + s.num * (r.den : ℤ), by push_cast; linarith⟩
  have hdvd_nat : (r + s).den ∣ (r + s).num.natAbs * (r.den * s.den) := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.2 hdvd_int
  have hdvd_prod : (r + s).den ∣ r.den * s.den :=
    (r + s).reduced.symm.dvd_of_dvd_mul_left hdvd_nat
  rcases hdvd_prod with ⟨k, hk⟩
  have hodd_prod : Odd (r.den * s.den) := hr.mul hs
  rw [hk] at hodd_prod
  exact (Nat.odd_mul.1 hodd_prod).1

private lemma even_den_add_odd_den {r s : ℚ} (hr : Even r.den) (hs : Odd s.den) :
    Even (r + s).den := by
  have hnot2_num : ¬ 2 ∣ r.num.natAbs := by
    intro h2
    have hdvd : 2 ∣ Nat.gcd r.num.natAbs r.den := Nat.dvd_gcd h2 (even_iff_two_dvd.1 hr)
    rw [r.reduced] at hdvd
    omega
  have hodd_rnum : Odd r.num := Int.natAbs_odd.1 (Nat.odd_iff.2 (by omega))
  have hodd_sden : Odd (s.den : ℤ) := by rcases hs with ⟨t, ht⟩; exact ⟨t, by push_cast [ht]; ring⟩
  have heven_rden : Even (r.den : ℤ) := by rcases hr with ⟨t, ht⟩; exact ⟨t, by push_cast [ht]; ring⟩
  have hN_odd : Odd (r.num * (s.den : ℤ) + s.num * (r.den : ℤ)) :=
    (hodd_rnum.mul hodd_sden).add_even (heven_rden.mul_left s.num)
  have hcross := rat_cross_add r s
  have heven_lhs : Even ((r + s).num * (r.den : ℤ) * (s.den : ℤ)) :=
    (heven_rden.mul_left (r + s).num).mul_right (s.den : ℤ)
  rw [hcross] at heven_lhs
  rcases Int.even_mul.1 heven_lhs with hEvenN | hEvenDen
  · exact False.elim ((Int.not_even_iff_odd.2 hN_odd) hEvenN)
  · rcases hEvenDen with ⟨t, ht⟩; exact ⟨t.natAbs, by omega⟩

private lemma odd_inv_nat_den {m : ℕ} (hm : Odd m) : Odd (((m : ℕ) : ℚ)⁻¹).den := by
  have hm_pos : 0 < m := by rcases hm with ⟨k, rfl⟩; omega
  set q : ℚ := ((m : ℕ) : ℚ)⁻¹
  have hq : q * ((m : ℕ) : ℚ) = 1 := inv_mul_cancel₀ (by positivity)
  have hcross : q.num * (m : ℤ) = (q.den : ℤ) := by
    have h1 : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have h2 : ((q.num * (m : ℤ) : ℤ) : ℚ) = ((q.den : ℤ) : ℚ) := by
      push_cast
      calc (q.num : ℚ) * (m : ℚ)
          = (q * (q.den : ℚ)) * (m : ℚ) := by rw [h1]
        _ = (q * (m : ℚ)) * (q.den : ℚ) := by ring
        _ = (q.den : ℚ) := by rw [hq, one_mul]
    exact Int.cast_inj.1 h2
  have hdvd : q.den ∣ m := by
    have hdvd2 : (q.den : ℤ) ∣ q.num * (m : ℤ) := ⟨1, by linarith⟩
    have hnat : q.den ∣ q.num.natAbs * m := by
      have h := Int.natAbs_dvd_natAbs.2 hdvd2
      rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h
    exact q.reduced.symm.dvd_of_dvd_mul_left hnat
  rcases hdvd with ⟨t, ht⟩
  have hodd : Odd m := hm
  rw [ht] at hodd
  exact (Nat.odd_mul.1 hodd).1

private def oddHarmonic : ℕ → ℚ
  | 0 => 0
  | n + 1 => if Odd (n + 1) then oddHarmonic n + ((n + 1 : ℕ) : ℚ)⁻¹ else oddHarmonic n

private lemma odd_oddHarmonic_den : ∀ n : ℕ, Odd (oddHarmonic n).den
  | 0 => by simp [oddHarmonic]
  | n + 1 => by
    simp only [oddHarmonic]
    split_ifs with h
    · exact odd_den_add (odd_oddHarmonic_den n) (odd_inv_nat_den h)
    · exact odd_oddHarmonic_den n

private lemma harmonic_eq_half_add_oddHarmonic : ∀ n : ℕ,
    harmonic n = (2 : ℚ)⁻¹ * harmonic (n / 2) + oddHarmonic n
  | 0 => by simp [oddHarmonic]
  | n + 1 => by
    rw [harmonic_succ, oddHarmonic]
    split_ifs with hodd
    · rcases hodd with ⟨k, hk⟩
      have hdiv : (n + 1) / 2 = n / 2 := by omega
      rw [hdiv, harmonic_eq_half_add_oddHarmonic n]
      ring
    · have heven : Even (n + 1) := Nat.not_odd_iff_even.1 hodd
      rcases heven with ⟨k, hk⟩
      have hk_pos : 1 ≤ k := by omega
      have hdiv1 : (n + 1) / 2 = (k - 1) + 1 := by omega
      have hdiv0 : n / 2 = k - 1 := by omega
      rw [hdiv1, harmonic_succ, harmonic_eq_half_add_oddHarmonic n, hdiv0]
      have hk1 : k - 1 + 1 = k := by omega
      have hnk : n + 1 = 2 * k := by omega
      rw [hk1, hnk]
      push_cast
      rw [show (2 * (k : ℚ))⁻¹ = (2 : ℚ)⁻¹ * (k : ℚ)⁻¹ by rw [mul_inv]]
      ring

private lemma even_half_mul_den {q : ℚ} (hq : Odd q.num.natAbs) : Even (((2 : ℚ)⁻¹ * q).den) := by
  set r : ℚ := (2 : ℚ)⁻¹ * q
  have hcross : 2 * r.num * (q.den : ℤ) = q.num * (r.den : ℤ) := by
    have h1 : r * (r.den : ℚ) = (r.num : ℚ) := Rat.mul_den_eq_num r
    have h2 : q * (q.den : ℚ) = (q.num : ℚ) := Rat.mul_den_eq_num q
    have hq_eq : ((2 * r.num * (q.den : ℤ) : ℤ) : ℚ) = ((q.num * (r.den : ℤ) : ℤ) : ℚ) := by
      push_cast
      calc 2 * (r.num : ℚ) * (q.den : ℚ)
          = 2 * (r * (r.den : ℚ)) * (q.den : ℚ) := by rw [h1]
        _ = (2 * ((2 : ℚ)⁻¹ * q)) * (q.den : ℚ) * (r.den : ℚ) := by dsimp [r]; ring
        _ = (q * (q.den : ℚ)) * (r.den : ℚ) := by ring
        _ = (q.num : ℚ) * (r.den : ℚ) := by rw [h2]
    exact Int.cast_inj.1 hq_eq
  have heven_lhs : Even (2 * r.num * (q.den : ℤ)) := ⟨r.num * (q.den : ℤ), by ring⟩
  rw [hcross] at heven_lhs
  have hodd_qnum : Odd q.num := Int.natAbs_odd.1 hq
  rcases Int.even_mul.1 heven_lhs with hEvenQ | hEvenR
  · exact False.elim ((Int.not_even_iff_odd.2 hodd_qnum) hEvenQ)
  · rcases hEvenR with ⟨t, ht⟩; exact ⟨t.natAbs, by omega⟩

private lemma odd_harmonic_num_natAbs : ∀ n : ℕ, 1 ≤ n → Odd (harmonic n).num.natAbs
  | 0, h => by omega
  | 1, _ => by simp [harmonic]
  | n + 2, _ => by
    have hm_pos : 1 ≤ (n + 2) / 2 := by omega
    have hm_lt : (n + 2) / 2 < n + 2 := by omega
    have ih : Odd (harmonic ((n + 2) / 2)).num.natAbs := odd_harmonic_num_natAbs ((n + 2) / 2) hm_pos
    have heven_den : Even (harmonic (n + 2)).den := by
      rw [harmonic_eq_half_add_oddHarmonic (n + 2)]
      exact even_den_add_odd_den (even_half_mul_den ih) (odd_oddHarmonic_den (n + 2))
    have hnot2 : ¬ 2 ∣ (harmonic (n + 2)).num.natAbs := by
      intro h2
      have hdvd : 2 ∣ Nat.gcd (harmonic (n + 2)).num.natAbs (harmonic (n + 2)).den :=
        Nat.dvd_gcd h2 (even_iff_two_dvd.1 heven_den)
      rw [(harmonic (n + 2)).reduced] at hdvd
      omega
    exact Nat.odd_iff.2 (by omega)
termination_by n => n

theorem harmonicNumDivisibleSet_two_empty : harmonicNumDivisibleSet 2 = ∅ := by
  ext n
  simp only [harmonicNumDivisibleSet, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
  intro hn hdvd
  have hodd : Odd (harmonic n).num := Int.natAbs_odd.1 (odd_harmonic_num_natAbs n hn)
  exact (Int.not_even_iff_odd.2 hodd) (even_iff_two_dvd.2 hdvd)

end EswarathasanLevineConjecture
#print axioms EswarathasanLevineConjecture.harmonicNumDivisibleSet_two_empty


namespace OeisA193279

def a (n : ℕ) : ℕ :=
  (n.properDivisors.powerset.image (fun s : Finset ℕ => ∑ x ∈ s, x)).card - 1

private lemma image_sum_powerset_union {s t : Finset ℕ} (h : Disjoint s t) :
    (s ∪ t).powerset.image (fun u => ∑ x ∈ u, x) =
      Finset.image₂ (· + ·) (s.powerset.image fun u => ∑ x ∈ u, x)
        (t.powerset.image fun u => ∑ x ∈ u, x) := by
  ext m
  simp only [Finset.mem_image, Finset.mem_powerset, Finset.mem_image₂]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨_, ⟨u ∩ s, Finset.inter_subset_right, rfl⟩, _,
      ⟨u ∩ t, Finset.inter_subset_right, rfl⟩, ?_⟩
    rw [← Finset.sum_union (h.mono Finset.inter_subset_right Finset.inter_subset_right),
      ← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr hu]
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u ∪ v, Finset.union_subset_union hu hv, Finset.sum_union (h.mono hu hv)⟩

private lemma extract_two_pow : ∀ n : ℕ, 0 < n → Even n →
    ∃ k m : ℕ, 1 ≤ k ∧ Odd m ∧ n = 2 ^ k * m
  | 0, h, _ => by omega
  | n + 1, _, hev => by
    rcases even_iff_two_dvd.1 hev with ⟨t, ht⟩
    have ht_pos : 0 < t := by omega
    have ht_lt : t < n + 1 := by omega
    by_cases hte : Even t
    · rcases extract_two_pow t ht_pos hte with ⟨k, m, hk, hm, htm⟩
      refine ⟨k + 1, m, by omega, hm, ?_⟩
      rw [ht, htm, pow_succ']
      ring
    · refine ⟨1, t, le_rfl, Nat.not_even_iff_odd.1 hte, ?_⟩
      simpa using ht
termination_by n => n

private lemma sum_two_pow_range (m : ℕ) : ∑ i ∈ Finset.range m, 2 ^ i = 2 ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega

private lemma powerset_sums_two_pow : ∀ m : ℕ,
    (((Finset.range m).image (2 ^ ·)).powerset.image (fun s : Finset ℕ => ∑ x ∈ s, x)) =
      Finset.range (2 ^ m)
  | 0 => by simp
  | m + 1 => by
    have hnotmem : 2 ^ m ∉ (Finset.range m).image (2 ^ ·) := by
      simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
      intro i hi heq
      have hlt : 2 ^ i < 2 ^ m := Nat.pow_lt_pow_right (by omega) hi
      omega
    have hdisj : Disjoint ((Finset.range m).image (2 ^ ·)) ({2 ^ m} : Finset ℕ) :=
      Finset.disjoint_singleton_right.2 hnotmem
    have hunion : (Finset.range (m + 1)).image (2 ^ ·) =
        (Finset.range m).image (2 ^ ·) ∪ {2 ^ m} := by
      rw [Finset.range_add_one, Finset.image_insert, Finset.insert_eq]
      exact Finset.union_comm _ _
    rw [hunion, image_sum_powerset_union hdisj, powerset_sums_two_pow m]
    have hsing : (({2 ^ m} : Finset ℕ).powerset.image (fun s : Finset ℕ => ∑ x ∈ s, x)) =
        {0, 2 ^ m} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_powerset, Finset.subset_singleton_iff,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨u, rfl | rfl, rfl⟩
        · left; simp
        · right; simp
      · rintro (rfl | rfl)
        · exact ⟨∅, Or.inl rfl, by simp⟩
        · exact ⟨{2 ^ m}, Or.inr rfl, by simp⟩
    rw [hsing]
    ext x
    simp only [Finset.mem_image₂, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨a, ha, b, rfl | rfl, rfl⟩
      · have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        omega
      · have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        omega
    · intro hx
      by_cases hxm : x < 2 ^ m
      · exact ⟨x, hxm, 0, Or.inl rfl, by omega⟩
      · refine ⟨x - 2 ^ m, ?_, 2 ^ m, Or.inr rfl, by omega⟩
        have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        omega

private lemma divisors_coprime_mul {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    (u * v).divisors = (u.divisors ×ˢ v.divisors).image (fun p : ℕ × ℕ => p.1 * p.2) := by
  ext d
  simp only [Finset.mem_image, Finset.mem_product, Nat.mem_divisors]
  constructor
  · rintro ⟨hdvd, _⟩
    let g := Nat.gcd d u
    have hg_dvd_d : g ∣ d := Nat.gcd_dvd_left d u
    have hg_dvd_u : g ∣ u := Nat.gcd_dvd_right d u
    have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_u hu
    let b := d / g
    let u' := u / g
    have hd_eq : d = g * b := (Nat.mul_div_cancel' hg_dvd_d).symm
    have hu_eq : u = g * u' := (Nat.mul_div_cancel' hg_dvd_u).symm
    have hcop_bu' : Nat.Coprime b u' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hcop_bv_u' : b ∣ v := by
      have hmul_dvd : g * b ∣ g * (u' * v) := by
        have : g * (u' * v) = u * v := by rw [← mul_assoc, ← hu_eq]
        rwa [← hd_eq, this]
      have hb_dvd : b ∣ u' * v := (mul_dvd_mul_iff_left (by omega)).1 hmul_dvd
      exact hcop_bu'.dvd_of_dvd_mul_left hb_dvd
    exact ⟨(g, b), ⟨⟨hg_dvd_u, by omega⟩, ⟨hcop_bv_u', by omega⟩⟩, hd_eq.symm⟩
  · rintro ⟨⟨a1, b1⟩, ⟨⟨ha1, _⟩, ⟨hb1, _⟩⟩, rfl⟩
    exact ⟨mul_dvd_mul ha1 hb1, (Nat.mul_pos hu hv).ne'⟩

private lemma sum_divisors_coprime_mul {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hcop : Nat.Coprime u v) :
    (∑ d ∈ (u * v).divisors, d) = (∑ d1 ∈ u.divisors, d1) * (∑ d2 ∈ v.divisors, d2) := by
  rw [divisors_coprime_mul hu hv, Finset.sum_image, Finset.sum_product', Finset.sum_mul_sum]
  rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
  simp only [Finset.mem_coe, Finset.mem_product, Nat.mem_divisors] at h1 h2
  dsimp at heq
  have hc1 : Nat.Coprime a1 b2 := (hcop.coprime_dvd_left h1.1.1).coprime_dvd_right h2.2.1
  have hc2 : Nat.Coprime a2 b1 := (hcop.coprime_dvd_left h2.1.1).coprime_dvd_right h1.2.1
  have hd1 : a1 ∣ a2 := hc1.dvd_of_dvd_mul_right ⟨b1, by linarith⟩
  have hd2 : a2 ∣ a1 := hc2.dvd_of_dvd_mul_right ⟨b2, by linarith⟩
  have ha_eq : a1 = a2 := Nat.dvd_antisymm hd1 hd2
  subst ha_eq
  have ha_pos : 0 < a1 := Nat.pos_of_dvd_of_pos h1.1.1 hu
  have hb_eq : b1 = b2 := Nat.eq_of_mul_eq_mul_left ha_pos heq
  subst hb_eq
  rfl

theorem a_eq_self_of_perfect_of_even (n : ℕ) (hperf : n.Perfect) (heven : Even n) :
    a n = n := by
  have hn_pos : 0 < n := hperf.2
  rcases extract_two_pow n hn_pos heven with ⟨k, m, hk, hm_odd, hnm⟩
  have hm_pos : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    simp at hnm
    omega
  have h2k_pos : 0 < 2 ^ k := Nat.one_le_pow k 2 (by omega)
  have hcop : Nat.Coprime (2 ^ k) m := (Nat.coprime_two_left.2 hm_odd).pow_left k
  have hdiv_2k : (2 ^ k).divisors = (Finset.range (k + 1)).image (2 ^ ·) := by
    ext d
    rw [Nat.mem_divisors, Finset.mem_image]
    constructor
    · rintro ⟨hdvd, _⟩
      rcases (Nat.dvd_prime_pow Nat.prime_two).1 hdvd with ⟨i, hik, rfl⟩
      exact ⟨i, Finset.mem_range.2 (by omega), rfl⟩
    · rintro ⟨i, hi, rfl⟩
      have hik : i ≤ k := by rw [Finset.mem_range] at hi; omega
      exact ⟨pow_dvd_pow 2 hik, h2k_pos.ne'⟩
  have hinj_2pow : ∀ i ∈ Finset.range (k + 1), ∀ j ∈ Finset.range (k + 1),
      (2 : ℕ) ^ i = 2 ^ j → i = j := fun i _ j _ h ↦ Nat.pow_right_injective (by omega) h
  have hsum_2k : ∑ d ∈ (2 ^ k).divisors, d = 2 ^ (k + 1) - 1 := by
    rw [hdiv_2k, Finset.sum_image hinj_2pow, sum_two_pow_range]
  have hsum_tot : ∑ d ∈ n.divisors, d = 2 * n :=
    (Nat.perfect_iff_sum_divisors_eq_two_mul hn_pos).1 hperf
  rw [hnm, sum_divisors_coprime_mul h2k_pos hm_pos hcop, hsum_2k] at hsum_tot
  have h2n_eq : 2 * (2 ^ k * m) = 2 ^ (k + 1) * m := by ring
  rw [h2n_eq] at hsum_tot
  set p := 2 ^ (k + 1) - 1
  have hp_ge3 : 3 ≤ p := by
    have : 4 ≤ 2 ^ (k + 1) := by
      calc 4 = 2 ^ 2 := by ring
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hp1 : p + 1 = 2 ^ (k + 1) := by omega
  have hcop_p : Nat.Coprime p (2 ^ (k + 1)) := by
    rw [← hp1]
    exact Nat.coprime_self_add_right.2 (Nat.coprime_one_right p)
  have hp_dvd_m : p ∣ m := hcop_p.dvd_of_dvd_mul_left ⟨∑ d ∈ m.divisors, d, hsum_tot.symm⟩
  rcases hp_dvd_m with ⟨q, hmq⟩
  have hq_pos : 1 ≤ q := by
    by_contra hq0
    have : q = 0 := by omega
    subst this
    omega
  have hsum_m : ∑ d ∈ m.divisors, d = m + q := by
    have heq : p * (∑ d ∈ m.divisors, d) = p * (m + q) := by
      calc p * (∑ d ∈ m.divisors, d) = 2 ^ (k + 1) * m := hsum_tot
        _ = (p + 1) * (p * q) := by rw [← hp1, hmq]
        _ = p * (p * q + q) := by ring
        _ = p * (m + q) := by rw [← hmq]
    exact Nat.eq_of_mul_eq_mul_left (by omega) heq
  have hq_eq1 : q = 1 := by
    by_contra hne1
    have hq_gt1 : 1 < q := by omega
    have hq_lt_m : q < m := by nlinarith
    have hsub : ({1, q, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Nat.mem_divisors]
      refine ⟨?_, by omega⟩
      rcases hx with rfl | rfl | rfl
      · exact one_dvd m
      · exact ⟨p, by linarith⟩
      · exact dvd_rfl
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
    rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
      Finset.sum_singleton] at hle
    omega
  subst hq_eq1
  have hm_eq_p : m = p := by omega
  have hm_divs : m.divisors = {1, m} := by
    ext d
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hd
      by_contra hnot
      rw [not_or] at hnot
      rcases hnot with ⟨hne1, hnem⟩
      have hd_dvd : d ∣ m := (Nat.mem_divisors.1 hd).1
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hm_pos
      have hd_le : d ≤ m := Nat.le_of_dvd hm_pos hd_dvd
      have hsub : ({1, d, m} : Finset ℕ) ⊆ m.divisors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Nat.mem_divisors]
        refine ⟨?_, by omega⟩
        rcases hx with rfl | rfl | rfl
        · exact one_dvd m
        · exact hd_dvd
        · exact dvd_rfl
      have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hsub
      rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
        Finset.sum_singleton] at hle
      omega
    · rintro (rfl | rfl)
      · exact Nat.mem_divisors.2 ⟨one_dvd m, by omega⟩
      · exact Nat.mem_divisors.2 ⟨dvd_rfl, by omega⟩
  let S1 : Finset ℕ := (Finset.range (k + 1)).image (2 ^ ·)
  let S2 : Finset ℕ := (Finset.range k).image (fun i => 2 ^ i * m)
  have hprop_eq : n.properDivisors = S1 ∪ S2 := by
    ext d
    rw [Nat.mem_properDivisors]
    have hmem_div : d ∣ n ↔ d ∈ n.divisors := ⟨fun h ↦ Nat.mem_divisors.2 ⟨h, by omega⟩, fun h ↦ (Nat.mem_divisors.1 h).1⟩
    rw [hmem_div, hnm, divisors_coprime_mul h2k_pos hm_pos, hdiv_2k, hm_divs]
    simp only [S1, S2, Finset.mem_union, Finset.mem_image, Finset.mem_product,
      Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨⟨a1, b1⟩, ⟨⟨i, hi, rfl⟩, rfl | rfl⟩, rfl⟩, hlt⟩
      · left; exact ⟨i, hi, by simp⟩
      · right
        have hik : i < k := by
          dsimp at hlt
          by_contra hge
          have heq : i = k := by omega
          subst heq
          omega
        exact ⟨i, hik, rfl⟩
    · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
      · refine ⟨⟨(2 ^ i, 1), ⟨⟨i, hi, rfl⟩, Or.inl rfl⟩, by simp⟩, ?_⟩
        have hle : 2 ^ i ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      · refine ⟨⟨(2 ^ i, m), ⟨⟨i, by omega, rfl⟩, Or.inr rfl⟩, rfl⟩, ?_⟩
        have hlt : 2 ^ i < 2 ^ k := Nat.pow_lt_pow_right (by omega) hi
        nlinarith
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.1 hx1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.1 hx2 with ⟨j, hj, heq⟩
    have hm_dvd : m ∣ 2 ^ i := ⟨2 ^ j, by linarith⟩
    have hcop_i : Nat.Coprime (2 ^ i) m := (Nat.coprime_two_left.2 hm_odd).pow_left i
    have hm1 : m ∣ 1 := by
      have := Nat.dvd_gcd hm_dvd dvd_rfl
      rwa [hcop_i] at this
    have : m ≤ 1 := Nat.le_of_dvd (by omega) hm1
    omega
  have hsum_S1 : S1.powerset.image (fun s : Finset ℕ => ∑ x ∈ s, x) = Finset.range (m + 1) := by
    dsimp [S1]
    rw [powerset_sums_two_pow (k + 1), hm_eq_p, hp1]
  let B2 : Finset ℕ := (Finset.range k).image (2 ^ ·)
  have hsum_S2 : S2.powerset.image (fun s : Finset ℕ => ∑ x ∈ s, x) =
      (Finset.range (2 ^ k)).image (fun j => j * m) := by
    have hmap : S2 = B2.image (fun x => x * m) := by
      ext x
      simp [S2, B2, Finset.mem_image]
    ext y
    simp only [Finset.mem_image, Finset.mem_powerset]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hmap] at hu
      let v := B2.filter (fun x => x * m ∈ u)
      have huv : u = v.image (fun x => x * m) := by
        ext z
        rw [Finset.mem_image]
        constructor
        · intro hzu
          rcases Finset.mem_image.1 (hu hzu) with ⟨x, hx, rfl⟩
          exact ⟨x, Finset.mem_filter.2 ⟨hx, hzu⟩, rfl⟩
        · rintro ⟨x, hxv, rfl⟩
          exact (Finset.mem_filter.1 hxv).2
      have hsum_u : ∑ z ∈ u, z = (∑ x ∈ v, x) * m := by
        rw [huv, Finset.sum_image (fun x _ y _ h ↦ Nat.eq_of_mul_eq_mul_right hm_pos h),
          Finset.sum_mul]
      have hv_mem : ∑ x ∈ v, x ∈ Finset.range (2 ^ k) := by
        rw [← powerset_sums_two_pow k]
        exact Finset.mem_image.2 ⟨v, Finset.mem_powerset.2 (Finset.filter_subset _ B2), rfl⟩
      exact ⟨∑ x ∈ v, x, hv_mem, hsum_u.symm⟩
    · rintro ⟨j, hj, rfl⟩
      rw [← powerset_sums_two_pow k] at hj
      rcases Finset.mem_image.1 hj with ⟨v, hv, rfl⟩
      rw [Finset.mem_powerset] at hv
      refine ⟨v.image (fun x => x * m), ?_, ?_⟩
      · rw [hmap]; exact Finset.image_subset_image hv
      · rw [Finset.sum_image (fun x _ y _ h ↦ Nat.eq_of_mul_eq_mul_right hm_pos h),
          Finset.sum_mul]
  have hall_range : (S1 ∪ S2).powerset.image (fun s : Finset ℕ => ∑ x ∈ s, x) =
      Finset.range (n + 1) := by
    rw [image_sum_powerset_union hdisj, hsum_S1, hsum_S2]
    ext x
    simp only [Finset.mem_image₂, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨i, hi, _, ⟨j, hj, rfl⟩, rfl⟩
      have hi_le : i ≤ m := by omega
      have hj_le : j ≤ 2 ^ k - 1 := by
        have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        omega
      have hmax : i + j * m ≤ m + (2 ^ k - 1) * m := Nat.add_le_add hi_le (Nat.mul_le_mul_right m hj_le)
      have hrhs : m + (2 ^ k - 1) * m = n := by
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        calc m + (2 ^ k - 1) * m = ((2 ^ k - 1) + 1) * m := by ring
          _ = 2 ^ k * m := by rw [Nat.sub_add_cancel h1]
          _ = n := hnm.symm
      omega
    · intro hx
      by_cases hxn : x = n
      · rw [hxn]
        have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
        refine ⟨m, by omega, (2 ^ k - 1) * m, ⟨2 ^ k - 1, by omega, rfl⟩, ?_⟩
        calc m + (2 ^ k - 1) * m = ((2 ^ k - 1) + 1) * m := by ring
          _ = 2 ^ k * m := by rw [Nat.sub_add_cancel h1]
          _ = n := hnm.symm
      · have hxlt : x < 2 ^ k * m := by omega
        refine ⟨x % m, lt_trans (Nat.mod_lt x hm_pos) (by omega), (x / m) * m,
          ⟨x / m, (Nat.div_lt_iff_lt_mul hm_pos).2 hxlt, rfl⟩, ?_⟩
        have hdm := Nat.div_add_mod x m
        linarith
  rw [a, hprop_eq, hall_range, Finset.card_range]
  omega

end OeisA193279
#print axioms OeisA193279.a_eq_self_of_perfect_of_even


namespace Erdos21

def IsErdosLovaszFamily (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
    ∀ S : Finset ℕ, S.card ≤ n - 1 → ∃ A ∈ F, Disjoint S A

theorem erdosLovasz_deg_le_two_at_most_one_per_edge
    {n : ℕ} {F : Finset (Finset ℕ)} (hF : IsErdosLovaszFamily n F) (hn : 3 ≤ n)
    {A : Finset ℕ} (hA : A ∈ F) {u1 u2 : ℕ} (hu1 : u1 ∈ A) (hu2 : u2 ∈ A) (hne : u1 ≠ u2)
    (hd1 : (F.filter (u1 ∈ ·)).card ≤ 2) (hd2 : (F.filter (u2 ∈ ·)).card ≤ 2) : False := by
  let T : Finset ℕ := (A.erase u1).erase u2
  have hu2_er : u2 ∈ A.erase u1 := Finset.mem_erase.2 ⟨hne.symm, hu2⟩
  have hA_card : A.card = n := hF.1 A hA
  have hT_card : T.card = n - 2 := by
    dsimp [T]
    rw [Finset.card_erase_of_mem hu2_er, Finset.card_erase_of_mem hu1, hA_card]
    omega
  have hT_ne : T.Nonempty := Finset.card_pos.1 (by omega)
  let E1 : Finset (Finset ℕ) := (F.filter (u1 ∈ ·)).erase A
  let E2 : Finset (Finset ℕ) := (F.filter (u2 ∈ ·)).erase A
  have hA_E1 : A ∈ F.filter (u1 ∈ ·) := Finset.mem_filter.2 ⟨hA, hu1⟩
  have hA_E2 : A ∈ F.filter (u2 ∈ ·) := Finset.mem_filter.2 ⟨hA, hu2⟩
  have hE1_le : E1.card ≤ 1 := by dsimp [E1]; rw [Finset.card_erase_of_mem hA_E1]; omega
  have hE2_le : E2.card ≤ 1 := by dsimp [E2]; rw [Finset.card_erase_of_mem hA_E2]; omega
  have hcover : ∃ y : ℕ, ∀ B ∈ E1 ∪ E2, y ∈ B := by
    by_cases h1 : E1.Nonempty <;> by_cases h2 : E2.Nonempty
    · rcases h1 with ⟨B1, hB1⟩; rcases h2 with ⟨B2, hB2⟩
      have hB1F : B1 ∈ F := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hB1)).1
      have hB2F : B2 ∈ F := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hB2)).1
      rcases hF.2.1 B1 hB1F B2 hB2F with ⟨y, hy⟩
      refine ⟨y, fun B hB ↦ ?_⟩
      rcases Finset.mem_union.1 hB with hBE1 | hBE2
      · rw [Finset.card_le_one.1 hE1_le B hBE1 B1 hB1]; exact (Finset.mem_inter.1 hy).1
      · rw [Finset.card_le_one.1 hE2_le B hBE2 B2 hB2]; exact (Finset.mem_inter.1 hy).2
    · rcases h1 with ⟨B1, hB1⟩
      have hB1F : B1 ∈ F := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hB1)).1
      rcases Finset.card_pos.1 (by have := hF.1 B1 hB1F; omega) with ⟨y, hy⟩
      refine ⟨y, fun B hB ↦ ?_⟩
      rcases Finset.mem_union.1 hB with hBE1 | hBE2
      · rwa [Finset.card_le_one.1 hE1_le B hBE1 B1 hB1]
      · exact False.elim (h2 ⟨B, hBE2⟩)
    · rcases h2 with ⟨B2, hB2⟩
      have hB2F : B2 ∈ F := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hB2)).1
      rcases Finset.card_pos.1 (by have := hF.1 B2 hB2F; omega) with ⟨y, hy⟩
      refine ⟨y, fun B hB ↦ ?_⟩
      rcases Finset.mem_union.1 hB with hBE1 | hBE2
      · exact False.elim (h1 ⟨B, hBE1⟩)
      · rwa [Finset.card_le_one.1 hE2_le B hBE2 B2 hB2]
    · refine ⟨0, fun B hB ↦ ?_⟩
      rcases Finset.mem_union.1 hB with hBE1 | hBE2
      · exact False.elim (h1 ⟨B, hBE1⟩)
      · exact False.elim (h2 ⟨B, hBE2⟩)
  rcases hcover with ⟨y, hy_all⟩
  let S : Finset ℕ := insert y T
  have hS_card : S.card ≤ n - 1 := by dsimp [S]; have := Finset.card_insert_le y T; omega
  rcases hF.2.2 S hS_card with ⟨B, hBF, hdisjSB⟩
  have hdisjTB : Disjoint T B := hdisjSB.mono_left (Finset.subset_insert y T)
  have hBA : B ≠ A := by
    rintro rfl; rcases hT_ne with ⟨t, ht⟩
    exact Finset.disjoint_left.1 hdisjTB ht (((Finset.erase_subset u2 _).trans (Finset.erase_subset u1 B)) ht)
  rcases hF.2.1 A hA B hBF with ⟨z, hz⟩
  have hzA : z ∈ A := (Finset.mem_inter.1 hz).1
  have hzB : z ∈ B := (Finset.mem_inter.1 hz).2
  have hz_not_T : z ∉ T := Finset.disjoint_right.1 hdisjTB hzB
  have hz_cases : z = u1 ∨ z = u2 := by
    by_contra hnot; rw [not_or] at hnot
    exact hz_not_T (Finset.mem_erase.2 ⟨hnot.2, Finset.mem_erase.2 ⟨hnot.1, hzA⟩⟩)
  have hB_mem : B ∈ E1 ∪ E2 := by
    rcases hz_cases with rfl | rfl
    · exact Finset.mem_union.2 (Or.inl (Finset.mem_erase.2 ⟨hBA, Finset.mem_filter.2 ⟨hBF, hzB⟩⟩))
    · exact Finset.mem_union.2 (Or.inr (Finset.mem_erase.2 ⟨hBA, Finset.mem_filter.2 ⟨hBF, hzB⟩⟩))
  exact Finset.disjoint_left.1 hdisjSB (Finset.mem_insert_self y T) (hy_all B hB_mem)

end Erdos21
#print axioms Erdos21.erdosLovasz_deg_le_two_at_most_one_per_edge
