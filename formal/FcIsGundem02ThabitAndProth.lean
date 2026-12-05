/-
AlpLab IS-GUNDEM-02 Upstream FormalConjectures Proof Module 2/3 (2026-12-05)
Target upstream HEAD: google-deepmind/formal-conjectures @ 4cd9f908559b43f5c381bd90efdee87d94377ad2

WHAT THIS FILE PROVES (KANITLANANLAR):
1. `ThabitNumber.thabit_amicable_rule` (`FormalConjectures/Wikipedia/ThabitNumber.lean`, blob 1198e495f764):
   Thabit ibn Qurra's 9th-century amicable number theorem: for `n >= 2`, if `K_{n-1}`, `K_n`,
   and `9 * 2^(2n-1) - 1` are simultaneously prime, then `2^n * K_{n-1} * K_n` and
   `2^n * (9 * 2^(2n-1) - 1)` satisfy `IsAmicable`.
2. `ProthPrime.proth_primality_criterion` (`FormalConjectures/Wikipedia/ProthPrime.lean`, blob 25d1404d7712):
   Proth's 1878 primality theorem: for any Proth number `N = k * 2^n + 1` (`k` odd, `1 <= n`,
   `k < 2^n`), `N.Prime` holds iff `exists a : ZMod N, a ^ ((N - 1) / 2) = -1`.

WHAT THIS FILE DOES NOT PROVE (KANITLANMAYANLAR):
- Does NOT prove the open infinitude conjectures `ThabitNumber.infinitely_many_thabit_primes`,
  `ThabitNumber.exists_thabit_amicable_exponent_gt_seven`, `ProthPrime.infinitely_many_proth_primes`,
  or `ProthPrime.infinitely_many_proth_primes_multiplier_three`.
- Uses zero `sorry`, zero `decide` / `native_decide`, and zero proxy definitions.
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.NumberTheory.ArithmeticFunction.Defs
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped ArithmeticFunction.sigma

@[mk_iff]
structure IsAmicable (a b : ℕ) : Prop where
  left : σ 1 a = a + b
  right : σ 1 b = a + b
  ne : a ≠ b

namespace ThabitNumber

def thabitNumber (n : ℕ) : ℕ := 3 * 2 ^ n - 1

private lemma geom_two_sum (k : ℕ) : (∑ i ∈ Finset.range (k + 1), 2 ^ i) + 1 = 2 ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    omega

private lemma sigma_one_prime {x : ℕ} (hx : x.Prime) : σ 1 x = x + 1 := by
  have hx1 : σ 1 (x ^ 1) = ∑ i ∈ Finset.range (1 + 1), x ^ i :=
    ArithmeticFunction.sigma_one_apply_prime_pow hx
  rw [pow_one] at hx1
  rw [hx1, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  omega

theorem thabit_amicable_rule {n : ℕ} (hn : 2 ≤ n) (hp : (thabitNumber (n - 1)).Prime)
    (hq : (thabitNumber n).Prime) (hr : (9 * 2 ^ (2 * n - 1) - 1).Prime) :
    IsAmicable (2 ^ n * thabitNumber (n - 1) * thabitNumber n)
      (2 ^ n * (9 * 2 ^ (2 * n - 1) - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hm1 : m + 2 - 1 = m + 1 := by omega
  have hm2 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
  rw [hm1] at hp ⊢
  rw [hm2] at hr ⊢
  set t := 2 ^ m
  have ht_pos : 0 < t := by positivity
  set p := thabitNumber (m + 1)
  set q := thabitNumber (m + 2)
  set r := 9 * 2 ^ (2 * m + 3) - 1
  have hp1 : p + 1 = 6 * t := by
    dsimp [p, thabitNumber, t]
    have hpow : 2 ^ (m + 1) = 2 * t := by dsimp [t]; ring
    rw [hpow]; omega
  have hq1 : q + 1 = 12 * t := by
    dsimp [q, thabitNumber, t]
    have hpow : 2 ^ (m + 2) = 4 * t := by dsimp [t]; ring
    rw [hpow]; omega
  have hr1 : r + 1 = 72 * t ^ 2 := by
    have ht2 : 0 < t ^ 2 := by positivity
    dsimp [r]
    have hpow : 2 ^ (2 * m + 3) = 8 * t ^ 2 := by dsimp [t]; ring
    rw [hpow]; omega
  have hp_odd : p % 2 = 1 := by omega
  have hq_odd : q % 2 = 1 := by omega
  have ht2_pos : 0 < t ^ 2 := by positivity
  have hr_odd : r % 2 = 1 := by omega
  have h_cop2 : ∀ {x : ℕ}, x % 2 = 1 → Nat.Coprime (2 ^ (m + 2)) x := by
    intro x hx
    exact Nat.Coprime.pow_left (m + 2) (Nat.Prime.coprime_iff_not_dvd Nat.prime_two |>.mpr (fun hd => by omega))
  have hp_ne_q : p ≠ q := by omega
  have h_cop_pq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hp_ne_q
  set s := σ 1 (2 ^ (m + 2))
  have hs1 : s + 1 = 8 * t := by
    dsimp [s, t]
    rw [ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two, geom_two_sum (m + 2)]
    ring
  have h2m2 : 2 ^ (m + 2) = 4 * t := by dsimp [t]; ring
  have hpqr : (p + 1) * (q + 1) = r + 1 := by rw [hp1, hq1, hr1]; ring
  have h_quad : p * q + r + 18 * t = 144 * t ^ 2 := by linarith
  have h_sum : s * (72 * t ^ 2) = 2 ^ (m + 2) * p * q + 2 ^ (m + 2) * r := by
    rw [h2m2]
    have h_mul := congrArg (4 * t * ·) h_quad
    have h_lhs : (s + 1) * (72 * t ^ 2) = 4 * t * (144 * t ^ 2) := by rw [hs1]; ring
    linarith [show 4 * t * (p * q + r + 18 * t) =
        4 * t * p * q + 4 * t * r + 72 * t ^ 2 by ring,
      show (s + 1) * (72 * t ^ 2) = s * (72 * t ^ 2) + 72 * t ^ 2 by ring]
  refine ⟨?_, ?_, ?_⟩
  · rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime
        (Nat.Coprime.mul_left (h_cop2 hq_odd) h_cop_pq),
      ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (h_cop2 hp_odd),
      sigma_one_prime hp, sigma_one_prime hq, hp1, hq1, ← h_sum]
    ring
  · rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime (h_cop2 hr_odd),
      sigma_one_prime hr, hr1, h_sum]
  · have hpq_lt : p * q < r := by linarith [hp.pos]
    rw [h2m2, mul_assoc]
    exact Nat.ne_of_lt (Nat.mul_lt_mul_of_pos_left hpq_lt (by omega))

end ThabitNumber

namespace ProthPrime

def IsProthNumber (N : ℕ) : Prop :=
  ∃ k n : ℕ, Odd k ∧ 1 ≤ n ∧ k < 2 ^ n ∧ N = k * 2 ^ n + 1

theorem proth_primality_criterion (N : ℕ) (hN : IsProthNumber N) :
    N.Prime ↔ ∃ a : ZMod N, a ^ ((N - 1) / 2) = -1 := by
  obtain ⟨k, n, hk_odd, hn1, hk_lt, hN_eq⟩ := hN
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hk_pos : 0 < k := hk_odd.pos
  have h2m_pos : 0 < 2 ^ m := Nat.pos_of_ne_zero (by positivity)
  have h2m1_eq : 2 ^ (m + 1) = 2 ^ m * 2 := by ring
  have hN_sub : N - 1 = k * 2 ^ (m + 1) := by omega
  have hhalf : (N - 1) / 2 = k * 2 ^ m := by
    rw [hN_sub, h2m1_eq, ← mul_assoc]
    exact Nat.mul_div_cancel _ (by omega)
  constructor
  · intro hPrime
    have : Fact N.Prime := ⟨hPrime⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod N)ˣ)
    have h_ord_g : orderOf g = N - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
        (Nat.prime_iff_card_units N).mp hPrime]
    have hg_pow : (g : ZMod N) ^ (N - 1) = 1 := by
      have hu : g ^ (N - 1) = 1 := by rw [← h_ord_g]; exact pow_orderOf_eq_one g
      simpa using congrArg Units.val hu
    have hg_half_ne_one : (g : ZMod N) ^ ((N - 1) / 2) ≠ 1 := by
      intro h1
      have hu1 : g ^ ((N - 1) / 2) = 1 := by ext; simpa using h1
      have hdvd : orderOf g ∣ (N - 1) / 2 := orderOf_dvd_of_pow_eq_one hu1
      rw [h_ord_g] at hdvd
      have hle : N - 1 ≤ (N - 1) / 2 :=
        Nat.le_of_dvd (by rw [hhalf]; exact Nat.mul_pos hk_pos h2m_pos) hdvd
      rw [hhalf, hN_sub, h2m1_eq] at hle
      nlinarith
    have hg_sq : ((g : ZMod N) ^ ((N - 1) / 2)) ^ 2 = 1 := by
      rw [← pow_mul, hhalf, show k * 2 ^ m * 2 = N - 1 by rw [hN_sub, h2m1_eq]; ring]
      exact hg_pow
    exact ⟨(g : ZMod N), (sq_eq_one_iff.mp hg_sq).resolve_left hg_half_ne_one⟩
  · rintro ⟨a, ha⟩
    rw [hhalf] at ha
    have hN_gt1 : 1 < N := by nlinarith
    set p := N.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hp_dvd : p ∣ N := Nat.minFac_dvd N
    have : Fact p.Prime := ⟨hp⟩
    have hp_ne_two : p ≠ 2 := by
      intro hp2
      rw [hp2] at hp_dvd
      rcases hp_dvd with ⟨c, hc⟩
      have hN_lin : N = k * 2 ^ m * 2 + 1 := by rw [hN_eq, h2m1_eq]; ring
      omega
    let φ : ZMod N →+* ZMod p := ZMod.castHom hp_dvd (ZMod p)
    set b : ZMod p := φ a
    have hb_half : b ^ (k * 2 ^ m) = -1 := by
      dsimp [b]
      rw [← map_pow, ha, map_neg, map_one]
    have hneg1_ne_1 : (-1 : ZMod p) ≠ 1 := by
      intro h_eq
      have h2_zero : ((2 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_two, ← one_add_one_eq_two]
        nth_rw 1 [← h_eq]
        exact neg_add_cancel 1
      have hp_le_2 : p ≤ 2 :=
        Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp h2_zero)
      omega
    have hb_full : b ^ (k * 2 ^ (m + 1)) = 1 := by
      rw [show k * 2 ^ (m + 1) = k * 2 ^ m * 2 by rw [h2m1_eq]; ring, pow_mul, hb_half]
      ring
    have hb_ne_zero : b ≠ 0 := fun hb0 => by
      rw [hb0, zero_pow (by positivity)] at hb_full
      exact zero_ne_one hb_full
    let a_p : (ZMod p)ˣ := Units.mk0 b hb_ne_zero
    have hap_full : a_p ^ (k * 2 ^ (m + 1)) = 1 := by ext; simpa [a_p] using hb_full
    have hap_half_ne_1 : a_p ^ (k * 2 ^ m) ≠ 1 := fun h1 => by
      have hb1 : b ^ (k * 2 ^ m) = 1 := by simpa [a_p] using congrArg Units.val h1
      exact hneg1_ne_1 (hb_half.symm.trans hb1)
    have h_ord_dvd_full : orderOf a_p ∣ k * 2 ^ (m + 1) := orderOf_dvd_of_pow_eq_one hap_full
    have h_ord_not_dvd_half : ¬ (orderOf a_p ∣ k * 2 ^ m) :=
      fun hd => hap_half_ne_1 (orderOf_dvd_iff_pow_eq_one.mp hd)
    have h2n_dvd_ord : 2 ^ (m + 1) ∣ orderOf a_p := by
      have hd_gcd : orderOf a_p ∣ Nat.gcd (k * orderOf a_p) (k * 2 ^ (m + 1)) :=
        Nat.dvd_gcd (dvd_mul_left (orderOf a_p) k) h_ord_dvd_full
      rw [Nat.gcd_mul_left] at hd_gcd
      obtain ⟨i, hi_le, hi_eq⟩ :=
        (Nat.dvd_prime_pow Nat.prime_two).mp (Nat.gcd_dvd_right (orderOf a_p) (2 ^ (m + 1)))
      have hi_eq_m1 : i = m + 1 := by
        by_contra hi_ne
        have hd_dvd_half : orderOf a_p ∣ k * 2 ^ m := by
          rw [hi_eq] at hd_gcd
          exact dvd_trans hd_gcd (mul_dvd_mul_left k (Nat.pow_dvd_pow 2 (by omega)))
        exact h_ord_not_dvd_half hd_dvd_half
      have h_gcd_dvd := Nat.gcd_dvd_left (orderOf a_p) (2 ^ (m + 1))
      rwa [hi_eq, hi_eq_m1] at h_gcd_dvd
    have h_ord_dvd_p1 : orderOf a_p ∣ p - 1 := by
      rw [← (Nat.prime_iff_card_units p).mp hp]
      exact orderOf_dvd_card
    have hp_ge : 2 ^ (m + 1) + 1 ≤ p := by
      have := Nat.le_of_dvd (by omega) (dvd_trans h2n_dvd_ord h_ord_dvd_p1)
      omega
    by_contra h_not_prime
    have hp_sq_le : p ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) h_not_prime
    have hN_lt_sq : N < (2 ^ (m + 1) + 1) ^ 2 := by nlinarith
    have h_sq_le_p_sq : (2 ^ (m + 1) + 1) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left hp_ge 2
    omega

end ProthPrime

#print axioms ThabitNumber.thabit_amicable_rule
#print axioms ProthPrime.proth_primality_criterion
