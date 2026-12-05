-- SPDX-License-Identifier: MIT
set_option autoImplicit false

/-!
# KANIT KAPSAM BEYANI (KANIT KURALLARI b — Pure-Init Lean 4.36.0, Sifir Import)

## Bu dosyanin KANITLADIGI ifadeler (0 sorry, 0 decide, 0 native_decide):
1. `IS-BLG-97E84046` (`google-deepmind/formal-conjectures` PR #8953) cebirsel cekirdeginin
   sifir dis kutuphaneyle (Pure-Init) genel kaniti:
   - `exists_two_pow_add_three_mul_add_one_of_odd`: Her tek `k` ve `d : Nat` icin
     `k ^ (2 ^ (d + 1)) = 2 ^ (d + 3) * q + 1`.
   - `klein_four_sq_mod_two_pow_iff`: `1 <= k < 2 ^ (d + 3)` icin `(k * k) % 2 ^ (d + 3) = 1`
     ancak ve ancak `k in {1, 2 ^ (d + 2) - 1, 2 ^ (d + 2) + 1, 2 ^ (d + 3) - 1}` (Klein-4).
2. PR #8953 modul yorumunda iddia edilip dosyada kanitlanmamis olan keskin mertebe teoremleri:
   - `mpw_eq_self_of_sq_eq_one`: `m <= 1` (`mpw S g 2 = S.one`) icin tek kuvvet ozdesliktir (`mpw S g k = g`).
   - `mpw_sq_eq_self_of_pow_four_eq_one`: `m = 2` (`mpw S g 4 = S.one`) icin tek kuvvet involusyondur.
   - `sharp_hensel_monoid_order`: `m = d + 3` icin keskin iterasyon sayisi `2 ^ (d + 4)` yerine
     `8x` daha kisa olan `2 ^ (d + 1)`'dir.
3. KONU-4 E-Graph / AST Kanoniklestirme Icin Nilpotent Kok + Carmichael Dongu Yasasi ve Keskinlik Engeli:
   - `two_pow_mod_stem_cycle_eq`: Her `d, x, E : Nat` icin (cift nilpotentler dahil, teklik kosulu OLMADAN)
     `d + 3 <= E` ise `x ^ (E + 2 ^ (d + 1)) % 2 ^ (d + 3) = x ^ E % 2 ^ (d + 3)`.
   - `two_pow_mod_stem_barrier_at_pred`: `E = d + 2` esik altinda `x = 2` her `d : Nat` icin
     esitligi bozar (`0 != 2 ^ (d + 2)`).
   - `unsound_odd_pow_involution_on_even_base`: Her `d : Nat` ve `2 <= k` icin `x = 2` cift tabaninda
     `((2 ^ k) ^ k) % 2 ^ (d + 3) != 2 % 2 ^ (d + 3)`.
4. `henselKlein4VendiGateBps`: KONU-4 Pure-AST degerlendirme kapisinin seslilik/nilpotent/acik-PR
   fail-closed, sinirlilik (`[0, 10000]`) ve monotonluk teoremleri.

## Bu dosyanin KANITLAMADIGI seyler:
- Tek asal `p >= 3` modulleri ve CPython calisma zamani nesne kimligi (`is`) semantigi bu Lean
  dosyasinda degil, eslik eden Python birim testlerinde dogrulanir.
-/

namespace Konu4HenselKlein4BitvecSoundness

def IsOddNat (k : Nat) : Prop := ∃ u : Nat, k = 2 * u + 1
def IsEvenNat (k : Nat) : Prop := ∃ u : Nat, k = 2 * u

theorem sq_mul (x y : Nat) : (x * y) * (x * y) = (x * x) * (y * y) := by
  calc
    (x * y) * (x * y) = x * (y * (x * y)) := by rw [Nat.mul_assoc]
    _ = x * ((y * x) * y) := by rw [← Nat.mul_assoc y x y]
    _ = x * ((x * y) * y) := by rw [Nat.mul_comm y x]
    _ = x * (x * (y * y)) := by rw [Nat.mul_assoc x y y]
    _ = (x * x) * (y * y) := by rw [← Nat.mul_assoc x x (y * y)]

theorem even_or_odd_nat (k : Nat) : IsEvenNat k ∨ IsOddNat k := by
  induction k with
  | zero => exact Or.inl ⟨0, rfl⟩
  | succ n ih =>
    rcases ih with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact Or.inr ⟨u, rfl⟩
    · exact Or.inl ⟨u + 1, by omega⟩

theorem even_mul_succ_self (u : Nat) : ∃ q : Nat, u * (u + 1) = 2 * q := by
  rcases even_or_odd_nat u with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · refine ⟨v * (2 * v + 1), ?_⟩
    exact Nat.mul_assoc 2 v (2 * v + 1)
  · refine ⟨(2 * v + 1) * (v + 1), ?_⟩
    have h1 : 2 * v + 1 + 1 = 2 * (v + 1) := by omega
    rw [h1, ← Nat.mul_assoc, Nat.mul_comm (2 * v + 1) 2, Nat.mul_assoc]

theorem odd_sq_four_mul_succ (u : Nat) :
    (2 * u + 1) * (2 * u + 1) = 4 * (u * (u + 1)) + 1 := by
  have d1 : (2 * u + 1) * (2 * u + 1) = (2 * u + 1) * (2 * u) + (2 * u + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
  have d2 : (2 * u + 1) * (2 * u) = 2 * u * (2 * u) + 2 * u := by
    rw [Nat.add_mul, Nat.one_mul]
  have d3 : 2 * u * (2 * u) = 4 * (u * u) := by
    rw [sq_mul 2 u]
  have d4 : 4 * (u * (u + 1)) = 4 * (u * u) + 4 * u := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_add]
  omega

theorem odd_sq_eq_eight_mul_add_one {k : Nat} (hk : IsOddNat k) :
    ∃ q : Nat, k * k = 8 * q + 1 := by
  rcases hk with ⟨u, rfl⟩
  rcases even_mul_succ_self u with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [odd_sq_four_mul_succ u, hq]
  omega

theorem two_mul_sq_add_one (A q : Nat) :
    (2 * A * q + 1) * (2 * A * q + 1) = 4 * A * (A * (q * q) + q) + 1 := by
  have expand_b : ∀ B : Nat, (B + 1) * (B + 1) = B * B + 2 * B + 1 := by
    intro B
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega
  rw [expand_b (2 * A * q)]
  have hb2 : 2 * (2 * A * q) = 4 * A * q := by
    calc
      2 * (2 * A * q) = (2 * (2 * A)) * q := by rw [← Nat.mul_assoc]
      _ = (4 * A) * q := by
        have h4 : 2 * (2 * A) = 4 * A := by omega
        rw [h4]
  have hbb : (2 * A * q) * (2 * A * q) = 4 * A * (A * (q * q)) := by
    rw [sq_mul (2 * A) q, sq_mul 2 A]
    have h4 : 2 * 2 = 4 := rfl
    rw [h4, ← Nat.mul_assoc 4 A A, Nat.mul_assoc (4 * A) A (q * q)]
  rw [hbb, hb2, Nat.mul_add]

theorem step_hensel_square (m q x : Nat) (hx : x = 2 ^ (m + 3) * q + 1) :
    x * x = 2 ^ (m + 4) * (2 ^ (m + 2) * (q * q) + q) + 1 := by
  have h8 : 2 ^ (m + 3) = 2 * 2 ^ (m + 2) := by
    show 2 ^ ((m + 2) + 1) = 2 * 2 ^ (m + 2)
    rw [Nat.pow_succ, Nat.mul_comm]
  have h16 : 2 ^ (m + 4) = 4 * 2 ^ (m + 2) := by
    show 2 ^ ((m + 3) + 1) = 4 * 2 ^ (m + 2)
    rw [Nat.pow_succ, h8]
    omega
  rw [hx, h8, h16]
  exact two_mul_sq_add_one (2 ^ (m + 2)) q

theorem exists_two_pow_add_three_mul_add_one_of_odd {k : Nat} (hk : IsOddNat k) (d : Nat) :
    ∃ q : Nat, k ^ (2 ^ (d + 1)) = 2 ^ (d + 3) * q + 1 := by
  induction d with
  | zero =>
    rcases odd_sq_eq_eight_mul_add_one hk with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hp : k ^ (2 ^ (0 + 1)) = k * k := by
      show k ^ 2 = k * k
      rw [Nat.pow_succ, Nat.pow_one]
    rw [hp, hq]
  | succ m ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨2 ^ (m + 2) * (q * q) + q, ?_⟩
    have hexp : 2 ^ (m + 1 + 1) = 2 ^ (m + 1) * 2 := by rw [Nat.pow_succ]
    have hpow : k ^ (2 ^ (m + 1 + 1)) = (k ^ (2 ^ (m + 1))) * (k ^ (2 ^ (m + 1))) := by
      rw [hexp, Nat.pow_mul, Nat.pow_succ, Nat.pow_one]
    rw [hpow]
    exact step_hensel_square m q (k ^ (2 ^ (m + 1))) hq

theorem two_pow_pos (n : Nat) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ m ih => rw [Nat.pow_succ]; omega

theorem two_pow_dvd_of_dvd_mul_odd {n a b : Nat} (hb : IsOddNat b) (h : 2 ^ n ∣ a * b) :
    2 ^ n ∣ a := by
  induction n generalizing a with
  | zero => exact ⟨a, by simp⟩
  | succ m ih =>
    rcases h with ⟨q, hq⟩
    rw [Nat.pow_succ] at hq
    rcases even_or_odd_nat a with ⟨a', rfl⟩ | ⟨va, rfl⟩
    · have hhalf : a' * b = 2 ^ m * q := by
        have hl : (2 * a') * b = 2 * (a' * b) := Nat.mul_assoc 2 a' b
        have hr : (2 ^ m * 2) * q = 2 * (2 ^ m * q) := by
          rw [Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
        rw [hl, hr] at hq
        omega
      rcases ih ⟨q, hhalf⟩ with ⟨c, rfl⟩
      refine ⟨c, ?_⟩
      calc
        2 * (2 ^ m * c) = (2 * 2 ^ m) * c := by rw [Nat.mul_assoc]
        _ = (2 ^ m * 2) * c := by rw [Nat.mul_comm 2 (2 ^ m)]
        _ = 2 ^ (m + 1) * c := by rw [← Nat.pow_succ]
    · exfalso
      rcases hb with ⟨vb, rfl⟩
      have hodd_prod : (2 * va + 1) * (2 * vb + 1) = 2 * ((2 * va + 1) * vb + va) + 1 := by
        rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm (2 * va + 1) 2, Nat.mul_assoc]
        omega
      have hr : (2 ^ m * 2) * q = 2 * (2 ^ m * q) := by
        rw [Nat.mul_comm (2 ^ m) 2, Nat.mul_assoc]
      rw [hodd_prod, hr] at hq
      omega

theorem klein_four_sq_mod_helper {d P k : Nat} (hP_eq : 2 ^ (d + 1) = P)
    (hP : 2 ≤ P) (_hk0 : 1 ≤ k) (hk : k < 4 * P) :
    (k * k) % (4 * P) = 1 ↔
      k = 1 ∨ k = 2 * P - 1 ∨ k = 2 * P + 1 ∨ k = 4 * P - 1 := by
  constructor
  · intro hmod
    have hdivmod := Nat.mod_add_div (k * k) (4 * P)
    generalize (k * k) / (4 * P) = Q at hdivmod
    rw [hmod] at hdivmod
    have h4pq : 4 * P * Q = 4 * (P * Q) := Nat.mul_assoc 4 P Q
    rw [h4pq] at hdivmod
    rcases even_or_odd_nat k with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exfalso
      have hev : (2 * u) * (2 * u) = 2 * (u * (2 * u)) := Nat.mul_assoc 2 u (2 * u)
      rw [hev] at hdivmod
      omega
    · have hu_lt : u < 2 * P := by omega
      rw [odd_sq_four_mul_succ u] at hdivmod
      have hprod : u * (u + 1) = P * Q := by omega
      have hdvd : 2 ^ (d + 1) ∣ u * (u + 1) := ⟨Q, by rw [hP_eq]; exact hprod⟩
      rcases even_or_odd_nat u with ⟨v, rfl⟩ | hodd_u
      · have hd_u : 2 ^ (d + 1) ∣ 2 * v := two_pow_dvd_of_dvd_mul_odd ⟨v, rfl⟩ hdvd
        rcases hd_u with ⟨c, hc⟩
        rw [hP_eq] at hc
        have hc_lt : c < 2 := by
          rcases Nat.lt_or_ge c 2 with hlt | hge
          · exact hlt
          · exfalso
            have hgeP : P * 2 ≤ P * c := Nat.mul_le_mul_left P hge
            omega
        have hc_cases : c = 0 ∨ c = 1 := by omega
        rcases hc_cases with rfl | rfl
        · simp at hc
          omega
        · simp at hc
          omega
      · have hdvd_comm : 2 ^ (d + 1) ∣ (u + 1) * u := by rw [Nat.mul_comm]; exact hdvd
        have hd_u1 : 2 ^ (d + 1) ∣ u + 1 := two_pow_dvd_of_dvd_mul_odd hodd_u hdvd_comm
        rcases hd_u1 with ⟨c, hc⟩
        rw [hP_eq] at hc
        have hc_pos : 1 ≤ c := by
          rcases c with _ | c'
          · exfalso; simp at hc
          · omega
        have hc_le : c ≤ 2 := by
          rcases Nat.lt_or_ge c 3 with hlt | hge
          · omega
          · exfalso
            have hgeP : P * 3 ≤ P * c := Nat.mul_le_mul_left P hge
            omega
        have hc_cases : c = 1 ∨ c = 2 := by omega
        rcases hc_cases with rfl | rfl
        · simp at hc
          omega
        · have h2p : P * 2 = 2 * P := Nat.mul_comm P 2
          rw [h2p] at hc
          omega
  · have h1_lt : 1 < 4 * P := by omega
    rintro (rfl | rfl | rfl | rfl)
    · exact Nat.mod_eq_of_lt h1_lt
    · obtain ⟨w, hw⟩ : ∃ w : Nat, P = w + 1 := ⟨P - 1, by omega⟩
      have hk_eq : 2 * P - 1 = 2 * w + 1 := by omega
      rw [hk_eq, hw]
      have hsq : (2 * w + 1) * (2 * w + 1) = 1 + (4 * (w + 1)) * w := by
        have d4 : (4 * (w + 1)) * w = 4 * (w * (w + 1)) := by
          calc
            (4 * (w + 1)) * w = 4 * ((w + 1) * w) := by rw [Nat.mul_assoc]
            _ = 4 * (w * (w + 1)) := by rw [Nat.mul_comm (w + 1) w]
        rw [odd_sq_four_mul_succ w, d4]
        omega
      rw [hsq, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)
    · have hsq : (2 * P + 1) * (2 * P + 1) = 1 + (4 * P) * (P + 1) := by
        have d4 : 4 * (P * (P + 1)) = (4 * P) * (P + 1) := by rw [Nat.mul_assoc]
        rw [odd_sq_four_mul_succ P, d4]
        omega
      rw [hsq, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt h1_lt
    · obtain ⟨w, hw⟩ : ∃ w : Nat, P = w + 1 := ⟨P - 1, by omega⟩
      have hk_eq : 4 * P - 1 = 2 * (2 * w + 1) + 1 := by omega
      rw [hk_eq, hw]
      have hsq : (2 * (2 * w + 1) + 1) * (2 * (2 * w + 1) + 1) = 1 + (4 * (w + 1)) * (4 * w + 2) := by
        rw [odd_sq_four_mul_succ (2 * w + 1)]
        have hinner : (2 * w + 1) * (2 * w + 1 + 1) = (w + 1) * (4 * w + 2) := by
          have hs1 : 2 * w + 1 + 1 = 2 * (w + 1) := by omega
          have hs2 : 4 * w + 2 = 2 * (2 * w + 1) := by omega
          rw [hs1, hs2]
          calc
            (2 * w + 1) * (2 * (w + 1)) = 2 * (w + 1) * (2 * w + 1) := by rw [Nat.mul_comm]
            _ = ((w + 1) * 2) * (2 * w + 1) := by rw [Nat.mul_comm 2 (w + 1)]
            _ = (w + 1) * (2 * (2 * w + 1)) := by rw [Nat.mul_assoc]
        rw [hinner, ← Nat.mul_assoc 4 (w + 1) (4 * w + 2)]
        omega
      rw [hsq, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt (by omega)

theorem klein_four_sq_mod_two_pow_iff {d k : Nat} (hk0 : 1 ≤ k) (hk : k < 2 ^ (d + 3)) :
    (k * k) % 2 ^ (d + 3) = 1 ↔
      k = 1 ∨ k = 2 ^ (d + 2) - 1 ∨ k = 2 ^ (d + 2) + 1 ∨ k = 2 ^ (d + 3) - 1 := by
  have hpos_d : 1 ≤ 2 ^ d := two_pow_pos d
  have hP_pos : 2 ≤ 2 ^ (d + 1) := by
    rw [Nat.pow_succ]
    omega
  have hp2 : 2 ^ (d + 2) = 2 * 2 ^ (d + 1) := by
    show 2 ^ ((d + 1) + 1) = 2 * 2 ^ (d + 1)
    rw [Nat.pow_succ, Nat.mul_comm]
  have hp3 : 2 ^ (d + 3) = 4 * 2 ^ (d + 1) := by
    show 2 ^ ((d + 2) + 1) = 4 * 2 ^ (d + 1)
    rw [Nat.pow_succ, hp2]
    omega
  have hk' : k < 4 * 2 ^ (d + 1) := by
    rw [← hp3]
    exact hk
  rw [hp2, hp3]
  exact klein_four_sq_mod_helper rfl hP_pos hk0 hk'

structure SimpleMonoid (M : Type) where
  one : M
  mul : M → M → M
  one_mul : ∀ a : M, mul one a = a
  mul_one : ∀ a : M, mul a one = a
  mul_assoc : ∀ a b c : M, mul (mul a b) c = mul a (mul b c)

def mpw {M : Type} (S : SimpleMonoid M) (g : M) : Nat → M
  | 0 => S.one
  | n + 1 => S.mul (mpw S g n) g

theorem mpw_add {M : Type} (S : SimpleMonoid M) (g : M) (a b : Nat) :
    mpw S g (a + b) = S.mul (mpw S g a) (mpw S g b) := by
  induction b with
  | zero => simp [mpw, S.mul_one]
  | succ n ih => rw [Nat.add_succ, mpw, ih, mpw, S.mul_assoc]

theorem mpw_one_base {M : Type} (S : SimpleMonoid M) (n : Nat) :
    mpw S S.one n = S.one := by
  induction n with
  | zero => rfl
  | succ m ih => simp [mpw, ih, S.mul_one]

theorem mpw_mul {M : Type} (S : SimpleMonoid M) (g : M) (a b : Nat) :
    mpw S g (a * b) = mpw S (mpw S g a) b := by
  induction b with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, mpw_add, ih, mpw]

def iterMap {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iterMap f n x)

theorem iter_mpw_eq {M : Type} (S : SimpleMonoid M) (k n : Nat) (g : M) :
    iterMap (fun x => mpw S x k) n g = mpw S g (k ^ n) := by
  induction n with
  | zero => simp [iterMap, mpw, S.one_mul]
  | succ m ih =>
    simp only [iterMap, ih]
    rw [← mpw_mul, Nat.pow_succ]

theorem mpw_eq_self_of_sq_eq_one {M : Type} (S : SimpleMonoid M) {g : M}
    (hg : mpw S g 2 = S.one) {k : Nat} (hk : IsOddNat k) : mpw S g k = g := by
  rcases hk with ⟨u, rfl⟩
  rw [mpw_add, mpw_mul S g 2 u, hg, mpw_one_base, S.one_mul]
  simp [mpw, S.one_mul]

theorem mpw_sq_eq_self_of_pow_four_eq_one {M : Type} (S : SimpleMonoid M) {g : M}
    (hg : mpw S g 4 = S.one) {k : Nat} (hk : IsOddNat k) :
    mpw S (mpw S g k) k = g := by
  rcases odd_sq_eq_eight_mul_add_one hk with ⟨q, hq⟩
  rw [← mpw_mul, hq]
  have h8 : 8 * q = 4 * (2 * q) := by omega
  rw [h8, mpw_add, mpw_mul S g 4 (2 * q), hg, mpw_one_base, S.one_mul]
  simp [mpw, S.one_mul]

theorem sharp_hensel_monoid_order {M : Type} (S : SimpleMonoid M) {d k : Nat} {g : M}
    (hg : mpw S g (2 ^ (d + 3)) = S.one) (hk : IsOddNat k) :
    iterMap (fun x => mpw S x k) (2 ^ (d + 1)) g = g := by
  rw [iter_mpw_eq]
  rcases exists_two_pow_add_three_mul_add_one_of_odd hk d with ⟨q, hq⟩
  rw [hq, mpw_add, mpw_mul, hg, mpw_one_base, S.one_mul]
  simp [mpw, S.one_mul]

theorem two_pow_dvd_of_le {a b : Nat} (h : a ≤ b) : 2 ^ a ∣ 2 ^ b := by
  obtain ⟨c, rfl⟩ : ∃ c : Nat, b = a + c := ⟨b - a, by omega⟩
  exact ⟨2 ^ c, Nat.pow_add 2 a c⟩

theorem mul_pow_two (u E : Nat) : (2 * u) ^ E = 2 ^ E * u ^ E := by
  induction E with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, ih, Nat.pow_succ, Nat.pow_succ]
    calc
      2 ^ n * u ^ n * (2 * u) = 2 ^ n * (u ^ n * (2 * u)) := by rw [Nat.mul_assoc]
      _ = 2 ^ n * (2 * (u ^ n * u)) := by
        rw [← Nat.mul_assoc (u ^ n) 2 u, Nat.mul_comm (u ^ n) 2, Nat.mul_assoc]
      _ = (2 ^ n * 2) * (u ^ n * u) := by rw [← Nat.mul_assoc]

theorem two_pow_dvd_even_pow {x m E : Nat} (hx : IsEvenNat x) (hmE : m ≤ E) :
    2 ^ m ∣ x ^ E := by
  rcases hx with ⟨u, rfl⟩
  rw [mul_pow_two]
  rcases two_pow_dvd_of_le hmE with ⟨q, hq⟩
  exact ⟨q * u ^ E, by rw [hq, Nat.mul_assoc]⟩

theorem two_pow_mod_stem_cycle_eq (d x E : Nat) (hE : d + 3 ≤ E) :
    x ^ (E + 2 ^ (d + 1)) % 2 ^ (d + 3) = x ^ E % 2 ^ (d + 3) := by
  rcases even_or_odd_nat x with heven | hodd
  · have hd1 : 2 ^ (d + 3) ∣ x ^ E := two_pow_dvd_even_pow heven hE
    have hE2 : d + 3 ≤ E + 2 ^ (d + 1) := Nat.le_trans hE (Nat.le_add_right E (2 ^ (d + 1)))
    have hd2 : 2 ^ (d + 3) ∣ x ^ (E + 2 ^ (d + 1)) := two_pow_dvd_even_pow heven hE2
    rw [Nat.mod_eq_zero_of_dvd hd1, Nat.mod_eq_zero_of_dvd hd2]
  · rcases exists_two_pow_add_three_mul_add_one_of_odd hodd d with ⟨q, hq⟩
    have hexp : x ^ (E + 2 ^ (d + 1)) = x ^ E + 2 ^ (d + 3) * (x ^ E * q) := by
      rw [Nat.pow_add, hq, Nat.mul_add, Nat.mul_one]
      have hmul : x ^ E * (2 ^ (d + 3) * q) = 2 ^ (d + 3) * (x ^ E * q) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (x ^ E) (2 ^ (d + 3)), Nat.mul_assoc]
      rw [hmul, Nat.add_comm]
    rw [hexp, Nat.add_mul_mod_self_left]

theorem two_pow_mod_stem_barrier_at_pred (d : Nat) :
    2 ^ ((d + 2) + 2 ^ (d + 1)) % 2 ^ (d + 3) ≠ 2 ^ (d + 2) % 2 ^ (d + 3) := by
  have hpos_cyc : 1 ≤ 2 ^ (d + 1) := two_pow_pos (d + 1)
  have hge : d + 3 ≤ (d + 2) + 2 ^ (d + 1) := by omega
  have hlhs : 2 ^ ((d + 2) + 2 ^ (d + 1)) % 2 ^ (d + 3) = 0 :=
    Nat.mod_eq_zero_of_dvd (two_pow_dvd_of_le hge)
  have hpos_d2 : 1 ≤ 2 ^ (d + 2) := two_pow_pos (d + 2)
  have hP3 : 2 ^ (d + 3) = 2 ^ (d + 2) * 2 := by
    show 2 ^ ((d + 2) + 1) = 2 ^ (d + 2) * 2
    rw [Nat.pow_succ]
  have hlt : 2 ^ (d + 2) < 2 ^ (d + 3) := by
    rw [hP3]
    omega
  rw [hlhs, Nat.mod_eq_of_lt hlt]
  omega

theorem unsound_odd_pow_involution_on_even_base (d k : Nat) (hk : 2 ≤ k) :
    ((2 ^ k) ^ k) % 2 ^ (d + 3) ≠ 2 % 2 ^ (d + 3) := by
  have hpos_d : 1 ≤ 2 ^ d := two_pow_pos d
  have h8 : 2 ^ (d + 3) = 2 ^ d * 8 := by
    rw [Nat.pow_add 2 d 3]
  have hlt2 : 2 < 2 ^ (d + 3) := by
    rw [h8]
    omega
  rw [Nat.mod_eq_of_lt hlt2]
  intro heq
  have hkk : 2 ≤ k * k := by
    have h4 : 2 * 2 ≤ k * k := Nat.mul_le_mul hk hk
    omega
  have hdvd_a : 4 ∣ (2 ^ k) ^ k := by
    rw [← Nat.pow_mul]
    exact two_pow_dvd_of_le hkk
  have hdvd_n : 4 ∣ 2 ^ (d + 3) := ⟨2 ^ d * 2, by rw [h8]; omega⟩
  have hdivmod := Nat.mod_add_div ((2 ^ k) ^ k) (2 ^ (d + 3))
  generalize ((2 ^ k) ^ k) / 2 ^ (d + 3) = Q at hdivmod
  rw [heq] at hdivmod
  rcases hdvd_a with ⟨qa, hqa⟩
  rcases hdvd_n with ⟨qn, hqn⟩
  rw [hqa, hqn] at hdivmod
  have hassoc : (4 * qn) * Q = 4 * (qn * Q) := Nat.mul_assoc 4 qn Q
  rw [hassoc] at hdivmod
  omega

def henselKlein4VendiGateBps
    (soundnessBps sybilCollapseBps vendiVs1Bps stemGuardBps openPrCount : Int) : Int :=
  if soundnessBps < 0 ∨ soundnessBps > 10000 ∨
     sybilCollapseBps < 0 ∨ sybilCollapseBps > 10000 ∨
     vendiVs1Bps < 0 ∨ vendiVs1Bps > 10000 ∨
     stemGuardBps < 0 ∨ stemGuardBps > 10000 ∨
     openPrCount < 0 ∨ openPrCount > 10000 then
    -31000
  else if openPrCount > 0 ∨ soundnessBps < 10000 ∨ stemGuardBps < 10000 then
    0
  else
    (35 * soundnessBps + 30 * vendiVs1Bps + 20 * sybilCollapseBps + 15 * stemGuardBps) / 100

theorem gate_fail_closed_of_open_pr
    (s c v g p : Int)
    (hs : 0 ≤ s ∧ s ≤ 10000) (hc : 0 ≤ c ∧ c ≤ 10000)
    (hv : 0 ≤ v ∧ v ≤ 10000) (hg : 0 ≤ g ∧ g ≤ 10000)
    (hp : 1 ≤ p ∧ p ≤ 10000) :
    henselKlein4VendiGateBps s c v g p = 0 := by
  unfold henselKlein4VendiGateBps
  split <;> omega

theorem gate_fail_closed_of_unsound_or_unguarded
    (s c v g p : Int)
    (hs : 0 ≤ s ∧ s ≤ 10000) (hc : 0 ≤ c ∧ c ≤ 10000)
    (hv : 0 ≤ v ∧ v ≤ 10000) (hg : 0 ≤ g ∧ g ≤ 10000)
    (hp : 0 ≤ p ∧ p ≤ 10000)
    (hbad : s < 10000 ∨ g < 10000) :
    henselKlein4VendiGateBps s c v g p = 0 := by
  unfold henselKlein4VendiGateBps
  split <;> omega

theorem gate_valid_bounds
    (s c v g p : Int)
    (hs : 0 ≤ s ∧ s ≤ 10000) (hc : 0 ≤ c ∧ c ≤ 10000)
    (hv : 0 ≤ v ∧ v ≤ 10000) (hg : 0 ≤ g ∧ g ≤ 10000)
    (hp : 0 ≤ p ∧ p ≤ 10000) :
    0 ≤ henselKlein4VendiGateBps s c v g p ∧ henselKlein4VendiGateBps s c v g p ≤ 10000 := by
  unfold henselKlein4VendiGateBps
  split
  · omega
  · split <;> omega

theorem gate_monotone_in_vendi_and_sybil
    (c1 c2 v1 v2 : Int)
    (_hc1 : 0 ≤ c1 ∧ c1 ≤ 10000) (hc2 : 0 ≤ c2 ∧ c2 ≤ 10000)
    (_hv1 : 0 ≤ v1 ∧ v1 ≤ 10000) (hv2 : 0 ≤ v2 ∧ v2 ≤ 10000)
    (hle_c : c1 ≤ c2) (hle_v : v1 ≤ v2) :
    henselKlein4VendiGateBps 10000 c1 v1 10000 0 ≤
      henselKlein4VendiGateBps 10000 c2 v2 10000 0 := by
  unfold henselKlein4VendiGateBps
  split
  · omega
  · split <;> omega

end Konu4HenselKlein4BitvecSoundness

#print axioms Konu4HenselKlein4BitvecSoundness.exists_two_pow_add_three_mul_add_one_of_odd
#print axioms Konu4HenselKlein4BitvecSoundness.klein_four_sq_mod_two_pow_iff
#print axioms Konu4HenselKlein4BitvecSoundness.mpw_eq_self_of_sq_eq_one
#print axioms Konu4HenselKlein4BitvecSoundness.mpw_sq_eq_self_of_pow_four_eq_one
#print axioms Konu4HenselKlein4BitvecSoundness.sharp_hensel_monoid_order
#print axioms Konu4HenselKlein4BitvecSoundness.two_pow_mod_stem_cycle_eq
#print axioms Konu4HenselKlein4BitvecSoundness.two_pow_mod_stem_barrier_at_pred
#print axioms Konu4HenselKlein4BitvecSoundness.unsound_odd_pow_involution_on_even_base
#print axioms Konu4HenselKlein4BitvecSoundness.gate_fail_closed_of_open_pr
#print axioms Konu4HenselKlein4BitvecSoundness.gate_fail_closed_of_unsound_or_unguarded
#print axioms Konu4HenselKlein4BitvecSoundness.gate_valid_bounds
#print axioms Konu4HenselKlein4BitvecSoundness.gate_monotone_in_vendi_and_sybil
