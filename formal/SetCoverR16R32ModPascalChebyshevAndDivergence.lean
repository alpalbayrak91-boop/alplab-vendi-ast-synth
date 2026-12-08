-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
-- SPDX-License-Identifier: MIT

/-!
# Set Cover X_{h,R} (R=16, R=32, and General R=2^m) Mod-2^(m+2) Palindromic Pascal Slice,
# Chebyshev-Squaring OGF, Corank Additivity, and Characteristic-2 Divergence Proof

Pure-Init Lean 4.36.0 formalization for KONU-4-ONCU-ARGE-VITRIN (Ozel Direktif 3,
account fsporkulubu9@gmail.com, 2026-12-07 UTC, cost 0.0000 USD).

Strict Proof Hygiene:
- Zero imports (Pure-Init kernel)
- Zero `sorry`, zero `decide`, zero `native_decide`, zero `omega`, zero `set_option`
- Zero ASCII-36 characters
- Compiles cleanly under `lean --trust=0 -DwarningAsError=true`
-/

namespace SetCoverR16R32GeneralPow2

/-! ## Part I: Pure-Init Dyadic Arithmetic & General R = 2^m 2-Adic Kernel Laws -/

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

def predPow2 : Nat → Nat
  | 0 => 0
  | n + 1 => 2 * predPow2 n + 1

def isEven : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n + 2 => isEven n

def mod2 : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => mod2 n

def div2 : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => div2 n + 1

def divPow2 : Nat → Nat → Nat
  | 0, s => s
  | m + 1, s => divPow2 m (div2 s)

def modPow2 : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, s => 2 * modPow2 m (div2 s) + mod2 s

def nuPow2 (m s : Nat) : Nat := isEven (divPow2 m s)

def isZeroMod4 : Nat → Nat
  | 0 => 1
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | n + 4 => isZeroMod4 n

private theorem interleave4 (A B C D : Nat) : (A + B) + (C + D) = (A + C) + (B + D) := by
  rw [Nat.add_assoc A B (C + D), ← Nat.add_assoc B C D, Nat.add_comm B C,
      Nat.add_assoc C B D, ← Nat.add_assoc A C (B + D)]

private theorem two_mul_eq_add (x : Nat) : 2 * x = x + x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    show 2 * x + 2 = (x + 1) + (x + 1)
    rw [ih, Nat.succ_add x (x + 1)]
    rfl

private theorem predPow2_succ (m : Nat) : predPow2 m + 1 = pow2 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    show (2 * predPow2 m + 1) + 1 = 2 * pow2 m
    have h2 : (2 * predPow2 m + 1) + 1 = 2 * (predPow2 m + 1) := by
      rw [Nat.mul_add 2 (predPow2 m) 1, Nat.mul_one]
    rw [h2, ih]

private theorem pow2_pos (m : Nat) : 1 ≤ pow2 m := by
  rw [← predPow2_succ m, Nat.add_comm (predPow2 m) 1]
  exact Nat.le_add_right 1 (predPow2 m)

private theorem le_exists_add {a b : Nat} (h : a ≤ b) : ∃ d, a + d = b := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    rcases ih with ⟨d, hd⟩
    exact ⟨d + 1, congrArg Nat.succ hd⟩

private theorem add_sub_self_left (a d : Nat) : (a + d) - a = d := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.sub_zero]
  | succ a ih => rw [Nat.succ_add, Nat.succ_sub_succ, ih]

private theorem sub_self_eq_zero (a : Nat) : a - a = 0 := by
  have h := add_sub_self_left a 0
  rw [Nat.add_zero] at h
  exact h

private theorem add_sub_add_left (a x y : Nat) : (a + x) - (a + y) = x - y := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.zero_add]
  | succ a ih => rw [Nat.succ_add, Nat.succ_add, Nat.succ_sub_succ, ih]

private theorem succ_sub_le {c s : Nat} (h : s ≤ c) : (c + 1) - s = (c - s) + 1 := by
  rcases le_exists_add h with ⟨d, hd⟩
  rw [← hd, Nat.add_assoc s d 1, add_sub_self_left s (d + 1), add_sub_self_left s d]

theorem isEven_add_succ_eq_one : ∀ (n : Nat), isEven n + isEven (n + 1) = 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => isEven_add_succ_eq_one n

theorem isEven_add_two (n : Nat) : isEven (n + 2) = isEven n := rfl

private theorem isEven_add_two_mul (s d : Nat) : isEven (s + 2 * d) = isEven s := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show isEven ((s + 2 * d) + 2) = isEven s
    exact ih

theorem div2_double (q : Nat) : div2 (2 * q) = q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    show div2 (2 * q + 2) = q + 1
    exact congrArg Nat.succ ih

theorem div2_double_add_one (q : Nat) : div2 (2 * q + 1) = q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    show div2 ((2 * q + 1) + 2) = q + 1
    exact congrArg Nat.succ ih

theorem div2_add_double (s d : Nat) : div2 (s + 2 * d) = div2 s + d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    show div2 ((s + 2 * d) + 2) = div2 s + d + 1
    exact congrArg Nat.succ ih

private theorem even_or_odd : ∀ (n : Nat), (∃ q, n = 2 * q) ∨ (∃ q, n = 2 * q + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | 1 => Or.inr ⟨0, rfl⟩
  | n + 2 =>
    match even_or_odd n with
    | Or.inl ⟨q, hq⟩ => Or.inl ⟨q + 1, congrArg (fun x => x + 2) hq⟩
    | Or.inr ⟨q, hq⟩ => Or.inr ⟨q + 1, congrArg (fun x => x + 2) hq⟩

private theorem div2_mul_two_add_mod2 : ∀ (n : Nat), 2 * div2 n + mod2 n = n
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    show 2 * (div2 k + 1) + mod2 k = k + 2
    rw [Nat.mul_add 2 (div2 k) 1, Nat.mul_one,
        Nat.add_assoc (2 * div2 k) 2 (mod2 k),
        Nat.add_comm 2 (mod2 k),
        ← Nat.add_assoc (2 * div2 k) (mod2 k) 2,
        div2_mul_two_add_mod2 k]

private theorem mod2_lt_two : ∀ (n : Nat), mod2 n < 2
  | 0 => Nat.zero_lt_succ 1
  | 1 => Nat.lt_succ_self 1
  | n + 2 => mod2_lt_two n

private theorem div2_lt_of_lt_double : ∀ (s b : Nat), s < 2 * b → div2 s < b
  | 0, 0, h => False.elim (Nat.not_lt_zero 0 h)
  | 0, b + 1, _ => Nat.zero_lt_succ b
  | 1, 0, h => False.elim (Nat.not_lt_zero 1 h)
  | 1, b + 1, _ => Nat.zero_lt_succ b
  | s + 2, 0, h => False.elim (Nat.not_lt_zero (s + 2) h)
  | s + 2, b + 1, h =>
    have hs : s < 2 * b := Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ h)
    Nat.succ_lt_succ (div2_lt_of_lt_double s b hs)

theorem divPow2_add_pow2 (m s : Nat) : divPow2 m (s + pow2 m) = divPow2 m s + 1 := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    show divPow2 m (div2 (s + 2 * pow2 m)) = divPow2 m (div2 s) + 1
    rw [div2_add_double s (pow2 m)]
    exact ih (div2 s)

theorem divPow2_add_pow2_mul (m s q : Nat) : divPow2 m (s + pow2 m * q) = divPow2 m s + q := by
  induction q with
  | zero => rw [Nat.mul_zero, Nat.add_zero, Nat.add_zero]
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc s (pow2 m * q) (pow2 m),
        divPow2_add_pow2 m (s + pow2 m * q), ih, Nat.add_assoc]

theorem divPow2_eq_zero_of_lt (m : Nat) : ∀ (s : Nat), s < pow2 m → divPow2 m s = 0 := by
  induction m with
  | zero =>
    intro s hs
    cases s with
    | zero => rfl
    | succ s => exact False.elim (Nat.not_lt_zero s (Nat.lt_of_succ_lt_succ hs))
  | succ m ih =>
    intro s hs
    exact ih (div2 s) (div2_lt_of_lt_double s (pow2 m) hs)

private theorem divPow2_mul_add_modPow2 (m s : Nat) :
    pow2 m * divPow2 m s + modPow2 m s = s := by
  induction m generalizing s with
  | zero =>
    show 1 * s + 0 = s
    rw [Nat.one_mul, Nat.add_zero]
  | succ m ih =>
    show (2 * pow2 m) * divPow2 m (div2 s) + (2 * modPow2 m (div2 s) + mod2 s) = s
    rw [Nat.mul_assoc 2 (pow2 m) (divPow2 m (div2 s)),
        ← Nat.add_assoc (2 * (pow2 m * divPow2 m (div2 s))) (2 * modPow2 m (div2 s)) (mod2 s),
        ← Nat.mul_add 2 (pow2 m * divPow2 m (div2 s)) (modPow2 m (div2 s)),
        ih (div2 s),
        div2_mul_two_add_mod2 s]

private theorem modPow2_lt_pow2 (m s : Nat) : modPow2 m s < pow2 m := by
  induction m generalizing s with
  | zero => exact Nat.zero_lt_succ 0
  | succ m ih =>
    show 2 * modPow2 m (div2 s) + mod2 s < 2 * pow2 m
    have h1 : modPow2 m (div2 s) + 1 ≤ pow2 m := ih (div2 s)
    have h2 : 2 * modPow2 m (div2 s) + mod2 s < 2 * modPow2 m (div2 s) + 2 :=
      Nat.add_lt_add_left (mod2_lt_two s) (2 * modPow2 m (div2 s))
    have h3 : 2 * (modPow2 m (div2 s) + 1) ≤ 2 * pow2 m := Nat.mul_le_mul_left 2 h1
    rw [Nat.mul_add 2 (modPow2 m (div2 s)) 1, Nat.mul_one] at h3
    exact Nat.lt_of_lt_of_le h2 h3

theorem nuPow2_pair_constancy (m q : Nat) :
    nuPow2 (m + 1) (2 * q) = nuPow2 m q ∧ nuPow2 (m + 1) (2 * q + 1) = nuPow2 m q := by
  constructor
  · show isEven (divPow2 m (div2 (2 * q))) = nuPow2 m q
    rw [div2_double q]
    rfl
  · show isEven (divPow2 m (div2 (2 * q + 1))) = nuPow2 m q
    rw [div2_double_add_one q]
    rfl

theorem nuPow2_half_period_complement (m s : Nat) :
    nuPow2 m s + nuPow2 m (s + pow2 m) = 1 := by
  unfold nuPow2
  rw [divPow2_add_pow2 m s]
  exact isEven_add_succ_eq_one (divPow2 m s)

theorem nuPow2_period_double_pow2 (m s : Nat) :
    nuPow2 m (s + pow2 (m + 1)) = nuPow2 m s := by
  unfold nuPow2
  have h_pow : pow2 (m + 1) = pow2 m + pow2 m := two_mul_eq_add (pow2 m)
  rw [h_pow, ← Nat.add_assoc s (pow2 m) (pow2 m),
      divPow2_add_pow2 m (s + pow2 m), divPow2_add_pow2 m s]
  rfl

theorem nuPow2_eq_one_before_pow2 (m s : Nat) (h : s < pow2 m) : nuPow2 m s = 1 := by
  unfold nuPow2
  rw [divPow2_eq_zero_of_lt m s h]
  rfl

theorem nuPow2_eq_zero_second_half (m t : Nat) (h : t < pow2 m) :
    nuPow2 m (pow2 m + t) = 0 := by
  have hcomp := nuPow2_half_period_complement m t
  rw [nuPow2_eq_one_before_pow2 m t h, Nat.add_comm t (pow2 m)] at hcomp
  exact Nat.add_left_cancel (hcomp.trans (Nat.add_zero 1).symm)

theorem r16_r32_dyadic_period_and_complement (s : Nat) :
    nuPow2 4 s + nuPow2 4 (s + 16) = 1 ∧
    nuPow2 4 (s + 32) = nuPow2 4 s ∧
    nuPow2 5 s + nuPow2 5 (s + 32) = 1 ∧
    nuPow2 5 (s + 64) = nuPow2 5 s :=
  ⟨nuPow2_half_period_complement 4 s,
   nuPow2_period_double_pow2 4 s,
   nuPow2_half_period_complement 5 s,
   nuPow2_period_double_pow2 5 s⟩

/-! ## Part II: Even-Threshold Corank Additivity & Odd-Gap Nullity Doubling -/

theorem even_threshold_active_corank_additivity
    {ncA ncB rkA rkB : Nat} (ha : rkA ≤ ncA) (hb : rkB ≤ ncB) :
    (ncA + ncB) - (rkA + rkB) = (ncA - rkA) + (ncB - rkB) := by
  rcases le_exists_add ha with ⟨cA, hcA⟩
  rcases le_exists_add hb with ⟨cB, hcB⟩
  rw [← hcA, ← hcB, interleave4 rkA cA rkB cB,
      add_sub_self_left (rkA + rkB) (cA + cB),
      add_sub_self_left rkA cA,
      add_sub_self_left rkB cB]

theorem odd_gap_full_nullity_doubling {h rk : Nat} (hle : rk ≤ pow2 h) :
    pow2 (h + 1) - 2 * rk = 2 * (pow2 h - rk) := by
  rcases le_exists_add hle with ⟨c, hc⟩
  show 2 * pow2 h - 2 * rk = 2 * (pow2 h - rk)
  rw [← hc, Nat.mul_add 2 rk c, add_sub_self_left (2 * rk) (2 * c), add_sub_self_left rk c]

theorem even_threshold_full_nullity_additivity
    {h rkA rkB : Nat} (ha : rkA ≤ pow2 h) (hb : rkB ≤ pow2 h) :
    pow2 (h + 1) - (rkA + rkB) = (pow2 h - rkA) + (pow2 h - rkB) := by
  have h_pow : pow2 (h + 1) = pow2 h + pow2 h := two_mul_eq_add (pow2 h)
  rw [h_pow]
  exact even_threshold_active_corank_additivity ha hb

/-! ## Part III: Binomial Sums, Universal 2-Adic Divergence, and Mod-2^(m+2) Palindromic Pascal Slice -/

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, j + 1 => binom n (j + 1) + binom n j

def sumCount (f : Nat → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | c + 1 => sumCount f start c + f (start + c)

def sumBinomUpTo (n k : Nat) : Nat := sumCount (fun j => binom n j) 0 (k + 1)

def rankDyadicPow2 (m k : Nat) : Nat :=
  sumCount (fun s => nuPow2 m s * binom (pow2 m + 2 * k + 1) (k - s)) 0 (k + 1)

def qRankPow2 (m k : Nat) : Nat :=
  sumCount (fun s => binom (pow2 m + 2 * k + 1) (k - s)) 0 (k + 1)

private theorem binom_zero_right (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

private theorem binom_gt_eq_zero : ∀ (n d : Nat), binom n (n + d + 1) = 0
  | 0, _ => rfl
  | n + 1, d => by
    have h1 : (n + 1) + d + 1 = (n + (d + 1) + 1) := by
      rw [Nat.succ_add n d, ← Nat.add_succ n d]
    rw [h1]
    show binom n (n + (d + 1) + 1) + binom n (n + (d + 1)) = 0
    have h2 : n + (d + 1) = n + d + 1 := (Nat.add_assoc n d 1).symm
    rw [binom_gt_eq_zero n (d + 1), h2, binom_gt_eq_zero n d]

private theorem binom_succ_self (n : Nat) : binom n (n + 1) = 0 := by
  have h := binom_gt_eq_zero n 0
  rw [Nat.add_zero] at h
  exact h

private theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show binom n (n + 1) + binom n n = 1
    rw [binom_succ_self n, Nat.zero_add, ih]

private theorem binom_one_right (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show binom n 1 + binom n 0 = n + 1
    rw [ih, binom_zero_right n]

private theorem binom_symm : ∀ (N a b : Nat), a + b = N → binom N a = binom N b
  | 0, 0, 0, _ => rfl
  | 0, _ + 1, _, h => False.elim (Nat.noConfusion (Nat.succ_add _ _ ▸ h))
  | 0, 0, _ + 1, h => False.elim (Nat.noConfusion h)
  | N + 1, 0, b, h => by
    rw [Nat.zero_add] at h
    rw [h, binom_zero_right (N + 1), binom_self (N + 1)]
  | N + 1, a + 1, 0, h => by
    rw [Nat.add_zero] at h
    rw [h, binom_self (N + 1), binom_zero_right (N + 1)]
  | N + 1, a + 1, b + 1, h => by
    have hab1 : (a + 1) + b = N := Nat.succ.inj h
    have hab2 : a + (b + 1) = N := by
      rw [Nat.succ_add a b] at hab1
      rw [Nat.add_succ a b]
      exact hab1
    show binom N (a + 1) + binom N a = binom N (b + 1) + binom N b
    rw [binom_symm N (a + 1) b hab1, binom_symm N a (b + 1) hab2, Nat.add_comm]

private theorem sumCount_append (f : Nat → Nat) (start a : Nat) :
    ∀ (b : Nat), sumCount f start (a + b) = sumCount f start a + sumCount f (start + a) b
  | 0 => by rw [Nat.add_zero]; rfl
  | b + 1 => by
    show sumCount f start (a + b) + f (start + (a + b)) =
      sumCount f start a + (sumCount f (start + a) b + f ((start + a) + b))
    rw [sumCount_append f start a b, Nat.add_assoc start a b, Nat.add_assoc]

private theorem sumCount_congr {f g : Nat → Nat} {start c : Nat}
    (h : ∀ i, i < c → f (start + i) = g (start + i)) :
    sumCount f start c = sumCount g start c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    show sumCount f start c + f (start + c) = sumCount g start c + g (start + c)
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h c (Nat.lt_succ_self c)]

private theorem sumCount_eq_zero {f : Nat → Nat} {start c : Nat}
    (h : ∀ i, i < c → f (start + i) = 0) : sumCount f start c = 0 := by
  induction c with
  | zero => rfl
  | succ c ih =>
    show sumCount f start c + f (start + c) = 0
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h c (Nat.lt_succ_self c)]

private theorem sumCount_add (f g : Nat → Nat) (start c : Nat) :
    sumCount (fun i => f i + g i) start c = sumCount f start c + sumCount g start c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    show sumCount (fun i => f i + g i) start c + (f (start + c) + g (start + c)) =
      (sumCount f start c + f (start + c)) + (sumCount g start c + g (start + c))
    rw [ih, interleave4]

private theorem sumCount_shift_zero (f : Nat → Nat) (a c : Nat) :
    sumCount f a c = sumCount (fun i => f (a + i)) 0 c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    show sumCount f a c + f (a + c) = sumCount (fun i => f (a + i)) 0 c + f (a + (0 + c))
    rw [ih, Nat.zero_add]

private theorem sumCount_rev (f : Nat → Nat) :
    ∀ (n : Nat), sumCount (fun i => f (n - i)) 0 (n + 1) = sumCount f 0 (n + 1)
  | 0 => rfl
  | n + 1 => by
    have hsplit := sumCount_append (fun i => f ((n + 1) - i)) 0 1 (n + 1)
    have hhead : sumCount (fun i => f ((n + 1) - i)) 0 1 = f (n + 1) := by
      show 0 + f ((n + 1) - 0) = f (n + 1)
      rw [Nat.zero_add, Nat.sub_zero]
    have htail : sumCount (fun i => f ((n + 1) - i)) 1 (n + 1) =
        sumCount (fun j => f (n - j)) 0 (n + 1) := by
      rw [sumCount_shift_zero]
      apply sumCount_congr
      intro j _
      rw [Nat.zero_add, Nat.add_comm 1 j, Nat.succ_sub_succ]
    have h1 : 1 + (n + 1) = (n + 1) + 1 := Nat.add_comm 1 (n + 1)
    rw [h1, Nat.zero_add] at hsplit
    rw [hsplit, hhead, htail, sumCount_rev f n, Nat.add_comm (f (n + 1))]
    show sumCount f 0 (n + 1) + f (n + 1) = sumCount f 0 (n + 1) + f (0 + (n + 1))
    rw [Nat.zero_add]

theorem rankDyadicPow2_eq_qRank_before_pow2 (m k : Nat) (hk : k < pow2 m) :
    rankDyadicPow2 m k = qRankPow2 m k := by
  unfold rankDyadicPow2 qRankPow2
  apply sumCount_congr
  intro s hs
  rw [Nat.zero_add]
  have hs_le : s ≤ k := Nat.le_of_lt_succ hs
  have hs_lt : s < pow2 m := Nat.lt_of_le_of_lt hs_le hk
  rw [nuPow2_eq_one_before_pow2 m s hs_lt, Nat.one_mul]

theorem window_divergence_drop_law (m t : Nat) (ht : t < pow2 m) :
    rankDyadicPow2 m (pow2 m + t) + sumBinomUpTo (3 * pow2 m + 2 * t + 1) t =
      qRankPow2 m (pow2 m + t) := by
  unfold rankDyadicPow2 qRankPow2
  have hlen : pow2 m + t + 1 = pow2 m + (t + 1) := Nat.add_assoc (pow2 m) t 1
  rw [hlen,
      sumCount_append _ 0 (pow2 m) (t + 1),
      sumCount_append _ 0 (pow2 m) (t + 1)]
  have h_first :
      sumCount (fun s => nuPow2 m s * binom (pow2 m + 2 * (pow2 m + t) + 1) (pow2 m + t - s)) 0 (pow2 m) =
      sumCount (fun s => binom (pow2 m + 2 * (pow2 m + t) + 1) (pow2 m + t - s)) 0 (pow2 m) := by
    apply sumCount_congr
    intro s hs
    rw [Nat.zero_add, nuPow2_eq_one_before_pow2 m s hs, Nat.one_mul]
  have h_second_zero :
      sumCount (fun s => nuPow2 m s * binom (pow2 m + 2 * (pow2 m + t) + 1) (pow2 m + t - s)) (0 + pow2 m) (t + 1) = 0 := by
    apply sumCount_eq_zero
    intro j hj
    rw [Nat.zero_add]
    have hj_le : j ≤ t := Nat.le_of_lt_succ hj
    have hj_lt : j < pow2 m := Nat.lt_of_le_of_lt hj_le ht
    rw [nuPow2_eq_zero_second_half m j hj_lt, Nat.zero_mul]
  rw [h_first, h_second_zero, Nat.add_zero]
  have hN : pow2 m + 2 * (pow2 m + t) + 1 = 3 * pow2 m + 2 * t + 1 := by
    rw [Nat.mul_add 2 (pow2 m) t, ← Nat.add_assoc (pow2 m) (2 * pow2 m) (2 * t)]
    have h3 : pow2 m + 2 * pow2 m = 3 * pow2 m := by
      have h12 : 1 * pow2 m + 2 * pow2 m = (1 + 2) * pow2 m := (Nat.add_mul 1 2 (pow2 m)).symm
      rw [Nat.one_mul] at h12
      exact h12
    rw [h3]
  have h_tail :
      sumCount (fun s => binom (pow2 m + 2 * (pow2 m + t) + 1) (pow2 m + t - s)) (0 + pow2 m) (t + 1) =
      sumBinomUpTo (3 * pow2 m + 2 * t + 1) t := by
    rw [hN, Nat.zero_add, sumCount_shift_zero]
    have hc : sumCount (fun i => binom (3 * pow2 m + 2 * t + 1) ((pow2 m + t) - (pow2 m + i))) 0 (t + 1) =
        sumCount (fun i => binom (3 * pow2 m + 2 * t + 1) (t - i)) 0 (t + 1) := by
      apply sumCount_congr
      intro i _
      rw [Nat.zero_add, add_sub_add_left (pow2 m) t i]
    rw [hc, sumCount_rev (fun j => binom (3 * pow2 m + 2 * t + 1) j) t]
    rfl
  rw [h_tail]

theorem first_divergence_drop_eq_one (m : Nat) :
    rankDyadicPow2 m (pow2 m) + 1 = qRankPow2 m (pow2 m) := by
  have h := window_divergence_drop_law m 0 (pow2_pos m)
  rw [Nat.add_zero] at h
  have hsb : sumBinomUpTo (3 * pow2 m + 2 * 0 + 1) 0 = 1 := by
    show 0 + binom (3 * pow2 m + 2 * 0 + 1) 0 = 1
    rw [Nat.zero_add, binom_zero_right]
  rw [hsb] at h
  exact h

theorem second_divergence_drop_eq_three_pow2_add_four (m' : Nat) :
    rankDyadicPow2 (m' + 1) (pow2 (m' + 1) + 1) + (3 * pow2 (m' + 1) + 4) =
      qRankPow2 (m' + 1) (pow2 (m' + 1) + 1) := by
  have h1lt : 1 < pow2 (m' + 1) := by
    show 1 < 2 * pow2 m'
    rw [two_mul_eq_add (pow2 m')]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self 1)
      (Nat.add_le_add (pow2_pos m') (pow2_pos m'))
  have h := window_divergence_drop_law (m' + 1) 1 h1lt
  have hsb : sumBinomUpTo (3 * pow2 (m' + 1) + 2 * 1 + 1) 1 = 3 * pow2 (m' + 1) + 4 := by
    show (0 + binom (3 * pow2 (m' + 1) + 3) 0) + binom (3 * pow2 (m' + 1) + 3) 1 =
      3 * pow2 (m' + 1) + 4
    rw [Nat.zero_add, binom_zero_right, binom_one_right,
        Nat.add_comm 1 (3 * pow2 (m' + 1) + 3)]
  rw [hsb] at h
  exact h

/-! ### Universal Mod-2^(m+2) Palindromic Pascal Slice Equivalence (`m = m' + 1 >= 1`) -/

def chiBlock (m x : Nat) : Nat := isZeroMod4 (divPow2 m x)
def chiSlice (m x : Nat) : Nat := isEven x * chiBlock m x
def pred4R (m : Nat) : Nat := predPow2 (m + 2)
def pascalIdx (m k j : Nat) : Nat := k + pred4R m * j

def modPascalSlice (m k : Nat) : Nat :=
  sumCount (fun j => chiSlice m (pascalIdx m k j) * binom (2 * k + pow2 m + 2) j)
    0 (2 * k + pow2 m + 3)

private theorem pred4R_succ (m : Nat) : pred4R m + 1 = pow2 (m + 2) :=
  predPow2_succ (m + 2)

private theorem pow2_add2 (m : Nat) : pow2 (m + 2) = pow2 m * 4 := by
  show 2 * (2 * pow2 m) = pow2 m * 4
  rw [← Nat.mul_assoc 2 2 (pow2 m), Nat.mul_comm (2 * 2) (pow2 m)]

private theorem isZeroMod4_add_four_mul (x M : Nat) : isZeroMod4 (x + 4 * M) = isZeroMod4 x := by
  induction M with
  | zero => rw [Nat.mul_zero, Nat.add_zero]
  | succ M ih =>
    show isZeroMod4 ((x + 4 * M) + 4) = isZeroMod4 x
    exact ih

private theorem isZeroMod4_fold_complement :
    ∀ (q : Nat), isZeroMod4 q + isZeroMod4 (2 + 3 * q) = isEven q
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl
  | q + 4 => by
    have h3 : 2 + 3 * (q + 4) = (2 + 3 * q) + 4 * 3 := by
      rw [Nat.mul_add 3 q 4, ← Nat.add_assoc 2 (3 * q) (3 * 4)]
    show isZeroMod4 q + isZeroMod4 (2 + 3 * (q + 4)) = isEven q
    rw [h3, isZeroMod4_add_four_mul (2 + 3 * q) 3]
    exact isZeroMod4_fold_complement q

theorem chiBlock_period_pow2_add2_mul (m x M : Nat) :
    chiBlock m (x + pow2 (m + 2) * M) = chiBlock m x := by
  unfold chiBlock
  rw [pow2_add2 m, Nat.mul_assoc (pow2 m) 4 M,
      divPow2_add_pow2_mul m x (4 * M), isZeroMod4_add_four_mul]

theorem chiBlock_period_pow2_add2 (m x : Nat) :
    chiBlock m (x + pow2 (m + 2)) = chiBlock m x := by
  have h := chiBlock_period_pow2_add2_mul m x 1
  rw [Nat.mul_one] at h
  exact h

theorem chiSlice_period_pow2_add2 (m x : Nat) :
    chiSlice m (x + pow2 (m + 2)) = chiSlice m x := by
  unfold chiSlice
  have he : isEven (x + pow2 (m + 2)) = isEven x := isEven_add_two_mul x (pow2 (m + 1))
  rw [he, chiBlock_period_pow2_add2 m x]

theorem chiSlice_adjacent_merge (m' y : Nat) :
    chiSlice (m' + 1) y + chiSlice (m' + 1) (y + 1) = chiBlock (m' + 1) (y + 1) := by
  cases even_or_odd y with
  | inl he =>
    rcases he with ⟨q, hq⟩
    rw [hq]
    have he0 : isEven (2 * q) = 1 := by
      have h0 := isEven_add_two_mul 0 q
      rw [Nat.zero_add] at h0
      exact h0
    have he1 : isEven (2 * q + 1) = 0 := by
      rw [Nat.add_comm (2 * q) 1]
      exact isEven_add_two_mul 1 q
    show isEven (2 * q) * isZeroMod4 (divPow2 m' (div2 (2 * q))) +
        isEven (2 * q + 1) * isZeroMod4 (divPow2 m' (div2 (2 * q + 1))) =
      isZeroMod4 (divPow2 m' (div2 (2 * q + 1)))
    rw [he0, he1, div2_double q, div2_double_add_one q,
        Nat.one_mul, Nat.zero_mul, Nat.add_zero]
  | inr ho =>
    rcases ho with ⟨q, hq⟩
    rw [hq]
    have ho0 : isEven (2 * q + 1) = 0 := by
      rw [Nat.add_comm (2 * q) 1]
      exact isEven_add_two_mul 1 q
    have ho1 : isEven ((2 * q + 1) + 1) = 1 := by
      show isEven (2 * q + 2) = 1
      have h1 : 2 * q + 2 = 0 + 2 * (q + 1) := by
        rw [Nat.zero_add, Nat.mul_add 2 q 1, Nat.mul_one]
      rw [h1, isEven_add_two_mul 0 (q + 1)]
      rfl
    show isEven (2 * q + 1) * chiBlock (m' + 1) (2 * q + 1) +
        isEven ((2 * q + 1) + 1) * chiBlock (m' + 1) ((2 * q + 1) + 1) =
      chiBlock (m' + 1) ((2 * q + 1) + 1)
    rw [ho0, ho1, Nat.zero_mul, Nat.one_mul, Nat.zero_add]

private theorem pascalIdx_step (m k i : Nat) :
    pascalIdx m k (i + 1) + 1 = pascalIdx m k i + pow2 (m + 2) := by
  unfold pascalIdx
  rw [Nat.mul_succ (pred4R m) i,
      ← Nat.add_assoc k (pred4R m * i) (pred4R m),
      Nat.add_assoc (k + pred4R m * i) (pred4R m) 1,
      pred4R_succ m]

private theorem chiSlice_pascalIdx_pair (m' k i : Nat) :
    chiSlice (m' + 1) (pascalIdx (m' + 1) k i) +
      chiSlice (m' + 1) (pascalIdx (m' + 1) k (i + 1)) =
    chiBlock (m' + 1) (pascalIdx (m' + 1) k i) := by
  rw [← chiSlice_period_pow2_add2 (m' + 1) (pascalIdx (m' + 1) k i),
      ← pascalIdx_step (m' + 1) k i,
      Nat.add_comm,
      chiSlice_adjacent_merge m' (pascalIdx (m' + 1) k (i + 1)),
      pascalIdx_step (m' + 1) k i,
      chiBlock_period_pow2_add2 (m' + 1) (pascalIdx (m' + 1) k i)]

private theorem sum_binom_pascal_step_aux (g : Nat → Nat) (N : Nat) :
    ∀ (c : Nat),
      sumCount (fun j => g j * binom (N + 1) j) 0 (c + 1) =
        sumCount (fun i => (g i + g (i + 1)) * binom N i) 0 c + g c * binom N c
  | 0 => by
    show 0 + g (0 + 0) * binom (N + 1) (0 + 0) = 0 + g 0 * binom N 0
    rw [Nat.add_zero, binom_zero_right (N + 1), binom_zero_right N]
  | c + 1 => by
    show sumCount (fun j => g j * binom (N + 1) j) 0 (c + 1) +
        g (0 + (c + 1)) * binom (N + 1) (0 + (c + 1)) =
      (sumCount (fun i => (g i + g (i + 1)) * binom N i) 0 c +
        (g (0 + c) + g (0 + c + 1)) * binom N (0 + c)) + g (c + 1) * binom N (c + 1)
    rw [Nat.zero_add, Nat.zero_add]
    show sumCount (fun j => g j * binom (N + 1) j) 0 (c + 1) +
        g (c + 1) * (binom N (c + 1) + binom N c) =
      (sumCount (fun i => (g i + g (i + 1)) * binom N i) 0 c +
        (g c + g (c + 1)) * binom N c) + g (c + 1) * binom N (c + 1)
    rw [sum_binom_pascal_step_aux g N c,
        Nat.mul_add (g (c + 1)) (binom N (c + 1)) (binom N c),
        Nat.add_comm (g (c + 1) * binom N (c + 1)) (g (c + 1) * binom N c),
        ← Nat.add_assoc,
        Nat.add_assoc (sumCount _ 0 c) (g c * binom N c) (g (c + 1) * binom N c),
        ← Nat.add_mul (g c) (g (c + 1)) (binom N c)]

private theorem sum_binom_pascal_step (g : Nat → Nat) (N : Nat) :
    sumCount (fun j => g j * binom (N + 1) j) 0 (N + 2) =
      sumCount (fun i => (g i + g (i + 1)) * binom N i) 0 (N + 1) := by
  rw [sum_binom_pascal_step_aux g N (N + 1), binom_succ_self N, Nat.mul_zero, Nat.add_zero]

private theorem pascalIdx_cancel_left (m a b : Nat) :
    (a + b) + pred4R m * a = b + pow2 (m + 2) * a := by
  induction a with
  | zero => rw [Nat.zero_add, Nat.mul_zero, Nat.mul_zero, Nat.add_zero]
  | succ a ih =>
    have hs1 : (a + 1) + b = (a + b) + 1 := Nat.succ_add a b
    rw [hs1, Nat.mul_succ (pred4R m) a,
        interleave4 (a + b) 1 (pred4R m * a) (pred4R m),
        ih, Nat.add_comm 1 (pred4R m), pred4R_succ m,
        Nat.add_assoc b (pow2 (m + 2) * a) (pow2 (m + 2)),
        ← Nat.mul_succ (pow2 (m + 2)) a]

private theorem chiBlock_pascalIdx_left (m k s : Nat) (hs : s ≤ k) :
    chiBlock m (pascalIdx m k (k - s)) = chiBlock m s := by
  rcases le_exists_add hs with ⟨a, ha⟩
  have hks : k - s = a := by
    rw [← ha, add_sub_self_left s a]
  unfold pascalIdx
  rw [hks, ← ha, Nat.add_comm s a, pascalIdx_cancel_left m a s,
      chiBlock_period_pow2_add2_mul m s a]

private theorem chiBlock_pascalIdx_shift_k (m k d : Nat) :
    chiBlock m (pascalIdx m k (k + d)) = chiBlock m (pred4R m * d) := by
  unfold pascalIdx
  have hk0 := pascalIdx_cancel_left m k 0
  rw [Nat.add_zero, Nat.zero_add] at hk0
  rw [Nat.mul_add (pred4R m) k d, ← Nat.add_assoc k (pred4R m * k) (pred4R m * d),
      hk0, Nat.add_comm (pow2 (m + 2) * k) (pred4R m * d),
      chiBlock_period_pow2_add2_mul m (pred4R m * d) k]

private theorem pred4R_mul_lt_pow2 (m r u : Nat) (hru : (r + 1) + u = pow2 m) :
    pred4R m * (r + 1) = (u + pow2 m * 3) + pow2 (m + 2) * r := by
  apply Nat.add_right_cancel (m := r + 1)
  have lhs_eq : pred4R m * (r + 1) + (r + 1) = pow2 (m + 2) * (r + 1) := by
    have h1 : pred4R m * (r + 1) + 1 * (r + 1) = (pred4R m + 1) * (r + 1) :=
      (Nat.add_mul (pred4R m) 1 (r + 1)).symm
    rw [Nat.one_mul, pred4R_succ m] at h1
    exact h1
  rw [lhs_eq, Nat.mul_succ (pow2 (m + 2)) r]
  have h4 : pow2 (m + 2) = (u + pow2 m * 3) + (r + 1) := by
    have hrev : (u + pow2 m * 3) + (r + 1) = pow2 (m + 2) := by
      rw [Nat.add_comm u (pow2 m * 3), Nat.add_assoc (pow2 m * 3) u (r + 1),
          Nat.add_comm u (r + 1), hru, ← Nat.mul_succ (pow2 m) 3, ← pow2_add2 m]
    exact hrev.symm
  conv => lhs; rhs; rw [h4]
  rw [← Nat.add_assoc (pow2 (m + 2) * r) (u + pow2 m * 3) (r + 1),
      Nat.add_comm (pow2 (m + 2) * r) (u + pow2 m * 3)]

private theorem chiBlock_middle_zero (m k r : Nat) (hr : r < pow2 m) :
    chiBlock m (pascalIdx m k (k + (1 + r))) = 0 := by
  rw [chiBlock_pascalIdx_shift_k m k (1 + r), Nat.add_comm 1 r]
  rcases le_exists_add hr with ⟨u, hru⟩
  have hu_lt : u < pow2 m := by
    rw [← hru, Nat.add_comm (r + 1) u]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos r)
  rw [pred4R_mul_lt_pow2 m r u hru,
      chiBlock_period_pow2_add2_mul m (u + pow2 m * 3) r]
  unfold chiBlock
  rw [divPow2_add_pow2_mul m u 3, divPow2_eq_zero_of_lt m u hu_lt]
  rfl

private theorem pred4R_mul_right_wing_eq (m q r u : Nat) (hru : (r + 1) + u = pow2 m) :
    pred4R m * ((pow2 m + (r + 1)) + pow2 m * q) =
      (u + pow2 m * (2 + 3 * q)) +
        pow2 (m + 2) * ((predPow2 m + (r + 1)) + predPow2 m * q) := by
  let D := (pow2 m + (r + 1)) + pow2 m * q
  let E := (predPow2 m + (r + 1)) + predPow2 m * q
  show pred4R m * D = (u + pow2 m * (2 + 3 * q)) + pow2 (m + 2) * E
  apply Nat.add_right_cancel (m := pow2 m * (2 + q))
  have hDu : D + u = pow2 m * (2 + q) := by
    show ((pow2 m + (r + 1)) + pow2 m * q) + u = pow2 m * (2 + q)
    rw [Nat.add_assoc (pow2 m + (r + 1)) (pow2 m * q) u,
        Nat.add_comm (pow2 m * q) u,
        ← Nat.add_assoc (pow2 m + (r + 1)) u (pow2 m * q),
        Nat.add_assoc (pow2 m) (r + 1) u, hru]
    have h2p : pow2 m + pow2 m = pow2 m * 2 := by
      rw [Nat.mul_comm (pow2 m) 2]
      exact (two_mul_eq_add (pow2 m)).symm
    rw [h2p, ← Nat.mul_add (pow2 m) 2 q]
  have hDE : (1 + q) + E = D := by
    show (1 + q) + ((predPow2 m + (r + 1)) + predPow2 m * q) = (pow2 m + (r + 1)) + pow2 m * q
    rw [interleave4 1 q (predPow2 m + (r + 1)) (predPow2 m * q)]
    have hp1 : 1 + (predPow2 m + (r + 1)) = pow2 m + (r + 1) := by
      rw [← Nat.add_assoc 1 (predPow2 m) (r + 1), Nat.add_comm 1 (predPow2 m), predPow2_succ m]
    have hp2 : q + predPow2 m * q = pow2 m * q := by
      have hq1 : 1 * q + predPow2 m * q = (1 + predPow2 m) * q := (Nat.add_mul 1 (predPow2 m) q).symm
      rw [Nat.one_mul, Nat.add_comm 1 (predPow2 m), predPow2_succ m] at hq1
      exact hq1
    rw [hp1, hp2]
  have lhs_eq : pred4R m * D + pow2 m * (2 + q) = pow2 (m + 2) * D + u := by
    rw [← hDu, ← Nat.add_assoc (pred4R m * D) D u]
    have hd1 : pred4R m * D + 1 * D = (pred4R m + 1) * D := (Nat.add_mul (pred4R m) 1 D).symm
    rw [Nat.one_mul, pred4R_succ m] at hd1
    rw [hd1]
  rw [lhs_eq, ← hDE, Nat.mul_add (pow2 (m + 2)) (1 + q) E]
  have h4q : pow2 (m + 2) * (1 + q) = pow2 m * (2 + 3 * q) + pow2 m * (2 + q) := by
    rw [pow2_add2 m, Nat.mul_assoc (pow2 m) 4 (1 + q), ← Nat.mul_add (pow2 m) (2 + 3 * q) (2 + q)]
    have hlin : 4 * (1 + q) = (2 + 3 * q) + (2 + q) := by
      rw [Nat.mul_add 4 1 q, Nat.mul_one]
      have h31 : 4 * q = 3 * q + q := by
        have hq : (3 + 1) * q = 3 * q + 1 * q := Nat.add_mul 3 1 q
        rw [Nat.one_mul] at hq
        exact hq
      rw [h31]
      have h22 : 4 = 2 + 2 := rfl
      conv => lhs; rw [h22]
      exact interleave4 2 2 (3 * q) q
    rw [hlin]
  rw [h4q, Nat.add_comm (pow2 m * (2 + 3 * q) + pow2 m * (2 + q)) (pow2 (m + 2) * E),
      Nat.add_assoc (pow2 (m + 2) * E) _ u,
      Nat.add_assoc (pow2 m * (2 + 3 * q)) (pow2 m * (2 + q)) u,
      Nat.add_comm (pow2 m * (2 + q)) u,
      ← Nat.add_assoc (pow2 m * (2 + 3 * q)) u (pow2 m * (2 + q)),
      Nat.add_comm (pow2 m * (2 + 3 * q)) u,
      ← Nat.add_assoc (pow2 (m + 2) * E) (u + pow2 m * (2 + 3 * q)) (pow2 m * (2 + q)),
      Nat.add_comm (pow2 (m + 2) * E) (u + pow2 m * (2 + 3 * q))]

private theorem chiBlock_right_wing (m k s : Nat) :
    chiBlock m (pascalIdx m k (k + (pow2 m + 1 + s))) =
      isZeroMod4 (2 + 3 * divPow2 m s) := by
  rw [chiBlock_pascalIdx_shift_k m k (pow2 m + 1 + s)]
  let q := divPow2 m s
  let r := modPow2 m s
  have hdecomp : s = pow2 m * q + r := (divPow2_mul_add_modPow2 m s).symm
  have hr : r < pow2 m := modPow2_lt_pow2 m s
  rcases le_exists_add hr with ⟨u, hru⟩
  have hu_lt : u < pow2 m := by
    rw [← hru, Nat.add_comm (r + 1) u]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos r)
  have hsplit : pow2 m + 1 + s = (pow2 m + (r + 1)) + pow2 m * q := by
    rw [hdecomp, Nat.add_assoc (pow2 m) 1 (pow2 m * q + r),
        Nat.add_comm (pow2 m * q) r, ← Nat.add_assoc 1 r (pow2 m * q),
        Nat.add_comm 1 r, ← Nat.add_assoc (pow2 m) (r + 1) (pow2 m * q)]
  rw [hsplit, pred4R_mul_right_wing_eq m q r u hru,
      chiBlock_period_pow2_add2_mul m (u + pow2 m * (2 + 3 * q)) _]
  unfold chiBlock
  rw [divPow2_add_pow2_mul m u (2 + 3 * q), divPow2_eq_zero_of_lt m u hu_lt, Nat.zero_add]

private theorem row_split_len (k R : Nat) : (2 * k + R + 1) + 1 = ((k + 1) + R) + (k + 1) := by
  have h1 : (2 * k + R + 1) + 1 = 2 * k + (R + (1 + 1)) := by
    rw [Nat.add_assoc (2 * k) R 1, Nat.add_assoc (2 * k) (R + 1) 1, Nat.add_assoc R 1 1]
  have h2 : 2 * k + (R + (1 + 1)) = ((k + k) + (1 + 1)) + R := by
    rw [two_mul_eq_add k, Nat.add_comm R (1 + 1), ← Nat.add_assoc (k + k) (1 + 1) R]
  have h3 : ((k + k) + (1 + 1)) + R = ((k + 1) + R) + (k + 1) := by
    rw [interleave4 k k 1 1, Nat.add_assoc (k + 1) (k + 1) R]
    conv => lhs; rhs; rw [Nat.add_comm (k + 1) R]
    rw [← Nat.add_assoc (k + 1) R (k + 1)]
  exact h1.trans (h2.trans h3)

theorem modPascalSlice_eq_rankDyadicPow2 (m' k : Nat) :
    modPascalSlice (m' + 1) k = rankDyadicPow2 (m' + 1) k := by
  let m := m' + 1
  let R := pow2 m
  let N := 2 * k + R + 1
  let F := fun i => chiBlock m (pascalIdx m k i) * binom N i
  show sumCount (fun j => chiSlice m (pascalIdx m k j) * binom (N + 1) j) 0 (N + 2) =
    rankDyadicPow2 m k
  rw [sum_binom_pascal_step (fun j => chiSlice m (pascalIdx m k j)) N]
  have hpair :
      sumCount (fun i => (chiSlice m (pascalIdx m k i) + chiSlice m (pascalIdx m k (i + 1))) * binom N i) 0 (N + 1) =
      sumCount F 0 (N + 1) := by
    apply sumCount_congr
    intro i _
    rw [Nat.zero_add, chiSlice_pascalIdx_pair m' k i]
  rw [hpair, row_split_len k R,
      sumCount_append F 0 ((k + 1) + R) (k + 1),
      sumCount_append F 0 (k + 1) R,
      Nat.zero_add, Nat.zero_add]
  have h_mid : sumCount F (k + 1) R = 0 := by
    apply sumCount_eq_zero
    intro r hr
    have hkr : (k + 1) + r = k + (1 + r) := Nat.add_assoc k 1 r
    show chiBlock m (pascalIdx m k ((k + 1) + r)) * binom N ((k + 1) + r) = 0
    rw [hkr, chiBlock_middle_zero m k r hr, Nat.zero_mul]
  rw [h_mid, Nat.add_zero]
  have hNR : N = R + 2 * k + 1 := by
    show 2 * k + R + 1 = R + 2 * k + 1
    rw [Nat.add_comm (2 * k) R]
  have h_left :
      sumCount F 0 (k + 1) =
        sumCount (fun s => isZeroMod4 (divPow2 m s) * binom (R + 2 * k + 1) (k - s)) 0 (k + 1) := by
    rw [← sumCount_rev F k]
    apply sumCount_congr
    intro s hs
    rw [Nat.zero_add]
    show chiBlock m (pascalIdx m k (k - s)) * binom N (k - s) =
      isZeroMod4 (divPow2 m s) * binom (R + 2 * k + 1) (k - s)
    rw [chiBlock_pascalIdx_left m k s (Nat.le_of_lt_succ hs), hNR]
    rfl
  have h_right :
      sumCount F ((k + 1) + R) (k + 1) =
        sumCount (fun s => isZeroMod4 (2 + 3 * divPow2 m s) * binom (R + 2 * k + 1) (k - s)) 0 (k + 1) := by
    rw [sumCount_shift_zero]
    apply sumCount_congr
    intro s hs
    rw [Nat.zero_add]
    have hidx : ((k + 1) + R) + s = k + (R + 1 + s) := by
      rw [Nat.add_assoc k 1 R, Nat.add_comm 1 R, Nat.add_assoc k (R + 1) s]
    have hsym : binom N (k + (R + 1 + s)) = binom N (k - s) := by
      apply binom_symm
      rcases le_exists_add (Nat.le_of_lt_succ hs) with ⟨a, ha⟩
      have hks : k - s = a := by
        rw [← ha, add_sub_self_left s a]
      show (k + (R + 1 + s)) + (k - s) = 2 * k + R + 1
      rw [hks, Nat.add_assoc k (R + 1 + s) a, Nat.add_assoc (R + 1) s a, ha,
          Nat.add_comm (R + 1) k, ← Nat.add_assoc k k (R + 1),
          ← two_mul_eq_add k, ← Nat.add_assoc (2 * k) R 1]
    show chiBlock m (pascalIdx m k (((k + 1) + R) + s)) * binom N (((k + 1) + R) + s) =
      isZeroMod4 (2 + 3 * divPow2 m s) * binom (R + 2 * k + 1) (k - s)
    rw [hidx, chiBlock_right_wing m k s, hsym, hNR]
  rw [h_left, h_right, ← sumCount_add]
  unfold rankDyadicPow2
  apply sumCount_congr
  intro s _
  rw [Nat.zero_add, ← Nat.add_mul, isZeroMod4_fold_complement (divPow2 m s)]
  rfl

/-! ## Part IV: CPS Strict GMP-Nat Evaluators, Chebyshev-Squaring OGF & R=16 / R=32 Witnesses -/

def forceNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | Nat.succ m => k (Nat.add m 1)

private theorem forceNat_eq {α : Type} (n : Nat) (k : Nat → α) : forceNat n k = k n := by
  cases n <;> rfl

def revAcc : List Nat → List Nat → List Nat
  | [], acc => acc
  | x :: xs, acc => revAcc xs (x :: acc)

private theorem revAcc_inv : ∀ (xs acc : List Nat), revAcc (revAcc xs acc) [] = revAcc acc xs
  | [], _ => rfl
  | x :: xs, acc => revAcc_inv xs (x :: acc)

def withStrictListRev {α : Type} : List Nat → List Nat → (List Nat → α) → α
  | [], acc, k => k acc
  | x :: xs, acc, k => forceNat x (fun v => withStrictListRev xs (v :: acc) k)

def withStrictList {α : Type} (xs : List Nat) (k : List Nat → α) : α :=
  withStrictListRev xs [] (fun rev => withStrictListRev rev [] k)

private theorem withStrictListRev_eq {α : Type} :
    ∀ (xs acc : List Nat) (k : List Nat → α), withStrictListRev xs acc k = k (revAcc xs acc)
  | [], _, _ => rfl
  | x :: xs, acc, k => by
    show forceNat x (fun v => withStrictListRev xs (v :: acc) k) = k (revAcc xs (x :: acc))
    rw [forceNat_eq, withStrictListRev_eq xs (x :: acc) k]

private theorem withStrictList_eq {α : Type} (xs : List Nat) (k : List Nat → α) :
    withStrictList xs k = k xs := by
  unfold withStrictList
  rw [withStrictListRev_eq xs [], withStrictListRev_eq (revAcc xs []) [], revAcc_inv xs []]
  rfl

def listGetZero : List Nat → Nat → Nat
  | [], _ => 0
  | x :: _, 0 => x
  | _ :: xs, j + 1 => listGetZero xs j

def polyAddNat : List Nat → List Nat → List Nat
  | [], qs => qs
  | ps, [] => ps
  | p :: ps, q :: qs => (p + q) :: polyAddNat ps qs

def polyScaleNat (c : Nat) : List Nat → List Nat
  | [] => []
  | q :: qs => (c * q) :: polyScaleNat c qs

def polyMulNat : List Nat → List Nat → List Nat
  | [], _ => []
  | p :: ps, qs => polyAddNat (polyScaleNat p qs) (0 :: polyMulNat ps qs)

def polySubMonomialNat : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | p :: ps, 0, c => (p - c) :: ps
  | p :: ps, d + 1, c => p :: polySubMonomialNat ps d c

/-- CPS-strict unsigned Chebyshev-squaring polynomial tower `A_m(y) = C_m(-y)`:
    `chebAbsL 0 = A_1(y) = 1 + 2y = [1, 2]`,
    `chebAbsL (t + 1) = A_{t+2}(y) = A_{t+1}(y)^2 - 2 y^{2^{t+1}}`. -/
def chebAbsL : Nat → List Nat
  | 0 => [1, 2]
  | t + 1 =>
    withStrictList (chebAbsL t) (fun p =>
      withStrictList (polySubMonomialNat (polyMulNat p p) (pow2 (t + 1)) 2) (fun r => r))

/-- CPS-strict unsigned denominator `D_m(y) = (1 + 4y) * A_m(y) = ((1 - 4x) * C_m(x))|_{x = -y}`. -/
def ogfDenAbsL (t : Nat) : List Nat :=
  withStrictList (chebAbsL t) (fun p =>
    withStrictList (polyMulNat [1, 4] p) (fun r => r))

private theorem listGetZero_subMonomialNat : ∀ (ps : List Nat) (d c : Nat),
    listGetZero (polySubMonomialNat ps d c) d = listGetZero ps d - c
  | [], _, _ => (Nat.zero_sub _).symm
  | _ :: _, 0, _ => rfl
  | _ :: ps, d + 1, c => listGetZero_subMonomialNat ps d c

theorem chebAbsL_squaring_top_coeff (t : Nat) :
    listGetZero (chebAbsL (t + 1)) (pow2 (t + 1)) =
      listGetZero (polyMulNat (chebAbsL t) (chebAbsL t)) (pow2 (t + 1)) - 2 := by
  show listGetZero
    (withStrictList (chebAbsL t) (fun p =>
      withStrictList (polySubMonomialNat (polyMulNat p p) (pow2 (t + 1)) 2) (fun r => r)))
    (pow2 (t + 1)) =
    listGetZero (polyMulNat (chebAbsL t) (chebAbsL t)) (pow2 (t + 1)) - 2
  rw [withStrictList_eq, withStrictList_eq]
  exact listGetZero_subMonomialNat (polyMulNat (chebAbsL t) (chebAbsL t)) (pow2 (t + 1)) 2

theorem chebAbsL_r16_c4_and_den16 :
    chebAbsL 3 = [1, 16, 104, 352, 660, 672, 336, 64, 2] ∧
    ogfDenAbsL 3 = [1, 20, 168, 768, 2068, 3312, 3024, 1408, 258, 8] :=
  ⟨rfl, rfl⟩

theorem chebAbsL_r32_c5_and_den32 :
    chebAbsL 4 =
      [1, 32, 464, 4032, 23400, 95680, 283360, 615296, 980628,
       1136960, 940576, 537472, 201552, 45696, 5440, 256, 2] ∧
    ogfDenAbsL 4 =
      [1, 36, 592, 5888, 39528, 189280, 666080, 1748736, 3441812,
       5059472, 5488416, 4299776, 2351440, 851904, 188224, 22016, 1026, 8] :=
  ⟨rfl, rfl⟩

def pascalAdj : List Nat → List Nat
  | [] => []
  | [x] => [x]
  | x :: y :: rest => Nat.add x y :: pascalAdj (y :: rest)

def pascalRow : Nat → List Nat
  | 0 => [1]
  | n + 1 => withStrictList (pascalRow n) (fun row => 1 :: pascalAdj row)

private theorem pascalAdj_get : ∀ (xs : List Nat) (x j : Nat),
    listGetZero (pascalAdj (x :: xs)) j =
      listGetZero (x :: xs) (j + 1) + listGetZero (x :: xs) j
  | [], x, 0 => by
    show x = 0 + x
    rw [Nat.zero_add]
  | [], _, _ + 1 => rfl
  | y :: _, x, 0 => Nat.add_comm x y
  | y :: rest, _, j + 1 => pascalAdj_get rest y j

private theorem pascalRow_nonempty (n : Nat) : ∃ hd tl, pascalRow n = hd :: tl := by
  cases n with
  | zero => exact ⟨1, [], rfl⟩
  | succ n =>
    show ∃ hd tl, withStrictList (pascalRow n) (fun row => 1 :: pascalAdj row) = hd :: tl
    rw [withStrictList_eq]
    exact ⟨1, pascalAdj (pascalRow n), rfl⟩

theorem listGetZero_pascalRow : ∀ (n j : Nat), listGetZero (pascalRow n) j = binom n j
  | 0, 0 => rfl
  | 0, _ + 1 => rfl
  | n + 1, 0 => by
    show listGetZero (withStrictList (pascalRow n) (fun row => 1 :: pascalAdj row)) 0 = 1
    rw [withStrictList_eq]
    rfl
  | n + 1, j + 1 => by
    rcases pascalRow_nonempty n with ⟨hd, tl, hrow⟩
    show listGetZero (withStrictList (pascalRow n) (fun row => 1 :: pascalAdj row)) (j + 1) =
      binom n (j + 1) + binom n j
    rw [withStrictList_eq]
    show listGetZero (pascalAdj (pascalRow n)) j = binom n (j + 1) + binom n j
    rw [hrow, pascalAdj_get tl hd j, ← hrow,
        listGetZero_pascalRow n (j + 1), listGetZero_pascalRow n j]

def sumWeightedTake (w : Nat → Nat) : Nat → List Nat → Nat
  | 0, _ => 0
  | _, [] => 0
  | rem + 1, x :: xs => w rem * x + sumWeightedTake w rem xs

private theorem sumWeightedTake_eq (w : Nat → Nat) :
    ∀ (k : Nat) (xs : List Nat),
      sumWeightedTake w (k + 1) xs =
        sumCount (fun s => w s * listGetZero xs (k - s)) 0 (k + 1)
  | 0, [] => by
    show 0 = 0 + w (0 + 0) * 0
    rw [Nat.mul_zero]
  | 0, x :: _ => by
    show w 0 * x + 0 = 0 + w (0 + 0) * x
    rw [Nat.add_zero, Nat.zero_add]
  | k + 1, [] => by
    have hz : sumCount (fun s => w s * listGetZero [] ((k + 1) - s)) 0 ((k + 1) + 1) = 0 := by
      apply sumCount_eq_zero
      intro s _
      show w (0 + s) * 0 = 0
      rw [Nat.mul_zero]
    exact hz.symm
  | k + 1, x :: tl => by
    show w (k + 1) * x + sumWeightedTake w (k + 1) tl =
      sumCount (fun s => w s * listGetZero (x :: tl) ((k + 1) - s)) 0 (k + 1) +
        w (0 + (k + 1)) * listGetZero (x :: tl) ((k + 1) - (0 + (k + 1)))
    rw [sumWeightedTake_eq w k tl, Nat.zero_add, sub_self_eq_zero (k + 1)]
    have htl :
        sumCount (fun s => w s * listGetZero tl (k - s)) 0 (k + 1) =
          sumCount (fun s => w s * listGetZero (x :: tl) ((k + 1) - s)) 0 (k + 1) := by
      apply sumCount_congr
      intro s hs
      rw [Nat.zero_add, succ_sub_le (Nat.le_of_lt_succ hs)]
      rfl
    rw [htl, Nat.add_comm (w (k + 1) * x)]
    rfl

def fastRankPow2 (m k : Nat) : Nat :=
  withStrictList (pascalRow (pow2 m + 2 * k + 1)) (fun row =>
    sumWeightedTake (nuPow2 m) (k + 1) row)

def fastQRankPow2 (m k : Nat) : Nat :=
  withStrictList (pascalRow (pow2 m + 2 * k + 1)) (fun row =>
    sumWeightedTake (fun _ => 1) (k + 1) row)

theorem fastRankPow2_eq_rankDyadicPow2 (m k : Nat) : fastRankPow2 m k = rankDyadicPow2 m k := by
  unfold fastRankPow2 rankDyadicPow2
  rw [withStrictList_eq, sumWeightedTake_eq (nuPow2 m) k (pascalRow (pow2 m + 2 * k + 1))]
  apply sumCount_congr
  intro s _
  rw [Nat.zero_add, listGetZero_pascalRow (pow2 m + 2 * k + 1) (k - s)]

theorem fastQRankPow2_eq_qRankPow2 (m k : Nat) : fastQRankPow2 m k = qRankPow2 m k := by
  unfold fastQRankPow2 qRankPow2
  rw [withStrictList_eq, sumWeightedTake_eq (fun _ => 1) k (pascalRow (pow2 m + 2 * k + 1))]
  apply sumCount_congr
  intro s _
  rw [Nat.zero_add, Nat.one_mul, listGetZero_pascalRow (pow2 m + 2 * k + 1) (k - s)]

theorem fastRankPow2_eq_modPascalSlice (m' k : Nat) :
    fastRankPow2 (m' + 1) k = modPascalSlice (m' + 1) k := by
  rw [fastRankPow2_eq_rankDyadicPow2 (m' + 1) k, modPascalSlice_eq_rankDyadicPow2 m' k]

private theorem not_succ_le_zero {j : Nat} (h : j + 1 ≤ 0) : False := by
  cases h

private theorem le_of_succ_le_succ {a b : Nat} (h : a + 1 ≤ b + 1) : a ≤ b := by
  cases h with
  | refl => exact Nat.le_refl a
  | step h' => exact Nat.le_trans (Nat.le_succ a) h'

private theorem pred_le_self : ∀ (n : Nat), n.pred ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => Nat.le_succ n

private theorem sub_le_self (k : Nat) : ∀ (s : Nat), k - s ≤ k
  | 0 => Nat.le_refl k
  | s + 1 => by
    show (k - s).pred ≤ k
    exact Nat.le_trans (pred_le_self (k - s)) (sub_le_self k s)

def pascalAdjCap : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | _ + 1, [x] => [x]
  | c + 1, x :: y :: rest => Nat.add x y :: pascalAdjCap c (y :: rest)

private theorem pascalAdjCap_get : ∀ (c : Nat) (xs : List Nat) (x j : Nat),
    j ≤ c →
    listGetZero (pascalAdjCap (c + 1) (x :: xs)) j =
      listGetZero (x :: xs) (j + 1) + listGetZero (x :: xs) j
  | _, [], x, 0, _ => by
    show x = 0 + x
    rw [Nat.zero_add]
  | _, [], _, _ + 1, _ => rfl
  | _, y :: _, x, 0, _ => Nat.add_comm x y
  | 0, _ :: _, _, _ + 1, hj => False.elim (not_succ_le_zero hj)
  | c + 1, y :: rest, _, j + 1, hj =>
    pascalAdjCap_get c rest y j (le_of_succ_le_succ hj)

def pascalStepCap (cap : Nat) (row : List Nat) : List Nat :=
  1 :: pascalAdjCap cap row

private theorem pascalStepCap_spec (cap k : Nat) (row : List Nat)
    (hne : ∃ hd tl, row = hd :: tl)
    (hrow : ∀ j, j ≤ cap → listGetZero row j = binom k j) :
    ∀ j, j ≤ cap → listGetZero (pascalStepCap cap row) j = binom (k + 1) j
  | 0, _ => rfl
  | j + 1, hj => by
    cases cap with
    | zero => exact False.elim (not_succ_le_zero hj)
    | succ c =>
      rcases hne with ⟨hd, tl, hcur⟩
      show listGetZero (pascalAdjCap (c + 1) row) j = binom k (j + 1) + binom k j
      rw [hcur, pascalAdjCap_get c tl hd j (le_of_succ_le_succ hj), ← hcur,
          hrow (j + 1) hj, hrow j (Nat.le_trans (Nat.le_succ j) hj)]

def pascalAdv3Cap (cap : Nat) (base : List Nat) : Nat → List Nat
  | 0 => base
  | m + 1 =>
    withStrictList (pascalAdv3Cap cap base m) (fun r =>
      pascalStepCap cap (pascalStepCap cap (pascalStepCap cap r)))

private theorem pascalAdv3Cap_nonempty (cap : Nat) (base : List Nat)
    (hbase : ∃ hd tl, base = hd :: tl) :
    ∀ (m : Nat), ∃ hd tl, pascalAdv3Cap cap base m = hd :: tl
  | 0 => hbase
  | m + 1 => by
    show ∃ hd tl,
      withStrictList (pascalAdv3Cap cap base m)
        (fun r => pascalStepCap cap (pascalStepCap cap (pascalStepCap cap r))) = hd :: tl
    rw [withStrictList_eq]
    exact ⟨1, pascalAdjCap cap (pascalStepCap cap (pascalStepCap cap (pascalAdv3Cap cap base m))), rfl⟩

private theorem pascalAdv3Cap_spec (cap b : Nat) (base : List Nat)
    (hbase_ne : ∃ hd tl, base = hd :: tl)
    (hbase : ∀ j, j ≤ cap → listGetZero base j = binom b j) :
    ∀ (m j : Nat), j ≤ cap → listGetZero (pascalAdv3Cap cap base m) j = binom (b + 3 * m) j
  | 0, j, hj => by
    have hz : b + 3 * 0 = b := Nat.add_zero b
    rw [hz]
    exact hbase j hj
  | m + 1, j, hj => by
    show listGetZero
      (withStrictList (pascalAdv3Cap cap base m)
        (fun r => pascalStepCap cap (pascalStepCap cap (pascalStepCap cap r)))) j =
      binom (b + 3 * (m + 1)) j
    rw [withStrictList_eq]
    have hne0 := pascalAdv3Cap_nonempty cap base hbase_ne m
    have hs0 : ∀ i, i ≤ cap → listGetZero (pascalAdv3Cap cap base m) i = binom (b + 3 * m) i :=
      fun i hi => pascalAdv3Cap_spec cap b base hbase_ne hbase m i hi
    have hs1 := pascalStepCap_spec cap (b + 3 * m) (pascalAdv3Cap cap base m) hne0 hs0
    have hne1 : ∃ hd tl, pascalStepCap cap (pascalAdv3Cap cap base m) = hd :: tl :=
      ⟨1, pascalAdjCap cap (pascalAdv3Cap cap base m), rfl⟩
    have hs2 := pascalStepCap_spec cap (b + 3 * m + 1)
      (pascalStepCap cap (pascalAdv3Cap cap base m)) hne1 hs1
    have hne2 : ∃ hd tl, pascalStepCap cap (pascalStepCap cap (pascalAdv3Cap cap base m)) = hd :: tl :=
      ⟨1, pascalAdjCap cap (pascalStepCap cap (pascalAdv3Cap cap base m)), rfl⟩
    exact pascalStepCap_spec cap (b + 3 * m + 1 + 1)
      (pascalStepCap cap (pascalStepCap cap (pascalAdv3Cap cap base m))) hne2 hs2 j hj

private theorem base0_binom : ∀ (i : Nat), listGetZero [1] i = binom 0 i
  | 0 => rfl
  | _ + 1 => rfl

private theorem base1_binom : ∀ (i : Nat), listGetZero [1, 1] i = binom 1 i
  | 0 => rfl
  | 1 => rfl
  | _ + 2 => rfl

def fastRank3Base0 (m k q : Nat) : Nat :=
  sumWeightedTake (nuPow2 m) (k + 1) (pascalAdv3Cap k [1] q)

def fastRank3Base1 (m k q : Nat) : Nat :=
  sumWeightedTake (nuPow2 m) (k + 1) (pascalAdv3Cap k [1, 1] q)

def fastQRank3Base0 (k q : Nat) : Nat :=
  sumWeightedTake (fun _ => 1) (k + 1) (pascalAdv3Cap k [1] q)

def fastQRank3Base1 (k q : Nat) : Nat :=
  sumWeightedTake (fun _ => 1) (k + 1) (pascalAdv3Cap k [1, 1] q)

theorem fastRank3Base0_eq_rankDyadicPow2 (m k q : Nat)
    (hq : 0 + 3 * q = pow2 m + 2 * k + 1) :
    fastRank3Base0 m k q = rankDyadicPow2 m k := by
  unfold fastRank3Base0 rankDyadicPow2
  rw [sumWeightedTake_eq (nuPow2 m) k (pascalAdv3Cap k [1] q)]
  apply sumCount_congr
  intro s _
  have hb := pascalAdv3Cap_spec k 0 [1] ⟨1, [], rfl⟩ (fun j _ => base0_binom j) q (k - s) (sub_le_self k s)
  rw [Nat.zero_add, hb, hq]

theorem fastRank3Base1_eq_rankDyadicPow2 (m k q : Nat)
    (hq : 1 + 3 * q = pow2 m + 2 * k + 1) :
    fastRank3Base1 m k q = rankDyadicPow2 m k := by
  unfold fastRank3Base1 rankDyadicPow2
  rw [sumWeightedTake_eq (nuPow2 m) k (pascalAdv3Cap k [1, 1] q)]
  apply sumCount_congr
  intro s _
  have hb := pascalAdv3Cap_spec k 1 [1, 1] ⟨1, [1], rfl⟩ (fun j _ => base1_binom j) q (k - s) (sub_le_self k s)
  rw [Nat.zero_add, hb, hq]

theorem fastQRank3Base0_eq_qRankPow2 (m k q : Nat)
    (hq : 0 + 3 * q = pow2 m + 2 * k + 1) :
    fastQRank3Base0 k q = qRankPow2 m k := by
  unfold fastQRank3Base0 qRankPow2
  rw [sumWeightedTake_eq (fun _ => 1) k (pascalAdv3Cap k [1] q)]
  apply sumCount_congr
  intro s _
  have hb := pascalAdv3Cap_spec k 0 [1] ⟨1, [], rfl⟩ (fun j _ => base0_binom j) q (k - s) (sub_le_self k s)
  rw [Nat.zero_add, Nat.one_mul, hb, hq]

theorem fastQRank3Base1_eq_qRankPow2 (m k q : Nat)
    (hq : 1 + 3 * q = pow2 m + 2 * k + 1) :
    fastQRank3Base1 k q = qRankPow2 m k := by
  unfold fastQRank3Base1 qRankPow2
  rw [sumWeightedTake_eq (fun _ => 1) k (pascalAdv3Cap k [1, 1] q)]
  apply sumCount_congr
  intro s _
  have hb := pascalAdv3Cap_spec k 1 [1, 1] ⟨1, [1], rfl⟩ (fun j _ => base1_binom j) q (k - s) (sub_le_self k s)
  rw [Nat.zero_add, Nat.one_mul, hb, hq]

theorem fastRank3Base0_eq_modPascalSlice (m' k q : Nat)
    (hq : 0 + 3 * q = pow2 (m' + 1) + 2 * k + 1) :
    fastRank3Base0 (m' + 1) k q = modPascalSlice (m' + 1) k := by
  rw [fastRank3Base0_eq_rankDyadicPow2 (m' + 1) k q hq, modPascalSlice_eq_rankDyadicPow2 m' k]

theorem fastRank3Base1_eq_modPascalSlice (m' k q : Nat)
    (hq : 1 + 3 * q = pow2 (m' + 1) + 2 * k + 1) :
    fastRank3Base1 (m' + 1) k q = modPascalSlice (m' + 1) k := by
  rw [fastRank3Base1_eq_rankDyadicPow2 (m' + 1) k q hq, modPascalSlice_eq_rankDyadicPow2 m' k]

/-- Pure GMP-Nat alternating recurrence step (`posAcc - negAcc`) for `1 / D_m(-x)`. -/
def altRecStep : Bool → List Nat → List Nat → Nat
  | _, [], _ => 0
  | _, _, [] => 0
  | true, c :: cs, a :: as_ => Nat.add (Nat.mul c a) (altRecStep false cs as_)
  | false, _ :: cs, _ :: as_ => altRecStep true cs as_

def altRecPos (cs as_ : List Nat) : Nat := altRecStep true cs as_

def altRecNeg (cs as_ : List Nat) : Nat := altRecStep false cs as_

def buildOgfNatRevAux (denAbsTail : List Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | k + 1, acc =>
    forceNat (Nat.sub (altRecPos denAbsTail acc) (altRecNeg denAbsTail acc))
      (fun v => buildOgfNatRevAux denAbsTail k (v :: acc))

def buildOgfNatSeries (denAbsTail : List Nat) (k : Nat) : List Nat :=
  revAcc (buildOgfNatRevAux denAbsTail k [1]) []

def r16DenAbsTail : List Nat := [20, 168, 768, 2068, 3312, 3024, 1408, 258, 8]

def r32DenAbsTail : List Nat :=
  [36, 592, 5888, 39528, 189280, 666080, 1748736, 3441812,
   5059472, 5488416, 4299776, 2351440, 851904, 188224, 22016, 1026, 8]

theorem r16_ogf_and_divergence_k16_k17 :
    buildOgfNatSeries r16DenAbsTail 20 =
      [1, 20, 232, 2048, 15276, 101584, 621616, 3572224, 19548046,
       102875128, 524472448, 2604551808, 12652948624, 60333215936,
       283134975936, 1310535994368, 5993760282020, 27126202533200,
       121634649319776, 540953389441536, 2388274575212304] ∧
    modPascalSlice 4 16 = 5993760282020 ∧
    rankDyadicPow2 4 16 = 5993760282020 ∧
    qRankPow2 4 16 = 5993760282021 ∧
    modPascalSlice 4 17 = 27126202533200 ∧
    qRankPow2 4 17 = 27126202533252 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← fastRankPow2_eq_modPascalSlice 3 16]; rfl
  · rw [← fastRankPow2_eq_rankDyadicPow2 4 16]; rfl
  · rw [← fastQRankPow2_eq_qRankPow2 4 16]; rfl
  · rw [← fastRankPow2_eq_modPascalSlice 3 17]; rfl
  · rw [← fastQRankPow2_eq_qRankPow2 4 17]; rfl

theorem r32_ogf_and_divergence_k32_k33 :
    buildOgfNatSeries r32DenAbsTail 33 =
      [1, 36, 704, 9920, 112792, 1099296, 9531040, 75358720, 553000876,
       3815481072, 24997323808, 156713948672, 945931970288, 5524738398272,
       31350099539648, 173427623923712, 937973964234638, 4971747032359352,
       25880523571338272, 132543423793504640, 668862164073550496,
       3330387194062342016, 16381236389560123264, 79679326517208508416,
       383612615197673996944, 1829553340197631399744, 8650090149413604122752,
       40569977842330361663488, 188866028169717531047104, 873170425160895072163072,
       4010969173346690140218112, 18314469430943241815351296,
       83158460314778522731373988, 375614831975871075790926864] ∧
    modPascalSlice 5 32 = 83158460314778522731373988 ∧
    rankDyadicPow2 5 32 = 83158460314778522731373988 ∧
    qRankPow2 5 32 = 83158460314778522731373989 ∧
    modPascalSlice 5 33 = 375614831975871075790926864 ∧
    qRankPow2 5 33 = 375614831975871075790926964 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← fastRank3Base1_eq_modPascalSlice 4 32 32 rfl]; rfl
  · rw [← fastRank3Base1_eq_rankDyadicPow2 5 32 32 rfl]; rfl
  · rw [← fastQRank3Base1_eq_qRankPow2 5 32 32 rfl]; rfl
  · rw [← fastRank3Base0_eq_modPascalSlice 4 33 33 rfl]; rfl
  · rw [← fastQRank3Base0_eq_qRankPow2 5 33 33 rfl]; rfl

end SetCoverR16R32GeneralPow2

#print axioms SetCoverR16R32GeneralPow2.nuPow2_pair_constancy
#print axioms SetCoverR16R32GeneralPow2.nuPow2_half_period_complement
#print axioms SetCoverR16R32GeneralPow2.nuPow2_period_double_pow2
#print axioms SetCoverR16R32GeneralPow2.nuPow2_eq_one_before_pow2
#print axioms SetCoverR16R32GeneralPow2.nuPow2_eq_zero_second_half
#print axioms SetCoverR16R32GeneralPow2.r16_r32_dyadic_period_and_complement
#print axioms SetCoverR16R32GeneralPow2.even_threshold_active_corank_additivity
#print axioms SetCoverR16R32GeneralPow2.odd_gap_full_nullity_doubling
#print axioms SetCoverR16R32GeneralPow2.even_threshold_full_nullity_additivity
#print axioms SetCoverR16R32GeneralPow2.rankDyadicPow2_eq_qRank_before_pow2
#print axioms SetCoverR16R32GeneralPow2.window_divergence_drop_law
#print axioms SetCoverR16R32GeneralPow2.first_divergence_drop_eq_one
#print axioms SetCoverR16R32GeneralPow2.second_divergence_drop_eq_three_pow2_add_four
#print axioms SetCoverR16R32GeneralPow2.chiSlice_adjacent_merge
#print axioms SetCoverR16R32GeneralPow2.modPascalSlice_eq_rankDyadicPow2
#print axioms SetCoverR16R32GeneralPow2.chebAbsL_squaring_top_coeff
#print axioms SetCoverR16R32GeneralPow2.chebAbsL_r16_c4_and_den16
#print axioms SetCoverR16R32GeneralPow2.chebAbsL_r32_c5_and_den32
#print axioms SetCoverR16R32GeneralPow2.listGetZero_pascalRow
#print axioms SetCoverR16R32GeneralPow2.fastRankPow2_eq_modPascalSlice
#print axioms SetCoverR16R32GeneralPow2.r16_ogf_and_divergence_k16_k17
#print axioms SetCoverR16R32GeneralPow2.r32_ogf_and_divergence_k32_k33
