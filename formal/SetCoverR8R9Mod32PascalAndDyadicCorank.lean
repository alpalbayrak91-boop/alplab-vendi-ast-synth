-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
-- SPDX-License-Identifier: MIT

/-!
# Set Cover X_{h,R} (R=8, R=9, and Even R=2^m) Mod-32 Pascal Slice & Dyadic Corank Laws

Formal Pure-Init Lean 4.36.0 proof module for KONU-4-ONCU-ARGE-VITRIN
(Ozel Direktif #2, account fsporkulubu9@gmail.com, 2026-12-06 UTC, cost 0.0000 USD).

Strict Proof Hygiene:
- Zero imports (Pure-Init kernel)
- Zero `sorry`, zero `native_decide`, zero `decide`, zero `omega`, zero `set_option`
- Zero axioms across all 20 public theorems (`does not depend on any axioms`)
- Zero ASCII-36 characters
-/

namespace SetCoverR8R9Mod32Dyadic

/-! ## Part I: Pure-Init Arithmetic, Dyadic R = 2^m Kernel, and Corank/Nullity Additivity -/

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

def pow4 : Nat → Nat
  | 0 => 1
  | n + 1 => 4 * pow4 n

def parityFlip : Nat → Nat
  | 0 => 1
  | _ + 1 => 0

def isEven : Nat → Nat
  | 0 => 1
  | n + 1 => parityFlip (isEven n)

def div2Aux : Nat → Bool → Nat
  | 0, _ => 0
  | n + 1, false => div2Aux n true
  | n + 1, true => div2Aux n false + 1

def div2 (n : Nat) : Nat := div2Aux n false

def divPow2 : Nat → Nat → Nat
  | 0, s => s
  | m + 1, s => divPow2 m (div2 s)

def nuPow2 (m s : Nat) : Nat := isEven (divPow2 m s)

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n (k + 1) + binom n k

def sumBinomUpTo : Nat → Nat → Nat
  | _, 0 => 1
  | n, k + 1 => sumBinomUpTo n k + binom n (k + 1)

private theorem binom_zero_right (m : Nat) : binom m 0 = 1 := by
  cases m <;> rfl

private theorem interleave4 (A B C D : Nat) : (A + B) + (C + D) = (A + C) + (B + D) := by
  rw [Nat.add_assoc A B (C + D), ← Nat.add_assoc B C D, Nat.add_comm B C,
      Nat.add_assoc C B D, ← Nat.add_assoc A C (B + D)]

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

private theorem two_mul_eq_add (x : Nat) : 2 * x = x + x := by
  induction x with
  | zero => rfl
  | succ x ih =>
    show 2 * x + 2 = (x + 1) + (x + 1)
    rw [ih, Nat.succ_add x (x + 1)]
    rfl

private theorem isEven_zero_or_one (n : Nat) : isEven n = 0 ∨ isEven n = 1 := by
  induction n with
  | zero => exact Or.inr rfl
  | succ n ih =>
    cases ih with
    | inl h0 =>
      show parityFlip (isEven n) = 0 ∨ parityFlip (isEven n) = 1
      rw [h0]
      exact Or.inr rfl
    | inr h1 =>
      show parityFlip (isEven n) = 0 ∨ parityFlip (isEven n) = 1
      rw [h1]
      exact Or.inl rfl

theorem isEven_add_succ_eq_one (n : Nat) : isEven n + isEven (n + 1) = 1 := by
  cases isEven_zero_or_one n with
  | inl h0 =>
    show isEven n + parityFlip (isEven n) = 1
    rw [h0]
    rfl
  | inr h1 =>
    show isEven n + parityFlip (isEven n) = 1
    rw [h1]
    rfl

theorem isEven_add_two (n : Nat) : isEven (n + 2) = isEven n := by
  cases isEven_zero_or_one n with
  | inl h0 =>
    show parityFlip (parityFlip (isEven n)) = isEven n
    rw [h0]
    rfl
  | inr h1 =>
    show parityFlip (parityFlip (isEven n)) = isEven n
    rw [h1]
    rfl

theorem div2_double (q : Nat) : div2 (2 * q) = q := by
  induction q with
  | zero => rfl
  | succ q ih => exact congrArg Nat.succ ih

theorem div2_double_add_one (q : Nat) : div2 (2 * q + 1) = q := by
  induction q with
  | zero => rfl
  | succ q ih => exact congrArg Nat.succ ih

theorem div2_add_double (s d : Nat) : div2 (s + 2 * d) = div2 s + d := by
  induction d with
  | zero => rfl
  | succ d ih => exact congrArg Nat.succ ih

theorem divPow2_add_pow2 (m s : Nat) : divPow2 m (s + pow2 m) = divPow2 m s + 1 := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    show divPow2 m (div2 (s + 2 * pow2 m)) = divPow2 m (div2 s) + 1
    rw [div2_add_double s (pow2 m)]
    exact ih (div2 s)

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
  rw [h_pow, ← Nat.add_assoc s (pow2 m) (pow2 m)]
  rw [divPow2_add_pow2 m (s + pow2 m), divPow2_add_pow2 m s]
  exact isEven_add_two (divPow2 m s)

theorem r8_dyadic_kernel_mod16_window (s : Nat) :
    nuPow2 3 s + nuPow2 3 (s + 8) = 1 ∧
    nuPow2 3 (s + 16) = nuPow2 3 s ∧
    [nuPow2 3 0, nuPow2 3 1, nuPow2 3 2, nuPow2 3 3,
     nuPow2 3 4, nuPow2 3 5, nuPow2 3 6, nuPow2 3 7,
     nuPow2 3 8, nuPow2 3 9, nuPow2 3 10, nuPow2 3 11,
     nuPow2 3 12, nuPow2 3 13, nuPow2 3 14, nuPow2 3 15] =
    [1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] :=
  ⟨nuPow2_half_period_complement 3 s, nuPow2_period_double_pow2 3 s, rfl⟩

theorem sumBinomUpTo_pascal_split (m k : Nat) :
    sumBinomUpTo (m + 1) (k + 1) = sumBinomUpTo m (k + 1) + sumBinomUpTo m k := by
  induction k with
  | zero =>
    show 1 + (binom m 1 + binom m 0) = (1 + binom m 1) + 1
    rw [binom_zero_right m, Nat.add_assoc 1 (binom m 1) 1]
  | succ k ih =>
    show sumBinomUpTo (m + 1) (k + 1) + (binom m (k + 2) + binom m (k + 1)) =
      (sumBinomUpTo m (k + 1) + binom m (k + 2)) + (sumBinomUpTo m k + binom m (k + 1))
    rw [ih]
    exact interleave4 (sumBinomUpTo m (k + 1)) (sumBinomUpTo m k) (binom m (k + 2)) (binom m (k + 1))

theorem even_threshold_active_corank_additivity
    {ncA ncB rkA rkB : Nat} (ha : rkA ≤ ncA) (hb : rkB ≤ ncB) :
    (ncA + ncB) - (rkA + rkB) = (ncA - rkA) + (ncB - rkB) := by
  rcases le_exists_add ha with ⟨cA, hcA⟩
  rcases le_exists_add hb with ⟨cB, hcB⟩
  rw [← hcA, ← hcB]
  rw [interleave4 rkA cA rkB cB]
  rw [add_sub_self_left (rkA + rkB) (cA + cB),
      add_sub_self_left rkA cA,
      add_sub_self_left rkB cB]

theorem odd_gap_full_nullity_doubling {m rk : Nat} (h : rk ≤ pow2 m) :
    pow2 (m + 1) - 2 * rk = 2 * (pow2 m - rk) := by
  rcases le_exists_add h with ⟨c, hc⟩
  show 2 * pow2 m - 2 * rk = 2 * (pow2 m - rk)
  rw [← hc, Nat.mul_add 2 rk c, add_sub_self_left (2 * rk) (2 * c), add_sub_self_left rk c]

theorem even_threshold_full_nullity_additivity
    {m rkA rkB : Nat} (ha : rkA ≤ pow2 m) (hb : rkB ≤ pow2 m) :
    pow2 (m + 1) - (rkA + rkB) = (pow2 m - rkA) + (pow2 m - rkB) := by
  have h_pow : pow2 (m + 1) = pow2 m + pow2 m := two_mul_eq_add (pow2 m)
  rw [h_pow]
  exact even_threshold_active_corank_additivity ha hb

/-! ## Part II: Mod-32 Folded Pascal Tridiagonal Automaton (`Vec17`) for R = 8 and R = 9 -/

structure Vec17 where
  y0  : Nat
  y1  : Nat
  y2  : Nat
  y3  : Nat
  y4  : Nat
  y5  : Nat
  y6  : Nat
  y7  : Nat
  y8  : Nat
  y9  : Nat
  y10 : Nat
  y11 : Nat
  y12 : Nat
  y13 : Nat
  y14 : Nat
  y15 : Nat
  y16 : Nat
deriving DecidableEq, Repr

def step17 (v : Vec17) : Vec17 :=
  { y0  := 2 * v.y0 + 2 * v.y1
  , y1  := v.y0 + 2 * v.y1 + v.y2
  , y2  := v.y1 + 2 * v.y2 + v.y3
  , y3  := v.y2 + 2 * v.y3 + v.y4
  , y4  := v.y3 + 2 * v.y4 + v.y5
  , y5  := v.y4 + 2 * v.y5 + v.y6
  , y6  := v.y5 + 2 * v.y6 + v.y7
  , y7  := v.y6 + 2 * v.y7 + v.y8
  , y8  := v.y7 + 2 * v.y8 + v.y9
  , y9  := v.y8 + 2 * v.y9 + v.y10
  , y10 := v.y9 + 2 * v.y10 + v.y11
  , y11 := v.y10 + 2 * v.y11 + v.y12
  , y12 := v.y11 + 2 * v.y12 + v.y13
  , y13 := v.y12 + 2 * v.y13 + v.y14
  , y14 := v.y13 + 2 * v.y14 + v.y15
  , y15 := v.y14 + 2 * v.y15 + v.y16
  , y16 := 2 * v.y15 + 2 * v.y16 }

def iter17 : Nat → Vec17
  | 0 =>
    { y0 := 0, y1 := 0, y2 := 0, y3 := 0, y4 := 0, y5 := 0, y6 := 0, y7 := 0,
      y8 := 0, y9 := 0, y10 := 0, y11 := 1, y12 := 10, y13 := 45, y14 := 120,
      y15 := 210, y16 := 252 }
  | k + 1 => step17 (iter17 k)

def stepT17 (w : Vec17) : Vec17 :=
  { y0  := 2 * w.y0 + w.y1
  , y1  := 2 * w.y0 + 2 * w.y1 + w.y2
  , y2  := w.y1 + 2 * w.y2 + w.y3
  , y3  := w.y2 + 2 * w.y3 + w.y4
  , y4  := w.y3 + 2 * w.y4 + w.y5
  , y5  := w.y4 + 2 * w.y5 + w.y6
  , y6  := w.y5 + 2 * w.y6 + w.y7
  , y7  := w.y6 + 2 * w.y7 + w.y8
  , y8  := w.y7 + 2 * w.y8 + w.y9
  , y9  := w.y8 + 2 * w.y9 + w.y10
  , y10 := w.y9 + 2 * w.y10 + w.y11
  , y11 := w.y10 + 2 * w.y11 + w.y12
  , y12 := w.y11 + 2 * w.y12 + w.y13
  , y13 := w.y12 + 2 * w.y13 + w.y14
  , y14 := w.y13 + 2 * w.y14 + w.y15
  , y15 := w.y14 + 2 * w.y15 + 2 * w.y16
  , y16 := w.y15 + 2 * w.y16 }

def iterT17 : Nat → Vec17 → Vec17
  | 0, w => w
  | m + 1, w => iterT17 m (stepT17 w)

def add17 (a b : Vec17) : Vec17 :=
  { y0 := a.y0 + b.y0, y1 := a.y1 + b.y1, y2 := a.y2 + b.y2, y3 := a.y3 + b.y3
  , y4 := a.y4 + b.y4, y5 := a.y5 + b.y5, y6 := a.y6 + b.y6, y7 := a.y7 + b.y7
  , y8 := a.y8 + b.y8, y9 := a.y9 + b.y9, y10 := a.y10 + b.y10, y11 := a.y11 + b.y11
  , y12 := a.y12 + b.y12, y13 := a.y13 + b.y13, y14 := a.y14 + b.y14, y15 := a.y15 + b.y15
  , y16 := a.y16 + b.y16 }

def scale17 (c : Nat) (a : Vec17) : Vec17 :=
  { y0 := c * a.y0, y1 := c * a.y1, y2 := c * a.y2, y3 := c * a.y3
  , y4 := c * a.y4, y5 := c * a.y5, y6 := c * a.y6, y7 := c * a.y7
  , y8 := c * a.y8, y9 := c * a.y9, y10 := c * a.y10, y11 := c * a.y11
  , y12 := c * a.y12, y13 := c * a.y13, y14 := c * a.y14, y15 := c * a.y15
  , y16 := c * a.y16 }

def dot17 (w v : Vec17) : Nat :=
  w.y0 * v.y0 + w.y1 * v.y1 + w.y2 * v.y2 + w.y3 * v.y3 + w.y4 * v.y4 +
  w.y5 * v.y5 + w.y6 * v.y6 + w.y7 * v.y7 + w.y8 * v.y8 + w.y9 * v.y9 +
  w.y10 * v.y10 + w.y11 * v.y11 + w.y12 * v.y12 + w.y13 * v.y13 + w.y14 * v.y14 +
  w.y15 * v.y15 + w.y16 * v.y16

def wR8 : Vec17 :=
  { y0 := 0, y1 := 0, y2 := 0, y3 := 0, y4 := 0, y5 := 1, y6 := 0, y7 := 1,
    y8 := 0, y9 := 1, y10 := 0, y11 := 1, y12 := 0, y13 := 0, y14 := 0, y15 := 0, y16 := 0 }

def wR9 : Vec17 :=
  { y0 := 0, y1 := 2, y2 := 0, y3 := 2, y4 := 0, y5 := 1, y6 := 0, y7 := 1,
    y8 := 0, y9 := 1, y10 := 0, y11 := 1, y12 := 0, y13 := 0, y14 := 0, y15 := 0, y16 := 0 }

def wExcessR9R8 : Vec17 :=
  { y0 := 0, y1 := 2, y2 := 0, y3 := 2, y4 := 0, y5 := 0, y6 := 0, y7 := 0,
    y8 := 0, y9 := 0, y10 := 0, y11 := 0, y12 := 0, y13 := 0, y14 := 0, y15 := 0, y16 := 0 }

def wR7Shift : Vec17 :=
  { y0 := 0, y1 := 0, y2 := 0, y3 := 0, y4 := 1, y5 := 0, y6 := 2, y7 := 0,
    y8 := 2, y9 := 0, y10 := 2, y11 := 0, y12 := 1, y13 := 0, y14 := 0, y15 := 0, y16 := 0 }

def wEven17 : Vec17 :=
  { y0 := 0, y1 := 2, y2 := 0, y3 := 2, y4 := 0, y5 := 2, y6 := 0, y7 := 2,
    y8 := 0, y9 := 2, y10 := 0, y11 := 2, y12 := 0, y13 := 2, y14 := 0, y15 := 2, y16 := 0 }

def wOdd17 : Vec17 :=
  { y0 := 1, y1 := 0, y2 := 2, y3 := 0, y4 := 2, y5 := 0, y6 := 2, y7 := 0,
    y8 := 2, y9 := 0, y10 := 2, y11 := 0, y12 := 2, y13 := 0, y14 := 2, y15 := 0, y16 := 1 }

def wHalfEven17 : Vec17 :=
  { y0 := 0, y1 := 1, y2 := 0, y3 := 1, y4 := 0, y5 := 1, y6 := 0, y7 := 1,
    y8 := 0, y9 := 1, y10 := 0, y11 := 1, y12 := 0, y13 := 1, y14 := 0, y15 := 1, y16 := 0 }

def rankR8Even (k : Nat) : Nat := dot17 wR8 (iter17 k)
def rankR9Even (k : Nat) : Nat := dot17 wR9 (iter17 k)
def rankR7OddShift (k : Nat) : Nat := dot17 wR7Shift (iter17 k)

private theorem dot_pair_step (A B a b v : Nat) : (A + B) + (a + b) * v = (A + a * v) + (B + b * v) := by
  rw [Nat.add_mul a b v, interleave4 A B (a * v) (b * v)]

theorem dot17_add_left (a b v : Vec17) : dot17 (add17 a b) v = dot17 a v + dot17 b v := by
  unfold dot17 add17
  rw [Nat.add_mul a.y0 b.y0 v.y0]
  rw [dot_pair_step _ _ a.y1 b.y1 v.y1]
  rw [dot_pair_step _ _ a.y2 b.y2 v.y2]
  rw [dot_pair_step _ _ a.y3 b.y3 v.y3]
  rw [dot_pair_step _ _ a.y4 b.y4 v.y4]
  rw [dot_pair_step _ _ a.y5 b.y5 v.y5]
  rw [dot_pair_step _ _ a.y6 b.y6 v.y6]
  rw [dot_pair_step _ _ a.y7 b.y7 v.y7]
  rw [dot_pair_step _ _ a.y8 b.y8 v.y8]
  rw [dot_pair_step _ _ a.y9 b.y9 v.y9]
  rw [dot_pair_step _ _ a.y10 b.y10 v.y10]
  rw [dot_pair_step _ _ a.y11 b.y11 v.y11]
  rw [dot_pair_step _ _ a.y12 b.y12 v.y12]
  rw [dot_pair_step _ _ a.y13 b.y13 v.y13]
  rw [dot_pair_step _ _ a.y14 b.y14 v.y14]
  rw [dot_pair_step _ _ a.y15 b.y15 v.y15]
  rw [dot_pair_step _ _ a.y16 b.y16 v.y16]

theorem dot17_scale_left (c : Nat) (a v : Vec17) : dot17 (scale17 c a) v = c * dot17 a v := by
  unfold dot17 scale17
  repeat rw [Nat.mul_add]
  repeat rw [Nat.mul_assoc]

private theorem mul2_comm_mid (a b : Nat) : a * (2 * b) = (2 * a) * b := by
  rw [← Nat.mul_assoc a 2 b, Nat.mul_comm a 2]

private theorem tridiag_init (w0 w1 v0 v1 v2 : Nat) :
    w0 * (2 * v0 + 2 * v1) + w1 * (v0 + 2 * v1 + v2) =
      (2 * w0 + w1) * v0 + (2 * w0 + 2 * w1) * v1 + w1 * v2 := by
  rw [Nat.mul_add w0 (2 * v0) (2 * v1), Nat.mul_add w1 (v0 + 2 * v1) v2, Nat.mul_add w1 v0 (2 * v1)]
  rw [mul2_comm_mid w0 v0, mul2_comm_mid w0 v1, mul2_comm_mid w1 v1]
  rw [← Nat.add_assoc ((2 * w0) * v0 + (2 * w0) * v1) (w1 * v0 + (2 * w1) * v1) (w1 * v2)]
  rw [interleave4 ((2 * w0) * v0) ((2 * w0) * v1) (w1 * v0) ((2 * w1) * v1)]
  rw [← Nat.add_mul (2 * w0) w1 v0, ← Nat.add_mul (2 * w0) (2 * w1) v1]

private theorem tridiag_mid (Acc cp cc wn vp vc vn : Nat) :
    (Acc + cp * vp + cc * vc) + wn * (vp + 2 * vc + vn) =
      (Acc + (cp + wn) * vp + (cc + 2 * wn) * vc) + wn * vn := by
  rw [Nat.mul_add wn (vp + 2 * vc) vn, Nat.mul_add wn vp (2 * vc), mul2_comm_mid wn vc]
  rw [← Nat.add_assoc (Acc + cp * vp + cc * vc) (wn * vp + (2 * wn) * vc) (wn * vn)]
  rw [Nat.add_assoc Acc (cp * vp) (cc * vc)]
  rw [Nat.add_assoc Acc (cp * vp + cc * vc) (wn * vp + (2 * wn) * vc)]
  rw [interleave4 (cp * vp) (cc * vc) (wn * vp) ((2 * wn) * vc)]
  rw [← Nat.add_mul cp wn vp, ← Nat.add_mul cc (2 * wn) vc]
  rw [← Nat.add_assoc Acc ((cp + wn) * vp) ((cc + 2 * wn) * vc)]

private theorem tridiag_end (Acc c15 c16 w16 v15 v16 : Nat) :
    (Acc + c15 * v15 + c16 * v16) + w16 * (2 * v15 + 2 * v16) =
      Acc + (c15 + 2 * w16) * v15 + (c16 + 2 * w16) * v16 := by
  rw [Nat.mul_add w16 (2 * v15) (2 * v16), mul2_comm_mid w16 v15, mul2_comm_mid w16 v16]
  rw [Nat.add_assoc Acc (c15 * v15) (c16 * v16)]
  rw [Nat.add_assoc Acc (c15 * v15 + c16 * v16) ((2 * w16) * v15 + (2 * w16) * v16)]
  rw [interleave4 (c15 * v15) (c16 * v16) ((2 * w16) * v15) ((2 * w16) * v16)]
  rw [← Nat.add_mul c15 (2 * w16) v15, ← Nat.add_mul c16 (2 * w16) v16]
  rw [← Nat.add_assoc Acc ((c15 + 2 * w16) * v15) ((c16 + 2 * w16) * v16)]

theorem dot17_step (w v : Vec17) : dot17 w (step17 v) = dot17 (stepT17 w) v := by
  unfold dot17 step17 stepT17
  rw [tridiag_init w.y0 w.y1 v.y0 v.y1 v.y2]
  rw [tridiag_mid _ (2 * w.y0 + 2 * w.y1) w.y1 w.y2 v.y1 v.y2 v.y3]
  rw [tridiag_mid _ (w.y1 + 2 * w.y2) w.y2 w.y3 v.y2 v.y3 v.y4]
  rw [tridiag_mid _ (w.y2 + 2 * w.y3) w.y3 w.y4 v.y3 v.y4 v.y5]
  rw [tridiag_mid _ (w.y3 + 2 * w.y4) w.y4 w.y5 v.y4 v.y5 v.y6]
  rw [tridiag_mid _ (w.y4 + 2 * w.y5) w.y5 w.y6 v.y5 v.y6 v.y7]
  rw [tridiag_mid _ (w.y5 + 2 * w.y6) w.y6 w.y7 v.y6 v.y7 v.y8]
  rw [tridiag_mid _ (w.y6 + 2 * w.y7) w.y7 w.y8 v.y7 v.y8 v.y9]
  rw [tridiag_mid _ (w.y7 + 2 * w.y8) w.y8 w.y9 v.y8 v.y9 v.y10]
  rw [tridiag_mid _ (w.y8 + 2 * w.y9) w.y9 w.y10 v.y9 v.y10 v.y11]
  rw [tridiag_mid _ (w.y9 + 2 * w.y10) w.y10 w.y11 v.y10 v.y11 v.y12]
  rw [tridiag_mid _ (w.y10 + 2 * w.y11) w.y11 w.y12 v.y11 v.y12 v.y13]
  rw [tridiag_mid _ (w.y11 + 2 * w.y12) w.y12 w.y13 v.y12 v.y13 v.y14]
  rw [tridiag_mid _ (w.y12 + 2 * w.y13) w.y13 w.y14 v.y13 v.y14 v.y15]
  rw [tridiag_mid _ (w.y13 + 2 * w.y14) w.y14 w.y15 v.y14 v.y15 v.y16]
  rw [tridiag_end _ (w.y14 + 2 * w.y15) w.y15 w.y16 v.y15 v.y16]

theorem dot17_iter_shift (w : Vec17) (m k : Nat) :
    dot17 w (iter17 (k + m)) = dot17 (iterT17 m w) (iter17 k) := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    have h_add : k + (m + 1) = (k + m) + 1 := (Nat.add_assoc k m 1).symm
    rw [h_add]
    show dot17 w (step17 (iter17 (k + m))) = dot17 (iterT17 m (stepT17 w)) (iter17 k)
    rw [dot17_step w (iter17 (k + m)), ih (stepT17 w)]

theorem evenSum17_eq_oddSum17 (k : Nat) :
    dot17 wEven17 (iter17 k) = dot17 wOdd17 (iter17 k) := by
  cases k with
  | zero => rfl
  | succ n =>
    have h_step_eq : stepT17 wEven17 = stepT17 wOdd17 := rfl
    show dot17 wEven17 (step17 (iter17 n)) = dot17 wOdd17 (step17 (iter17 n))
    rw [dot17_step wEven17 (iter17 n), dot17_step wOdd17 (iter17 n), h_step_eq]

theorem evenSum17_closed_pow4 (k : Nat) :
    dot17 wEven17 (iter17 k) = 512 * pow4 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h_step : stepT17 wEven17 = add17 (scale17 2 wEven17) (scale17 2 wOdd17) := rfl
    show dot17 wEven17 (step17 (iter17 k)) = 512 * (4 * pow4 k)
    rw [dot17_step, h_step, dot17_add_left, dot17_scale_left, dot17_scale_left]
    rw [← evenSum17_eq_oddSum17 k, ih]
    have h22 : 2 * (512 * pow4 k) + 2 * (512 * pow4 k) = (2 + 2) * (512 * pow4 k) :=
      (Nat.add_mul 2 2 (512 * pow4 k)).symm
    rw [h22]
    show 4 * (512 * pow4 k) = 512 * (4 * pow4 k)
    rw [← Nat.mul_assoc 4 512 (pow4 k), Nat.mul_comm 4 512, Nat.mul_assoc 512 4 (pow4 k)]

theorem halfEvenSum17_closed_pow4 (k : Nat) :
    dot17 wHalfEven17 (iter17 k) = 256 * pow4 k := by
  cases k with
  | zero => rfl
  | succ k =>
    have h_step : stepT17 wHalfEven17 = add17 wEven17 wOdd17 := rfl
    show dot17 wHalfEven17 (step17 (iter17 k)) = 256 * (4 * pow4 k)
    rw [dot17_step, h_step, dot17_add_left, ← evenSum17_eq_oddSum17 k, evenSum17_closed_pow4 k]
    have h1 : 512 * pow4 k + 512 * pow4 k = 1024 * pow4 k := (Nat.add_mul 512 512 (pow4 k)).symm
    have h2 : 256 * (4 * pow4 k) = 1024 * pow4 k := (Nat.mul_assoc 256 4 (pow4 k)).symm
    rw [h1, h2]

theorem rankR8Even_eq_rankR7Shift_plus_twice_prev (k : Nat) :
    rankR8Even (k + 1) = rankR7OddShift k + 2 * rankR8Even k := by
  have h_vec : iterT17 1 wR8 = add17 wR7Shift (scale17 2 wR8) := rfl
  unfold rankR8Even rankR7OddShift
  rw [dot17_iter_shift wR8 1 k, h_vec, dot17_add_left, dot17_scale_left]

private theorem dot17_wExcess (v : Vec17) : dot17 wExcessR9R8 v = 2 * v.y1 + 2 * v.y3 := by
  unfold dot17 wExcessR9R8
  repeat rw [Nat.zero_mul]
  repeat rw [Nat.zero_add]
  repeat rw [Nat.add_zero]

theorem rankR9Even_eq_rankR8Even_plus_mod32_excess (k : Nat) :
    rankR9Even k = rankR8Even k + (2 * (iter17 k).y1 + 2 * (iter17 k).y3) := by
  have h_w : wR9 = add17 wR8 wExcessR9R8 := rfl
  unfold rankR9Even rankR8Even
  rw [h_w, dot17_add_left, dot17_wExcess]

theorem rankR8Even_chebyshev_quartic (k : Nat) :
    rankR8Even (k + 4) + 20 * rankR8Even (k + 2) + 2 * rankR8Even k =
      8 * rankR8Even (k + 3) + 16 * rankR8Even (k + 1) + 256 * pow4 k := by
  have h_vec :
      add17 (add17 (iterT17 4 wR8) (scale17 20 (iterT17 2 wR8))) (scale17 2 wR8) =
      add17 (add17 (scale17 8 (iterT17 3 wR8)) (scale17 16 (iterT17 1 wR8))) wHalfEven17 := rfl
  have h_eval := congrArg (fun u => dot17 u (iter17 k)) h_vec
  repeat rw [dot17_add_left] at h_eval
  repeat rw [dot17_scale_left] at h_eval
  unfold rankR8Even
  rw [dot17_iter_shift wR8 4 k, dot17_iter_shift wR8 3 k,
      dot17_iter_shift wR8 2 k, dot17_iter_shift wR8 1 k]
  rw [← halfEvenSum17_closed_pow4 k]
  exact h_eval

theorem rankR8Even_order5_recurrence (k : Nat) :
    rankR8Even (k + 5) + 52 * rankR8Even (k + 3) + 66 * rankR8Even (k + 1) =
      12 * rankR8Even (k + 4) + 96 * rankR8Even (k + 2) + 8 * rankR8Even k := by
  have h_vec :
      add17 (add17 (add17 (iterT17 5 wR8) (scale17 52 (iterT17 3 wR8))) (scale17 66 (iterT17 1 wR8))) wEven17 =
      add17 (add17 (add17 (scale17 12 (iterT17 4 wR8)) (scale17 96 (iterT17 2 wR8))) (scale17 8 wR8)) wOdd17 := rfl
  have h_eval := congrArg (fun u => dot17 u (iter17 k)) h_vec
  repeat rw [dot17_add_left] at h_eval
  repeat rw [dot17_scale_left] at h_eval
  rw [← evenSum17_eq_oddSum17 k] at h_eval
  have h_cancelled := Nat.add_right_cancel h_eval
  unfold rankR8Even
  rw [dot17_iter_shift wR8 5 k, dot17_iter_shift wR8 4 k, dot17_iter_shift wR8 3 k,
      dot17_iter_shift wR8 2 k, dot17_iter_shift wR8 1 k]
  exact h_cancelled

theorem rankR9Even_order9_recurrence (k : Nat) :
    rankR9Even (k + 9) + 168 * rankR9Even (k + 7) + 2068 * rankR9Even (k + 5) +
      3024 * rankR9Even (k + 3) + 258 * rankR9Even (k + 1) =
    20 * rankR9Even (k + 8) + 768 * rankR9Even (k + 6) + 3312 * rankR9Even (k + 4) +
      1408 * rankR9Even (k + 2) + 8 * rankR9Even k := by
  have h_vec :
      add17 (add17 (add17 (add17 (add17 (iterT17 9 wR9) (scale17 168 (iterT17 7 wR9)))
        (scale17 2068 (iterT17 5 wR9))) (scale17 3024 (iterT17 3 wR9)))
        (scale17 258 (iterT17 1 wR9))) (scale17 2 wEven17) =
      add17 (add17 (add17 (add17 (add17 (scale17 20 (iterT17 8 wR9)) (scale17 768 (iterT17 6 wR9)))
        (scale17 3312 (iterT17 4 wR9))) (scale17 1408 (iterT17 2 wR9)))
        (scale17 8 wR9)) (scale17 2 wOdd17) := rfl
  have h_eval := congrArg (fun u => dot17 u (iter17 k)) h_vec
  repeat rw [dot17_add_left] at h_eval
  repeat rw [dot17_scale_left] at h_eval
  rw [← evenSum17_eq_oddSum17 k] at h_eval
  have h_cancelled := Nat.add_right_cancel h_eval
  unfold rankR9Even
  rw [dot17_iter_shift wR9 9 k, dot17_iter_shift wR9 8 k, dot17_iter_shift wR9 7 k,
      dot17_iter_shift wR9 6 k, dot17_iter_shift wR9 5 k, dot17_iter_shift wR9 4 k,
      dot17_iter_shift wR9 3 k, dot17_iter_shift wR9 2 k, dot17_iter_shift wR9 1 k]
  exact h_cancelled

theorem r8_r9_prefix_and_h24_h25_trifurcation :
    [rankR8Even 0, rankR8Even 1, rankR8Even 2, rankR8Even 3, rankR8Even 4,
     rankR8Even 5, rankR8Even 6, rankR8Even 7, rankR8Even 8, rankR8Even 9] =
    [1, 12, 92, 576, 3214, 16664, 82160, 390656, 1807780, 8192496] ∧
    [rankR9Even 0, rankR9Even 1, rankR9Even 2, rankR9Even 3, rankR9Even 4,
     rankR9Even 5, rankR9Even 6, rankR9Even 7, rankR9Even 8, rankR9Even 9] =
    [1, 12, 92, 576, 3214, 16664, 82160, 390656, 1807782, 8192552] ∧
    rankR8Even 8 + 2 = rankR9Even 8 ∧
    sumBinomUpTo 16 8 - rankR8Even 4 = 35989 ∧
    sumBinomUpTo 17 8 - rankR9Even 4 = 62322 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end SetCoverR8R9Mod32Dyadic

#print axioms SetCoverR8R9Mod32Dyadic.isEven_add_succ_eq_one
#print axioms SetCoverR8R9Mod32Dyadic.isEven_add_two
#print axioms SetCoverR8R9Mod32Dyadic.nuPow2_pair_constancy
#print axioms SetCoverR8R9Mod32Dyadic.nuPow2_half_period_complement
#print axioms SetCoverR8R9Mod32Dyadic.nuPow2_period_double_pow2
#print axioms SetCoverR8R9Mod32Dyadic.r8_dyadic_kernel_mod16_window
#print axioms SetCoverR8R9Mod32Dyadic.sumBinomUpTo_pascal_split
#print axioms SetCoverR8R9Mod32Dyadic.even_threshold_active_corank_additivity
#print axioms SetCoverR8R9Mod32Dyadic.odd_gap_full_nullity_doubling
#print axioms SetCoverR8R9Mod32Dyadic.even_threshold_full_nullity_additivity
#print axioms SetCoverR8R9Mod32Dyadic.dot17_add_left
#print axioms SetCoverR8R9Mod32Dyadic.dot17_scale_left
#print axioms SetCoverR8R9Mod32Dyadic.dot17_step
#print axioms SetCoverR8R9Mod32Dyadic.dot17_iter_shift
#print axioms SetCoverR8R9Mod32Dyadic.evenSum17_eq_oddSum17
#print axioms SetCoverR8R9Mod32Dyadic.evenSum17_closed_pow4
#print axioms SetCoverR8R9Mod32Dyadic.halfEvenSum17_closed_pow4
#print axioms SetCoverR8R9Mod32Dyadic.rankR8Even_eq_rankR7Shift_plus_twice_prev
#print axioms SetCoverR8R9Mod32Dyadic.rankR9Even_eq_rankR8Even_plus_mod32_excess
#print axioms SetCoverR8R9Mod32Dyadic.rankR8Even_chebyshev_quartic
#print axioms SetCoverR8R9Mod32Dyadic.rankR8Even_order5_recurrence
#print axioms SetCoverR8R9Mod32Dyadic.rankR9Even_order9_recurrence
#print axioms SetCoverR8R9Mod32Dyadic.r8_r9_prefix_and_h24_h25_trifurcation
