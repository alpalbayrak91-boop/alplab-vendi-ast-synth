-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
-- SPDX-License-Identifier: MIT

/-!
# Set Cover Even-Threshold GL_4(GF(2)) Block Decoupling & R=6 / R=7 Mod-16 Pascal Closure

Formal verification module for package `TAKIP-OEIS-21307-ANUM-SYNC-20261208`
(`KONU-4-ONCU-ARGE-VITRIN`, account `mahmutmaho3169`, cost `0.0000 USD`).

Transparency note: zero `sorry`, zero `decide`, zero `omega`, zero `set_option`,
zero `Classical.choice`, and zero `Quot.sound`.
-/

namespace SetCoverEvenThresholdR6R7

structure Char2Group (α : Type) where
  zero : α
  add : α → α → α
  add_assoc : ∀ a b c : α, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : α, add a b = add b a
  zero_add : ∀ a : α, add zero a = a
  add_zero : ∀ a : α, add a zero = a
  add_self : ∀ a : α, add a a = zero

structure Block4 (α : Type) where
  m00 : α
  m01 : α
  m02 : α
  m03 : α
  m10 : α
  m11 : α
  m12 : α
  m13 : α
  m20 : α
  m21 : α
  m22 : α
  m23 : α
  m30 : α
  m31 : α
  m32 : α
  m33 : α
deriving DecidableEq, Repr

def mulL {α : Type} (G : Char2Group α) (M : Block4 α) : Block4 α :=
  { m00 := M.m00
  , m01 := M.m01
  , m02 := M.m02
  , m03 := M.m03
  , m10 := G.add M.m10 M.m20
  , m11 := G.add M.m11 M.m21
  , m12 := G.add M.m12 M.m22
  , m13 := G.add M.m13 M.m23
  , m20 := G.add M.m00 M.m20
  , m21 := G.add M.m01 M.m21
  , m22 := G.add M.m02 M.m22
  , m23 := G.add M.m03 M.m23
  , m30 := G.add (G.add M.m10 M.m20) M.m30
  , m31 := G.add (G.add M.m11 M.m21) M.m31
  , m32 := G.add (G.add M.m12 M.m22) M.m32
  , m33 := G.add (G.add M.m13 M.m23) M.m33 }

def mulLInv {α : Type} (G : Char2Group α) (M : Block4 α) : Block4 α :=
  { m00 := M.m00
  , m01 := M.m01
  , m02 := M.m02
  , m03 := M.m03
  , m10 := G.add (G.add M.m00 M.m10) M.m20
  , m11 := G.add (G.add M.m01 M.m11) M.m21
  , m12 := G.add (G.add M.m02 M.m12) M.m22
  , m13 := G.add (G.add M.m03 M.m13) M.m23
  , m20 := G.add M.m00 M.m20
  , m21 := G.add M.m01 M.m21
  , m22 := G.add M.m02 M.m22
  , m23 := G.add M.m03 M.m23
  , m30 := G.add M.m10 M.m30
  , m31 := G.add M.m11 M.m31
  , m32 := G.add M.m12 M.m32
  , m33 := G.add M.m13 M.m33 }

def mulR {α : Type} (G : Char2Group α) (M : Block4 α) : Block4 α :=
  { m00 := M.m00, m01 := M.m01, m02 := G.add M.m01 M.m02, m03 := M.m03
  , m10 := M.m10, m11 := M.m11, m12 := G.add M.m11 M.m12, m13 := M.m13
  , m20 := M.m20, m21 := M.m21, m22 := G.add M.m21 M.m22, m23 := M.m23
  , m30 := M.m30, m31 := M.m31, m32 := G.add M.m31 M.m32, m33 := M.m33 }

def evenThresholdRaw {α : Type} (G : Char2Group α) (A B : α) : Block4 α :=
  { m00 := A, m01 := G.zero, m02 := G.zero, m03 := G.zero
  , m10 := A, m11 := A,      m12 := G.zero, m13 := G.zero
  , m20 := A, m21 := G.zero, m22 := A,      m23 := G.zero
  , m30 := B, m31 := A,      m32 := A,      m33 := A }

def evenThresholdDecoupled {α : Type} (G : Char2Group α) (A B : α) : Block4 α :=
  { m00 := A, m01 := G.zero, m02 := G.zero, m03 := G.zero
  , m10 := G.zero, m11 := A, m12 := G.zero, m13 := G.zero
  , m20 := G.zero, m21 := G.zero, m22 := A, m23 := G.zero
  , m30 := B, m31 := G.zero, m32 := G.zero, m33 := A }

private theorem cancel_left {α : Type} (G : Char2Group α) (x y : α) :
    G.add x (G.add x y) = y := by
  rw [← G.add_assoc x x y, G.add_self x, G.zero_add y]

private theorem cancel_mid4 {α : Type} (G : Char2Group α) (a b c : α) :
    G.add (G.add a (G.add b c)) (G.add a c) = b := by
  calc
    G.add (G.add a (G.add b c)) (G.add a c)
        = G.add a (G.add (G.add b c) (G.add c a)) := by
          rw [G.add_comm a c, G.add_assoc a (G.add b c) (G.add c a)]
    _ = G.add a (G.add b (G.add (G.add c c) a)) := by
          rw [G.add_assoc b c (G.add c a), ← G.add_assoc c c a]
    _ = G.add a (G.add b a) := by
          rw [G.add_self c, G.zero_add a]
    _ = b := by
          rw [G.add_comm b a, cancel_left G a b]

private theorem cancel_mid4_left {α : Type} (G : Char2Group α) (a b c : α) :
    G.add (G.add (G.add a b) c) (G.add a c) = b := by
  rw [G.add_assoc a b c, cancel_mid4 G a b c]

theorem gl4_L_left_inv {α : Type} (G : Char2Group α) (M : Block4 α) :
    mulLInv G (mulL G M) = M := by
  cases M
  simp only [mulL, mulLInv, cancel_mid4 G, cancel_left G]

theorem gl4_L_right_inv {α : Type} (G : Char2Group α) (M : Block4 α) :
    mulL G (mulLInv G M) = M := by
  cases M
  simp only [mulL, mulLInv, cancel_mid4_left G, cancel_left G]

theorem gl4_R_involutive {α : Type} (G : Char2Group α) (M : Block4 α) :
    mulR G (mulR G M) = M := by
  cases M
  simp only [mulR, cancel_left G]

theorem even_threshold_block4_decoupling {α : Type} (G : Char2Group α) (A B : α) :
    mulR G (mulL G (evenThresholdRaw G A B)) = evenThresholdDecoupled G A B := by
  simp only [evenThresholdRaw, evenThresholdDecoupled, mulL, mulR,
    G.add_self, G.add_zero, G.zero_add]

structure Vec9 where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
  x4 : Nat
  x5 : Nat
  x6 : Nat
  x7 : Nat
  x8 : Nat
deriving DecidableEq, Repr

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

def pow4 : Nat → Nat
  | 0 => 1
  | n + 1 => 4 * pow4 n

def step9 (v : Vec9) : Vec9 :=
  { x0 := 2 * v.x0 + 2 * v.x1
  , x1 := v.x0 + 2 * v.x1 + v.x2
  , x2 := v.x1 + 2 * v.x2 + v.x3
  , x3 := v.x2 + 2 * v.x3 + v.x4
  , x4 := v.x3 + 2 * v.x4 + v.x5
  , x5 := v.x4 + 2 * v.x5 + v.x6
  , x6 := v.x5 + 2 * v.x6 + v.x7
  , x7 := v.x6 + 2 * v.x7 + v.x8
  , x8 := 2 * v.x7 + 2 * v.x8 }

def iter9 : Nat → Vec9
  | 0 => { x0 := 0, x1 := 0, x2 := 0, x3 := 0, x4 := 1, x5 := 8, x6 := 28, x7 := 56, x8 := 70 }
  | k + 1 => step9 (iter9 k)

def stepT (w : Vec9) : Vec9 :=
  { x0 := 2 * w.x0 + w.x1
  , x1 := 2 * w.x0 + 2 * w.x1 + w.x2
  , x2 := w.x1 + 2 * w.x2 + w.x3
  , x3 := w.x2 + 2 * w.x3 + w.x4
  , x4 := w.x3 + 2 * w.x4 + w.x5
  , x5 := w.x4 + 2 * w.x5 + w.x6
  , x6 := w.x5 + 2 * w.x6 + w.x7
  , x7 := w.x6 + 2 * w.x7 + 2 * w.x8
  , x8 := w.x7 + 2 * w.x8 }

def iterT : Nat → Vec9 → Vec9
  | 0, w => w
  | m + 1, w => iterT m (stepT w)

def add9 (a b : Vec9) : Vec9 :=
  { x0 := a.x0 + b.x0, x1 := a.x1 + b.x1, x2 := a.x2 + b.x2
  , x3 := a.x3 + b.x3, x4 := a.x4 + b.x4, x5 := a.x5 + b.x5
  , x6 := a.x6 + b.x6, x7 := a.x7 + b.x7, x8 := a.x8 + b.x8 }

def scale9 (k : Nat) (a : Vec9) : Vec9 :=
  { x0 := k * a.x0, x1 := k * a.x1, x2 := k * a.x2
  , x3 := k * a.x3, x4 := k * a.x4, x5 := k * a.x5
  , x6 := k * a.x6, x7 := k * a.x7, x8 := k * a.x8 }

def dot9 (w v : Vec9) : Nat :=
  w.x0 * v.x0 + w.x1 * v.x1 + w.x2 * v.x2 + w.x3 * v.x3 + w.x4 * v.x4 +
  w.x5 * v.x5 + w.x6 * v.x6 + w.x7 * v.x7 + w.x8 * v.x8

def wR6 : Vec9 := { x0 := 1, x1 := 0, x2 := 0, x3 := 0, x4 := 1, x5 := 0, x6 := 0, x7 := 0, x8 := 0 }
def wR7 : Vec9 := { x0 := 1, x1 := 0, x2 := 2, x3 := 0, x4 := 1, x5 := 0, x6 := 0, x7 := 0, x8 := 0 }
def wR5 : Vec9 := { x0 := 0, x1 := 2, x2 := 0, x3 := 1, x4 := 0, x5 := 1, x6 := 0, x7 := 0, x8 := 0 }
def wEven : Vec9 := { x0 := 1, x1 := 0, x2 := 2, x3 := 0, x4 := 2, x5 := 0, x6 := 2, x7 := 0, x8 := 1 }
def wOdd  : Vec9 := { x0 := 0, x1 := 2, x2 := 0, x3 := 2, x4 := 0, x5 := 2, x6 := 0, x7 := 2, x8 := 0 }
def wMod4 : Vec9 := { x0 := 1, x1 := 0, x2 := 0, x3 := 0, x4 := 2, x5 := 0, x6 := 0, x7 := 0, x8 := 1 }

def rankR6Even (k : Nat) : Nat := dot9 wR6 (iter9 k)
def rankR7Even (k : Nat) : Nat := dot9 wR7 (iter9 k)
def rankR5EvenFrom1 (k : Nat) : Nat := dot9 wR5 (iter9 k)

private theorem interleave4 (A B C D : Nat) : (A + B) + (C + D) = (A + C) + (B + D) := by
  rw [Nat.add_assoc A B (C + D), ← Nat.add_assoc B C D, Nat.add_comm B C,
      Nat.add_assoc C B D, ← Nat.add_assoc A C (B + D)]

private theorem dot_pair_step (A B a b v : Nat) : (A + B) + (a + b) * v = (A + a * v) + (B + b * v) := by
  rw [Nat.add_mul a b v, interleave4 A B (a * v) (b * v)]

theorem dot9_add_left (a b v : Vec9) : dot9 (add9 a b) v = dot9 a v + dot9 b v := by
  unfold dot9 add9
  simp only []
  rw [Nat.add_mul a.x0 b.x0 v.x0]
  rw [dot_pair_step _ _ a.x1 b.x1 v.x1]
  rw [dot_pair_step _ _ a.x2 b.x2 v.x2]
  rw [dot_pair_step _ _ a.x3 b.x3 v.x3]
  rw [dot_pair_step _ _ a.x4 b.x4 v.x4]
  rw [dot_pair_step _ _ a.x5 b.x5 v.x5]
  rw [dot_pair_step _ _ a.x6 b.x6 v.x6]
  rw [dot_pair_step _ _ a.x7 b.x7 v.x7]
  rw [dot_pair_step _ _ a.x8 b.x8 v.x8]

theorem dot9_scale_left (k : Nat) (a v : Vec9) : dot9 (scale9 k a) v = k * dot9 a v := by
  unfold dot9 scale9
  simp only [Nat.mul_add, Nat.mul_assoc]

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

private theorem tridiag_end (Acc c7 c8 w8 v7 v8 : Nat) :
    (Acc + c7 * v7 + c8 * v8) + w8 * (2 * v7 + 2 * v8) =
      Acc + (c7 + 2 * w8) * v7 + (c8 + 2 * w8) * v8 := by
  rw [Nat.mul_add w8 (2 * v7) (2 * v8), mul2_comm_mid w8 v7, mul2_comm_mid w8 v8]
  rw [Nat.add_assoc Acc (c7 * v7) (c8 * v8)]
  rw [Nat.add_assoc Acc (c7 * v7 + c8 * v8) ((2 * w8) * v7 + (2 * w8) * v8)]
  rw [interleave4 (c7 * v7) (c8 * v8) ((2 * w8) * v7) ((2 * w8) * v8)]
  rw [← Nat.add_mul c7 (2 * w8) v7, ← Nat.add_mul c8 (2 * w8) v8]
  rw [← Nat.add_assoc Acc ((c7 + 2 * w8) * v7) ((c8 + 2 * w8) * v8)]

theorem dot9_step (w v : Vec9) : dot9 w (step9 v) = dot9 (stepT w) v := by
  unfold dot9 step9 stepT
  simp only []
  rw [tridiag_init w.x0 w.x1 v.x0 v.x1 v.x2]
  rw [tridiag_mid _ (2 * w.x0 + 2 * w.x1) w.x1 w.x2 v.x1 v.x2 v.x3]
  rw [tridiag_mid _ (w.x1 + 2 * w.x2) w.x2 w.x3 v.x2 v.x3 v.x4]
  rw [tridiag_mid _ (w.x2 + 2 * w.x3) w.x3 w.x4 v.x3 v.x4 v.x5]
  rw [tridiag_mid _ (w.x3 + 2 * w.x4) w.x4 w.x5 v.x4 v.x5 v.x6]
  rw [tridiag_mid _ (w.x4 + 2 * w.x5) w.x5 w.x6 v.x5 v.x6 v.x7]
  rw [tridiag_mid _ (w.x5 + 2 * w.x6) w.x6 w.x7 v.x6 v.x7 v.x8]
  rw [tridiag_end _ (w.x6 + 2 * w.x7) w.x7 w.x8 v.x7 v.x8]

theorem dot9_iter_shift (w : Vec9) (m k : Nat) :
    dot9 w (iter9 (k + m)) = dot9 (iterT m w) (iter9 k) := by
  induction m generalizing w with
  | zero => rfl
  | succ m ih =>
    have h_add : k + (m + 1) = (k + m) + 1 := (Nat.add_assoc k m 1).symm
    rw [h_add]
    show dot9 w (step9 (iter9 (k + m))) = dot9 (iterT m (stepT w)) (iter9 k)
    rw [dot9_step w (iter9 (k + m)), ih (stepT w)]

theorem evenSum_eq_oddSum (k : Nat) :
    dot9 wEven (iter9 k) = dot9 wOdd (iter9 k) := by
  cases k with
  | zero => rfl
  | succ n =>
    have h_step_eq : stepT wEven = stepT wOdd := rfl
    show dot9 wEven (step9 (iter9 n)) = dot9 wOdd (step9 (iter9 n))
    rw [dot9_step wEven (iter9 n), dot9_step wOdd (iter9 n), h_step_eq]

theorem evenSum_closed_pow4 (k : Nat) :
    dot9 wEven (iter9 k) = 128 * pow4 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h_step : stepT wEven = add9 (scale9 2 wEven) (scale9 2 wOdd) := rfl
    show dot9 wEven (step9 (iter9 k)) = 128 * (4 * pow4 k)
    rw [dot9_step, h_step, dot9_add_left, dot9_scale_left, dot9_scale_left]
    rw [← evenSum_eq_oddSum k, ih]
    have h22 : 2 * (128 * pow4 k) + 2 * (128 * pow4 k) = (2 + 2) * (128 * pow4 k) :=
      (Nat.add_mul 2 2 (128 * pow4 k)).symm
    rw [h22]
    show 4 * (128 * pow4 k) = 128 * (4 * pow4 k)
    rw [← Nat.mul_assoc 4 128 (pow4 k), Nat.mul_comm 4 128, Nat.mul_assoc 128 4 (pow4 k)]

theorem mod4Sum_closed_pow4_pow2 (k : Nat) :
    dot9 wMod4 (iter9 k) = 64 * pow4 k + 8 * pow2 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h_step : stepT wMod4 = add9 (scale9 2 wMod4) wOdd := rfl
    show dot9 wMod4 (step9 (iter9 k)) = 64 * (4 * pow4 k) + 8 * (2 * pow2 k)
    rw [dot9_step, h_step, dot9_add_left, dot9_scale_left]
    rw [← evenSum_eq_oddSum k, evenSum_closed_pow4 k, ih]
    rw [Nat.mul_add 2 (64 * pow4 k) (8 * pow2 k)]
    rw [← Nat.mul_assoc 2 64 (pow4 k), ← Nat.mul_assoc 2 8 (pow2 k)]
    have h_pow4 : 128 * pow4 k + 128 * pow4 k = 64 * (4 * pow4 k) := by
      have h1 : 128 * pow4 k + 128 * pow4 k = 256 * pow4 k := (Nat.add_mul 128 128 (pow4 k)).symm
      have h2 : 64 * (4 * pow4 k) = 256 * pow4 k := (Nat.mul_assoc 64 4 (pow4 k)).symm
      rw [h1, h2]
    have h_pow2 : 16 * pow2 k = 8 * (2 * pow2 k) := Nat.mul_assoc 8 2 (pow2 k)
    rw [Nat.add_assoc (128 * pow4 k) (16 * pow2 k) (128 * pow4 k)]
    rw [Nat.add_comm (16 * pow2 k) (128 * pow4 k)]
    rw [← Nat.add_assoc (128 * pow4 k) (128 * pow4 k) (16 * pow2 k)]
    rw [h_pow4, h_pow2]

theorem rankR6Even_eq_rankR5Even_plus_twice_prev (k : Nat) :
    rankR6Even (k + 1) = rankR5EvenFrom1 k + 2 * rankR6Even k := by
  have h_vec : iterT 1 wR6 = add9 wR5 (scale9 2 wR6) := rfl
  unfold rankR6Even rankR5EvenFrom1
  rw [dot9_iter_shift wR6 1 k, h_vec, dot9_add_left, dot9_scale_left]

theorem rankR7Even_eq_rankR6Even_plus_twice_x2 (k : Nat) :
    rankR7Even k = rankR6Even k + 2 * (iter9 k).x2 := by
  unfold rankR7Even rankR6Even wR7 wR6 dot9
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero]
  rw [Nat.add_assoc ((iter9 k).x0) (2 * (iter9 k).x2) ((iter9 k).x4)]
  rw [Nat.add_comm (2 * (iter9 k).x2) ((iter9 k).x4)]
  rw [← Nat.add_assoc ((iter9 k).x0) ((iter9 k).x4) (2 * (iter9 k).x2)]

theorem rankR7Even_chebyshev_quartic (k : Nat) :
    rankR7Even (k + 4) + 20 * rankR7Even (k + 2) + 2 * rankR7Even k =
      8 * rankR7Even (k + 3) + 16 * rankR7Even (k + 1) + 128 * pow4 k := by
  have h_vec :
      add9 (add9 (iterT 4 wR7) (scale9 20 (iterT 2 wR7))) (scale9 2 wR7) =
      add9 (add9 (scale9 8 (iterT 3 wR7)) (scale9 16 (iterT 1 wR7))) wEven := rfl
  have h_eval := congrArg (fun u => dot9 u (iter9 k)) h_vec
  simp only [dot9_add_left, dot9_scale_left] at h_eval
  unfold rankR7Even
  rw [dot9_iter_shift wR7 4 k, dot9_iter_shift wR7 3 k,
      dot9_iter_shift wR7 2 k, dot9_iter_shift wR7 1 k]
  rw [← evenSum_closed_pow4 k]
  exact h_eval

theorem rankR6Even_chebyshev_quartic (k : Nat) :
    rankR6Even (k + 4) + 20 * rankR6Even (k + 2) + 2 * rankR6Even k =
      8 * rankR6Even (k + 3) + 16 * rankR6Even (k + 1) + (64 * pow4 k + 8 * pow2 k) := by
  have h_vec :
      add9 (add9 (iterT 4 wR6) (scale9 20 (iterT 2 wR6))) (scale9 2 wR6) =
      add9 (add9 (scale9 8 (iterT 3 wR6)) (scale9 16 (iterT 1 wR6))) wMod4 := rfl
  have h_eval := congrArg (fun u => dot9 u (iter9 k)) h_vec
  simp only [dot9_add_left, dot9_scale_left] at h_eval
  unfold rankR6Even
  rw [dot9_iter_shift wR6 4 k, dot9_iter_shift wR6 3 k,
      dot9_iter_shift wR6 2 k, dot9_iter_shift wR6 1 k]
  rw [← mod4Sum_closed_pow4_pow2 k]
  exact h_eval

theorem rankR7Even_order5_recurrence (k : Nat) :
    rankR7Even (k + 5) + 52 * rankR7Even (k + 3) + 66 * rankR7Even (k + 1) =
      12 * rankR7Even (k + 4) + 96 * rankR7Even (k + 2) + 8 * rankR7Even k := by
  have h_vec :
      add9 (add9 (add9 (iterT 5 wR7) (scale9 52 (iterT 3 wR7))) (scale9 66 (iterT 1 wR7))) (scale9 2 wEven) =
      add9 (add9 (add9 (scale9 12 (iterT 4 wR7)) (scale9 96 (iterT 2 wR7))) (scale9 8 wR7)) (scale9 2 wOdd) := rfl
  have h_eval := congrArg (fun u => dot9 u (iter9 k)) h_vec
  simp only [dot9_add_left, dot9_scale_left] at h_eval
  rw [← evenSum_eq_oddSum k] at h_eval
  have h_cancelled := Nat.add_right_cancel h_eval
  unfold rankR7Even
  rw [dot9_iter_shift wR7 5 k, dot9_iter_shift wR7 4 k, dot9_iter_shift wR7 3 k,
      dot9_iter_shift wR7 2 k, dot9_iter_shift wR7 1 k]
  exact h_cancelled

theorem rankR6Even_order6_recurrence (k : Nat) :
    rankR6Even (k + 6) + 76 * rankR6Even (k + 4) + 258 * rankR6Even (k + 2) + 16 * rankR6Even k =
      14 * rankR6Even (k + 5) + 200 * rankR6Even (k + 3) + 140 * rankR6Even (k + 1) := by
  have h_vec :
      add9 (add9 (add9 (add9 (iterT 6 wR6) (scale9 76 (iterT 4 wR6))) (scale9 258 (iterT 2 wR6))) (scale9 16 wR6)) (scale9 2 wOdd) =
      add9 (add9 (add9 (scale9 14 (iterT 5 wR6)) (scale9 200 (iterT 3 wR6))) (scale9 140 (iterT 1 wR6))) (scale9 2 wEven) := rfl
  have h_eval := congrArg (fun u => dot9 u (iter9 k)) h_vec
  simp only [dot9_add_left, dot9_scale_left] at h_eval
  rw [← evenSum_eq_oddSum k] at h_eval
  have h_cancelled := Nat.add_right_cancel h_eval
  unfold rankR6Even
  rw [dot9_iter_shift wR6 6 k, dot9_iter_shift wR6 5 k, dot9_iter_shift wR6 4 k,
      dot9_iter_shift wR6 3 k, dot9_iter_shift wR6 2 k, dot9_iter_shift wR6 1 k]
  exact h_cancelled

theorem r6_r7_even_terms_and_gap4_trifurcation :
    [rankR6Even 0, rankR6Even 1, rankR6Even 2, rankR6Even 3, rankR6Even 4,
     rankR6Even 5, rankR6Even 6, rankR6Even 7, rankR6Even 8] =
    [1, 10, 66, 364, 1822, 8604, 39140, 173624, 756724] ∧
    [rankR7Even 0, rankR7Even 1, rankR7Even 2, rankR7Even 3, rankR7Even 4,
     rankR7Even 5, rankR7Even 6, rankR7Even 7, rankR7Even 8] =
    [1, 10, 68, 392, 2062, 10236, 48832, 226336, 1026468] ∧
    [rankR5EvenFrom1 0, rankR5EvenFrom1 1, rankR5EvenFrom1 2, rankR5EvenFrom1 3,
     rankR5EvenFrom1 4, rankR5EvenFrom1 5] =
    [8, 46, 232, 1094, 4960, 21932] ∧
    rankR6Even 2 = 66 ∧ rankR7Even 2 = 68 ∧ rankR6Even 4 = 1822 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end SetCoverEvenThresholdR6R7

#print axioms SetCoverEvenThresholdR6R7.gl4_L_left_inv
#print axioms SetCoverEvenThresholdR6R7.gl4_L_right_inv
#print axioms SetCoverEvenThresholdR6R7.gl4_R_involutive
#print axioms SetCoverEvenThresholdR6R7.even_threshold_block4_decoupling
#print axioms SetCoverEvenThresholdR6R7.dot9_step
#print axioms SetCoverEvenThresholdR6R7.dot9_iter_shift
#print axioms SetCoverEvenThresholdR6R7.evenSum_eq_oddSum
#print axioms SetCoverEvenThresholdR6R7.evenSum_closed_pow4
#print axioms SetCoverEvenThresholdR6R7.mod4Sum_closed_pow4_pow2
#print axioms SetCoverEvenThresholdR6R7.rankR6Even_eq_rankR5Even_plus_twice_prev
#print axioms SetCoverEvenThresholdR6R7.rankR7Even_eq_rankR6Even_plus_twice_x2
#print axioms SetCoverEvenThresholdR6R7.rankR7Even_chebyshev_quartic
#print axioms SetCoverEvenThresholdR6R7.rankR6Even_chebyshev_quartic
#print axioms SetCoverEvenThresholdR6R7.rankR7Even_order5_recurrence
#print axioms SetCoverEvenThresholdR6R7.rankR6Even_order6_recurrence
#print axioms SetCoverEvenThresholdR6R7.r6_r7_even_terms_and_gap4_trifurcation
