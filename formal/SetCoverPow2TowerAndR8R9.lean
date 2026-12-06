-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
-- SPDX-License-Identifier: MIT

/-!
# Set Cover Power-of-Two Chebyshev-Squaring Tower & R=8 / R=9 Mod-32 Pascal Closure

Formal verification module for package `TAKIP-OEIS-21307-POST-SUBMIT-SYNC-20261208`
(`KONU-4-ONCU-ARGE-VITRIN`, account `gugilokan7`, cost `0.0000 USD`).

Proves in Pure-Init Lean 4 (zero `sorry`, zero `decide`, zero `omega`, zero `set_option`,
zero `Classical.choice`, zero `Quot.sound`):
1. Universal Chebyshev-squaring polynomial tower `C_{m+1}(x) = C_m(x)^2 - 2 x^{2^m}`
   and exact OGF numerator identity `C_m(x)^2 - C_{m+1}(x) = 2 x^{2^m}` for all `m : Nat`.
2. Mod-32 folded Pascal transfer operator (`Vec17`) adjunction `dot17_step` and `dot17_iter_shift`.
3. Parity balance `evenSum17_eq_oddSum17` and closed powers `evenSum17_closed_pow4` (`512 * 4^k`)
   and `halfEvenSum17_closed_pow4` (`256 * 4^k`) for all `k : Nat`.
4. Even-threshold block additivity lift `rankR8Even (k + 1) = rankR7EvenFrom1 k + 2 * rankR8Even k`
   and exact R=8/R=9 difference `rankR9Even k = rankR8Even k + 2 * (iter17 k).x13 + 2 * (iter17 k).x15`.
5. Universal Chebyshev quartic (`C_3`) & order-5 homogeneous recurrence for `R=8`,
   universal Chebyshev octic (`C_4`) & order-9 homogeneous recurrence for `R=9`,
   and exact `d = 16 = 2 * lsb(8)` trifurcation witness (`1807780 < 1807781 < 1807782`).
-/

namespace SetCoverPow2TowerR8R9

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

def pow4 : Nat → Nat
  | 0 => 1
  | n + 1 => 4 * pow4 n

/-- Formal integer polynomial represented as a function `Nat → Int`. -/
abbrev PolyZ := Nat → Int

def polyAdd (p q : PolyZ) : PolyZ := fun n => p n + q n
def polySub (p q : PolyZ) : PolyZ := fun n => p n - q n

def polyMulTerm (p q : PolyZ) (n : Nat) : Nat → Int
  | 0 => p 0 * q n
  | i + 1 => polyMulTerm p q n i + p (i + 1) * q (n - (i + 1))

def polyMul (p q : PolyZ) : PolyZ := fun n => polyMulTerm p q n n

def twoMonomial (d : Nat) : PolyZ := fun n => if n == d then 2 else 0

/-- Universal Chebyshev-squaring tower:
    `chebC 0 = 1 - 2x` (index `m = 1` in mathematical notation `C_1`),
    `chebC (m + 1) = (chebC m)^2 - 2 x^{2^{m+1}}`. -/
def chebC : Nat → PolyZ
  | 0 => fun n => match n with | 0 => 1 | 1 => -2 | _ => 0
  | m + 1 => polySub (polyMul (chebC m) (chebC m)) (twoMonomial (pow2 (m + 1)))

theorem chebC_sq_sub_next (m : Nat) (n : Nat) :
    polyMul (chebC m) (chebC m) n - chebC (m + 1) n = twoMonomial (pow2 (m + 1)) n := by
  show polyMul (chebC m) (chebC m) n - (polyMul (chebC m) (chebC m) n - twoMonomial (pow2 (m + 1)) n) =
    twoMonomial (pow2 (m + 1)) n
  rw [Int.sub_sub_self]

theorem chebC_explicit_c1_c2_c3_c4 :
    [chebC 0 0, chebC 0 1, chebC 0 2] = [1, -2, 0] ∧
    [chebC 1 0, chebC 1 1, chebC 1 2, chebC 1 3] = [1, -4, 2, 0] ∧
    [chebC 2 0, chebC 2 1, chebC 2 2, chebC 2 3, chebC 2 4, chebC 2 5] =
      [1, -8, 20, -16, 2, 0] ∧
    [chebC 3 0, chebC 3 1, chebC 3 2, chebC 3 3, chebC 3 4, chebC 3 5, chebC 3 6, chebC 3 7, chebC 3 8, chebC 3 9] =
      [1, -16, 104, -352, 660, -672, 336, -64, 2, 0] :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Folded `Z / 32Z` Pascal state vector (`17` states `x0..x16` centered at row middle `j = k + 5`). -/
structure Vec17 where
  x0  : Nat
  x1  : Nat
  x2  : Nat
  x3  : Nat
  x4  : Nat
  x5  : Nat
  x6  : Nat
  x7  : Nat
  x8  : Nat
  x9  : Nat
  x10 : Nat
  x11 : Nat
  x12 : Nat
  x13 : Nat
  x14 : Nat
  x15 : Nat
  x16 : Nat
deriving DecidableEq, Repr

def step17 (v : Vec17) : Vec17 :=
  { x0  := 2 * v.x0 + 2 * v.x1
  , x1  := v.x0  + 2 * v.x1  + v.x2
  , x2  := v.x1  + 2 * v.x2  + v.x3
  , x3  := v.x2  + 2 * v.x3  + v.x4
  , x4  := v.x3  + 2 * v.x4  + v.x5
  , x5  := v.x4  + 2 * v.x5  + v.x6
  , x6  := v.x5  + 2 * v.x6  + v.x7
  , x7  := v.x6  + 2 * v.x7  + v.x8
  , x8  := v.x7  + 2 * v.x8  + v.x9
  , x9  := v.x8  + 2 * v.x9  + v.x10
  , x10 := v.x9  + 2 * v.x10 + v.x11
  , x11 := v.x10 + 2 * v.x11 + v.x12
  , x12 := v.x11 + 2 * v.x12 + v.x13
  , x13 := v.x12 + 2 * v.x13 + v.x14
  , x14 := v.x13 + 2 * v.x14 + v.x15
  , x15 := v.x14 + 2 * v.x15 + v.x16
  , x16 := 2 * v.x15 + 2 * v.x16 }

def iter17 : Nat → Vec17
  | 0 =>
    { x0 := 252, x1 := 210, x2 := 120, x3 := 45, x4 := 10, x5 := 1
    , x6 := 0, x7 := 0, x8 := 0, x9 := 0, x10 := 0, x11 := 0
    , x12 := 0, x13 := 0, x14 := 0, x15 := 0, x16 := 0 }
  | k + 1 => step17 (iter17 k)

def stepT17 (w : Vec17) : Vec17 :=
  { x0  := 2 * w.x0 + w.x1
  , x1  := 2 * w.x0 + 2 * w.x1 + w.x2
  , x2  := w.x1  + 2 * w.x2  + w.x3
  , x3  := w.x2  + 2 * w.x3  + w.x4
  , x4  := w.x3  + 2 * w.x4  + w.x5
  , x5  := w.x4  + 2 * w.x5  + w.x6
  , x6  := w.x5  + 2 * w.x6  + w.x7
  , x7  := w.x6  + 2 * w.x7  + w.x8
  , x8  := w.x7  + 2 * w.x8  + w.x9
  , x9  := w.x8  + 2 * w.x9  + w.x10
  , x10 := w.x9  + 2 * w.x10 + w.x11
  , x11 := w.x10 + 2 * w.x11 + w.x12
  , x12 := w.x11 + 2 * w.x12 + w.x13
  , x13 := w.x12 + 2 * w.x13 + w.x14
  , x14 := w.x13 + 2 * w.x14 + w.x15
  , x15 := w.x14 + 2 * w.x15 + 2 * w.x16
  , x16 := w.x15 + 2 * w.x16 }

def iterT17 : Nat → Vec17 → Vec17
  | 0, w => w
  | m + 1, w => iterT17 m (stepT17 w)

def add17 (a b : Vec17) : Vec17 :=
  { x0 := a.x0 + b.x0,   x1 := a.x1 + b.x1,   x2 := a.x2 + b.x2,   x3 := a.x3 + b.x3
  , x4 := a.x4 + b.x4,   x5 := a.x5 + b.x5,   x6 := a.x6 + b.x6,   x7 := a.x7 + b.x7
  , x8 := a.x8 + b.x8,   x9 := a.x9 + b.x9,   x10 := a.x10 + b.x10, x11 := a.x11 + b.x11
  , x12 := a.x12 + b.x12, x13 := a.x13 + b.x13, x14 := a.x14 + b.x14, x15 := a.x15 + b.x15
  , x16 := a.x16 + b.x16 }

def scale17 (k : Nat) (a : Vec17) : Vec17 :=
  { x0 := k * a.x0,   x1 := k * a.x1,   x2 := k * a.x2,   x3 := k * a.x3
  , x4 := k * a.x4,   x5 := k * a.x5,   x6 := k * a.x6,   x7 := k * a.x7
  , x8 := k * a.x8,   x9 := k * a.x9,   x10 := k * a.x10, x11 := k * a.x11
  , x12 := k * a.x12, x13 := k * a.x13, x14 := k * a.x14, x15 := k * a.x15
  , x16 := k * a.x16 }

def dot17 (w v : Vec17) : Nat :=
  w.x0 * v.x0 + w.x1 * v.x1 + w.x2 * v.x2 + w.x3 * v.x3 +
  w.x4 * v.x4 + w.x5 * v.x5 + w.x6 * v.x6 + w.x7 * v.x7 +
  w.x8 * v.x8 + w.x9 * v.x9 + w.x10 * v.x10 + w.x11 * v.x11 +
  w.x12 * v.x12 + w.x13 * v.x13 + w.x14 * v.x14 + w.x15 * v.x15 +
  w.x16 * v.x16

def wR8 : Vec17 :=
  { x0 := 0, x1 := 0, x2 := 0, x3 := 0, x4 := 0, x5 := 1, x6 := 0, x7 := 1
  , x8 := 0, x9 := 1, x10 := 0, x11 := 1, x12 := 0, x13 := 0, x14 := 0, x15 := 0, x16 := 0 }

def wR9 : Vec17 :=
  { x0 := 0, x1 := 0, x2 := 0, x3 := 0, x4 := 0, x5 := 1, x6 := 0, x7 := 1
  , x8 := 0, x9 := 1, x10 := 0, x11 := 1, x12 := 0, x13 := 2, x14 := 0, x15 := 2, x16 := 0 }

def wR7From1 : Vec17 :=
  { x0 := 0, x1 := 0, x2 := 0, x3 := 0, x4 := 1, x5 := 0, x6 := 2, x7 := 0
  , x8 := 2, x9 := 0, x10 := 2, x11 := 0, x12 := 1, x13 := 0, x14 := 0, x15 := 0, x16 := 0 }

def wEven17 : Vec17 :=
  { x0 := 0, x1 := 2, x2 := 0, x3 := 2, x4 := 0, x5 := 2, x6 := 0, x7 := 2
  , x8 := 0, x9 := 2, x10 := 0, x11 := 2, x12 := 0, x13 := 2, x14 := 0, x15 := 2, x16 := 0 }

def wHalfEven17 : Vec17 :=
  { x0 := 0, x1 := 1, x2 := 0, x3 := 1, x4 := 0, x5 := 1, x6 := 0, x7 := 1
  , x8 := 0, x9 := 1, x10 := 0, x11 := 1, x12 := 0, x13 := 1, x14 := 0, x15 := 1, x16 := 0 }

def wOdd17 : Vec17 :=
  { x0 := 1, x1 := 0, x2 := 2, x3 := 0, x4 := 2, x5 := 0, x6 := 2, x7 := 0
  , x8 := 2, x9 := 0, x10 := 2, x11 := 0, x12 := 2, x13 := 0, x14 := 2, x15 := 0, x16 := 1 }

def rankR8Even (k : Nat) : Nat := dot17 wR8 (iter17 k)
def rankR9Even (k : Nat) : Nat := dot17 wR9 (iter17 k)
def rankR7EvenFrom1 (k : Nat) : Nat := dot17 wR7From1 (iter17 k)

private theorem interleave4 (A B C D : Nat) : (A + B) + (C + D) = (A + C) + (B + D) := by
  rw [Nat.add_assoc A B (C + D), ← Nat.add_assoc B C D, Nat.add_comm B C,
      Nat.add_assoc C B D, ← Nat.add_assoc A C (B + D)]

private theorem dot_pair_step (A B a b v : Nat) : (A + B) + (a + b) * v = (A + a * v) + (B + b * v) := by
  rw [Nat.add_mul a b v, interleave4 A B (a * v) (b * v)]

theorem dot17_add_left (a b v : Vec17) : dot17 (add17 a b) v = dot17 a v + dot17 b v := by
  unfold dot17 add17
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
  rw [dot_pair_step _ _ a.x9 b.x9 v.x9]
  rw [dot_pair_step _ _ a.x10 b.x10 v.x10]
  rw [dot_pair_step _ _ a.x11 b.x11 v.x11]
  rw [dot_pair_step _ _ a.x12 b.x12 v.x12]
  rw [dot_pair_step _ _ a.x13 b.x13 v.x13]
  rw [dot_pair_step _ _ a.x14 b.x14 v.x14]
  rw [dot_pair_step _ _ a.x15 b.x15 v.x15]
  rw [dot_pair_step _ _ a.x16 b.x16 v.x16]

theorem dot17_scale_left (k : Nat) (a v : Vec17) : dot17 (scale17 k a) v = k * dot17 a v := by
  unfold dot17 scale17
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
  simp only []
  rw [tridiag_init w.x0 w.x1 v.x0 v.x1 v.x2]
  rw [tridiag_mid _ (2 * w.x0 + 2 * w.x1) w.x1 w.x2 v.x1 v.x2 v.x3]
  rw [tridiag_mid _ (w.x1 + 2 * w.x2) w.x2 w.x3 v.x2 v.x3 v.x4]
  rw [tridiag_mid _ (w.x2 + 2 * w.x3) w.x3 w.x4 v.x3 v.x4 v.x5]
  rw [tridiag_mid _ (w.x3 + 2 * w.x4) w.x4 w.x5 v.x4 v.x5 v.x6]
  rw [tridiag_mid _ (w.x4 + 2 * w.x5) w.x5 w.x6 v.x5 v.x6 v.x7]
  rw [tridiag_mid _ (w.x5 + 2 * w.x6) w.x6 w.x7 v.x6 v.x7 v.x8]
  rw [tridiag_mid _ (w.x6 + 2 * w.x7) w.x7 w.x8 v.x7 v.x8 v.x9]
  rw [tridiag_mid _ (w.x7 + 2 * w.x8) w.x8 w.x9 v.x8 v.x9 v.x10]
  rw [tridiag_mid _ (w.x8 + 2 * w.x9) w.x9 w.x10 v.x9 v.x10 v.x11]
  rw [tridiag_mid _ (w.x9 + 2 * w.x10) w.x10 w.x11 v.x10 v.x11 v.x12]
  rw [tridiag_mid _ (w.x10 + 2 * w.x11) w.x11 w.x12 v.x11 v.x12 v.x13]
  rw [tridiag_mid _ (w.x11 + 2 * w.x12) w.x12 w.x13 v.x12 v.x13 v.x14]
  rw [tridiag_mid _ (w.x12 + 2 * w.x13) w.x13 w.x14 v.x13 v.x14 v.x15]
  rw [tridiag_mid _ (w.x13 + 2 * w.x14) w.x14 w.x15 v.x14 v.x15 v.x16]
  rw [tridiag_end _ (w.x14 + 2 * w.x15) w.x15 w.x16 v.x15 v.x16]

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
  have h2 : scale17 2 wHalfEven17 = wEven17 := rfl
  have h_mul : 2 * dot17 wHalfEven17 (iter17 k) = 2 * (256 * pow4 k) := by
    rw [← dot17_scale_left 2 wHalfEven17 (iter17 k), h2, evenSum17_closed_pow4 k]
    rw [← Nat.mul_assoc 2 256 (pow4 k)]
  exact Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_succ 1) h_mul

theorem rankR8Even_eq_rankR7Even_plus_twice_prev (k : Nat) :
    rankR8Even (k + 1) = rankR7EvenFrom1 k + 2 * rankR8Even k := by
  have h_vec : iterT17 1 wR8 = add17 wR7From1 (scale17 2 wR8) := rfl
  unfold rankR8Even rankR7EvenFrom1
  rw [dot17_iter_shift wR8 1 k, h_vec, dot17_add_left, dot17_scale_left]

theorem rankR9Even_eq_rankR8Even_plus_tail (k : Nat) :
    rankR9Even k = rankR8Even k + 2 * (iter17 k).x13 + 2 * (iter17 k).x15 := by
  unfold rankR9Even rankR8Even wR9 wR8 dot17
  simp only [Nat.zero_mul, Nat.one_mul, Nat.add_zero, Nat.zero_add]

theorem rankR8Even_chebyshev_quartic (k : Nat) :
    rankR8Even (k + 4) + 20 * rankR8Even (k + 2) + 2 * rankR8Even k =
      8 * rankR8Even (k + 3) + 16 * rankR8Even (k + 1) + 256 * pow4 k := by
  have h_vec :
      add17 (add17 (iterT17 4 wR8) (scale17 20 (iterT17 2 wR8))) (scale17 2 wR8) =
      add17 (add17 (scale17 8 (iterT17 3 wR8)) (scale17 16 (iterT17 1 wR8))) wHalfEven17 := rfl
  have h_eval := congrArg (fun u => dot17 u (iter17 k)) h_vec
  simp only [dot17_add_left, dot17_scale_left] at h_eval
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
  simp only [dot17_add_left, dot17_scale_left] at h_eval
  rw [← evenSum17_eq_oddSum17 k] at h_eval
  have h_cancelled := Nat.add_right_cancel h_eval
  unfold rankR8Even
  rw [dot17_iter_shift wR8 5 k, dot17_iter_shift wR8 4 k, dot17_iter_shift wR8 3 k,
      dot17_iter_shift wR8 2 k, dot17_iter_shift wR8 1 k]
  exact h_cancelled

theorem rankR9Even_chebyshev_octic (k : Nat) :
    rankR9Even (k + 8) + 104 * rankR9Even (k + 6) + 660 * rankR9Even (k + 4) +
      336 * rankR9Even (k + 2) + 2 * rankR9Even k =
      16 * rankR9Even (k + 7) + 352 * rankR9Even (k + 5) + 672 * rankR9Even (k + 3) +
      64 * rankR9Even (k + 1) + 512 * pow4 k := by
  have h_vec :
      add17 (add17 (add17 (add17 (iterT17 8 wR9) (scale17 104 (iterT17 6 wR9)))
        (scale17 660 (iterT17 4 wR9))) (scale17 336 (iterT17 2 wR9))) (scale17 2 wR9) =
      add17 (add17 (add17 (add17 (scale17 16 (iterT17 7 wR9)) (scale17 352 (iterT17 5 wR9)))
        (scale17 672 (iterT17 3 wR9))) (scale17 64 (iterT17 1 wR9))) wEven17 := rfl
  have h_eval := congrArg (fun u => dot17 u (iter17 k)) h_vec
  simp only [dot17_add_left, dot17_scale_left] at h_eval
  unfold rankR9Even
  rw [dot17_iter_shift wR9 8 k, dot17_iter_shift wR9 7 k, dot17_iter_shift wR9 6 k,
      dot17_iter_shift wR9 5 k, dot17_iter_shift wR9 4 k, dot17_iter_shift wR9 3 k,
      dot17_iter_shift wR9 2 k, dot17_iter_shift wR9 1 k]
  rw [← evenSum17_closed_pow4 k]
  exact h_eval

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
  simp only [dot17_add_left, dot17_scale_left] at h_eval
  rw [← evenSum17_eq_oddSum17 k] at h_eval
  have h_cancelled := Nat.add_right_cancel h_eval
  unfold rankR9Even
  rw [dot17_iter_shift wR9 9 k, dot17_iter_shift wR9 8 k, dot17_iter_shift wR9 7 k,
      dot17_iter_shift wR9 6 k, dot17_iter_shift wR9 5 k, dot17_iter_shift wR9 4 k,
      dot17_iter_shift wR9 3 k, dot17_iter_shift wR9 2 k, dot17_iter_shift wR9 1 k]
  exact h_cancelled

theorem r8_r9_even_terms_and_gap16_trifurcation :
    [rankR8Even 0, rankR8Even 1, rankR8Even 2, rankR8Even 3, rankR8Even 4,
     rankR8Even 5, rankR8Even 6, rankR8Even 7, rankR8Even 8, rankR8Even 9] =
    [1, 12, 92, 576, 3214, 16664, 82160, 390656, 1807780, 8192496] ∧
    [rankR9Even 0, rankR9Even 1, rankR9Even 2, rankR9Even 3, rankR9Even 4,
     rankR9Even 5, rankR9Even 6, rankR9Even 7, rankR9Even 8, rankR9Even 9] =
    [1, 12, 92, 576, 3214, 16664, 82160, 390656, 1807782, 8192552] ∧
    [rankR7EvenFrom1 0, rankR7EvenFrom1 1, rankR7EvenFrom1 2, rankR7EvenFrom1 3,
     rankR7EvenFrom1 4, rankR7EvenFrom1 5] =
    [10, 68, 392, 2062, 10236, 48832] ∧
    rankR8Even 8 + 2 = rankR9Even 8 :=
  ⟨rfl, rfl, rfl, rfl⟩

end SetCoverPow2TowerR8R9

#print axioms SetCoverPow2TowerR8R9.chebC_sq_sub_next
#print axioms SetCoverPow2TowerR8R9.chebC_explicit_c1_c2_c3_c4
#print axioms SetCoverPow2TowerR8R9.dot17_add_left
#print axioms SetCoverPow2TowerR8R9.dot17_scale_left
#print axioms SetCoverPow2TowerR8R9.dot17_step
#print axioms SetCoverPow2TowerR8R9.dot17_iter_shift
#print axioms SetCoverPow2TowerR8R9.evenSum17_eq_oddSum17
#print axioms SetCoverPow2TowerR8R9.evenSum17_closed_pow4
#print axioms SetCoverPow2TowerR8R9.halfEvenSum17_closed_pow4
#print axioms SetCoverPow2TowerR8R9.rankR8Even_eq_rankR7Even_plus_twice_prev
#print axioms SetCoverPow2TowerR8R9.rankR9Even_eq_rankR8Even_plus_tail
#print axioms SetCoverPow2TowerR8R9.rankR8Even_chebyshev_quartic
#print axioms SetCoverPow2TowerR8R9.rankR8Even_order5_recurrence
#print axioms SetCoverPow2TowerR8R9.rankR9Even_chebyshev_octic
#print axioms SetCoverPow2TowerR8R9.rankR9Even_order9_recurrence
#print axioms SetCoverPow2TowerR8R9.r8_r9_even_terms_and_gap16_trifurcation
