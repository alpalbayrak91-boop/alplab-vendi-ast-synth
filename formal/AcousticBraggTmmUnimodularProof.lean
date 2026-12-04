/-
SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
SPDX-License-Identifier: MIT
Pure-Init Lean 4.36.0 (`lake env lean --trust=0 -DwarningAsError=true`) formalization
of unimodular 2x2 acoustic Bragg transfer-matrix algebra, constructive univariate
integer polynomial ring `PolyZ` (`List Int`), Chebyshev second-kind polynomial
homomorphism (`chebPolyS`), Cassini polynomial identity, Fabry-Perot passband roots,
palindromic defect-cavity perfect transmission, and KONU-4 Bragg-Vendi AST spectral
stopband monotonicity.
Zero external imports, zero Classical.choice, zero Quot.sound, zero sorryAx, zero decide.
-/

set_option linter.unusedSimpArgs false

namespace AlpLab.Konu10.AcousticBraggTMM

private theorem int_two_mul (a : Int) : 2 * a = a + a := by
  have h : (1 + 1 : Int) * a = 1 * a + 1 * a := Int.add_mul 1 1 a
  rw [Int.one_mul] at h; exact h
private theorem int_mul_two (a : Int) : a * 2 = a + a := by
  rw [Int.mul_comm, int_two_mul]
private theorem int_three_mul (a : Int) : 3 * a = a + (a + a) := by
  have h : (1 + 2 : Int) * a = 1 * a + 2 * a := Int.add_mul 1 2 a
  rw [Int.one_mul, int_two_mul] at h; exact h
private theorem int_mul_three (a : Int) : a * 3 = a + (a + a) := by
  rw [Int.mul_comm, int_three_mul]
private theorem int_four_mul (a : Int) : 4 * a = a + (a + (a + a)) := by
  have h : (2 + 2 : Int) * a = 2 * a + 2 * a := Int.add_mul 2 2 a
  rw [int_two_mul, Int.add_assoc] at h; exact h
private theorem int_mul_four (a : Int) : a * 4 = a + (a + (a + a)) := by
  rw [Int.mul_comm, int_four_mul]

private theorem cancel0 (a : Int) : a + -a = 0 := Int.add_right_neg a
private theorem cancel0' (a : Int) : -a + a = 0 := Int.add_left_neg a
private theorem cancel0_l (a b : Int) : a + (-a + b) = b := by
  rw [← Int.add_assoc, Int.add_right_neg, Int.zero_add]
private theorem cancel0'_l (a b : Int) : -a + (a + b) = b := by
  rw [← Int.add_assoc, Int.add_left_neg, Int.zero_add]

private theorem cancel1 (a b : Int) : a + (b + -a) = b := by
  rw [Int.add_comm b (-a), cancel0_l]
private theorem cancel1_l (a b c : Int) : a + (b + (-a + c)) = b + c := by
  rw [Int.add_left_comm b (-a) c, cancel0_l]
private theorem cancel2 (a b c : Int) : a + (b + (c + -a)) = b + c := by
  rw [Int.add_comm c (-a), cancel1_l]
private theorem cancel2_l (a b c d : Int) : a + (b + (c + (-a + d))) = b + (c + d) := by
  rw [Int.add_left_comm c (-a) d, cancel1_l]
private theorem cancel3 (a b c d : Int) : a + (b + (c + (d + -a))) = b + (c + d) := by
  rw [Int.add_comm d (-a), cancel2_l]
private theorem cancel3_l (a b c d e : Int) : a + (b + (c + (d + (-a + e)))) = b + (c + (d + e)) := by
  rw [Int.add_left_comm d (-a) e, cancel2_l]
private theorem cancel4 (a b c d e : Int) : a + (b + (c + (d + (e + -a)))) = b + (c + (d + e)) := by
  rw [Int.add_comm e (-a), cancel3_l]
private theorem cancel4_l (a b c d e f : Int) : a + (b + (c + (d + (e + (-a + f))))) = b + (c + (d + (e + f))) := by
  rw [Int.add_left_comm e (-a) f, cancel3_l]
private theorem cancel5 (a b c d e f : Int) : a + (b + (c + (d + (e + (f + -a))))) = b + (c + (d + (e + f))) := by
  rw [Int.add_comm f (-a), cancel4_l]
private theorem cancel5_l (a b c d e f g : Int) : a + (b + (c + (d + (e + (f + (-a + g)))))) = b + (c + (d + (e + (f + g)))) := by
  rw [Int.add_left_comm f (-a) g, cancel4_l]
private theorem cancel6 (a b c d e f g : Int) : a + (b + (c + (d + (e + (f + (g + -a)))))) = b + (c + (d + (e + (f + g)))) := by
  rw [Int.add_comm g (-a), cancel5_l]
private theorem cancel6_l (a b c d e f g h : Int) : a + (b + (c + (d + (e + (f + (g + (-a + h))))))) = b + (c + (d + (e + (f + (g + h))))) := by
  rw [Int.add_left_comm g (-a) h, cancel5_l]

private theorem cancel1' (a b : Int) : -a + (b + a) = b := by
  rw [Int.add_comm b a, cancel0'_l]
private theorem cancel1'_l (a b c : Int) : -a + (b + (a + c)) = b + c := by
  rw [Int.add_left_comm b a c, cancel0'_l]
private theorem cancel2' (a b c : Int) : -a + (b + (c + a)) = b + c := by
  rw [Int.add_comm c a, cancel1'_l]
private theorem cancel2'_l (a b c d : Int) : -a + (b + (c + (a + d))) = b + (c + d) := by
  rw [Int.add_left_comm c a d, cancel1'_l]
private theorem cancel3' (a b c d : Int) : -a + (b + (c + (d + a))) = b + (c + d) := by
  rw [Int.add_comm d a, cancel2'_l]
private theorem cancel3'_l (a b c d e : Int) : -a + (b + (c + (d + (a + e)))) = b + (c + (d + e)) := by
  rw [Int.add_left_comm d a e, cancel2'_l]
private theorem cancel4' (a b c d e : Int) : -a + (b + (c + (d + (e + a)))) = b + (c + (d + e)) := by
  rw [Int.add_comm e a, cancel3'_l]
private theorem cancel4'_l (a b c d e f : Int) : -a + (b + (c + (d + (e + (a + f))))) = b + (c + (d + (e + f))) := by
  rw [Int.add_left_comm e a f, cancel3'_l]

macro "int_ring" : tactic =>
  `(tactic| (
    (try simp only [
      Int.sub_eq_add_neg,
      int_two_mul, int_mul_two, int_three_mul, int_mul_three, int_four_mul, int_mul_four,
      Int.mul_add, Int.add_mul, Int.mul_neg, Int.neg_mul,
      Int.neg_add, Int.neg_neg, Int.neg_zero,
      Int.mul_one, Int.one_mul, Int.mul_zero, Int.zero_mul,
      Int.add_zero, Int.zero_add,
      Int.mul_assoc, Int.mul_comm, Int.mul_left_comm
    ]);
    (try simp only [
      Int.add_zero, Int.zero_add, Int.neg_zero, Int.neg_add, Int.neg_neg,
      Int.add_assoc, Int.add_comm, Int.add_left_comm,
      cancel0, cancel0', cancel0_l, cancel0'_l,
      cancel1, cancel1_l, cancel2, cancel2_l, cancel3, cancel3_l,
      cancel4, cancel4_l, cancel5, cancel5_l, cancel6, cancel6_l,
      cancel1', cancel1'_l, cancel2', cancel2'_l, cancel3', cancel3'_l, cancel4', cancel4'_l
    ])))

private theorem int_zero_le_zero : (0 : Int) ≤ 0 := Int.le_refl 0
private theorem int_zero_le_one : (0 : Int) ≤ 1 := Int.ofNat_le.mpr (Nat.zero_le 1)
private theorem int_zero_lt_one : (0 : Int) < 1 := Int.ofNat_lt.mpr (Nat.zero_lt_succ 0)
private theorem int_zero_lt_two : (0 : Int) < 2 := Int.ofNat_lt.mpr (Nat.zero_lt_succ 1)
private theorem int_zero_le_three : (0 : Int) ≤ 3 := Int.ofNat_le.mpr (Nat.zero_le 3)
private theorem int_zero_lt_four : (0 : Int) < 4 := Int.ofNat_lt.mpr (Nat.zero_lt_succ 3)

private theorem le_of_eq_add_nonneg {a b d : Int} (heq : b = a + d) (hd : 0 ≤ d) : a ≤ b := by
  have h : a + 0 ≤ a + d := Int.add_le_add_left hd a
  rw [Int.add_zero, ← heq] at h
  exact h

private theorem lt_of_eq_add_pos {a b d : Int} (heq : b = a + d) (hd : 0 < d) : a < b := by
  have h : a + 0 < a + d := Int.add_lt_add_left hd a
  rw [Int.add_zero, ← heq] at h
  exact h

private theorem int_lt_or_eq_of_le {a b : Int} (h : a ≤ b) : a < b ∨ a = b := by
  if heq : a = b then
    exact Or.inr heq
  else
    cases Int.lt_or_gt_of_ne heq with
    | inl hlt => exact Or.inl hlt
    | inr hgt => exact False.elim (Int.not_le_of_gt hgt h)

private theorem int_pos_of_le_of_ne_zero {x : Int} (hle : 0 ≤ x) (hne : x ≠ 0) : 0 < x := by
  cases int_lt_or_eq_of_le hle with
  | inl hlt => exact hlt
  | inr heq => exact False.elim (hne heq.symm)

private theorem int_sub_ne_zero_of_ne {a b : Int} (hne : a ≠ b) : a - b ≠ 0 := by
  intro h0
  have heq : a = (a - b) + b := by int_ring
  rw [h0, Int.zero_add] at heq
  exact hne heq

private theorem int_add_pos_of_pos_of_nonneg {a b : Int} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by
  have h : a + 0 ≤ a + b := Int.add_le_add_left hb a
  rw [Int.add_zero] at h
  exact Int.lt_of_lt_of_le ha h

private theorem int_add_pos_of_nonneg_of_pos {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by
  rw [Int.add_comm]
  exact int_add_pos_of_pos_of_nonneg hb ha

/-- Lossless 2x2 acoustic transfer matrix `[[a, i*b], [i*c, d]]` over `Int`. -/
structure LosslessTMM where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def idMat : LosslessTMM := ⟨1, 0, 0, 1⟩

def mul (M N : LosslessTMM) : LosslessTMM :=
  ⟨M.a * N.a - M.b * N.c,
   M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c,
   M.d * N.d - M.c * N.b⟩

def scaleMat (k : Int) (M : LosslessTMM) : LosslessTMM :=
  ⟨k * M.a, k * M.b, k * M.c, k * M.d⟩

def addMat (M N : LosslessTMM) : LosslessTMM :=
  ⟨M.a + N.a, M.b + N.b, M.c + N.c, M.d + N.d⟩

def det (M : LosslessTMM) : Int := M.a * M.d + M.b * M.c
def tr (M : LosslessTMM) : Int := M.a + M.d
def revMat (M : LosslessTMM) : LosslessTMM := ⟨M.d, M.b, M.c, M.a⟩

def stackMat : List LosslessTMM → LosslessTMM
  | [] => idMat
  | M :: rest => mul M (stackMat rest)

def matPow (M : LosslessTMM) : Nat → LosslessTMM
  | 0 => idMat
  | n + 1 => mul (matPow M n) M

def layerScaled (z cosNum sinNum : Int) : LosslessTMM :=
  ⟨z * cosNum, z * z * sinNum, sinNum, z * cosNum⟩

def quarterLayerScaled (z : Int) : LosslessTMM :=
  ⟨0, z * z, 1, 0⟩

def bilayerQuarterScaled (z1 z2 : Int) : LosslessTMM :=
  ⟨-(z1 * z1), 0, 0, -(z2 * z2)⟩

def mirrorBilayerQuarterScaled (z1 z2 : Int) : LosslessTMM :=
  ⟨-(z2 * z2), 0, 0, -(z1 * z1)⟩

def denomSqScaled (M : LosslessTMM) (z0 zs : Int) : Int :=
  (M.a * zs + z0 * M.d) * (M.a * zs + z0 * M.d) +
  (M.b + z0 * zs * M.c) * (M.b + z0 * zs * M.c)

def numSqScaled (M : LosslessTMM) (z0 zs : Int) : Int :=
  (M.a * zs - z0 * M.d) * (M.a * zs - z0 * M.d) +
  (M.b - z0 * zs * M.c) * (M.b - z0 * zs * M.c)

def halfWaveLayer : LosslessTMM := ⟨-1, 0, 0, -1⟩

def chebS (t : Int) : Nat → Int
  | 0 => 0
  | 1 => 1
  | n + 2 => t * chebS t (n + 1) - chebS t n

def defectCavityQuarterScaled (z1 z2 : Int) (m : Nat) : LosslessTMM :=
  mul (mul (matPow (bilayerQuarterScaled z1 z2) m) halfWaveLayer)
      (matPow (mirrorBilayerQuarterScaled z1 z2) m)

def defectCavityGeneralScaled (z1 z2 zd : Int) (m k : Nat) : LosslessTMM :=
  mul (mul (matPow (bilayerQuarterScaled z1 z2) m) (layerScaled zd ((-1 : Int) ^ k) 0))
      (matPow (mirrorBilayerQuarterScaled z1 z2) m)

private theorem sq_nonneg_int (x : Int) : 0 ≤ x * x := by
  cases Int.le_total 0 x with
  | inl h => exact Int.mul_nonneg h h
  | inr h =>
    have hneg : 0 ≤ -x := Int.neg_nonneg_of_nonpos h
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

private theorem sq_pos_of_ne_zero {x : Int} (hne : x ≠ 0) : 0 < x * x :=
  int_pos_of_le_of_ne_zero (sq_nonneg_int x) (Int.mul_ne_zero hne hne)

private theorem chebS_succ_succ (t : Int) (n : Nat) :
    chebS t (n + 2) = t * chebS t (n + 1) - chebS t n := rfl

-- SECTION 1: UNIMODULARITY
theorem det_idMat : det idMat = 1 := rfl

theorem det_mul (M N : LosslessTMM) : det (mul M N) = det M * det N := by
  cases M; cases N
  unfold det mul
  dsimp only
  int_ring

theorem det_layerScaled (z c s D : Int) (hcs : c * c + s * s = D * D) :
    det (layerScaled z c s) = (z * D) * (z * D) := by
  unfold det layerScaled
  dsimp only
  have h1 : (z * c) * (z * c) + (z * z * s) * s = z * z * (c * c + s * s) := by int_ring
  rw [h1, hcs]
  int_ring

theorem det_stackMat (ms : List LosslessTMM) (h : ∀ M ∈ ms, det M = 1) :
    det (stackMat ms) = 1 := by
  induction ms with
  | nil => exact det_idMat
  | cons hd tl ih =>
    have hhd : det hd = 1 := h hd (List.Mem.head tl)
    have htl : ∀ M ∈ tl, det M = 1 := fun M hM => h M (List.Mem.tail hd hM)
    simp only [stackMat, det_mul, hhd, ih htl, Int.mul_one]

theorem det_matPow (M : LosslessTMM) (hM : det M = 1) (n : Nat) :
    det (matPow M n) = 1 := by
  induction n with
  | zero => exact det_idMat
  | succ k ih =>
    simp only [matPow, det_mul, ih, hM, Int.mul_one]

-- SECTION 2: ENERGY CONSERVATION & PASSIVITY
theorem energy_conservation_identity (M : LosslessTMM) (z0 zs : Int) :
    denomSqScaled M z0 zs = numSqScaled M z0 zs + 4 * z0 * zs * det M := by
  cases M
  unfold denomSqScaled numSqScaled det
  dsimp only
  int_ring

theorem energy_conservation_unimodular (M : LosslessTMM) (z0 zs : Int) (hM : det M = 1) :
    numSqScaled M z0 zs + 4 * z0 * zs = denomSqScaled M z0 zs := by
  have h := energy_conservation_identity M z0 zs
  rw [hM, Int.mul_one] at h
  exact h.symm

theorem numSqScaled_nonneg (M : LosslessTMM) (z0 zs : Int) :
    0 ≤ numSqScaled M z0 zs := by
  unfold numSqScaled
  exact Int.add_nonneg (sq_nonneg_int (M.a * zs - z0 * M.d)) (sq_nonneg_int (M.b - z0 * zs * M.c))

theorem passivity_bounds (M : LosslessTMM) (z0 zs : Int)
    (hM : det M = 1) (hz0 : 0 < z0) (hzs : 0 < zs) :
    0 < denomSqScaled M z0 zs ∧
    0 ≤ numSqScaled M z0 zs ∧ numSqScaled M z0 zs < denomSqScaled M z0 zs ∧
    0 < 4 * z0 * zs ∧ 4 * z0 * zs ≤ denomSqScaled M z0 zs := by
  have hcons := (energy_conservation_unimodular M z0 zs hM).symm
  have hnum := numSqScaled_nonneg M z0 zs
  have h4 : 0 < (4 : Int) := int_zero_lt_four
  have h4z : 0 < 4 * z0 := Int.mul_pos h4 hz0
  have h4zs : 0 < 4 * z0 * zs := Int.mul_pos h4z hzs
  have hden : 0 < denomSqScaled M z0 zs := by
    rw [hcons]
    exact int_add_pos_of_nonneg_of_pos hnum h4zs
  have hlt1 : numSqScaled M z0 zs < denomSqScaled M z0 zs :=
    lt_of_eq_add_pos hcons h4zs
  have hle2 : 4 * z0 * zs ≤ denomSqScaled M z0 zs :=
    le_of_eq_add_nonneg (by rw [hcons, Int.add_comm]) hnum
  exact ⟨hden, hnum, hlt1, h4zs, hle2⟩

-- SECTION 3: QUARTER-WAVE BILAYER POWERS & SHARP BOUNDS
theorem det_bilayerQuarterScaled (z1 z2 : Int) :
    det (bilayerQuarterScaled z1 z2) = (z1 * z2) * (z1 * z2) := by
  unfold det bilayerQuarterScaled
  dsimp only
  int_ring

theorem bilayerQuarterScaled_pow (z1 z2 : Int) (m : Nat) :
    matPow (bilayerQuarterScaled z1 z2) m =
      ⟨(-1 : Int) ^ m * z1 ^ (2 * m), 0, 0, (-1 : Int) ^ m * z2 ^ (2 * m)⟩ := by
  induction m with
  | zero =>
    simp only [matPow, idMat, Nat.mul_zero, Int.pow_zero, Int.mul_one]
  | succ k ih =>
    rw [matPow, ih]
    dsimp only [bilayerQuarterScaled, mul]
    congr 1
    · have hpow1 : (-1 : Int) ^ (k + 1) = (-1 : Int) ^ k * (-1) := Int.pow_succ (-1) k
      have hpow2 : z1 ^ (2 * (k + 1)) = z1 ^ (2 * k) * z1 * z1 := by
        rw [Nat.mul_succ 2 k, Int.pow_succ, Int.pow_succ]
      rw [hpow1, hpow2]
      int_ring
    · int_ring
    · int_ring
    · have hpow1 : (-1 : Int) ^ (k + 1) = (-1 : Int) ^ k * (-1) := Int.pow_succ (-1) k
      have hpow2 : z2 ^ (2 * (k + 1)) = z2 ^ (2 * k) * z2 * z2 := by
        rw [Nat.mul_succ 2 k, Int.pow_succ, Int.pow_succ]
      rw [hpow1, hpow2]
      int_ring

private theorem neg_one_pow_sq (m : Nat) : ((-1 : Int) ^ m) * ((-1 : Int) ^ m) = 1 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    rw [Int.pow_succ]
    have h : ((-1 : Int) ^ k * -1) * ((-1 : Int) ^ k * -1) = (-1 : Int) ^ k * (-1 : Int) ^ k := by int_ring
    rw [h, ih]

private theorem sign_quad_sub_zero (s a1 a2 z0 zs : Int) (hs : s * s = 1) :
    ((s * a1) * zs - z0 * (s * a2)) * ((s * a1) * zs - z0 * (s * a2)) + (0 - z0 * zs * 0) * (0 - z0 * zs * 0) =
    (zs * a1 - z0 * a2) * (zs * a1 - z0 * a2) := by
  have h1 : ((s * a1) * zs - z0 * (s * a2)) * ((s * a1) * zs - z0 * (s * a2)) + (0 - z0 * zs * 0) * (0 - z0 * zs * 0) =
      (s * s) * ((zs * a1 - z0 * a2) * (zs * a1 - z0 * a2)) := by int_ring
  rw [h1, hs, Int.one_mul]

private theorem sign_quad_add_zero (s a1 a2 z0 zs : Int) (hs : s * s = 1) :
    ((s * a1) * zs + z0 * (s * a2)) * ((s * a1) * zs + z0 * (s * a2)) + (0 + z0 * zs * 0) * (0 + z0 * zs * 0) =
    (zs * a1 + z0 * a2) * (zs * a1 + z0 * a2) := by
  have h1 : ((s * a1) * zs + z0 * (s * a2)) * ((s * a1) * zs + z0 * (s * a2)) + (0 + z0 * zs * 0) * (0 + z0 * zs * 0) =
      (s * s) * ((zs * a1 + z0 * a2) * (zs * a1 + z0 * a2)) := by int_ring
  rw [h1, hs, Int.one_mul]

theorem quarter_wave_even_exact (z1 z2 z0 zs : Int) (m : Nat) :
    numSqScaled (matPow (bilayerQuarterScaled z1 z2) m) z0 zs =
      (zs * z1 ^ (2 * m) - z0 * z2 ^ (2 * m)) * (zs * z1 ^ (2 * m) - z0 * z2 ^ (2 * m)) ∧
    denomSqScaled (matPow (bilayerQuarterScaled z1 z2) m) z0 zs =
      (zs * z1 ^ (2 * m) + z0 * z2 ^ (2 * m)) * (zs * z1 ^ (2 * m) + z0 * z2 ^ (2 * m)) := by
  rw [bilayerQuarterScaled_pow z1 z2 m]
  unfold numSqScaled denomSqScaled
  dsimp only
  exact ⟨sign_quad_sub_zero ((-1 : Int) ^ m) (z1 ^ (2 * m)) (z2 ^ (2 * m)) z0 zs (neg_one_pow_sq m),
         sign_quad_add_zero ((-1 : Int) ^ m) (z1 ^ (2 * m)) (z2 ^ (2 * m)) z0 zs (neg_one_pow_sq m)⟩

private theorem odd_quad_sub_helper (s a1 a2 q z0 zs : Int) (hs : s * s = 1) :
    ((s * a1 * 0 - 0 * 1) * zs - z0 * (s * a2 * 0 - 0 * q)) *
    ((s * a1 * 0 - 0 * 1) * zs - z0 * (s * a2 * 0 - 0 * q)) +
    ((s * a1 * q + 0 * 0) - z0 * zs * (0 * 0 + s * a2 * 1)) *
    ((s * a1 * q + 0 * 0) - z0 * zs * (0 * 0 + s * a2 * 1)) =
    (q * a1 - z0 * zs * a2) * (q * a1 - z0 * zs * a2) := by
  have h1 : ((s * a1 * 0 - 0 * 1) * zs - z0 * (s * a2 * 0 - 0 * q)) *
      ((s * a1 * 0 - 0 * 1) * zs - z0 * (s * a2 * 0 - 0 * q)) +
      ((s * a1 * q + 0 * 0) - z0 * zs * (0 * 0 + s * a2 * 1)) *
      ((s * a1 * q + 0 * 0) - z0 * zs * (0 * 0 + s * a2 * 1)) =
      (s * s) * ((q * a1 - z0 * zs * a2) * (q * a1 - z0 * zs * a2)) := by int_ring
  rw [h1, hs, Int.one_mul]

private theorem odd_quad_add_helper (s a1 a2 q z0 zs : Int) (hs : s * s = 1) :
    ((s * a1 * 0 - 0 * 1) * zs + z0 * (s * a2 * 0 - 0 * q)) *
    ((s * a1 * 0 - 0 * 1) * zs + z0 * (s * a2 * 0 - 0 * q)) +
    ((s * a1 * q + 0 * 0) + z0 * zs * (0 * 0 + s * a2 * 1)) *
    ((s * a1 * q + 0 * 0) + z0 * zs * (0 * 0 + s * a2 * 1)) =
    (q * a1 + z0 * zs * a2) * (q * a1 + z0 * zs * a2) := by
  have h1 : ((s * a1 * 0 - 0 * 1) * zs + z0 * (s * a2 * 0 - 0 * q)) *
      ((s * a1 * 0 - 0 * 1) * zs + z0 * (s * a2 * 0 - 0 * q)) +
      ((s * a1 * q + 0 * 0) + z0 * zs * (0 * 0 + s * a2 * 1)) *
      ((s * a1 * q + 0 * 0) + z0 * zs * (0 * 0 + s * a2 * 1)) =
      (s * s) * ((q * a1 + z0 * zs * a2) * (q * a1 + z0 * zs * a2)) := by int_ring
  rw [h1, hs, Int.one_mul]

theorem quarter_wave_odd_exact (z1 z2 z0 zs : Int) (m : Nat) :
    numSqScaled (mul (matPow (bilayerQuarterScaled z1 z2) m) (quarterLayerScaled z1)) z0 zs =
      ((z1 * z1) * z1 ^ (2 * m) - z0 * zs * z2 ^ (2 * m)) *
      ((z1 * z1) * z1 ^ (2 * m) - z0 * zs * z2 ^ (2 * m)) ∧
    denomSqScaled (mul (matPow (bilayerQuarterScaled z1 z2) m) (quarterLayerScaled z1)) z0 zs =
      ((z1 * z1) * z1 ^ (2 * m) + z0 * zs * z2 ^ (2 * m)) *
      ((z1 * z1) * z1 ^ (2 * m) + z0 * zs * z2 ^ (2 * m)) := by
  rw [bilayerQuarterScaled_pow z1 z2 m]
  unfold quarterLayerScaled mul numSqScaled denomSqScaled
  dsimp only
  exact ⟨odd_quad_sub_helper ((-1 : Int) ^ m) (z1 ^ (2 * m)) (z2 ^ (2 * m)) (z1 * z1) z0 zs (neg_one_pow_sq m),
         odd_quad_add_helper ((-1 : Int) ^ m) (z1 ^ (2 * m)) (z2 ^ (2 * m)) (z1 * z1) z0 zs (neg_one_pow_sq m)⟩

private theorem sq_add_sub_four (A B : Int) :
    (B + A) * (B + A) = (B - A) * (B - A) + 4 * (A * B) := by int_ring

private theorem thm14_id1 (A B : Int) :
    (B - A) * (B - A) * B = (B - 4 * A) * ((B + A) * (B + A)) + 4 * A * A * (2 * B + A) := by
  rw [sq_add_sub_four A B]
  have hfact : (B - 4 * A) * B + A * (2 * B + A) = (B - A) * (B - A) := by int_ring
  have hlin : (B - 4 * A) * ((B - A) * (B - A) + 4 * (A * B)) + 4 * A * A * (2 * B + A) =
      (B - 4 * A) * ((B - A) * (B - A)) + 4 * A * ((B - 4 * A) * B + A * (2 * B + A)) := by
    have h1 : 4 * (A * B) = (4 * A) * B := by int_ring
    have h2 : 4 * A * A * (2 * B + A) = (4 * A) * (A * (2 * B + A)) := by int_ring
    rw [h1, h2]
    generalize (B - A) * (B - A) = S
    generalize A * (2 * B + A) = T
    generalize 4 * A = F
    int_ring
  rw [hlin, hfact]
  generalize (B - A) * (B - A) = S
  int_ring

private theorem thm14_id2 (A B : Int) :
    (B - A) * ((B + A) * (B + A)) = (B - A) * (B - A) * B + (B - A) * (3 * A * B + A * A) := by
  have h : (B + A) * (B + A) = (B - A) * B + (3 * A * B + A * A) := by int_ring
  rw [h]
  generalize B - A = D
  generalize 3 * A * B + A * A = T
  int_ring

private theorem thm14_id3 (A B : Int) :
    4 * A * B * B = A * ((B + A) * (B + A)) + A * ((B - A) * (3 * B + A)) := by
  have h : 4 * B * B = (B + A) * (B + A) + (B - A) * (3 * B + A) := by int_ring
  have h2 : 4 * A * B * B = A * (4 * B * B) := by int_ring
  rw [h2, h, Int.mul_add]

private theorem thm14_id4 (A B : Int) :
    4 * A * ((B + A) * (B + A)) = 4 * A * B * B + 4 * A * A * (2 * B + A) := by
  have h : (B + A) * (B + A) = B * B + A * (2 * B + A) := by int_ring
  rw [h, Int.mul_add]
  generalize 4 * A = F
  int_ring

theorem quarter_wave_reflection_sharp_bounds (A B : Int) (hA : 0 < A) (hAB : A ≤ B) :
    (B - 4 * A) * ((B + A) * (B + A)) < (B - A) * (B - A) * B ∧
    (B - A) * (B - A) * B ≤ (B - A) * ((B + A) * (B + A)) ∧
    A * ((B + A) * (B + A)) ≤ 4 * A * B * B ∧
    4 * A * B * B < 4 * A * ((B + A) * (B + A)) := by
  have hA0 : 0 ≤ A := Int.le_of_lt hA
  have hB : 0 < B := Int.lt_of_lt_of_le hA hAB
  have hB0 : 0 ≤ B := Int.le_of_lt hB
  have hBA : 0 ≤ B - A := Int.sub_nonneg_of_le hAB
  have h4 : 0 < (4 : Int) := int_zero_lt_four
  have h3 : 0 ≤ (3 : Int) := int_zero_le_three
  have h2 : 0 < (2 : Int) := int_zero_lt_two
  have hAA : 0 < A * A := Int.mul_pos hA hA
  have h4AA : 0 < 4 * A * A := Int.mul_pos (Int.mul_pos h4 hA) hA
  have h2BA : 0 < 2 * B + A := Int.add_pos (Int.mul_pos h2 hB) hA
  have hpos1 : 0 < 4 * A * A * (2 * B + A) := Int.mul_pos h4AA h2BA
  have h3AB : 0 ≤ 3 * A * B := Int.mul_nonneg (Int.mul_nonneg h3 hA0) hB0
  have hnonneg2 : 0 ≤ (B - A) * (3 * A * B + A * A) :=
    Int.mul_nonneg hBA (Int.add_nonneg h3AB (Int.le_of_lt hAA))
  have h3BA : 0 ≤ 3 * B + A := Int.add_nonneg (Int.mul_nonneg h3 hB0) hA0
  have hnonneg3 : 0 ≤ A * ((B - A) * (3 * B + A)) :=
    Int.mul_nonneg hA0 (Int.mul_nonneg hBA h3BA)
  refine ⟨lt_of_eq_add_pos (thm14_id1 A B) hpos1,
          le_of_eq_add_nonneg (thm14_id2 A B) hnonneg2,
          le_of_eq_add_nonneg (thm14_id3 A B) hnonneg3,
          lt_of_eq_add_pos (thm14_id4 A B) hpos1⟩

private theorem thm15_id (A1 B1 A2 B2 : Int) :
    (B2 - A2) * (B2 - A2) * ((B1 + A1) * (B1 + A1)) =
    (B1 - A1) * (B1 - A1) * ((B2 + A2) * (B2 + A2)) +
    4 * (A1 * B2 - A2 * B1) * (B1 * B2 - A1 * A2) := by
  rw [sq_add_sub_four A1 B1, sq_add_sub_four A2 B2]
  rw [Int.mul_assoc 4 (A1 * B2 - A2 * B1) (B1 * B2 - A1 * A2)]
  have hcore : (B2 - A2) * (B2 - A2) * (A1 * B1) =
      (B1 - A1) * (B1 - A1) * (A2 * B2) + (A1 * B2 - A2 * B1) * (B1 * B2 - A1 * A2) := by
    int_ring
  generalize (B1 - A1) * (B1 - A1) = S1 at hcore ⊢
  generalize (B2 - A2) * (B2 - A2) = S2 at hcore ⊢
  generalize (A1 * B2 - A2 * B1) * (B1 * B2 - A1 * A2) = G at hcore ⊢
  generalize A1 * B1 = P1 at hcore ⊢
  generalize A2 * B2 = P2 at hcore ⊢
  have hstep : S2 * (S1 + 4 * P1) = S1 * S2 + 4 * (S2 * P1) := by
    generalize (4 : Int) = F
    int_ring
  rw [hstep, hcore]
  generalize (4 : Int) = F
  int_ring

theorem quarter_wave_strict_mono (A1 B1 A2 B2 : Int)
    (hA1 : 0 < A1) (hAB1 : A1 ≤ B1) (hA2 : 0 < A2) (hAB2 : A2 ≤ B2)
    (hratio : A2 * B1 < A1 * B2) :
    (B1 - A1) * (B1 - A1) * ((B2 + A2) * (B2 + A2)) <
    (B2 - A2) * (B2 - A2) * ((B1 + A1) * (B1 + A1)) := by
  have hB1 : 0 < B1 := Int.lt_of_lt_of_le hA1 hAB1
  have hB2 : 0 < B2 := Int.lt_of_lt_of_le hA2 hAB2
  have hgap : 0 < A1 * B2 - A2 * B1 := Int.sub_pos_of_lt hratio
  have hlt : A2 < B2 := by
    cases int_lt_or_eq_of_le hAB2 with
    | inl h => exact h
    | inr heq =>
      have hratio' := hratio
      rw [heq, Int.mul_comm B2 B1] at hratio'
      have hle : A1 * B2 ≤ B1 * B2 := Int.mul_le_mul_of_nonneg_right hAB1 (Int.le_of_lt hB2)
      exact False.elim (Int.not_le_of_gt hratio' hle)
  have h1 : A1 * A2 ≤ B1 * A2 := Int.mul_le_mul_of_nonneg_right hAB1 (Int.le_of_lt hA2)
  have h2 : B1 * A2 < B1 * B2 := Int.mul_lt_mul_of_pos_left hlt hB1
  have hprod : 0 < B1 * B2 - A1 * A2 := Int.sub_pos_of_lt (Int.lt_of_le_of_lt h1 h2)
  have h4 : 0 < (4 : Int) := int_zero_lt_four
  have hpos : 0 < 4 * (A1 * B2 - A2 * B1) * (B1 * B2 - A1 * A2) :=
    Int.mul_pos (Int.mul_pos h4 hgap) hprod
  exact lt_of_eq_add_pos (thm15_id A1 B1 A2 B2) hpos

theorem bloch_stopband_quarter_wave (z1 z2 : Int) (hne : z1 ≠ z2) :
    2 * z1 * z2 < -(tr (bilayerQuarterScaled z1 z2)) := by
  dsimp only [tr, bilayerQuarterScaled]
  have hsq : 0 < (z1 - z2) * (z1 - z2) := sq_pos_of_ne_zero (int_sub_ne_zero_of_ne hne)
  have hid : -(-(z1 * z1) + -(z2 * z2)) = 2 * z1 * z2 + (z1 - z2) * (z1 - z2) := by int_ring
  exact lt_of_eq_add_pos hid hsq

theorem half_wave_pow (n : Nat) :
    matPow halfWaveLayer n = ⟨(-1 : Int) ^ n, 0, 0, (-1 : Int) ^ n⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [matPow, ih]
    dsimp only [halfWaveLayer, mul]
    congr 1
    · rw [Int.pow_succ]; int_ring
    · int_ring
    · int_ring
    · rw [Int.pow_succ]; int_ring

theorem half_wave_transparency (n : Nat) (z0 : Int) :
    numSqScaled (matPow halfWaveLayer n) z0 z0 = 0 := by
  rw [half_wave_pow n]
  unfold numSqScaled
  dsimp only
  int_ring

-- SECTION 4: CAYLEY-HAMILTON & CHEBYSHEV
theorem cayley_hamilton_unimodular (M : LosslessTMM) (hM : det M = 1) :
    mul M M = addMat (scaleMat (tr M) M) (scaleMat (-1) idMat) := by
  cases M with | mk a b c d =>
  unfold det at hM
  dsimp only [mul, addMat, scaleMat, tr, idMat] at hM ⊢
  congr 1
  · have h : a * a - b * c = (a + d) * a + (-1 * 1) - (a * d + b * c - 1) := by int_ring
    rw [h, hM]; int_ring
  · int_ring
  · int_ring
  · have h : d * d - c * b = (a + d) * d + (-1 * 1) - (a * d + b * c - 1) := by int_ring
    rw [h, hM]; int_ring

theorem matPow_chebyshev (M : LosslessTMM) (hM : det M = 1) (n : Nat) :
    matPow M (n + 1) =
      addMat (scaleMat (chebS (tr M) (n + 1)) M) (scaleMat (-(chebS (tr M) n)) idMat) := by
  induction n with
  | zero =>
    cases M
    dsimp only [matPow, chebS, mul, addMat, scaleMat, idMat]
    congr 1 <;> int_ring
  | succ k ih =>
    rw [matPow, ih]
    cases M with | mk a b c d =>
    unfold det at hM
    dsimp only [chebS, mul, addMat, scaleMat, tr, idMat] at hM ⊢
    generalize chebS (a + d) (k + 1) = s1
    generalize chebS (a + d) k = s0
    congr 1
    · have h : (s1 * a + -s0 * 1) * a - (s1 * b + -s0 * 0) * c =
          ((a + d) * s1 - s0) * a + -s1 * 1 - s1 * (a * d + b * c - 1) := by int_ring
      rw [h, hM]; int_ring
    · int_ring
    · int_ring
    · have h : (s1 * d + -s0 * 1) * d - (s1 * c + -s0 * 0) * b =
          ((a + d) * s1 - s0) * d + -s1 * 1 - s1 * (a * d + b * c - 1) := by int_ring
      rw [h, hM]; int_ring

theorem chebS_cassini (t : Int) (n : Nat) :
    chebS t n * chebS t n + chebS t (n + 1) * chebS t (n + 1) -
      t * chebS t n * chebS t (n + 1) = 1 := by
  induction n with
  | zero =>
    dsimp only [chebS]
    int_ring
  | succ k ih =>
    rw [chebS_succ_succ t k]
    generalize chebS t (k + 1) = s1 at ih ⊢
    generalize chebS t k = s0 at ih ⊢
    have h : s1 * s1 + (t * s1 - s0) * (t * s1 - s0) - t * s1 * (t * s1 - s0) =
        s0 * s0 + s1 * s1 - t * s0 * s1 := by int_ring
    rw [h, ih]

theorem fabry_perot_chebyshev_zero_transmission (M : LosslessTMM) (z0 : Int) (m : Nat)
    (hM : det M = 1) (hzero : chebS (tr M) (m + 1) = 0) :
    numSqScaled (matPow M (m + 1)) z0 z0 = 0 ∧
    chebS (tr M) m * chebS (tr M) m = 1 := by
  have hcass := chebS_cassini (tr M) m
  rw [hzero] at hcass
  constructor
  · rw [matPow_chebyshev M hM m, hzero]
    cases M
    unfold numSqScaled addMat scaleMat idMat
    dsimp only
    generalize chebS _ m = s0
    int_ring
  · generalize chebS (tr M) m = s0 at hcass ⊢
    have h : s0 * s0 + 0 * 0 - tr M * s0 * 0 = s0 * s0 := by int_ring
    rw [← h, hcass]

-- SECTION 5: HALF-WAVE DEFECT CAVITY
private theorem mul_pow_eq (x y : Int) (k : Nat) :
    x ^ k * y ^ k = (x * y) ^ k := by
  induction k with
  | zero => simp only [Int.pow_zero, Int.mul_one]
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ, Int.pow_succ]
    have h : (x ^ n * x) * (y ^ n * y) = (x ^ n * y ^ n) * (x * y) := by int_ring
    rw [h, ih]

private theorem int_pow_nonneg (x : Int) (hx : 0 ≤ x) (k : Nat) : 0 ≤ x ^ k := by
  induction k with
  | zero =>
    rw [Int.pow_zero]
    exact int_zero_le_one
  | succ n ih =>
    rw [Int.pow_succ]
    exact Int.mul_nonneg ih hx

private theorem int_pow_strict_mono_succ (x y : Int) (hx : 0 ≤ x) (hxy : x < y) (n : Nat) :
    x ^ (n + 1) < y ^ (n + 1) := by
  induction n with
  | zero =>
    simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
    exact hxy
  | succ p ih =>
    have hxpow : 0 ≤ x ^ (p + 1) := int_pow_nonneg x hx (p + 1)
    have hy : 0 < y := Int.lt_of_le_of_lt hx hxy
    rw [Int.pow_succ x (p + 1), Int.pow_succ y (p + 1)]
    have h1 : x ^ (p + 1) * x ≤ x ^ (p + 1) * y := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hxy) hxpow
    have h2 : x ^ (p + 1) * y < y ^ (p + 1) * y := Int.mul_lt_mul_of_pos_right ih hy
    exact Int.lt_of_le_of_lt h1 h2

private theorem int_pow_strict_mono (x y : Int) (hx : 0 ≤ x) (hxy : x < y) (k : Nat) (hk : 1 ≤ k) :
    x ^ k < y ^ k := by
  cases k with
  | zero => exact False.elim (Nat.not_succ_le_zero 0 hk)
  | succ n => exact int_pow_strict_mono_succ x y hx hxy n

theorem mirrorBilayerQuarterScaled_pow (z1 z2 : Int) (m : Nat) :
    matPow (mirrorBilayerQuarterScaled z1 z2) m =
      ⟨(-1 : Int) ^ m * z2 ^ (2 * m), 0, 0, (-1 : Int) ^ m * z1 ^ (2 * m)⟩ := by
  exact bilayerQuarterScaled_pow z2 z1 m

private theorem cavity_diag_helper (s a1 a2 : Int) (hs : s * s = 1) :
    ((s * a1) * -1 - 0 * 0) * (s * a2) - ((s * a1) * 0 + 0 * -1) * 0 = -(a1 * a2) := by
  have h : ((s * a1) * -1 - 0 * 0) * (s * a2) - ((s * a1) * 0 + 0 * -1) * 0 = -((s * s) * (a1 * a2)) := by int_ring
  rw [h, hs, Int.one_mul]

private theorem cavity_diag2_helper (s a1 a2 : Int) (hs : s * s = 1) :
    ((s * a2) * -1 - 0 * 0) * (s * a1) - (0 * -1 + (s * a2) * 0) * 0 = -(a2 * a1) := by
  have h : ((s * a2) * -1 - 0 * 0) * (s * a1) - (0 * -1 + (s * a2) * 0) * 0 = -((s * s) * (a2 * a1)) := by int_ring
  rw [h, hs, Int.one_mul]

theorem defect_cavity_quarter_wave_exact (z1 z2 : Int) (m : Nat) :
    defectCavityQuarterScaled z1 z2 m =
      ⟨-((z1 * z2) ^ (2 * m)), 0, 0, -((z1 * z2) ^ (2 * m))⟩ := by
  unfold defectCavityQuarterScaled
  rw [bilayerQuarterScaled_pow z1 z2 m, mirrorBilayerQuarterScaled_pow z1 z2 m]
  dsimp only [halfWaveLayer, mul]
  have hs := neg_one_pow_sq m
  have hp1 := mul_pow_eq z1 z2 (2 * m)
  have hp2 := mul_pow_eq z2 z1 (2 * m)
  rw [Int.mul_comm z2 z1] at hp2
  congr 1
  · rw [cavity_diag_helper ((-1 : Int) ^ m) (z1 ^ (2 * m)) (z2 ^ (2 * m)) hs, hp1]
  · int_ring
  · int_ring
  · rw [cavity_diag2_helper ((-1 : Int) ^ m) (z1 ^ (2 * m)) (z2 ^ (2 * m)) hs, hp2]

theorem defect_cavity_perfect_transmission (z1 z2 z0 : Int) (m : Nat) :
    numSqScaled (defectCavityQuarterScaled z1 z2 m) z0 z0 = 0 := by
  rw [defect_cavity_quarter_wave_exact z1 z2 m]
  unfold numSqScaled
  dsimp only
  generalize (z1 * z2) ^ (2 * m) = P
  int_ring

theorem defect_cavity_strictly_beats_plain_mirror (z1 z2 z0 : Int) (m : Nat)
    (hz1 : 0 < z1) (hz2 : 0 < z2) (hne : z1 ≠ z2) (hz0 : 0 < z0) (hm : 1 ≤ m) :
    numSqScaled (defectCavityQuarterScaled z1 z2 m) z0 z0 <
      numSqScaled (matPow (bilayerQuarterScaled z1 z2) (2 * m)) z0 z0 := by
  rw [defect_cavity_perfect_transmission z1 z2 z0 m]
  have hplain := (quarter_wave_even_exact z1 z2 z0 z0 (2 * m)).1
  rw [hplain]
  have hk : 1 ≤ 2 * (2 * m) := by
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hm)
    | succ p => exact Nat.succ_le_succ (Nat.zero_le _)
  have hpow_ne : z1 ^ (2 * (2 * m)) ≠ z2 ^ (2 * (2 * m)) := by
    cases Int.lt_or_gt_of_ne hne with
    | inl hlt =>
      exact Int.ne_of_lt (int_pow_strict_mono z1 z2 (Int.le_of_lt hz1) hlt (2 * (2 * m)) hk)
    | inr hgt =>
      exact Int.ne_of_gt (int_pow_strict_mono z2 z1 (Int.le_of_lt hz2) hgt (2 * (2 * m)) hk)
  have hdiff_ne : z0 * z1 ^ (2 * (2 * m)) - z0 * z2 ^ (2 * (2 * m)) ≠ 0 := by
    have hfac : z0 * z1 ^ (2 * (2 * m)) - z0 * z2 ^ (2 * (2 * m)) =
        z0 * (z1 ^ (2 * (2 * m)) - z2 ^ (2 * (2 * m))) := by
      generalize z1 ^ (2 * (2 * m)) = A
      generalize z2 ^ (2 * (2 * m)) = B
      int_ring
    rw [hfac]
    exact Int.mul_ne_zero (Int.ne_of_gt hz0) (int_sub_ne_zero_of_ne hpow_ne)
  exact sq_pos_of_ne_zero hdiff_ne

-- SECTION 6: ABELES-CHEBYSHEV IFF, STOPBAND ZERO-FREENESS & GENERAL DEFECT CAVITY
theorem abeles_chebyshev_numSq_scaling (M : LosslessTMM) (z0 : Int) (n : Nat)
    (hM : det M = 1) :
    numSqScaled (matPow M n) z0 z0 =
      (chebS (tr M) n * chebS (tr M) n) * numSqScaled M z0 z0 := by
  cases n with
  | zero =>
    dsimp only [matPow, idMat, chebS, numSqScaled]
    int_ring
  | succ k =>
    rw [matPow_chebyshev M hM k]
    cases M with | mk a b c d =>
    unfold numSqScaled addMat scaleMat idMat
    dsimp only
    generalize chebS _ (k + 1) = s1
    generalize chebS _ k = s0
    int_ring

theorem fabry_perot_chebyshev_zero_iff (M : LosslessTMM) (z0 : Int) (n : Nat)
    (hM : det M = 1) :
    numSqScaled (matPow M n) z0 z0 = 0 ↔
      chebS (tr M) n = 0 ∨ numSqScaled M z0 z0 = 0 := by
  rw [abeles_chebyshev_numSq_scaling M z0 n hM]
  constructor
  · intro h0
    cases Int.mul_eq_zero.mp h0 with
    | inl hsq =>
      left
      cases Int.mul_eq_zero.mp hsq with
      | inl h => exact h
      | inr h => exact h
    | inr hnum => exact Or.inr hnum
  · intro h
    cases h with
    | inl hs => rw [hs, Int.zero_mul, Int.zero_mul]
    | inr hn => rw [hn, Int.mul_zero]

theorem chebS_neg_pair (t : Int) (n : Nat) :
    chebS (-t) n = (-1 : Int) ^ (n + 1) * chebS t n ∧
    chebS (-t) (n + 1) = (-1 : Int) ^ n * chebS t (n + 1) := by
  induction n with
  | zero =>
    dsimp only [chebS]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    constructor
    · have hp : (-1 : Int) ^ (k + 1 + 1) = (-1 : Int) ^ k := by
        rw [Int.pow_succ, Int.pow_succ]
        int_ring
      rw [hp]
      exact ih.2
    · rw [chebS_succ_succ (-t) k, chebS_succ_succ t k, ih.1, ih.2]
      have hp1 : (-1 : Int) ^ (k + 1) = (-1 : Int) ^ k * (-1) := Int.pow_succ (-1) k
      rw [hp1]
      generalize (-1 : Int) ^ k = sk
      generalize chebS t (k + 1) = s1
      generalize chebS t k = s0
      int_ring

theorem chebS_neg_sq (t : Int) (n : Nat) :
    chebS (-t) n * chebS (-t) n = chebS t n * chebS t n := by
  have h := (chebS_neg_pair t n).1
  rw [h]
  have hs := neg_one_pow_sq (n + 1)
  generalize (-1 : Int) ^ (n + 1) = s at hs ⊢
  generalize chebS t n = u
  have hmul : (s * u) * (s * u) = (s * s) * (u * u) := by int_ring
  rw [hmul, hs, Int.one_mul]

theorem chebS_stopband_pos_mono (t : Int) (ht : 2 ≤ t) (n : Nat) :
    (n : Int) ≤ chebS t n ∧ chebS t n < chebS t (n + 1) := by
  induction n with
  | zero =>
    dsimp only [chebS]
    exact ⟨int_zero_le_zero, int_zero_lt_one⟩
  | succ k ih =>
    have hle_k : (k : Int) ≤ chebS t k := ih.1
    have hlt_k : chebS t k < chebS t (k + 1) := ih.2
    have h_k_nonneg : 0 ≤ (k : Int) := Int.natCast_nonneg k
    have h_sk_nonneg : 0 ≤ chebS t k := Int.le_trans h_k_nonneg hle_k
    have h_sk1_pos : 0 < chebS t (k + 1) := Int.lt_of_le_of_lt h_sk_nonneg hlt_k
    have h_sk1_nonneg : 0 ≤ chebS t (k + 1) := Int.le_of_lt h_sk1_pos
    have h_cast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := rfl
    have h1 : ((k + 1 : Nat) : Int) ≤ chebS t (k + 1) := by
      rw [h_cast]
      exact Int.le_trans (Int.add_le_add_right hle_k 1) hlt_k
    have hmul : 2 * chebS t (k + 1) ≤ t * chebS t (k + 1) :=
      Int.mul_le_mul_of_nonneg_right ht h_sk1_nonneg
    have hstep : chebS t (k + 1 + 1) = t * chebS t (k + 1) - chebS t k := chebS_succ_succ t k
    have hdiff1 : 0 < chebS t (k + 1) - chebS t k := Int.sub_pos_of_lt hlt_k
    have hdiff2 : 0 ≤ (t * chebS t (k + 1) - 2 * chebS t (k + 1)) := Int.sub_nonneg_of_le hmul
    have hpos_gap : 0 < (chebS t (k + 1) - chebS t k) + (t * chebS t (k + 1) - 2 * chebS t (k + 1)) :=
      int_add_pos_of_pos_of_nonneg hdiff1 hdiff2
    have hid : chebS t (k + 1 + 1) = chebS t (k + 1) +
        ((chebS t (k + 1) - chebS t k) + (t * chebS t (k + 1) - 2 * chebS t (k + 1))) := by
      rw [hstep]
      generalize chebS t (k + 1) = s1
      generalize chebS t k = s0
      int_ring
    exact ⟨h1, lt_of_eq_add_pos hid hpos_gap⟩

theorem chebS_stopband_sq_strict_mono (t : Int) (ht : 2 ≤ t ∨ t ≤ -2) (n : Nat) :
    chebS t n * chebS t n < chebS t (n + 1) * chebS t (n + 1) := by
  cases ht with
  | inl hpos =>
    have h := chebS_stopband_pos_mono t hpos n
    have h_n_nonneg : 0 ≤ (n : Int) := Int.natCast_nonneg n
    have h_sn_nonneg : 0 ≤ chebS t n := Int.le_trans h_n_nonneg h.1
    have h_sn1_pos : 0 < chebS t (n + 1) := Int.lt_of_le_of_lt h_sn_nonneg h.2
    have hdiff : 0 < chebS t (n + 1) - chebS t n := Int.sub_pos_of_lt h.2
    have hsum : 0 < chebS t (n + 1) + chebS t n := int_add_pos_of_pos_of_nonneg h_sn1_pos h_sn_nonneg
    have hprod : 0 < (chebS t (n + 1) - chebS t n) * (chebS t (n + 1) + chebS t n) :=
      Int.mul_pos hdiff hsum
    have hid : chebS t (n + 1) * chebS t (n + 1) =
        chebS t n * chebS t n + (chebS t (n + 1) - chebS t n) * (chebS t (n + 1) + chebS t n) := by
      generalize chebS t (n + 1) = s1
      generalize chebS t n = s0
      int_ring
    exact lt_of_eq_add_pos hid hprod
  | inr hneg =>
    have hsub : 0 ≤ -2 - t := Int.sub_nonneg_of_le hneg
    have hpos : 2 ≤ -t := le_of_eq_add_nonneg (by int_ring) hsub
    have h := chebS_stopband_pos_mono (-t) hpos n
    have h_n_nonneg : 0 ≤ (n : Int) := Int.natCast_nonneg n
    have h_sn_nonneg : 0 ≤ chebS (-t) n := Int.le_trans h_n_nonneg h.1
    have h_sn1_pos : 0 < chebS (-t) (n + 1) := Int.lt_of_le_of_lt h_sn_nonneg h.2
    have hdiff : 0 < chebS (-t) (n + 1) - chebS (-t) n := Int.sub_pos_of_lt h.2
    have hsum : 0 < chebS (-t) (n + 1) + chebS (-t) n := int_add_pos_of_pos_of_nonneg h_sn1_pos h_sn_nonneg
    have hprod : 0 < (chebS (-t) (n + 1) - chebS (-t) n) * (chebS (-t) (n + 1) + chebS (-t) n) :=
      Int.mul_pos hdiff hsum
    have hid : chebS (-t) (n + 1) * chebS (-t) (n + 1) =
        chebS (-t) n * chebS (-t) n + (chebS (-t) (n + 1) - chebS (-t) n) * (chebS (-t) (n + 1) + chebS (-t) n) := by
      generalize chebS (-t) (n + 1) = s1
      generalize chebS (-t) n = s0
      int_ring
    have hlt_neg : chebS (-t) n * chebS (-t) n < chebS (-t) (n + 1) * chebS (-t) (n + 1) :=
      lt_of_eq_add_pos hid hprod
    rw [chebS_neg_sq t n, chebS_neg_sq t (n + 1)] at hlt_neg
    exact hlt_neg

theorem stopband_no_fabry_perot_zeros (M : LosslessTMM) (z0 : Int) (n : Nat)
    (hM : det M = 1) (ht : 2 ≤ tr M ∨ tr M ≤ -2) (hrefl : 0 < numSqScaled M z0 z0) :
    numSqScaled (matPow M n) z0 z0 < numSqScaled (matPow M (n + 1)) z0 z0 ∧
    (1 ≤ n → 0 < numSqScaled (matPow M n) z0 z0) := by
  have hsc1 := abeles_chebyshev_numSq_scaling M z0 n hM
  have hsc2 := abeles_chebyshev_numSq_scaling M z0 (n + 1) hM
  have hlt := chebS_stopband_sq_strict_mono (tr M) ht n
  constructor
  · rw [hsc1, hsc2]
    exact Int.mul_lt_mul_of_pos_right hlt hrefl
  · intro hn
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
    | succ k =>
      have hlt0 := chebS_stopband_sq_strict_mono (tr M) ht k
      have hnn := sq_nonneg_int (chebS (tr M) k)
      have hposSq : 0 < chebS (tr M) (k + 1) * chebS (tr M) (k + 1) := Int.lt_of_le_of_lt hnn hlt0
      rw [hsc1]
      exact Int.mul_pos hposSq hrefl

theorem chebS_passband_zero_roots (k : Nat) :
    chebS 0 (2 * k) = 0 ∧ chebS 0 (2 * k + 1) = (-1 : Int) ^ k := by
  induction k with
  | zero =>
    dsimp only [chebS]
    exact ⟨rfl, rfl⟩
  | succ p ih =>
    have h1 : 2 * (p + 1) = 2 * p + 2 := Nat.mul_succ 2 p
    have hstep0 : chebS 0 (2 * p + 2) = 0 := by
      rw [chebS_succ_succ 0 (2 * p), ih.1, ih.2]
      int_ring
    have hstep1 : chebS 0 (2 * p + 2 + 1) = (-1 : Int) ^ (p + 1) := by
      have h2 : 2 * p + 2 + 1 = (2 * p + 1) + 2 := rfl
      have h3 : 2 * p + 1 + 1 = 2 * p + 2 := rfl
      rw [h2, chebS_succ_succ 0 (2 * p + 1), h3, hstep0, ih.2, Int.pow_succ]
      int_ring
    rw [h1]
    exact ⟨hstep0, hstep1⟩

theorem chebS_passband_one_roots (k : Nat) :
    chebS 1 (3 * k) = 0 ∧
    chebS 1 (3 * k + 1) = (-1 : Int) ^ k ∧
    chebS 1 (3 * k + 2) = (-1 : Int) ^ k := by
  induction k with
  | zero =>
    dsimp only [chebS]
    exact ⟨rfl, rfl, rfl⟩
  | succ p ih =>
    have hstep0 : chebS 1 (3 * p + 3) = 0 := by
      have h0 : 3 * p + 3 = (3 * p + 1) + 2 := rfl
      have h1 : 3 * p + 1 + 1 = 3 * p + 2 := rfl
      rw [h0, chebS_succ_succ 1 (3 * p + 1), h1, ih.2.2, ih.2.1]
      int_ring
    have hstep1 : chebS 1 (3 * p + 4) = (-1 : Int) ^ (p + 1) := by
      have h0 : 3 * p + 4 = (3 * p + 2) + 2 := rfl
      have h1 : 3 * p + 2 + 1 = 3 * p + 3 := rfl
      rw [h0, chebS_succ_succ 1 (3 * p + 2), h1, hstep0, ih.2.2, Int.pow_succ]
      int_ring
    have hstep2 : chebS 1 (3 * p + 5) = (-1 : Int) ^ (p + 1) := by
      have h0 : 3 * p + 5 = (3 * p + 3) + 2 := rfl
      have h1 : 3 * p + 3 + 1 = 3 * p + 4 := rfl
      rw [h0, chebS_succ_succ 1 (3 * p + 3), h1, hstep1, hstep0]
      int_ring
    have eq1 : 3 * (p + 1) = 3 * p + 3 := Nat.mul_succ 3 p
    have eq2 : 3 * p + 3 + 1 = 3 * p + 4 := rfl
    have eq3 : 3 * p + 3 + 2 = 3 * p + 5 := rfl
    rw [eq1, eq2, eq3]
    exact ⟨hstep0, hstep1, hstep2⟩

theorem chebS_passband_neg_one_roots (k : Nat) :
    chebS (-1) (3 * k) = 0 := by
  have hneg := (chebS_neg_pair 1 (3 * k)).1
  have hone := (chebS_passband_one_roots k).1
  rw [hneg, hone, Int.mul_zero]

theorem revMat_anti_mul (M N : LosslessTMM) :
    revMat (mul M N) = mul (revMat N) (revMat M) := by
  cases M; cases N
  unfold revMat mul
  dsimp only
  congr 1 <;> int_ring

theorem revMat_invariants (M : LosslessTMM) :
    det (revMat M) = det M ∧ tr (revMat M) = tr M ∧ revMat (revMat M) = M := by
  cases M
  unfold revMat det tr
  dsimp only
  refine ⟨?_, ?_, rfl⟩ <;> int_ring

theorem revMat_matPow (M : LosslessTMM) (n : Nat) :
    revMat (matPow M n) = matPow (revMat M) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hcomm : mul (revMat M) (matPow (revMat M) k) = mul (matPow (revMat M) k) (revMat M) := by
      clear ih
      induction k with
      | zero => cases M; unfold matPow idMat mul revMat; dsimp only; congr 1 <;> int_ring
      | succ j ihj =>
        have hassoc : ∀ A B C : LosslessTMM, mul (mul A B) C = mul A (mul B C) := by
          intro A B C; cases A; cases B; cases C; unfold mul; dsimp only; congr 1 <;> int_ring
        rw [matPow, ← hassoc, ihj, hassoc]
    rw [matPow, revMat_anti_mul, ih, hcomm]
    rfl

theorem palindromic_defect_cavity_diag_sym (M : LosslessTMM) (zd : Int) (k : Nat) :
    let C := mul (mul M (layerScaled zd ((-1 : Int) ^ k) 0)) (revMat M)
    C.a = C.d := by
  cases M
  dsimp only [mul, layerScaled, revMat]
  generalize (-1 : Int) ^ k = sk
  int_ring

private theorem cavity_gen_diag1_helper (s a1 a2 zd sk : Int) (hs : s * s = 1) :
    ((s * a1) * (zd * sk) - 0 * 0) * (s * a2) - ((s * a1) * (zd * zd * 0) + 0 * (zd * sk)) * 0 =
    sk * zd * (a1 * a2) := by
  have h : ((s * a1) * (zd * sk) - 0 * 0) * (s * a2) - ((s * a1) * (zd * zd * 0) + 0 * (zd * sk)) * 0 =
      (s * s) * (sk * zd * (a1 * a2)) := by int_ring
  rw [h, hs, Int.one_mul]

private theorem cavity_gen_diag2_helper (s a1 a2 zd sk : Int) (hs : s * s = 1) :
    ((s * a2) * (zd * sk) - 0 * (zd * zd * 0)) * (s * a1) - (0 * (zd * sk) + (s * a2) * 0) * 0 =
    sk * zd * (a2 * a1) := by
  have h : ((s * a2) * (zd * sk) - 0 * (zd * zd * 0)) * (s * a1) - (0 * (zd * sk) + (s * a2) * 0) * 0 =
      (s * s) * (sk * zd * (a2 * a1)) := by int_ring
  rw [h, hs, Int.one_mul]

theorem defect_cavity_general_zd_harmonic_exact (z1 z2 zd : Int) (m k : Nat) :
    defectCavityGeneralScaled z1 z2 zd m k =
      ⟨(-1 : Int) ^ k * zd * (z1 * z2) ^ (2 * m), 0, 0,
       (-1 : Int) ^ k * zd * (z1 * z2) ^ (2 * m)⟩ := by
  unfold defectCavityGeneralScaled
  rw [bilayerQuarterScaled_pow z1 z2 m, mirrorBilayerQuarterScaled_pow z1 z2 m]
  dsimp only [layerScaled, mul]
  have hs := neg_one_pow_sq m
  have hp1 := mul_pow_eq z1 z2 (2 * m)
  have hp2 := mul_pow_eq z2 z1 (2 * m)
  rw [Int.mul_comm z2 z1] at hp2
  congr 1
  · rw [cavity_gen_diag1_helper ((-1 : Int) ^ m) (z1 ^ (2 * m)) (z2 ^ (2 * m)) zd ((-1 : Int) ^ k) hs, hp1]
  · generalize (-1 : Int) ^ m = sm; generalize (-1 : Int) ^ k = sk
    generalize z1 ^ (2 * m) = a1; generalize z2 ^ (2 * m) = a2
    int_ring
  · generalize (-1 : Int) ^ m = sm; generalize (-1 : Int) ^ k = sk
    generalize z1 ^ (2 * m) = a1; generalize z2 ^ (2 * m) = a2
    int_ring
  · rw [cavity_gen_diag2_helper ((-1 : Int) ^ m) (z1 ^ (2 * m)) (z2 ^ (2 * m)) zd ((-1 : Int) ^ k) hs, hp2]

theorem defect_cavity_zd_harmonic_invariant_perfect_transmission (z1 z2 zd z0 : Int) (m k : Nat) :
    numSqScaled (defectCavityGeneralScaled z1 z2 zd m k) z0 z0 = 0 := by
  rw [defect_cavity_general_zd_harmonic_exact z1 z2 zd m k]
  unfold numSqScaled
  dsimp only
  generalize (-1 : Int) ^ k * zd * (z1 * z2) ^ (2 * m) = P
  int_ring

theorem defect_cavity_general_det (z1 z2 zd : Int) (m k : Nat) :
    det (defectCavityGeneralScaled z1 z2 zd m k) =
      (zd * (z1 * z2) ^ (2 * m)) * (zd * (z1 * z2) ^ (2 * m)) := by
  rw [defect_cavity_general_zd_harmonic_exact z1 z2 zd m k]
  unfold det
  dsimp only
  have hsk := neg_one_pow_sq k
  generalize (-1 : Int) ^ k = sk at hsk ⊢
  generalize (z1 * z2) ^ (2 * m) = P
  have h : (sk * zd * P) * (sk * zd * P) + 0 * 0 = (sk * sk) * ((zd * P) * (zd * P)) := by int_ring
  rw [h, hsk, Int.one_mul]

-- SECTION 7: CONSTRUCTIVE UNIVARIATE INTEGER POLYNOMIAL RING `PolyZ` &
-- KONU-4 BRAGG-VENDI SPECTRAL STOPBAND GATE SOUNDNESS
/-- Constructive univariate polynomial over `Int` represented as little-endian coefficients. -/
abbrev PolyZ := List Int

/-- Horner evaluation of a constructive polynomial `p : PolyZ` at `x : Int`. -/
def evalPoly : PolyZ → Int → Int
  | [], _ => 0
  | c :: cs, x => c + x * evalPoly cs x

/-- Scalar multiplication `k * p` in `PolyZ`. -/
def scalePoly (k : Int) : PolyZ → PolyZ
  | [] => []
  | c :: cs => (k * c) :: scalePoly k cs

/-- Additive inverse `-p` in `PolyZ`. -/
def negPoly : PolyZ → PolyZ
  | [] => []
  | c :: cs => (-c) :: negPoly cs

/-- Pointwise coefficient addition `p + q` in `PolyZ`. -/
def addPoly : PolyZ → PolyZ → PolyZ
  | [], q => q
  | p, [] => p
  | a :: xs, b :: ys => (a + b) :: addPoly xs ys

/-- Subtraction `p - q` in `PolyZ`. -/
def subPoly (p q : PolyZ) : PolyZ := addPoly p (negPoly q)

/-- Monomial shift `X * p` in `PolyZ`. -/
def shiftPoly (p : PolyZ) : PolyZ := 0 :: p

/-- Cauchy convolution product `p * q` in `PolyZ`. -/
def mulPoly : PolyZ → PolyZ → PolyZ
  | [], _ => []
  | a :: xs, q => addPoly (scalePoly a q) (shiftPoly (mulPoly xs q))

/-- Linear-time structural recursion computing `(S_n(X), S_{n+1}(X))` in `PolyZ × PolyZ`. -/
def chebPolySPair : Nat → PolyZ × PolyZ
  | 0 => ([], [1])
  | n + 1 =>
    let pr := chebPolySPair n
    (pr.2, subPoly (shiftPoly pr.2) pr.1)

/-- Constructive Chebyshev polynomial `S_n(X) = U_{n-1}(X/2)` in `PolyZ`. -/
def chebPolyS (n : Nat) : PolyZ := (chebPolySPair n).1

/-- Constructive Cassini polynomial `S_n(X)^2 + S_{n+1}(X)^2 - X * S_n(X) * S_{n+1}(X)` in `PolyZ`. -/
def cassiniPoly (n : Nat) : PolyZ :=
  subPoly (addPoly (mulPoly (chebPolyS n) (chebPolyS n))
                   (mulPoly (chebPolyS (n + 1)) (chebPolyS (n + 1))))
          (shiftPoly (mulPoly (chebPolyS n) (chebPolyS (n + 1))))

theorem evalPoly_zero (x : Int) : evalPoly ([] : PolyZ) x = 0 := rfl

theorem evalPoly_const (c x : Int) : evalPoly ([c] : PolyZ) x = c := by
  dsimp only [evalPoly]
  int_ring

theorem evalPoly_scalePoly (k : Int) (p : PolyZ) (x : Int) :
    evalPoly (scalePoly k p) x = k * evalPoly p x := by
  induction p with
  | nil =>
    dsimp only [scalePoly, evalPoly]
    int_ring
  | cons c cs ih =>
    dsimp only [scalePoly, evalPoly]
    rw [ih]
    int_ring

theorem evalPoly_negPoly (p : PolyZ) (x : Int) :
    evalPoly (negPoly p) x = -(evalPoly p x) := by
  induction p with
  | nil =>
    dsimp only [negPoly, evalPoly]
    int_ring
  | cons c cs ih =>
    dsimp only [negPoly, evalPoly]
    rw [ih]
    int_ring

theorem evalPoly_addPoly (p q : PolyZ) (x : Int) :
    evalPoly (addPoly p q) x = evalPoly p x + evalPoly q x := by
  induction p generalizing q with
  | nil =>
    dsimp only [addPoly, evalPoly]
    int_ring
  | cons a xs ih =>
    cases q with
    | nil =>
      dsimp only [addPoly, evalPoly]
      int_ring
    | cons b ys =>
      dsimp only [addPoly, evalPoly]
      rw [ih ys]
      int_ring

theorem evalPoly_subPoly (p q : PolyZ) (x : Int) :
    evalPoly (subPoly p q) x = evalPoly p x - evalPoly q x := by
  unfold subPoly
  rw [evalPoly_addPoly, evalPoly_negPoly]
  int_ring

theorem evalPoly_shiftPoly (p : PolyZ) (x : Int) :
    evalPoly (shiftPoly p) x = x * evalPoly p x := by
  dsimp only [shiftPoly, evalPoly]
  exact Int.zero_add (x * evalPoly p x)

theorem evalPoly_mulPoly (p q : PolyZ) (x : Int) :
    evalPoly (mulPoly p q) x = evalPoly p x * evalPoly q x := by
  induction p with
  | nil =>
    dsimp only [mulPoly, evalPoly]
    int_ring
  | cons a xs ih =>
    dsimp only [mulPoly, evalPoly]
    rw [evalPoly_addPoly, evalPoly_scalePoly, evalPoly_shiftPoly, ih]
    int_ring

theorem evalPoly_chebPolyS_pair (n : Nat) (t : Int) :
    evalPoly (chebPolyS n) t = chebS t n ∧
    evalPoly (chebPolyS (n + 1)) t = chebS t (n + 1) := by
  unfold chebPolyS
  induction n with
  | zero =>
    dsimp only [chebPolySPair, evalPoly, chebS]
    refine ⟨rfl, ?_⟩
    int_ring
  | succ k ih =>
    have ih2 : evalPoly (chebPolySPair k).2 t = chebS t (k + 1) := ih.2
    dsimp only [chebPolySPair]
    refine ⟨ih2, ?_⟩
    rw [evalPoly_subPoly, evalPoly_shiftPoly, ih2, ih.1, chebS_succ_succ]

theorem evalPoly_chebPolyS (n : Nat) (t : Int) :
    evalPoly (chebPolyS n) t = chebS t n :=
  (evalPoly_chebPolyS_pair n t).1

theorem evalPoly_cassiniPoly_eq_one (n : Nat) (t : Int) :
    evalPoly (cassiniPoly n) t = 1 := by
  unfold cassiniPoly
  rw [evalPoly_subPoly, evalPoly_addPoly, evalPoly_shiftPoly,
      evalPoly_mulPoly, evalPoly_mulPoly, evalPoly_mulPoly,
      evalPoly_chebPolyS n t, evalPoly_chebPolyS (n + 1) t]
  have hmul : t * (chebS t n * chebS t (n + 1)) = t * chebS t n * chebS t (n + 1) := by int_ring
  rw [hmul]
  exact chebS_cassini t n

theorem matPow_eq_eval_chebPolyS (M : LosslessTMM) (hM : det M = 1) (n : Nat) :
    matPow M (n + 1) =
      addMat (scaleMat (evalPoly (chebPolyS (n + 1)) (tr M)) M)
             (scaleMat (-(evalPoly (chebPolyS n) (tr M))) idMat) := by
  rw [evalPoly_chebPolyS (n + 1) (tr M), evalPoly_chebPolyS n (tr M)]
  exact matPow_chebyshev M hM n

theorem bragg_vendi_poly_stopband_gate_monotone (M : LosslessTMM) (z0 tau : Int) (n : Nat)
    (hM : det M = 1) (ht : 2 ≤ tr M ∨ tr M ≤ -2)
    (hrefl : 0 < numSqScaled M z0 z0)
    (hgate : tau ≤ evalPoly (mulPoly (chebPolyS n) (chebPolyS n)) (tr M) * numSqScaled M z0 z0) :
    tau < numSqScaled (matPow M (n + 1)) z0 z0 := by
  have hmul : evalPoly (mulPoly (chebPolyS n) (chebPolyS n)) (tr M) =
      chebS (tr M) n * chebS (tr M) n := by
    rw [evalPoly_mulPoly, evalPoly_chebPolyS]
  rw [hmul, ← abeles_chebyshev_numSq_scaling M z0 n hM] at hgate
  exact Int.lt_of_le_of_lt hgate (stopband_no_fabry_perot_zeros M z0 n hM ht hrefl).1

#print axioms det_idMat
#print axioms det_mul
#print axioms det_layerScaled
#print axioms det_stackMat
#print axioms det_matPow
#print axioms energy_conservation_identity
#print axioms energy_conservation_unimodular
#print axioms numSqScaled_nonneg
#print axioms passivity_bounds
#print axioms det_bilayerQuarterScaled
#print axioms bilayerQuarterScaled_pow
#print axioms quarter_wave_even_exact
#print axioms quarter_wave_odd_exact
#print axioms quarter_wave_reflection_sharp_bounds
#print axioms quarter_wave_strict_mono
#print axioms bloch_stopband_quarter_wave
#print axioms half_wave_pow
#print axioms half_wave_transparency
#print axioms cayley_hamilton_unimodular
#print axioms matPow_chebyshev
#print axioms chebS_cassini
#print axioms fabry_perot_chebyshev_zero_transmission
#print axioms mirrorBilayerQuarterScaled_pow
#print axioms defect_cavity_quarter_wave_exact
#print axioms defect_cavity_perfect_transmission
#print axioms defect_cavity_strictly_beats_plain_mirror
#print axioms abeles_chebyshev_numSq_scaling
#print axioms fabry_perot_chebyshev_zero_iff
#print axioms chebS_neg_pair
#print axioms chebS_neg_sq
#print axioms chebS_stopband_pos_mono
#print axioms chebS_stopband_sq_strict_mono
#print axioms stopband_no_fabry_perot_zeros
#print axioms chebS_passband_zero_roots
#print axioms chebS_passband_one_roots
#print axioms chebS_passband_neg_one_roots
#print axioms revMat_anti_mul
#print axioms revMat_invariants
#print axioms revMat_matPow
#print axioms palindromic_defect_cavity_diag_sym
#print axioms defect_cavity_general_zd_harmonic_exact
#print axioms defect_cavity_zd_harmonic_invariant_perfect_transmission
#print axioms defect_cavity_general_det
#print axioms evalPoly_zero
#print axioms evalPoly_const
#print axioms evalPoly_scalePoly
#print axioms evalPoly_negPoly
#print axioms evalPoly_addPoly
#print axioms evalPoly_subPoly
#print axioms evalPoly_shiftPoly
#print axioms evalPoly_mulPoly
#print axioms evalPoly_chebPolyS_pair
#print axioms evalPoly_chebPolyS
#print axioms evalPoly_cassiniPoly_eq_one
#print axioms matPow_eq_eval_chebPolyS
#print axioms bragg_vendi_poly_stopband_gate_monotone

end AlpLab.Konu10.AcousticBraggTMM
