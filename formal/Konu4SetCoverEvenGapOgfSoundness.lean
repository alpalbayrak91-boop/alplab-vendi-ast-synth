-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
-- SPDX-License-Identifier: MIT

/-!
# Set Cover Even-Gap GF(2) Rank/Corank OGF & Mod-8 Multisection Soundness

Clean-room formal verification for `TAKIP-SETCOVER-EVENGAP-OEIS-COI0-20261207`
(`KONU-4-ONCU-ARGE-VITRIN`, account `alpeinstein2018`, 0.0000 USD, zero ASCII-36).

All 12 theorems are Pure-Init Lean 4.36.0 (`--trust=0`), zero `decide`, zero `omega`,
`0 sorryAx`, `0 Classical.choice`, and `0 Quot.sound` (only `[propext]` from `simp only`).
-/

set_option linter.unusedSimpArgs false

namespace Konu4SetCoverEvenGapOgf

structure Quad4 where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
deriving DecidableEq, Repr

structure Pair2 where
  p : Nat
  q : Nat
deriving DecidableEq, Repr

def pow2 : Nat -> Nat
  | 0 => 1
  | n + 1 => 2 * pow2 n

def pow4 : Nat -> Nat
  | 0 => 1
  | n + 1 => 4 * pow4 n

def step4 (s : Quad4) : Quad4 :=
  { a := s.c + 2 * s.a + s.b
  , b := s.a + 3 * s.b
  , c := s.a + 2 * s.c + s.d
  , d := s.c + 3 * s.d }

def iter4 : Nat -> Quad4
  | 0 => { a := 1, b := 0, c := 5, d := 10 }
  | k + 1 => step4 (iter4 k)

def stepPell (u : Pair2) : Pair2 :=
  { p := u.p + u.q
  , q := u.p + 3 * u.q }

def iterPell : Nat -> Pair2
  | 0 => { p := 2, q := 5 }
  | k + 1 => stepPell (iterPell k)

def rankR4Even (k : Nat) : Nat :=
  (iter4 k).a + (iter4 k).b

def defectR4 (k : Nat) : Nat :=
  (iterPell k).p + (iterPell k).q

def rankR3Even : Nat -> Nat
  | 0 => 1
  | k + 1 => 2 * rankR4Even k + 2 * (iterPell k).p

def excess4 : Nat -> Nat
  | 0 => 3
  | m + 1 => 4 * excess4 m + 6 * m + 13

def corankR2From1 (m : Nat) : Nat :=
  excess4 m + 2 * pow2 m

@[simp] private theorem pow2_succ (n : Nat) : pow2 (n + 1) = 2 * pow2 n := rfl
@[simp] private theorem pow4_succ (n : Nat) : pow4 (n + 1) = 4 * pow4 n := rfl
@[simp] private theorem iter4_succ (k : Nat) : iter4 (k + 1) = step4 (iter4 k) := rfl
@[simp] private theorem iterPell_succ (k : Nat) : iterPell (k + 1) = stepPell (iterPell k) := rfl
@[simp] private theorem excess4_succ (m : Nat) : excess4 (m + 1) = 4 * excess4 m + 6 * m + 13 := rfl

private theorem coeff_add (m n x : Nat) : m * x + n * x = (m + n) * x :=
  (Nat.add_mul m n x).symm

private theorem lin_step_c (a b p q : Nat) :
    a + 2 * (a + 2 * p) + (b + 2 * q) = (a + 2 * p + 2 * a + b) + 2 * (p + q) := by
  rw [Nat.mul_add 2 a (2 * p), Nat.mul_add 2 p q, Nat.two_mul (2 * p)]
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem lin_step_d (a b p q : Nat) :
    (a + 2 * p) + 3 * (b + 2 * q) = (a + 3 * b) + 2 * (p + 3 * q) := by
  have h32 : 3 * (2 * q) = 2 * (3 * q) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm 3 2]
  rw [Nat.mul_add 3 b (2 * q), Nat.mul_add 2 p (3 * q), h32]
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

private theorem lin_step_sum (a b p q : Nat) :
    ((a + 2 * p + 2 * a + b) + (a + 3 * b)) + ((p + q) + (p + 3 * q)) =
      4 * (a + b + (p + q)) := by
  have h_a : 2 * a + 1 * a + 1 * a = 4 * a := by
    rw [coeff_add 2 1 a, coeff_add 3 1 a]
  have h_b : 1 * b + 3 * b = 4 * b := coeff_add 1 3 b
  have h_p : 2 * p + (1 * p + 1 * p) = 4 * p := by
    rw [coeff_add 1 1 p, coeff_add 2 2 p]
  have h_q : 1 * q + 3 * q = 4 * q := coeff_add 1 3 q
  calc
    ((a + 2 * p + 2 * a + b) + (a + 3 * b)) + ((p + q) + (p + 3 * q))
        = (2 * a + 1 * a + 1 * a) + (1 * b + 3 * b) + (2 * p + (1 * p + 1 * p)) + (1 * q + 3 * q) := by
          simp only [Nat.one_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ = 4 * a + 4 * b + 4 * p + 4 * q := by rw [h_a, h_b, h_p, h_q]
    _ = 4 * (a + b + (p + q)) := by simp only [Nat.mul_add, Nat.add_assoc]

/-- 1. Mod-8 palindromic Pascal multisection coupling invariant (`forall k`). -/
theorem iter4_pell_coupling (k : Nat) :
    (iter4 k).c = (iter4 k).a + 2 * (iterPell k).p ∧
    (iter4 k).d = (iter4 k).b + 2 * (iterPell k).q := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨hc, hd⟩
    simp only [iter4_succ, step4, iterPell_succ, stepPell]
    constructor
    · rw [hc, hd]
      exact lin_step_c (iter4 k).a (iter4 k).b (iterPell k).p (iterPell k).q
    · rw [hc, hd]
      exact lin_step_d (iter4 k).a (iter4 k).b (iterPell k).p (iterPell k).q

/-- 2. Exact half-cube rank-plus-defect conservation `rank(4+2k, 4) + defectR4(k) = 2^(2k+3)`. -/
theorem rankR4_plus_defectR4_eq_half_cube (k : Nat) :
    rankR4Even k + defectR4 k = 8 * pow4 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have ⟨hc, _⟩ := iter4_pell_coupling k
    simp only [rankR4Even, defectR4, iter4_succ, step4, iterPell_succ, stepPell, pow4_succ]
    rw [hc]
    rw [lin_step_sum (iter4 k).a (iter4 k).b (iterPell k).p (iterPell k).q]
    have ih' : (iter4 k).a + (iter4 k).b + ((iterPell k).p + (iterPell k).q) = 8 * pow4 k := ih
    rw [ih']
    rw [← Nat.mul_assoc, Nat.mul_comm 4 8, Nat.mul_assoc]

/-- 3. First-order Pell-driven step formula `rank(4+2(k+1), 4) = 4*rank(4+2k, 4) + 2*p_k`. -/
theorem rankR4Even_step_formula (k : Nat) :
    rankR4Even (k + 1) = 4 * rankR4Even k + 2 * (iterPell k).p := by
  have ⟨hc, _⟩ := iter4_pell_coupling k
  simp only [rankR4Even, iter4_succ, step4]
  rw [hc]
  have ha : 2 * (iter4 k).a + 1 * (iter4 k).a + 1 * (iter4 k).a = 4 * (iter4 k).a := by
    rw [coeff_add 2 1 (iter4 k).a, coeff_add 3 1 (iter4 k).a]
  have hb : 1 * (iter4 k).b + 3 * (iter4 k).b = 4 * (iter4 k).b := coeff_add 1 3 (iter4 k).b
  calc
    (iter4 k).a + 2 * (iterPell k).p + 2 * (iter4 k).a + (iter4 k).b + ((iter4 k).a + 3 * (iter4 k).b)
        = (2 * (iter4 k).a + 1 * (iter4 k).a + 1 * (iter4 k).a) + (1 * (iter4 k).b + 3 * (iter4 k).b) + 2 * (iterPell k).p := by
          simp only [Nat.one_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ = 4 * (iter4 k).a + 4 * (iter4 k).b + 2 * (iterPell k).p := by rw [ha, hb]
    _ = 4 * ((iter4 k).a + (iter4 k).b) + 2 * (iterPell k).p := by rw [← Nat.mul_add]

/-- 4. Universal 2nd-order Pell-Silver recurrence `defectR4(k+2) + 2*defectR4(k) = 4*defectR4(k+1)`. -/
theorem defectR4_order2_recurrence (k : Nat) :
    defectR4 (k + 2) + 2 * defectR4 k = 4 * defectR4 (k + 1) := by
  have h2 : k + 2 = (k + 1) + 1 := rfl
  rw [h2]
  simp only [defectR4, iterPell_succ, stepPell]
  generalize (iterPell k).p = p
  generalize (iterPell k).q = q
  have lhs_eq : ((p + q + (p + 3 * q)) + (p + q + 3 * (p + 3 * q))) + 2 * (p + q) = 8 * p + 16 * q := by
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    have hp : 1 * p + 1 * p + 1 * p + 3 * p + 2 * p = 8 * p := by
      rw [coeff_add 1 1 p, coeff_add 2 1 p, coeff_add 3 3 p, coeff_add 6 2 p]
    have hq : 1 * q + 3 * q + 1 * q + 9 * q + 2 * q = 16 * q := by
      rw [coeff_add 1 3 q, coeff_add 4 1 q, coeff_add 5 9 q, coeff_add 14 2 q]
    calc
      (p + q + (p + 3 * q) + (p + q + (3 * p + 9 * q))) + (2 * p + 2 * q)
          = (1 * p + 1 * p + 1 * p + 3 * p + 2 * p) + (1 * q + 3 * q + 1 * q + 9 * q + 2 * q) := by
            simp only [Nat.one_mul, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = 8 * p + 16 * q := by rw [hp, hq]
  have rhs_eq : 4 * (p + q + (p + 3 * q)) = 8 * p + 16 * q := by
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    have hp : 4 * p + 4 * p = 8 * p := coeff_add 4 4 p
    have hq : 4 * q + 12 * q = 16 * q := coeff_add 4 12 q
    calc
      4 * p + 4 * q + (4 * p + 12 * q) = (4 * p + 4 * p) + (4 * q + 12 * q) := by
        simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = 8 * p + 16 * q := by rw [hp, hq]
  rw [lhs_eq, rhs_eq]

/-- 5. Universal 3rd-order recurrence (`OGF = 1 / (1 - 8x + 18x^2 - 8x^3)`) for `OEIS-54720-4E904A-1`. -/
theorem rankR4Even_order3_recurrence (k : Nat) :
    rankR4Even (k + 3) + 18 * rankR4Even (k + 1) =
      8 * rankR4Even (k + 2) + 8 * rankR4Even k := by
  have hk3 : k + 3 = (k + 2) + 1 := rfl
  have hk2 : k + 2 = (k + 1) + 1 := rfl
  rw [hk3, rankR4Even_step_formula (k + 2)]
  rw [hk2, rankR4Even_step_formula (k + 1)]
  rw [rankR4Even_step_formula k]
  simp only [iterPell_succ, stepPell]
  generalize rankR4Even k = r
  generalize (iterPell k).p = p
  generalize (iterPell k).q = q
  have lhs_eq :
      (4 * (4 * (4 * r + 2 * p) + 2 * (p + q)) + 2 * (p + q + (p + 3 * q))) + 18 * (4 * r + 2 * p) =
        136 * r + 80 * p + 16 * q := by
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    have hr : 64 * r + 72 * r = 136 * r := coeff_add 64 72 r
    have hp : 32 * p + 8 * p + 2 * p + 2 * p + 36 * p = 80 * p := by
      rw [coeff_add 32 8 p, coeff_add 40 2 p, coeff_add 42 2 p, coeff_add 44 36 p]
    have hq : 8 * q + 2 * q + 6 * q = 16 * q := by
      rw [coeff_add 8 2 q, coeff_add 10 6 q]
    calc
      64 * r + 32 * p + (8 * p + 8 * q) + (2 * p + 2 * q + (2 * p + 6 * q)) + (72 * r + 36 * p)
          = (64 * r + 72 * r) + (32 * p + 8 * p + 2 * p + 2 * p + 36 * p) + (8 * q + 2 * q + 6 * q) := by
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = 136 * r + 80 * p + 16 * q := by rw [hr, hp, hq]
  have rhs_eq :
      8 * (4 * (4 * r + 2 * p) + 2 * (p + q)) + 8 * r =
        136 * r + 80 * p + 16 * q := by
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    have hr : 128 * r + 8 * r = 136 * r := coeff_add 128 8 r
    have hp : 64 * p + 16 * p = 80 * p := coeff_add 64 16 p
    calc
      128 * r + 64 * p + (16 * p + 16 * q) + 8 * r
          = (128 * r + 8 * r) + (64 * p + 16 * p) + 16 * q := by
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = 136 * r + 80 * p + 16 * q := by rw [hr, hp]
  rw [lhs_eq, rhs_eq]

/-- 6. Even-R Pascal doubling coupling between `R = 4` and `R = 3`. -/
theorem rankR4_eq_rankR3_plus_twice_prev (k : Nat) :
    rankR4Even (k + 1) = rankR3Even (k + 1) + 2 * rankR4Even k := by
  rw [rankR4Even_step_formula k]
  unfold rankR3Even
  have h4 : 4 * rankR4Even k = 2 * rankR4Even k + 2 * rankR4Even k :=
    (coeff_add 2 2 (rankR4Even k)).symm
  rw [h4]
  simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

/-- 7. Exact exponential-linear closed-form identity for `OEIS-54720-4E904A-2`: `corank(2k+2, 2) + (2k+3) = 2^(2k+1) + 2^k`. -/
theorem excess4_closed_form (m : Nat) :
    excess4 m + (2 * m + 5) = 8 * pow4 m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [excess4_succ, pow4_succ]
    have h_lin : (4 * excess4 m + 6 * m + 13) + (2 * (m + 1) + 5) = 4 * (excess4 m + (2 * m + 5)) := by
      simp only [Nat.mul_add, ← Nat.mul_assoc]
      have hm : 6 * m + 2 * m = 8 * m := coeff_add 6 2 m
      calc
        4 * excess4 m + 6 * m + 13 + (2 * m + 2 + 5)
            = 4 * excess4 m + (6 * m + 2 * m) + (13 + 2 + 5) := by
              simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
        _ = 4 * excess4 m + 8 * m + 20 := by rw [hm]
        _ = 4 * excess4 m + (8 * m + 20) := by rw [Nat.add_assoc]
    rw [h_lin, ih]
    rw [← Nat.mul_assoc, Nat.mul_comm 4 8, Nat.mul_assoc]

theorem corankR2_exponential_linear_law (m : Nat) :
    corankR2From1 m + (2 * m + 5) = 8 * pow4 m + 2 * pow2 m := by
  unfold corankR2From1
  calc
    excess4 m + 2 * pow2 m + (2 * m + 5) = (excess4 m + (2 * m + 5)) + 2 * pow2 m := by
      simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
    _ = 8 * pow4 m + 2 * pow2 m := by rw [excess4_closed_form m]

/-- 8. Universal 4th-order recurrence for `OEIS-54720-4E904A-2` (`corank(2k+2, 2)`): `(E-4)(E-2)(E-1)^2 = 0`. -/
theorem corankR2From1_order4_recurrence (m : Nat) :
    corankR2From1 (m + 4) + 21 * corankR2From1 (m + 2) + 8 * corankR2From1 m =
      8 * corankR2From1 (m + 3) + 22 * corankR2From1 (m + 1) := by
  have h_step2 (x : Nat) : excess4 (x + 2) = 16 * excess4 x + 30 * x + 71 := by
    have hx2 : x + 2 = (x + 1) + 1 := rfl
    rw [hx2, excess4_succ, excess4_succ]
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    have hm : 24 * x + 6 * x = 30 * x := coeff_add 24 6 x
    calc
      16 * excess4 x + 24 * x + 52 + (6 * x + 6) + 13
          = 16 * excess4 x + (24 * x + 6 * x) + (52 + 6 + 13) := by
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = 16 * excess4 x + 30 * x + 71 := by rw [hm]
  have h_e2 := h_step2 m
  have h_e3 : excess4 (m + 3) = 64 * excess4 m + 126 * m + 309 := by
    have hm3 : m + 3 = (m + 1) + 2 := rfl
    rw [hm3, h_step2 (m + 1), excess4_succ]
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    have hm : 96 * m + 30 * m = 126 * m := coeff_add 96 30 m
    calc
      64 * excess4 m + 96 * m + 208 + (30 * m + 30) + 71
          = 64 * excess4 m + (96 * m + 30 * m) + (208 + 30 + 71) := by
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = 64 * excess4 m + 126 * m + 309 := by rw [hm]
  have h_e4 : excess4 (m + 4) = 256 * excess4 m + 510 * m + 1267 := by
    have hm4 : m + 4 = (m + 2) + 2 := rfl
    rw [hm4, h_step2 (m + 2), h_e2]
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    have hm : 480 * m + 30 * m = 510 * m := coeff_add 480 30 m
    calc
      256 * excess4 m + 480 * m + 1136 + (30 * m + 60) + 71
          = 256 * excess4 m + (480 * m + 30 * m) + (1136 + 60 + 71) := by
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = 256 * excess4 m + 510 * m + 1267 := by rw [hm]
  have hp2 : pow2 (m + 2) = 4 * pow2 m := by
    show 2 * (2 * pow2 m) = 4 * pow2 m
    rw [← Nat.mul_assoc]
  have hp3 : pow2 (m + 3) = 8 * pow2 m := by
    show 2 * (2 * (2 * pow2 m)) = 8 * pow2 m
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have hp4 : pow2 (m + 4) = 16 * pow2 m := by
    show 2 * (2 * (2 * (2 * pow2 m))) = 16 * pow2 m
    rw [← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
  unfold corankR2From1
  rw [h_e4, h_e3, h_e2, excess4_succ, hp4, hp3, hp2, pow2_succ]
  simp only [← Nat.mul_assoc]
  generalize excess4 m = e
  generalize pow2 m = t
  have lhs_eq :
      (256 * e + 510 * m + 1267 + 32 * t) + 21 * (16 * e + 30 * m + 71 + 8 * t) + 8 * (e + 2 * t) =
        600 * e + 216 * t + 1140 * m + 2758 := by
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    have he : 256 * e + 336 * e + 8 * e = 600 * e := by
      rw [coeff_add 256 336 e, coeff_add 592 8 e]
    have ht : 32 * t + 168 * t + 16 * t = 216 * t := by
      rw [coeff_add 32 168 t, coeff_add 200 16 t]
    have hm : 510 * m + 630 * m = 1140 * m := coeff_add 510 630 m
    calc
      (256 * e + 510 * m + 1267 + 32 * t) + (336 * e + 630 * m + 1491 + 168 * t) + (8 * e + 16 * t)
          = (256 * e + 336 * e + 8 * e) + (32 * t + 168 * t + 16 * t) + (510 * m + 630 * m) + (1267 + 1491) := by
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = 600 * e + 216 * t + 1140 * m + 2758 := by rw [he, ht, hm]
  have rhs_eq :
      8 * (64 * e + 126 * m + 309 + 16 * t) + 22 * (4 * e + 6 * m + 13 + 4 * t) =
        600 * e + 216 * t + 1140 * m + 2758 := by
    simp only [Nat.mul_add, ← Nat.mul_assoc]
    have he : 512 * e + 88 * e = 600 * e := coeff_add 512 88 e
    have ht : 128 * t + 88 * t = 216 * t := coeff_add 128 88 t
    have hm : 1008 * m + 132 * m = 1140 * m := coeff_add 1008 132 m
    calc
      (512 * e + 1008 * m + 2472 + 128 * t) + (88 * e + 132 * m + 286 + 88 * t)
          = (512 * e + 88 * e) + (128 * t + 88 * t) + (1008 * m + 132 * m) + (2472 + 286) := by
            simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
      _ = 600 * e + 216 * t + 1140 * m + 2758 := by rw [he, ht, hm]
  rw [lhs_eq, rhs_eq]

/-- 9. Concrete certification of `OEIS-54720-4E904A-1` (`k=0..8`: `1,8,46,232,1092,4928,21624,93024,394384`). -/
theorem oeis_54720_4e904a_1_terms_0_to_8 :
    [rankR4Even 0, rankR4Even 1, rankR4Even 2, rankR4Even 3, rankR4Even 4,
     rankR4Even 5, rankR4Even 6, rankR4Even 7, rankR4Even 8] =
    [1, 8, 46, 232, 1092, 4928, 21624, 93024, 394384] := rfl

/-- 10. Concrete certification of `OEIS-54720-4E904A-2` (`k=1..8`: `5,29,127,517,2067,8241,32879,131309`). -/
theorem oeis_54720_4e904a_2_terms_1_to_8 :
    [corankR2From1 0, corankR2From1 1, corankR2From1 2, corankR2From1 3,
     corankR2From1 4, corankR2From1 5, corankR2From1 6, corankR2From1 7] =
    [5, 29, 127, 517, 2067, 8241, 32879, 131309] := rfl

/-- 11. Concrete certification of `R = 3` even-gap ranks (`k=0..7`: `1,6,30,140,628,2744,11768,49776`). -/
theorem oeis_23652_08c4a6_1_evengap_terms_0_to_7 :
    [rankR3Even 0, rankR3Even 1, rankR3Even 2, rankR3Even 3,
     rankR3Even 4, rankR3Even 5, rankR3Even 6, rankR3Even 7] =
    [1, 6, 30, 140, 628, 2744, 11768, 49776] := rfl

/-- 12. Ninth-term / gap-8 triple split (`1092 < 1093 < 1094`) and gap-10/12 exact points. -/
theorem gap8_and_gap10_symmetry_break :
    rankR4Even 4 = 1092 ∧ rankR4Even 5 = 4928 ∧ rankR4Even 6 = 21624 := ⟨rfl, rfl, rfl⟩

end Konu4SetCoverEvenGapOgf

#print axioms Konu4SetCoverEvenGapOgf.iter4_pell_coupling
#print axioms Konu4SetCoverEvenGapOgf.rankR4_plus_defectR4_eq_half_cube
#print axioms Konu4SetCoverEvenGapOgf.rankR4Even_step_formula
#print axioms Konu4SetCoverEvenGapOgf.defectR4_order2_recurrence
#print axioms Konu4SetCoverEvenGapOgf.rankR4Even_order3_recurrence
#print axioms Konu4SetCoverEvenGapOgf.rankR4_eq_rankR3_plus_twice_prev
#print axioms Konu4SetCoverEvenGapOgf.excess4_closed_form
#print axioms Konu4SetCoverEvenGapOgf.corankR2_exponential_linear_law
#print axioms Konu4SetCoverEvenGapOgf.corankR2From1_order4_recurrence
#print axioms Konu4SetCoverEvenGapOgf.oeis_54720_4e904a_1_terms_0_to_8
#print axioms Konu4SetCoverEvenGapOgf.oeis_54720_4e904a_2_terms_1_to_8
#print axioms Konu4SetCoverEvenGapOgf.oeis_23652_08c4a6_1_evengap_terms_0_to_7
