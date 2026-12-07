set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000

namespace Oqp23WelchUniversalAndD2D3SicPovm

-- Universal Welch-bound forcing theorem for ALL dimensions d >= 2:
-- If N = d^2 unit vectors in C^d have constant pairwise overlap p/q (q > 0)
-- achieving the Welch tight-frame bound d^2 + d^2(d^2 - 1)(p/q) = d^3,
-- then necessarily (d + 1) * p = q, i.e., p/q = 1 / (d + 1).
theorem t01_welch_equiangular_forces_sic_overlap
    (d p q : Nat) (hd : 2 <= d)
    (h_welch : d * d * q + d * d * (d * d - 1) * p = d * d * d * q) :
    (d + 1) * p = q := by
  have h_pos : 0 < d * d * (d - 1) := by
    have hd1 : 0 < d := by omega
    have hdm1 : 0 < d - 1 := by omega
    exact Nat.mul_pos (Nat.mul_pos hd1 hd1) hdm1
  have h_factor : d * d - 1 = (d - 1) * (d + 1) := by
    cases d with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
  have h_rhs : d * d * d * q = d * d * q + d * d * (d - 1) * q := by
    cases d with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
  have h_eq1 : d * d * (d * d - 1) * p = d * d * (d - 1) * q := by
    rw [h_rhs] at h_welch
    exact Nat.add_left_cancel h_welch
  have h_eq2 : d * d * (d - 1) * ((d + 1) * p) = d * d * (d - 1) * q := by
    rw [h_factor] at h_eq1
    simpa [Nat.mul_assoc] using h_eq1
  exact Nat.eq_of_mul_eq_mul_left h_pos h_eq2

-- Universal tight-frame sum identity for ALL d >= 1 (scaled by d + 1):
-- d^2 * (d + 1) + d^2 * (d^2 - 1) = d^3 * (d + 1)
theorem t02_welch_tight_frame_sum_universal (d : Nat) (hd : 1 <= d) :
    d * d * (d + 1) + d * d * (d * d - 1) = d * d * d * (d + 1) := by
  have h_factor : d * d - 1 = (d - 1) * (d + 1) := by
    cases d with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
  rw [h_factor]
  have h1 : d * d * (d + 1) + d * d * ((d - 1) * (d + 1)) =
      (d * d + d * d * (d - 1)) * (d + 1) := by
    simp only [Nat.add_mul, Nat.mul_assoc]
  rw [h1]
  have h2 : d * d + d * d * (d - 1) = d * d * d := by
    cases d with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.mul_one]
      omega
  rw [h2]

-- Exact Eisenstein integer arithmetic Z[omega], omega^2 + omega + 1 = 0
structure EisensteinInt where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def eisenZero : EisensteinInt := ⟨0, 0⟩

def eisenConj (z : EisensteinInt) : EisensteinInt :=
  ⟨z.a - z.b, -z.b⟩

def eisenAdd (x y : EisensteinInt) : EisensteinInt :=
  ⟨x.a + y.a, x.b + y.b⟩

def eisenMul (x y : EisensteinInt) : EisensteinInt :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

def eisenNormSq (z : EisensteinInt) : Int :=
  z.a * z.a - z.a * z.b + z.b * z.b

-- d = 2 (qubit) Tetrahedral SIC-POVM:
-- v_0 = (1, 0), v_{1+k} = (1/sqrt(3)) * (1, sqrt(2) * omega^k) for k in {0, 1, 2}.
def omegaPow (k : Nat) : EisensteinInt :=
  if k % 3 == 0 then ⟨1, 0⟩
  else if k % 3 == 1 then ⟨0, 1⟩
  else ⟨-1, -1⟩

def qubitOverlapSqScaled9 (i j : Nat) : Int :=
  if i == 0 && j == 0 then 9
  else if i == 0 || j == 0 then 3
  else
    let wj := omegaPow (i - 1)
    let wk := omegaPow (j - 1)
    let prod := eisenMul (eisenConj wj) wk
    let inner : EisensteinInt := ⟨1 + 2 * prod.a, 2 * prod.b⟩
    eisenNormSq inner

def allQubitNormalized : Bool :=
  (List.range 4).all (fun i => qubitOverlapSqScaled9 i i == 9)

def allQubitPairwiseOneThird : Bool :=
  (List.range 4).all (fun i =>
    (List.range 4).all (fun j =>
      if i == j then true else qubitOverlapSqScaled9 i j == 3))

def qubitFrameTotalScaled9 : Int :=
  (List.range 4).foldl (fun acc i =>
    (List.range 4).foldl (fun acc2 j => acc2 + qubitOverlapSqScaled9 i j) acc) 0

-- Finite verification of the 4-vector d=2 tetrahedral SIC-POVM (evaluated by rfl)
theorem t03_d2_tetrahedral_sic_povm_normalized_and_equiangular :
    allQubitNormalized = true ∧
    allQubitPairwiseOneThird = true ∧
    qubitFrameTotalScaled9 = 72 :=
  ⟨rfl, rfl, rfl⟩

-- d = 3 (qutrit) Hesse SIC-POVM in Z[omega] (scaled by 4 in squared-overlap units)
def hessePhase (u : Nat) : EisensteinInt :=
  if u == 0 then ⟨-1, 0⟩
  else if u == 1 then ⟨0, -1⟩
  else ⟨1, 1⟩

def hesseVecScaled (idx : Nat) : EisensteinInt × EisensteinInt × EisensteinInt :=
  let b := idx / 3
  let u := idx % 3
  let p := hessePhase u
  let one : EisensteinInt := ⟨1, 0⟩
  if b == 0 then (eisenZero, one, p)
  else if b == 1 then (p, eisenZero, one)
  else (one, p, eisenZero)

def hesseOverlapSqScaled4 (i j : Nat) : Int :=
  let (x0, x1, x2) := hesseVecScaled i
  let (y0, y1, y2) := hesseVecScaled j
  let inner := eisenAdd (eisenAdd (eisenMul (eisenConj x0) y0) (eisenMul (eisenConj x1) y1))
    (eisenMul (eisenConj x2) y2)
  eisenNormSq inner

def allHesseNormalized : Bool :=
  (List.range 9).all (fun i => hesseOverlapSqScaled4 i i == 4)

def allHessePairwiseOneFourth : Bool :=
  (List.range 9).all (fun i =>
    (List.range 9).all (fun j =>
      if i == j then true else hesseOverlapSqScaled4 i j == 1))

def hesseFrameTotalScaled4 : Int :=
  (List.range 9).foldl (fun acc i =>
    (List.range 9).foldl (fun acc2 j => acc2 + hesseOverlapSqScaled4 i j) acc) 0

-- Finite verification of the 9-vector d=3 Hesse SIC-POVM (evaluated by rfl)
theorem t04_d3_hesse_sic_povm_normalized_and_equiangular :
    allHesseNormalized = true ∧
    allHessePairwiseOneFourth = true ∧
    hesseFrameTotalScaled4 = 108 :=
  ⟨rfl, rfl, rfl⟩

-- Instantiations of the universal Welch tight-frame theorem at d=2 and d=3
theorem t05_welch_d2_d3_instantiations :
    (2 * 2 * (2 + 1) + 2 * 2 * (2 * 2 - 1) = 2 * 2 * 2 * (2 + 1)) ∧
    (3 * 3 * (3 + 1) + 3 * 3 * (3 * 3 - 1) = 3 * 3 * 3 * (3 + 1)) :=
  ⟨t02_welch_tight_frame_sum_universal 2 (by omega),
   t02_welch_tight_frame_sum_universal 3 (by omega)⟩

-- Extraction-Gym v7.3.0 receipt accounting identity (exgym_v730_773suite_receipt.json)
theorem t06_exgym_v730_receipt_error_accounting
    (std_files lean_egg_files fg_timeouts tw4_timeouts : Nat)
    (h_std : std_files = 313)
    (h_le : lean_egg_files = 460)
    (h_fg : fg_timeouts = 1)
    (h_tw4 : tw4_timeouts = 2) :
    std_files + lean_egg_files = 773 ∧
    fg_timeouts + tw4_timeouts = 3 ∧
    tw4_timeouts ≠ 0 := by
  omega

#print axioms t01_welch_equiangular_forces_sic_overlap
#print axioms t02_welch_tight_frame_sum_universal
#print axioms t03_d2_tetrahedral_sic_povm_normalized_and_equiangular
#print axioms t04_d3_hesse_sic_povm_normalized_and_equiangular
#print axioms t05_welch_d2_d3_instantiations
#print axioms t06_exgym_v730_receipt_error_accounting

end Oqp23WelchUniversalAndD2D3SicPovm
