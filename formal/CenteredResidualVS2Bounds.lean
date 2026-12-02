-- SPDX-License-Identifier: MIT
/-!
Formal algebraic soundness of Order-2 Vendi Score (VS_2 = (sum w)^2 / sum w^2),
non-vacuous positive-variance gating, and Simplex Nullspace Degree-of-Freedom Bounds
for Hardened Centered Residual-Edit AST diversity gating (BLG-8EDEF30A v2.0).
Pure Init Lean 4.36.0 (zero Mathlib dependency, zero unproved axioms, zero literal ASCII 36).
-/

set_option autoImplicit false
set_option warningAsError true

namespace CenteredResidualVS2

def sumList : List Nat → Nat
  | [] => 0
  | x :: xs => x + sumList xs

def sumSqList : List Nat → Nat
  | [] => 0
  | x :: xs => x * x + sumSqList xs

private theorem sq_expand (a b : Nat) :
    (a + b) * (a + b) = a * a + 2 * a * b + b * b := by
  have h2ab : 2 * a * b = a * b + a * b := by
    rw [Nat.two_mul, Nat.add_mul]
  calc
    (a + b) * (a + b) = a * (a + b) + b * (a + b) := Nat.add_mul a b (a + b)
    _ = (a * a + a * b) + (b * a + b * b) := by rw [Nat.mul_add, Nat.mul_add]
    _ = a * a + a * b + (a * b + b * b) := by rw [Nat.mul_comm b a]
    _ = a * a + (a * b + a * b) + b * b := by
      rw [← Nat.add_assoc (a * a + a * b) (a * b) (b * b),
          Nat.add_assoc (a * a) (a * b) (a * b)]
    _ = a * a + 2 * a * b + b * b := by rw [← h2ab]

private theorem two_mul_le_sq_add_sq (a y : Nat) : 2 * a * y ≤ a * a + y * y := by
  cases Nat.le_total a y with
  | inl hle =>
    have hy : a + (y - a) = y := Nat.add_sub_of_le hle
    rw [← hy, sq_expand a (y - a)]
    have h2 : 2 * a * (a + (y - a)) = a * a + (a * a + 2 * a * (y - a)) := by
      calc
        2 * a * (a + (y - a)) = 2 * a * a + 2 * a * (y - a) := Nat.mul_add (2 * a) a (y - a)
        _ = (a + a) * a + 2 * a * (y - a) := by rw [Nat.two_mul]
        _ = (a * a + a * a) + 2 * a * (y - a) := by rw [Nat.add_mul]
        _ = a * a + (a * a + 2 * a * (y - a)) := Nat.add_assoc _ _ _
    rw [h2, ← Nat.add_assoc (a * a) (a * a + 2 * a * (y - a)) ((y - a) * (y - a))]
    exact Nat.le_add_right _ ((y - a) * (y - a))
  | inr hge =>
    have ha : y + (a - y) = a := Nat.add_sub_of_le hge
    rw [← ha, sq_expand y (a - y)]
    have h2 : 2 * (y + (a - y)) * y = y * y + (y * y + 2 * y * (a - y)) := by
      calc
        2 * (y + (a - y)) * y = (2 * y + 2 * (a - y)) * y := by rw [Nat.mul_add 2 y (a - y)]
        _ = 2 * y * y + 2 * (a - y) * y := Nat.add_mul (2 * y) (2 * (a - y)) y
        _ = (y + y) * y + 2 * ((a - y) * y) := by rw [Nat.two_mul y, Nat.mul_assoc 2 (a - y) y]
        _ = (y * y + y * y) + 2 * (y * (a - y)) := by rw [Nat.add_mul, Nat.mul_comm (a - y) y]
        _ = y * y + (y * y + 2 * y * (a - y)) := by rw [← Nat.mul_assoc 2 y (a - y), Nat.add_assoc]
    rw [h2]
    have hrhs : y * y + 2 * y * (a - y) + (a - y) * (a - y) + y * y =
        y * y + (y * y + 2 * y * (a - y)) + (a - y) * (a - y) := by
      rw [Nat.add_comm (y * y + 2 * y * (a - y) + (a - y) * (a - y)) (y * y),
          ← Nat.add_assoc (y * y) (y * y + 2 * y * (a - y)) ((a - y) * (a - y))]
    rw [hrhs]
    exact Nat.le_add_right _ ((a - y) * (a - y))

/-- 1. Floor bound: sum(w^2) <= (sum w)^2, certifying VS_2 >= 1 for any positive spectrum. -/
theorem sumSq_le_sq_sum : ∀ ws : List Nat, sumSqList ws ≤ sumList ws * sumList ws
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [sumList, sumSqList]
    rw [sq_expand x (sumList xs)]
    have ih := sumSq_le_sq_sum xs
    have h1 : x * x + sumSqList xs ≤ x * x + sumList xs * sumList xs :=
      Nat.add_le_add_left ih (x * x)
    have h2 : x * x + sumList xs * sumList xs ≤ x * x + 2 * x * sumList xs + sumList xs * sumList xs := by
      rw [Nat.add_assoc (x * x) (2 * x * sumList xs) _]
      exact Nat.add_le_add_left (Nat.le_add_left _ (2 * x * sumList xs)) (x * x)
    exact Nat.le_trans h1 h2
#print axioms sumSq_le_sq_sum

private theorem cross_sum_le : ∀ (a : Nat) (ys : List Nat),
    2 * a * sumList ys ≤ ys.length * (a * a) + sumSqList ys
  | _, [] => by simp [sumList, sumSqList]
  | a, y :: yt => by
    simp only [sumList, sumSqList, List.length_cons]
    rw [Nat.mul_add (2 * a) y (sumList yt), Nat.add_mul yt.length 1 (a * a), Nat.one_mul]
    have hpair := two_mul_le_sq_add_sq a y
    have ih := cross_sum_le a yt
    have hsum := Nat.add_le_add hpair ih
    have hrhs : a * a + y * y + (yt.length * (a * a) + sumSqList yt) =
        yt.length * (a * a) + a * a + (y * y + sumSqList yt) := by
      calc
        a * a + y * y + (yt.length * (a * a) + sumSqList yt)
          = a * a + (y * y + (yt.length * (a * a) + sumSqList yt)) := Nat.add_assoc _ _ _
        _ = a * a + (yt.length * (a * a) + (y * y + sumSqList yt)) := by
          rw [← Nat.add_assoc (y * y) (yt.length * (a * a)) _, Nat.add_comm (y * y) (yt.length * (a * a)), Nat.add_assoc]
        _ = (a * a + yt.length * (a * a)) + (y * y + sumSqList yt) := by rw [← Nat.add_assoc]
        _ = (yt.length * (a * a) + a * a) + (y * y + sumSqList yt) := by rw [Nat.add_comm (a * a) (yt.length * (a * a))]
    rw [← hrhs]
    exact hsum

/-- 2. Cauchy-Schwarz upper bound: (sum w)^2 <= n * sum(w^2), certifying VS_2 <= n. -/
theorem sq_sum_le_len_mul_sumSq : ∀ ws : List Nat, sumList ws * sumList ws ≤ ws.length * sumSqList ws
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [sumList, sumSqList, List.length_cons]
    rw [sq_expand x (sumList xs), Nat.add_mul xs.length 1 _, Nat.one_mul, Nat.mul_add xs.length (x * x) _]
    have ih := sq_sum_le_len_mul_sumSq xs
    have hcr := cross_sum_le x xs
    have hstep1 : x * x + 2 * x * sumList xs + sumList xs * sumList xs ≤
        x * x + (xs.length * (x * x) + sumSqList xs) + xs.length * sumSqList xs :=
      Nat.add_le_add (Nat.add_le_add_left hcr (x * x)) ih
    have hrhs : x * x + (xs.length * (x * x) + sumSqList xs) + xs.length * sumSqList xs =
        xs.length * (x * x) + xs.length * sumSqList xs + (x * x + sumSqList xs) := by
      calc
        x * x + (xs.length * (x * x) + sumSqList xs) + xs.length * sumSqList xs
          = (x * x + xs.length * (x * x)) + sumSqList xs + xs.length * sumSqList xs := by rw [← Nat.add_assoc (x * x) _ _]
        _ = (xs.length * (x * x) + x * x) + (sumSqList xs + xs.length * sumSqList xs) := by
          rw [Nat.add_comm (x * x) (xs.length * (x * x)), Nat.add_assoc]
        _ = xs.length * (x * x) + (x * x + (xs.length * sumSqList xs + sumSqList xs)) := by
          rw [Nat.add_comm (sumSqList xs) _, Nat.add_assoc]
        _ = xs.length * (x * x) + ((xs.length * sumSqList xs) + (x * x + sumSqList xs)) := by
          rw [← Nat.add_assoc (x * x) (xs.length * sumSqList xs) _, Nat.add_comm (x * x) (xs.length * sumSqList xs), Nat.add_assoc]
        _ = xs.length * (x * x) + xs.length * sumSqList xs + (x * x + sumSqList xs) := by rw [← Nat.add_assoc]
    rw [← hrhs]
    exact hstep1
#print axioms sq_sum_le_len_mul_sumSq

private theorem sumList_replicate_zero : ∀ n : Nat, sumList (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, sumList, sumList_replicate_zero n]

private theorem sumSqList_replicate_zero : ∀ n : Nat, sumSqList (List.replicate n 0) = 0
  | 0 => rfl
  | n + 1 => by simp [List.replicate_succ, sumSqList, sumSqList_replicate_zero n]

/-- 3. Rank-1 anisotropic cone collapse: single nonzero eigenvalue forces (sum w)^2 = sum(w^2) (VS_2 = 1). -/
theorem rank1_cone_collapse (c : Nat) (k : Nat) :
    let ws := c :: List.replicate k 0
    sumList ws * sumList ws = sumSqList ws := by
  simp [sumList, sumSqList, sumList_replicate_zero, sumSqList_replicate_zero]
#print axioms rank1_cone_collapse

private theorem sumList_replicate : ∀ (n c : Nat), sumList (List.replicate n c) = n * c
  | 0, _ => by simp [sumList]
  | n + 1, c => by
    simp only [List.replicate_succ, sumList, sumList_replicate n c, Nat.succ_mul, Nat.add_comm]

private theorem sumSqList_replicate : ∀ (n c : Nat), sumSqList (List.replicate n c) = n * (c * c)
  | 0, _ => by simp [sumSqList]
  | n + 1, c => by
    simp only [List.replicate_succ, sumSqList, sumSqList_replicate n c, Nat.succ_mul, Nat.add_comm]

/-- 4. Orthogonal residual recovery: k equal modes yield (sum w)^2 = k * sum(w^2) (VS_2 = k). -/
theorem orthogonal_modes_vs2 (k c : Nat) :
    let ws := List.replicate k c
    sumList ws * sumList ws = k * sumSqList ws := by
  simp only [sumList_replicate, sumSqList_replicate]
  calc
    (k * c) * (k * c) = k * (c * (k * c)) := Nat.mul_assoc k c (k * c)
    _ = k * (k * (c * c)) := by
      rw [← Nat.mul_assoc c k c, Nat.mul_comm c k, Nat.mul_assoc k c c]
#print axioms orthogonal_modes_vs2

/-- 5. Legacy gate threshold relation: k >= 3 equal modes satisfy 3 * sum(w^2) <= (sum w)^2. -/
theorem gate_threshold_ge3 (k c : Nat) (hk : 3 ≤ k) :
    let ws := List.replicate k c
    3 * sumSqList ws ≤ sumList ws * sumList ws := by
  have heq := orthogonal_modes_vs2 k c
  simp only at heq ⊢
  rw [heq]
  exact Nat.mul_le_mul_right _ hk
#print axioms gate_threshold_ge3

/-- 6. Non-vacuity positivity witness: k >= 1 and c > 0 force strictly positive Frobenius norm sum(w^2) > 0. -/
theorem strict_pos_sumSq_of_pos_mode (k c : Nat) (hk : 1 ≤ k) (hc : 0 < c) :
    0 < sumSqList (List.replicate k c) := by
  rw [sumSqList_replicate]
  exact Nat.mul_pos hk (Nat.mul_pos hc hc)
#print axioms strict_pos_sumSq_of_pos_mode

/-- 7. Non-vacuous gate certificate: requires strictly positive eigenvalue c > 0 so identical/dead-code pools cannot pass. -/
theorem nonvacuous_gate_threshold_ge3 (k c : Nat) (hk : 3 ≤ k) (hc : 0 < c) :
    let ws := List.replicate k c
    0 < sumSqList ws ∧ 3 * sumSqList ws ≤ sumList ws * sumList ws :=
  ⟨strict_pos_sumSq_of_pos_mode k c (Nat.le_trans (by decide : 1 ≤ 3) hk) hc,
   gate_threshold_ge3 k c hk⟩
#print axioms nonvacuous_gate_threshold_ge3

/-- 8. Zero-spectrum rejection: identical-clone or dead-code-pruned zero residuals fail the non-vacuity guard. -/
theorem zero_spectrum_fails_nonvacuous_gate (k : Nat) :
    ¬ (0 < sumSqList (List.replicate k 0)) := by
  rw [sumSqList_replicate_zero]
  exact Nat.lt_irrefl 0
#print axioms zero_spectrum_fails_nonvacuous_gate

private theorem sumList_append_zero : ∀ ws : List Nat, sumList (ws ++ [0]) = sumList ws
  | [] => rfl
  | x :: xs => by simp [sumList, sumList_append_zero xs]

private theorem sumSqList_append_zero : ∀ ws : List Nat, sumSqList (ws ++ [0]) = sumSqList ws
  | [] => rfl
  | x :: xs => by simp [sumSqList, sumSqList_append_zero xs]

/-- 9. Centered simplex rank bound: pool-mean centering forces one zero eigenvalue (ws ++ [0]),
    capping VS_2 at (n - 1) = ws.length rather than n = (ws ++ [0]).length. -/
theorem centered_simplex_vs2_upper_bound (ws : List Nat) :
    let centeredWs := ws ++ [0]
    sumList centeredWs * sumList centeredWs ≤ ws.length * sumSqList centeredWs := by
  dsimp only
  rw [sumList_append_zero, sumSqList_append_zero]
  exact sq_sum_le_len_mul_sumSq ws
#print axioms centered_simplex_vs2_upper_bound

/-- 10. Strict impossibility for n = 3 centered pools: any 3-candidate centered spectrum [w1, w2, 0]
    with positive variance w1^2 + w2^2 > 0 satisfies (sum w)^2 <= 2 * sum(w^2) < 3 * sum(w^2). -/
theorem centered_three_pool_cannot_reach_gate3 (w1 w2 : Nat) (hw : 0 < w1 * w1 + w2 * w2) :
    let centered3 := [w1, w2, 0]
    sumList centered3 * sumList centered3 < 3 * sumSqList centered3 := by
  dsimp only
  have hle2 : sumList [w1, w2] * sumList [w1, w2] ≤ 2 * sumSqList [w1, w2] :=
    sq_sum_le_len_mul_sumSq [w1, w2]
  have hsum : sumList [w1, w2, 0] = sumList [w1, w2] := by simp [sumList]
  have hsq : sumSqList [w1, w2, 0] = sumSqList [w1, w2] := by simp [sumSqList]
  have hpos : 0 < sumSqList [w1, w2] := by
    simp [sumSqList]
    exact hw
  rw [hsum, hsq]
  have hlt : 2 * sumSqList [w1, w2] < 3 * sumSqList [w1, w2] := by
    have h23 : 2 * sumSqList [w1, w2] + 0 < 2 * sumSqList [w1, w2] + sumSqList [w1, w2] :=
      Nat.add_lt_add_left hpos (2 * sumSqList [w1, w2])
    have h3 : 2 * sumSqList [w1, w2] + sumSqList [w1, w2] = 3 * sumSqList [w1, w2] := by
      calc
        2 * sumSqList [w1, w2] + sumSqList [w1, w2]
          = 2 * sumSqList [w1, w2] + 1 * sumSqList [w1, w2] := by rw [Nat.one_mul]
        _ = (2 + 1) * sumSqList [w1, w2] := by rw [← Nat.add_mul]
        _ = 3 * sumSqList [w1, w2] := rfl
    rw [Nat.add_zero, h3] at h23
    exact h23
  exact Nat.lt_of_le_of_lt hle2 hlt
#print axioms centered_three_pool_cannot_reach_gate3

/-- 11. Tight n = 4 centered sufficiency: 4 orthogonal candidates yield centered spectrum [c, c, c, 0]
    which achieves exact VS_2 = 3 with strictly positive variance when c > 0. -/
theorem centered_four_orth_reaches_gate3 (c : Nat) (hc : 0 < c) :
    let centered4 := [c, c, c, 0]
    0 < sumSqList centered4 ∧ 3 * sumSqList centered4 = sumList centered4 * sumList centered4 := by
  dsimp only
  have hrep : [c, c, c, 0] = List.replicate 3 c ++ [0] := rfl
  rw [hrep, sumList_append_zero, sumSqList_append_zero]
  exact ⟨strict_pos_sumSq_of_pos_mode 3 c (by decide) hc,
         (orthogonal_modes_vs2 3 c).symm⟩
#print axioms centered_four_orth_reaches_gate3

end CenteredResidualVS2
