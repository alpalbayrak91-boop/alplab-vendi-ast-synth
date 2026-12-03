/-!
SPDX-License-Identifier: MIT
# Vendi-2 / Cauchy-Schwarz Diversity Bounds (Pure Lean 4 / Init)

## What This File Proves (Universal Algebraic & Inductive Theorems)
1. Cauchy-Schwarz Inequality (Integer Form, Universal for all `xs : List Int`):
   `(listSum xs)^2 <= (xs.length : Int) * listSumSq xs`
   Proved by structural induction on `xs` via the exact algebraic identity
   `sumDiffSq a xs = xs.length * a^2 - 2 * a * listSum xs + listSumSq xs >= 0`.
2. Non-Negativity Lower Bound (Integer Form, Universal for all non-negative `xs : List Int`):
   If `forall x in xs, 0 <= x`, then `listSumSq xs <= (listSum xs)^2`.
3. General Vendi-2 Diversity Bounds (`n != 0`, non-negative weights with positive mass):
   In exact rational form (`VS_2(xs) = (listSum xs)^2 / listSumSq xs : PosRat`):
   `1 <= VS_2(xs) <= n` universally for all `n = xs.length >= 1`.
4. Identical-Feature / Rank-1 Spectrum Exactness (`VS_2 = 1`) for all `n >= 1`, `c > 0`.
5. Uniform / Orthogonal Spectrum Exactness (`VS_2 = n`) for all `n >= 1`, `c > 0`.

## What This File Does NOT Prove
- Does NOT formalize the spectral theorem for real symmetric PSD matrices.
- Does NOT formalize Vendi Scores of order `q != 2` (such as `q = 1` Shannon entropy).
- Does NOT rely on finite `decide` enumeration; all bounds are universal over `Int` and `PosRat`.
-/

namespace Vendi2CS

def listSum : List Int -> Int
  | [] => 0
  | x :: xs => x + listSum xs

def listSumSq : List Int -> Int
  | [] => 0
  | x :: xs => x * x + listSumSq xs

def sumDiffSq (a : Int) : List Int -> Int
  | [] => 0
  | x :: xs => (a - x) * (a - x) + sumDiffSq a xs

theorem int_sq_nonneg (z : Int) : 0 <= z * z := by
  by_cases h : 0 <= z
  · exact Int.mul_nonneg h h
  · have hneg : 0 <= -z := by omega
    have hmul : 0 <= (-z) * (-z) := Int.mul_nonneg hneg hneg
    have heq : (-z) * (-z) = z * z := by
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
    omega

theorem sumDiffSq_nonneg (a : Int) : ∀ xs : List Int, 0 <= sumDiffSq a xs
  | [] => by simp [sumDiffSq]
  | x :: xs => by
    simp only [sumDiffSq]
    have h1 : 0 <= (a - x) * (a - x) := int_sq_nonneg (a - x)
    have h2 : 0 <= sumDiffSq a xs := sumDiffSq_nonneg a xs
    omega

theorem sumDiffSq_eq (a : Int) : ∀ xs : List Int,
    sumDiffSq a xs = (xs.length : Int) * (a * a) - 2 * a * listSum xs + listSumSq xs
  | [] => by simp [sumDiffSq, listSum, listSumSq]
  | x :: xs => by
    have ih := sumDiffSq_eq a xs
    have hlen : ((x :: xs).length : Int) = (xs.length : Int) + 1 := by
      simp [List.length_cons]
    simp only [sumDiffSq, listSum, listSumSq]
    rw [hlen]
    have hsq : (a - x) * (a - x) = a * a - 2 * a * x + x * x := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have hcomm : x * a = a * x := Int.mul_comm x a
      have h2 : 2 * a * x = a * x + a * x := by
        rw [show (2 : Int) * a = a + a by omega, Int.add_mul]
      omega
    have hmul1 : ((xs.length : Int) + 1) * (a * a) =
        (xs.length : Int) * (a * a) + a * a := by
      rw [Int.add_mul, Int.one_mul]
    have hmul2 : 2 * a * (x + listSum xs) = 2 * a * x + 2 * a * listSum xs := by
      rw [Int.mul_add]
    omega

/-- Universal Cauchy-Schwarz inequality in integer form: `(sum x_i)^2 <= n * sum(x_i^2)`. -/
theorem cauchy_schwarz_int : ∀ xs : List Int,
    listSum xs * listSum xs <= (xs.length : Int) * listSumSq xs
  | [] => by simp [listSum, listSumSq]
  | a :: xs => by
    have ih := cauchy_schwarz_int xs
    have hdiff_nn := sumDiffSq_nonneg a xs
    have hdiff_eq := sumDiffSq_eq a xs
    have hlen : ((a :: xs).length : Int) = (xs.length : Int) + 1 := by
      simp [List.length_cons]
    simp only [listSum, listSumSq]
    rw [hlen]
    have h1 : (a + listSum xs) * (a + listSum xs) =
        a * a + 2 * a * listSum xs + listSum xs * listSum xs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hcomm : listSum xs * a = a * listSum xs := Int.mul_comm _ _
      have h2 : 2 * a * listSum xs = a * listSum xs + a * listSum xs := by
        rw [show (2 : Int) * a = a + a by omega, Int.add_mul]
      omega
    have h2 : ((xs.length : Int) + 1) * (a * a + listSumSq xs) =
        (xs.length : Int) * (a * a) + (xs.length : Int) * listSumSq xs + a * a + listSumSq xs := by
      rw [Int.add_mul, Int.mul_add, Int.one_mul]
      omega
    omega

theorem listSum_nonneg : ∀ xs : List Int, (∀ x ∈ xs, 0 <= x) -> 0 <= listSum xs
  | [], _ => by simp [listSum]
  | a :: xs, h => by
    simp only [listSum]
    have ha : 0 <= a := h a (List.mem_cons_self ..)
    have hxs : 0 <= listSum xs := listSum_nonneg xs (fun x hx => h x (List.mem_cons_of_mem a hx))
    omega

/-- Universal lower bound for non-negative weights: `sum(x_i^2) <= (sum x_i)^2`. -/
theorem sumSq_le_sq_sum_nonneg : ∀ xs : List Int, (∀ x ∈ xs, 0 <= x) ->
    listSumSq xs <= listSum xs * listSum xs
  | [], _ => by simp [listSum, listSumSq]
  | a :: xs, h => by
    have ha : 0 <= a := h a (List.mem_cons_self ..)
    have hxs_mem : ∀ x ∈ xs, 0 <= x := fun x hx => h x (List.mem_cons_of_mem a hx)
    have hsum_nn : 0 <= listSum xs := listSum_nonneg xs hxs_mem
    have ih : listSumSq xs <= listSum xs * listSum xs := sumSq_le_sq_sum_nonneg xs hxs_mem
    have hcross : 0 <= a * listSum xs := Int.mul_nonneg ha hsum_nn
    simp only [listSum, listSumSq]
    have hexp : (a + listSum xs) * (a + listSum xs) =
        a * a + 2 * (a * listSum xs) + listSum xs * listSum xs := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add]
      have hcomm : listSum xs * a = a * listSum xs := Int.mul_comm _ _
      omega
    omega

theorem listSumSq_nonneg : ∀ xs : List Int, 0 <= listSumSq xs
  | [] => by simp [listSumSq]
  | a :: xs => by
    simp only [listSumSq]
    have h1 := int_sq_nonneg a
    have h2 := listSumSq_nonneg xs
    omega

theorem listSumSq_pos_of_pos_mem : ∀ xs : List Int, (∃ x ∈ xs, 0 < x) -> 0 < listSumSq xs
  | [], ⟨_, hx, _⟩ => nomatch hx
  | a :: xs, ⟨x, hx, hxpos⟩ => by
    simp only [listSumSq]
    cases List.mem_cons.mp hx with
    | inl heq =>
      subst heq
      have h1 : 0 < x * x := Int.mul_pos hxpos hxpos
      have h2 : 0 <= listSumSq xs := listSumSq_nonneg xs
      omega
    | inr hmem =>
      have h1 : 0 <= a * a := int_sq_nonneg a
      have h2 : 0 < listSumSq xs := listSumSq_pos_of_pos_mem xs ⟨x, hmem, hxpos⟩
      omega

/-- Exact rational number `num / den` with strictly positive denominator `den > 0`. -/
structure PosRat where
  num : Int
  den : Int
  den_pos : 0 < den

namespace PosRat

def ofInt (k : Int) : PosRat := ⟨k, 1, by omega⟩

def le (a b : PosRat) : Prop := a.num * b.den <= b.num * a.den

def eqv (a b : PosRat) : Prop := a.num * b.den = b.num * a.den

end PosRat

/-- Order-2 Vendi Score in exact rational form: `VS_2(xs) = (sum x_i)^2 / sum(x_i^2)`. -/
def vendi2 (xs : List Int) (hpos : 0 < listSumSq xs) : PosRat :=
  ⟨listSum xs * listSum xs, listSumSq xs, hpos⟩

/--
General Vendi-2 diversity theorem (`n != 0`): for any list `xs` of non-negative integer
weights with at least one positive weight, `xs.length != 0` and `1 <= VS_2(xs) <= n`.
-/
theorem vendi2_bounds_general (xs : List Int)
    (hnn : ∀ x ∈ xs, 0 <= x)
    (hpos_mem : ∃ x ∈ xs, 0 < x) :
    xs.length ≠ 0 ∧
    PosRat.le (PosRat.ofInt 1) (vendi2 xs (listSumSq_pos_of_pos_mem xs hpos_mem)) ∧
    PosRat.le (vendi2 xs (listSumSq_pos_of_pos_mem xs hpos_mem)) (PosRat.ofInt xs.length) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hlen
    rcases hpos_mem with ⟨x, hx, _⟩
    have hnil : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hnil
    exact nomatch hx
  · simp only [PosRat.le, PosRat.ofInt, vendi2, Int.one_mul, Int.mul_one]
    exact sumSq_le_sq_sum_nonneg xs hnn
  · simp only [PosRat.le, PosRat.ofInt, vendi2, Int.mul_one]
    exact cauchy_schwarz_int xs

/-- Rank-1 spectrum for `n` identical items: `[c, 0, ..., 0]` of length `n` (for `n >= 1`). -/
def rank1Spectrum (n : Nat) (c : Int) : List Int :=
  c :: List.replicate (n - 1) 0

theorem listSum_replicate_zero : ∀ k : Nat, listSum (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, listSum, listSum_replicate_zero k]

theorem listSumSq_replicate_zero : ∀ k : Nat, listSumSq (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, listSumSq, listSumSq_replicate_zero k]

theorem rank1Spectrum_length (n : Nat) (hn : 1 <= n) (c : Int) :
    (rank1Spectrum n c).length = n := by
  simp [rank1Spectrum, List.length_replicate]
  omega

theorem rank1Spectrum_sumSq_pos (n : Nat) (c : Int) (hc : 0 < c) :
    0 < listSumSq (rank1Spectrum n c) := by
  simp [rank1Spectrum, listSumSq, listSumSq_replicate_zero]
  exact Int.mul_pos hc hc

/-- Identical-feature exactness: for all `n >= 1` and `c > 0`, `VS_2(rank1Spectrum n c) = 1`. -/
theorem vendi2_identical_eq_one (n : Nat) (hn : 1 <= n) (c : Int) (hc : 0 < c) :
    (rank1Spectrum n c).length = n ∧
    PosRat.eqv (vendi2 (rank1Spectrum n c) (rank1Spectrum_sumSq_pos n c hc)) (PosRat.ofInt 1) := by
  refine ⟨rank1Spectrum_length n hn c, ?_⟩
  simp [PosRat.eqv, PosRat.ofInt, vendi2, rank1Spectrum, listSum, listSumSq,
        listSum_replicate_zero, listSumSq_replicate_zero]

/-- Uniform spectrum for `n` orthogonal items: `[c, c, ..., c]` of length `n`. -/
def uniformSpectrum (n : Nat) (c : Int) : List Int :=
  List.replicate n c

theorem listSum_replicate (c : Int) : ∀ n : Nat, listSum (List.replicate n c) = (n : Int) * c
  | 0 => by simp [listSum]
  | n + 1 => by
    simp only [List.replicate_succ, listSum, listSum_replicate c n]
    have h : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]
    omega

theorem listSumSq_replicate (c : Int) : ∀ n : Nat,
    listSumSq (List.replicate n c) = (n : Int) * (c * c)
  | 0 => by simp [listSumSq]
  | n + 1 => by
    simp only [List.replicate_succ, listSumSq, listSumSq_replicate c n]
    have h : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
    rw [h, Int.add_mul, Int.one_mul]
    omega

theorem uniformSpectrum_sumSq_pos (n : Nat) (hn : 1 <= n) (c : Int) (hc : 0 < c) :
    0 < listSumSq (uniformSpectrum n c) := by
  simp only [uniformSpectrum, listSumSq_replicate]
  have hn' : (0 : Int) < (n : Int) := by omega
  exact Int.mul_pos hn' (Int.mul_pos hc hc)

/-- Uniform/orthogonal exactness: for all `n >= 1` and `c > 0`, `VS_2(uniformSpectrum n c) = n`. -/
theorem vendi2_uniform_eq_n (n : Nat) (hn : 1 <= n) (c : Int) (hc : 0 < c) :
    (uniformSpectrum n c).length = n ∧
    PosRat.eqv (vendi2 (uniformSpectrum n c) (uniformSpectrum_sumSq_pos n hn c hc)) (PosRat.ofInt n) := by
  refine ⟨List.length_replicate, ?_⟩
  simp only [PosRat.eqv, PosRat.ofInt, vendi2, uniformSpectrum, listSum_replicate, listSumSq_replicate,
             Int.mul_one]
  rw [Int.mul_assoc, Int.mul_left_comm c (n : Int) c, ← Int.mul_assoc]

end Vendi2CS

#print axioms Vendi2CS.cauchy_schwarz_int
#print axioms Vendi2CS.sumSq_le_sq_sum_nonneg
#print axioms Vendi2CS.vendi2_bounds_general
#print axioms Vendi2CS.vendi2_identical_eq_one
#print axioms Vendi2CS.vendi2_uniform_eq_n
