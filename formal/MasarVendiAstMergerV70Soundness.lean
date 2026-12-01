-- SPDX-License-Identifier: MIT
import Init

/-!
MASAR-Vendi Margin-Aware Spectral AST-Operator Merger (v70) Formal Soundness
Pure Init Lean 4.36.0 (`--trust=0 -DwarningAsError=true`), zero sorry, zero decide.
Grounded in MASAR (https://arxiv.org/abs/2611.37767v1) and Vendi Score (https://arxiv.org/abs/2210.02410).
-/

namespace MasarVendiAstMergerV70

def alphaMinBps : Nat := 2000
def alphaMaxBps : Nat := 10000
def marginScale : Nat := 10000

def clampMargin (m : Nat) : Nat :=
  if m <= marginScale then m else marginScale

def adaptiveAlphaBps (m : Nat) : Nat :=
  alphaMinBps + ((alphaMaxBps - alphaMinBps) * clampMargin m) / marginScale

def marginBps (s1 s2 : Nat) : Nat :=
  if s2 <= s1 then
    if s1 - s2 <= marginScale then s1 - s2 else marginScale
  else 0

def pureAstGate (a b c d e : Int) : Int :=
  if a < 0 || a > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100 then
    -34000
  else if a < 60 || b < 60 || c < 60 || d < 60 || e < 60 then
    -30000
  else
    100 * (a + b + c + d + e) + 2 * (a * b + b * c + c * d + d * e + e * a) - 59000

private theorem mul_bounds_60_100 {x y : Int}
    (hx0 : 60 <= x) (hx1 : x <= 100) (hy0 : 60 <= y) (hy1 : y <= 100) :
    3600 <= x * y ∧ x * y <= 10000 := by
  constructor
  · have h1 : (60 : Int) * 60 <= 60 * y := Int.mul_le_mul_of_nonneg_left hy0 (by omega)
    have h2 : 60 * y <= x * y := Int.mul_le_mul_of_nonneg_right hx0 (by omega)
    omega
  · have h1 : x * y <= 100 * y := Int.mul_le_mul_of_nonneg_right hx1 (by omega)
    have h2 : (100 : Int) * y <= 100 * 100 := Int.mul_le_mul_of_nonneg_left hy1 (by omega)
    omega

theorem t01_alpha_lower_bound (m : Nat) :
    alphaMinBps <= adaptiveAlphaBps m := by
  unfold adaptiveAlphaBps
  exact Nat.le_add_right _ _

theorem t02_alpha_upper_bound (m : Nat) :
    adaptiveAlphaBps m <= alphaMaxBps := by
  unfold adaptiveAlphaBps clampMargin alphaMinBps alphaMaxBps marginScale
  split <;> omega

theorem t03_alpha_monotone (m1 m2 : Nat) (h : m1 <= m2) :
    adaptiveAlphaBps m1 <= adaptiveAlphaBps m2 := by
  unfold adaptiveAlphaBps clampMargin alphaMinBps alphaMaxBps marginScale
  split <;> split <;> omega

theorem t04_alpha_endpoints :
    adaptiveAlphaBps 0 = 2000 ∧ adaptiveAlphaBps 10000 = 10000 := by
  unfold adaptiveAlphaBps clampMargin alphaMinBps alphaMaxBps marginScale
  simp

theorem t05_confident_preserves_more_spectrum (mLow mHigh : Nat)
    (hGap : mLow + 2 <= mHigh) (hCap : mHigh <= 10000) :
    adaptiveAlphaBps mLow < adaptiveAlphaBps mHigh := by
  unfold adaptiveAlphaBps clampMargin alphaMinBps alphaMaxBps marginScale
  have h1 : mLow <= 10000 := by omega
  simp [h1, hCap]
  omega

theorem t06_margin_bounded (s1 s2 : Nat) :
    marginBps s1 s2 <= marginScale := by
  unfold marginBps marginScale
  split
  · split <;> omega
  · omega

theorem t07_margin_monotone_in_top_score (s1 s1' s2 : Nat) (h : s1 <= s1') :
    marginBps s1 s2 <= marginBps s1' s2 := by
  unfold marginBps marginScale
  by_cases h1 : s2 <= s1
  · have h2 : s2 <= s1' := by omega
    simp [h1, h2]
    split <;> split <;> omega
  · simp [h1]

theorem t08_gate_out_of_domain_fail_closed (a b c d e : Int)
    (h : a < 0 ∨ a > 100) :
    pureAstGate a b c d e = -34000 := by
  unfold pureAstGate
  rcases h with hlt | hgt
  · have h1 : (a < 0) = true := by simp [hlt]
    simp [h1]
  · have h2 : (a > 100) = true := by simp [hgt]
    simp [h2]

theorem t09_gate_below_floor_fail_closed (a b c d e : Int)
    (ha0 : 0 <= a) (ha1 : a < 60)
    (hb0 : 0 <= b) (hb1 : b <= 100)
    (hc0 : 0 <= c) (hc1 : c <= 100)
    (hd0 : 0 <= d) (hd1 : d <= 100)
    (he0 : 0 <= e) (he1 : e <= 100) :
    pureAstGate a b c d e = -30000 := by
  unfold pureAstGate
  have hdom : (a < 0 || a > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by
    simp; omega
  have hfl : (a < 60 || b < 60 || c < 60 || d < 60 || e < 60) = true := by
    simp; omega
  simp [hdom, hfl]

theorem t10_gate_valid_range (a b c d e : Int)
    (ha0 : 60 <= a) (ha1 : a <= 100)
    (hb0 : 60 <= b) (hb1 : b <= 100)
    (hc0 : 60 <= c) (hc1 : c <= 100)
    (hd0 : 60 <= d) (hd1 : d <= 100)
    (he0 : 60 <= e) (he1 : e <= 100) :
    7000 <= pureAstGate a b c d e ∧ pureAstGate a b c d e <= 91000 := by
  unfold pureAstGate
  have hdom : (a < 0 || a > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by
    simp; omega
  have hfl : (a < 60 || b < 60 || c < 60 || d < 60 || e < 60) = false := by
    simp; omega
  simp [hdom, hfl]
  have hab := mul_bounds_60_100 ha0 ha1 hb0 hb1
  have hbc := mul_bounds_60_100 hb0 hb1 hc0 hc1
  have hcd := mul_bounds_60_100 hc0 hc1 hd0 hd1
  have hde := mul_bounds_60_100 hd0 hd1 he0 he1
  have hea := mul_bounds_60_100 he0 he1 ha0 ha1
  omega

theorem t11_gate_c5_cyclic_symmetry (a b c d e : Int)
    (ha0 : 60 <= a) (ha1 : a <= 100)
    (hb0 : 60 <= b) (hb1 : b <= 100)
    (hc0 : 60 <= c) (hc1 : c <= 100)
    (hd0 : 60 <= d) (hd1 : d <= 100)
    (he0 : 60 <= e) (he1 : e <= 100) :
    pureAstGate a b c d e = pureAstGate b c d e a := by
  unfold pureAstGate
  have hdom1 : (a < 0 || a > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by
    simp; omega
  have hfl1 : (a < 60 || b < 60 || c < 60 || d < 60 || e < 60) = false := by
    simp; omega
  have hdom2 : (b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100 || a < 0 || a > 100) = false := by
    simp; omega
  have hfl2 : (b < 60 || c < 60 || d < 60 || e < 60 || a < 60) = false := by
    simp; omega
  simp [hdom1, hfl1, hdom2, hfl2]
  omega

theorem t12_gate_adjacent_supermodular_hessian (a b c d e : Int)
    (ha0 : 60 <= a) (ha1 : a <= 99)
    (hb0 : 60 <= b) (hb1 : b <= 99)
    (hc0 : 60 <= c) (hc1 : c <= 100)
    (hd0 : 60 <= d) (hd1 : d <= 100)
    (he0 : 60 <= e) (he1 : e <= 100) :
    pureAstGate (a + 1) (b + 1) c d e
      - pureAstGate (a + 1) b c d e
      - pureAstGate a (b + 1) c d e
      + pureAstGate a b c d e = 2 := by
  unfold pureAstGate
  have hd1 : (a + 1 < 0 || a + 1 > 100 || b + 1 < 0 || b + 1 > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by simp; omega
  have hf1 : (a + 1 < 60 || b + 1 < 60 || c < 60 || d < 60 || e < 60) = false := by simp; omega
  have hd2 : (a + 1 < 0 || a + 1 > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by simp; omega
  have hf2 : (a + 1 < 60 || b < 60 || c < 60 || d < 60 || e < 60) = false := by simp; omega
  have hd3 : (a < 0 || a > 100 || b + 1 < 0 || b + 1 > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by simp; omega
  have hf3 : (a < 60 || b + 1 < 60 || c < 60 || d < 60 || e < 60) = false := by simp; omega
  have hd4 : (a < 0 || a > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by simp; omega
  have hf4 : (a < 60 || b < 60 || c < 60 || d < 60 || e < 60) = false := by simp; omega
  simp [hd1, hf1, hd2, hf2, hd3, hf3, hd4, hf4]
  have h1 : (a + 1) * (b + 1) = a * b + a + b + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.one_mul, Int.mul_one]; omega
  have h2 : (a + 1) * b = a * b + b := by rw [Int.add_mul, Int.one_mul]
  have h3 : a * (b + 1) = a * b + a := by rw [Int.mul_add, Int.mul_one]
  have hbc : (b + 1) * c = b * c + c := by rw [Int.add_mul, Int.one_mul]
  have hea : e * (a + 1) = e * a + e := by rw [Int.mul_add, Int.mul_one]
  omega

theorem t13_gate_nonadjacent_hessian_zero (a b c d e : Int)
    (ha0 : 60 <= a) (ha1 : a <= 99)
    (hb0 : 60 <= b) (hb1 : b <= 100)
    (hc0 : 60 <= c) (hc1 : c <= 99)
    (hd0 : 60 <= d) (hd1 : d <= 100)
    (he0 : 60 <= e) (he1 : e <= 100) :
    pureAstGate (a + 1) b (c + 1) d e
      - pureAstGate (a + 1) b c d e
      - pureAstGate a b (c + 1) d e
      + pureAstGate a b c d e = 0 := by
  unfold pureAstGate
  have hd1 : (a + 1 < 0 || a + 1 > 100 || b < 0 || b > 100 || c + 1 < 0 || c + 1 > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by simp; omega
  have hf1 : (a + 1 < 60 || b < 60 || c + 1 < 60 || d < 60 || e < 60) = false := by simp; omega
  have hd2 : (a + 1 < 0 || a + 1 > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by simp; omega
  have hf2 : (a + 1 < 60 || b < 60 || c < 60 || d < 60 || e < 60) = false := by simp; omega
  have hd3 : (a < 0 || a > 100 || b < 0 || b > 100 || c + 1 < 0 || c + 1 > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by simp; omega
  have hf3 : (a < 60 || b < 60 || c + 1 < 60 || d < 60 || e < 60) = false := by simp; omega
  have hd4 : (a < 0 || a > 100 || b < 0 || b > 100 || c < 0 || c > 100 || d < 0 || d > 100 || e < 0 || e > 100) = false := by simp; omega
  have hf4 : (a < 60 || b < 60 || c < 60 || d < 60 || e < 60) = false := by simp; omega
  simp [hd1, hf1, hd2, hf2, hd3, hf3, hd4, hf4]
  have h1 : (a + 1) * b = a * b + b := by rw [Int.add_mul, Int.one_mul]
  have h2 : b * (c + 1) = b * c + b := by rw [Int.mul_add, Int.mul_one]
  have h3 : (c + 1) * d = c * d + d := by rw [Int.add_mul, Int.one_mul]
  have h4 : e * (a + 1) = e * a + e := by rw [Int.mul_add, Int.mul_one]
  omega

#print axioms t01_alpha_lower_bound
#print axioms t02_alpha_upper_bound
#print axioms t03_alpha_monotone
#print axioms t04_alpha_endpoints
#print axioms t05_confident_preserves_more_spectrum
#print axioms t06_margin_bounded
#print axioms t07_margin_monotone_in_top_score
#print axioms t08_gate_out_of_domain_fail_closed
#print axioms t09_gate_below_floor_fail_closed
#print axioms t10_gate_valid_range
#print axioms t11_gate_c5_cyclic_symmetry
#print axioms t12_gate_adjacent_supermodular_hessian
#print axioms t13_gate_nonadjacent_hessian_zero

end MasarVendiAstMergerV70
