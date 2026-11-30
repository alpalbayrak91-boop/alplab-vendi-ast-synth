/-!
  MobiusMarginalDeltaSpliceSoundness.lean
  KONU-4-ONCU-ARGE-VITRIN / FLEX-202611291406-42374E
  Pure-Init Lean 4.36.0 formalization of 3D Boolean-Lattice Mobius
  Inclusion-Exclusion Marginal Delta Splice (Op_MobiusMarginalDeltaSplice)
  and E-Graph Equality Saturation Rewrite Soundness (16/16 theorems).
  Zero external imports, zero sorry, zero chr(36).
-/

namespace AlpLab.MobiusSplice

def clamp0 (z : Int) : Int :=
  if z >= 0 then z else 0

def delta1 (f000 f100 : Int) : Int := f100 - f000
def delta2 (f000 f010 : Int) : Int := f010 - f000
def delta3 (f000 f001 : Int) : Int := f001 - f000

def delta12 (f000 f100 f010 f110 : Int) : Int :=
  f110 - f100 - f010 + f000

def delta13 (f000 f100 f001 f101 : Int) : Int :=
  f101 - f100 - f001 + f000

def delta23 (f000 f010 f001 f011 : Int) : Int :=
  f011 - f010 - f001 + f000

def delta123 (f000 f100 f010 f001 f110 f101 f011 f111 : Int) : Int :=
  f111 - f110 - f101 - f011 + f100 + f010 + f001 - f000

def mobiusSplice3D (b f000 f100 f010 f001 f110 f101 f011 f111 : Int) : Int :=
  b
  + clamp0 (delta1 f000 f100)
  + clamp0 (delta2 f000 f010)
  + clamp0 (delta3 f000 f001)
  + clamp0 (delta12 f000 f100 f010 f110)
  + clamp0 (delta13 f000 f100 f001 f101)
  + clamp0 (delta23 f000 f010 f001 f011)
  + clamp0 (delta123 f000 f100 f010 f001 f110 f101 f011 f111)

/-- Theorem 1: Exact 3D Boolean-Lattice Mobius Completeness Identity. -/
theorem mobius_completeness_3d
    (f000 f100 f010 f001 f110 f101 f011 f111 : Int) :
    f000
    + delta1 f000 f100
    + delta2 f000 f010
    + delta3 f000 f001
    + delta12 f000 f100 f010 f110
    + delta13 f000 f100 f001 f101
    + delta23 f000 f010 f001 f011
    + delta123 f000 f100 f010 f001 f110 f101 f011 f111
    = f111 := by
  unfold delta1 delta2 delta3 delta12 delta13 delta23 delta123
  omega

/-- Theorem 2: Anchor Vanishing of all 7 Mobius marginals when x = a. -/
theorem mobius_anchor_vanishing_all (f0 : Int) :
    delta1 f0 f0 = 0 /\
    delta2 f0 f0 = 0 /\
    delta3 f0 f0 = 0 /\
    delta12 f0 f0 f0 f0 = 0 /\
    delta13 f0 f0 f0 f0 = 0 /\
    delta23 f0 f0 f0 f0 = 0 /\
    delta123 f0 f0 f0 f0 f0 f0 f0 f0 = 0 := by
  unfold delta1 delta2 delta3 delta12 delta13 delta23 delta123
  omega

/-- Theorem 3: Anchor-Exactness of Op_MobiusMarginalDeltaSplice. -/
theorem mobius_splice_anchor_exact (b f0 : Int) :
    mobiusSplice3D b f0 f0 f0 f0 f0 f0 f0 f0 = b := by
  unfold mobiusSplice3D clamp0 delta1 delta2 delta3 delta12 delta13 delta23 delta123
  omega

/-- Theorem 4: Non-Degradation (Dominance) everywhere over Z^8. -/
theorem mobius_splice_non_degrading
    (b f000 f100 f010 f001 f110 f101 f011 f111 : Int) :
    mobiusSplice3D b f000 f100 f010 f001 f110 f101 f011 f111 >= b := by
  unfold mobiusSplice3D clamp0
  split <;> split <;> split <;> split <;> split <;> split <;> split <;> omega

/-- Theorem 5: Supermodular Telescoping Collapse (E-Graph Rule R8 Sufficiency). -/
theorem mobius_splice_supermodular_collapse
    (b f000 f100 f010 f001 f110 f101 f011 f111 : Int)
    (h1 : delta1 f000 f100 >= 0)
    (h2 : delta2 f000 f010 >= 0)
    (h3 : delta3 f000 f001 >= 0)
    (h12 : delta12 f000 f100 f010 f110 >= 0)
    (h13 : delta13 f000 f100 f001 f101 >= 0)
    (h23 : delta23 f000 f010 f001 f011 >= 0)
    (h123 : delta123 f000 f100 f010 f001 f110 f101 f011 f111 >= 0) :
    mobiusSplice3D b f000 f100 f010 f001 f110 f101 f011 f111 = b + (f111 - f000) := by
  unfold mobiusSplice3D clamp0
  simp only [h1, h2, h3, h12, h13, h23, h123, ite_true]
  unfold delta1 delta2 delta3 delta12 delta13 delta23 delta123
  omega

/-- Theorem 6: 1D Weight-Slice Reduction to V11 Univariate Operator. -/
theorem mobius_splice_1d_weight_reduction (b f000 f010 : Int) :
    mobiusSplice3D b f000 f000 f010 f000 f010 f000 f010 f010 = b + clamp0 (f010 - f000) := by
  unfold mobiusSplice3D clamp0 delta1 delta2 delta3 delta12 delta13 delta23 delta123
  split <;> omega

/-- Theorem 7: 2D (d_km, agirlik_kg) Boundary Vanishing when k_cas = k_0. -/
theorem mobius_2d_slice_k_vanishing (f000 f100 f010 f110 : Int) :
    delta3 f000 f000 = 0 /\
    delta13 f000 f100 f000 f100 = 0 /\
    delta23 f000 f010 f000 f010 = 0 /\
    delta123 f000 f100 f010 f000 f110 f100 f010 f110 = 0 := by
  unfold delta3 delta13 delta23 delta123
  omega

/-- Theorem 8: Monotonicity in Base Function Value. -/
theorem mobius_splice_monotone_in_base
    (b1 b2 f000 f100 f010 f001 f110 f101 f011 f111 : Int)
    (hb : b1 <= b2) :
    mobiusSplice3D b1 f000 f100 f010 f001 f110 f101 f011 f111
    <= mobiusSplice3D b2 f000 f100 f010 f001 f110 f101 f011 f111 := by
  unfold mobiusSplice3D
  omega

/-- Theorem 9: E-Graph Rule R4 Soundness (max0(x) = x when x >= 0). -/
theorem egraph_max0_nonneg_sound (z : Int) (hz : z >= 0) : clamp0 z = z := by
  unfold clamp0
  simp [hz]

/-- Theorem 10: E-Graph Rule R5 Soundness (max0 idempotence). -/
theorem egraph_max0_idempotent (z : Int) : clamp0 (clamp0 z) = clamp0 z := by
  unfold clamp0
  split <;> omega

/-- Theorem 11: E-Graph Rule R6 Soundness (max0(0) = 0). -/
theorem egraph_max0_zero : clamp0 0 = 0 := by
  rfl

/-- Theorem 12: Exact Integer Basis-Point Weight Scaling Non-Negativity. -/
theorem mobius_weighted_bps_nonneg (w z : Int) (hw : w >= 0) :
    (w * clamp0 z) / 10000 >= 0 := by
  unfold clamp0
  split
  · exact Int.ediv_nonneg (Int.mul_nonneg hw (by assumption)) (by decide)
  · simp

/-- Theorem 13: Universal Dominance over Telescoping Difference (Splice >= B + D(x) - D(a)). -/
theorem mobius_splice_dominates_telescoping
    (b f000 f100 f010 f001 f110 f101 f011 f111 : Int) :
    mobiusSplice3D b f000 f100 f010 f001 f110 f101 f011 f111 >= b + (f111 - f000) := by
  unfold mobiusSplice3D clamp0 delta1 delta2 delta3 delta12 delta13 delta23 delta123
  split <;> split <;> split <;> split <;> split <;> split <;> split <;> omega

/-- Theorem 14: Exact Necessary & Sufficient Condition (iff) for E-Graph Rule R8 Soundness. -/
theorem mobius_splice_telescoping_iff_supermodular
    (b f000 f100 f010 f001 f110 f101 f011 f111 : Int) :
    mobiusSplice3D b f000 f100 f010 f001 f110 f101 f011 f111 = b + (f111 - f000) <->
      (delta1 f000 f100 >= 0 /\
       delta2 f000 f010 >= 0 /\
       delta3 f000 f001 >= 0 /\
       delta12 f000 f100 f010 f110 >= 0 /\
       delta13 f000 f100 f001 f101 >= 0 /\
       delta23 f000 f010 f001 f011 >= 0 /\
       delta123 f000 f100 f010 f001 f110 f101 f011 f111 >= 0) := by
  constructor
  · intro h
    unfold mobiusSplice3D clamp0 at h
    unfold delta1 delta2 delta3 delta12 delta13 delta23 delta123 at h ⊢
    split at h <;> split at h <;> split at h <;> split at h <;> split at h <;> split at h <;> split at h <;> omega
  · rintro ⟨h1, h2, h3, h12, h13, h23, h123⟩
    exact mobius_splice_supermodular_collapse b f000 f100 f010 f001 f110 f101 f011 f111 h1 h2 h3 h12 h13 h23 h123

/-- Theorem 15: Concrete Mixed-Sign Counterexample Proving Unconditional R8 is Unsound. -/
theorem egraph_r8_unsound_counterexample_mixed_sign :
    mobiusSplice3D 0 0 10 10 0 15 10 10 15 = 20 /\
    (0 : Int) + (15 - 0) = 15 /\
    mobiusSplice3D 0 0 10 10 0 15 10 10 15 != 0 + (15 - 0) := by
  decide

/-- Theorem 16: Bounded Basis-Point Weight Scaling Upper Bound (w <= 10000 => contrib <= clamp0 z). -/
theorem mobius_weighted_bps_upper_bound (w z : Int) (hw1 : w <= 10000) :
    (w * clamp0 z) / 10000 <= clamp0 z := by
  unfold clamp0
  split
  · rename_i hz
    have hmul : w * z <= 10000 * z := Int.mul_le_mul_of_nonneg_right hw1 hz
    have hdiv : (w * z) / 10000 <= (10000 * z) / 10000 :=
      Int.ediv_le_ediv (by decide) hmul
    have hsimp : (10000 * z) / 10000 = z := by
      rw [Int.mul_comm]
      exact Int.mul_ediv_cancel z (by decide)
    omega
  · simp

#print axioms mobius_completeness_3d
#print axioms mobius_anchor_vanishing_all
#print axioms mobius_splice_anchor_exact
#print axioms mobius_splice_non_degrading
#print axioms mobius_splice_supermodular_collapse
#print axioms mobius_splice_1d_weight_reduction
#print axioms mobius_2d_slice_k_vanishing
#print axioms mobius_splice_monotone_in_base
#print axioms egraph_max0_nonneg_sound
#print axioms egraph_max0_idempotent
#print axioms egraph_max0_zero
#print axioms mobius_weighted_bps_nonneg
#print axioms mobius_splice_dominates_telescoping
#print axioms mobius_splice_telescoping_iff_supermodular
#print axioms egraph_r8_unsound_counterexample_mixed_sign
#print axioms mobius_weighted_bps_upper_bound

end AlpLab.MobiusSplice
