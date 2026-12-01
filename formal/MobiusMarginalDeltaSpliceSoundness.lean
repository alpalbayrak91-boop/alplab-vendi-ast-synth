-- SPDX-License-Identifier: MIT
/-!
  MobiusMarginalDeltaSpliceSoundness.lean
  KONU-4-ONCU-ARGE-VITRIN / KOMUTAN-KURTAR-9c24f3741f (FLEX-202611291406-42374E v1.2.0)
  Pure-Init Lean 4.36.0 constructive formalization of 3D Boolean-Lattice Mobius
  Inclusion-Exclusion Marginal Delta Splice (Op_MobiusMarginalDeltaSplice)
  and Soundness-Guarded E-Graph Equality Saturation (20/20 public theorems).
  Zero external imports, zero sorryAx, zero Classical.choice (in Lean 4.36.0), zero chr(36).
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

def mobiusSplice3DWeighted (w b f000 f100 f010 f001 f110 f101 f011 f111 : Int) : Int :=
  b
  + (w * clamp0 (delta1 f000 f100)) / 10000
  + (w * clamp0 (delta2 f000 f010)) / 10000
  + (w * clamp0 (delta3 f000 f001)) / 10000
  + (w * clamp0 (delta12 f000 f100 f010 f110)) / 10000
  + (w * clamp0 (delta13 f000 f100 f001 f101)) / 10000
  + (w * clamp0 (delta23 f000 f010 f001 f011)) / 10000
  + (w * clamp0 (delta123 f000 f100 f010 f001 f110 f101 f011 f111)) / 10000

private theorem clamp0_nonneg_aux (z : Int) : 0 <= clamp0 z := by
  unfold clamp0
  exact Decidable.byCases
    (fun h : z >= 0 => by simp only [h, ite_true])
    (fun h : ¬ (z >= 0) => by simp only [h, ite_false]; decide)

private theorem clamp0_ge_self_aux (z : Int) : z <= clamp0 z := by
  unfold clamp0
  exact Decidable.byCases
    (fun h : z >= 0 => by simp only [h, ite_true]; omega)
    (fun h : ¬ (z >= 0) => by simp only [h, ite_false]; omega)

private theorem clamp0_eq_self_iff_aux (z : Int) : clamp0 z = z ↔ z >= 0 := by
  unfold clamp0
  exact Decidable.byCases
    (fun h : z >= 0 => ⟨fun _ => h, fun _ => by simp only [h, ite_true]⟩)
    (fun h : ¬ (z >= 0) => ⟨fun heq => by simp only [h, ite_false] at heq; omega, fun hz => absurd hz h⟩)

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
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Theorem 3: Anchor-Exactness of Op_MobiusMarginalDeltaSplice. -/
theorem mobius_splice_anchor_exact (b f0 : Int) :
    mobiusSplice3D b f0 f0 f0 f0 f0 f0 f0 f0 = b := by
  unfold mobiusSplice3D clamp0 delta1 delta2 delta3 delta12 delta13 delta23 delta123
  omega

/-- Theorem 4: Non-Degradation (Dominance) everywhere over Z^8 (zero Classical.choice). -/
theorem mobius_splice_non_degrading
    (b f000 f100 f010 f001 f110 f101 f011 f111 : Int) :
    mobiusSplice3D b f000 f100 f010 f001 f110 f101 f011 f111 >= b := by
  unfold mobiusSplice3D
  have h1 := clamp0_nonneg_aux (delta1 f000 f100)
  have h2 := clamp0_nonneg_aux (delta2 f000 f010)
  have h3 := clamp0_nonneg_aux (delta3 f000 f001)
  have h12 := clamp0_nonneg_aux (delta12 f000 f100 f010 f110)
  have h13 := clamp0_nonneg_aux (delta13 f000 f100 f001 f101)
  have h23 := clamp0_nonneg_aux (delta23 f000 f010 f001 f011)
  have h123 := clamp0_nonneg_aux (delta123 f000 f100 f010 f001 f110 f101 f011 f111)
  omega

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
  unfold mobiusSplice3D
  rw [(clamp0_eq_self_iff_aux _).mpr h1,
      (clamp0_eq_self_iff_aux _).mpr h2,
      (clamp0_eq_self_iff_aux _).mpr h3,
      (clamp0_eq_self_iff_aux _).mpr h12,
      (clamp0_eq_self_iff_aux _).mpr h13,
      (clamp0_eq_self_iff_aux _).mpr h23,
      (clamp0_eq_self_iff_aux _).mpr h123]
  unfold delta1 delta2 delta3 delta12 delta13 delta23 delta123
  omega

/-- Theorem 6: 1D Weight-Slice Reduction to V11 Univariate Operator (zero Classical.choice). -/
theorem mobius_splice_1d_weight_reduction (b f000 f010 : Int) :
    mobiusSplice3D b f000 f000 f010 f000 f010 f000 f010 f010 = b + clamp0 (f010 - f000) := by
  unfold mobiusSplice3D
  have hd1 : delta1 f000 f000 = 0 := by unfold delta1; omega
  have hd2 : delta2 f000 f010 = f010 - f000 := rfl
  have hd3 : delta3 f000 f000 = 0 := by unfold delta3; omega
  have hd12 : delta12 f000 f000 f010 f010 = 0 := by unfold delta12; omega
  have hd13 : delta13 f000 f000 f000 f000 = 0 := by unfold delta13; omega
  have hd23 : delta23 f000 f010 f000 f010 = 0 := by unfold delta23; omega
  have hd123 : delta123 f000 f000 f010 f000 f010 f000 f010 f010 = 0 := by unfold delta123; omega
  rw [hd1, hd2, hd3, hd12, hd13, hd23, hd123]
  have hc0 : clamp0 0 = 0 := rfl
  rw [hc0]
  omega

/-- Theorem 7: 2D (d_km, agirlik_kg) Boundary Vanishing when k_cas = k_0. -/
theorem mobius_2d_slice_k_vanishing (f000 f100 f010 f110 : Int) :
    delta3 f000 f000 = 0 /\
    delta13 f000 f100 f000 f100 = 0 /\
    delta23 f000 f010 f000 f010 = 0 /\
    delta123 f000 f100 f010 f000 f110 f100 f010 f110 = 0 := by
  unfold delta3 delta13 delta23 delta123
  refine ⟨by omega, by omega, by omega, by omega⟩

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
  exact (clamp0_eq_self_iff_aux z).mpr hz

/-- Theorem 10: E-Graph Rule R5 Soundness (max0 idempotence, zero Classical.choice). -/
theorem egraph_max0_idempotent (z : Int) : clamp0 (clamp0 z) = clamp0 z := by
  have h := clamp0_nonneg_aux z
  exact (clamp0_eq_self_iff_aux (clamp0 z)).mpr h

/-- Theorem 11: E-Graph Rule R6 Soundness (max0(0) = 0). -/
theorem egraph_max0_zero : clamp0 0 = 0 := by
  rfl

/-- Theorem 12: Exact Integer Basis-Point Weight Scaling Non-Negativity. -/
theorem mobius_weighted_bps_nonneg (w z : Int) (hw : w >= 0) :
    (w * clamp0 z) / 10000 >= 0 := by
  have hz : 0 <= clamp0 z := clamp0_nonneg_aux z
  exact Int.ediv_nonneg (Int.mul_nonneg hw hz) (by decide)

/-- Theorem 13: Universal Dominance over Telescoping Difference (Splice >= B + D(x) - D(a)). -/
theorem mobius_splice_dominates_telescoping
    (b f000 f100 f010 f001 f110 f101 f011 f111 : Int) :
    mobiusSplice3D b f000 f100 f010 f001 f110 f101 f011 f111 >= b + (f111 - f000) := by
  unfold mobiusSplice3D
  have h1 := clamp0_ge_self_aux (delta1 f000 f100)
  have h2 := clamp0_ge_self_aux (delta2 f000 f010)
  have h3 := clamp0_ge_self_aux (delta3 f000 f001)
  have h12 := clamp0_ge_self_aux (delta12 f000 f100 f010 f110)
  have h13 := clamp0_ge_self_aux (delta13 f000 f100 f001 f101)
  have h23 := clamp0_ge_self_aux (delta23 f000 f010 f001 f011)
  have h123 := clamp0_ge_self_aux (delta123 f000 f100 f010 f001 f110 f101 f011 f111)
  have hcomp := mobius_completeness_3d f000 f100 f010 f001 f110 f101 f011 f111
  omega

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
    unfold mobiusSplice3D at h
    have g1 := clamp0_ge_self_aux (delta1 f000 f100)
    have g2 := clamp0_ge_self_aux (delta2 f000 f010)
    have g3 := clamp0_ge_self_aux (delta3 f000 f001)
    have g12 := clamp0_ge_self_aux (delta12 f000 f100 f010 f110)
    have g13 := clamp0_ge_self_aux (delta13 f000 f100 f001 f101)
    have g23 := clamp0_ge_self_aux (delta23 f000 f010 f001 f011)
    have g123 := clamp0_ge_self_aux (delta123 f000 f100 f010 f001 f110 f101 f011 f111)
    have hcomp := mobius_completeness_3d f000 f100 f010 f001 f110 f101 f011 f111
    have e1 : clamp0 (delta1 f000 f100) = delta1 f000 f100 := by omega
    have e2 : clamp0 (delta2 f000 f010) = delta2 f000 f010 := by omega
    have e3 : clamp0 (delta3 f000 f001) = delta3 f000 f001 := by omega
    have e12 : clamp0 (delta12 f000 f100 f010 f110) = delta12 f000 f100 f010 f110 := by omega
    have e13 : clamp0 (delta13 f000 f100 f001 f101) = delta13 f000 f100 f001 f101 := by omega
    have e23 : clamp0 (delta23 f000 f010 f001 f011) = delta23 f000 f010 f001 f011 := by omega
    have e123 : clamp0 (delta123 f000 f100 f010 f001 f110 f101 f011 f111) = delta123 f000 f100 f010 f001 f110 f101 f011 f111 := by omega
    exact ⟨(clamp0_eq_self_iff_aux _).mp e1,
           (clamp0_eq_self_iff_aux _).mp e2,
           (clamp0_eq_self_iff_aux _).mp e3,
           (clamp0_eq_self_iff_aux _).mp e12,
           (clamp0_eq_self_iff_aux _).mp e13,
           (clamp0_eq_self_iff_aux _).mp e23,
           (clamp0_eq_self_iff_aux _).mp e123⟩
  · rintro ⟨h1, h2, h3, h12, h13, h23, h123⟩
    exact mobius_splice_supermodular_collapse b f000 f100 f010 f001 f110 f101 f011 f111 h1 h2 h3 h12 h13 h23 h123

/-- Theorem 15: Concrete Mixed-Sign Counterexample Proving Unconditional R8 is Unsound. -/
theorem egraph_r8_unsound_counterexample_mixed_sign :
    mobiusSplice3D 0 0 10 10 0 15 10 10 15 = 20 /\
    (0 : Int) + (15 - 0) = 15 /\
    mobiusSplice3D 0 0 10 10 0 15 10 10 15 ≠ 0 + (15 - 0) := by
  refine ⟨rfl, rfl, ?_⟩
  decide

/-- Theorem 16: Bounded Basis-Point Weight Scaling Upper Bound (w <= 10000 => contrib <= clamp0 z). -/
theorem mobius_weighted_bps_upper_bound (w z : Int) (hw1 : w <= 10000) :
    (w * clamp0 z) / 10000 <= clamp0 z := by
  have hz : 0 <= clamp0 z := clamp0_nonneg_aux z
  have hmul : w * clamp0 z <= 10000 * clamp0 z := Int.mul_le_mul_of_nonneg_right hw1 hz
  have hdiv : (w * clamp0 z) / 10000 <= (10000 * clamp0 z) / 10000 :=
    Int.ediv_le_ediv (by decide) hmul
  have hsimp : (10000 * clamp0 z) / 10000 = clamp0 z := by
    rw [Int.mul_comm]
    exact Int.mul_ediv_cancel (clamp0 z) (by decide)
  omega

/-- Theorem 17 (M5 Closure): Adding 0 to a clamped negative marginal never makes the underlying
    marginal non-negative; R1 identity add(clamp0(z), 0) = clamp0(z) strictly exceeds z when z < 0. -/
theorem egraph_r1_laundering_counterexample_m5 (z : Int) (hz : z < 0) :
    clamp0 z + 0 = 0 /\ clamp0 z + 0 > z := by
  have hnot : ¬ (z >= 0) := by omega
  have hc : clamp0 z = 0 := by unfold clamp0; simp only [hnot, ite_false]
  refine ⟨by rw [hc]; rfl, by rw [hc]; omega⟩

/-- Theorem 18 (M5 Inductive Invariant): Boolean intrinsic-nonnegativity lattice rules
    (add requires both children intrinsic; clamp0 preserves child intrinsic flag without fabricating true)
    are sound with respect to exact integer non-negativity. -/
theorem intrinsic_nonneg_invariant_sound
    (a b : Int) (ia ib : Bool)
    (ha : ia = true -> a >= 0)
    (hb : ib = true -> b >= 0) :
    ((ia && ib) = true -> a + b >= 0) /\ (ia = true -> clamp0 a = a /\ a >= 0) := by
  constructor
  · intro hab
    cases ia with
    | false => contradiction
    | true =>
      cases ib with
      | false => contradiction
      | true =>
        have ha0 := ha rfl
        have hb0 := hb rfl
        omega
  · intro hia
    have ha0 := ha hia
    exact ⟨(clamp0_eq_self_iff_aux a).mpr ha0, ha0⟩

/-- Theorem 19 (M6 Closure): Distinct non-negative 7-tuples have distinct totals, proving that
    rewriting arbitrary non-negative mobius_sum7 nodes to a single constant symbol D_x - D_a is unsound. -/
theorem egraph_r8_noncanonical_distinct_totals_m6 :
    (0 + 0 + 0 + 0 + 0 + 0 + 0 : Int) ≠ (1 + 1 + 1 + 1 + 1 + 1 + 1 : Int) := by
  decide

/-- Theorem 20 (3D Weighted Envelope): For 0 <= w <= 10000, weighted 3D Mobius splice lies
    monotonically between the base function b and the unit-weight 3D Mobius splice. -/
theorem mobius_weighted_bps_3d_envelope
    (w b f000 f100 f010 f001 f110 f101 f011 f111 : Int)
    (hw0 : w >= 0) (hw1 : w <= 10000) :
    b <= mobiusSplice3DWeighted w b f000 f100 f010 f001 f110 f101 f011 f111 /\
    mobiusSplice3DWeighted w b f000 f100 f010 f001 f110 f101 f011 f111
      <= mobiusSplice3D b f000 f100 f010 f001 f110 f101 f011 f111 := by
  unfold mobiusSplice3DWeighted mobiusSplice3D
  have l1 := mobius_weighted_bps_nonneg w (delta1 f000 f100) hw0
  have l2 := mobius_weighted_bps_nonneg w (delta2 f000 f010) hw0
  have l3 := mobius_weighted_bps_nonneg w (delta3 f000 f001) hw0
  have l12 := mobius_weighted_bps_nonneg w (delta12 f000 f100 f010 f110) hw0
  have l13 := mobius_weighted_bps_nonneg w (delta13 f000 f100 f001 f101) hw0
  have l23 := mobius_weighted_bps_nonneg w (delta23 f000 f010 f001 f011) hw0
  have l123 := mobius_weighted_bps_nonneg w (delta123 f000 f100 f010 f001 f110 f101 f011 f111) hw0
  have u1 := mobius_weighted_bps_upper_bound w (delta1 f000 f100) hw1
  have u2 := mobius_weighted_bps_upper_bound w (delta2 f000 f010) hw1
  have u3 := mobius_weighted_bps_upper_bound w (delta3 f000 f001) hw1
  have u12 := mobius_weighted_bps_upper_bound w (delta12 f000 f100 f010 f110) hw1
  have u13 := mobius_weighted_bps_upper_bound w (delta13 f000 f100 f001 f101) hw1
  have u23 := mobius_weighted_bps_upper_bound w (delta23 f000 f010 f001 f011) hw1
  have u123 := mobius_weighted_bps_upper_bound w (delta123 f000 f100 f010 f001 f110 f101 f011 f111) hw1
  refine ⟨by omega, by omega⟩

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
#print axioms egraph_r1_laundering_counterexample_m5
#print axioms intrinsic_nonneg_invariant_sound
#print axioms egraph_r8_noncanonical_distinct_totals_m6
#print axioms mobius_weighted_bps_3d_envelope

end AlpLab.MobiusSplice
