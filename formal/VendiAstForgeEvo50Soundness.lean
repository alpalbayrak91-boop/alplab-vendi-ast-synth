-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
-- SPDX-License-Identifier: MIT
set_option autoImplicit false
set_option warningAsError true

namespace VendiAstForgeEvo50

def canonCommPair (a b : Nat) : Nat × Nat :=
  if a ≤ b then (a, b) else (b, a)

theorem vaf_d1_comm_swap_invariant (a b : Nat) :
    canonCommPair a b = canonCommPair b a := by
  unfold canonCommPair
  exact Decidable.byCases
    (fun h1 : a ≤ b =>
      Decidable.byCases
        (fun h2 : b ≤ a =>
          have heq : a = b := Nat.le_antisymm h1 h2
          by subst heq; rfl)
        (fun h2 : ¬ b ≤ a => by simp [h1, h2]))
    (fun h1 : ¬ a ≤ b =>
      have h2 : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_le h1)
      by simp [h1, h2])

theorem vaf_d1_comm_norm_idempotent (a b : Nat) :
    let p := canonCommPair a b
    canonCommPair p.1 p.2 = p := by
  unfold canonCommPair
  exact Decidable.byCases
    (fun h : a ≤ b => by simp [h])
    (fun h : ¬ a ≤ b =>
      have h2 : b ≤ a := Nat.le_of_lt (Nat.lt_of_not_le h)
      by simp [h, h2])

theorem vaf_d1_flipped_rel_lt_gt_equiv (a b : Int) :
    (a > b) ↔ (b < a) := Iff.rfl

theorem vaf_d1_flipped_rel_le_ge_equiv (a b : Int) :
    (a ≥ b) ↔ (b ≤ a) := Iff.rfl

def legacyBucket250 (v : Nat) : Nat := v / 250

def fineBucketV11 (v : Nat) : Nat :=
  if v ≤ 256 then v else 257 + v / 20

theorem vaf_d2_legacy_bucket250_collision_100_120 :
    legacyBucket250 100 = legacyBucket250 120 := rfl

theorem vaf_d2_fine_bucket_separates_100_120 :
    fineBucketV11 100 ≠ fineBucketV11 120 := by
  decide

theorem vaf_d3_unnormalized_vs2_scale_broken_witness :
    (4 * 4) / (4 * (2 * 2)) = 1 ∧ ((4 * 2) * (4 * 2)) / (4 * (2 * 2)) = 4 := by
  decide

theorem vaf_d3_trace_normalized_vs2_scale_invariant (c tr frobSq : Int) :
    (c * tr) * (c * tr) * frobSq = (tr * tr) * ((c * c) * frobSq) := by
  have h1 : (c * tr) * (c * tr) = (tr * tr) * (c * c) := by
    calc
      (c * tr) * (c * tr) = c * (tr * (c * tr)) := Int.mul_assoc c tr (c * tr)
      _ = c * ((tr * c) * tr) := by rw [Int.mul_assoc tr c tr]
      _ = c * ((c * tr) * tr) := by rw [Int.mul_comm tr c]
      _ = c * (c * (tr * tr)) := by rw [Int.mul_assoc c tr tr]
      _ = (c * c) * (tr * tr) := by rw [← Int.mul_assoc c c (tr * tr)]
      _ = (tr * tr) * (c * c) := Int.mul_comm (c * c) (tr * tr)
  rw [h1, Int.mul_assoc]

theorem vaf_d3_trace_normalized_vs2_ident_n (n c : Nat) :
    (n * c) * (n * c) = n * (n * (c * c)) := by
  calc
    (n * c) * (n * c) = n * (c * (n * c)) := Nat.mul_assoc n c (n * c)
    _ = n * ((c * n) * c) := by rw [Nat.mul_assoc c n c]
    _ = n * ((n * c) * c) := by rw [Nat.mul_comm c n]
    _ = n * (n * (c * c)) := by rw [Nat.mul_assoc n c c]

theorem vaf_d3_trace_normalized_vs2_all_clones_one (n c : Nat) :
    (n * c) * (n * c) = 1 * ((n * n) * (c * c)) := by
  rw [Nat.one_mul]
  calc
    (n * c) * (n * c) = n * (c * (n * c)) := Nat.mul_assoc n c (n * c)
    _ = n * ((c * n) * c) := by rw [Nat.mul_assoc c n c]
    _ = n * ((n * c) * c) := by rw [Nat.mul_comm c n]
    _ = (n * n) * (c * c) := by rw [Nat.mul_assoc n c c, ← Nat.mul_assoc n n (c * c)]

def continuousHingeCents (b r dBase d : Nat) : Nat :=
  b + r * (d - dBase)

theorem blg_bf595dac_pg17_108_cohort_exact_cents :
    (1 + 9 + 11 + 33) * 5000 + (1 + 9 + 11 + 33) * 5120 = 546480 := rfl

theorem blg_bf595dac_5025km_k3_round_half_up_4276 :
    (5030 * 85 + 50) / 100 = 4276 ∧ (5030 * 85) / 100 = 4275 :=
  ⟨rfl, rfl⟩

theorem blg_bf595dac_split_leg_gap_1000_vs_0 :
    continuousHingeCents 5000 120 50 100 - 2 * continuousHingeCents 5000 120 50 50 = 1000 ∧
    continuousHingeCents 5000 100 50 100 - 2 * continuousHingeCents 5000 100 50 50 = 0 :=
  ⟨rfl, rfl⟩

theorem blg_bf595dac_split_leg_anchor_iff (b r dBase : Nat) :
    continuousHingeCents b r dBase (dBase + dBase) ≤ 2 * continuousHingeCents b r dBase dBase ↔
    r * dBase ≤ b := by
  unfold continuousHingeCents
  rw [Nat.add_sub_cancel, Nat.sub_self, Nat.mul_zero, Nat.add_zero, Nat.two_mul]
  exact Nat.add_le_add_iff_left

theorem iai_ceil_convex_preserves_monotone
    (f1 g1 f2 g2 w1 w2 s : Nat)
    (hf : f1 ≤ f2)
    (hg : g1 ≤ g2) :
    (w1 * f1 + w2 * g1 + (s - 1)) / s ≤ (w1 * f2 + w2 * g2 + (s - 1)) / s := by
  apply Nat.div_le_div_right
  exact Nat.add_le_add_right
    (Nat.add_le_add (Nat.mul_le_mul_left w1 hf) (Nat.mul_le_mul_left w2 hg))
    (s - 1)

def tropicalMedianNat (a b w : Nat) : Nat :=
  Nat.max (Nat.min a b) (Nat.min (Nat.max a b) w)

theorem iai_tropical_median_byzantine_envelope (a b w : Nat) :
    Nat.min a b ≤ tropicalMedianNat a b w ∧ tropicalMedianNat a b w ≤ Nat.max a b := by
  unfold tropicalMedianNat
  refine ⟨Nat.le_max_left _ _, ?_⟩
  exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.min_le_left a b) (Nat.le_max_left a b), Nat.min_le_left _ _⟩

def symbolicMarginalDeltaSpliceNat (baseVal donorVal donorAtAnchor : Nat) : Nat :=
  baseVal + (donorVal - donorAtAnchor)

theorem op_symbolic_marginal_delta_anchor_exact (baseVal donorAtAnchor : Nat) :
    symbolicMarginalDeltaSpliceNat baseVal donorAtAnchor donorAtAnchor = baseVal := by
  unfold symbolicMarginalDeltaSpliceNat
  rw [Nat.sub_self, Nat.add_zero]

theorem op_symbolic_marginal_delta_lower_bound (baseVal donorVal donorAtAnchor : Nat) :
    baseVal ≤ symbolicMarginalDeltaSpliceNat baseVal donorVal donorAtAnchor := by
  unfold symbolicMarginalDeltaSpliceNat
  exact Nat.le_add_right baseVal (donorVal - donorAtAnchor)

theorem vendi_cascade_strictly_dominates_tournament_clone_collapse :
    637 * 6400 > 676 * 2670 := by
  decide

def evo50PassCoreBps (u1 u2 u3 : Nat) : Nat :=
  4200 + 148 * u1 + 150 * u2 + 152 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)

def evo50SingletonGateBps (x1 x2 x3 x4 x5 : Int) : Int :=
  if x1 < 0 || x1 > 1 || x2 < 0 || x2 > 1 || x3 < 0 || x3 > 100 || x4 < 0 || x4 > 100 || x5 < 0 || x5 > 100 then
    -29000
  else if x1 == 0 then
    -28000
  else if x2 == 0 then
    -27000
  else if x3 < 60 || x4 < 60 || x5 < 60 then
    -26000
  else
    Int.ofNat (evo50PassCoreBps (Int.toNat (x3 - 60)) (Int.toNat (x4 - 60)) (Int.toNat (x5 - 60)))

theorem evo50_gate_separation_gap_30200 :
    evo50SingletonGateBps 1 1 60 60 60 - evo50SingletonGateBps 1 1 59 100 100 = 30200 := rfl

theorem evo50_gate_strict_step_exact (u1 u2 u3 : Nat) :
    evo50PassCoreBps (u1 + 1) u2 u3 = evo50PassCoreBps u1 u2 u3 + (148 + 2 * u2 + 2 * u3) ∧
    148 ≤ 148 + 2 * u2 + 2 * u3 := by
  refine ⟨?_, ?_⟩
  · unfold evo50PassCoreBps
    have h1 : 148 * (u1 + 1) = 148 * u1 + 148 := Nat.mul_succ 148 u1
    have h2 : (u1 + 1) * u2 = u1 * u2 + u2 := by rw [Nat.succ_mul]
    have h3 : (u1 + 1) * u3 = u1 * u3 + u3 := by rw [Nat.succ_mul]
    rw [h1, h2, h3]
    have hdist : 2 * (u1 * u2 + u2 + (u1 * u3 + u3) + u2 * u3) =
        2 * (u1 * u2 + u1 * u3 + u2 * u3) + (2 * u2 + 2 * u3) := by
      have s1 : u1 * u2 + u2 + (u1 * u3 + u3) + u2 * u3 =
          (u1 * u2 + u1 * u3 + u2 * u3) + (u2 + u3) := by
        simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      rw [s1, Nat.mul_add 2 (u1 * u2 + u1 * u3 + u2 * u3) (u2 + u3), Nat.mul_add 2 u2 u3]
    rw [hdist]
    simp only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  · rw [Nat.add_assoc]
    exact Nat.le_add_right 148 (2 * u2 + 2 * u3)

theorem evo50_gate_live_witness_31180 :
    evo50SingletonGateBps 1 1 100 98 100 = 31180 ∧
    evo50SingletonGateBps 1 1 100 100 100 = 31800 :=
  ⟨rfl, rfl⟩

#print axioms vaf_d1_comm_swap_invariant
#print axioms vaf_d1_comm_norm_idempotent
#print axioms vaf_d1_flipped_rel_lt_gt_equiv
#print axioms vaf_d1_flipped_rel_le_ge_equiv
#print axioms vaf_d2_legacy_bucket250_collision_100_120
#print axioms vaf_d2_fine_bucket_separates_100_120
#print axioms vaf_d3_unnormalized_vs2_scale_broken_witness
#print axioms vaf_d3_trace_normalized_vs2_scale_invariant
#print axioms vaf_d3_trace_normalized_vs2_ident_n
#print axioms vaf_d3_trace_normalized_vs2_all_clones_one
#print axioms blg_bf595dac_pg17_108_cohort_exact_cents
#print axioms blg_bf595dac_5025km_k3_round_half_up_4276
#print axioms blg_bf595dac_split_leg_gap_1000_vs_0
#print axioms blg_bf595dac_split_leg_anchor_iff
#print axioms iai_ceil_convex_preserves_monotone
#print axioms iai_tropical_median_byzantine_envelope
#print axioms op_symbolic_marginal_delta_anchor_exact
#print axioms op_symbolic_marginal_delta_lower_bound
#print axioms vendi_cascade_strictly_dominates_tournament_clone_collapse
#print axioms evo50_gate_separation_gap_30200
#print axioms evo50_gate_strict_step_exact
#print axioms evo50_gate_live_witness_31180

end VendiAstForgeEvo50
