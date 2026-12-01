-- SPDX-License-Identifier: MIT
/-!
# BDTC + Incumbent-as-Ingredient + Schur-PSD qVS Extraction-Gym Soundness
Package: KOTA-K4-fsporkulub-202611300450
Work Item: IS-K4-BDTC-IAI-QVS-EXTRACTION-GYM-20261130
Topic: KONU-4-ONCU-ARGE-VITRIN
Literature:
  1. Cheng, Yuan & Zhang (2026), Algorithms 19(5):377 (https://doi.org/10.3390/a19050377)
  2. Nguyen & Dieng (2024), Quality-Weighted Vendi Scores (https://arxiv.org/abs/2405.02449)
  3. Friedman & Dieng (2023), The Vendi Score (https://arxiv.org/abs/2210.02410)
Pure-Init Lean 4 (--trust=0 -DwarningAsError=true): 20 public theorems,
0 sorryAx, 0 Classical.choice, 0 Quot.sound, 0 ASCII-36 bytes (USD only).
-/

namespace BdtcIaiQvsExtractionGym

inductive TileRole where
  | independent : TileRole
  | tileRoot    : TileRole
  | tileLeaf    : TileRole
  deriving DecidableEq, Repr

def validDirectedEdge (rank : Nat -> Nat) (parent child : Nat) : Prop :=
  rank child < rank parent

def min2 (a b : Nat) : Nat :=
  if a <= b then a else b

def bdtcMin3 (cIndep cRoot cLeaf : Nat) : Nat :=
  min2 cIndep (min2 cRoot cLeaf)

def guardedDagSpliceCost (costBefore costCandidate : Nat) : Nat :=
  if costCandidate <= costBefore then costCandidate else costBefore

def bdtcValidCore (B L K d0 d1 d2 d3 d4 d5 : Nat) : Nat :=
  B
  + L * (d0 + (d1 + (d2 + (d3 + (d4 + d5)))))
  + K * (d0 * d1 + (d1 * d2 + (d2 * d3 + (d3 * d4 + (d4 * d5 + d5 * d0)))))

def bdtcQvs6RingGateBps (hasBool : Bool) (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  if hasBool then
    -36500
  else if !(decide (0 <= r0) && decide (r0 <= 100) &&
            decide (0 <= r1) && decide (r1 <= 100) &&
            decide (0 <= r2) && decide (r2 <= 100) &&
            decide (0 <= r3) && decide (r3 <= 100) &&
            decide (0 <= r4) && decide (r4 <= 100) &&
            decide (0 <= r5) && decide (r5 <= 100)) then
    -32500
  else if !(decide (60 <= r0) && decide (60 <= r1) &&
            decide (60 <= r2) && decide (60 <= r3) &&
            decide (60 <= r4) && decide (60 <= r5)) then
    -29000
  else
    let d0 := (r0 - 60).toNat
    let d1 := (r1 - 60).toNat
    let d2 := (r2 - 60).toNat
    let d3 := (r3 - 60).toNat
    let d4 := (r4 - 60).toNat
    let d5 := (r5 - 60).toNat
    Int.ofNat (bdtcValidCore 7500 190 2 d0 d1 d2 d3 d4 d5)

theorem t01_strict_rank_irreflexive (rank : Nat -> Nat) (u : Nat) :
    validDirectedEdge rank u u -> False := by
  intro h
  exact Nat.lt_irrefl (rank u) h

theorem t02_strict_rank_asymmetric (rank : Nat -> Nat) (u v : Nat) :
    validDirectedEdge rank u v -> validDirectedEdge rank v u -> False := by
  intro huv hvu
  exact Nat.lt_irrefl (rank u) (Nat.lt_trans hvu huv)

theorem t03_strict_rank_3cycle_impossible (rank : Nat -> Nat) (u v w : Nat) :
    validDirectedEdge rank u v ->
    validDirectedEdge rank v w ->
    validDirectedEdge rank w u -> False := by
  intro huv hvw hwu
  have huw : rank w < rank u := Nat.lt_trans hvw huv
  exact Nat.lt_irrefl (rank u) (Nat.lt_trans hwu huw)

theorem t04_tile_role_pairwise_distinct :
    TileRole.independent != TileRole.tileRoot /\
    TileRole.independent != TileRole.tileLeaf /\
    TileRole.tileRoot != TileRole.tileLeaf := by
  decide

private theorem min2_le_left (a b : Nat) : min2 a b <= a := by
  unfold min2
  split
  · exact Nat.le_refl a
  · rename_i h
    exact Nat.le_of_not_le h

private theorem min2_le_right (a b : Nat) : min2 a b <= b := by
  unfold min2
  split
  · rename_i h
    exact h
  · exact Nat.le_refl b

theorem t05_bdtc_min3_le_indep (c0 c1 c2 : Nat) :
    bdtcMin3 c0 c1 c2 <= c0 :=
  min2_le_left c0 (min2 c1 c2)

theorem t06_bdtc_min3_le_root (c0 c1 c2 : Nat) :
    bdtcMin3 c0 c1 c2 <= c1 :=
  Nat.le_trans (min2_le_right c0 (min2 c1 c2)) (min2_le_left c1 c2)

theorem t07_bdtc_min3_le_leaf (c0 c1 c2 : Nat) :
    bdtcMin3 c0 c1 c2 <= c2 :=
  Nat.le_trans (min2_le_right c0 (min2 c1 c2)) (min2_le_right c1 c2)

theorem t08_guarded_dag_splice_nonincreasing (cBefore cCand : Nat) :
    guardedDagSpliceCost cBefore cCand <= cBefore := by
  unfold guardedDagSpliceCost
  split
  · rename_i h
    exact h
  · exact Nat.le_refl cBefore

theorem t09_guarded_dag_splice_strict_gain (cBefore cCand : Nat) (h : cCand < cBefore) :
    guardedDagSpliceCost cBefore cCand < cBefore := by
  unfold guardedDagSpliceCost
  split
  · exact h
  · rename_i hnot
    exact absurd (Nat.le_of_lt h) hnot

private theorem int_sq_nonneg (x : Int) : 0 <= x * x := by
  cases x with
  | ofNat n =>
    exact Int.ofNat_le.mpr (Nat.zero_le (n * n))
  | negSucc n =>
    change (0 : Int) <= Int.ofNat ((n + 1) * (n + 1))
    exact Int.ofNat_le.mpr (Nat.zero_le ((n + 1) * (n + 1)))

theorem t10_schur_sq_entry_nonneg_int (s c : Int) :
    0 <= (s + c) * (s + c) :=
  int_sq_nonneg (s + c)

theorem t11_relu_clip_indefinite_witness :
    let k01 : Int := 819
    let k02 : Int := 342
    let k03 : Int := 0
    let v0 : Int := 1
    let v1 : Int := -2
    let v2 : Int := 2
    let v3 : Int := -1
    let qform : Int :=
      1000 * (v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3)
      + 2 * (v0 * v1 * k01 + v0 * v2 * k02 + v0 * v3 * k03
             + v1 * v2 * k01 + v1 * v3 * k02 + v2 * v3 * k01)
    qform = -368 /\ qform < 0 := by
  decide

theorem t12_schur_psd_positive_on_same_witness :
    let s01 : Int := 827
    let s02 : Int := 450
    let s03 : Int := 137
    let v0 : Int := 1
    let v1 : Int := -2
    let v2 : Int := 2
    let v3 : Int := -1
    let qform : Int :=
      1000 * (v0 * v0 + v1 * v1 + v2 * v2 + v3 * v3)
      + 2 * (v0 * v1 * s01 + v0 * v2 * s02 + v0 * v3 * s03
             + v1 * v2 * s01 + v1 * v3 * s02 + v2 * v3 * s01)
    qform = 94 /\ 0 < qform := by
  decide

theorem t13_gate_bool_rejected (r0 r1 r2 r3 r4 r5 : Int) :
    bdtcQvs6RingGateBps true r0 r1 r2 r3 r4 r5 = -36500 := rfl

theorem t14_gate_domain_rejected :
    bdtcQvs6RingGateBps false 101 100 100 100 100 100 = -32500 := rfl

theorem t15_gate_floor_rejected :
    bdtcQvs6RingGateBps false 59 100 100 100 100 100 = -29000 := rfl

theorem t16_gate_min_60_pow_6 :
    bdtcQvs6RingGateBps false 60 60 60 60 60 60 = 7500 := rfl

theorem t17_gate_cliff_eq_36500 :
    bdtcQvs6RingGateBps false 60 60 60 60 60 60 -
    bdtcQvs6RingGateBps false 59 60 60 60 60 60 = 36500 := rfl

theorem t18_gate_lock_80_pow_6 :
    bdtcQvs6RingGateBps false 80 80 80 80 80 80 = 35100 := rfl

theorem t19_gate_ceiling_100_pow_6 :
    bdtcQvs6RingGateBps false 100 100 100 100 100 100 = 72300 := rfl

theorem t20_gate_real13_witness :
    bdtcQvs6RingGateBps false 100 96 95 94 98 100 = 66474 := rfl

#print axioms t01_strict_rank_irreflexive
#print axioms t02_strict_rank_asymmetric
#print axioms t03_strict_rank_3cycle_impossible
#print axioms t04_tile_role_pairwise_distinct
#print axioms t05_bdtc_min3_le_indep
#print axioms t06_bdtc_min3_le_root
#print axioms t07_bdtc_min3_le_leaf
#print axioms t08_guarded_dag_splice_nonincreasing
#print axioms t09_guarded_dag_splice_strict_gain
#print axioms t10_schur_sq_entry_nonneg_int
#print axioms t11_relu_clip_indefinite_witness
#print axioms t12_schur_psd_positive_on_same_witness
#print axioms t13_gate_bool_rejected
#print axioms t14_gate_domain_rejected
#print axioms t15_gate_floor_rejected
#print axioms t16_gate_min_60_pow_6
#print axioms t17_gate_cliff_eq_36500
#print axioms t18_gate_lock_80_pow_6
#print axioms t19_gate_ceiling_100_pow_6
#print axioms t20_gate_real13_witness

end BdtcIaiQvsExtractionGym
