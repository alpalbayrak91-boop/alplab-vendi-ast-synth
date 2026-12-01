-- SPDX-License-Identifier: MIT
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxRecDepth 20000

namespace Konu4Oqp23HesseErdos210AndExtractionGymSoundness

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

def hesseInnerScaled2 (i j : Nat) : EisensteinInt :=
  let (x0, x1, x2) := hesseVecScaled i
  let (y0, y1, y2) := hesseVecScaled j
  eisenAdd (eisenAdd (eisenMul (eisenConj x0) y0) (eisenMul (eisenConj x1) y1))
    (eisenMul (eisenConj x2) y2)

def hesseOverlapSqScaled4 (i j : Nat) : Int :=
  eisenNormSq (hesseInnerScaled2 i j)

def allHesseNormalized : Bool :=
  (List.range 9).all (fun i => hesseOverlapSqScaled4 i i == 4)

def allHessePairwiseOneFourth : Bool :=
  (List.range 9).all (fun i =>
    (List.range 9).all (fun j =>
      if i == j then true else hesseOverlapSqScaled4 i j == 1))

def hesseFrameTotalScaled4 : Int :=
  (List.range 9).foldl (fun acc i =>
    (List.range 9).foldl (fun acc2 j => acc2 + hesseOverlapSqScaled4 i j) acc) 0

theorem t01_hesse_nine_vectors_normalized :
    allHesseNormalized = true := by rfl

theorem t02_hesse_72_ordered_pairs_overlap_one_fourth :
    allHessePairwiseOneFourth = true := by rfl

theorem t03_hesse_tight_frame_2design_sum_108 :
    hesseFrameTotalScaled4 = 108 ∧ 9 * 4 + 72 * 1 = 108 ∧ 4 * (9 * 9 / 3) = 108 :=
  ⟨rfl, rfl, rfl⟩

def kmPoint (i : Nat) : Int × Int :=
  if i == 0 then (0, 0)
  else if i == 1 then (6, 0)
  else if i == 2 then (0, 6)
  else if i == 3 then (3, 0)
  else if i == 4 then (3, 3)
  else if i == 5 then (0, 3)
  else (2, 2)

def isCollinearTriple (i j k : Nat) : Bool :=
  let p := kmPoint i
  let q := kmPoint j
  let r := kmPoint k
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1) == 0

def countCollinearTriples7 : Nat :=
  (List.range 7).foldl (fun acc i =>
    (List.range 7).foldl (fun acc2 j =>
      (List.range 7).foldl (fun acc3 k =>
        if i < j && j < k && isCollinearTriple i j k then acc3 + 1 else acc3) acc2) acc) 0

def isOrdinaryPair7 (i j : Nat) : Bool :=
  (i < j) && (List.range 7).all (fun k =>
    if k == i || k == j then true else !(isCollinearTriple i j k))

def countOrdinaryPairs7 : Nat :=
  (List.range 7).foldl (fun acc i =>
    (List.range 7).foldl (fun acc2 j =>
      if isOrdinaryPair7 i j then acc2 + 1 else acc2) acc) 0

theorem t04_kelly_moser_7pt_has_six_3lines_and_three_ordinary_lines :
    countCollinearTriples7 = 6 ∧ countOrdinaryPairs7 = 3 ∧ 6 * 3 + 3 * 1 = 21 :=
  ⟨rfl, rfl, rfl⟩

theorem t05_erdos210_seven_lower_bound_all_lines_le_three
    (t2 t3 : Nat) (h_pairs : t2 + 3 * t3 = 21) (h_sg : 1 ≤ t2) :
    3 ≤ t2 ∧ t3 ≤ 6 := by
  omega

theorem t06_erdos210_seven_lower_bound_heavy_line_ge_four
    (k : Nat) (hk4 : 4 ≤ k) (hk6 : k ≤ 6) :
    3 ≤ (7 - k) * (2 * k - 6) := by
  have hcases : k = 4 ∨ k = 5 ∨ k = 6 := by omega
  rcases hcases with rfl | rfl | rfl <;> omega

theorem t07_erdos21_v20_complete_analytic_elimination
    (n2 n3 n4 excess : Nat)
    (hv : n2 + n3 + n4 = 20)
    (hdeg : 2 * n2 + 3 * n3 + 4 * n4 = 60)
    (hex : excess + 132 = 2 * n2 + 6 * n3 + 12 * n4)
    (hb1 : 4 * n4 ≤ excess + 24)
    (hb2 : n4 * (n4 - 1) ≤ 4 * excess + 4 * n4) :
    False := by
  have hn4 : n4 = 6 := by omega
  have hex0 : excess = 0 := by omega
  subst hn4
  subst hex0
  omega

theorem t08_erdos21_v15_to_v19_mandatory_deg4_floor
    (vCard n2 n3 n4 : Nat)
    (h15 : 15 ≤ vCard) (h19 : vCard ≤ 19)
    (hv : n2 + n3 + n4 = vCard)
    (hdeg : 2 * n2 + 3 * n3 + 4 * n4 = 60) :
    3 * (20 - vCard) ≤ n4 ∧ n4 ≤ 30 - vCard := by
  omega

theorem t09_erdos21_v19_extremal_n4_window
    (n2 n3 n4 excess : Nat)
    (hv : n2 + n3 + n4 = 19)
    (hdeg : 2 * n2 + 3 * n3 + 4 * n4 = 60)
    (hex : excess + 132 = 2 * n2 + 6 * n3 + 12 * n4)
    (hb1 : 4 * n4 ≤ excess + 24)
    (hb2 : n4 * (n4 - 1) ≤ 4 * excess + 4 * n4)
    (h_no_3hit : n4 ≠ 3) :
    4 ≤ n4 ∧ n4 ≤ 9 := by
  have hcases : n4 ≤ 9 ∨ n4 = 10 ∨ n4 = 11 := by omega
  rcases hcases with hle9 | rfl | rfl
  · exact ⟨by omega, hle9⟩
  · omega
  · omega

theorem t10_extraction_gym_10_dataset_zero_gap_and_gain :
    (1819 + 2123 + 1819 + 5936 + 5936 + 5936 + 5936 + 1403 + 1403 + 7) -
      (1701 + 1635 + 1819 + 5936 + 5936 + 5936 + 5936 + 1050 + 1050 + 6) = 1313 ∧
    795 + 803 + 37 = 1635 :=
  ⟨rfl, rfl⟩

def gate6RingScoreBps (r0 r1 r2 r3 r4 r5 : Int) : Int :=
  let base := 210 * r0 + 205 * r1 + 200 * r2 + 195 * r3 + 190 * r4 + 185 * r5
  let cyc := 2 * (r0 * r1 + r1 * r2 + r2 * r3 + r3 * r4 + r4 * r5 + r5 * r0)
  base + cyc

theorem t11_gate6_adjacent_mixed_hessian_exact_two (r0 r1 r2 r3 r4 r5 : Int) :
    gate6RingScoreBps (r0 + 1) (r1 + 1) r2 r3 r4 r5 -
      gate6RingScoreBps (r0 + 1) r1 r2 r3 r4 r5 -
      gate6RingScoreBps r0 (r1 + 1) r2 r3 r4 r5 +
      gate6RingScoreBps r0 r1 r2 r3 r4 r5 = 2 := by
  unfold gate6RingScoreBps
  simp only [Int.add_mul, Int.mul_add, Int.mul_one, Int.one_mul]
  omega

theorem t12_gate6_lock80_strictly_dominates_sub59 :
    gate6RingScoreBps 80 80 80 80 80 80 = 171600 ∧
    gate6RingScoreBps 59 59 59 59 59 59 = 111687 ∧
    171600 - 111687 = 59913 :=
  ⟨rfl, rfl, rfl⟩

#print axioms t01_hesse_nine_vectors_normalized
#print axioms t02_hesse_72_ordered_pairs_overlap_one_fourth
#print axioms t03_hesse_tight_frame_2design_sum_108
#print axioms t04_kelly_moser_7pt_has_six_3lines_and_three_ordinary_lines
#print axioms t05_erdos210_seven_lower_bound_all_lines_le_three
#print axioms t06_erdos210_seven_lower_bound_heavy_line_ge_four
#print axioms t07_erdos21_v20_complete_analytic_elimination
#print axioms t08_erdos21_v15_to_v19_mandatory_deg4_floor
#print axioms t09_erdos21_v19_extremal_n4_window
#print axioms t10_extraction_gym_10_dataset_zero_gap_and_gain
#print axioms t11_gate6_adjacent_mixed_hessian_exact_two
#print axioms t12_gate6_lock80_strictly_dominates_sub59

end Konu4Oqp23HesseErdos210AndExtractionGymSoundness
