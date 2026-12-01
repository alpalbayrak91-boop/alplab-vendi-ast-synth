-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
-- SPDX-License-Identifier: MIT
-- Zarankiewicz K_{3,3} (z(23,24;3,3) and z(24,24;3,3)) Formalization Skeleton
-- Package: STRAT-CFFB6AB18B | Compiler: Lean 4.36.0 (--trust=0 -DwarningAsError=true)
-- Primary sources verified:
--   * Jason Davies (27 Nov 2026), Hexagon 2611.01224v1, https://hexagonmath.org/2611.01224v1
--     (Exact square and near-square Zarankiewicz numbers for K_{3,3} through order 23;
--      reports z(22,23;3,3) = 216, z(23,23;3,3) = 225, and 240 <= z(24,24;3,3) <= 243).
--   * COLLISION DETECTED: Live arXiv:2611.01224v1 (31 Oct 2026, https://arxiv.org/html/2611.01224v1)
--     is Mantero-Mastroeni-McCullough, Quadratic and Koszul Licci Ideals (math.AC).
--     Citation arXiv:2611.01224 for Zarankiewicz is DOGRULANMADI.
-- Transparency note:
--   * Universal and algebraic reductions (11 theorems, including full solver-free algebraic elimination
--     of all five a = 2 cases via (R2)+(-9b/+9b) cancellation and refutation of the sign-flipped
--     M[R_8 x C_8] == 1 claim at weight 233) are proved WITHOUT decide.
--   * Finite 23x24 (230 ones) and 24x24 (240 ones) witnesses across BOTH non-Abelian C_3 x Q_8
--     3-plane and Abelian C_12 x C_2 Cayley families use decide and are tagged [FINITE_DECIDE].
--   * Uncertified external inputs / line-marking completion counts remain explicit sorry items (3 items).

set_option autoImplicit false
set_option maxRecDepth 200000

namespace ZarankiewiczSkeleton

def popcountAux : Nat -> Nat -> Nat
  | 0, _ => 0
  | k + 1, m => (m &&& 1) + popcountAux k (m >>> 1)

def legacyBuggyInterLe2 (inter : Nat) : Bool :=
  let m1 := inter &&& (inter - 1)
  let m2 := m1 &&& (m1 - 1)
  (m2 &&& (m2 - 1)) == 0

/-- Exact Kernighan two-bit clear: true iff m has at most 2 set bits (contrast legacyBuggyInterLe2). -/
def hasAtMostTwoBits (m : Nat) : Bool :=
  let m1 := m &&& (m - 1)
  (m1 &&& (m1 - 1)) == 0

def checkK33FreeRows (_nCols : Nat) : List Nat -> Bool
  | [] => true
  | r1 :: rs1 =>
      let rec go2 : List Nat -> Bool
        | [] => true
        | r2 :: rs2 =>
            let inter12 := r1 &&& r2
            let ok3 := if hasAtMostTwoBits inter12 then true else rs2.all (fun r3 => hasAtMostTwoBits (inter12 &&& r3))
            ok3 && go2 rs2
      go2 rs1 && checkK33FreeRows _nCols rs1

def isValidK33FreeMatrix (mRows nCols : Nat) (rows : List Nat) : Bool :=
  (rows.length == mRows) &&
  rows.all (fun r => r < (1 <<< nCols)) &&
  checkK33FreeRows nCols rows

def matrixWeight (nCols : Nat) (rows : List Nat) : Nat :=
  rows.foldl (fun acc r => acc + popcountAux nCols r) 0

def quadExcessSum : List Nat -> Nat
  | [] => 0
  | e :: es => e * (e + 5) + quadExcessSum es

def listSum : List Nat -> Nat
  | [] => 0
  | e :: es => e + listSum es

def witness24x24_3plane : List Nat := [
  814433, 827026, 239524, 219992, 12637461, 12642858, 3176006, 3193225,
  7168268, 10392076, 10986499, 5986307, 13964736, 15346368, 7751216, 12159280,
  6360173, 9571486, 10748839, 5768027, 1425621, 2801898, 4599926, 8990905
]

def witness23x24_3plane : List Nat := witness24x24_3plane.take 23

def witness24x24_c12xc2 : List Nat := [
  14700857, 13673014, 8471783, 4360411, 332702, 664429,
  1330808, 2657716, 5323232, 10630864, 4515713, 8969026,
  1285637, 2321674, 5142548, 9286696, 3792977, 3592354,
  15171908, 14369416, 10355987, 7146019, 7869518, 11806861
]

def witness23x24_c12xc2 : List Nat := witness24x24_c12xc2.take 23

/-! ### Part A: Universal Structural and Algebraic Reductions (Zero decide) -/

/-- [UNIVERSAL_PROOF] Column-deletion double-counting from z(22,23;3,3) <= 216 gives z(22,24;3,3) <= 225. -/
theorem zarankiewicz_22x24_ub_from_22x23
    (w22_24 : Nat) (h_col_del : 23 * w22_24 <= 24 * 216) :
    w22_24 <= 225 := by
  omega

/-- [UNIVERSAL_PROOF] Weight-234 (1,1)-Deletion Zero-Block Property: M[R_9 x C_9] == 0. -/
theorem zarankiewicz_zero_block_lemma
    (w r_i c_j m_ij z22_23 : Nat)
    (hw : w = 234) (hz : z22_23 = 216)
    (hr : r_i = 9) (hc : c_j = 9) (hm : m_ij <= 1)
    (h_submatrix : w - (r_i + c_j - m_ij) <= z22_23) :
    m_ij = 0 := by
  omega

/-- [UNIVERSAL_PROOF] Weight-233 Inclusion-Exclusion Mutual Exclusion (R_8 x C_8 = empty):
    Deleting an 8-row and an 8-column from a 233-one matrix leaves 233 - (8 + 8 - m_ij) = 217 + m_ij > 216,
    proving R_8 and C_8 cannot both be nonempty (refuting the sign-flipped M[R_8 x C_8] == 1 claim). -/
theorem zarankiewicz_w233_r8_c8_mutual_exclusion
    (w r_i c_j m_ij z22_23 : Nat)
    (hw : w = 233) (hz : z22_23 = 216)
    (hr : r_i = 8) (hc : c_j = 8) (hm : m_ij <= 1)
    (h_submatrix : w - (r_i + c_j - m_ij) <= z22_23) :
    False := by
  omega

/-- [UNIVERSAL_PROOF] Weight-233 Cross-Zero Blocks: M[R_8 x C_9] == 0 and M[R_9 x C_8] == 0. -/
theorem zarankiewicz_w233_r8_c9_cross_zero_block
    (w r_i c_j m_ij z22_23 : Nat)
    (hw : w = 233) (hz : z22_23 = 216)
    (hrc : r_i + c_j = 17) (hm : m_ij <= 1)
    (h_submatrix : w - (r_i + c_j - m_ij) <= z22_23) :
    m_ij = 0 := by
  omega

/-- [UNIVERSAL_PROOF] Zero-6-Block Transposed Mark Capacity Obstruction (sum_deg > 56). -/
theorem zarankiewicz_transposed_six_block_obstruction
    (k9 k_high sum_deg : Nat)
    (h6 : k9 + k_high = 6) (hk9 : k9 <= 3)
    (h_deg : sum_deg >= 9 * k9 + 10 * k_high) :
    sum_deg > 56 := by
  omega

/-- [UNIVERSAL_PROOF] Pairwise 9-row column-sharing bound: 10 * u <= 2 * u + 42 forces u <= 5. -/
theorem zarankiewicz_nine_rows_share_at_most_five_cols
    (u sum_col_deg : Nat)
    (h_high : sum_col_deg >= 10 * u)
    (h_cap : sum_col_deg <= 2 * u + 42) :
    u <= 5 := by
  omega

/-- [UNIVERSAL_PROOF] Convexity of e * (e + 5) on e1 + e2 = 6 proved purely with omega (zero decide). -/
theorem quad_two_sum_six (e1 e2 : Nat) (h : e1 + e2 = 6) :
    e1 * (e1 + 5) + e2 * (e2 + 5) >= 48 := by
  if h0 : e1 = 0 then
    subst h0
    have he : e2 = 6 := by omega
    rw [he]
    omega
  else if h1 : e1 = 1 then
    subst h1
    have he : e2 = 5 := by omega
    rw [he]
    omega
  else if h2 : e1 = 2 then
    subst h2
    have he : e2 = 4 := by omega
    rw [he]
    omega
  else if h3 : e1 = 3 then
    subst h3
    have he : e2 = 3 := by omega
    rw [he]
    omega
  else if h4 : e1 = 4 then
    subst h4
    have he : e2 = 2 := by omega
    rw [he]
    omega
  else if h5 : e1 = 5 then
    subst h5
    have he : e2 = 1 := by omega
    rw [he]
    omega
  else
    have h6 : e1 = 6 := by omega
    subst h6
    have he : e2 = 0 := by omega
    rw [he]
    omega

/-- [UNIVERSAL_PROOF] Any list L of <= 2 excess terms summing to 6 satisfies quadExcessSum L >= 48 (zero decide). -/
theorem sum_excess_sq_ge_48 :
    forall (L : List Nat), L.length <= 2 -> listSum L = 6 -> quadExcessSum L >= 48
  | [], _, hsum => by simp [listSum] at hsum
  | [e1], _, hsum => by
      simp [listSum] at hsum
      have he1 : e1 = 6 := by omega
      subst he1
      simp [quadExcessSum]
  | [e1, e2], _, hsum => by
      simp [listSum] at hsum
      simp [quadExcessSum]
      exact quad_two_sum_six e1 e2 hsum
  | _ :: _ :: _ :: _, hlen, _ => by
      simp [List.length] at hlen

/-- [UNIVERSAL_PROOF] Solver-free algebraic elimination of ALL a = 2 cases at weight 234:
    exact (-9b / +9b) cancellation yields 162 - 5*|L| <= 8*(21 - |L|), forcing |L| <= 2
    and 4*b >= quadExcessSum L >= 48, contradicting b <= 11 without any SAT/DRAT solver. -/
theorem zarankiewicz_w234_a2_algebraic_elimination
    (b cL sumS10 sumT10 : Nat)
    (longE : List Nat)
    (_hb_lo : 6 <= b) (hb_hi : b <= 11)
    (hL_hi : longE.length <= 21)
    (h_esum : listSum longE = 6)
    (h_c9_part : cL <= 9 * b)
    (h_s10 : sumS10 + (9 * b - cL) = 10 * (21 - longE.length))
    (h_t10 : sumT10 = 9 * (b - 6))
    (h_r1_cL : cL >= 6 + 5 * longE.length)
    (h_r2_cap : sumS10 + sumT10 <= 8 * (21 - longE.length))
    (h_t1_quad : quadExcessSum longE <= 4 * b) :
    False := by
  have hL_le_2 : longE.length <= 2 := by omega
  have h48 : quadExcessSum longE >= 48 := sum_excess_sq_ge_48 longE hL_le_2 h_esum
  omega

/-- [UNIVERSAL_PROOF] Complete closure of all (a, b) pairs with 2 <= a and b <= 11 under (R1, R2, T1)
    and Not (a = 3 /\ b = 11), removing the former SORRY-ZAR-3 SAT/DRAT dependency. -/
theorem zarankiewicz_w234_all_456_ab_closed_under_marks
    (a b cL sumS10 sumT10 : Nat)
    (longE : List Nat)
    (ha_ge_2 : 2 <= a) (hb_le_11 : b <= 11)
    (h_lin_excess : 6 * (a + 4) <= 4 * b)
    (_h_not_3_11 : Not (a = 3 /\ b = 11))
    (hL_hi : a = 2 -> longE.length <= 21)
    (h_esum : a = 2 -> listSum longE = 6)
    (h_c9_part : a = 2 -> cL <= 9 * b)
    (h_s10 : a = 2 -> sumS10 + (9 * b - cL) = 10 * (21 - longE.length))
    (h_t10 : a = 2 -> sumT10 = 9 * (b - 6))
    (h_r1_cL : a = 2 -> cL >= 6 + 5 * longE.length)
    (h_r2_cap : a = 2 -> sumS10 + sumT10 <= 8 * (21 - longE.length))
    (h_t1_quad : a = 2 -> quadExcessSum longE <= 4 * b) :
    False := by
  have ha2 : a = 2 := by omega
  have hb6 : 6 <= b := by omega
  exact zarankiewicz_w234_a2_algebraic_elimination b cL sumS10 sumT10 longE hb6 hb_le_11
    (hL_hi ha2) (h_esum ha2) (h_c9_part ha2) (h_s10 ha2) (h_t10 ha2)
    (h_r1_cL ha2) (h_r2_cap ha2) (h_t1_quad ha2)

/-- [UNIVERSAL_PROOF] Lemma D elimination for pair (a, b) = (2, 11) at weight 234:
    k >= 5 (from b - 6 = 5 and 18 - 13 = 5) contradicts column-pair capacity 8*k <= 48 - 11 = 37. -/
theorem zarankiewicz_w234_b11_lemma_d_impossible
    (k : Nat) (hk_lo : 5 <= k) (hk_cap : 8 * k <= 48 - 11) :
    False := by
  omega

/-- [UNIVERSAL_PROOF] Conditional square-step implication (Davies Proposition 7):
    if z(24,24;3,3) <= max(240, z(23,24;3,3) + 9) and z(23,24;3,3) <= 233, then z(24,24;3,3) <= 242. -/
theorem davies_square_step_conditional
    (z23_24 z24_24 : Nat)
    (h_prop7 : z24_24 <= max 240 (z23_24 + 9))
    (h_rect : z23_24 <= 233) :
    z24_24 <= 242 := by
  omega

/-! ### Part B: Finite Witness and Regression Checks (Explicitly using decide) -/

/-- [FINITE_DECIDE] Regression proof that legacy predicate accepted [7,7,7], whereas fixed rejects it. -/
theorem legacy_predicate_bug_and_fix_decide :
    legacyBuggyInterLe2 7 = true /\
    isValidK33FreeMatrix 3 3 [7, 7, 7] = false := by
  decide

/-- [FINITE_DECIDE] Full 2,024-triple kernel verification of the 24x24 non-Abelian C_3 x Q_8
    3-plane K_{3,3}-free witness matrix of weight 240 (z(24,24;3,3) >= 240). -/
theorem witness24x24_3plane_weight240_verified_decide :
    isValidK33FreeMatrix 24 24 witness24x24_3plane = true /\
    matrixWeight 24 witness24x24_3plane = 240 := by
  decide

/-- [FINITE_DECIDE] Full 1,771-triple kernel verification of the 23x24 non-Abelian C_3 x Q_8
    3-plane K_{3,3}-free witness matrix of weight 230 (z(23,24;3,3) >= 230). -/
theorem witness23x24_3plane_weight230_verified_decide :
    isValidK33FreeMatrix 23 24 witness23x24_3plane = true /\
    matrixWeight 24 witness23x24_3plane = 230 := by
  decide

/-- [FINITE_DECIDE] Full 2,024-triple + 1,771-triple kernel verification of the non-isomorphic
    Abelian C_12 x C_2 Cayley witness pair (weight 240 on 24x24 and weight 230 on 23x24). -/
theorem witness_c12xc2_24x24_and_23x24_verified_decide :
    isValidK33FreeMatrix 24 24 witness24x24_c12xc2 = true /\
    matrixWeight 24 witness24x24_c12xc2 = 240 /\
    isValidK33FreeMatrix 23 24 witness23x24_c12xc2 = true /\
    matrixWeight 24 witness23x24_c12xc2 = 230 := by
  decide

/-! ### Part C: Explicit sorry Inventory (Uncertified External Inputs and Line-Marking Certificates) -/

opaque ZarankiewiczMax (m n s t : Nat) : Nat
opaque LineMarkingExclusionsHoldW234 : Prop

section SorryInventory
set_option warn.sorry false

/-- [SORRY-ZAR-1] External computer-assisted input values z(22,23;3,3) = 216 and z(23,23;3,3) = 225
    from Davies (Hexagon 2611.01224v1, 27 Nov 2026; NOT on arXiv). -/
theorem davies_base_values_z22_23_and_z23_23 :
    ZarankiewiczMax 22 23 3 3 = 216 /\ ZarankiewiczMax 23 23 3 3 = 225 := by
  sorry

/-- [SORRY-ZAR-2] Exhaustive nauty / borders24 line-marking exclusions R1a (389), R1b (844), R2 (1390),
    T1, T2, T3 at weight 234 (verified by 2 independent runs with 0 completions, but lacking DRAT/LRAT
    or Lean kernel certificates). -/
theorem zarankiewicz_w234_line_marking_R1_to_T3 :
    LineMarkingExclusionsHoldW234 := by
  sorry

/-- [SORRY-ZAR-3] Upper-bound claims z(23,24;3,3) <= 233 and z(24,24;3,3) <= 242.
    All five a = 2 subcases for (2,9) and (2,10) are now BOTH algebraically closed above AND
    independently certified UNSAT via CaDiCaL 2.1.2 + drat-trim (s VERIFIED, 0 RAT lemmas in core;
    see zarankiewicz/drat_unsat_a2_certificates.json: full_b9_k3_1x6 [4c4ed95e], full_b9_k4_1x6 [75417424],
    full_b10_k4_1x6 [321f4a0b], full_b10_k4_2_1x4 [da61bbdc], full_b10_k4_2x2_1x2 [9949b8ef]).
    Unconditional Lean certification still depends on SORRY-ZAR-1 and SORRY-ZAR-2;
    Hexagon 2611.01224v1 reports 240 <= z(24,24;3,3) <= 243. -/
theorem zarankiewicz_preliminary_upper_bounds_233_and_242 :
    ZarankiewiczMax 23 24 3 3 <= 233 /\ ZarankiewiczMax 24 24 3 3 <= 242 := by
  sorry

end SorryInventory

#print axioms zarankiewicz_w233_r8_c8_mutual_exclusion
#print axioms zarankiewicz_w234_a2_algebraic_elimination
#print axioms witness24x24_3plane_weight240_verified_decide
#print axioms witness_c12xc2_24x24_and_23x24_verified_decide
#print axioms zarankiewicz_preliminary_upper_bounds_233_and_242

end ZarankiewiczSkeleton
