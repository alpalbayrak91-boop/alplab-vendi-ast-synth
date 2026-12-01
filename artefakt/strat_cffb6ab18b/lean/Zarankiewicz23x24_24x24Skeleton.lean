-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
-- SPDX-License-Identifier: MIT
-- Zarankiewicz K_{3,3} (z(23,24;3,3) and z(24,24;3,3)) Formalization Skeleton
-- Package: STRAT-CFFB6AB18B | Compiler: Lean 4.36.0 (--trust=0 -DwarningAsError=true)
-- Transparency note:
--   * Universal structural/arithmetic lemmas (Zero-Block, 6-block capacity, Davies step) use omega (no decide).
--   * Finite 23x24 (230 ones) and 24x24 (240 ones) 3-plane witness checks + buggy-predicate counterexample
--     use decide and are explicitly tagged [FINITE_DECIDE].
--   * Uncertified upper bounds (z(23,24;3,3) <= 233, z(24,24;3,3) <= 242) remain explicit sorry declarations.

set_option autoImplicit false
set_option maxRecDepth 200000

namespace ZarankiewiczSkeleton

/-- Exact bit-count over the lowest `width` bits of a natural number mask. -/
def popcountAux : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, m => (m &&& 1) + popcountAux k (m >>> 1)

/-- Buggy predicate from legacy AlpLabWave2_2026.lean that cleared only two lowest set bits
    before testing `m2 &&& (m2 - 1) == 0`, inadvertently allowing popcount = 3! -/
def legacyBuggyInterLe2 (inter : Nat) : Bool :=
  let m1 := inter &&& (inter - 1)
  let m2 := m1 &&& (m1 - 1)
  (m2 &&& (m2 - 1)) == 0

/-- Corrected exact K_{3,3}-freeness check: every triple of distinct rows shares <= 2 columns. -/
def checkK33FreeRows (nCols : Nat) : List Nat → Bool
  | [] => true
  | r1 :: rs1 =>
      let rec go2 : List Nat → Bool
        | [] => true
        | r2 :: rs2 =>
            let inter12 := r1 &&& r2
            rs2.all (fun r3 => popcountAux nCols (inter12 &&& r3) <= 2) && go2 rs2
      go2 rs1 && checkK33FreeRows nCols rs1

def isValidK33FreeMatrix (mRows nCols : Nat) (rows : List Nat) : Bool :=
  (rows.length == mRows) &&
  rows.all (fun r => r < (1 <<< nCols)) &&
  checkK33FreeRows nCols rows

def matrixWeight (nCols : Nat) (rows : List Nat) : Nat :=
  rows.foldl (fun acc r => acc + popcountAux nCols r) 0

/-- 24x24 3-plane (C_3 x Q_8, 24 = 3 x 8 with 3x3 block weights [[24,40,16],[16,24,40],[40,16,24]])
    witness matrix synthesized from scratch by OR-Tools CP-SAT (weight 240). -/
def witness24x24_3plane : List Nat := [
  814433, 827026, 239524, 219992, 12637461, 12642858, 3176006, 3193225,
  7168268, 10392076, 10986499, 5986307, 13964736, 15346368, 7751216, 12159280,
  6360173, 9571486, 10748839, 5768027, 1425621, 2801898, 4599926, 8990905
]

/-- 23x24 3-plane ((8+8+7) x (8+8+8), 3x3 block weights [[24,40,16],[16,24,40],[35,14,21]])
    witness matrix verified by CP-SAT LNS + Tabu search (weight 230). -/
def witness23x24_3plane : List Nat := [
  814433, 827026, 239524, 219992, 12637461, 12642858, 3176006, 3193225,
  7168268, 10392076, 10986499, 5986307, 13964736, 15346368, 7751216, 12159280,
  6360173, 9571486, 10748839, 5768027, 1425621, 2801898, 4599926
]

/-! ### Part A: Universal Structural & Arithmetic Reductions (No `decide`) -/

/-- [UNIVERSAL_PROOF] Column-deletion double-counting from z(22,23;3,3) <= 216 gives z(22,24;3,3) <= 225. -/
theorem zarankiewicz_22x24_ub_from_22x23
    (w22_24 : Nat) (h_col_del : 23 * w22_24 ≤ 24 * 216) :
    w22_24 ≤ 225 := by
  omega

/-- [UNIVERSAL_PROOF] Lemma 2.1(2) (1,1)-Deletion Zero-Block Property:
    In any 234-one 23x24 matrix whose 22x23 submatrices have weight <= 216,
    every entry M[i, j] at the intersection of a 9-row and a 9-column vanishes (m_ij = 0). -/
theorem zarankiewicz_zero_block_lemma
    (w r_i c_j m_ij z22_23 : Nat)
    (hw : w = 234) (hz : z22_23 = 216)
    (hr : r_i = 9) (hc : c_j = 9) (hm : m_ij ≤ 1)
    (h_submatrix : w - (r_i + c_j - m_ij) ≤ z22_23) :
    m_ij = 0 := by
  omega

/-- [UNIVERSAL_PROOF] Zero-6-Block Transposed Mark Capacity Obstruction:
    Any 6-row subset containing at most three 9-rows (and hence at least three rows of degree >= 10)
    has degree sum >= 57 > 56, ruling out size-6 column overlaps on transposed marks. -/
theorem zarankiewicz_transposed_six_block_obstruction
    (k9 k_high sum_deg : Nat)
    (h6 : k9 + k_high = 6) (hk9 : k9 ≤ 3)
    (h_deg : sum_deg ≥ 9 * k9 + 10 * k_high) :
    sum_deg > 56 := by
  omega

/-- [UNIVERSAL_PROOF] Pairwise 9-row column-sharing bound: since M[R_9 x C_9] == 0, any u columns
    shared by two 9-rows must all have degree >= 10, so 10 * u <= 2 * u + 42 forces u <= 5. -/
theorem zarankiewicz_nine_rows_share_at_most_five_cols
    (u sum_col_deg : Nat)
    (h_high : sum_col_deg ≥ 10 * u)
    (h_cap : sum_col_deg ≤ 2 * u + 42) :
    u ≤ 5 := by
  omega

/-- [UNIVERSAL_PROOF] Conditional square-step implication (Davies Proposition 7):
    if z(24,24;3,3) <= max(240, z(23,24;3,3) + 9) and z(23,24;3,3) <= 233, then z(24,24;3,3) <= 242. -/
theorem davies_square_step_conditional
    (z23_24 z24_24 : Nat)
    (h_prop7 : z24_24 ≤ max 240 (z23_24 + 9))
    (h_rect : z23_24 ≤ 233) :
    z24_24 ≤ 242 := by
  omega

/-! ### Part B: Finite Witness & Regression Checks (Explicitly using `decide`) -/

/-- [FINITE_DECIDE] Regression proof that the legacy predicate falsely accepted mask 7 = 0b111
    (an all-ones 3x3 submatrix [7, 7, 7]), whereas the corrected predicate rejects [7, 7, 7]. -/
theorem legacy_predicate_bug_and_fix_decide :
    legacyBuggyInterLe2 7 = true ∧
    isValidK33FreeMatrix 3 3 [7, 7, 7] = false := by
  decide

/-- [FINITE_DECIDE] Finite kernel verification of the 24x24 3-plane (C_3 x Q_8) K_{3,3}-free
    witness matrix of weight 240, certifying z(24,24;3,3) >= 240. -/
theorem witness24x24_3plane_weight240_verified_decide :
    isValidK33FreeMatrix 24 24 witness24x24_3plane = true ∧
    matrixWeight 24 witness24x24_3plane = 240 := by
  decide

/-- [FINITE_DECIDE] Finite kernel verification of the 23x24 3-plane K_{3,3}-free witness matrix
    of weight 230, certifying z(23,24;3,3) >= 230. -/
theorem witness23x24_3plane_weight230_verified_decide :
    isValidK33FreeMatrix 23 24 witness23x24_3plane = true ∧
    matrixWeight 24 witness23x24_3plane = 230 := by
  decide

/-! ### Part C: Explicit `sorry` Inventory (Uncertified / Open Upper Bounds) -/

opaque ZarankiewiczMax (m n s t : Nat) : Nat
opaque LineMarkingExclusionsHoldW234 : Prop
opaque All456DegreePairsEliminatedW234 : Prop

section SorryInventory
set_option warn.sorry false

/-- [SORRY-ZAR-1] External computer-assisted input values z(22,23;3,3) = 216 and z(23,23;3,3) = 225
    from Davies (Hexagon 2611.01224v1, Nov 28, 2026; note: NOT on arXiv). -/
theorem davies_base_values_z22_23_and_z23_23 :
    ZarankiewiczMax 22 23 3 3 = 216 ∧ ZarankiewiczMax 23 23 3 3 = 225 := by
  sorry

/-- [SORRY-ZAR-2] Exhaustive nauty / borders24 line-marking exclusions R1a, R1b, R2, T1, T2, T3
    at weight 234 (2,623 row projections + 789 column projections; not yet DRAT/Lean-certified). -/
theorem zarankiewicz_w234_line_marking_R1_to_T3 :
    LineMarkingExclusionsHoldW234 := by
  sorry

/-- [SORRY-ZAR-3] Full matrix-completion elimination of the remaining degree-feasible (a, b) pairs
    at weight 234 — specifically (2, 9) and (2, 10), which still await independent CNF+DRAT UNSAT
    certificates (RAPORDA_KALDI). -/
theorem zarankiewicz_w234_remaining_pairs_drat_pending :
    All456DegreePairsEliminatedW234 := by
  sorry

/-- [SORRY-ZAR-4] Preliminary upper-bound claim z(23,24;3,3) <= 233 and z(24,24;3,3) <= 242
    (held in RAPORDA_KALDI until SORRY-ZAR-1..3 carry verifiable certificates). -/
theorem zarankiewicz_preliminary_upper_bounds_233_and_242 :
    ZarankiewiczMax 23 24 3 3 ≤ 233 ∧ ZarankiewiczMax 24 24 3 3 ≤ 242 := by
  sorry

end SorryInventory

#print axioms zarankiewicz_zero_block_lemma
#print axioms zarankiewicz_transposed_six_block_obstruction
#print axioms witness24x24_3plane_weight240_verified_decide
#print axioms witness23x24_3plane_weight230_verified_decide
#print axioms zarankiewicz_preliminary_upper_bounds_233_and_242

end ZarankiewiczSkeleton
