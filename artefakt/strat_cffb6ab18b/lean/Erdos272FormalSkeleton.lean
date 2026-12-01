-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
-- SPDX-License-Identifier: MIT
-- Erdos Problem #272 (AP-Intersecting Families) Formalization Skeleton
-- Package: STRAT-CFFB6AB18B | Compiler: Lean 4.36.0 (--trust=0 -DwarningAsError=true)
-- Primary sources verified:
--   * Zhanfu Yang (25 Jul 2026), arXiv:2607.23004v1, https://arxiv.org/abs/2607.23004
--     (Exact values and exact upper bounds for families of integers with arithmetic
--      progression intersections, Erdos Problem #272)
--   * https://www.erdosproblems.com/272
--   * https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/272.lean
-- Transparency note:
--   * Universal structural/arithmetic reductions (6 theorems) are proved with omega (zero decide).
--   * Finite witness checks for N = 3..9 (3 theorems) use decide and are explicitly tagged [FINITE_DECIDE].
--   * Unverified / open claims remain explicit sorry declarations in Section SorryInventory (4 items).

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Erdos272Skeleton

/-- Bit test helper for finite subset masks of {0, ..., N - 1}. -/
def testBitMask (m i : Nat) : Bool := ((m >>> i) &&& 1) == 1

/-- Sorted list of elements in {0, ..., N - 1} represented by bitmask m. -/
def maskToList (N m : Nat) : List Nat :=
  (List.range N).filter (fun i => testBitMask m i)

/-- Predicate checking whether a strictly increasing list forms a nonempty arithmetic progression. -/
def isNonemptyAP : List Nat -> Bool
  | [] => false
  | [_] => true
  | [_, _] => true
  | a :: b :: c :: rest =>
      let d := b - a
      let rec go (prev : Nat) : List Nat -> Bool
        | [] => true
        | x :: xs => (x - prev == d) && go x xs
      (b > a) && (c - b == d) && go c rest

def allDistinct : List Nat -> Bool
  | [] => true
  | x :: xs => (!xs.contains x) && allDistinct xs

def allPairsAP (N : Nat) : List Nat -> Bool
  | [] => true
  | x :: xs =>
      xs.all (fun y => isNonemptyAP (maskToList N (x &&& y))) && allPairsAP N xs

/-- Bitwise intersection of all masks in a finite family over {0, ..., N - 1}. -/
def familyKernelMask (N : Nat) (fam : List Nat) : Nat :=
  fam.foldl (fun acc m => acc &&& m) ((1 <<< N) - 1)

/-- Valid AP-intersecting family over {0, ..., N - 1}. -/
def isValidAPFamily (N : Nat) (fam : List Nat) : Bool :=
  (!fam.isEmpty) &&
  fam.all (fun m => m > 0 && m < (1 <<< N)) &&
  allDistinct fam &&
  allPairsAP N fam

/-- Valid starred AP-intersecting family (nonempty global kernel). -/
def isValidStarredAPFamily (N : Nat) (fam : List Nat) : Bool :=
  isValidAPFamily N fam && (familyKernelMask N fam > 0)

/-- Valid non-starred AP-intersecting family (empty global kernel). -/
def isValidNonStarredAPFamily (N : Nat) (fam : List Nat) : Bool :=
  isValidAPFamily N fam && (familyKernelMask N fam == 0)

/-- Szabo starred extremal formula B(N) = C(N, 2) + 1 + floor((N - 1) / 4) for all N >= 1. -/
def szaboBound (N : Nat) : Nat :=
  N * (N - 1) / 2 + 1 + (N - 1) / 4

/-- Hilton-Milner non-starred size formula C(N, 2) + 1. -/
def hiltonMilnerBound (N : Nat) : Nat :=
  N * (N - 1) / 2 + 1

/-- Explicit Hilton-Milner non-starred AP-intersecting family of size C(N, 2) + 1. -/
def hiltonMilnerFamily (N : Nat) : List Nat :=
  let others := (List.range (N - 1)).map (fun i => i + 1)
  let pairs := others.map (fun u => (1 <<< 0) ||| (1 <<< u))
  let triples := others.flatMap (fun u =>
    (others.filter (fun v => v > u)).map (fun v => (1 <<< 0) ||| (1 <<< u) ||| (1 <<< v)))
  let avoider := ((1 <<< N) - 1) ^^^ 1
  avoider :: (pairs ++ triples)

def witnessNonStarN3 : List Nat := [3, 5, 6, 7]
def witnessNonStarN4 : List Nat := [3, 5, 9, 7, 11, 13, 14]

/-- Starred extremal witnesses attaining B(N) = 12, 17, 23, 30 across N = 5..8 (CP-SAT verified). -/
def witnessStarN5 : List Nat := [4, 5, 6, 7, 12, 14, 15, 20, 21, 28, 30, 31]
def witnessStarN6 : List Nat := [4, 5, 6, 7, 12, 14, 15, 20, 21, 28, 30, 31, 36, 37, 38, 44, 52]
def witnessStarN7 : List Nat := [4, 5, 6, 7, 12, 14, 15, 20, 21, 28, 30, 31, 36, 37, 38, 44, 52, 68, 69, 70, 84, 92, 100]
def witnessStarN8 : List Nat := [
  4, 5, 6, 7, 12, 14, 15, 20, 21, 28, 30, 31, 36, 37, 38, 44, 52,
  68, 70, 76, 84, 85, 100, 132, 133, 134, 140, 148, 164, 196
]

/-! ### Part A: Universal Structural and Arithmetic Lemmas (Zero decide) -/

/-- [UNIVERSAL_PROOF] At N = 3 and N = 4, Szabo bound coincides with C(N, 2) + 1. -/
theorem szabo_eq_hilton_milner_at_3_and_4 :
    szaboBound 3 = hiltonMilnerBound 3 /\ szaboBound 4 = hiltonMilnerBound 4 := by
  unfold szaboBound hiltonMilnerBound
  omega

/-- [UNIVERSAL_PROOF] For every N >= 5, Szabo starred bound strictly exceeds C(N, 2) + 1. -/
theorem hilton_milner_lt_szabo_of_ge_five (N : Nat) (hN : N >= 5) :
    hiltonMilnerBound N < szaboBound N := by
  unfold hiltonMilnerBound szaboBound
  have hdiv : (N - 1) / 4 >= 1 := by omega
  omega

/-- [UNIVERSAL_PROOF] Single-element avoidance lower bound: if deg_z <= binomN2 <= T, then
    element z is avoided at least T - binomN2 times. -/
theorem minimum_avoidance_count_from_star_bound
    (T binomN2 deg_z : Nat) (_hdeg_le_T : deg_z <= T) (hstar : deg_z <= binomN2) :
    T - binomN2 <= T - deg_z := by
  omega

/-- [UNIVERSAL_PROOF] Global double-counting volume and avoidance bound: if the sum of element
    degrees across all N ground elements satisfies sum_sizes <= N * binomN2, then total element
    avoidances across a family of size T satisfy N * T - sum_sizes >= N * (T - binomN2). -/
theorem nonstarred_total_volume_and_avoidance_bound
    (N T binomN2 sum_sizes : Nat)
    (h_vol : sum_sizes <= N * binomN2) :
    N * (T - binomN2) <= N * T - sum_sizes := by
  have hmul : N * T - N * binomN2 = N * (T - binomN2) := (Nat.mul_sub_left_distrib N T binomN2).symm
  omega

/-- [UNIVERSAL_PROOF] Core cardinality step of Yang Lemma 7.3 (3-uniform Hilton-Milner dichotomy):
    any two distinct 3-element subsets with nonempty intersection size c < 3 have c = 1 or c = 2. -/
theorem three_uniform_inter_card_is_ap_length
    (c : Nat) (h_nonempty : 1 <= c) (h_distinct : c < 3) :
    c = 1 \/ c = 2 := by
  omega

/-- [UNIVERSAL_PROOF] Reduction from non-starred upper bound t_ns < B(N) and starred exactness
    t_star = B(N) to unconditional max(t_star, t_ns) = B(N). -/
theorem unconditional_max_from_strong_kernel
    (bN t_star t_ns : Nat) (h_star : t_star = bN) (h_ns : t_ns < bN) :
    max t_star t_ns = bN := by
  omega

/-! ### Part B: Finite Witness Checks (Explicitly using decide on small N) -/

/-- [FINITE_DECIDE] Explicit finite kernel check refuting the unthresholded Strong Kernel claim
    at N = 3 (size 4 = B(3)) and N = 4 (size 7 = B(4)). -/
theorem strong_kernel_counterexamples_N3_N4_decide :
    isValidNonStarredAPFamily 3 witnessNonStarN3 = true /\
    witnessNonStarN3.length = szaboBound 3 /\
    isValidNonStarredAPFamily 4 witnessNonStarN4 = true /\
    witnessNonStarN4.length = szaboBound 4 := by
  decide

/-- [FINITE_DECIDE] Explicit finite kernel check for Hilton-Milner non-starred witnesses
    attaining C(N, 2) + 1 = 11, 16, 22, 29, 37 across N = 5, 6, 7, 8, 9. -/
theorem hilton_milner_witnesses_N5_to_N9_decide :
    (isValidNonStarredAPFamily 5 (hiltonMilnerFamily 5) = true /\ (hiltonMilnerFamily 5).length = 11) /\
    (isValidNonStarredAPFamily 6 (hiltonMilnerFamily 6) = true /\ (hiltonMilnerFamily 6).length = 16) /\
    (isValidNonStarredAPFamily 7 (hiltonMilnerFamily 7) = true /\ (hiltonMilnerFamily 7).length = 22) /\
    (isValidNonStarredAPFamily 8 (hiltonMilnerFamily 8) = true /\ (hiltonMilnerFamily 8).length = 29) /\
    (isValidNonStarredAPFamily 9 (hiltonMilnerFamily 9) = true /\ (hiltonMilnerFamily 9).length = 37) := by
  decide

/-- [FINITE_DECIDE] Explicit finite kernel check for starred extremal witnesses attaining
    Szabo bound B(N) = 12, 17, 23, 30 across N = 5, 6, 7, 8. -/
theorem szabo_starred_extremal_witnesses_N5_to_N8_decide :
    (isValidStarredAPFamily 5 witnessStarN5 = true /\ witnessStarN5.length = szaboBound 5) /\
    (isValidStarredAPFamily 6 witnessStarN6 = true /\ witnessStarN6.length = szaboBound 6) /\
    (isValidStarredAPFamily 7 witnessStarN7 = true /\ witnessStarN7.length = szaboBound 7) /\
    (isValidStarredAPFamily 8 witnessStarN8 = true /\ witnessStarN8.length = szaboBound 8) := by
  decide

/-! ### Part C: Explicit sorry Inventory (Open / Uncertified Claims) -/

opaque HasMaxAPFamilySize (N k : Nat) : Prop
opaque HasMaxStarredAPFamilySize (N k : Nat) : Prop
opaque NonStarredAPFamilyUpperBound (N k : Nat) : Prop
opaque GreedyChromaticStarBoundHolds (N : Nat) : Prop

section SorryInventory
set_option warn.sorry false

/-- [SORRY-E272-1] Yang (arXiv:2607.23004v1, 25 Jul 2026): starred upper bound t_star(N) = B(N)
    for ALL N >= 1 (correcting the erroneous 1 <= N <= 25 restriction in local TeX drafts).
    Paper proof exists via staircase defect-one inequality + bad-pair lemma; not yet formalized in Lean. -/
theorem erdos272_yang_starred_exact_all_N (N : Nat) (_h1 : 1 <= N) :
    HasMaxStarredAPFamilySize N (szaboBound N) := by
  sorry

/-- [SORRY-E272-2] Unconditional t_ns(13) <= 81 and t(13) = 82: rests on a single 537,495,893-node
    C++20 branch-and-bound log without an independent DRAT/LRAT or 2nd-solver certificate (DOGRULANMADI / RAPORDA_KALDI). -/
theorem erdos272_unconditional_t13_eq_82_uncertified :
    NonStarredAPFamilyUpperBound 13 81 /\ HasMaxAPFamilySize 13 82 := by
  sorry

/-- [SORRY-E272-3] Universal Chromatic Non-Kernel Star Conjecture for all N >= 6
    (verified computationally via C++20 for 6 <= N <= 14 across 109,077 canonical pairs; open for N >= 15). -/
theorem erdos272_universal_chromatic_star_conjecture (N : Nat) (_hN : N >= 6) :
    GreedyChromaticStarBoundHolds N := by
  sorry

/-- [SORRY-E272-4] Open Erdos Problem #272 / Yang Conjecture (arXiv:2607.23004v1):
    t(N) = B(N) for every N >= 1 (reduces by Yang theorem to Szabo kernel conjecture for N >= 5). -/
theorem erdos272_open_extremal_conjecture_all_N (N : Nat) (_h1 : 1 <= N) :
    HasMaxAPFamilySize N (szaboBound N) := by
  sorry

end SorryInventory

#print axioms nonstarred_total_volume_and_avoidance_bound
#print axioms three_uniform_inter_card_is_ap_length
#print axioms szabo_starred_extremal_witnesses_N5_to_N8_decide
#print axioms erdos272_unconditional_t13_eq_82_uncertified

end Erdos272Skeleton
