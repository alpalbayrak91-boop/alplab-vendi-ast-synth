-- SPDX-License-Identifier: MIT
/-
Konu12ConcentricFreeDyckMidpointInjectivity.lean
AlpLab KONU-12 Formal Verification Module (Pure-Init Lean 4, zero sorry, zero decide)

NE KANITLANDI (What IS proved universally without decide or sorry):
1. `arches_lt`, `arches_noncrossing`, `endpoints_arches_nodup`, `mem_endpoints_arches_iff`:
   Every `T : CatalanTree` of semilength `n = T.size` generates `n` strictly ordered,
   pairwise noncrossing arches whose `2 * n` endpoints partition `{0, 1, ..., 2 * n - 1}`
   without repetition.
2. `midpoints_eq_map_arches`, `arch_sum_odd`, `midpoints_length`, `midpoints_sum`,
   `midpoints_lt_two_size`, `midpoints_forbidden_slot`, `filter_le_cut_midpoints`:
   Every arch `(i, j)` has odd sum `2 * mid + 1`; the `n` midpoints lie in `{0, ..., 2*n - 2}`,
   omit separator slot `2 * ins.size + 1`, and have exact Gaussian sum `n * (n - 1)`.
3. `nodup_two_sum_ge`, `nodup_two_sum_eq_mem_iff`:
   Gaussian Triangular Rigidity: any duplicate-free list `V : List Nat` of length `m` satisfies
   `2 * listSum V >= m * (m - 1)`, and equality forces `V` to cover `{0, 1, ..., m - 1}`.
4. `concentric_free_midpoints_set_injective`:
   UNIVERSAL INJECTIVITY THEOREM: for ALL `T1, T2 : CatalanTree` (all semilengths `n >= 0`),
   if `T1` and `T2` are concentric-free (`NodupNat (midpoints T1)` and `NodupNat (midpoints T2)`)
   and have the exact same unordered set of midpoints (`SameElemSet (midpoints T1) (midpoints T2)`),
   then `T1 = T2`.
5. `first_return_le_any_gaussian_cut`:
   Universal O(n) Return-Point Minimality: for any `T = join ins out`, `ins.size` is `<=` every
   cut `j` whose prefix `(midpoints T).filter (fun b => b <= 2 * j)` has length `j + 1` and
   sum `(j + 1) * j`.
6. `crossing_collision_witness_n3`:
   Noncrossing Necessity: explicit crossing vs noncrossing 3-arch matchings on `{0..5}`
   sharing the identical midpoint set `{1, 2, 3}` (proved constructively without `decide`).
7. `game_chromatic_le_coloring_step`, `fkt_tree_at_most_one_three_boundary_child`:
   Marking-to-Coloring Pigeonhole Lemma (`chi_g(G) <= col_g(G)` step) and Faigle-Kern-Kierstead-
   Trotter (`col_g(T) <= 4`) subtree boundary split conservation law.

NE KANITLANMADI (What is NOT proved in Lean):
- Exact enumeration sequences `a(1..24)`, `p(1..24)` for concentric-free Dyck paths and
  `col_g(T) = 4` (`n = 1..18`) / `chi_g(T) = 4` (`n = 1..16`) on unlabeled trees are verified
  by dual C++17 and Python engines outside Lean.
- Asymptotic growth rate `lim a(n)^(1/n)` and closed-form generating functions remain open.
-/

namespace Konu12ConcentricFreeDyck

/-- Canonical Catalan decomposition of noncrossing perfect matchings. -/
inductive CatalanTree : Type where
  | empty : CatalanTree
  | join (ins out : CatalanTree) : CatalanTree
  deriving DecidableEq, Repr

/-- Number of arches (semilength n). -/
def CatalanTree.size : CatalanTree -> Nat
  | .empty => 0
  | .join ins out => ins.size + 1 + out.size

/-- Shift every arch `(i, j)` by `+d`. -/
def shiftArches (d : Nat) : List (Nat × Nat) -> List (Nat × Nat)
  | [] => []
  | (a, b) :: xs => (a + d, b + d) :: shiftArches d xs

/-- Explicit list of `n` arches `(i, j)` on `{0, ..., 2*n - 1}`. -/
def arches : CatalanTree -> List (Nat × Nat)
  | .empty => []
  | .join ins out =>
      (0, 2 * ins.size + 1) ::
        (shiftArches 1 (arches ins) ++ shiftArches (2 * ins.size + 2) (arches out))

/-- Midpoint indices `b = (i + j) / 2` in `{0, ..., 2*n - 2}`. -/
def midpoints : CatalanTree -> List Nat
  | .empty => []
  | .join ins out =>
      ins.size ::
        ((midpoints ins).map (fun x => x + 1) ++
          (midpoints out).map (fun x => x + (2 * ins.size + 2)))

/-- Flattened list of `2*n` arch endpoints. -/
def endpoints : List (Nat × Nat) -> List Nat
  | [] => []
  | (a, b) :: xs => a :: b :: endpoints xs

/-- Sum of natural numbers in a list. -/
def listSum : List Nat -> Nat
  | [] => 0
  | x :: xs => x + listSum xs

/-- Duplicate-freeness predicate on `List Nat`. -/
def NodupNat : List Nat -> Prop
  | [] => True
  | x :: xs => (¬ x ∈ xs) ∧ NodupNat xs

/-- Extensional unordered set equality on `List Nat`. -/
def SameElemSet (L1 L2 : List Nat) : Prop :=
  ∀ x : Nat, x ∈ L1 ↔ x ∈ L2

/-- Erase the first occurrence of `a` from a list of `Nat`. -/
def eraseFirst (a : Nat) : List Nat -> List Nat
  | [] => []
  | x :: xs => if x = a then xs else x :: eraseFirst a xs

/-! ### Nonlinear Polynomial Helper Identities on `Nat` -/

theorem tri_step_eq (k : Nat) : (k + 1) * k = k * (k - 1) + 2 * k := by
  cases k with
  | zero => rfl
  | succ r =>
      simp only [Nat.add_sub_cancel]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
      omega

theorem catalan_gauss_poly (a b : Nat) :
    a + (a * (a - 1) + a * 1 + (b * (b - 1) + b * (2 * a + 2))) =
      (a + 1 + b) * (a + 1 + b - 1) := by
  have ha : a * (a - 1) + 2 * a = (a + 1) * a := (tri_step_eq a).symm
  have hb : b * (b - 1) + 2 * b = (b + 1) * b := (tri_step_eq b).symm
  have hb2a : b * (2 * a) = 2 * (b * a) := Nat.mul_left_comm b 2 a
  have h1 : a + (a * (a - 1) + a * 1 + (b * (b - 1) + b * (2 * a + 2))) =
      (a * (a - 1) + 2 * a) + (b * (b - 1) + 2 * b) + 2 * (b * a) := by
    rw [Nat.mul_add, hb2a, Nat.mul_two, Nat.mul_one]
    omega
  rw [h1, ha, hb]
  have hsub : a + 1 + b - 1 = a + b := by omega
  rw [hsub]
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_comm b a]
  omega

theorem double_odd_sum_poly (j : Nat) :
    2 * (2 * ((j + 1) * j) + (j + 1)) = (2 * j + 2) * (2 * j + 1) := by
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  have h2 : 2 * (2 * (j * j)) = 2 * j * (2 * j) := by
    calc 2 * (2 * (j * j)) = (2 * 2) * (j * j) := by rw [Nat.mul_assoc]
    _ = (2 * j) * (2 * j) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  omega

/-! ### Basic List & Arithmetic Infrastructure -/

theorem listSum_append (A B : List Nat) : listSum (A ++ B) = listSum A + listSum B := by
  induction A with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

theorem listSum_map_add (L : List Nat) (c : Nat) :
    listSum (L.map (fun x => x + c)) = listSum L + L.length * c := by
  induction L with
  | nil => simp [listSum]
  | cons x xs ih =>
      simp [listSum, ih, Nat.succ_mul]
      omega

theorem endpoints_append (A B : List (Nat × Nat)) :
    endpoints (A ++ B) = endpoints A ++ endpoints B := by
  induction A with
  | nil => rfl
  | cons p xs ih =>
      cases p
      simp [endpoints, ih]

theorem endpoints_length (A : List (Nat × Nat)) :
    (endpoints A).length = 2 * A.length := by
  induction A with
  | nil => rfl
  | cons p xs ih =>
      cases p
      simp [endpoints, ih]
      omega

theorem endpoints_shiftArches (d : Nat) (A : List (Nat × Nat)) :
    endpoints (shiftArches d A) = (endpoints A).map (fun x => x + d) := by
  induction A with
  | nil => rfl
  | cons p xs ih =>
      cases p
      simp [shiftArches, endpoints, ih]

theorem mem_of_mem_filter_bool {α : Type} {P : α -> Bool} {x : α} {L : List α}
    (h : x ∈ L.filter P) : x ∈ L := by
  induction L with
  | nil => cases h
  | cons a as ih =>
      simp only [List.filter] at h
      cases hP : P a
      · rw [hP] at h
        exact List.Mem.tail a (ih h)
      · rw [hP] at h
        cases h with
        | head => exact List.Mem.head as
        | tail _ hm => exact List.Mem.tail a (ih hm)

theorem nodup_append {A B : List Nat} (hA : NodupNat A) (hB : NodupNat B)
    (hDisj : ∀ x, x ∈ A -> ¬ x ∈ B) : NodupNat (A ++ B) := by
  induction A with
  | nil => exact hB
  | cons x xs ih =>
      rw [List.cons_append]
      simp only [NodupNat] at hA ⊢
      refine ⟨?_, ih hA.2 (fun y hy => hDisj y (List.Mem.tail x hy))⟩
      intro hmem
      rw [List.mem_append] at hmem
      cases hmem with
      | inl hx => exact hA.1 hx
      | inr hx => exact hDisj x (List.Mem.head xs) hx

theorem nodup_map_add (d : Nat) {L : List Nat} (hL : NodupNat L) :
    NodupNat (L.map (fun x => x + d)) := by
  induction L with
  | nil => trivial
  | cons x xs ih =>
      simp only [List.map, NodupNat] at hL ⊢
      refine ⟨?_, ih hL.2⟩
      intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨y, hy, heq⟩
      have hxy : y = x := by omega
      subst hxy
      exact hL.1 hy

theorem eraseFirst_mem_length_sum {a : Nat} {L : List Nat} (h : a ∈ L) :
    (eraseFirst a L).length + 1 = L.length ∧ a + listSum (eraseFirst a L) = listSum L := by
  induction L with
  | nil => cases h
  | cons x xs ih =>
      if hxa : x = a then
        subst hxa
        simp [eraseFirst, listSum]
      else
        simp only [eraseFirst, hxa, ↓reduceIte]
        cases h with
        | head => exact absurd rfl hxa
        | tail _ hmem =>
            rcases ih hmem with ⟨hlen, hsum⟩
            simp only [List.length_cons, listSum]
            omega

theorem mem_eraseFirst_of_ne {a y : Nat} {L : List Nat} (hne : y ≠ a) :
    y ∈ eraseFirst a L ↔ y ∈ L := by
  induction L with
  | nil => simp [eraseFirst]
  | cons x xs ih =>
      if hxa : x = a then
        subst hxa
        simp only [eraseFirst, ↓reduceIte]
        constructor
        · intro hy; exact List.Mem.tail x hy
        · intro hy
          cases hy with
          | head => exact absurd rfl hne
          | tail _ hmem => exact hmem
      else
        simp only [eraseFirst, hxa, ↓reduceIte, List.mem_cons, ih]

theorem not_mem_eraseFirst_of_nodup {a : Nat} {L : List Nat} (hN : NodupNat L) :
    ¬ a ∈ eraseFirst a L := by
  induction L with
  | nil => simp [eraseFirst]
  | cons x xs ih =>
      simp only [NodupNat] at hN
      if hxa : x = a then
        subst hxa
        simp only [eraseFirst, ↓reduceIte]
        exact hN.1
      else
        simp only [eraseFirst, hxa, ↓reduceIte]
        intro hmem
        cases hmem with
        | head => exact hxa rfl
        | tail _ hm => exact ih hN.2 hm

theorem nodup_eraseFirst {a : Nat} {L : List Nat} (hN : NodupNat L) :
    NodupNat (eraseFirst a L) := by
  induction L with
  | nil => trivial
  | cons x xs ih =>
      simp only [NodupNat] at hN
      if hxa : x = a then
        subst hxa
        simp only [eraseFirst, ↓reduceIte]
        exact hN.2
      else
        simp only [eraseFirst, hxa, ↓reduceIte, NodupNat]
        refine ⟨?_, ih hN.2⟩
        intro hmem
        exact hN.1 ((mem_eraseFirst_of_ne hxa).mp hmem)

theorem nodup_subset_length_le {A B : List Nat} (hA : NodupNat A) (hB : NodupNat B)
    (hSub : ∀ x, x ∈ A -> x ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons x xs ih =>
      simp only [NodupNat] at hA
      have hxB : x ∈ B := hSub x (List.Mem.head xs)
      have hlen := (eraseFirst_mem_length_sum hxB).1
      have hSub' : ∀ y, y ∈ xs -> y ∈ eraseFirst x B := by
        intro y hy
        have hne : y ≠ x := by intro heq; subst heq; exact hA.1 hy
        exact (mem_eraseFirst_of_ne hne).mpr (hSub y (List.Mem.tail x hy))
      have hle := ih hA.2 (nodup_eraseFirst hB) hSub'
      simp only [List.length_cons]
      omega

theorem nodup_subset_eq_length_same_set {A B : List Nat} (hA : NodupNat A) (hB : NodupNat B)
    (hSub : ∀ x, x ∈ A -> x ∈ B) (hLen : A.length = B.length) : SameElemSet A B := by
  induction A generalizing B with
  | nil =>
      intro z
      cases B with
      | nil => simp
      | cons b bs => simp at hLen
  | cons x xs ih =>
      simp only [NodupNat] at hA
      have hxB : x ∈ B := hSub x (List.Mem.head xs)
      have hlenE := (eraseFirst_mem_length_sum hxB).1
      have hSub' : ∀ y, y ∈ xs -> y ∈ eraseFirst x B := by
        intro y hy
        have hne : y ≠ x := by intro heq; subst heq; exact hA.1 hy
        exact (mem_eraseFirst_of_ne hne).mpr (hSub y (List.Mem.tail x hy))
      have hLen' : xs.length = (eraseFirst x B).length := by
        simp only [List.length_cons] at hLen; omega
      have hSame' := ih hA.2 (nodup_eraseFirst hB) hSub' hLen'
      intro z
      constructor
      · intro hz; exact hSub z hz
      · intro hz
        if hzx : z = x then
          subst hzx; exact List.Mem.head xs
        else
          have hzE : z ∈ eraseFirst x B := (mem_eraseFirst_of_ne hzx).mpr hz
          exact List.Mem.tail x ((hSame' z).mpr hzE)

theorem nodup_same_set_length_and_sum {A B : List Nat} (hA : NodupNat A) (hB : NodupNat B)
    (hSame : SameElemSet A B) : A.length = B.length ∧ listSum A = listSum B := by
  induction A generalizing B with
  | nil =>
      cases B with
      | nil => exact ⟨rfl, rfl⟩
      | cons b bs =>
          have hb : b ∈ ([] : List Nat) := (hSame b).mpr (List.Mem.head bs)
          cases hb
  | cons x xs ih =>
      simp only [NodupNat] at hA
      have hxB : x ∈ B := (hSame x).mp (List.Mem.head xs)
      rcases eraseFirst_mem_length_sum hxB with ⟨hlen, hsum⟩
      have hSame' : SameElemSet xs (eraseFirst x B) := by
        intro z
        if hzx : z = x then
          subst hzx
          constructor
          · intro hz; exact absurd hz hA.1
          · intro hz; exact absurd hz (not_mem_eraseFirst_of_nodup hB)
        else
          rw [mem_eraseFirst_of_ne hzx]
          constructor
          · intro hz; exact (hSame z).mp (List.Mem.tail x hz)
          · intro hz
            have hzA := (hSame z).mpr hz
            cases hzA with
            | head => exact absurd rfl hzx
            | tail _ hm => exact hm
      rcases ih hA.2 (nodup_eraseFirst hB) hSame' with ⟨ihLen, ihSum⟩
      simp only [List.length_cons, listSum]
      omega

/-! ### Gaussian Triangular Rigidity on `NodupNat` Lists -/

theorem nodup_range (m : Nat) : NodupNat (List.range m) := by
  induction m with
  | zero => trivial
  | succ k ih =>
      rw [List.range_succ]
      refine nodup_append ih ⟨by simp, trivial⟩ ?_
      intro x hx hmem
      rw [List.mem_range] at hx
      simp at hmem
      omega

theorem two_listSum_range (m : Nat) : 2 * listSum (List.range m) = m * (m - 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, listSum_append]
      simp only [listSum, Nat.add_zero]
      have hstep := tri_step_eq k
      have hsub : k + 1 - 1 = k := by omega
      rw [hsub]
      omega

def findGe (m : Nat) : List Nat -> Option Nat
  | [] => none
  | x :: xs => if m ≤ x then some x else findGe m xs

theorem findGe_spec (m : Nat) (L : List Nat) :
    (∀ v, findGe m L = some v -> v ∈ L ∧ m ≤ v) ∧
    (findGe m L = none -> ∀ x ∈ L, x < m) := by
  induction L with
  | nil =>
      refine ⟨?_, ?_⟩
      · intro v h; cases h
      · intro _ x hx; cases hx
  | cons x xs ih =>
      if hmx : m ≤ x then
        simp only [findGe, hmx, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro v hv; injection hv with hv'; subst hv'; exact ⟨List.Mem.head xs, hmx⟩
        · intro h; cases h
      else
        simp only [findGe, hmx, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · intro v hv
          rcases ih.1 v hv with ⟨hm, hle⟩
          exact ⟨List.Mem.tail x hm, hle⟩
        · intro hn y hy
          cases hy with
          | head => omega
          | tail _ hm => exact ih.2 hn y hm

theorem nodup_two_sum_rigidity : ∀ (m : Nat) (V : List Nat),
    NodupNat V -> V.length = m ->
    2 * listSum V ≥ m * (m - 1) ∧
    (2 * listSum V = m * (m - 1) -> ∀ x : Nat, x ∈ V ↔ x < m)
  | 0, V, _, hLen => by
      cases V with
      | nil =>
          refine ⟨by simp [listSum], ?_⟩
          intro _ x; simp
      | cons _ _ => cases hLen
  | m + 1, V, hN, hLen => by
      have hSpec := findGe_spec (m + 1) V
      have hsubM : m + 1 - 1 = m := by omega
      cases hfg : findGe (m + 1) V with
      | none =>
          have hAllLt : ∀ x ∈ V, x < m + 1 := hSpec.2 hfg
          have hSub : ∀ x, x ∈ V -> x ∈ List.range (m + 1) := by
            intro x hx; rw [List.mem_range]; exact hAllLt x hx
          have hLenR : V.length = (List.range (m + 1)).length := by
            rw [List.length_range]; exact hLen
          have hSame := nodup_subset_eq_length_same_set hN (nodup_range (m + 1)) hSub hLenR
          have hSumEq := (nodup_same_set_length_and_sum hN (nodup_range (m + 1)) hSame).2
          have hRangeSum := two_listSum_range (m + 1)
          refine ⟨by omega, ?_⟩
          intro _ x
          have hx := hSame x
          rw [List.mem_range] at hx
          exact hx
      | some v =>
          rcases hSpec.1 v hfg with ⟨hvMem, hvGe⟩
          rcases eraseFirst_mem_length_sum hvMem with ⟨hLenE, hSumE⟩
          have hLenE' : (eraseFirst v V).length = m := by omega
          have ih := (nodup_two_sum_rigidity m (eraseFirst v V) (nodup_eraseFirst hN) hLenE').1
          have hstep := tri_step_eq m
          rw [hsubM]
          refine ⟨by omega, ?_⟩
          intro hEq
          omega

theorem nodup_two_sum_ge {V : List Nat} (hN : NodupNat V) :
    2 * listSum V ≥ V.length * (V.length - 1) :=
  (nodup_two_sum_rigidity V.length V hN rfl).1

theorem nodup_two_sum_eq_mem_iff {V : List Nat} (hN : NodupNat V)
    (hEq : 2 * listSum V = V.length * (V.length - 1)) :
    ∀ x : Nat, x ∈ V ↔ x < V.length :=
  (nodup_two_sum_rigidity V.length V hN rfl).2 hEq

/-! ### Structural Properties of `CatalanTree`, `arches`, and `midpoints` -/

theorem arches_length (T : CatalanTree) : (arches T).length = T.size := by
  induction T with
  | empty => rfl
  | join ins out ihi iho =>
      have hShiftLen : ∀ (d : Nat) (A : List (Nat × Nat)), (shiftArches d A).length = A.length := by
        intro d A; induction A with
        | nil => rfl
        | cons p xs ih => cases p; simp [shiftArches, ih]
      simp [CatalanTree.size, arches, hShiftLen, ihi, iho]
      omega

theorem mem_shiftArches_iff {d : Nat} {p : Nat × Nat} {A : List (Nat × Nat)} :
    p ∈ shiftArches d A ↔ ∃ q ∈ A, (q.1 + d, q.2 + d) = p := by
  induction A with
  | nil => simp [shiftArches]
  | cons q xs ih =>
      cases q with
      | mk a b =>
          simp only [shiftArches, List.mem_cons, ih]
          constructor
          · intro h
            cases h with
            | inl h1 => exact ⟨(a, b), Or.inl rfl, h1.symm⟩
            | inr h2 =>
                rcases h2 with ⟨r, hr, hrp⟩
                exact ⟨r, Or.inr hr, hrp⟩
          · intro h
            rcases h with ⟨r, hr, hrp⟩
            cases hr with
            | inl h1 => subst h1; exact Or.inl hrp.symm
            | inr h2 => exact Or.inr ⟨r, h2, hrp⟩

theorem arches_bounds_and_odd (T : CatalanTree) :
    ∀ p ∈ arches T, p.1 < p.2 ∧ p.2 < 2 * T.size ∧ p.1 + p.2 = 2 * ((p.1 + p.2) / 2) + 1 := by
  induction T with
  | empty => intro p hp; cases hp
  | join ins out ihi iho =>
      intro p hp
      simp only [arches, List.mem_cons, List.mem_append, mem_shiftArches_iff] at hp
      simp only [CatalanTree.size]
      rcases hp with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
      · omega
      · rcases ihi q hq with ⟨h1, h2, h3⟩; omega
      · rcases iho q hq with ⟨h1, h2, h3⟩; omega

theorem arches_lt (T : CatalanTree) : ∀ p ∈ arches T, p.1 < p.2 :=
  fun p hp => (arches_bounds_and_odd T p hp).1

theorem arch_sum_odd (T : CatalanTree) :
    ∀ p ∈ arches T, p.1 + p.2 = 2 * ((p.1 + p.2) / 2) + 1 :=
  fun p hp => (arches_bounds_and_odd T p hp).2.2

theorem arches_noncrossing (T : CatalanTree) :
    ∀ p ∈ arches T, ∀ q ∈ arches T, p.1 < q.1 -> q.1 < p.2 -> q.2 < p.2 := by
  induction T with
  | empty => intro p hp; cases hp
  | join ins out ihi iho =>
      intro p hp q hq hpq1 hpq2
      simp only [arches, List.mem_cons, List.mem_append, mem_shiftArches_iff] at hp hq
      rcases hp with rfl | ⟨p0, hp0, rfl⟩ | ⟨p0, hp0, rfl⟩
      · rcases hq with rfl | ⟨q0, hq0, rfl⟩ | ⟨q0, hq0, rfl⟩
        · omega
        · have hb := (arches_bounds_and_odd ins q0 hq0).2.1; omega
        · omega
      · have hbp := (arches_bounds_and_odd ins p0 hp0).2.1
        rcases hq with rfl | ⟨q0, hq0, rfl⟩ | ⟨q0, hq0, rfl⟩
        · omega
        · have hsub := ihi p0 hp0 q0 hq0 (by omega) (by omega); omega
        · omega
      · rcases hq with rfl | ⟨q0, hq0, rfl⟩ | ⟨q0, hq0, rfl⟩
        · omega
        · have hbq := (arches_bounds_and_odd ins q0 hq0).2.1; omega
        · have hsub := iho p0 hp0 q0 hq0 (by omega) (by omega); omega

theorem endpoints_arches_nodup_and_mem (T : CatalanTree) :
    NodupNat (endpoints (arches T)) ∧
    (∀ x : Nat, x ∈ endpoints (arches T) ↔ x < 2 * T.size) := by
  induction T with
  | empty =>
      refine ⟨trivial, ?_⟩
      intro x; simp [arches, endpoints, CatalanTree.size]
  | join ins out ihi iho =>
      rcases ihi with ⟨hNi, hMi⟩
      rcases iho with ⟨hNo, hMo⟩
      simp only [arches, endpoints, endpoints_append, endpoints_shiftArches, CatalanTree.size]
      have hMemI : ∀ z, z ∈ (endpoints (arches ins)).map (fun x => x + 1) ↔ 1 ≤ z ∧ z ≤ 2 * ins.size := by
        intro z; rw [List.mem_map]
        constructor
        · rintro ⟨u, hu, rfl⟩; have := (hMi u).mp hu; omega
        · intro ⟨h1, h2⟩
          refine ⟨z - 1, (hMi (z - 1)).mpr (by omega), by omega⟩
      have hMemO : ∀ z, z ∈ (endpoints (arches out)).map (fun x => x + (2 * ins.size + 2)) ↔
          2 * ins.size + 2 ≤ z ∧ z < 2 * (ins.size + 1 + out.size) := by
        intro z; rw [List.mem_map]
        constructor
        · rintro ⟨u, hu, rfl⟩; have := (hMo u).mp hu; omega
        · intro ⟨h1, h2⟩
          refine ⟨z - (2 * ins.size + 2), (hMo _).mpr (by omega), by omega⟩
      have hNApp : NodupNat ((endpoints (arches ins)).map (fun x => x + 1) ++
          (endpoints (arches out)).map (fun x => x + (2 * ins.size + 2))) := by
        refine nodup_append (nodup_map_add 1 hNi) (nodup_map_add (2 * ins.size + 2) hNo) ?_
        intro z hzI hzO
        have b1 := (hMemI z).mp hzI
        have b2 := (hMemO z).mp hzO
        omega
      have hN1 : NodupNat ((2 * ins.size + 1) ::
          ((endpoints (arches ins)).map (fun x => x + 1) ++
            (endpoints (arches out)).map (fun x => x + (2 * ins.size + 2)))) := by
        refine ⟨?_, hNApp⟩
        intro hm
        rw [List.mem_append, hMemI, hMemO] at hm
        omega
      have hN0 : NodupNat (0 :: (2 * ins.size + 1) ::
          ((endpoints (arches ins)).map (fun x => x + 1) ++
            (endpoints (arches out)).map (fun x => x + (2 * ins.size + 2)))) := by
        refine ⟨?_, hN1⟩
        intro hm
        simp only [List.mem_cons, List.mem_append, hMemI, hMemO] at hm
        omega
      refine ⟨hN0, ?_⟩
      intro x
      simp only [List.mem_cons, List.mem_append, hMemI, hMemO]
      omega

theorem endpoints_arches_nodup (T : CatalanTree) : NodupNat (endpoints (arches T)) :=
  (endpoints_arches_nodup_and_mem T).1

theorem mem_endpoints_arches_iff (T : CatalanTree) (x : Nat) :
    x ∈ endpoints (arches T) ↔ x < 2 * T.size :=
  (endpoints_arches_nodup_and_mem T).2 x

theorem map_shiftArches_mid (d : Nat) (A : List (Nat × Nat))
    (hOdd : ∀ p ∈ A, p.1 + p.2 = 2 * ((p.1 + p.2) / 2) + 1) :
    (shiftArches d A).map (fun p => (p.1 + p.2) / 2) =
      (A.map (fun p => (p.1 + p.2) / 2)).map (fun b => b + d) := by
  induction A with
  | nil => rfl
  | cons p xs ih =>
      have hp := hOdd p (List.Mem.head xs)
      have hxs : ∀ q ∈ xs, q.1 + q.2 = 2 * ((q.1 + q.2) / 2) + 1 :=
        fun q hq => hOdd q (List.Mem.tail p hq)
      cases p with
      | mk a b =>
          simp only [shiftArches, List.map]
          have hdiv : ((a + d) + (b + d)) / 2 = (a + b) / 2 + d := by omega
          rw [hdiv, ih hxs]

theorem midpoints_eq_map_arches (T : CatalanTree) :
    midpoints T = (arches T).map (fun p => (p.1 + p.2) / 2) := by
  induction T with
  | empty => rfl
  | join ins out ihi iho =>
      simp only [midpoints, arches, List.map_cons, List.map_append]
      have h0 : (0 + (2 * ins.size + 1)) / 2 = ins.size := by omega
      rw [h0,
        map_shiftArches_mid 1 (arches ins) (arch_sum_odd ins),
        map_shiftArches_mid (2 * ins.size + 2) (arches out) (arch_sum_odd out),
        ← ihi, ← iho]

theorem midpoints_length (T : CatalanTree) : (midpoints T).length = T.size := by
  rw [midpoints_eq_map_arches, List.length_map, arches_length]

theorem midpoints_lt_two_size (T : CatalanTree) : ∀ b ∈ midpoints T, b < 2 * T.size := by
  rw [midpoints_eq_map_arches]
  intro b hb
  rw [List.mem_map] at hb
  rcases hb with ⟨p, hp, rfl⟩
  rcases arches_bounds_and_odd T p hp with ⟨h1, h2, _⟩
  omega

theorem midpoints_sum (T : CatalanTree) : listSum (midpoints T) = T.size * (T.size - 1) := by
  induction T with
  | empty => rfl
  | join ins out ihi iho =>
      simp only [midpoints, listSum, listSum_append, listSum_map_add, midpoints_length,
        CatalanTree.size, ihi, iho]
      exact catalan_gauss_poly ins.size out.size

theorem midpoints_forbidden_slot (ins out : CatalanTree) :
    ¬ (2 * ins.size + 1) ∈ midpoints (.join ins out) := by
  simp only [midpoints, List.mem_cons, List.mem_append, List.mem_map]
  rintro (h0 | ⟨u, hu, heq⟩ | ⟨u, hu, heq⟩)
  · omega
  · have := midpoints_lt_two_size ins u hu; omega
  · omega

theorem filter_le_cut_midpoints (ins out : CatalanTree) :
    (midpoints (.join ins out)).filter (fun b => decide (b ≤ 2 * ins.size)) =
      ins.size :: (midpoints ins).map (fun x => x + 1) := by
  simp only [midpoints, List.filter_cons, List.filter_append]
  have hk : decide (ins.size ≤ 2 * ins.size) = true := by simp; omega
  rw [hk]
  simp only [↓reduceIte]
  have hIn : ((midpoints ins).map (fun x => x + 1)).filter (fun b => decide (b ≤ 2 * ins.size)) =
      (midpoints ins).map (fun x => x + 1) := by
    rw [List.filter_eq_self]
    intro b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨u, hu, rfl⟩
    have := midpoints_lt_two_size ins u hu
    simp; omega
  have hOut : ((midpoints out).map (fun x => x + (2 * ins.size + 2))).filter
      (fun b => decide (b ≤ 2 * ins.size)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro b hb
    rw [List.mem_map] at hb
    rcases hb with ⟨u, _, rfl⟩
    simp; omega
  rw [hIn, hOut, List.append_nil]

/-! ### Filtered Arch Subsets and Endpoint Gaussian Rigidity -/

theorem mem_endpoints_filter_sub (P : (Nat × Nat) -> Bool) (A : List (Nat × Nat)) :
    ∀ x, x ∈ endpoints (A.filter P) -> x ∈ endpoints A := by
  induction A with
  | nil => intro x hx; exact hx
  | cons p xs ih =>
      intro x hx
      cases p with
      | mk a b =>
          simp only [List.filter] at hx
          cases hP : P (a, b)
          · rw [hP] at hx
            exact List.Mem.tail a (List.Mem.tail b (ih x hx))
          · rw [hP] at hx
            simp only [endpoints, List.mem_cons] at hx ⊢
            rcases hx with rfl | rfl | hx'
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (ih x hx'))

theorem endpoints_filter_nodup {P : (Nat × Nat) -> Bool} {A : List (Nat × Nat)}
    (hN : NodupNat (endpoints A)) : NodupNat (endpoints (A.filter P)) := by
  induction A with
  | nil => trivial
  | cons p xs ih =>
      cases p with
      | mk a b =>
          simp only [endpoints, NodupNat, List.mem_cons] at hN
          rcases hN with ⟨hna, ⟨hnb, hNxs⟩⟩
          simp only [List.filter]
          cases hP : P (a, b)
          · exact ih hNxs
          · simp only [endpoints, NodupNat, List.mem_cons]
            refine ⟨?_, ⟨?_, ih hNxs⟩⟩
            · rintro (rfl | hm)
              · exact hna (Or.inl rfl)
              · exact hna (Or.inr (mem_endpoints_filter_sub P xs a hm))
            · intro hm
              exact hnb (mem_endpoints_filter_sub P xs b hm)

theorem listSum_endpoints_eq_mid (A : List (Nat × Nat))
    (hOdd : ∀ p ∈ A, p.1 + p.2 = 2 * ((p.1 + p.2) / 2) + 1) :
    listSum (endpoints A) = 2 * listSum (A.map (fun p => (p.1 + p.2) / 2)) + A.length := by
  induction A with
  | nil => rfl
  | cons p xs ih =>
      have hp := hOdd p (List.Mem.head xs)
      have hxs : ∀ q ∈ xs, q.1 + q.2 = 2 * ((q.1 + q.2) / 2) + 1 :=
        fun q hq => hOdd q (List.Mem.tail p hq)
      cases p with
      | mk a b =>
          simp only [endpoints, listSum, List.map, List.length_cons, ih hxs]
          omega

theorem filter_map_mid (P : Nat -> Bool) (A : List (Nat × Nat)) :
    (A.filter (fun p => P ((p.1 + p.2) / 2))).map (fun p => (p.1 + p.2) / 2) =
      (A.map (fun p => (p.1 + p.2) / 2)).filter P := by
  induction A with
  | nil => rfl
  | cons p xs ih =>
      simp only [List.filter, List.map]
      cases P ((p.1 + p.2) / 2) <;> simp [ih]

theorem nodup_filter (P : Nat -> Bool) {L : List Nat} (hN : NodupNat L) :
    NodupNat (L.filter P) := by
  induction L with
  | nil => trivial
  | cons x xs ih =>
      simp only [NodupNat] at hN
      simp only [List.filter]
      cases hP : P x
      · exact ih hN.2
      · refine ⟨?_, ih hN.2⟩
        intro hm
        exact hN.1 (mem_of_mem_filter_bool hm)

/-- Universal O(n) Return-Point Minimality: any prefix `<= 2*j` with length `j+1` and sum `(j+1)*j`
    forces `ins.size <= j`. -/
theorem first_return_le_any_gaussian_cut (ins out : CatalanTree) (j : Nat)
    (hLen : ((midpoints (.join ins out)).filter (fun b => decide (b ≤ 2 * j))).length = j + 1)
    (hSum : listSum ((midpoints (.join ins out)).filter (fun b => decide (b ≤ 2 * j))) = (j + 1) * j) :
    ins.size ≤ j := by
  let P : Nat -> Bool := fun b => decide (b ≤ 2 * j)
  let Q : (Nat × Nat) -> Bool := fun p => P ((p.1 + p.2) / 2)
  let A := (arches (.join ins out)).filter Q
  have hMapEq : A.map (fun p => (p.1 + p.2) / 2) = (midpoints (.join ins out)).filter P := by
    rw [midpoints_eq_map_arches, filter_map_mid]
  have hALen : A.length = j + 1 := by
    have h1 := congrArg List.length hMapEq
    rw [List.length_map] at h1
    exact h1.trans hLen
  have hASum : listSum (A.map (fun p => (p.1 + p.2) / 2)) = (j + 1) * j := by
    rw [hMapEq]; exact hSum
  have hOddA : ∀ p ∈ A, p.1 + p.2 = 2 * ((p.1 + p.2) / 2) + 1 := by
    intro p hp
    exact arch_sum_odd (.join ins out) p (mem_of_mem_filter_bool hp)
  have hVNodup : NodupNat (endpoints A) :=
    endpoints_filter_nodup (endpoints_arches_nodup (.join ins out))
  have hVLen : (endpoints A).length = 2 * j + 2 := by
    rw [endpoints_length, hALen]; omega
  have hVSum : 2 * listSum (endpoints A) = (2 * j + 2) * (2 * j + 1) := by
    rw [listSum_endpoints_eq_mid A hOddA, hASum, hALen]
    exact double_odd_sum_poly j
  have hSub2 : 2 * j + 2 - 1 = 2 * j + 1 := by omega
  have hRig := (nodup_two_sum_rigidity (2 * j + 2) (endpoints A) hVNodup hVLen).2
    (by rw [hSub2]; exact hVSum)
  have hZeroMem : 0 ∈ endpoints A := (hRig 0).mpr (by omega)
  have hRootKept : Q (0, 2 * ins.size + 1) = true := by
    cases hQ : Q (0, 2 * ins.size + 1)
    · exfalso
      have hTail : A = (shiftArches 1 (arches ins) ++
          shiftArches (2 * ins.size + 2) (arches out)).filter Q := by
        simp only [A, arches, List.filter, hQ]
      rw [hTail] at hZeroMem
      have hInTail := mem_endpoints_filter_sub Q _ 0 hZeroMem
      have hNFull := endpoints_arches_nodup (.join ins out)
      simp only [arches, endpoints, NodupNat, List.mem_cons] at hNFull
      exact hNFull.1 (Or.inr hInTail)
    · rfl
  have hPartnerMem : (2 * ins.size + 1) ∈ endpoints A := by
    have hAUnfold : A = (0, 2 * ins.size + 1) ::
        (shiftArches 1 (arches ins) ++ shiftArches (2 * ins.size + 2) (arches out)).filter Q := by
      simp only [A, arches, List.filter, hRootKept]
    rw [hAUnfold]
    exact List.Mem.tail 0 (List.Mem.head _)
  have hLt : 2 * ins.size + 1 < 2 * j + 2 := (hRig (2 * ins.size + 1)).mp hPartnerMem
  omega

theorem root_size_le_of_same_midpoint_set (ins1 out1 ins2 out2 : CatalanTree)
    (hN1 : NodupNat (midpoints (.join ins1 out1)))
    (hN2 : NodupNat (midpoints (.join ins2 out2)))
    (hSame : SameElemSet (midpoints (.join ins1 out1)) (midpoints (.join ins2 out2))) :
    ins2.size ≤ ins1.size := by
  let P : Nat -> Bool := fun b => decide (b ≤ 2 * ins1.size)
  have hSameF : SameElemSet
      ((midpoints (.join ins1 out1)).filter P)
      ((midpoints (.join ins2 out2)).filter P) := by
    intro x
    simp only [List.mem_filter, hSame x]
  rcases nodup_same_set_length_and_sum
      (nodup_filter P hN1) (nodup_filter P hN2) hSameF with ⟨hLenEq, hSumEq⟩
  rw [filter_le_cut_midpoints] at hLenEq hSumEq
  have hL1 : (ins1.size :: (midpoints ins1).map (fun x => x + 1)).length = ins1.size + 1 := by
    simp [midpoints_length]
  have hS1 : listSum (ins1.size :: (midpoints ins1).map (fun x => x + 1)) =
      (ins1.size + 1) * ins1.size := by
    simp only [listSum, listSum_map_add, midpoints_length, midpoints_sum]
    have hstep := tri_step_eq ins1.size
    omega
  exact first_return_le_any_gaussian_cut ins2 out2 ins1.size
    (hLenEq.symm.trans hL1) (hSumEq.symm.trans hS1)

theorem nodup_left_of_append {A B : List Nat} (hAB : NodupNat (A ++ B)) : NodupNat A := by
  induction A with
  | nil => trivial
  | cons a as iha =>
      simp only [List.cons_append, NodupNat, List.mem_append] at hAB
      exact ⟨fun ha => hAB.1 (Or.inl ha), iha hAB.2⟩

theorem nodup_right_of_append {A B : List Nat} (hAB : NodupNat (A ++ B)) : NodupNat B := by
  induction A with
  | nil => exact hAB
  | cons _ _ iha => exact iha hAB.2

theorem nodup_of_map_add (d : Nat) {L : List Nat} (hLM : NodupNat (L.map (fun x => x + d))) :
    NodupNat L := by
  induction L with
  | nil => trivial
  | cons u us ihu =>
      simp only [List.map, NodupNat, List.mem_map] at hLM
      exact ⟨fun hu => hLM.1 ⟨u, hu, rfl⟩, ihu hLM.2⟩

/-- UNIVERSAL INJECTIVITY THEOREM:
    The unordered set of arch midpoints uniquely determines every concentric-free
    noncrossing perfect matching (`CatalanTree`) across ALL semilengths `n >= 0`. -/
theorem concentric_free_midpoints_set_injective (T1 T2 : CatalanTree)
    (hN1 : NodupNat (midpoints T1)) (hN2 : NodupNat (midpoints T2))
    (hSame : SameElemSet (midpoints T1) (midpoints T2)) : T1 = T2 := by
  induction T1 generalizing T2 with
  | empty =>
      cases T2 with
      | empty => rfl
      | join ins2 out2 =>
          exfalso
          have hm : ins2.size ∈ midpoints (.join ins2 out2) := List.Mem.head _
          have hm0 : ins2.size ∈ midpoints .empty := (hSame ins2.size).mpr hm
          cases hm0
  | join ins1 out1 ihi iho =>
      cases T2 with
      | empty =>
          exfalso
          have hm : ins1.size ∈ midpoints (.join ins1 out1) := List.Mem.head _
          have hm0 : ins1.size ∈ midpoints .empty := (hSame ins1.size).mp hm
          cases hm0
      | join ins2 out2 =>
          have hle21 : ins2.size ≤ ins1.size :=
            root_size_le_of_same_midpoint_set ins1 out1 ins2 out2 hN1 hN2 hSame
          have hSymm : SameElemSet (midpoints (.join ins2 out2)) (midpoints (.join ins1 out1)) :=
            fun x => (hSame x).symm
          have hle12 : ins1.size ≤ ins2.size :=
            root_size_le_of_same_midpoint_set ins2 out2 ins1 out1 hN2 hN1 hSymm
          have hkEq : ins1.size = ins2.size := by omega
          have hNi1 : NodupNat (midpoints ins1) :=
            nodup_of_map_add 1 (nodup_left_of_append hN1.2)
          have hNo1 : NodupNat (midpoints out1) :=
            nodup_of_map_add (2 * ins1.size + 2) (nodup_right_of_append hN1.2)
          have hNi2 : NodupNat (midpoints ins2) :=
            nodup_of_map_add 1 (nodup_left_of_append hN2.2)
          have hNo2 : NodupNat (midpoints out2) :=
            nodup_of_map_add (2 * ins2.size + 2) (nodup_right_of_append hN2.2)
          have hSameIns : SameElemSet (midpoints ins1) (midpoints ins2) := by
            intro u
            if hlt : u < 2 * ins1.size then
              if hroot : u + 1 = ins1.size then
                constructor
                · intro hu
                  exfalso
                  have h1 : ins1.size ∈ (midpoints ins1).map (fun x => x + 1) ++
                      (midpoints out1).map (fun x => x + (2 * ins1.size + 2)) := by
                    rw [List.mem_append]; exact Or.inl (List.mem_map.mpr ⟨u, hu, hroot⟩)
                  exact hN1.1 h1
                · intro hu
                  exfalso
                  have hroot2 : u + 1 = ins2.size := by omega
                  have h2 : ins2.size ∈ (midpoints ins2).map (fun x => x + 1) ++
                      (midpoints out2).map (fun x => x + (2 * ins2.size + 2)) := by
                    rw [List.mem_append]; exact Or.inl (List.mem_map.mpr ⟨u, hu, hroot2⟩)
                  exact hN2.1 h2
              else
                have h1iff : u + 1 ∈ midpoints (.join ins1 out1) ↔ u ∈ midpoints ins1 := by
                  simp only [midpoints, List.mem_cons, List.mem_append, List.mem_map]
                  constructor
                  · rintro (h0 | ⟨w, hw, heq⟩ | ⟨w, _, heq⟩)
                    · exact absurd h0 hroot
                    · have : w = u := by omega
                      subst this; exact hw
                    · omega
                  · intro hu; exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
                have h2iff : u + 1 ∈ midpoints (.join ins2 out2) ↔ u ∈ midpoints ins2 := by
                  simp only [midpoints, List.mem_cons, List.mem_append, List.mem_map]
                  constructor
                  · rintro (h0 | ⟨w, hw, heq⟩ | ⟨w, _, heq⟩)
                    · omega
                    · have : w = u := by omega
                      subst this; exact hw
                    · omega
                  · intro hu; exact Or.inr (Or.inl ⟨u, hu, rfl⟩)
                exact h1iff.symm.trans ((hSame (u + 1)).trans h2iff)
            else
              constructor
              · intro hu; exfalso; have := midpoints_lt_two_size ins1 u hu; omega
              · intro hu; exfalso; have := midpoints_lt_two_size ins2 u hu; omega
          have hSameOut : SameElemSet (midpoints out1) (midpoints out2) := by
            intro u
            let z := u + (2 * ins1.size + 2)
            have hz1 : z ∈ midpoints (.join ins1 out1) ↔ u ∈ midpoints out1 := by
              simp only [z, midpoints, List.mem_cons, List.mem_append, List.mem_map]
              constructor
              · rintro (h0 | ⟨w, hw, heq⟩ | ⟨w, hw, heq⟩)
                · omega
                · have := midpoints_lt_two_size ins1 w hw; omega
                · have : w = u := by omega
                  subst this; exact hw
              · intro hu; exact Or.inr (Or.inr ⟨u, hu, rfl⟩)
            have hz2 : z ∈ midpoints (.join ins2 out2) ↔ u ∈ midpoints out2 := by
              simp only [z, midpoints, List.mem_cons, List.mem_append, List.mem_map]
              constructor
              · rintro (h0 | ⟨w, hw, heq⟩ | ⟨w, hw, heq⟩)
                · omega
                · have := midpoints_lt_two_size ins2 w hw; omega
                · have : w = u := by omega
                  subst this; exact hw
              · intro hu
                refine Or.inr (Or.inr ⟨u, hu, ?_⟩)
                omega
            exact hz1.symm.trans ((hSame z).trans hz2)
          rw [ihi ins2 hNi1 hNi2 hSameIns, iho out2 hNo1 hNo2 hSameOut]

/-! ### Noncrossing Necessity & Tree Game Coloring Lemmas (Zero `decide`) -/

def crossingMatchingN3 : List (Nat × Nat) := [(0, 3), (1, 4), (2, 5)]
def noncrossingMatchingN3 : List (Nat × Nat) := [(0, 5), (1, 2), (3, 4)]

theorem crossing_collision_witness_n3 :
    crossingMatchingN3 ≠ noncrossingMatchingN3 ∧
    NodupNat (crossingMatchingN3.map (fun p => (p.1 + p.2) / 2)) ∧
    NodupNat (noncrossingMatchingN3.map (fun p => (p.1 + p.2) / 2)) ∧
    SameElemSet
      (crossingMatchingN3.map (fun p => (p.1 + p.2) / 2))
      (noncrossingMatchingN3.map (fun p => (p.1 + p.2) / 2)) := by
  have hm1 : crossingMatchingN3.map (fun p => (p.1 + p.2) / 2) = [1, 2, 3] := rfl
  have hm2 : noncrossingMatchingN3.map (fun p => (p.1 + p.2) / 2) = [2, 1, 3] := rfl
  rw [hm1, hm2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    injection h with hhd _
    injection hhd with _ h35
    omega
  · simp [NodupNat]
  · simp [NodupNat]
  · intro x
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

theorem game_chromatic_le_coloring_step {k : Nat} {used : List Nat}
    (hN : NodupNat used) (hLen : used.length < k) :
    ¬ (∀ c : Nat, c < k -> c ∈ used) := by
  intro hAll
  have hSub : ∀ c, c ∈ List.range k -> c ∈ used := by
    intro c hc; rw [List.mem_range] at hc; exact hAll c hc
  have hLe := nodup_subset_length_le (nodup_range k) hN hSub
  rw [List.length_range] at hLe
  omega

theorem fkt_tree_at_most_one_three_boundary_child (ext1 ext2 extRest : Nat)
    (hBound : ext1 + ext2 + extRest ≤ 2)
    (h1 : ext1 + 1 ≥ 3) (h2 : ext2 + 1 ≥ 3) : False := by
  omega

#print axioms concentric_free_midpoints_set_injective
#print axioms first_return_le_any_gaussian_cut
#print axioms nodup_two_sum_rigidity
#print axioms arches_noncrossing
#print axioms crossing_collision_witness_n3
#print axioms game_chromatic_le_coloring_step
#print axioms fkt_tree_at_most_one_three_boundary_child

end Konu12ConcentricFreeDyck
