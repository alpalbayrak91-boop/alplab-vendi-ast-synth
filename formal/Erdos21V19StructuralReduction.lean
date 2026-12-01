-- SPDX-License-Identifier: MIT
import Mathlib.Data.Finset.Card
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Tauto

set_option linter.deprecated false
noncomputable section
namespace Erdos21

/-- An Erdős–Lovász family of order `n`: an intersecting family of `n`-sets such that every set
of size at most `n - 1` is disjoint from some member. -/
def IsErdosLovaszFamily (n : ℕ) (F : Finset (Finset ℕ)) : Prop :=
  (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
    ∀ S : Finset ℕ, S.card ≤ n - 1 → ∃ A ∈ F, Disjoint S A

/-- `f n` is the minimal size of an Erdős–Lovász family of order `n`. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ F : Finset (Finset ℕ), IsErdosLovaszFamily n F ∧ F.card = m}

private lemma disjoint_iff_disjoint_inter_biUnion {F : Finset (Finset ℕ)} {S A : Finset ℕ}
    (hA : A ∈ F) :
    Disjoint S A ↔ Disjoint (S ∩ F.biUnion id) A := by
  constructor
  · intro h
    exact h.mono_left Finset.inter_subset_left
  · intro h
    rw [Finset.disjoint_left] at h ⊢
    intro x hxS hxA
    exact h (Finset.mem_inter.mpr ⟨hxS, Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩⟩) hxA

private lemma isErdosLovaszFamily_iff_powerset (n : ℕ) (F : Finset (Finset ℕ)) :
    IsErdosLovaszFamily n F ↔
      (∀ A ∈ F, A.card = n) ∧ (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) ∧
        ∀ S ∈ (F.biUnion id).powerset, S.card ≤ n - 1 → ∃ A ∈ F, S ∩ A = ∅ := by
  unfold IsErdosLovaszFamily
  constructor
  · rintro ⟨hcard, hinter, hcov⟩
    refine ⟨hcard, hinter, fun S _ hScard => ?_⟩
    obtain ⟨A, hA, hdisj⟩ := hcov S hScard
    exact ⟨A, hA, Finset.disjoint_iff_inter_eq_empty.mp hdisj⟩
  · rintro ⟨hcard, hinter, hcov⟩
    refine ⟨hcard, hinter, fun S hScard => ?_⟩
    have hsub : S ∩ F.biUnion id ∈ (F.biUnion id).powerset :=
      Finset.mem_powerset.mpr Finset.inter_subset_right
    have hcard' : (S ∩ F.biUnion id).card ≤ n - 1 :=
      (Finset.card_le_card Finset.inter_subset_left).trans hScard
    obtain ⟨A, hA, hdisj⟩ := hcov (S ∩ F.biUnion id) hsub hcard'
    exact ⟨A, hA, (disjoint_iff_disjoint_inter_biUnion hA).mpr
      (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)⟩

/-! ## Core Combinatorial Helpers (Degree, Covers, Double Counting) -/

private def deg (F : Finset (Finset ℕ)) (v : ℕ) : ℕ :=
  (F.filter (v ∈ ·)).card

private def avoid (F : Finset (Finset ℕ)) (v : ℕ) : Finset (Finset ℕ) :=
  F.filter (v ∉ ·)

private def HitsAll (S : Finset ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, (S ∩ A).Nonempty

private lemma sum_const_nat_eq {α : Type*} (s : Finset α) (c : ℕ) :
    ∑ _x ∈ s, c = s.card * c := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih =>
    rw [Finset.sum_cons, ih, Finset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

private lemma card_filter_eq_sum_ite {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← Finset.sum_filter, sum_const_nat_eq, mul_one]

private lemma card_filter_add_card_filter_not {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn => hn h),
    Finset.filter_union_filter_not_eq]

private lemma deg_add_avoid_card (F : Finset (Finset ℕ)) (v : ℕ) :
    deg F v + (avoid F v).card = F.card :=
  card_filter_add_card_filter_not F (fun A => v ∈ A)

private lemma exists_superset_subset_card_eq {S U : Finset ℕ} {k : ℕ}
    (hsub : S ⊆ U) (hSk : S.card ≤ k) (hkU : k ≤ U.card) :
    ∃ T, S ⊆ T ∧ T ⊆ U ∧ T.card = k := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hSk
  induction d generalizing S with
  | zero => exact ⟨S, Finset.Subset.rfl, hsub, by omega⟩
  | succ d ih =>
    have hne : (U \ S).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
      omega
    obtain ⟨x, hx⟩ := hne
    have hxU : x ∈ U := (Finset.mem_sdiff.mp hx).1
    have hxS : x ∉ S := (Finset.mem_sdiff.mp hx).2
    have hsub' : insert x S ⊆ U := Finset.insert_subset hxU hsub
    have hcard' : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hxS
    obtain ⟨T, hST, hTU, hTk⟩ := ih hsub' (by omega) (by omega)
    exact ⟨T, (Finset.subset_insert x S).trans hST, hTU, hTk⟩

private lemma not_hitsAll_of_isErdosLovaszFamily {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily n F) {S : Finset ℕ} (hS : S.card ≤ n - 1)
    (hHit : HitsAll S F) : False := by
  obtain ⟨A, hA, hdisj⟩ := hF.2.2 S hS
  obtain ⟨x, hx⟩ := hHit A hA
  exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2

private lemma hitsAll_insert_of_avoid {F : Finset (Finset ℕ)} {v : ℕ} {C : Finset ℕ}
    (hC : HitsAll C (avoid F v)) : HitsAll (insert v C) F := by
  intro A hA
  by_cases hv : v ∈ A
  · exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v C, hv⟩⟩
  · have hA' : A ∈ avoid F v := Finset.mem_filter.mpr ⟨hA, hv⟩
    obtain ⟨y, hy⟩ := hC A hA'
    exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1,
      (Finset.mem_inter.mp hy).2⟩⟩

private lemma exists_cover_of_intersecting :
    ∀ k : ℕ, ∀ G : Finset (Finset ℕ),
      (∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty) →
      (∀ A ∈ G, A.Nonempty) →
      G.card ≤ 2 * k →
      ∃ C : Finset ℕ, C.card ≤ k ∧ HitsAll C G := by
  intro k
  induction k with
  | zero =>
    intro G _ _ hle
    have hG : G = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
    refine ⟨∅, le_rfl, ?_⟩
    intro A hA
    simp [hG] at hA
  | succ k ih =>
    intro G hInt hNE hle
    by_cases hG0 : G = ∅
    · refine ⟨∅, Nat.zero_le _, ?_⟩
      intro A hA
      simp [hG0] at hA
    · obtain ⟨A, hA⟩ := Finset.nonempty_iff_ne_empty.mpr hG0
      by_cases hG1 : (G.erase A) = ∅
      · obtain ⟨x, hxA⟩ := hNE A hA
        refine ⟨{x}, by simp, ?_⟩
        intro E hE
        by_cases hEA : E = A
        · subst hEA
          exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_singleton_self x, hxA⟩⟩
        · exfalso
          have hmem : E ∈ G.erase A := Finset.mem_erase.mpr ⟨hEA, hE⟩
          simp [hG1] at hmem
      · obtain ⟨B, hB'⟩ := Finset.nonempty_iff_ne_empty.mpr hG1
        have hBA : B ≠ A := (Finset.mem_erase.mp hB').1
        have hB : B ∈ G := (Finset.mem_erase.mp hB').2
        obtain ⟨x, hxAB⟩ := hInt A hA B hB
        have hxA : x ∈ A := (Finset.mem_inter.mp hxAB).1
        have hxB : x ∈ B := (Finset.mem_inter.mp hxAB).2
        let G' := (G.erase A).erase B
        have hG'sub : G' ⊆ G := (Finset.erase_subset B _).trans (Finset.erase_subset A G)
        have hG'card : G'.card ≤ 2 * k := by
          have h1 : (G.erase A).card = G.card - 1 := Finset.card_erase_of_mem hA
          have h2 : G'.card = (G.erase A).card - 1 := Finset.card_erase_of_mem hB'
          omega
        obtain ⟨C, hCcard, hChit⟩ := ih G'
          (fun X hX Y hY => hInt X (hG'sub hX) Y (hG'sub hY))
          (fun X hX => hNE X (hG'sub hX))
          hG'card
        refine ⟨insert x C, ?_, ?_⟩
        · exact (Finset.card_insert_le x C).trans (Nat.succ_le_succ hCcard)
        · intro E hE
          by_cases hEA : E = A
          · subst hEA
            exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_self x C, hxA⟩⟩
          · by_cases hEB : E = B
            · subst hEB
              exact ⟨x, Finset.mem_inter.mpr ⟨Finset.mem_insert_self x C, hxB⟩⟩
            · have hEG' : E ∈ G' :=
                Finset.mem_erase.mpr ⟨hEB, Finset.mem_erase.mpr ⟨hEA, hE⟩⟩
              obtain ⟨y, hy⟩ := hChit E hEG'
              exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1,
                (Finset.mem_inter.mp hy).2⟩⟩

private lemma two_le_deg_of_isErdosLovaszFamily {n : ℕ} (hn : 2 ≤ n) {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily n F) {v : ℕ} (hv : v ∈ F.biUnion id) :
    2 ≤ deg F v := by
  obtain ⟨A, hAF, hvA⟩ := Finset.mem_biUnion.mp hv
  simp only [id_eq] at hvA
  by_contra hlt
  have huniq : ∀ B ∈ F, v ∈ B → B = A := by
    intro B hBF hvB
    by_contra hBA
    have hsub : ({A, B} : Finset (Finset ℕ)) ⊆ F.filter (v ∈ ·) := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hAF, hvA⟩
      · exact Finset.mem_filter.mpr ⟨hBF, hvB⟩
    have h2 : 2 ≤ deg F v := by
      have hc : ({A, B} : Finset (Finset ℕ)).card = 2 := Finset.card_pair (Ne.symm hBA)
      exact hc ▸ Finset.card_le_card hsub
    exact hlt h2
  let S := A.erase v
  have hScard : S.card = n - 1 := by
    dsimp only [S]
    rw [Finset.card_erase_of_mem hvA, hF.1 A hAF]
  have hHit : HitsAll S F := by
    intro B hBF
    by_cases hBA : B = A
    · rw [hBA]
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨y, hyS⟩ := hSne
      exact ⟨y, Finset.mem_inter.mpr ⟨hyS, Finset.erase_subset v A hyS⟩⟩
    · have hvB : v ∉ B := fun hvB => hBA (huniq B hBF hvB)
      obtain ⟨y, hy⟩ := hF.2.1 A hAF B hBF
      have hyA : y ∈ A := (Finset.mem_inter.mp hy).1
      have hyB : y ∈ B := (Finset.mem_inter.mp hy).2
      have hyv : y ≠ v := fun h => hvB (h ▸ hyB)
      exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨hyv, hyA⟩, hyB⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hHit

private lemma sum_deg_eq {n : ℕ} {F : Finset (Finset ℕ)} (hU : ∀ A ∈ F, A.card = n) :
    ∑ v ∈ F.biUnion id, deg F v = n * F.card := by
  have h1 : ∑ v ∈ F.biUnion id, deg F v =
      ∑ v ∈ F.biUnion id, ∑ A ∈ F, if v ∈ A then 1 else 0 := by
    refine Finset.sum_congr rfl fun v _ => ?_
    exact card_filter_eq_sum_ite F (v ∈ ·)
  rw [h1, Finset.sum_comm]
  have h2 : ∀ A ∈ F, (∑ v ∈ F.biUnion id, if v ∈ A then 1 else 0) = n := by
    intro A hA
    rw [← card_filter_eq_sum_ite]
    have hfilt : (F.biUnion id).filter (· ∈ A) = A := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq, and_iff_right_iff_imp]
      intro hxA
      exact ⟨A, hA, hxA⟩
    rw [hfilt, hU A hA]
  rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_comm]

private lemma sum_deg_sub_one_ge {F : Finset (Finset ℕ)}
    (hInt : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) {A : Finset ℕ} (hA : A ∈ F) :
    F.card - 1 ≤ ∑ v ∈ A, (deg F v - 1) := by
  have h1 : ∑ v ∈ A, (deg F v - 1) =
      ∑ v ∈ A, ∑ B ∈ F.erase A, if v ∈ B then 1 else 0 := by
    refine Finset.sum_congr rfl fun v hvA => ?_
    rw [← card_filter_eq_sum_ite]
    have heq : (F.erase A).filter (v ∈ ·) = (F.filter (v ∈ ·)).erase A := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, hvA⟩)]
    rfl
  rw [h1, Finset.sum_comm]
  have h2 : ∑ _B ∈ F.erase A, 1 ≤ ∑ B ∈ F.erase A, ∑ v ∈ A, if v ∈ B then 1 else 0 := by
    refine Finset.sum_le_sum fun B hB => ?_
    rw [← card_filter_eq_sum_ite]
    obtain ⟨x, hx⟩ := hInt A hA B (Finset.mem_of_mem_erase hB)
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr (Finset.mem_inter.mp hx)⟩
  simpa [Finset.card_erase_of_mem hA] using h2

private lemma exists_deg_ge_three {n : ℕ} {F : Finset (Finset ℕ)}
    (hU : ∀ A ∈ F, A.card = n)
    (hInt : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty)
    (hcard : n + 2 ≤ F.card) :
    ∃ v ∈ F.biUnion id, 3 ≤ deg F v := by
  have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A, hA⟩ := hFne
  by_contra hno
  push Not at hno
  have hle : ∑ v ∈ A, (deg F v - 1) ≤ ∑ _v ∈ A, 1 := by
    refine Finset.sum_le_sum fun v hvA => ?_
    have hv : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
    have := hno v hv
    omega
  have hge := sum_deg_sub_one_ge hInt hA
  have hsum1 : ∑ _v ∈ A, 1 = n := by simp [hU A hA]
  omega

private lemma double_count_pairs {F : Finset (Finset ℕ)}
    (hInt : ∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) :
    F.card * (F.card - 1) ≤ ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := by
  have h1 : F.card * (F.card - 1) ≤ ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) := by
    calc F.card * (F.card - 1)
        = ∑ _A ∈ F, (F.card - 1) := by simp
      _ ≤ ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) :=
          Finset.sum_le_sum fun A hA => sum_deg_sub_one_ge hInt hA
  have h2 : ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) =
      ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := by
    have hAeq : ∀ A ∈ F,
        ∑ v ∈ A, (deg F v - 1) =
          ∑ v ∈ F.biUnion id, if v ∈ A then deg F v - 1 else 0 := by
      intro A hA
      rw [← Finset.sum_filter]
      have hfilt : (F.biUnion id).filter (· ∈ A) = A := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq, and_iff_right_iff_imp]
        intro hxA
        exact ⟨A, hA, hxA⟩
      rw [hfilt]
    rw [Finset.sum_congr rfl hAeq, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.sum_filter, sum_const_nat_eq]
    rfl
  omega


/-- Any 5-uniform intersecting family with at most 7 edges has a 3-cover. -/
private lemma exists_three_cover_of_five_le_seven {G : Finset (Finset ℕ)}
    (hU : ∀ A ∈ G, A.card = 5)
    (hInt : ∀ A ∈ G, ∀ B ∈ G, (A ∩ B).Nonempty)
    (hcard : G.card ≤ 7) :
    ∃ C : Finset ℕ, C.card ≤ 3 ∧ HitsAll C G := by
  have hNE : ∀ A ∈ G, A.Nonempty := fun A hA => Finset.card_pos.mp (by rw [hU A hA]; omega)
  by_cases hle6 : G.card ≤ 6
  · exact exists_cover_of_intersecting 3 G hInt hNE (by omega)
  · have h7 : G.card = 7 := by omega
    obtain ⟨u, _, hu3⟩ := exists_deg_ge_three hU hInt (by omega)
    have hav : (avoid G u).card ≤ 4 := by
      have := deg_add_avoid_card G u
      omega
    obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 2 (avoid G u)
      (fun A hA B hB => hInt A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      (fun A hA => hNE A (Finset.mem_filter.mp hA).1)
      (by omega)
    exact ⟨insert u C, (Finset.card_insert_le u C).trans (by omega), hitsAll_insert_of_avoid hChit⟩

/-- Barát–Wanless (2021) Proposition 6.3 + degree peeling: every Erdős–Lovász 5-family
has at least 12 edges. -/
private lemma card_ge_twelve_of_isErdosLovaszFamily_five {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) : 12 ≤ F.card := by
  by_contra hlt
  have hNE : ∀ A ∈ F, A.Nonempty := fun A hA => Finset.card_pos.mp (by rw [hF.1 A hA]; omega)
  by_cases hle8 : F.card ≤ 8
  · obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 4 F hF.2.1 hNE (by omega)
    exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hChit
  by_cases h9 : F.card = 9
  · obtain ⟨v, _, hv3⟩ := exists_deg_ge_three hF.1 hF.2.1 (by omega)
    have hav : (avoid F v).card ≤ 6 := by
      have := deg_add_avoid_card F v
      omega
    obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 3 (avoid F v)
      (fun A hA B hB => hF.2.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      (fun A hA => hNE A (Finset.mem_filter.mp hA).1)
      (by omega)
    exact not_hitsAll_of_isErdosLovaszFamily hF
      ((Finset.card_insert_le v C).trans (by omega))
      (hitsAll_insert_of_avoid hChit)
  by_cases h10 : F.card = 10
  · obtain ⟨v, _, hv3⟩ := exists_deg_ge_three hF.1 hF.2.1 (by omega)
    have hav : (avoid F v).card ≤ 7 := by
      have := deg_add_avoid_card F v
      omega
    obtain ⟨C, hCcard, hChit⟩ := exists_three_cover_of_five_le_seven
      (fun A hA => hF.1 A (Finset.mem_filter.mp hA).1)
      (fun A hA B hB => hF.2.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      hav
    exact not_hitsAll_of_isErdosLovaszFamily hF
      ((Finset.card_insert_le v C).trans (by omega))
      (hitsAll_insert_of_avoid hChit)
  have h11 : F.card = 11 := by omega
  have hdeg_le3 : ∀ v, deg F v ≤ 3 := by
    intro v
    by_contra hgt
    have hav : (avoid F v).card ≤ 7 := by
      have := deg_add_avoid_card F v
      omega
    obtain ⟨C, hCcard, hChit⟩ := exists_three_cover_of_five_le_seven
      (fun A hA => hF.1 A (Finset.mem_filter.mp hA).1)
      (fun A hA B hB => hF.2.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      hav
    exact not_hitsAll_of_isErdosLovaszFamily hF
      ((Finset.card_insert_le v C).trans (by omega))
      (hitsAll_insert_of_avoid hChit)
  let V := F.biUnion id
  let U := V.filter (fun v => deg F v = 3)
  let W := V.filter (fun v => ¬(deg F v = 3))
  have hW_deg2 : ∀ v ∈ W, deg F v = 2 := by
    intro v hv
    have hvV := (Finset.mem_filter.mp hv).1
    have hne3 := (Finset.mem_filter.mp hv).2
    have hge2 := two_le_deg_of_isErdosLovaszFamily (by omega) hF hvV
    have hle3 := hdeg_le3 v
    omega
  have hsum_deg : ∑ v ∈ V, deg F v = 55 := by
    have h1 : ∑ v ∈ V, deg F v = 5 * F.card := sum_deg_eq hF.1
    omega
  have hsum_split : 3 * U.card + 2 * W.card = 55 := by
    have hpart : ∑ v ∈ V, deg F v = (∑ v ∈ U, deg F v) + (∑ v ∈ W, deg F v) :=
      (Finset.sum_filter_add_sum_filter_not V (fun v => deg F v = 3) (deg F)).symm
    have hUsum : ∑ v ∈ U, deg F v = 3 * U.card := by
      rw [Finset.sum_congr rfl (fun v hv => (Finset.mem_filter.mp hv).2),
        sum_const_nat_eq, mul_comm]
    have hWsum : ∑ v ∈ W, deg F v = 2 * W.card := by
      rw [Finset.sum_congr rfl hW_deg2, sum_const_nat_eq, mul_comm]
    omega
  have hpairs : 110 ≤ ∑ v ∈ V, deg F v * (deg F v - 1) := by
    have h1 : F.card * (F.card - 1) ≤ ∑ v ∈ V, deg F v * (deg F v - 1) :=
      double_count_pairs hF.2.1
    rw [h11] at h1
    omega
  have hpairs_split : ∑ v ∈ V, deg F v * (deg F v - 1) = 6 * U.card + 2 * W.card := by
    have hpart : ∑ v ∈ V, deg F v * (deg F v - 1) =
        (∑ v ∈ U, deg F v * (deg F v - 1)) + (∑ v ∈ W, deg F v * (deg F v - 1)) :=
      (Finset.sum_filter_add_sum_filter_not V (fun v => deg F v = 3)
        (fun v => deg F v * (deg F v - 1))).symm
    have hUsum : ∑ v ∈ U, deg F v * (deg F v - 1) = 6 * U.card := by
      have : ∀ v ∈ U, deg F v * (deg F v - 1) = 6 := fun v hv => by
        rw [(Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl this, sum_const_nat_eq, mul_comm]
    have hWsum : ∑ v ∈ W, deg F v * (deg F v - 1) = 2 * W.card := by
      have : ∀ v ∈ W, deg F v * (deg F v - 1) = 2 := fun v hv => by
        rw [hW_deg2 v hv]
      rw [Finset.sum_congr rfl this, sum_const_nat_eq, mul_comm]
    omega
  omega


/-- Structural reduction for the remaining `|F| = 12` case (Barát–Wanless 2021, Section 6.2 &
Lemma 6.4): any hypothetical 12-edge Erdős–Lovász 5-family has vertex degrees in `{2, 3, 4}`
and `15 ≤ |V(F)| ≤ 21`. -/
theorem card_twelve_five_structural_bounds {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (∀ v ∈ F.biUnion id, 2 ≤ (F.filter (v ∈ ·)).card ∧ (F.filter (v ∈ ·)).card ≤ 4) ∧
      15 ≤ (F.biUnion id).card ∧ (F.biUnion id).card ≤ 21 := by
  have hdeg_le4 : ∀ v, deg F v ≤ 4 := by
    intro v
    by_contra hgt
    have hav : (avoid F v).card ≤ 7 := by
      have := deg_add_avoid_card F v
      omega
    obtain ⟨C, hCcard, hChit⟩ := exists_three_cover_of_five_le_seven
      (fun A hA => hF.1 A (Finset.mem_filter.mp hA).1)
      (fun A hA B hB => hF.2.1 A (Finset.mem_filter.mp hA).1 B (Finset.mem_filter.mp hB).1)
      hav
    exact not_hitsAll_of_isErdosLovaszFamily hF
      ((Finset.card_insert_le v C).trans (by omega))
      (hitsAll_insert_of_avoid hChit)
  have hdeg_bounds : ∀ v ∈ F.biUnion id, 2 ≤ deg F v ∧ deg F v ≤ 4 :=
    fun v hv => ⟨two_le_deg_of_isErdosLovaszFamily (by omega) hF hv, hdeg_le4 v⟩
  have hsum_deg : ∑ v ∈ F.biUnion id, deg F v = 60 := by
    have := sum_deg_eq hF.1
    omega
  have hV_ge15 : 15 ≤ (F.biUnion id).card := by
    have hle : ∑ v ∈ F.biUnion id, deg F v ≤ ∑ _v ∈ F.biUnion id, 4 :=
      Finset.sum_le_sum fun v _ => hdeg_le4 v
    rw [sum_const_nat_eq] at hle
    omega
  have hV_le21 : (F.biUnion id).card ≤ 21 := by
    have hpairs : 132 ≤ ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := by
      have h1 := double_count_pairs hF.2.1
      rw [h12] at h1
      omega
    have hlin : ∑ v ∈ F.biUnion id, (deg F v * (deg F v - 1) + 8) ≤
        ∑ v ∈ F.biUnion id, 5 * deg F v := by
      refine Finset.sum_le_sum fun v hv => ?_
      have ⟨h2, h4⟩ := hdeg_bounds v hv
      have hd : deg F v = 2 ∨ deg F v = 3 ∨ deg F v = 4 := by omega
      rcases hd with h | h | h <;> simp [h]
    rw [Finset.sum_add_distrib, sum_const_nat_eq, ← Finset.mul_sum] at hlin
    omega
  exact ⟨hdeg_bounds, hV_ge15, hV_le21⟩

private lemma sum_deg_sub_one_eq_sum_inter_card {F : Finset (Finset ℕ)} {A : Finset ℕ}
    (hA : A ∈ F) :
    ∑ v ∈ A, (deg F v - 1) = ∑ B ∈ F.erase A, (A ∩ B).card := by
  have h1 : ∑ v ∈ A, (deg F v - 1) =
      ∑ v ∈ A, ∑ B ∈ F.erase A, if v ∈ B then 1 else 0 := by
    refine Finset.sum_congr rfl fun v hvA => ?_
    rw [← card_filter_eq_sum_ite]
    have heq : (F.erase A).filter (v ∈ ·) = (F.filter (v ∈ ·)).erase A := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_erase]
      tauto
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, hvA⟩)]
    rfl
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => ?_
  rw [← card_filter_eq_sum_ite]
  have heq : A.filter (· ∈ B) = A ∩ B := by
    ext x
    simp [Finset.mem_inter]
  rw [heq]

private lemma sum_deg_mul_sub_one_eq_sum_edge_sum (F : Finset (Finset ℕ)) :
    ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) = ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := by
  have hAeq : ∀ A ∈ F,
      ∑ v ∈ A, (deg F v - 1) =
        ∑ v ∈ F.biUnion id, if v ∈ A then deg F v - 1 else 0 := by
    intro A hA
    rw [← Finset.sum_filter]
    have hfilt : (F.biUnion id).filter (· ∈ A) = A := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_biUnion, id_eq, and_iff_right_iff_imp]
      intro hxA
      exact ⟨A, hA, hxA⟩
    rw [hfilt]
  rw [Finset.sum_congr rfl hAeq, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_filter, sum_const_nat_eq]
  rfl

/-- Exact vertex-count and degree-multiplicity equations for any hypothetical 12-edge
Erdős–Lovász 5-family (`n2 + n3 + n4 = |V|`, `2*n2 + 3*n3 + 4*n4 = 60`,
`2*|V| + n3 + 2*n4 = 60`). -/
theorem card_twelve_five_vertex_count_eq {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    let V := F.biUnion id
    let V2 := V.filter (fun v => (F.filter (v ∈ ·)).card = 2)
    let V3 := V.filter (fun v => (F.filter (v ∈ ·)).card = 3)
    let V4 := V.filter (fun v => (F.filter (v ∈ ·)).card = 4)
    V.card = V2.card + V3.card + V4.card ∧
      2 * V2.card + 3 * V3.card + 4 * V4.card = 60 ∧
      2 * V.card + V3.card + 2 * V4.card = 60 := by
  intro V V2 V3 V4
  have hdeg_bounds : ∀ v ∈ V, 2 ≤ deg F v ∧ deg F v ≤ 4 := by
    have ⟨hb, _, _⟩ := card_twelve_five_structural_bounds hF h12
    exact hb
  let Vne4 := V.filter (fun v => ¬(deg F v = 4))
  have hV_split4 : V4.card + Vne4.card = V.card :=
    card_filter_add_card_filter_not V (fun v => deg F v = 4)
  have hV3_eq : Vne4.filter (fun v => deg F v = 3) = V3 := by
    ext v
    simp only [Vne4, V3, Finset.mem_filter]
    change (v ∈ V ∧ ¬deg F v = 4) ∧ deg F v = 3 ↔ v ∈ V ∧ deg F v = 3
    constructor
    · rintro ⟨⟨hv, _⟩, h3⟩; exact ⟨hv, h3⟩
    · rintro ⟨hv, h3⟩; exact ⟨⟨hv, by omega⟩, h3⟩
  have hV2_eq : Vne4.filter (fun v => ¬(deg F v = 3)) = V2 := by
    ext v
    simp only [Vne4, V2, Finset.mem_filter]
    change (v ∈ V ∧ ¬deg F v = 4) ∧ ¬deg F v = 3 ↔ v ∈ V ∧ deg F v = 2
    constructor
    · rintro ⟨⟨hv, hne4⟩, hne3⟩
      have ⟨h2, h4⟩ := hdeg_bounds v hv
      exact ⟨hv, by omega⟩
    · rintro ⟨hv, h2⟩
      exact ⟨⟨hv, by omega⟩, by omega⟩
  have hVne4_split : V3.card + V2.card = Vne4.card := by
    have h := card_filter_add_card_filter_not Vne4 (fun v => deg F v = 3)
    rw [hV3_eq, hV2_eq] at h
    exact h
  have hsum_deg : ∑ v ∈ V, deg F v = 60 := by
    have h := sum_deg_eq hF.1
    change ∑ v ∈ V, deg F v = 5 * F.card at h
    omega
  have hsum_split : ∑ v ∈ V, deg F v = 2 * V2.card + 3 * V3.card + 4 * V4.card := by
    have hs4 : ∑ v ∈ V, deg F v = (∑ v ∈ V4, deg F v) + (∑ v ∈ Vne4, deg F v) :=
      (Finset.sum_filter_add_sum_filter_not V (fun v => deg F v = 4) (deg F)).symm
    have hs3 : ∑ v ∈ Vne4, deg F v = (∑ v ∈ V3, deg F v) + (∑ v ∈ V2, deg F v) := by
      have h := (Finset.sum_filter_add_sum_filter_not Vne4 (fun v => deg F v = 3) (deg F)).symm
      rw [hV3_eq, hV2_eq] at h
      exact h
    have h4sum : ∑ v ∈ V4, deg F v = 4 * V4.card := by
      have h4 : ∀ v ∈ V4, deg F v = 4 := fun v hv => (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl h4, sum_const_nat_eq, mul_comm]
    have h3sum : ∑ v ∈ V3, deg F v = 3 * V3.card := by
      have h3 : ∀ v ∈ V3, deg F v = 3 := fun v hv => (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl h3, sum_const_nat_eq, mul_comm]
    have h2sum : ∑ v ∈ V2, deg F v = 2 * V2.card := by
      have h2 : ∀ v ∈ V2, deg F v = 2 := fun v hv => (Finset.mem_filter.mp hv).2
      rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_comm]
    omega
  omega

/-- Exact ordered-pair excess identity and bound for any hypothetical 12-edge Erdős–Lovász
5-family: `excess + n3 = 8 * (21 - |V|)` and `excess ≤ 8 * (21 - |V|)`. -/
theorem card_twelve_five_excess_bound {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    let V := F.biUnion id
    let pairSum := ∑ v ∈ V, (F.filter (v ∈ ·)).card * ((F.filter (v ∈ ·)).card - 1)
    let n3 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card
    132 ≤ pairSum ∧
      (pairSum - 132) + n3 = 8 * (21 - V.card) ∧
      pairSum - 132 ≤ 8 * (21 - V.card) := by
  intro V pairSum n3
  have hstruct := card_twelve_five_structural_bounds hF h12
  have hdeg_bounds : ∀ v ∈ V, 2 ≤ deg F v ∧ deg F v ≤ 4 := hstruct.1
  have hV21 : V.card ≤ 21 := hstruct.2.2
  have hpairs : 132 ≤ pairSum := by
    have h1 := double_count_pairs hF.2.1
    rw [h12] at h1
    change 12 * (12 - 1) ≤ pairSum at h1
    omega
  have hsum_deg : ∑ v ∈ V, deg F v = 60 := by
    have h := sum_deg_eq hF.1
    change ∑ v ∈ V, deg F v = 5 * F.card at h
    omega
  have hpt_id : ∑ v ∈ V, (deg F v * (deg F v - 1) + (if deg F v = 3 then 1 else 0) + 8) =
      ∑ v ∈ V, 5 * deg F v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    have ⟨h2, h4⟩ := hdeg_bounds v hv
    have hd : deg F v = 2 ∨ deg F v = 3 ∨ deg F v = 4 := by omega
    rcases hd with h | h | h <;> simp [h]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq, ← Finset.mul_sum] at hpt_id
  have hn3_eq : ∑ v ∈ V, (if deg F v = 3 then 1 else 0) = n3 := by
    rw [← card_filter_eq_sum_ite]
    rfl
  rw [hn3_eq] at hpt_id
  change pairSum + n3 + V.card * 8 = 5 * ∑ v ∈ V, deg F v at hpt_id
  omega

/-- Elimination of the extremal `|V| = 21` (`n2 = 12, n3 = 0, n4 = 9`) profile:
zero excess forces linearity (`|A ∩ B| = 1`), every edge has 3 degree-4 vertices covering
`1 + 3 + 3 + 3 = 10` edges, and the remaining 2 intersecting edges yield a 4-cover. -/
theorem card_twelve_five_v21_impossible {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (F.biUnion id).card ≠ 21 := by
  intro h21
  let V := F.biUnion id
  have hV21 : V.card = 21 := h21
  have hdeg_bounds : ∀ v ∈ V, 2 ≤ deg F v ∧ deg F v ≤ 4 :=
    (card_twelve_five_structural_bounds hF h12).1
  have ⟨hpairs_ge, hexcess_eq, _⟩ := card_twelve_five_excess_bound hF h12
  change 132 ≤ ∑ v ∈ V, deg F v * (deg F v - 1) at hpairs_ge
  change (∑ v ∈ V, deg F v * (deg F v - 1) - 132) +
    (V.filter (fun v => deg F v = 3)).card = 8 * (21 - V.card) at hexcess_eq
  have hpair_eq : ∑ v ∈ V, deg F v * (deg F v - 1) = 132 := by omega
  have hn3_zero : (V.filter (fun v => deg F v = 3)).card = 0 := by omega
  have hdeg_2_or_4 : ∀ v ∈ V, deg F v = 2 ∨ deg F v = 4 := by
    intro v hv
    have ⟨h2, h4⟩ := hdeg_bounds v hv
    have hne3 : deg F v ≠ 3 := by
      intro h3
      have hpos : 0 < (V.filter (fun u => deg F u = 3)).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, h3⟩⟩
      omega
    omega
  have hA_sum : ∀ A ∈ F, ∑ v ∈ A, (deg F v - 1) = 11 := by
    intro A hA
    have hge : 11 ≤ ∑ v ∈ A, (deg F v - 1) := by
      have h := sum_deg_sub_one_ge hF.2.1 hA
      omega
    by_contra hne
    have hlt : 11 < ∑ v ∈ A, (deg F v - 1) := by omega
    have hstrict : ∑ _B ∈ F, 11 < ∑ B ∈ F, ∑ v ∈ B, (deg F v - 1) :=
      Finset.sum_lt_sum (fun B hB => by have h := sum_deg_sub_one_ge hF.2.1 hB; omega)
        ⟨A, hA, hlt⟩
    rw [sum_const_nat_eq, h12, sum_deg_mul_sub_one_eq_sum_edge_sum] at hstrict
    change 12 * 11 < ∑ v ∈ V, deg F v * (deg F v - 1) at hstrict
    omega
  have hlin : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → (A ∩ B).card = 1 := by
    intro A hA B hB hne
    have hBerase : B ∈ F.erase A := Finset.mem_erase.mpr ⟨Ne.symm hne, hB⟩
    have hge1 : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr (hF.2.1 A hA B hB)
    by_contra hne1
    have hlt1 : 1 < (A ∩ B).card := by omega
    have hstrict : ∑ _E ∈ F.erase A, 1 < ∑ E ∈ F.erase A, (A ∩ E).card :=
      Finset.sum_lt_sum
        (fun E hE => Finset.card_pos.mpr (hF.2.1 A hA E (Finset.mem_of_mem_erase hE)))
        ⟨B, hBerase, hlt1⟩
    rw [sum_const_nat_eq, Finset.card_erase_of_mem hA, h12, mul_one,
      ← sum_deg_sub_one_eq_sum_inter_card hA, hA_sum A hA] at hstrict
    omega
  obtain ⟨A, hA⟩ := Finset.card_pos.mp (by omega : 0 < F.card)
  let UA := A.filter (fun v => deg F v = 4)
  let WA := A.filter (fun v => ¬(deg F v = 4))
  have hUA_WA : UA.card + WA.card = 5 := by
    have h := card_filter_add_card_filter_not A (fun v => deg F v = 4)
    rw [hF.1 A hA] at h
    exact h
  have hWA_deg2 : ∀ v ∈ WA, deg F v = 2 := by
    intro v hv
    have hvA := (Finset.mem_filter.mp hv).1
    have hne4 := (Finset.mem_filter.mp hv).2
    have hvV : v ∈ V := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
    rcases hdeg_2_or_4 v hvV with h2 | h4
    · exact h2
    · exact False.elim (hne4 h4)
  have hA_split : ∑ v ∈ A, (deg F v - 1) = 3 * UA.card + WA.card := by
    have hs : ∑ v ∈ A, (deg F v - 1) =
        (∑ v ∈ UA, (deg F v - 1)) + (∑ v ∈ WA, (deg F v - 1)) :=
      (Finset.sum_filter_add_sum_filter_not A (fun v => deg F v = 4)
        (fun v => deg F v - 1)).symm
    have hsU : ∑ v ∈ UA, (deg F v - 1) = 3 * UA.card := by
      have : ∀ v ∈ UA, deg F v - 1 = 3 := fun v hv => by rw [(Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl this, sum_const_nat_eq, mul_comm]
    have hsW : ∑ v ∈ WA, (deg F v - 1) = WA.card := by
      have : ∀ v ∈ WA, deg F v - 1 = 1 := fun v hv => by rw [hWA_deg2 v hv]
      rw [Finset.sum_congr rfl this, sum_const_nat_eq, mul_one]
    omega
  have hUA_card : UA.card = 3 := by
    have := hA_sum A hA
    omega
  obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hUA_eq⟩ := Finset.card_eq_three.mp hUA_card
  have hu1_mem : u₁ ∈ UA := by rw [hUA_eq]; simp
  have hu2_mem : u₂ ∈ UA := by rw [hUA_eq]; simp
  have hu3_mem : u₃ ∈ UA := by rw [hUA_eq]; simp
  have hu1A : u₁ ∈ A := (Finset.mem_filter.mp hu1_mem).1
  have hu2A : u₂ ∈ A := (Finset.mem_filter.mp hu2_mem).1
  have hu3A : u₃ ∈ A := (Finset.mem_filter.mp hu3_mem).1
  have hu1_deg : deg F u₁ = 4 := (Finset.mem_filter.mp hu1_mem).2
  have hu2_deg : deg F u₂ = 4 := (Finset.mem_filter.mp hu2_mem).2
  have hu3_deg : deg F u₃ = 4 := (Finset.mem_filter.mp hu3_mem).2
  let G₁ := (F.erase A).filter (u₁ ∈ ·)
  let G₂ := (F.erase A).filter (u₂ ∈ ·)
  let G₃ := (F.erase A).filter (u₃ ∈ ·)
  have hG_card : ∀ u ∈ A, deg F u = 4 → ((F.erase A).filter (u ∈ ·)).card = 3 := by
    intro u huA hudeg
    have heq : (F.erase A).filter (u ∈ ·) = (F.filter (u ∈ ·)).erase A := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, huA⟩)]
    change deg F u - 1 = 3
    rw [hudeg]
  have hG1_card : G₁.card = 3 := hG_card u₁ hu1A hu1_deg
  have hG2_card : G₂.card = 3 := hG_card u₂ hu2A hu2_deg
  have hG3_card : G₃.card = 3 := hG_card u₃ hu3A hu3_deg
  have hG_disj : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      Disjoint ((F.erase A).filter (x ∈ ·)) ((F.erase A).filter (y ∈ ·)) := by
    intro x hxA y hyA hxy
    rw [Finset.disjoint_left]
    intro B hBx hBy
    have hBA : B ≠ A := (Finset.mem_erase.mp (Finset.mem_filter.mp hBx).1).1
    have hBF : B ∈ F := (Finset.mem_erase.mp (Finset.mem_filter.mp hBx).1).2
    have hxB : x ∈ B := (Finset.mem_filter.mp hBx).2
    have hyB : y ∈ B := (Finset.mem_filter.mp hBy).2
    have hsub : ({x, y} : Finset ℕ) ⊆ A ∩ B := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxA, hxB⟩
      · exact Finset.mem_inter.mpr ⟨hyA, hyB⟩
    have h2 : 2 ≤ (A ∩ B).card := by
      have hc : ({x, y} : Finset ℕ).card = 2 := Finset.card_pair hxy
      exact hc ▸ Finset.card_le_card hsub
    have h1 := hlin A hA B hBF (Ne.symm hBA)
    omega
  have hd12 : Disjoint G₁ G₂ := hG_disj u₁ hu1A u₂ hu2A hu12
  have hd13 : Disjoint G₁ G₃ := hG_disj u₁ hu1A u₃ hu3A hu13
  have hd23 : Disjoint G₂ G₃ := hG_disj u₂ hu2A u₃ hu3A hu23
  have hd12_3 : Disjoint (G₁ ∪ G₂) G₃ := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  let G123 := (G₁ ∪ G₂) ∪ G₃
  have hG123_card : G123.card = 9 := by
    dsimp only [G123]
    rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
      hG1_card, hG2_card, hG3_card]
  have hA_not_G123 : A ∉ G123 := by
    intro hmem
    simp only [G123, G₁, G₂, G₃, Finset.mem_union, Finset.mem_filter, Finset.mem_erase] at hmem
    rcases hmem with (⟨⟨hne, _⟩, _⟩ | ⟨⟨hne, _⟩, _⟩) | ⟨⟨hne, _⟩, _⟩ <;> exact hne rfl
  let H := insert A G123
  have hH_card : H.card = 10 := by
    dsimp only [H]
    rw [Finset.card_insert_of_notMem hA_not_G123, hG123_card]
  have hH_sub : H ⊆ F := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB'
    · exact hA
    · simp only [G123, G₁, G₂, G₃, Finset.mem_union, Finset.mem_filter, Finset.mem_erase] at hB'
      rcases hB' with (⟨⟨_, hBF⟩, _⟩ | ⟨⟨_, hBF⟩, _⟩) | ⟨⟨_, hBF⟩, _⟩ <;> exact hBF
  let R := F \ H
  have hR_card : R.card = 2 := by
    dsimp only [R]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hH_sub, h12, hH_card]
  have hNE : ∀ E ∈ F, E.Nonempty := fun E hE => Finset.card_pos.mp (by rw [hF.1 E hE]; omega)
  obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 1 R
    (fun X hX Y hY => hF.2.1 X (Finset.sdiff_subset hX) Y (Finset.sdiff_subset hY))
    (fun X hX => hNE X (Finset.sdiff_subset hX))
    (by omega)
  let S := insert u₁ (insert u₂ (insert u₃ C))
  have hScard : S.card ≤ 4 := by
    dsimp only [S]
    have h1 := Finset.card_insert_le u₁ (insert u₂ (insert u₃ C))
    have h2 := Finset.card_insert_le u₂ (insert u₃ C)
    have h3 := Finset.card_insert_le u₃ C
    omega
  have hSHit : HitsAll S F := by
    intro E hEF
    by_cases hEA : E = A
    · subst hEA
      exact ⟨u₁, Finset.mem_inter.mpr ⟨Finset.mem_insert_self u₁ _, hu1A⟩⟩
    · by_cases h1 : u₁ ∈ E
      · exact ⟨u₁, Finset.mem_inter.mpr ⟨Finset.mem_insert_self u₁ _, h1⟩⟩
      · by_cases h2 : u₂ ∈ E
        · exact ⟨u₂, Finset.mem_inter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self u₂ _), h2⟩⟩
        · by_cases h3 : u₃ ∈ E
          · exact ⟨u₃, Finset.mem_inter.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self u₃ C)),
                h3⟩⟩
          · have hER : E ∈ R := by
              refine Finset.mem_sdiff.mpr ⟨hEF, ?_⟩
              intro hEH
              rcases Finset.mem_insert.mp hEH with rfl | hEG
              · exact hEA rfl
              · simp only [G123, G₁, G₂, G₃, Finset.mem_union, Finset.mem_filter] at hEG
                rcases hEG with (⟨_, hu1E⟩ | ⟨_, hu2E⟩) | ⟨_, hu3E⟩
                · exact h1 hu1E
                · exact h2 hu2E
                · exact h3 hu3E
            obtain ⟨y, hy⟩ := hChit E hER
            exact ⟨y, Finset.mem_inter.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1)),
                (Finset.mem_inter.mp hy).2⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hSHit

/-- Tightened vertex upper bound after eliminating `|V| = 21`: any hypothetical 12-edge
Erdős–Lovász 5-family satisfies `15 ≤ |V(F)| ≤ 20`. -/
theorem card_twelve_five_vertex_le_twenty {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    15 ≤ (F.biUnion id).card ∧ (F.biUnion id).card ≤ 20 := by
  have ⟨_, h15, h21⟩ := card_twelve_five_structural_bounds hF h12
  have hne := card_twelve_five_v21_impossible hF h12
  omega


/-! ## Analytic Elimination of `|V| = 20` and Degree-4 Multiplicity Bounds for `|V| = 15..19` -/

private noncomputable def deg4Set (F : Finset (Finset ℕ)) : Finset ℕ :=
  (F.biUnion id).filter (fun v => deg F v = 4)

private noncomputable def edgeDeg4 (F : Finset (Finset ℕ)) (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun v => deg F v = 4)

private lemma deg4Set_filter_mem_eq {F : Finset (Finset ℕ)} {A : Finset ℕ} (hA : A ∈ F) :
    (deg4Set F).filter (· ∈ A) = edgeDeg4 F A := by
  ext x
  simp only [deg4Set, edgeDeg4, Finset.mem_filter, Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨⟨_, hd4⟩, hxA⟩; exact ⟨hxA, hd4⟩
  · rintro ⟨hxA, hd4⟩; exact ⟨⟨⟨A, hA, hxA⟩, hd4⟩, hxA⟩

private lemma deg_four_pair_cooccur {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    {u v : ℕ} (hu : deg F u = 4) (hv : deg F v = 4) :
    ∃ A ∈ F, u ∈ A ∧ v ∈ A := by
  by_contra hno
  let Fu := F.filter (u ∈ ·)
  let Fv := F.filter (v ∈ ·)
  have hFu_card : Fu.card = 4 := hu
  have hFv_card : Fv.card = 4 := hv
  have hdisj : Disjoint Fu Fv := by
    rw [Finset.disjoint_left]
    intro A hAu hAv
    exact hno ⟨A, (Finset.mem_filter.mp hAu).1,
      (Finset.mem_filter.mp hAu).2, (Finset.mem_filter.mp hAv).2⟩
  have hunion_card : (Fu ∪ Fv).card = 8 := by
    rw [Finset.card_union_of_disjoint hdisj, hFu_card, hFv_card]
  have hunion_sub : Fu ∪ Fv ⊆ F :=
    Finset.union_subset (Finset.filter_subset _ F) (Finset.filter_subset _ F)
  let R := F \ (Fu ∪ Fv)
  have hR_card : R.card = 4 := by
    dsimp only [R]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hunion_sub, h12, hunion_card]
  have hNE : ∀ E ∈ F, E.Nonempty :=
    fun E hE => Finset.card_pos.mp (by rw [hF.1 E hE]; omega)
  obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 2 R
    (fun X hX Y hY => hF.2.1 X (Finset.sdiff_subset hX) Y (Finset.sdiff_subset hY))
    (fun X hX => hNE X (Finset.sdiff_subset hX))
    (by omega)
  let S := insert u (insert v C)
  have hScard : S.card ≤ 4 := by
    dsimp only [S]
    have h1 := Finset.card_insert_le u (insert v C)
    have h2 := Finset.card_insert_le v C
    omega
  have hSHit : HitsAll S F := by
    intro E hEF
    by_cases huE : u ∈ E
    · exact ⟨u, Finset.mem_inter.mpr ⟨Finset.mem_insert_self u _, huE⟩⟩
    · by_cases hvE : v ∈ E
      · exact ⟨v, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self v C), hvE⟩⟩
      · have hER : E ∈ R := by
          refine Finset.mem_sdiff.mpr ⟨hEF, ?_⟩
          intro hEU
          rcases Finset.mem_union.mp hEU with hEu | hEv
          · exact huE (Finset.mem_filter.mp hEu).2
          · exact hvE (Finset.mem_filter.mp hEv).2
        obtain ⟨y, hy⟩ := hChit E hER
        exact ⟨y, Finset.mem_inter.mpr
          ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1),
            (Finset.mem_inter.mp hy).2⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hSHit

private lemma sum_edgeDeg4_card_eq (F : Finset (Finset ℕ)) :
    ∑ A ∈ F, (edgeDeg4 F A).card = 4 * (deg4Set F).card := by
  have h1 : ∀ A ∈ F, (edgeDeg4 F A).card = ∑ v ∈ deg4Set F, if v ∈ A then 1 else 0 := by
    intro A hA
    rw [← deg4Set_filter_mem_eq hA, card_filter_eq_sum_ite]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ v ∈ deg4Set F, (∑ A ∈ F, if v ∈ A then 1 else 0) = 4 := by
    intro v hv
    rw [← card_filter_eq_sum_ite]
    exact (Finset.mem_filter.mp hv).2
  rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_comm]

private lemma v4_pairs_le_sum_edgeDeg4_pairs {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (deg4Set F).card * ((deg4Set F).card - 1) ≤
      ∑ A ∈ F, (edgeDeg4 F A).card * ((edgeDeg4 F A).card - 1) := by
  have hu_bound : ∀ u ∈ deg4Set F,
      (deg4Set F).card - 1 ≤
        ∑ A ∈ F, if u ∈ A then (edgeDeg4 F A).card - 1 else 0 := by
    intro u hu
    have hu4 : deg F u = 4 := (Finset.mem_filter.mp hu).2
    have hstep1 : (deg4Set F).card - 1 ≤
        ∑ v ∈ (deg4Set F).erase u, ∑ A ∈ F, if u ∈ A ∧ v ∈ A then 1 else 0 := by
      calc (deg4Set F).card - 1
          = ((deg4Set F).erase u).card := (Finset.card_erase_of_mem hu).symm
        _ = ∑ _v ∈ (deg4Set F).erase u, 1 := by rw [sum_const_nat_eq, mul_one]
        _ ≤ ∑ v ∈ (deg4Set F).erase u, ∑ A ∈ F, if u ∈ A ∧ v ∈ A then 1 else 0 := by
            refine Finset.sum_le_sum fun v hv => ?_
            have hv4 : deg F v = 4 :=
              (Finset.mem_filter.mp (Finset.mem_of_mem_erase hv)).2
            obtain ⟨A, hAF, huA, hvA⟩ := deg_four_pair_cooccur hF h12 hu4 hv4
            rw [← card_filter_eq_sum_ite]
            exact Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, huA, hvA⟩⟩
    rw [Finset.sum_comm] at hstep1
    have hstep2 : ∀ A ∈ F,
        (∑ v ∈ (deg4Set F).erase u, if u ∈ A ∧ v ∈ A then 1 else 0) =
          if u ∈ A then (edgeDeg4 F A).card - 1 else 0 := by
      intro A hA
      by_cases huA : u ∈ A
      · simp only [huA, true_and, ↓reduceIte]
        rw [← card_filter_eq_sum_ite]
        have heq : ((deg4Set F).erase u).filter (· ∈ A) = (edgeDeg4 F A).erase u := by
          ext x
          simp only [deg4Set, edgeDeg4, Finset.mem_filter, Finset.mem_erase,
            Finset.mem_biUnion, id_eq]
          constructor
          · rintro ⟨⟨hxne, _, hxd4⟩, hxA⟩; exact ⟨hxne, hxA, hxd4⟩
          · rintro ⟨hxne, hxA, hxd4⟩; exact ⟨⟨hxne, ⟨A, hA, hxA⟩, hxd4⟩, hxA⟩
        have hu_edge : u ∈ edgeDeg4 F A := Finset.mem_filter.mpr ⟨huA, hu4⟩
        rw [heq, Finset.card_erase_of_mem hu_edge]
      · simp only [huA, false_and, ↓reduceIte, Finset.sum_const_zero]
    exact Nat.le_trans hstep1 (Nat.le_of_eq (Finset.sum_congr rfl hstep2))
  calc (deg4Set F).card * ((deg4Set F).card - 1)
      = ∑ _u ∈ deg4Set F, ((deg4Set F).card - 1) := (sum_const_nat_eq _ _).symm
    _ ≤ ∑ u ∈ deg4Set F, ∑ A ∈ F, if u ∈ A then (edgeDeg4 F A).card - 1 else 0 :=
        Finset.sum_le_sum hu_bound
    _ = ∑ A ∈ F, ∑ u ∈ deg4Set F, if u ∈ A then (edgeDeg4 F A).card - 1 else 0 :=
        Finset.sum_comm
    _ = ∑ A ∈ F, (edgeDeg4 F A).card * ((edgeDeg4 F A).card - 1) := by
        refine Finset.sum_congr rfl fun A hA => ?_
        rw [← Finset.sum_filter, deg4Set_filter_mem_eq hA, sum_const_nat_eq]

private lemma sum_deg_sub_one_ge_twelve_of_edgeDeg4_eq_three {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    {A : Finset ℕ} (hA : A ∈ F) (hUA_card : (edgeDeg4 F A).card = 3) :
    12 ≤ ∑ v ∈ A, (deg F v - 1) := by
  have hge11 : 11 ≤ ∑ v ∈ A, (deg F v - 1) := by
    have h := sum_deg_sub_one_ge hF.2.1 hA
    omega
  by_contra hlt12
  have hA_sum : (∑ v ∈ A, (deg F v - 1)) = 11 := by omega
  have hlinA : ∀ B ∈ F.erase A, (A ∩ B).card = 1 := by
    intro B hBerase
    have hB : B ∈ F := Finset.mem_of_mem_erase hBerase
    have hge1 : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr (hF.2.1 A hA B hB)
    by_contra hne1
    have hlt1 : 1 < (A ∩ B).card := by omega
    have hstrict : ∑ _E ∈ F.erase A, 1 < ∑ E ∈ F.erase A, (A ∩ E).card :=
      Finset.sum_lt_sum
        (fun E hE => Finset.card_pos.mpr (hF.2.1 A hA E (Finset.mem_of_mem_erase hE)))
        ⟨B, hBerase, hlt1⟩
    rw [sum_const_nat_eq, Finset.card_erase_of_mem hA, h12, mul_one,
      ← sum_deg_sub_one_eq_sum_inter_card hA, hA_sum] at hstrict
    omega
  obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, hUA_eq⟩ := Finset.card_eq_three.mp hUA_card
  have hu1_mem : u₁ ∈ edgeDeg4 F A := by rw [hUA_eq]; simp
  have hu2_mem : u₂ ∈ edgeDeg4 F A := by rw [hUA_eq]; simp
  have hu3_mem : u₃ ∈ edgeDeg4 F A := by rw [hUA_eq]; simp
  have hu1A : u₁ ∈ A := (Finset.mem_filter.mp hu1_mem).1
  have hu2A : u₂ ∈ A := (Finset.mem_filter.mp hu2_mem).1
  have hu3A : u₃ ∈ A := (Finset.mem_filter.mp hu3_mem).1
  have hu1_deg : deg F u₁ = 4 := (Finset.mem_filter.mp hu1_mem).2
  have hu2_deg : deg F u₂ = 4 := (Finset.mem_filter.mp hu2_mem).2
  have hu3_deg : deg F u₃ = 4 := (Finset.mem_filter.mp hu3_mem).2
  let G₁ := (F.erase A).filter (u₁ ∈ ·)
  let G₂ := (F.erase A).filter (u₂ ∈ ·)
  let G₃ := (F.erase A).filter (u₃ ∈ ·)
  have hG_card : ∀ u ∈ A, deg F u = 4 → ((F.erase A).filter (u ∈ ·)).card = 3 := by
    intro u huA hudeg
    have heq : (F.erase A).filter (u ∈ ·) = (F.filter (u ∈ ·)).erase A := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
    rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, huA⟩)]
    change deg F u - 1 = 3
    rw [hudeg]
  have hG1_card : G₁.card = 3 := hG_card u₁ hu1A hu1_deg
  have hG2_card : G₂.card = 3 := hG_card u₂ hu2A hu2_deg
  have hG3_card : G₃.card = 3 := hG_card u₃ hu3A hu3_deg
  have hG_disj : ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      Disjoint ((F.erase A).filter (x ∈ ·)) ((F.erase A).filter (y ∈ ·)) := by
    intro x hxA y hyA hxy
    rw [Finset.disjoint_left]
    intro B hBx hBy
    have hBerase : B ∈ F.erase A := (Finset.mem_filter.mp hBx).1
    have hxB : x ∈ B := (Finset.mem_filter.mp hBx).2
    have hyB : y ∈ B := (Finset.mem_filter.mp hBy).2
    have hsub : ({x, y} : Finset ℕ) ⊆ A ∩ B := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxA, hxB⟩
      · exact Finset.mem_inter.mpr ⟨hyA, hyB⟩
    have h2 : 2 ≤ (A ∩ B).card := by
      have hc : ({x, y} : Finset ℕ).card = 2 := Finset.card_pair hxy
      exact hc ▸ Finset.card_le_card hsub
    have h1 := hlinA B hBerase
    omega
  have hd12 : Disjoint G₁ G₂ := hG_disj u₁ hu1A u₂ hu2A hu12
  have hd13 : Disjoint G₁ G₃ := hG_disj u₁ hu1A u₃ hu3A hu13
  have hd23 : Disjoint G₂ G₃ := hG_disj u₂ hu2A u₃ hu3A hu23
  have hd12_3 : Disjoint (G₁ ∪ G₂) G₃ := Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩
  let G123 := (G₁ ∪ G₂) ∪ G₃
  have hG123_card : G123.card = 9 := by
    dsimp only [G123]
    rw [Finset.card_union_of_disjoint hd12_3, Finset.card_union_of_disjoint hd12,
      hG1_card, hG2_card, hG3_card]
  have hA_not_G123 : A ∉ G123 := by
    intro hmem
    simp only [G123, G₁, G₂, G₃, Finset.mem_union, Finset.mem_filter, Finset.mem_erase] at hmem
    rcases hmem with (⟨⟨hne, _⟩, _⟩ | ⟨⟨hne, _⟩, _⟩) | ⟨⟨hne, _⟩, _⟩ <;> exact hne rfl
  let H := insert A G123
  have hH_card : H.card = 10 := by
    dsimp only [H]
    rw [Finset.card_insert_of_notMem hA_not_G123, hG123_card]
  have hH_sub : H ⊆ F := by
    intro B hB
    rcases Finset.mem_insert.mp hB with rfl | hB'
    · exact hA
    · simp only [G123, G₁, G₂, G₃, Finset.mem_union, Finset.mem_filter, Finset.mem_erase] at hB'
      rcases hB' with (⟨⟨_, hBF⟩, _⟩ | ⟨⟨_, hBF⟩, _⟩) | ⟨⟨_, hBF⟩, _⟩ <;> exact hBF
  let R := F \ H
  have hR_card : R.card = 2 := by
    dsimp only [R]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hH_sub, h12, hH_card]
  have hNE : ∀ E ∈ F, E.Nonempty := fun E hE => Finset.card_pos.mp (by rw [hF.1 E hE]; omega)
  obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 1 R
    (fun X hX Y hY => hF.2.1 X (Finset.sdiff_subset hX) Y (Finset.sdiff_subset hY))
    (fun X hX => hNE X (Finset.sdiff_subset hX))
    (by omega)
  let S := insert u₁ (insert u₂ (insert u₃ C))
  have hScard : S.card ≤ 4 := by
    dsimp only [S]
    have h1 := Finset.card_insert_le u₁ (insert u₂ (insert u₃ C))
    have h2 := Finset.card_insert_le u₂ (insert u₃ C)
    have h3 := Finset.card_insert_le u₃ C
    omega
  have hSHit : HitsAll S F := by
    intro E hEF
    by_cases hEA : E = A
    · subst hEA
      exact ⟨u₁, Finset.mem_inter.mpr ⟨Finset.mem_insert_self u₁ _, hu1A⟩⟩
    · by_cases h1 : u₁ ∈ E
      · exact ⟨u₁, Finset.mem_inter.mpr ⟨Finset.mem_insert_self u₁ _, h1⟩⟩
      · by_cases h2 : u₂ ∈ E
        · exact ⟨u₂, Finset.mem_inter.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self u₂ _), h2⟩⟩
        · by_cases h3 : u₃ ∈ E
          · exact ⟨u₃, Finset.mem_inter.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self u₃ C)),
                h3⟩⟩
          · have hER : E ∈ R := by
              refine Finset.mem_sdiff.mpr ⟨hEF, ?_⟩
              intro hEH
              rcases Finset.mem_insert.mp hEH with rfl | hEG
              · exact hEA rfl
              · simp only [G123, G₁, G₂, G₃, Finset.mem_union, Finset.mem_filter] at hEG
                rcases hEG with (⟨_, hu1E⟩ | ⟨_, hu2E⟩) | ⟨_, hu3E⟩
                · exact h1 hu1E
                · exact h2 hu2E
                · exact h3 hu3E
            obtain ⟨y, hy⟩ := hChit E hER
            exact ⟨y, Finset.mem_inter.mpr
              ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1)),
                (Finset.mem_inter.mp hy).2⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hSHit

private lemma edge_deg4_local_excess_bounds {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) {A : Finset ℕ} (hA : A ∈ F) :
    (edgeDeg4 F A).card ≤ (∑ v ∈ A, (deg F v - 1) - 11) + 2 ∧
      (edgeDeg4 F A).card * ((edgeDeg4 F A).card - 1) ≤
        4 * (∑ v ∈ A, (deg F v - 1) - 11) + (edgeDeg4 F A).card := by
  have hdeg_bounds : ∀ v ∈ F.biUnion id, 2 ≤ deg F v ∧ deg F v ≤ 4 :=
    (card_twelve_five_structural_bounds hF h12).1
  let UA := edgeDeg4 F A
  let WA := A.filter (fun v => ¬(deg F v = 4))
  have hUA_WA : UA.card + WA.card = 5 := by
    have h := card_filter_add_card_filter_not A (fun v => deg F v = 4)
    rw [hF.1 A hA] at h
    exact h
  have hWA_ge1 : ∀ v ∈ WA, 1 ≤ deg F v - 1 := by
    intro v hv
    have hvV : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, (Finset.mem_filter.mp hv).1⟩
    have ⟨h2, _⟩ := hdeg_bounds v hvV
    omega
  have hsum_ge : 2 * UA.card + 5 ≤ ∑ v ∈ A, (deg F v - 1) := by
    have hs : ∑ v ∈ A, (deg F v - 1) =
        (∑ v ∈ UA, (deg F v - 1)) + (∑ v ∈ WA, (deg F v - 1)) :=
      (Finset.sum_filter_add_sum_filter_not A (fun v => deg F v = 4)
        (fun v => deg F v - 1)).symm
    have hsU : ∑ v ∈ UA, (deg F v - 1) = 3 * UA.card := by
      have : ∀ v ∈ UA, deg F v - 1 = 3 := fun v hv => by rw [(Finset.mem_filter.mp hv).2]
      rw [Finset.sum_congr rfl this, sum_const_nat_eq, mul_comm]
    have hsW : WA.card ≤ ∑ v ∈ WA, (deg F v - 1) := by
      calc WA.card = ∑ _v ∈ WA, 1 := by rw [sum_const_nat_eq, mul_one]
        _ ≤ ∑ v ∈ WA, (deg F v - 1) := Finset.sum_le_sum hWA_ge1
    omega
  change UA.card ≤ (∑ v ∈ A, (deg F v - 1) - 11) + 2 ∧
    UA.card * (UA.card - 1) ≤ 4 * (∑ v ∈ A, (deg F v - 1) - 11) + UA.card
  have hcases : UA.card = 0 ∨ UA.card = 1 ∨ UA.card = 2 ∨ UA.card = 3 ∨
      UA.card = 4 ∨ UA.card = 5 := by omega
  rcases hcases with hk | hk | hk | hk | hk | hk
  · rw [hk]; omega
  · rw [hk]; omega
  · rw [hk]; omega
  · have h12ge : 12 ≤ ∑ v ∈ A, (deg F v - 1) :=
      sum_deg_sub_one_ge_twelve_of_edgeDeg4_eq_three hF h12 hA hk
    rw [hk]; omega
  · rw [hk] at hsum_ge ⊢; omega
  · rw [hk] at hsum_ge ⊢; omega

/-- Global degree-4 excess inequalities for any 12-edge Erdős–Lovász 5-family:
`4 * n4 ≤ excess + 24` and `n4 * (n4 - 1) ≤ 4 * excess + 4 * n4`. -/
theorem card_twelve_five_v4_excess_bounds {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    let V := F.biUnion id
    let n4 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    let pairSum := ∑ v ∈ V, (F.filter (v ∈ ·)).card * ((F.filter (v ∈ ·)).card - 1)
    4 * n4 ≤ (pairSum - 132) + 24 ∧
      n4 * (n4 - 1) ≤ 4 * (pairSum - 132) + 4 * n4 := by
  intro V n4 pairSum
  have hloc_sum : (∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11)) + 132 = pairSum := by
    have hadd : ∀ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11) + 11 = ∑ v ∈ A, (deg F v - 1) := by
      intro A hA
      have hge := sum_deg_sub_one_ge hF.2.1 hA
      omega
    calc (∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11)) + 132
        = (∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11)) + ∑ _A ∈ F, 11 := by
            rw [sum_const_nat_eq, h12]
      _ = ∑ A ∈ F, ((∑ v ∈ A, (deg F v - 1) - 11) + 11) := Finset.sum_add_distrib.symm
      _ = ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) := Finset.sum_congr rfl hadd
      _ = pairSum := sum_deg_mul_sub_one_eq_sum_edge_sum F
  have hb1 : ∑ A ∈ F, (edgeDeg4 F A).card ≤
      ∑ A ∈ F, ((∑ v ∈ A, (deg F v - 1) - 11) + 2) :=
    Finset.sum_le_sum fun A hA => (edge_deg4_local_excess_bounds hF h12 hA).1
  rw [sum_edgeDeg4_card_eq, Finset.sum_add_distrib, sum_const_nat_eq, h12] at hb1
  change 4 * n4 ≤ (∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11)) + 12 * 2 at hb1
  have hb2 : n4 * (n4 - 1) ≤
      ∑ A ∈ F, (4 * (∑ v ∈ A, (deg F v - 1) - 11) + (edgeDeg4 F A).card) :=
    (v4_pairs_le_sum_edgeDeg4_pairs hF h12).trans
      (Finset.sum_le_sum fun A hA => (edge_deg4_local_excess_bounds hF h12 hA).2)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_edgeDeg4_card_eq] at hb2
  change n4 * (n4 - 1) ≤ 4 * (∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11)) + 4 * n4 at hb2
  omega

/-- Complete computer-free analytic elimination of `|V(F)| = 20` for 12-edge Erdős–Lovász
5-families: `4 * n4 ≤ excess + 24` with `excess + n3 = 8` and `n3 + 2 * n4 = 20` forces
`n4 = 6, excess = 0`, violating `n4 * (n4 - 1) ≤ 4 * excess + 4 * n4` (`30 ≤ 24`). -/
theorem card_twelve_five_v20_impossible {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (F.biUnion id).card ≠ 20 := by
  intro h20
  have hvc := card_twelve_five_vertex_count_eq hF h12
  have hex := card_twelve_five_excess_bound hF h12
  have ⟨hv4_1, hv4_2⟩ := card_twelve_five_v4_excess_bounds hF h12
  dsimp only at hvc hex
  rw [h20] at hvc hex
  have hn4_eq6 : ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 6 := by
    omega
  rw [hn4_eq6] at hv4_1 hv4_2
  omega

/-- Tightened vertex range `15 ≤ |V(F)| ≤ 19` and mandatory degree-4 multiplicity lower bound
`3 * (20 - |V(F)|) ≤ n4` (`n4 ≥ 15, 12, 9, 6, 4` for `|V| = 15..19`) plus `n4 ≤ 9` at `|V| = 19`.
-/
theorem card_twelve_five_vertex_le_nineteen {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    15 ≤ (F.biUnion id).card ∧ (F.biUnion id).card ≤ 19 ∧
      3 * (20 - (F.biUnion id).card) ≤
        ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card ∧
      ((F.biUnion id).card = 19 →
        4 ≤ ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card ∧
          ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card ≤ 9) := by
  have ⟨h15, h20⟩ := card_twelve_five_vertex_le_twenty hF h12
  have hne20 := card_twelve_five_v20_impossible hF h12
  have hvc := card_twelve_five_vertex_count_eq hF h12
  have hex := card_twelve_five_excess_bound hF h12
  have ⟨hv4_1, _⟩ := card_twelve_five_v4_excess_bounds hF h12
  dsimp only at hvc hex
  refine ⟨h15, by omega, by omega, fun h19 => ⟨?_, by omega⟩⟩
  by_contra hlt4
  rw [h19] at hvc hex
  have hn4_eq3 : (deg4Set F).card = 3 := by
    change ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 3
    omega
  have hn2_zero : ((F.biUnion id).filter (fun v => deg F v = 2)).card = 0 := by
    change ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 0
    omega
  have hpair_132 : ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) = 132 := by
    change ∑ v ∈ F.biUnion id, (F.filter (v ∈ ·)).card * ((F.filter (v ∈ ·)).card - 1) = 132
    omega
  have hA_sum : ∀ A ∈ F, ∑ v ∈ A, (deg F v - 1) = 11 := by
    intro A hA
    have hge : 11 ≤ ∑ v ∈ A, (deg F v - 1) := by
      have h := sum_deg_sub_one_ge hF.2.1 hA; omega
    by_contra hne
    have hlt : 11 < ∑ v ∈ A, (deg F v - 1) := by omega
    have hstrict : ∑ _B ∈ F, 11 < ∑ B ∈ F, ∑ v ∈ B, (deg F v - 1) :=
      Finset.sum_lt_sum (fun B hB => by have h := sum_deg_sub_one_ge hF.2.1 hB; omega)
        ⟨A, hA, hlt⟩
    rw [sum_const_nat_eq, h12, sum_deg_mul_sub_one_eq_sum_edge_sum] at hstrict
    omega
  have hHit : HitsAll (deg4Set F) F := by
    intro A hA
    have hk_pos : 0 < (edgeDeg4 F A).card := by
      by_contra hk0
      have hk_eq0 : (edgeDeg4 F A).card = 0 := by omega
      have hle2 : ∀ v ∈ A, deg F v - 1 ≤ 2 := by
        intro v hvA
        have hvV : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
        have ⟨h2, h4⟩ := (card_twelve_five_structural_bounds hF h12).1 v hvV
        change 2 ≤ deg F v at h2
        change deg F v ≤ 4 at h4
        have hne4 : deg F v ≠ 4 := by
          intro hd4
          have hpos : 0 < (edgeDeg4 F A).card :=
            Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvA, hd4⟩⟩
          omega
        have hne2 : deg F v ≠ 2 := by
          intro hd2
          have hpos : 0 < ((F.biUnion id).filter (fun u => deg F u = 2)).card :=
            Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvV, hd2⟩⟩
          omega
        omega
      have hsum_le10 : ∑ v ∈ A, (deg F v - 1) ≤ 10 := by
        calc ∑ v ∈ A, (deg F v - 1) ≤ ∑ _v ∈ A, 2 := Finset.sum_le_sum hle2
          _ = 10 := by rw [sum_const_nat_eq, hF.1 A hA]
      have := hA_sum A hA
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hk_pos
    have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
    have hvd4 : deg F v = 4 := (Finset.mem_filter.mp hv).2
    exact ⟨v, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩, hvd4⟩, hvA⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hHit

theorem card_twelve_five_deg4_ge_five {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    5 ≤ ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card := by
  by_contra hlt5
  have hn4_le4 : (deg4Set F).card ≤ 4 := by
    change ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card ≤ 4
    omega
  have hHit : HitsAll (deg4Set F) F := by
    intro A hA
    have hk_pos : 0 < (edgeDeg4 F A).card := by
      by_contra hk0
      have hle2 : ∀ v ∈ A, deg F v - 1 ≤ 2 := by
        intro v hvA
        have hvV : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
        have ⟨_, h4⟩ := (card_twelve_five_structural_bounds hF h12).1 v hvV
        change deg F v ≤ 4 at h4
        have hne4 : deg F v ≠ 4 := by
          intro hd4
          have hpos : 0 < (edgeDeg4 F A).card :=
            Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hvA, hd4⟩⟩
          omega
        omega
      have hsum_le10 : ∑ v ∈ A, (deg F v - 1) ≤ 10 := by
        calc ∑ v ∈ A, (deg F v - 1) ≤ ∑ _v ∈ A, 2 := Finset.sum_le_sum hle2
          _ = 10 := by rw [sum_const_nat_eq, hF.1 A hA]
      have hge11 := sum_deg_sub_one_ge hF.2.1 hA
      omega
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hk_pos
    have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
    have hvd4 : deg F v = 4 := (Finset.mem_filter.mp hv).2
    exact ⟨v, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩, hvd4⟩, hvA⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF hn4_le4 hHit

theorem card_twelve_five_edge_deg2_le_one {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) {A : Finset ℕ} (hA : A ∈ F) :
    (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card ≤ 1 := by
  have hdeg_bounds : ∀ v ∈ F.biUnion id, 2 ≤ deg F v ∧ deg F v ≤ 4 :=
    (card_twelve_five_structural_bounds hF h12).1
  let d2A := (A.filter (fun v => deg F v = 2)).card
  let k4A := (A.filter (fun v => deg F v = 4)).card
  have hpt1 : ∀ v ∈ A,
      (deg F v - 1) + (if deg F v = 2 then 1 else 0) = 2 + (if deg F v = 4 then 1 else 0) := by
    intro v hvA
    have hvV : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
    have ⟨h2, h4⟩ := hdeg_bounds v hvV
    rcases (by omega : deg F v = 2 ∨ deg F v = 3 ∨ deg F v = 4) with hd | hd | hd <;> simp [hd]
  have hsum_id : (∑ v ∈ A, (deg F v - 1)) + d2A = 10 + k4A := by
    have hs := Finset.sum_congr rfl hpt1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq, hF.1 A hA,
      ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite] at hs
    exact hs
  have hpt2 : ∀ v ∈ A,
      (if deg F v = 2 then 1 else 0) + (if deg F v = 4 then 1 else 0) ≤ 1 := by
    intro v _
    split_ifs <;> omega
  have hsum_le5 : d2A + k4A ≤ 5 := by
    have hs := Finset.sum_le_sum hpt2
    rw [Finset.sum_add_distrib, sum_const_nat_eq, hF.1 A hA,
      ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite] at hs
    omega
  have hge11 := sum_deg_sub_one_ge hF.2.1 hA
  change d2A ≤ 1
  by_contra hgt1
  have hd2_ge2 : 2 ≤ d2A := by omega
  have hk4_eq3 : k4A = 3 := by omega
  have hk4_edge : (edgeDeg4 F A).card = 3 := hk4_eq3
  have hge12 : 12 ≤ ∑ v ∈ A, (deg F v - 1) :=
    sum_deg_sub_one_ge_twelve_of_edgeDeg4_eq_three hF h12 hA hk4_edge
  omega

theorem card_twelve_five_deg2_le_six {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 2)).card ≤ 6 := by
  let deg2Set := (F.biUnion id).filter (fun v => deg F v = 2)
  have hfilter_eq : ∀ A ∈ F, deg2Set.filter (· ∈ A) = A.filter (fun v => deg F v = 2) := by
    intro A hA
    ext x
    simp only [deg2Set, Finset.mem_filter, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨⟨_, hd2⟩, hxA⟩; exact ⟨hxA, hd2⟩
    · rintro ⟨hxA, hd2⟩; exact ⟨⟨⟨A, hA, hxA⟩, hd2⟩, hxA⟩
  have hdouble : ∑ A ∈ F, (A.filter (fun v => deg F v = 2)).card = 2 * deg2Set.card := by
    have h1 : ∀ A ∈ F,
        (A.filter (fun v => deg F v = 2)).card = ∑ v ∈ deg2Set, if v ∈ A then 1 else 0 := by
      intro A hA
      rw [← hfilter_eq A hA, card_filter_eq_sum_ite]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ v ∈ deg2Set, (∑ A ∈ F, if v ∈ A then 1 else 0) = 2 := by
      intro v hv
      rw [← card_filter_eq_sum_ite]
      exact (Finset.mem_filter.mp hv).2
    rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_comm]
  have hle12 : ∑ A ∈ F, (A.filter (fun v => deg F v = 2)).card ≤ 12 := by
    calc ∑ A ∈ F, (A.filter (fun v => deg F v = 2)).card
        ≤ ∑ _A ∈ F, 1 := Finset.sum_le_sum fun A hA => card_twelve_five_edge_deg2_le_one hF h12 hA
      _ = 12 := by rw [sum_const_nat_eq, h12, mul_one]
  change deg2Set.card ≤ 6
  omega

theorem card_twelve_five_v19_structural_reduction {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv19 : (F.biUnion id).card = 19) :
    let V := F.biUnion id
    let n2 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
    let n3 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card
    let n4 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    5 ≤ n4 ∧ n4 ≤ 9 ∧ n2 + 3 = n4 ∧ n3 + 2 * n4 = 22 ∧
      (n4 = 9 →
        (∀ A ∈ F, (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1) ∧
          ∃ A ∈ F,
            (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 4 ∧
              (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 ∧
              (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 0) := by
  intro V n2 n3 n4
  have hvc := card_twelve_five_vertex_count_eq hF h12
  have hv19_prev := (card_twelve_five_vertex_le_nineteen hF h12).2.2.2 hv19
  have hn4_ge5 := card_twelve_five_deg4_ge_five hF h12
  change V.card = n2 + n3 + n4 ∧ 2 * n2 + 3 * n3 + 4 * n4 = 60 ∧ 2 * V.card + n3 + 2 * n4 = 60 at hvc
  change 4 ≤ n4 ∧ n4 ≤ 9 at hv19_prev
  change 5 ≤ n4 at hn4_ge5
  have hV19 : V.card = 19 := hv19
  refine ⟨hn4_ge5, hv19_prev.2, by omega, by omega, fun hn4_9 => ?_⟩
  have hn2_6 : n2 = 6 := by omega
  have hn3_4 : n3 = 4 := by omega
  let V2 := V.filter (fun v => (F.filter (v ∈ ·)).card = 2)
  have hdouble2 : ∑ A ∈ F, (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 12 := by
    have hfilter_eq : ∀ A ∈ F, V2.filter (· ∈ A) = A.filter (fun v => (F.filter (v ∈ ·)).card = 2) := by
      intro A hA; ext x
      simp only [V2, V, Finset.mem_filter, Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨⟨_, hd2⟩, hxA⟩; exact ⟨hxA, hd2⟩
      · rintro ⟨hxA, hd2⟩; exact ⟨⟨⟨A, hA, hxA⟩, hd2⟩, hxA⟩
    have h1 : ∀ A ∈ F,
        (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = ∑ v ∈ V2, if v ∈ A then 1 else 0 := by
      intro A hA; rw [← hfilter_eq A hA, card_filter_eq_sum_ite]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ v ∈ V2, (∑ A ∈ F, if v ∈ A then 1 else 0) = 2 := by
      intro v hv; rw [← card_filter_eq_sum_ite]; exact (Finset.mem_filter.mp hv).2
    rw [Finset.sum_congr rfl h2, sum_const_nat_eq]
    have hV2_card : V2.card = n2 := rfl
    omega
  have hall_d2_eq1 : ∀ A ∈ F, (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 := by
    intro A hA
    have hle1 := card_twelve_five_edge_deg2_le_one hF h12 hA
    by_contra hne1
    have hlt1 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card < 1 := by omega
    have hstrict : ∑ B ∈ F, (B.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card < ∑ _B ∈ F, 1 :=
      Finset.sum_lt_sum (fun B hB => card_twelve_five_edge_deg2_le_one hF h12 hB) ⟨A, hA, hlt1⟩
    rw [sum_const_nat_eq, h12, mul_one] at hstrict
    omega
  refine ⟨hall_d2_eq1, ?_⟩
  let V3 := V.filter (fun v => (F.filter (v ∈ ·)).card = 3)
  have hnotHit3 : ¬ HitsAll V3 F := by
    have hc3 : V3.card ≤ 4 := by
      have : V3.card = n3 := rfl
      omega
    exact not_hitsAll_of_isErdosLovaszFamily hF hc3
  have hexA : ∃ A ∈ F, (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 0 := by
    by_contra hall_pos
    apply hnotHit3
    intro A hA
    have hpos : 0 < (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card := by
      by_contra hz
      exact hall_pos ⟨A, hA, by omega⟩
    obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
    have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
    have hvd3 : (F.filter (v ∈ ·)).card = 3 := (Finset.mem_filter.mp hv).2
    exact ⟨v, Finset.mem_inter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩, hvd3⟩, hvA⟩⟩
  rcases hexA with ⟨A, hA, hd3_0⟩
  have hd2_1 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 := hall_d2_eq1 A hA
  have hpt : ∀ v ∈ A,
      (if (F.filter (v ∈ ·)).card = 2 then 1 else 0) +
        (if (F.filter (v ∈ ·)).card = 3 then 1 else 0) +
        (if (F.filter (v ∈ ·)).card = 4 then 1 else 0) = 1 := by
    intro v hvA
    have hvV : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
    have ⟨h2, h4⟩ := (card_twelve_five_structural_bounds hF h12).1 v hvV
    rcases (by omega : (F.filter (v ∈ ·)).card = 2 ∨ (F.filter (v ∈ ·)).card = 3 ∨ (F.filter (v ∈ ·)).card = 4) with hd | hd | hd <;>
      simp [hd]
  have hsum5 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card +
      (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card +
      (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 5 := by
    have hs := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq, hF.1 A hA, mul_one,
      ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite] at hs
    exact hs
  exact ⟨A, hA, by omega, hd2_1, hd3_0⟩

#print axioms card_twelve_five_deg4_ge_five
#print axioms card_twelve_five_edge_deg2_le_one
#print axioms card_twelve_five_deg2_le_six
#print axioms card_twelve_five_v19_structural_reduction

end Erdos21
end
