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

private noncomputable def deg4Set (F : Finset (Finset ℕ)) : Finset ℕ :=
  (F.biUnion id).filter (fun v => deg F v = 4)

private noncomputable def edgeDeg4 (F : Finset (Finset ℕ)) (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun v => deg F v = 4)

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

/-- Exact local degree-partition and excess identity on every edge `A ∈ F` of a 12-edge
Erdős–Lovász 5-family: `k2(A) + k3(A) + k4(A) = 5`, `(∑ v ∈ A, (deg F v - 1)) + k2(A) = 10 + k4(A)`,
and `(∑ v ∈ A, (deg F v - 1) - 11) + k2(A) + 1 = k4(A)` with `k2(A) ≤ 1` and `k2(A) + 1 ≤ k4(A)`. -/
theorem card_twelve_five_local_excess_identity {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) {A : Finset ℕ} (hA : A ∈ F) :
    let k2 := (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
    let k3 := (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card
    let k4 := (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    let sA := ∑ v ∈ A, ((F.filter (v ∈ ·)).card - 1)
    k2 + k3 + k4 = 5 ∧
      sA + k2 = 10 + k4 ∧
      (sA - 11) + k2 + 1 = k4 ∧
      k2 ≤ 1 ∧
      k2 + 1 ≤ k4 := by
  intro k2 k3 k4 sA
  have hdeg_bounds : ∀ v ∈ F.biUnion id, 2 ≤ deg F v ∧ deg F v ≤ 4 :=
    (card_twelve_five_structural_bounds hF h12).1
  have hpt_part : ∀ v ∈ A,
      (if deg F v = 2 then 1 else 0) +
        (if deg F v = 3 then 1 else 0) +
        (if deg F v = 4 then 1 else 0) = 1 := by
    intro v hvA
    have hvV : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
    have ⟨h2, h4⟩ := hdeg_bounds v hvV
    rcases (by omega : deg F v = 2 ∨ deg F v = 3 ∨ deg F v = 4) with hd | hd | hd <;> simp [hd]
  have hsum5 : k2 + k3 + k4 = 5 := by
    have hs := Finset.sum_congr rfl hpt_part
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq, hF.1 A hA, mul_one,
      ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite] at hs
    exact hs
  have hpt1 : ∀ v ∈ A,
      (deg F v - 1) + (if deg F v = 2 then 1 else 0) = 2 + (if deg F v = 4 then 1 else 0) := by
    intro v hvA
    have hvV : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩
    have ⟨h2, h4⟩ := hdeg_bounds v hvV
    rcases (by omega : deg F v = 2 ∨ deg F v = 3 ∨ deg F v = 4) with hd | hd | hd <;> simp [hd]
  have hsum_id : sA + k2 = 10 + k4 := by
    have hs := Finset.sum_congr rfl hpt1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq, hF.1 A hA,
      ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite] at hs
    exact hs
  have hge11 : 11 ≤ sA := by
    have h := sum_deg_sub_one_ge hF.2.1 hA
    change F.card - 1 ≤ sA at h
    omega
  have hk2_le1 : k2 ≤ 1 := by
    by_contra hgt1
    have hk4_eq3 : (edgeDeg4 F A).card = 3 := by
      change k4 = 3
      omega
    have hge12 : 12 ≤ sA := sum_deg_sub_one_ge_twelve_of_edgeDeg4_eq_three hF h12 hA hk4_eq3
    omega
  exact ⟨hsum5, hsum_id, by omega, hk2_le1, by omega⟩

/-- Every edge `A ∈ F` containing a degree-2 vertex (`k2(A) = 1`) must contain at least two and
at most four degree-4 vertices (`2 ≤ k4(A) ≤ 4`), at most two degree-3 vertices (`k3(A) ≤ 2`),
and satisfy `k3(A) + k4(A) = 4`. -/
theorem card_twelve_five_deg2_edge_deg4_bounds {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) {A : Finset ℕ} (hA : A ∈ F)
    (hk2 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1) :
    let k3 := (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card
    let k4 := (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    2 ≤ k4 ∧ k4 ≤ 4 ∧ k3 ≤ 2 ∧ k3 + k4 = 4 := by
  intro k3 k4
  have hloc := card_twelve_five_local_excess_identity hF h12 hA
  dsimp only at hloc
  omega

/-- Exact partition of `F` by degree-2 incidence: the number of edges in `F` containing a
degree-2 vertex is exactly `2 * n2`, and the number of edges avoiding `V2` is `12 - 2 * n2`. -/
theorem card_twelve_five_deg2_edges_card_eq_two_mul {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    let n2 := ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
    let F_d2_1 := F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1)
    let F_d2_0 := F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 0)
    F_d2_1.card = 2 * n2 ∧ F_d2_0.card + 2 * n2 = 12 := by
  intro n2 F_d2_1 F_d2_0
  let deg2Set := (F.biUnion id).filter (fun v => deg F v = 2)
  have hfilter_eq : ∀ A ∈ F, deg2Set.filter (· ∈ A) = A.filter (fun v => deg F v = 2) := by
    intro A hA
    ext x
    simp only [deg2Set, Finset.mem_filter, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨⟨_, hd2⟩, hxA⟩; exact ⟨hxA, hd2⟩
    · rintro ⟨hxA, hd2⟩; exact ⟨⟨⟨A, hA, hxA⟩, hd2⟩, hxA⟩
  have hdouble : ∑ A ∈ F, (A.filter (fun v => deg F v = 2)).card = 2 * n2 := by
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
    rfl
  have h01 : ∀ A ∈ F,
      (A.filter (fun v => deg F v = 2)).card =
        if (A.filter (fun v => deg F v = 2)).card = 1 then 1 else 0 := by
    intro A hA
    have hk2_le1 : (A.filter (fun v => deg F v = 2)).card ≤ 1 :=
      (card_twelve_five_local_excess_identity hF h12 hA).2.2.2.1
    change (A.filter (fun v => deg F v = 2)).card ≤ 1 at hk2_le1
    split_ifs <;> omega
  have hcard1 : F_d2_1.card = ∑ A ∈ F, (A.filter (fun v => deg F v = 2)).card := by
    change (F.filter (fun A => (A.filter (fun v => deg F v = 2)).card = 1)).card = _
    rw [card_filter_eq_sum_ite]
    exact (Finset.sum_congr rfl h01).symm
  have hnot1_eq0 : F.filter (fun A => ¬((A.filter (fun v => deg F v = 2)).card = 1)) = F_d2_0 := by
    ext A
    simp only [F_d2_0, Finset.mem_filter]
    change A ∈ F ∧ ¬(A.filter (fun v => deg F v = 2)).card = 1 ↔
      A ∈ F ∧ (A.filter (fun v => deg F v = 2)).card = 0
    constructor
    · rintro ⟨hA, hne1⟩
      have hk2_le1 : (A.filter (fun v => deg F v = 2)).card ≤ 1 :=
        (card_twelve_five_local_excess_identity hF h12 hA).2.2.2.1
      exact ⟨hA, by omega⟩
    · rintro ⟨hA, h0⟩
      exact ⟨hA, by omega⟩
  have hsplit : F_d2_1.card + F_d2_0.card = 12 := by
    have h := card_filter_add_card_filter_not F
      (fun A => (A.filter (fun v => deg F v = 2)).card = 1)
    rw [hnot1_eq0, h12] at h
    exact h
  omega

/-- Universal linear-edge lower bound and degree structure: in any 12-edge Erdős–Lovász 5-family,
the number of strictly linear edges (`∑ v ∈ A, (deg F v - 1) = 11`) plus the global pair excess
`pairSum - 132` is at least `12`, and every linear edge has `k4(A) = k2(A) + 1 ∈ {1, 2}`. -/
theorem card_twelve_five_linear_edges_lower_bound {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    let V := F.biUnion id
    let pairSum := ∑ v ∈ V, (F.filter (v ∈ ·)).card * ((F.filter (v ∈ ·)).card - 1)
    let linEdges := F.filter (fun A => ∑ v ∈ A, ((F.filter (v ∈ ·)).card - 1) = 11)
    12 ≤ linEdges.card + (pairSum - 132) ∧
      ∀ A ∈ linEdges,
        (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card =
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card + 1 ∧
        (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card ≤ 2 := by
  intro V pairSum linEdges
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
  let nonLin := F.filter (fun A => ¬(∑ v ∈ A, (deg F v - 1) = 11))
  have hsplit : linEdges.card + nonLin.card = 12 := by
    have h := card_filter_add_card_filter_not F (fun A => ∑ v ∈ A, (deg F v - 1) = 11)
    rw [h12] at h
    exact h
  have hpt_nonlin : ∀ A ∈ F,
      (if ¬(∑ v ∈ A, (deg F v - 1) = 11) then 1 else 0) ≤ ∑ v ∈ A, (deg F v - 1) - 11 := by
    intro A hA
    have hge11 : 11 ≤ ∑ v ∈ A, (deg F v - 1) := by
      have h := sum_deg_sub_one_ge hF.2.1 hA
      omega
    split_ifs <;> omega
  have hnonlin_le : nonLin.card ≤ ∑ A ∈ F, (∑ v ∈ A, (deg F v - 1) - 11) := by
    rw [card_filter_eq_sum_ite]
    exact Finset.sum_le_sum hpt_nonlin
  refine ⟨by omega, fun A hAlin => ?_⟩
  have hAF : A ∈ F := (Finset.mem_filter.mp hAlin).1
  have hAsum : ∑ v ∈ A, (deg F v - 1) = 11 := (Finset.mem_filter.mp hAlin).2
  have hloc := card_twelve_five_local_excess_identity hF h12 hAF
  dsimp only at hloc
  change ∑ v ∈ A, ((F.filter (v ∈ ·)).card - 1) = 11 at hAsum
  omega

/-- Tightened structural consequences at `|V(F)| = 19` for the two extremal profiles `n4 = 5`
(`excess = 4`) and `n4 = 9` (`excess = 12`): at `n4 = 5`, at least `8` of the `12` edges of `F`
are strictly linear (`∑ v ∈ A, (deg F v - 1) = 11`) and exactly `4` edges hit `V2`; at `n4 = 9`,
every edge `A ∈ F` has `2 ≤ k4(A) ≤ 4`, `k3(A) ≤ 2`, and `k3(A) + k4(A) = 4`. -/
theorem card_twelve_five_v19_extremal_profile_constraints {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv19 : (F.biUnion id).card = 19) :
    let V := F.biUnion id
    let n4 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    let linEdges := F.filter (fun A => ∑ v ∈ A, ((F.filter (v ∈ ·)).card - 1) = 11)
    let deg2Edges := F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1)
    (n4 = 5 → 8 ≤ linEdges.card ∧ deg2Edges.card = 4) ∧
      (n4 = 9 →
        ∀ A ∈ F,
          2 ≤ (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card ∧
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card ≤ 4 ∧
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card ≤ 2 ∧
          (A.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card +
            (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 4) := by
  intro V n4 linEdges deg2Edges
  have hvc := card_twelve_five_vertex_count_eq hF h12
  have hex := card_twelve_five_excess_bound hF h12
  have hd2_part := (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).1
  have hlin_lb := (card_twelve_five_linear_edges_lower_bound hF h12).1
  dsimp only [V, n4, linEdges, deg2Edges] at hvc hex hd2_part hlin_lb ⊢
  rw [hv19] at hvc hex
  refine ⟨fun hn4_5 => ⟨by omega, by omega⟩, fun hn4_9 A hA => ?_⟩
  have hd2_12 : deg2Edges.card = 12 := by
    dsimp only [deg2Edges]
    omega
  have hA_in_deg2 : A ∈ deg2Edges := by
    have hsub : deg2Edges ⊆ F := Finset.filter_subset _ F
    have heq : deg2Edges = F := Finset.eq_of_subset_of_card_le hsub (by omega)
    rw [heq]
    exact hA
  have hk2_1 : (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 :=
    (Finset.mem_filter.mp hA_in_deg2).2
  exact card_twelve_five_deg2_edge_deg4_bounds hF h12 hA hk2_1

#print axioms card_twelve_five_local_excess_identity
#print axioms card_twelve_five_deg2_edge_deg4_bounds
#print axioms card_twelve_five_deg2_edges_card_eq_two_mul
#print axioms card_twelve_five_linear_edges_lower_bound
#print axioms card_twelve_five_v19_extremal_profile_constraints

end Erdos21
end
