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

def deg (F : Finset (Finset ℕ)) (v : ℕ) : ℕ :=
  (F.filter (v ∈ ·)).card

def avoid (F : Finset (Finset ℕ)) (v : ℕ) : Finset (Finset ℕ) :=
  F.filter (v ∉ ·)

def HitsAll (S : Finset ℕ) (F : Finset (Finset ℕ)) : Prop :=
  ∀ A ∈ F, (S ∩ A).Nonempty

lemma sum_const_nat_eq {α : Type*} (s : Finset α) (c : ℕ) :
    ∑ _x ∈ s, c = s.card * c := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s h ih =>
    rw [Finset.sum_cons, ih, Finset.card_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

lemma card_filter_eq_sum_ite {α : Type*} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, if p x then 1 else 0 := by
  rw [← Finset.sum_filter, sum_const_nat_eq, mul_one]

lemma card_filter_add_card_filter_not {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn => hn h),
    Finset.filter_union_filter_not_eq]

lemma deg_add_avoid_card (F : Finset (Finset ℕ)) (v : ℕ) :
    deg F v + (avoid F v).card = F.card :=
  card_filter_add_card_filter_not F (fun A => v ∈ A)

lemma not_hitsAll_of_isErdosLovaszFamily {n : ℕ} {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily n F) {S : Finset ℕ} (hS : S.card ≤ n - 1)
    (hHit : HitsAll S F) : False := by
  obtain ⟨A, hA, hdisj⟩ := hF.2.2 S hS
  obtain ⟨x, hx⟩ := hHit A hA
  exact Finset.disjoint_left.mp hdisj (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hx).2

lemma hitsAll_insert_of_avoid {F : Finset (Finset ℕ)} {v : ℕ} {C : Finset ℕ}
    (hC : HitsAll C (avoid F v)) : HitsAll (insert v C) F := by
  intro A hA
  by_cases hv : v ∈ A
  · exact ⟨v, Finset.mem_inter.mpr ⟨Finset.mem_insert_self v C, hv⟩⟩
  · have hA' : A ∈ avoid F v := Finset.mem_filter.mpr ⟨hA, hv⟩
    obtain ⟨y, hy⟩ := hC A hA'
    exact ⟨y, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).1,
      (Finset.mem_inter.mp hy).2⟩⟩

lemma exists_cover_of_intersecting :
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

lemma two_le_deg_of_isErdosLovaszFamily {n : ℕ} (hn : 2 ≤ n) {F : Finset (Finset ℕ)}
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

lemma sum_deg_eq {n : ℕ} {F : Finset (Finset ℕ)} (hU : ∀ A ∈ F, A.card = n) :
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

lemma sum_deg_sub_one_ge {F : Finset (Finset ℕ)}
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

lemma exists_deg_ge_three {n : ℕ} {F : Finset (Finset ℕ)}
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

lemma double_count_pairs {F : Finset (Finset ℕ)}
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

lemma exists_three_cover_of_five_le_seven {G : Finset (Finset ℕ)}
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

lemma sum_deg_sub_one_eq_sum_inter_card {F : Finset (Finset ℕ)} {A : Finset ℕ}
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

lemma sum_deg_mul_sub_one_eq_sum_edge_sum (F : Finset (Finset ℕ)) :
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

noncomputable def deg4Set (F : Finset (Finset ℕ)) : Finset ℕ :=
  (F.biUnion id).filter (fun v => deg F v = 4)

noncomputable def edgeDeg4 (F : Finset (Finset ℕ)) (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun v => deg F v = 4)

lemma sum_deg_sub_one_ge_twelve_of_edgeDeg4_eq_three {F : Finset (Finset ℕ)}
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


/-- In any Erdős–Lovász 5-family `F`, every set `T` of at most `3` vertices misses at least
`3` edges of `F`. -/
theorem erdosLovasz_five_triple_avoid_ge_three {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) {T : Finset ℕ} (hT : T.card ≤ 3) :
    3 ≤ (F.filter (fun A => Disjoint T A)).card := by
  by_contra hlt
  let R := F.filter (fun A => Disjoint T A)
  have hRle : R.card ≤ 2 * 1 := by
    change (F.filter (fun A => Disjoint T A)).card ≤ 2 at *
    omega
  have hNE : ∀ X ∈ R, X.Nonempty := fun X hX =>
    Finset.card_pos.mp (by rw [hF.1 X (Finset.mem_filter.mp hX).1]; omega)
  obtain ⟨C, hCcard, hChit⟩ := exists_cover_of_intersecting 1 R
    (fun X hX Y hY => hF.2.1 X (Finset.mem_filter.mp hX).1 Y (Finset.mem_filter.mp hY).1)
    hNE hRle
  let S := T ∪ C
  have hScard : S.card ≤ 4 := by
    dsimp only [S]
    have hu := Finset.card_union_le T C
    omega
  have hHit : HitsAll S F := by
    intro E hEF
    by_cases hTE : (T ∩ E).Nonempty
    · obtain ⟨y, hy⟩ := hTE
      exact ⟨y, Finset.mem_inter.mpr
        ⟨Finset.mem_union_left C (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2⟩⟩
    · have hdisj : Disjoint T E :=
        Finset.disjoint_left.mpr fun y hyT hyE => hTE ⟨y, Finset.mem_inter.mpr ⟨hyT, hyE⟩⟩
      obtain ⟨y, hy⟩ := hChit E (Finset.mem_filter.mpr ⟨hEF, hdisj⟩)
      exact ⟨y, Finset.mem_inter.mpr
        ⟨Finset.mem_union_right T (Finset.mem_inter.mp hy).1, (Finset.mem_inter.mp hy).2⟩⟩
  exact not_hitsAll_of_isErdosLovaszFamily hF hScard hHit

lemma sum_card_inter_erase_eq {F : Finset (Finset ℕ)} {A : Finset ℕ} (hA : A ∈ F) :
    ∑ B ∈ F.erase A, (A ∩ B).card = ∑ v ∈ A, (deg F v - 1) := by
  have h1 : ∀ B ∈ F.erase A, (A ∩ B).card = ∑ v ∈ A, if v ∈ B then 1 else 0 := by
    intro B _
    have hf : A ∩ B = A.filter (· ∈ B) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_filter]
    rw [hf, card_filter_eq_sum_ite]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun v hvA => ?_
  rw [← card_filter_eq_sum_ite]
  have heq : (F.erase A).filter (v ∈ ·) = (F.filter (v ∈ ·)).erase A := by
    ext B
    simp only [Finset.mem_filter, Finset.mem_erase]
    tauto
  rw [heq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, hvA⟩)]
  rfl

/-- Ordered pairwise intersection excess identity: for every `A ∈ F` in a 12-edge
Erdős–Lovász 5-family, `∑ B ∈ F.erase A, ((A ∩ B).card - 1) = (∑ v ∈ A, (deg F v - 1)) - 11`,
and globally `∑ A ∈ F, ∑ B ∈ F.erase A, ((A ∩ B).card - 1) = pairSum - 132`. -/
theorem card_twelve_five_ordered_inter_excess_eq {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) :
    (∀ A ∈ F,
      ∑ B ∈ F.erase A, ((A ∩ B).card - 1) =
        (∑ v ∈ A, ((F.filter (v ∈ ·)).card - 1)) - 11) ∧
      ∑ A ∈ F, ∑ B ∈ F.erase A, ((A ∩ B).card - 1) =
        (∑ v ∈ F.biUnion id, (F.filter (v ∈ ·)).card * ((F.filter (v ∈ ·)).card - 1)) - 132 := by
  have hloc : ∀ A ∈ F,
      (∑ B ∈ F.erase A, ((A ∩ B).card - 1)) + 11 = ∑ v ∈ A, (deg F v - 1) := by
    intro A hA
    have hadd : ∀ B ∈ F.erase A, ((A ∩ B).card - 1) + 1 = (A ∩ B).card := by
      intro B hB
      have hpos : 1 ≤ (A ∩ B).card :=
        Finset.card_pos.mpr (hF.2.1 A hA B (Finset.mem_of_mem_erase hB))
      omega
    have hc : (F.erase A).card = 11 := by rw [Finset.card_erase_of_mem hA, h12]
    calc (∑ B ∈ F.erase A, ((A ∩ B).card - 1)) + 11
        = (∑ B ∈ F.erase A, ((A ∩ B).card - 1)) + ∑ _B ∈ F.erase A, 1 := by
            rw [sum_const_nat_eq, hc, mul_one]
      _ = ∑ B ∈ F.erase A, (((A ∩ B).card - 1) + 1) := Finset.sum_add_distrib.symm
      _ = ∑ B ∈ F.erase A, (A ∩ B).card := Finset.sum_congr rfl hadd
      _ = ∑ v ∈ A, (deg F v - 1) := sum_card_inter_erase_eq hA
  refine ⟨fun A hA => ?_, ?_⟩
  · have h := hloc A hA
    change ∑ B ∈ F.erase A, ((A ∩ B).card - 1) = (∑ v ∈ A, (deg F v - 1)) - 11
    omega
  · have hglob : (∑ A ∈ F, ∑ B ∈ F.erase A, ((A ∩ B).card - 1)) + 132 =
        ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := by
      calc (∑ A ∈ F, ∑ B ∈ F.erase A, ((A ∩ B).card - 1)) + 132
          = (∑ A ∈ F, ∑ B ∈ F.erase A, ((A ∩ B).card - 1)) + ∑ _A ∈ F, 11 := by
              rw [sum_const_nat_eq, h12]
        _ = ∑ A ∈ F, ((∑ B ∈ F.erase A, ((A ∩ B).card - 1)) + 11) := Finset.sum_add_distrib.symm
        _ = ∑ A ∈ F, ∑ v ∈ A, (deg F v - 1) := Finset.sum_congr rfl hloc
        _ = ∑ v ∈ F.biUnion id, deg F v * (deg F v - 1) := sum_deg_mul_sub_one_eq_sum_edge_sum F
    change ∑ A ∈ F, ∑ B ∈ F.erase A, ((A ∩ B).card - 1) =
      (∑ v ∈ F.biUnion id, deg F v * (deg F v - 1)) - 132
    omega

/-- Every strictly linear edge `L ∈ F` (`∑ v ∈ L, (deg F v - 1) = 11`) in a 12-edge
Erdős–Lovász 5-family intersects every other edge `B ∈ F.erase L` in exactly `1` vertex. -/
theorem card_twelve_five_linear_edge_inter_eq_one {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) {L B : Finset ℕ}
    (hL : L ∈ F) (hlin : ∑ v ∈ L, ((F.filter (v ∈ ·)).card - 1) = 11) (hB : B ∈ F.erase L) :
    (L ∩ B).card = 1 := by
  have hsum0 : ∑ X ∈ F.erase L, ((L ∩ X).card - 1) = 0 := by
    have h := (card_twelve_five_ordered_inter_excess_eq hF h12).1 L hL
    omega
  have hle : (L ∩ B).card - 1 ≤ ∑ X ∈ F.erase L, ((L ∩ X).card - 1) :=
    Finset.single_le_sum (f := fun X => (L ∩ X).card - 1) (fun _ _ => Nat.zero_le _) hB
  have hpos : 1 ≤ (L ∩ B).card :=
    Finset.card_pos.mpr (hF.2.1 L hL B (Finset.mem_of_mem_erase hB))
  omega



noncomputable def core24 (F : Finset (Finset ℕ)) (A : Finset ℕ) : Finset ℕ :=
  A.filter (fun v => deg F v = 2 ∨ deg F v = 4)

noncomputable def zPair (F : Finset (Finset ℕ)) (A B : Finset ℕ) : ℕ :=
  if (core24 F A ∩ core24 F B).card = 0 then 1 else 0

lemma three_mul_le_sq_add_two (x : ℕ) : 3 * x ≤ x * x + 2 := by
  by_cases h : x < 3
  · rcases x with _ | _ | _ | x <;> omega
  · have h3 : 3 ≤ x := by omega
    have hm : 3 * x ≤ x * x := Nat.mul_le_mul_right x h3
    omega

lemma edgeDeg4_eq_filter_deg4Set {F : Finset (Finset ℕ)} {A : Finset ℕ} (hA : A ∈ F) :
    (deg4Set F).filter (· ∈ A) = edgeDeg4 F A := by
  ext x
  simp only [deg4Set, edgeDeg4, Finset.mem_filter, Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨⟨_, hd4⟩, hxA⟩; exact ⟨hxA, hd4⟩
  · rintro ⟨hxA, hd4⟩; exact ⟨⟨⟨A, hA, hxA⟩, hd4⟩, hxA⟩

/-- Sum of triple-avoidance inequalities over all `20` ordered pairs of distinct degree-4
vertices at `n4 = 5`: `30 ≤ 4 * F1.card + F2.card`. -/
theorem card_twelve_five_v19_n4_five_triple_avoid_sum {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hn4 : ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 5) :
    let F1 := F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 1)
    let F2 := F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 2)
    30 ≤ 4 * F1.card + F2.card := by
  intro F1 F2
  have hV4_card : (deg4Set F).card = 5 := hn4
  have hF1_sub : F1 ⊆ F := Finset.filter_subset _ F
  have hF2_sub : F2 ⊆ F := Finset.filter_subset _ F
  have hpt : ∀ w1 ∈ deg4Set F, ∀ w2 ∈ (deg4Set F).erase w1, ∀ A ∈ F,
      (if Disjoint (((deg4Set F).erase w1).erase w2) A then 1 else 0) ≤
        (if A ∈ F1 ∧ w1 ∈ A then 1 else 0) +
          (if A ∈ F1 ∧ w2 ∈ A then 1 else 0) +
          (if A ∈ F2 ∧ w1 ∈ A ∧ w2 ∈ A then 1 else 0) := by
    intro w1 hw1 w2 hw2 A hA
    have hw2_ne : w2 ≠ w1 := (Finset.mem_erase.mp hw2).1
    by_cases hdisj : Disjoint (((deg4Set F).erase w1).erase w2) A
    · rw [if_pos hdisj]
      have hsub : edgeDeg4 F A ⊆ ({w1, w2} : Finset ℕ) := by
        intro v hv
        have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
        have hvd4 : deg F v = 4 := (Finset.mem_filter.mp hv).2
        have hvV4 : v ∈ deg4Set F :=
          Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hA, hvA⟩, hvd4⟩
        by_cases hv1 : v = w1
        · simp [hv1]
        · by_cases hv2 : v = w2
          · simp [hv2]
          · exfalso
            have hvT : v ∈ ((deg4Set F).erase w1).erase w2 :=
              Finset.mem_erase.mpr ⟨hv2, Finset.mem_erase.mpr ⟨hv1, hvV4⟩⟩
            exact Finset.disjoint_left.mp hdisj hvT hvA
      have hle2 : (edgeDeg4 F A).card ≤ 2 := by
        calc (edgeDeg4 F A).card ≤ ({w1, w2} : Finset ℕ).card := Finset.card_le_card hsub
          _ = 2 := Finset.card_pair hw2_ne.symm
      have hge1 : 1 ≤ (edgeDeg4 F A).card := by
        have hloc := (card_twelve_five_local_excess_identity hF h12 hA).2.2.2.2
        change _ ≤ (edgeDeg4 F A).card at hloc
        omega
      rcases (by omega : (edgeDeg4 F A).card = 1 ∨ (edgeDeg4 F A).card = 2) with hk1 | hk2
      · have hAF1 : A ∈ F1 := Finset.mem_filter.mpr ⟨hA, hk1⟩
        obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (edgeDeg4 F A).card)
        have hvA : v ∈ A := (Finset.mem_filter.mp hv).1
        have hvw : v = w1 ∨ v = w2 := by simpa using hsub hv
        rcases hvw with rfl | rfl
        · have hp : (if A ∈ F1 ∧ v ∈ A then 1 else 0) = 1 := if_pos ⟨hAF1, hvA⟩; omega
        · have hp : (if A ∈ F1 ∧ v ∈ A then 1 else 0) = 1 := if_pos ⟨hAF1, hvA⟩; omega
      · have hAF2 : A ∈ F2 := Finset.mem_filter.mpr ⟨hA, hk2⟩
        have heq_pair : edgeDeg4 F A = ({w1, w2} : Finset ℕ) :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hw2_ne.symm, hk2])
        have hw1E : w1 ∈ edgeDeg4 F A := by rw [heq_pair]; simp
        have hw2E : w2 ∈ edgeDeg4 F A := by rw [heq_pair]; simp
        have hw1A : w1 ∈ A := (Finset.mem_filter.mp hw1E).1
        have hw2A : w2 ∈ A := (Finset.mem_filter.mp hw2E).1
        have hp : (if A ∈ F2 ∧ w1 ∈ A ∧ w2 ∈ A then 1 else 0) = 1 := if_pos ⟨hAF2, hw1A, hw2A⟩
        omega
    · rw [if_neg hdisj]; omega
  let g1 (w1 _w2 : ℕ) := ∑ A ∈ F, if A ∈ F1 ∧ w1 ∈ A then 1 else 0
  let g2 (_w1 w2 : ℕ) := ∑ A ∈ F, if A ∈ F1 ∧ w2 ∈ A then 1 else 0
  let g3 (w1 w2 : ℕ) := ∑ A ∈ F, if A ∈ F2 ∧ w1 ∈ A ∧ w2 ∈ A then 1 else 0
  have hw2_bound : ∀ w1 ∈ deg4Set F, ∀ w2 ∈ (deg4Set F).erase w1,
      3 ≤ g1 w1 w2 + g2 w1 w2 + g3 w1 w2 := by
    intro w1 hw1 w2 hw2
    have hc1 : ((deg4Set F).erase w1).card = 4 := by
      rw [Finset.card_erase_of_mem hw1, hV4_card]
    have hc2 : (((deg4Set F).erase w1).erase w2).card ≤ 3 := by
      rw [Finset.card_erase_of_mem hw2, hc1]
    have h3 : 3 ≤ ∑ A ∈ F, (if Disjoint (((deg4Set F).erase w1).erase w2) A then 1 else 0) := by
      rw [← card_filter_eq_sum_ite]
      exact erdosLovasz_five_triple_avoid_ge_three hF hc2
    have hsum_le := Finset.sum_le_sum (hpt w1 hw1 w2 hw2)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum_le
    dsimp only [g1, g2, g3]
    omega
  have h60 : 60 ≤ (∑ w1 ∈ deg4Set F, ∑ w2 ∈ (deg4Set F).erase w1, g1 w1 w2) +
      (∑ w1 ∈ deg4Set F, ∑ w2 ∈ (deg4Set F).erase w1, g2 w1 w2) +
      (∑ w1 ∈ deg4Set F, ∑ w2 ∈ (deg4Set F).erase w1, g3 w1 w2) := by
    have hw1_b : ∀ w1 ∈ deg4Set F,
        12 ≤ (∑ w2 ∈ (deg4Set F).erase w1, g1 w1 w2) +
            (∑ w2 ∈ (deg4Set F).erase w1, g2 w1 w2) +
            (∑ w2 ∈ (deg4Set F).erase w1, g3 w1 w2) := by
      intro w1 hw1
      have hc1 : ((deg4Set F).erase w1).card = 4 := by
        rw [Finset.card_erase_of_mem hw1, hV4_card]
      have hs := Finset.sum_le_sum (f := fun _ => 3)
        (g := fun w2 => g1 w1 w2 + g2 w1 w2 + g3 w1 w2) (hw2_bound w1 hw1)
      rw [sum_const_nat_eq, hc1, Finset.sum_add_distrib, Finset.sum_add_distrib] at hs
      omega
    have hs2 := Finset.sum_le_sum (f := fun _ => 12)
      (g := fun w1 => (∑ w2 ∈ (deg4Set F).erase w1, g1 w1 w2) +
        (∑ w2 ∈ (deg4Set F).erase w1, g2 w1 w2) +
        (∑ w2 ∈ (deg4Set F).erase w1, g3 w1 w2)) hw1_b
    rw [sum_const_nat_eq, hV4_card, Finset.sum_add_distrib, Finset.sum_add_distrib] at hs2
    omega
  have hg1_eq : ∀ w, (∑ A ∈ F, if A ∈ F1 ∧ w ∈ A then 1 else 0) = (F1.filter (w ∈ ·)).card := by
    intro w
    rw [← card_filter_eq_sum_ite]
    congr 1; ext A; simp only [Finset.mem_filter]
    exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hF1_sub h1, h1, h2⟩⟩
  have hsum_F1_v4 : ∑ w ∈ deg4Set F, (F1.filter (w ∈ ·)).card = F1.card := by
    have h1 : ∀ w ∈ deg4Set F, (F1.filter (w ∈ ·)).card = ∑ A ∈ F1, if w ∈ A then 1 else 0 :=
      fun w _ => card_filter_eq_sum_ite F1 (w ∈ ·)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ A ∈ F1, (∑ w ∈ deg4Set F, if w ∈ A then 1 else 0) = 1 := by
      intro A hAF1
      rw [← card_filter_eq_sum_ite, edgeDeg4_eq_filter_deg4Set (hF1_sub hAF1)]
      exact (Finset.mem_filter.mp hAF1).2
    rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_one]
  have hS1 : (∑ w1 ∈ deg4Set F, ∑ w2 ∈ (deg4Set F).erase w1, g1 w1 w2) = 4 * F1.card := by
    have hw1_s : ∀ w1 ∈ deg4Set F,
        (∑ w2 ∈ (deg4Set F).erase w1, g1 w1 w2) = 4 * (F1.filter (w1 ∈ ·)).card := by
      intro w1 hw1
      dsimp only [g1]
      rw [sum_const_nat_eq, Finset.card_erase_of_mem hw1, hV4_card, hg1_eq w1]
    rw [Finset.sum_congr rfl hw1_s, ← Finset.mul_sum, hsum_F1_v4]
  have hS2 : (∑ w1 ∈ deg4Set F, ∑ w2 ∈ (deg4Set F).erase w1, g2 w1 w2) = 4 * F1.card := by
    have hw1_s : ∀ w1 ∈ deg4Set F,
        (∑ w2 ∈ (deg4Set F).erase w1, g2 w1 w2) =
          ∑ w2 ∈ deg4Set F, if w2 ≠ w1 then (F1.filter (w2 ∈ ·)).card else 0 := by
      intro w1 _
      dsimp only [g2]
      have hc2 : ∀ w2 ∈ (deg4Set F).erase w1,
          (∑ A ∈ F, if A ∈ F1 ∧ w2 ∈ A then 1 else 0) = (F1.filter (w2 ∈ ·)).card :=
        fun w2 _ => hg1_eq w2
      rw [Finset.sum_congr rfl hc2, ← Finset.sum_filter]
      congr 1; ext w2; simp only [Finset.mem_erase, Finset.mem_filter, and_comm]
    rw [Finset.sum_congr rfl hw1_s, Finset.sum_comm]
    have hw2_s : ∀ w2 ∈ deg4Set F,
        (∑ w1 ∈ deg4Set F, if w2 ≠ w1 then (F1.filter (w2 ∈ ·)).card else 0) =
          4 * (F1.filter (w2 ∈ ·)).card := by
      intro w2 hw2
      have hne_eq : ∀ w1 ∈ deg4Set F,
          (if w2 ≠ w1 then (F1.filter (w2 ∈ ·)).card else 0) =
            if w1 ∈ (deg4Set F).erase w2 then (F1.filter (w2 ∈ ·)).card else 0 := by
        intro w1 hw1
        by_cases h : w1 = w2
        · subst h; simp
        · have hm : w1 ∈ (deg4Set F).erase w2 := Finset.mem_erase.mpr ⟨h, hw1⟩
          rw [if_pos (Ne.symm h), if_pos hm]
      rw [Finset.sum_congr rfl hne_eq, ← Finset.sum_filter]
      have hf : (deg4Set F).filter (· ∈ (deg4Set F).erase w2) = (deg4Set F).erase w2 := by
        ext x; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [hf, sum_const_nat_eq, Finset.card_erase_of_mem hw2, hV4_card]
    rw [Finset.sum_congr rfl hw2_s, ← Finset.mul_sum, hsum_F1_v4]
  have hS3 : (∑ w1 ∈ deg4Set F, ∑ w2 ∈ (deg4Set F).erase w1, g3 w1 w2) = 2 * F2.card := by
    have hg3_eq : ∀ w1 w2, g3 w1 w2 = ∑ A ∈ F2, if w1 ∈ A ∧ w2 ∈ A then 1 else 0 := by
      intro w1 w2; dsimp only [g3]
      rw [← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite]
      congr 1; ext A; simp only [Finset.mem_filter]
      exact ⟨fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨hF2_sub h1, h1, h2⟩⟩
    have hw1_s : ∀ w1 ∈ deg4Set F,
        (∑ w2 ∈ (deg4Set F).erase w1, g3 w1 w2) =
          ∑ A ∈ F2, ∑ w2 ∈ (deg4Set F).erase w1, if w1 ∈ A ∧ w2 ∈ A then 1 else 0 := by
      intro w1 _
      have hc : ∀ w2 ∈ (deg4Set F).erase w1, g3 w1 w2 = ∑ A ∈ F2, if w1 ∈ A ∧ w2 ∈ A then 1 else 0 :=
        fun w2 _ => hg3_eq w1 w2
      rw [Finset.sum_congr rfl hc, Finset.sum_comm]
    rw [Finset.sum_congr rfl hw1_s, Finset.sum_comm]
    have hA_s : ∀ A ∈ F2,
        (∑ w1 ∈ deg4Set F, ∑ w2 ∈ (deg4Set F).erase w1, if w1 ∈ A ∧ w2 ∈ A then 1 else 0) = 2 := by
      intro A hAF2
      have hk2 : (edgeDeg4 F A).card = 2 := (Finset.mem_filter.mp hAF2).2
      have hw1_inner : ∀ w1 ∈ deg4Set F,
          (∑ w2 ∈ (deg4Set F).erase w1, if w1 ∈ A ∧ w2 ∈ A then 1 else 0) =
            if w1 ∈ edgeDeg4 F A then 1 else 0 := by
        intro w1 hw1
        by_cases hw1E : w1 ∈ edgeDeg4 F A
        · have hw1A : w1 ∈ A := (Finset.mem_filter.mp hw1E).1
          rw [if_pos hw1E]
          have hs : ∀ w2 ∈ (deg4Set F).erase w1,
              (if w1 ∈ A ∧ w2 ∈ A then 1 else 0) = if w2 ∈ A then 1 else 0 := fun _ _ => by simp [hw1A]
          rw [Finset.sum_congr rfl hs, ← card_filter_eq_sum_ite]
          have hfeq : ((deg4Set F).erase w1).filter (· ∈ A) = (edgeDeg4 F A).erase w1 := by
            ext x; simp only [Finset.mem_filter, Finset.mem_erase, ← edgeDeg4_eq_filter_deg4Set (hF2_sub hAF2)]; tauto
          rw [hfeq, Finset.card_erase_of_mem hw1E, hk2]
        · have hw1nA : w1 ∉ A := fun hw1A => hw1E (by rw [← edgeDeg4_eq_filter_deg4Set (hF2_sub hAF2)]; exact Finset.mem_filter.mpr ⟨hw1, hw1A⟩)
          rw [if_neg hw1E]; simp [hw1nA]
      rw [Finset.sum_congr rfl hw1_inner, ← card_filter_eq_sum_ite]
      have hf : (deg4Set F).filter (· ∈ edgeDeg4 F A) = edgeDeg4 F A := by
        ext x; simp only [Finset.mem_filter, ← edgeDeg4_eq_filter_deg4Set (hF2_sub hAF2)]; tauto
      rw [hf, hk2]
    rw [Finset.sum_congr rfl hA_s, sum_const_nat_eq, mul_comm]
  omega



lemma zPair_symm (F : Finset (Finset ℕ)) (A B : Finset ℕ) :
    zPair F A B = zPair F B A := by
  simp only [zPair, Finset.inter_comm]

lemma core24_eq_edgeDeg4_of_k4_eq_one {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    {A : Finset ℕ} (hA : A ∈ F) (hk1 : (edgeDeg4 F A).card = 1) :
    core24 F A = edgeDeg4 F A := by
  have hloc := (card_twelve_five_local_excess_identity hF h12 hA).2.2.2.2
  change (A.filter (fun v => deg F v = 2)).card + 1 ≤ (edgeDeg4 F A).card at hloc
  have hk2_0 : (A.filter (fun v => deg F v = 2)).card = 0 := by omega
  have hd2_empty : A.filter (fun v => deg F v = 2) = ∅ := Finset.card_eq_zero.mp hk2_0
  ext x
  simp only [core24, edgeDeg4, Finset.mem_filter]
  constructor
  · rintro ⟨hxA, hd2 | hd4⟩
    · exfalso
      have hmem : x ∈ A.filter (fun v => deg F v = 2) := Finset.mem_filter.mpr ⟨hxA, hd2⟩
      simp [hd2_empty] at hmem
    · exact ⟨hxA, hd4⟩
  · rintro ⟨hxA, hd4⟩
    exact ⟨hxA, Or.inr hd4⟩

lemma zPair_of_k4_eq_one {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    {A : Finset ℕ} (hA : A ∈ F) {w : ℕ} (hw_eq : edgeDeg4 F A = {w})
    (B : Finset ℕ) :
    zPair F A B = if w ∉ B then 1 else 0 := by
  have hk1 : (edgeDeg4 F A).card = 1 := by rw [hw_eq]; simp
  have hcoreA : core24 F A = {w} := (core24_eq_edgeDeg4_of_k4_eq_one hF h12 hA hk1).trans hw_eq
  have hw_mem : w ∈ edgeDeg4 F A := by rw [hw_eq]; simp
  have hwd4 : deg F w = 4 := (Finset.mem_filter.mp hw_mem).2
  dsimp only [zPair]
  rw [hcoreA]
  by_cases hwB : w ∈ B
  · have hw_coreB : w ∈ core24 F B := Finset.mem_filter.mpr ⟨hwB, Or.inr hwd4⟩
    have hne0 : (({w} : Finset ℕ) ∩ core24 F B).card ≠ 0 := by
      intro h0
      have hemp := Finset.card_eq_zero.mp h0
      have hmem : w ∈ ({w} : Finset ℕ) ∩ core24 F B :=
        Finset.mem_inter.mpr ⟨Finset.mem_singleton_self w, hw_coreB⟩
      simp [hemp] at hmem
    rw [if_neg hne0, if_neg (by simp [hwB])]
  · have h0 : (({w} : Finset ℕ) ∩ core24 F B).card = 0 := by
      apply Finset.card_eq_zero.mpr
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
      rintro ⟨rfl, hxB⟩
      exact hwB (Finset.mem_filter.mp hxB).1
    rw [if_pos h0, if_pos hwB]

/-- Computer-free elimination of the extremal profile `n4 = 5` at `|V(F)| = 19` for any
12-edge Erdős–Lovász 5-family `F`: `n4 ≠ 5`. -/
theorem card_twelve_five_v19_n4_ne_five {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv19 : (F.biUnion id).card = 19) :
    ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card ≠ 5 := by
  intro hn4
  let V := F.biUnion id
  let V2 := V.filter (fun v => deg F v = 2)
  let V3 := V.filter (fun v => deg F v = 3)
  have hV4_card : (deg4Set F).card = 5 := hn4
  have hvc := card_twelve_five_vertex_count_eq hF h12
  change V.card = V2.card + V3.card + (deg4Set F).card ∧
    2 * V2.card + 3 * V3.card + 4 * (deg4Set F).card = 60 ∧
    2 * V.card + V3.card + 2 * (deg4Set F).card = 60 at hvc
  have hV19 : V.card = 19 := hv19
  have hV2_card : V2.card = 2 := by omega
  have hV3_card : V3.card = 12 := by omega
  have hex := card_twelve_five_excess_bound hF h12
  let pairSum := ∑ v ∈ V, deg F v * (deg F v - 1)
  change 132 ≤ pairSum ∧ (pairSum - 132) + V3.card = 8 * (21 - V.card) ∧
    pairSum - 132 ≤ 8 * (21 - V.card) at hex
  have hex4 : pairSum - 132 = 4 := by omega
  let F1 := F.filter (fun A => (edgeDeg4 F A).card = 1)
  let F2 := F.filter (fun A => (edgeDeg4 F A).card = 2)
  have hF1_sub : F1 ⊆ F := Finset.filter_subset _ F
  have hF2_sub : F2 ⊆ F := Finset.filter_subset _ F
  have h30 : 30 ≤ 4 * F1.card + F2.card :=
    card_twelve_five_v19_n4_five_triple_avoid_sum hF h12 hn4
  have hsum_k4 : ∑ A ∈ F, (edgeDeg4 F A).card = 20 := by
    have h1 : ∀ A ∈ F, (edgeDeg4 F A).card = ∑ w ∈ deg4Set F, if w ∈ A then 1 else 0 := by
      intro A hA; rw [← edgeDeg4_eq_filter_deg4Set hA, card_filter_eq_sum_ite]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ w ∈ deg4Set F, (∑ A ∈ F, if w ∈ A then 1 else 0) = 4 := by
      intro w hw; rw [← card_filter_eq_sum_ite]; exact (Finset.mem_filter.mp hw).2
    rw [Finset.sum_congr rfl h2, sum_const_nat_eq, hV4_card]
  have hM2_le8 : F2.card ≤ 8 := by
    have hpt2 : ∀ A ∈ F,
        (if (edgeDeg4 F A).card = 2 then 1 else 0) + 1 ≤ (edgeDeg4 F A).card := by
      intro A hA
      have hk1 := (card_twelve_five_local_excess_identity hF h12 hA).2.2.2.2
      change _ ≤ (edgeDeg4 F A).card at hk1
      split_ifs <;> omega
    have hs := Finset.sum_le_sum hpt2
    rw [Finset.sum_add_distrib, ← card_filter_eq_sum_ite, sum_const_nat_eq, h12, mul_one,
      hsum_k4] at hs
    change F2.card + 12 ≤ 20 at hs
    omega
  have hM1_ge7 : 7 ≤ F1.card := by
    by_contra hlt7
    have hdisj12 : Disjoint F1 F2 := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hsub12 : F1 ∪ F2 ⊆ F := Finset.union_subset hF1_sub hF2_sub
    have hcard12 : F1.card + F2.card ≤ 12 := by
      rw [← Finset.card_union_of_disjoint hdisj12, ← h12]
      exact Finset.card_le_card hsub12
    have h6 : F1.card = 6 ∧ F2.card = 6 := by omega
    have heq12 : F1 ∪ F2 = F := Finset.eq_of_subset_of_card_le hsub12
      (by rw [Finset.card_union_of_disjoint hdisj12]; omega)
    have h18 : ∑ A ∈ F1 ∪ F2, (edgeDeg4 F A).card = 18 := by
      rw [Finset.sum_union hdisj12,
        Finset.sum_congr rfl (fun A hA => (Finset.mem_filter.mp hA).2),
        Finset.sum_congr rfl (fun A hA => (Finset.mem_filter.mp hA).2),
        sum_const_nat_eq, sum_const_nat_eq, h6.1, h6.2]
    rw [heq12] at h18
    omega
  have hM1_le8 : F1.card ≤ 8 := by
    let F_d2_0 := F.filter (fun A => (A.filter (fun v => deg F v = 2)).card = 0)
    have hd2 := (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).2
    change F_d2_0.card + 2 * V2.card = 12 at hd2
    have hsub0 : F1 ⊆ F_d2_0 := by
      intro A hAF1
      have hA := (Finset.mem_filter.mp hAF1).1
      have hk1 := (Finset.mem_filter.mp hAF1).2
      have hloc := (card_twelve_five_local_excess_identity hF h12 hA).2.2.2.2
      change (A.filter (fun v => deg F v = 2)).card + 1 ≤ (edgeDeg4 F A).card at hloc
      exact Finset.mem_filter.mpr ⟨hA, by omega⟩
    have hle0 : F1.card ≤ F_d2_0.card := Finset.card_le_card hsub0
    omega
  let Zcore := ∑ A ∈ F, ∑ B ∈ F.erase A, zPair F A B
  have hZ_le72 : Zcore ≤ 72 := by
    let U24 := V.filter (fun v => deg F v = 2 ∨ deg F v = 4)
    have hsum_core : ∑ A ∈ F, ∑ B ∈ F.erase A, (core24 F A ∩ core24 F B).card = 64 := by
      have h1 : ∀ A ∈ F, ∀ B ∈ F.erase A,
          (core24 F A ∩ core24 F B).card =
            ∑ v ∈ U24, if v ∈ A ∧ v ∈ B then 1 else 0 := by
        intro A hA B _
        have hset : core24 F A ∩ core24 F B = U24.filter (fun v => v ∈ A ∧ v ∈ B) := by
          ext x
          constructor
          · intro hx
            have hx1 := (Finset.mem_inter.mp hx).1
            have hx2 := (Finset.mem_inter.mp hx).2
            have hxA := (Finset.mem_filter.mp hx1).1
            have hd := (Finset.mem_filter.mp hx1).2
            have hxB := (Finset.mem_filter.mp hx2).1
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨A, hA, hxA⟩, hd⟩, hxA, hxB⟩
          · intro hx
            have hxU := (Finset.mem_filter.mp hx).1
            have hAB := (Finset.mem_filter.mp hx).2
            have hd := (Finset.mem_filter.mp hxU).2
            exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hAB.1, hd⟩, Finset.mem_filter.mpr ⟨hAB.2, hd⟩⟩
        rw [hset, card_filter_eq_sum_ite]
      have h2 : ∀ A ∈ F,
          (∑ B ∈ F.erase A, (core24 F A ∩ core24 F B).card) =
            ∑ v ∈ U24, ∑ B ∈ F.erase A, if v ∈ A ∧ v ∈ B then 1 else 0 := by
        intro A hA
        rw [Finset.sum_congr rfl (h1 A hA), Finset.sum_comm]
      rw [Finset.sum_congr rfl h2, Finset.sum_comm]
      have h3 : ∀ v ∈ U24,
          (∑ A ∈ F, ∑ B ∈ F.erase A, if v ∈ A ∧ v ∈ B then 1 else 0) =
            deg F v * (deg F v - 1) := by
        intro v _
        have hinner : ∀ A ∈ F,
            (∑ B ∈ F.erase A, if v ∈ A ∧ v ∈ B then 1 else 0) =
              if v ∈ A then deg F v - 1 else 0 := by
          intro A hA
          by_cases hvA : v ∈ A
          · rw [if_pos hvA]
            have hs : ∀ B ∈ F.erase A, (if v ∈ A ∧ v ∈ B then 1 else 0) = if v ∈ B then 1 else 0 :=
              fun _ _ => by simp [hvA]
            rw [Finset.sum_congr rfl hs, ← card_filter_eq_sum_ite]
            have hfeq : (F.erase A).filter (v ∈ ·) = (F.filter (v ∈ ·)).erase A := by
              ext B; simp only [Finset.mem_filter, Finset.mem_erase]
              exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
            rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, hvA⟩)]; rfl
          · rw [if_neg hvA]; simp [hvA]
        rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter, sum_const_nat_eq]; rfl
      rw [Finset.sum_congr rfl h3]
      have hsplit24 : ∑ v ∈ U24, deg F v * (deg F v - 1) =
          (∑ v ∈ U24.filter (fun v => deg F v = 2), deg F v * (deg F v - 1)) +
            (∑ v ∈ U24.filter (fun v => ¬(deg F v = 2)), deg F v * (deg F v - 1)) :=
        (Finset.sum_filter_add_sum_filter_not U24 (fun v => deg F v = 2) _).symm
      have hU2 : U24.filter (fun v => deg F v = 2) = V2 := by
        ext x
        constructor
        · intro hx
          have h1 := (Finset.mem_filter.mp hx).1
          have h2 := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h2⟩
        · intro hx
          have h1 := (Finset.mem_filter.mp hx).1
          have h2 := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h1, Or.inl h2⟩, h2⟩
      have hU4 : U24.filter (fun v => ¬(deg F v = 2)) = deg4Set F := by
        ext x
        constructor
        · intro hx
          have h1 := (Finset.mem_filter.mp hx).1
          have hne2 := (Finset.mem_filter.mp hx).2
          rcases (Finset.mem_filter.mp h1).2 with h2 | h4
          · exact False.elim (hne2 h2)
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h1).1, h4⟩
        · intro hx
          have h1 := (Finset.mem_filter.mp hx).1
          have h4 := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h1, Or.inr h4⟩, by omega⟩
      rw [hsplit24, hU2, hU4]
      have hsV2 : ∑ v ∈ V2, deg F v * (deg F v - 1) = 4 := by
        have hv : ∀ v ∈ V2, deg F v * (deg F v - 1) = 2 := by
          intro v hv; rw [(Finset.mem_filter.mp hv).2]
        rw [Finset.sum_congr rfl hv, sum_const_nat_eq, hV2_card]
      have hsV4 : ∑ v ∈ deg4Set F, deg F v * (deg F v - 1) = 60 := by
        have hv : ∀ v ∈ deg4Set F, deg F v * (deg F v - 1) = 12 := by
          intro v hv; rw [(Finset.mem_filter.mp hv).2]
        rw [Finset.sum_congr rfl hv, sum_const_nat_eq, hV4_card]
      omega
    have hpt_z : ∀ A ∈ F, ∀ B ∈ F.erase A,
        (core24 F A ∩ core24 F B).card + zPair F A B ≤ 1 + ((A ∩ B).card - 1) := by
      intro A _ B _
      have hsub_ab : core24 F A ∩ core24 F B ⊆ A ∩ B := fun x hx =>
        Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (Finset.mem_inter.mp hx).1).1,
          (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).1⟩
      have hle_ab : (core24 F A ∩ core24 F B).card ≤ (A ∩ B).card := Finset.card_le_card hsub_ab
      dsimp only [zPair]
      split_ifs <;> omega
    have hA_z : ∀ A ∈ F,
        (∑ B ∈ F.erase A, (core24 F A ∩ core24 F B).card) + (∑ B ∈ F.erase A, zPair F A B) ≤
          11 + ∑ B ∈ F.erase A, ((A ∩ B).card - 1) := by
      intro A hA
      have hs := Finset.sum_le_sum (hpt_z A hA)
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq,
        Finset.card_erase_of_mem hA, h12, mul_one] at hs
      exact hs
    have htot_z := Finset.sum_le_sum hA_z
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq, h12,
      hsum_core, (card_twelve_five_ordered_inter_excess_eq hF h12).2] at htot_z
    change 64 + Zcore ≤ 12 * 11 + (pairSum - 132) at htot_z
    omega
  have hz_sum8 : ∀ A ∈ F1, (∑ B ∈ F, zPair F A B) = 8 ∧ (∑ B ∈ F.erase A, zPair F A B) = 8 := by
    intro A hAF1
    have hA : A ∈ F := hF1_sub hAF1
    have hk1 : (edgeDeg4 F A).card = 1 := (Finset.mem_filter.mp hAF1).2
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hk1
    have hw_mem : w ∈ edgeDeg4 F A := by rw [hw_eq]; simp
    have hwA : w ∈ A := (Finset.mem_filter.mp hw_mem).1
    have hwd4 : deg F w = 4 := (Finset.mem_filter.mp hw_mem).2
    have hz_eq : ∀ B, zPair F A B = if w ∉ B then 1 else 0 :=
      zPair_of_k4_eq_one hF h12 hA hw_eq
    have hsF : (∑ B ∈ F, zPair F A B) = 8 := by
      rw [Finset.sum_congr rfl (fun B _ => hz_eq B), ← card_filter_eq_sum_ite]
      have hav := deg_add_avoid_card F w
      change deg F w + (F.filter (w ∉ ·)).card = F.card at hav
      omega
    have hsEr : (∑ B ∈ F.erase A, zPair F A B) = 8 := by
      have hadd := Finset.add_sum_erase F (fun B => zPair F A B) hA
      have hself : zPair F A A = 0 := by rw [hz_eq A, if_neg (by simp [hwA])]
      omega
    exact ⟨hsF, hsEr⟩
  let F_not1 := F.filter (fun A => ¬((edgeDeg4 F A).card = 1))
  have hZ_split : Zcore =
      (∑ A ∈ F1, ∑ B ∈ F.erase A, zPair F A B) +
        (∑ A ∈ F_not1, ∑ B ∈ F.erase A, zPair F A B) :=
    (Finset.sum_filter_add_sum_filter_not F (fun A => (edgeDeg4 F A).card = 1) _).symm
  have hT1 : (∑ A ∈ F1, ∑ B ∈ F.erase A, zPair F A B) = 8 * F1.card := by
    rw [Finset.sum_congr rfl (fun A hA => (hz_sum8 A hA).2), sum_const_nat_eq, mul_comm]
  have hT2_ge : (∑ B ∈ F1, ∑ A ∈ F_not1, zPair F B A) ≤
      ∑ A ∈ F_not1, ∑ B ∈ F.erase A, zPair F A B := by
    rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun A hAn1 => ?_
    have hsub_er : F1 ⊆ F.erase A := by
      intro B hBF1
      refine Finset.mem_erase.mpr ⟨?_, hF1_sub hBF1⟩
      intro hBA; subst hBA
      exact (Finset.mem_filter.mp hAn1).2 (Finset.mem_filter.mp hBF1).2
    have heq_symm : ∑ B ∈ F1, zPair F B A = ∑ B ∈ F1, zPair F A B :=
      Finset.sum_congr rfl fun B _ => zPair_symm F B A
    rw [heq_symm]
    exact Finset.sum_le_sum_of_subset hsub_er
  have hF1_split : (∑ B ∈ F1, ∑ A ∈ F1, zPair F B A) +
      (∑ B ∈ F1, ∑ A ∈ F_not1, zPair F B A) = 8 * F1.card := by
    rw [← Finset.sum_add_distrib]
    have hB_s : ∀ B ∈ F1,
        (∑ A ∈ F1, zPair F B A) + (∑ A ∈ F_not1, zPair F B A) = 8 := by
      intro B hBF1
      rw [Finset.sum_filter_add_sum_filter_not F (fun A => (edgeDeg4 F A).card = 1)]
      exact (hz_sum8 B hBF1).1
    rw [Finset.sum_congr rfl hB_s, sum_const_nat_eq, mul_comm]
  let m1 (w : ℕ) := (F1.filter (w ∈ ·)).card
  have hF1_F1 : (∑ B ∈ F1, ∑ A ∈ F1, zPair F B A) +
      (∑ w ∈ deg4Set F, m1 w * m1 w) = F1.card * F1.card := by
    have hpt_BA : ∀ B ∈ F1, ∀ A ∈ F1,
        zPair F B A + (∑ w ∈ deg4Set F, if w ∈ B ∧ w ∈ A then 1 else 0) = 1 := by
      intro B hBF1 A _
      have hB : B ∈ F := hF1_sub hBF1
      have hk1 : (edgeDeg4 F B).card = 1 := (Finset.mem_filter.mp hBF1).2
      obtain ⟨w0, hw0_eq⟩ := Finset.card_eq_one.mp hk1
      have hw0_mem : w0 ∈ edgeDeg4 F B := by rw [hw0_eq]; simp
      have hw0_V4 : w0 ∈ deg4Set F := by
        rw [← edgeDeg4_eq_filter_deg4Set hB] at hw0_mem
        exact (Finset.mem_filter.mp hw0_mem).1
      rw [zPair_of_k4_eq_one hF h12 hB hw0_eq A]
      have hsum_w : (∑ w ∈ deg4Set F, if w ∈ B ∧ w ∈ A then 1 else 0) =
          if w0 ∈ A then 1 else 0 := by
        rw [← card_filter_eq_sum_ite]
        have hfeq : (deg4Set F).filter (fun w => w ∈ B ∧ w ∈ A) = ({w0} : Finset ℕ).filter (· ∈ A) := by
          ext x
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hxV4, hxB, hxA⟩
            have hxE : x ∈ edgeDeg4 F B := by
              rw [← edgeDeg4_eq_filter_deg4Set hB]; exact Finset.mem_filter.mpr ⟨hxV4, hxB⟩
            rw [hw0_eq] at hxE
            exact ⟨Finset.mem_singleton.mp hxE, hxA⟩
          · rintro ⟨rfl, hxA⟩
            exact ⟨hw0_V4, (Finset.mem_filter.mp hw0_mem).1, hxA⟩
        rw [hfeq]
        by_cases hw0A : w0 ∈ A
        · rw [if_pos hw0A]
          have hs1 : ({w0} : Finset ℕ).filter (· ∈ A) = {w0} := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hw0A⟩⟩
          rw [hs1]; simp
        · rw [if_neg hw0A]
          have hs0 : ({w0} : Finset ℕ).filter (· ∈ A) = ∅ := by
            ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
            rintro ⟨rfl, hxA⟩; exact hw0A hxA
          rw [hs0]; simp
      rw [hsum_w]
      by_cases hw0A : w0 ∈ A <;> simp [hw0A]
    have hB_eq : ∀ B ∈ F1,
        (∑ A ∈ F1, zPair F B A) +
          (∑ A ∈ F1, ∑ w ∈ deg4Set F, if w ∈ B ∧ w ∈ A then 1 else 0) = F1.card := by
      intro B hBF1
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl (hpt_BA B hBF1), sum_const_nat_eq, mul_one]
    have htot_eq : (∑ B ∈ F1, ∑ A ∈ F1, zPair F B A) +
        (∑ B ∈ F1, ∑ A ∈ F1, ∑ w ∈ deg4Set F, if w ∈ B ∧ w ∈ A then 1 else 0) =
        F1.card * F1.card := by
      rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hB_eq, sum_const_nat_eq]
    have hswap_sq : (∑ B ∈ F1, ∑ A ∈ F1, ∑ w ∈ deg4Set F, if w ∈ B ∧ w ∈ A then 1 else 0) =
        ∑ w ∈ deg4Set F, m1 w * m1 w := by
      have h1 : ∀ B ∈ F1,
          (∑ A ∈ F1, ∑ w ∈ deg4Set F, if w ∈ B ∧ w ∈ A then 1 else 0) =
            ∑ w ∈ deg4Set F, ∑ A ∈ F1, if w ∈ B ∧ w ∈ A then 1 else 0 :=
        fun _ _ => Finset.sum_comm
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => ?_
      have h2 : ∀ B ∈ F1,
          (∑ A ∈ F1, if w ∈ B ∧ w ∈ A then 1 else 0) = if w ∈ B then m1 w else 0 := by
        intro B _
        by_cases hwB : w ∈ B
        · rw [if_pos hwB]
          have hs : ∀ A ∈ F1, (if w ∈ B ∧ w ∈ A then 1 else 0) = if w ∈ A then 1 else 0 :=
            fun _ _ => by simp [hwB]
          rw [Finset.sum_congr rfl hs, ← card_filter_eq_sum_ite]
        · rw [if_neg hwB]; simp [hwB]
      rw [Finset.sum_congr rfl h2, ← Finset.sum_filter, sum_const_nat_eq]
    rw [hswap_sq] at htot_eq
    exact htot_eq
  have hm1_sum : ∑ w ∈ deg4Set F, m1 w = F1.card := by
    have h1 : ∀ w ∈ deg4Set F, m1 w = ∑ A ∈ F1, if w ∈ A then 1 else 0 :=
      fun w _ => card_filter_eq_sum_ite F1 (w ∈ ·)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ A ∈ F1, (∑ w ∈ deg4Set F, if w ∈ A then 1 else 0) = 1 := by
      intro A hAF1
      rw [← card_filter_eq_sum_ite, edgeDeg4_eq_filter_deg4Set (hF1_sub hAF1)]
      exact (Finset.mem_filter.mp hAF1).2
    rw [Finset.sum_congr rfl h2, sum_const_nat_eq, mul_one]
  have hsq_lb : 3 * F1.card ≤ (∑ w ∈ deg4Set F, m1 w * m1 w) + 10 := by
    have hs := Finset.sum_le_sum (s := deg4Set F) (fun w _ => three_mul_le_sq_add_two (m1 w))
    rw [← Finset.mul_sum, hm1_sum, Finset.sum_add_distrib, sum_const_nat_eq, hV4_card] at hs
    exact hs
  have hquad : 19 * F1.card ≤ Zcore + F1.card * F1.card + 10 := by omega
  rcases (by omega : F1.card = 7 ∨ F1.card = 8) with h7 | h8
  · rw [h7] at hquad; omega
  · rw [h8] at hquad; omega

/-- Tightened vertex-degree bounds at `|V(F)| = 19`: `6 ≤ n4 ≤ 9`, `3 ≤ n2 ≤ 6`, and
`4 ≤ n3 ≤ 10`. -/
theorem card_twelve_five_v19_tightened_n4_ge_six {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv19 : (F.biUnion id).card = 19) :
    let V := F.biUnion id
    let n2 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
    let n3 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card
    let n4 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    6 ≤ n4 ∧ n4 ≤ 9 ∧ 3 ≤ n2 ∧ n2 ≤ 6 ∧ 4 ≤ n3 ∧ n3 ≤ 10 ∧
      n2 + 3 = n4 ∧ n3 + 2 * n4 = 22 := by
  intro V n2 n3 n4
  have hvc := card_twelve_five_vertex_count_eq hF h12
  have hex := card_twelve_five_excess_bound hF h12
  have hn4_ge5 : 5 ≤ n4 := card_twelve_five_deg4_ge_five hF h12
  have hn4_ne5 : n4 ≠ 5 := card_twelve_five_v19_n4_ne_five hF h12 hv19
  have hd2_part := (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).2
  dsimp only [V, n2, n3, n4] at hvc hex hd2_part hn4_ge5 hn4_ne5 ⊢
  rw [hv19] at hvc hex
  omega

/-- Dual-star singleton-fiber structure at `|V(F)| = 19, n4 = 9`: for any edge `A0 ∈ F`
containing a unique degree-2 vertex `u0` (`W := A0.erase u0`, `W.card = 4`) and the second edge
`B0 ∈ F.erase A0` containing `u0` (`U := B0.erase u0`, `U.card = 4`), `W` and `B0` are disjoint,
`U` and `A0` are disjoint, every residual edge `C ∈ (F.erase A0).erase B0` meets both `W` and
`U`, and every vertex of `W` (resp. `U`) has at least `2` singleton `W`-fibers (resp. `U`-fibers)
in `(F.erase A0).erase B0`. -/
theorem erdosLovasz_five_deg2_dual_star_singleton_fibers {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F)
    {A0 B0 : Finset ℕ} {u0 : ℕ}
    (hA0 : A0 ∈ F) (hB0 : B0 ∈ F.erase A0)
    (hu0A : u0 ∈ A0) (hu0B : u0 ∈ B0) (hdeg_u0 : (F.filter (u0 ∈ ·)).card = 2) :
    let W := A0.erase u0
    let U := B0.erase u0
    let F_rest := (F.erase A0).erase B0
    Disjoint W B0 ∧ Disjoint U A0 ∧
      (∀ C ∈ F_rest, (C ∩ W).Nonempty ∧ (C ∩ U).Nonempty) ∧
      (∀ w ∈ W, 2 ≤ (F_rest.filter (fun C => C ∩ W = {w})).card) ∧
      (∀ x ∈ U, 2 ≤ (F_rest.filter (fun C => C ∩ U = {x})).card) := by
  intro W U F_rest
  have hB0F : B0 ∈ F := Finset.mem_of_mem_erase hB0
  have hB0_ne_A0 : B0 ≠ A0 := (Finset.mem_erase.mp hB0).1
  have hW_card : W.card = 4 := by
    dsimp only [W]; rw [Finset.card_erase_of_mem hu0A, hF.1 A0 hA0]
  have hU_card : U.card = 4 := by
    dsimp only [U]; rw [Finset.card_erase_of_mem hu0B, hF.1 B0 hB0F]
  have hu0_not_rest : ∀ C ∈ F_rest, u0 ∉ C := by
    intro C hC hvC
    have hC_ne_B0 : C ≠ B0 := (Finset.mem_erase.mp hC).1
    have hC_erA : C ∈ F.erase A0 := (Finset.mem_erase.mp hC).2
    have hC_ne_A0 : C ≠ A0 := (Finset.mem_erase.mp hC_erA).1
    have hCF : C ∈ F := (Finset.mem_erase.mp hC_erA).2
    have hsub3 : ({A0, B0, C} : Finset (Finset ℕ)) ⊆ F.filter (u0 ∈ ·) := by
      intro X hX
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hA0, hu0A⟩
      · exact Finset.mem_filter.mpr ⟨hB0F, hu0B⟩
      · exact Finset.mem_filter.mpr ⟨hCF, hvC⟩
    have hc3 : ({A0, B0, C} : Finset (Finset ℕ)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hC_ne_B0.symm]
      simp [hB0_ne_A0.symm, hC_ne_A0.symm]
    have hle := Finset.card_le_card hsub3
    omega
  have hrest_hit : ∀ C ∈ F_rest, (C ∩ W).Nonempty ∧ (C ∩ U).Nonempty := by
    intro C hC
    have hCF : C ∈ F := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hC)
    have hu0nC : u0 ∉ C := hu0_not_rest C hC
    refine ⟨?_, ?_⟩
    · obtain ⟨y, hy⟩ := hF.2.1 C hCF A0 hA0
      have hyC := (Finset.mem_inter.mp hy).1
      have hyA := (Finset.mem_inter.mp hy).2
      have hy_ne : y ≠ u0 := fun h => hu0nC (h ▸ hyC)
      exact ⟨y, Finset.mem_inter.mpr ⟨hyC, Finset.mem_erase.mpr ⟨hy_ne, hyA⟩⟩⟩
    · obtain ⟨y, hy⟩ := hF.2.1 C hCF B0 hB0F
      have hyC := (Finset.mem_inter.mp hy).1
      have hyB := (Finset.mem_inter.mp hy).2
      have hy_ne : y ≠ u0 := fun h => hu0nC (h ▸ hyC)
      exact ⟨y, Finset.mem_inter.mpr ⟨hyC, Finset.mem_erase.mpr ⟨hy_ne, hyB⟩⟩⟩
  have hdisj_WB0 : Disjoint W B0 := by
    by_contra hnd
    have hWB : (W ∩ B0).Nonempty := by
      by_contra hemp
      exact hnd (Finset.disjoint_left.mpr fun x hxW hxB => hemp ⟨x, Finset.mem_inter.mpr ⟨hxW, hxB⟩⟩)
    have hHitW : HitsAll W F := by
      intro E hEF
      by_cases hEA : E = A0
      · subst hEA
        obtain ⟨w, hwW⟩ := Finset.card_pos.mp (by omega : 0 < W.card)
        exact ⟨w, Finset.mem_inter.mpr ⟨hwW, Finset.erase_subset u0 E hwW⟩⟩
      · by_cases hEB : E = B0
        · subst hEB; exact hWB
        · have hEr : E ∈ F_rest :=
            Finset.mem_erase.mpr ⟨hEB, Finset.mem_erase.mpr ⟨hEA, hEF⟩⟩
          obtain ⟨w, hw⟩ := (hrest_hit E hEr).1
          exact ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).2, (Finset.mem_inter.mp hw).1⟩⟩
    exact not_hitsAll_of_isErdosLovaszFamily hF (by omega) hHitW
  have hdisj_UA0 : Disjoint U A0 := by
    refine Finset.disjoint_left.mpr fun x hxU hxA => ?_
    have hx_ne : x ≠ u0 := (Finset.mem_erase.mp hxU).1
    have hxB : x ∈ B0 := (Finset.mem_erase.mp hxU).2
    have hxW : x ∈ W := Finset.mem_erase.mpr ⟨hx_ne, hxA⟩
    exact Finset.disjoint_left.mp hdisj_WB0 hxW hxB
  have hfibW : ∀ w ∈ W, 2 ≤ (F_rest.filter (fun C => C ∩ W = {w})).card := by
    intro w hwW
    let Tw := W.erase w
    have hTw_card : Tw.card ≤ 3 := by
      dsimp only [Tw]; rw [Finset.card_erase_of_mem hwW, hW_card]
    have h3 := erdosLovasz_five_triple_avoid_ge_three hF hTw_card
    have hA0_not : A0 ∉ F.filter (fun E => Disjoint Tw E) := by
      intro hmem
      have hd := (Finset.mem_filter.mp hmem).2
      have hTw_pos : 0 < Tw.card := by
        dsimp only [Tw]; rw [Finset.card_erase_of_mem hwW, hW_card]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hTw_pos
      exact Finset.disjoint_left.mp hd hz (Finset.erase_subset u0 A0 (Finset.erase_subset w W hz))
    have hsub_ins : F.filter (fun E => Disjoint Tw E) ⊆
        insert B0 (F_rest.filter (fun C => C ∩ W = {w})) := by
      intro E hE
      have hEF : E ∈ F := (Finset.mem_filter.mp hE).1
      have hdE : Disjoint Tw E := (Finset.mem_filter.mp hE).2
      by_cases hEB : E = B0
      · simp [hEB]
      · have hEA : E ≠ A0 := fun h => hA0_not (h ▸ hE)
        have hEr : E ∈ F_rest := Finset.mem_erase.mpr ⟨hEB, Finset.mem_erase.mpr ⟨hEA, hEF⟩⟩
        refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hEr, ?_⟩)
        obtain ⟨z, hz⟩ := (hrest_hit E hEr).1
        have hzE := (Finset.mem_inter.mp hz).1
        have hzW := (Finset.mem_inter.mp hz).2
        have hzw : z = w := by
          by_contra hne
          exact Finset.disjoint_left.mp hdE (Finset.mem_erase.mpr ⟨hne, hzW⟩) hzE
        subst hzw
        ext y
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hyE, hyW⟩
          by_contra hne
          exact Finset.disjoint_left.mp hdE (Finset.mem_erase.mpr ⟨hne, hyW⟩) hyE
        · rintro rfl; exact ⟨hzE, hzW⟩
    have hle_ins := (Finset.card_le_card hsub_ins).trans (Finset.card_insert_le B0 _)
    omega
  have hfibU : ∀ x ∈ U, 2 ≤ (F_rest.filter (fun C => C ∩ U = {x})).card := by
    intro x hxU
    let Tx := U.erase x
    have hTx_card : Tx.card ≤ 3 := by
      dsimp only [Tx]; rw [Finset.card_erase_of_mem hxU, hU_card]
    have h3 := erdosLovasz_five_triple_avoid_ge_three hF hTx_card
    have hB0_not : B0 ∉ F.filter (fun E => Disjoint Tx E) := by
      intro hmem
      have hd := (Finset.mem_filter.mp hmem).2
      have hTx_pos : 0 < Tx.card := by
        dsimp only [Tx]; rw [Finset.card_erase_of_mem hxU, hU_card]; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hTx_pos
      exact Finset.disjoint_left.mp hd hz (Finset.erase_subset u0 B0 (Finset.erase_subset x U hz))
    have hsub_ins : F.filter (fun E => Disjoint Tx E) ⊆
        insert A0 (F_rest.filter (fun C => C ∩ U = {x})) := by
      intro E hE
      have hEF : E ∈ F := (Finset.mem_filter.mp hE).1
      have hdE : Disjoint Tx E := (Finset.mem_filter.mp hE).2
      by_cases hEA : E = A0
      · simp [hEA]
      · have hEB : E ≠ B0 := fun h => hB0_not (h ▸ hE)
        have hEr : E ∈ F_rest := Finset.mem_erase.mpr ⟨hEB, Finset.mem_erase.mpr ⟨hEA, hEF⟩⟩
        refine Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hEr, ?_⟩)
        obtain ⟨z, hz⟩ := (hrest_hit E hEr).2
        have hzE := (Finset.mem_inter.mp hz).1
        have hzU := (Finset.mem_inter.mp hz).2
        have hzx : z = x := by
          by_contra hne
          exact Finset.disjoint_left.mp hdE (Finset.mem_erase.mpr ⟨hne, hzU⟩) hzE
        subst hzx
        ext y
        simp only [Finset.mem_inter, Finset.mem_singleton]
        constructor
        · rintro ⟨hyE, hyU⟩
          by_contra hne
          exact Finset.disjoint_left.mp hdE (Finset.mem_erase.mpr ⟨hne, hyU⟩) hyE
        · rintro rfl; exact ⟨hzE, hzU⟩
    have hle_ins := (Finset.card_le_card hsub_ins).trans (Finset.card_insert_le A0 _)
    omega
  exact ⟨hdisj_WB0, hdisj_UA0, hrest_hit, hfibW, hfibU⟩


/-- At `|V(F)| = 19` and `n_4 = 9` (`n_2 = 6, n_3 = 4`), the edge-type counts
`m_2 = #{A ∈ F : k_4(A) = 2}`, `m_3 = #{A ∈ F : k_4(A) = 3}`, and
`m_4 = #{A ∈ F : k_4(A) = 4}` satisfy `m_2 + m_3 + m_4 = 12`,
`2 * m_2 + 3 * m_3 + 4 * m_4 = 36`, `m_2 = m_4`, and `m_3 + 2 * m_4 = 12`. -/
theorem card_twelve_five_v19_n4_nine_edge_spectrum_balance {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) (hv19 : (F.biUnion id).card = 19)
    (hn4 : ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 9) :
    let m2 := (F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 2)).card
    let m3 := (F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 3)).card
    let m4 := (F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 4)).card
    m2 + m3 + m4 = 12 ∧ 2 * m2 + 3 * m3 + 4 * m4 = 36 ∧ m2 = m4 ∧ m3 + 2 * m4 = 12 := by
  intro m2 m3 m4
  have h9 := (card_twelve_five_v19_extremal_profile_constraints hF h12 hv19).2 hn4
  let deg4Set := (F.biUnion id).filter (fun v => deg F v = 4)
  have hfilter_eq : ∀ A ∈ F, deg4Set.filter (· ∈ A) = A.filter (fun v => deg F v = 4) := by
    intro A hA
    ext x
    simp only [deg4Set, Finset.mem_filter, Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨⟨_, hd4⟩, hxA⟩; exact ⟨hxA, hd4⟩
    · rintro ⟨hxA, hd4⟩; exact ⟨⟨⟨A, hA, hxA⟩, hd4⟩, hxA⟩
  have hdouble : ∑ A ∈ F, (A.filter (fun v => deg F v = 4)).card = 36 := by
    have h1 : ∀ A ∈ F,
        (A.filter (fun v => deg F v = 4)).card = ∑ v ∈ deg4Set, if v ∈ A then 1 else 0 := by
      intro A hA
      rw [← hfilter_eq A hA, card_filter_eq_sum_ite]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ v ∈ deg4Set, (∑ A ∈ F, if v ∈ A then 1 else 0) = 4 := by
      intro v hv
      rw [← card_filter_eq_sum_ite]
      exact (Finset.mem_filter.mp hv).2
    rw [Finset.sum_congr rfl h2, sum_const_nat_eq]
    change deg4Set.card * 4 = 36
    dsimp only [deg4Set]
    change ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card * 4 = 36
    omega
  have hpt : ∀ A ∈ F,
      ((if (A.filter (fun v => deg F v = 4)).card = 2 then 1 else 0) +
       (if (A.filter (fun v => deg F v = 4)).card = 3 then 1 else 0) +
       (if (A.filter (fun v => deg F v = 4)).card = 4 then 1 else 0) = 1) ∧
      (2 * (if (A.filter (fun v => deg F v = 4)).card = 2 then 1 else 0) +
       3 * (if (A.filter (fun v => deg F v = 4)).card = 3 then 1 else 0) +
       4 * (if (A.filter (fun v => deg F v = 4)).card = 4 then 1 else 0) =
        (A.filter (fun v => deg F v = 4)).card) := by
    intro A hA
    have ⟨hge2, hle4, _, _⟩ := h9 A hA
    change 2 ≤ (A.filter (fun v => deg F v = 4)).card at hge2
    change (A.filter (fun v => deg F v = 4)).card ≤ 4 at hle4
    rcases (by omega : (A.filter (fun v => deg F v = 4)).card = 2 ∨
      (A.filter (fun v => deg F v = 4)).card = 3 ∨
      (A.filter (fun v => deg F v = 4)).card = 4) with hk | hk | hk <;> simp [hk]
  have hsum12 : m2 + m3 + m4 = 12 := by
    have hs := Finset.sum_congr rfl fun A hA => (hpt A hA).1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq, h12, mul_one,
      ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite] at hs
    exact hs
  have hsum36 : 2 * m2 + 3 * m3 + 4 * m4 = 36 := by
    have hs := Finset.sum_congr rfl fun A hA => (hpt A hA).2
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      ← Finset.mul_sum, ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite,
      ← card_filter_eq_sum_ite, hdouble] at hs
    exact hs
  omega

/-- At `|V(F)| = 19` and `n_4 = 9`, because `|V_3| = n_3 = 4 ≤ 4`, the Erdős–Lovász blocking
property applied to `S = V_3` forces the existence of an edge `A_0 ∈ F` disjoint from `V_3`
(having `k_2(A_0) = 1, k_3(A_0) = 0, k_4(A_0) = 4`), and the spectrum balance law `m_2 = m_4`
simultaneously forces the existence of a strictly linear edge `L_0 ∈ F` with
`k_2(L_0) = 1, k_3(L_0) = 2, k_4(L_0) = 2` and `(L_0 ∩ B).card = 1` for every `B ∈ F.erase L_0`. -/
theorem card_twelve_five_v19_n4_nine_exists_k4_four_and_linear_k4_two {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12) (hv19 : (F.biUnion id).card = 19)
    (hn4 : ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 9) :
    (∃ A0 ∈ F,
      Disjoint ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 3)) A0 ∧
      (A0.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 ∧
      (A0.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 0 ∧
      (A0.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 4) ∧
    (∃ L0 ∈ F,
      (L0.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 ∧
      (L0.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 2 ∧
      (L0.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 2 ∧
      ∑ v ∈ L0, ((F.filter (v ∈ ·)).card - 1) = 11 ∧
      ∀ B ∈ F.erase L0, (L0 ∩ B).card = 1) := by
  have htb := card_twelve_five_v19_tightened_n4_ge_six hF h12 hv19
  dsimp only at htb
  have hn3 : ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 4 := by omega
  have h9 := (card_twelve_five_v19_extremal_profile_constraints hF h12 hv19).2 hn4
  let V3 := (F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 3)
  obtain ⟨A0, hA0F, hdisjA0⟩ := hF.2.2 V3 (by dsimp only [V3]; omega)
  have hk3_A0 : (A0.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro v hvA0 hd3
    have hvV : v ∈ F.biUnion id := Finset.mem_biUnion.mpr ⟨A0, hA0F, hvA0⟩
    exact Finset.disjoint_left.mp hdisjA0 (Finset.mem_filter.mpr ⟨hvV, hd3⟩) hvA0
  have hA0_bounds := h9 A0 hA0F
  have hA0_loc := card_twelve_five_local_excess_identity hF h12 hA0F
  dsimp only at hA0_loc
  have hk4_A0 : (A0.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 4 := by omega
  have hk2_A0 : (A0.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 := by omega
  have hbal := card_twelve_five_v19_n4_nine_edge_spectrum_balance hF h12 hv19 hn4
  dsimp only at hbal
  have hm4_pos : 0 < (F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 4)).card :=
    Finset.card_pos.mpr ⟨A0, Finset.mem_filter.mpr ⟨hA0F, hk4_A0⟩⟩
  have hm2_pos : 0 < (F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 2)).card := by
    omega
  obtain ⟨L0, hL0_mem⟩ := Finset.card_pos.mp hm2_pos
  have hL0F : L0 ∈ F := (Finset.mem_filter.mp hL0_mem).1
  have hk4_L0 : (L0.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card = 2 :=
    (Finset.mem_filter.mp hL0_mem).2
  have hL0_bounds := h9 L0 hL0F
  have hL0_loc := card_twelve_five_local_excess_identity hF h12 hL0F
  dsimp only at hL0_loc
  have hk3_L0 : (L0.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card = 2 := by omega
  have hk2_L0 : (L0.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1 := by omega
  have hsL0 : ∑ v ∈ L0, ((F.filter (v ∈ ·)).card - 1) = 11 := by omega
  have hlin_L0 : ∀ B ∈ F.erase L0, (L0 ∩ B).card = 1 :=
    fun _ hB => card_twelve_five_linear_edge_inter_eq_one hF h12 hL0F hsL0 hB
  exact ⟨⟨A0, hA0F, hdisjA0, hk2_A0, hk3_A0, hk4_A0⟩,
    ⟨L0, hL0F, hk2_L0, hk3_L0, hk4_L0, hsL0, hlin_L0⟩⟩

#print axioms card_twelve_five_v19_n4_nine_edge_spectrum_balance
#print axioms card_twelve_five_v19_n4_nine_exists_k4_four_and_linear_k4_two

#print axioms erdosLovasz_five_triple_avoid_ge_three
#print axioms card_twelve_five_ordered_inter_excess_eq
#print axioms card_twelve_five_linear_edge_inter_eq_one
#print axioms card_twelve_five_v19_n4_five_triple_avoid_sum
#print axioms card_twelve_five_v19_n4_ne_five
#print axioms card_twelve_five_v19_tightened_n4_ge_six
#print axioms erdosLovasz_five_deg2_dual_star_singleton_fibers

end Erdos21
end
