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

/-- Helper: extract the second incident edge of a degree-2 vertex in `A0`. -/
private lemma exists_second_edge_of_deg2 {F : Finset (Finset ℕ)} {A0 : Finset ℕ} {u0 : ℕ}
    (hA0 : A0 ∈ F) (hu0A : u0 ∈ A0) (hdeg : (F.filter (u0 ∈ ·)).card = 2) :
    ∃ B0 ∈ F.erase A0, u0 ∈ B0 := by
  have hmem : A0 ∈ F.filter (u0 ∈ ·) := Finset.mem_filter.mpr ⟨hA0, hu0A⟩
  have hpos : 0 < ((F.filter (u0 ∈ ·)).erase A0).card := by
    rw [Finset.card_erase_of_mem hmem, hdeg]; omega
  obtain ⟨B0, hB0⟩ := Finset.card_pos.mp hpos
  have hne : B0 ≠ A0 := (Finset.mem_erase.mp hB0).1
  have hf := Finset.mem_filter.mp (Finset.mem_erase.mp hB0).2
  exact ⟨B0, Finset.mem_erase.mpr ⟨hne, hf.1⟩, hf.2⟩

theorem erdosLovasz_five_deg2_edge_deg3_inter_eq_singleton {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) {A0 C : Finset ℕ} {u0 v : ℕ}
    (hA0 : A0 ∈ F) (hu0A : u0 ∈ A0) (hdeg_u0 : (F.filter (u0 ∈ ·)).card = 2)
    (hvA : v ∈ A0) (hdeg_v : (F.filter (v ∈ ·)).card = 3)
    (hC : C ∈ F.erase A0) (hvC : v ∈ C) :
    A0 ∩ C = {v} := by
  obtain ⟨B0, hB0, hu0B⟩ := exists_second_edge_of_deg2 hA0 hu0A hdeg_u0
  have hds := erdosLovasz_five_deg2_dual_star_singleton_fibers hF hA0 hB0 hu0A hu0B hdeg_u0
  dsimp only at hds
  rcases hds with ⟨hdisj_WB0, _, _, hfibW, _⟩
  have hv_ne_u0 : v ≠ u0 := by intro h; subst h; omega
  have hvW : v ∈ A0.erase u0 := Finset.mem_erase.mpr ⟨hv_ne_u0, hvA⟩
  have hv_not_B0 : v ∉ B0 := Finset.disjoint_left.mp hdisj_WB0 hvW
  have hC_ne_B0 : C ≠ B0 := fun h => hv_not_B0 (h ▸ hvC)
  have hC_ne_A0 : C ≠ A0 := (Finset.mem_erase.mp hC).1
  have hCF : C ∈ F := (Finset.mem_erase.mp hC).2
  have hu0_not_C : u0 ∉ C := by
    intro hu0C
    have hB0_ne_A0 : B0 ≠ A0 := (Finset.mem_erase.mp hB0).1
    have hB0F : B0 ∈ F := (Finset.mem_erase.mp hB0).2
    have hsub3 : ({A0, B0, C} : Finset (Finset ℕ)) ⊆ F.filter (u0 ∈ ·) := by
      intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hA0, hu0A⟩
      · exact Finset.mem_filter.mpr ⟨hB0F, hu0B⟩
      · exact Finset.mem_filter.mpr ⟨hCF, hu0C⟩
    have hc3 : ({A0, B0, C} : Finset (Finset ℕ)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair hC_ne_B0.symm]
      simp [hB0_ne_A0.symm, hC_ne_A0.symm]
    have hle := Finset.card_le_card hsub3
    omega
  let F_rest := (F.erase A0).erase B0
  let F_sing := F_rest.filter (fun X => X ∩ A0.erase u0 = {v})
  have hge2 : 2 ≤ F_sing.card := hfibW v hvW
  have hsub_fv : F_sing ⊆ (F.filter (v ∈ ·)).erase A0 := by
    intro X hX
    have hXr : X ∈ F_rest := (Finset.mem_filter.mp hX).1
    have hXeq : X ∩ A0.erase u0 = {v} := (Finset.mem_filter.mp hX).2
    have hX_erA : X ∈ F.erase A0 := (Finset.mem_erase.mp hXr).2
    have hvX : v ∈ X := by
      have hmem : v ∈ X ∩ A0.erase u0 := by rw [hXeq]; simp
      exact (Finset.mem_inter.mp hmem).1
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hX_erA).1,
      Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hX_erA).2, hvX⟩⟩
  have hfv_card : ((F.filter (v ∈ ·)).erase A0).card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA0, hvA⟩), hdeg_v]
  have heq_sing : F_sing = (F.filter (v ∈ ·)).erase A0 :=
    Finset.eq_of_subset_of_card_le hsub_fv (by omega)
  have hC_in : C ∈ F_sing := by
    rw [heq_sing]
    exact Finset.mem_erase.mpr ⟨hC_ne_A0, Finset.mem_filter.mpr ⟨hCF, hvC⟩⟩
  have hCW : C ∩ A0.erase u0 = {v} := (Finset.mem_filter.mp hC_in).2
  have hAC_eq : A0 ∩ C = C ∩ A0.erase u0 := by
    ext z; simp only [Finset.mem_inter, Finset.mem_erase]
    exact ⟨fun ⟨hzA, hzC⟩ => ⟨hzC, fun hzu => hu0_not_C (hzu ▸ hzC), hzA⟩,
      fun ⟨hzC, _, hzA⟩ => ⟨hzA, hzC⟩⟩
  rw [hAC_eq, hCW]

theorem erdosLovasz_five_deg2_edge_deg4_cooccur_le_two {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F)
    (hall_d2 : ∀ E ∈ F, ∃ u ∈ E, (F.filter (u ∈ ·)).card = 2)
    {x y : ℕ} (hne : x ≠ y)
    (hx4 : (F.filter (x ∈ ·)).card = 4) (hy4 : (F.filter (y ∈ ·)).card = 4) :
    (F.filter (fun E => x ∈ E ∧ y ∈ E)).card ≤ 2 := by
  by_contra hlt
  let S := F.filter (fun E => x ∈ E ∧ y ∈ E)
  have hS3 : 3 ≤ S.card := by dsimp only [S]; omega
  obtain ⟨E1, hE1S⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hS_er1 : 2 ≤ (S.erase E1).card := by rw [Finset.card_erase_of_mem hE1S]; omega
  obtain ⟨E2, hE2S⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase E1).card)
  have hS_er2 : 1 ≤ ((S.erase E1).erase E2).card := by rw [Finset.card_erase_of_mem hE2S]; omega
  obtain ⟨E3, hE3S⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase E1).erase E2).card)
  have hE1F : E1 ∈ F := (Finset.mem_filter.mp hE1S).1
  have hxE1 : x ∈ E1 := (Finset.mem_filter.mp hE1S).2.1
  have hyE1 : y ∈ E1 := (Finset.mem_filter.mp hE1S).2.2
  have hE2_ne_E1 : E2 ≠ E1 := (Finset.mem_erase.mp hE2S).1
  have hE2_in_S : E2 ∈ S := (Finset.mem_erase.mp hE2S).2
  have hE3_ne_E2 : E3 ≠ E2 := (Finset.mem_erase.mp hE3S).1
  have hE3_er1 : E3 ∈ S.erase E1 := (Finset.mem_erase.mp hE3S).2
  have hE3_ne_E1 : E3 ≠ E1 := (Finset.mem_erase.mp hE3_er1).1
  have hE3_in_S : E3 ∈ S := (Finset.mem_erase.mp hE3_er1).2
  obtain ⟨u1, hu1E1, hdeg_u1⟩ := hall_d2 E1 hE1F
  obtain ⟨B1, hB1, hu1B1⟩ := exists_second_edge_of_deg2 hE1F hu1E1 hdeg_u1
  have hds := erdosLovasz_five_deg2_dual_star_singleton_fibers hF hE1F hB1 hu1E1 hu1B1 hdeg_u1
  dsimp only at hds
  rcases hds with ⟨hdisj_WB1, _, _, hfibW, _⟩
  have hx_ne_u1 : x ≠ u1 := by intro h; subst h; omega
  have hy_ne_u1 : y ≠ u1 := by intro h; subst h; omega
  have hxW1 : x ∈ E1.erase u1 := Finset.mem_erase.mpr ⟨hx_ne_u1, hxE1⟩
  have hyW1 : y ∈ E1.erase u1 := Finset.mem_erase.mpr ⟨hy_ne_u1, hyE1⟩
  let F_rest := (F.erase E1).erase B1
  let F_sing := F_rest.filter (fun C => C ∩ E1.erase u1 = {x})
  have hge2 : 2 ≤ F_sing.card := hfibW x hxW1
  have hE2_not_sing : E2 ∉ F_sing := by
    intro hm
    have heq := (Finset.mem_filter.mp hm).2
    have hy_in : y ∈ E2 ∩ E1.erase u1 :=
      Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hE2_in_S).2.2, hyW1⟩
    rw [heq] at hy_in
    exact hne (Finset.mem_singleton.mp hy_in).symm
  have hE3_not_sing : E3 ∉ F_sing := by
    intro hm
    have heq := (Finset.mem_filter.mp hm).2
    have hy_in : y ∈ E3 ∩ E1.erase u1 :=
      Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hE3_in_S).2.2, hyW1⟩
    rw [heq] at hy_in
    exact hne (Finset.mem_singleton.mp hy_in).symm
  have hdisj_pair : Disjoint F_sing ({E2, E3} : Finset (Finset ℕ)) := by
    rw [Finset.disjoint_left]
    intro C hC hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl
    · exact hE2_not_sing hC
    · exact hE3_not_sing hC
  have hsub_fx : F_sing ∪ ({E2, E3} : Finset (Finset ℕ)) ⊆ (F.filter (x ∈ ·)).erase E1 := by
    intro C hC
    rcases Finset.mem_union.mp hC with hCs | hCp
    · have hCr : C ∈ F_rest := (Finset.mem_filter.mp hCs).1
      have hCeq : C ∩ E1.erase u1 = {x} := (Finset.mem_filter.mp hCs).2
      have hCer : C ∈ F.erase E1 := (Finset.mem_erase.mp hCr).2
      have hxC : x ∈ C := by
        have hm : x ∈ C ∩ E1.erase u1 := by rw [hCeq]; simp
        exact (Finset.mem_inter.mp hm).1
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hCer).1,
        Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp hCer).2, hxC⟩⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hCp
      rcases hCp with rfl | rfl
      · exact Finset.mem_erase.mpr ⟨hE2_ne_E1,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hE2_in_S).1, (Finset.mem_filter.mp hE2_in_S).2.1⟩⟩
      · exact Finset.mem_erase.mpr ⟨hE3_ne_E1,
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hE3_in_S).1, (Finset.mem_filter.mp hE3_in_S).2.1⟩⟩
  have hfx_card : ((F.filter (x ∈ ·)).erase E1).card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hE1F, hxE1⟩), hx4]
  have hunion_card : (F_sing ∪ ({E2, E3} : Finset (Finset ℕ))).card = F_sing.card + 2 := by
    rw [Finset.card_union_of_disjoint hdisj_pair, Finset.card_pair hE3_ne_E2.symm]
  have hle := Finset.card_le_card hsub_fx
  omega

private lemma card_mul_pred_eq_sum_ite {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card * ((s.filter p).card - 1) =
      ∑ a ∈ s, ∑ b ∈ s.erase a, if p a ∧ p b then 1 else 0 := by
  have h1 : ∀ a ∈ s,
      (∑ b ∈ s.erase a, if p a ∧ p b then 1 else 0) =
        if p a then (s.filter p).card - 1 else 0 := by
    intro a ha
    by_cases hpa : p a
    · rw [if_pos hpa]
      have hs : ∀ b ∈ s.erase a, (if p a ∧ p b then 1 else 0) = if p b then 1 else 0 :=
        fun _ _ => by simp [hpa]
      rw [Finset.sum_congr rfl hs, ← card_filter_eq_sum_ite]
      have hfeq : (s.erase a).filter p = (s.filter p).erase a := by
        ext b; simp only [Finset.mem_filter, Finset.mem_erase]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
      rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨ha, hpa⟩)]
    · rw [if_neg hpa]; simp [hpa]
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter, sum_const_nat_eq]

private lemma double_count_quadruples (S : Finset ℕ) (G : Finset (Finset ℕ)) :
    (∑ x ∈ S, ∑ y ∈ S.erase x,
        (G.filter (fun A => x ∈ A ∧ y ∈ A)).card *
          ((G.filter (fun A => x ∈ A ∧ y ∈ A)).card - 1)) =
      ∑ A ∈ G, ∑ B ∈ G.erase A,
        (S.filter (fun x => x ∈ A ∧ x ∈ B)).card *
          ((S.filter (fun x => x ∈ A ∧ x ∈ B)).card - 1) := by
  have hL : ∀ x ∈ S, ∀ y ∈ S.erase x,
      (G.filter (fun A => x ∈ A ∧ y ∈ A)).card *
          ((G.filter (fun A => x ∈ A ∧ y ∈ A)).card - 1) =
        ∑ A ∈ G, ∑ B ∈ G.erase A, if (x ∈ A ∧ y ∈ A) ∧ (x ∈ B ∧ y ∈ B) then 1 else 0 :=
    fun x _ y _ => card_mul_pred_eq_sum_ite G (fun A => x ∈ A ∧ y ∈ A)
  have hR : ∀ A ∈ G, ∀ B ∈ G.erase A,
      (S.filter (fun x => x ∈ A ∧ x ∈ B)).card *
          ((S.filter (fun x => x ∈ A ∧ x ∈ B)).card - 1) =
        ∑ x ∈ S, ∑ y ∈ S.erase x, if (x ∈ A ∧ x ∈ B) ∧ (y ∈ A ∧ y ∈ B) then 1 else 0 :=
    fun A _ B _ => card_mul_pred_eq_sum_ite S (fun x => x ∈ A ∧ x ∈ B)
  have hL2 : ∀ x ∈ S,
      (∑ y ∈ S.erase x,
          (G.filter (fun A => x ∈ A ∧ y ∈ A)).card *
            ((G.filter (fun A => x ∈ A ∧ y ∈ A)).card - 1)) =
        ∑ A ∈ G, ∑ B ∈ G.erase A, ∑ y ∈ S.erase x,
          if (x ∈ A ∧ y ∈ A) ∧ (x ∈ B ∧ y ∈ B) then 1 else 0 := by
    intro x hx
    rw [Finset.sum_congr rfl (hL x hx), Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hL2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A hA => ?_
  rw [Finset.sum_comm, Finset.sum_congr rfl (hR A hA)]
  refine Finset.sum_congr rfl fun B _ => ?_
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxA : x ∈ A <;> by_cases hyA : y ∈ A <;> by_cases hxB : x ∈ B <;> by_cases hyB : y ∈ B <;>
    simp [hxA, hyA, hxB, hyB]

private lemma sum_cooccur_eq_sum_card_mul_pred (S : Finset ℕ) (G : Finset (Finset ℕ)) :
    (∑ x ∈ S, ∑ y ∈ S.erase x, (G.filter (fun A => x ∈ A ∧ y ∈ A)).card) =
      ∑ A ∈ G, (S.filter (· ∈ A)).card * ((S.filter (· ∈ A)).card - 1) := by
  have h1 : ∀ x ∈ S, ∀ y ∈ S.erase x,
      (G.filter (fun A => x ∈ A ∧ y ∈ A)).card = ∑ A ∈ G, if x ∈ A ∧ y ∈ A then 1 else 0 :=
    fun x _ y _ => card_filter_eq_sum_ite G (fun A => x ∈ A ∧ y ∈ A)
  have h2 : ∀ x ∈ S,
      (∑ y ∈ S.erase x, (G.filter (fun A => x ∈ A ∧ y ∈ A)).card) =
        ∑ A ∈ G, ∑ y ∈ S.erase x, if x ∈ A ∧ y ∈ A then 1 else 0 := by
    intro x hx; rw [Finset.sum_congr rfl (h1 x hx), Finset.sum_comm]
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ => (card_mul_pred_eq_sum_ite S (· ∈ A)).symm

private lemma sum_inter_card_eq_sum_deg_mul_pred (S : Finset ℕ) (G : Finset (Finset ℕ)) :
    (∑ A ∈ G, ∑ B ∈ G.erase A, (S.filter (fun x => x ∈ A ∧ x ∈ B)).card) =
      ∑ x ∈ S, (G.filter (x ∈ ·)).card * ((G.filter (x ∈ ·)).card - 1) := by
  have h1 : ∀ A ∈ G, ∀ B ∈ G.erase A,
      (S.filter (fun x => x ∈ A ∧ x ∈ B)).card = ∑ x ∈ S, if x ∈ A ∧ x ∈ B then 1 else 0 :=
    fun A _ B _ => card_filter_eq_sum_ite S (fun x => x ∈ A ∧ x ∈ B)
  have h2 : ∀ A ∈ G,
      (∑ B ∈ G.erase A, (S.filter (fun x => x ∈ A ∧ x ∈ B)).card) =
        ∑ x ∈ S, ∑ B ∈ G.erase A, if x ∈ A ∧ x ∈ B then 1 else 0 := by
    intro A hA; rw [Finset.sum_congr rfl (h1 A hA), Finset.sum_comm]
  rw [Finset.sum_congr rfl h2, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => (card_mul_pred_eq_sum_ite G (x ∈ ·)).symm



private lemma two_mul_add_excess_le_mul_pred (m : ℕ) :
    2 * m + (if 3 ≤ m then 2 else 0) ≤ m * (m - 1) + 2 * (if m = 0 then 0 else 1) := by
  rcases m with _ | _ | _ | k
  · simp
  · simp
  · simp
  · have h0 : k + 1 + 1 + 1 ≠ 0 := by omega
    have h3 : 3 ≤ k + 1 + 1 + 1 := by omega
    rw [if_pos h3, if_neg h0]
    have heq : k + 1 + 1 + 1 = k + 3 := rfl
    have hs3 : k + 3 - 1 = k + 2 := rfl; rw [heq, hs3]
    calc 2 * (k + 3) + 2 = (k + 3) * 2 + 2 := by omega
      _ ≤ (k + 3) * (k + 2) + 2 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left (k + 3) (by omega)) 2

private lemma four_mul_add_gap_le_mul_pred_add_six (d : ℕ) :
    4 * d + (if d ≠ 2 ∧ d ≠ 3 then 2 else 0) ≤ d * (d - 1) + 6 := by
  rcases d with _ | _ | _ | _ | _ | k
  · simp
  · simp
  · simp
  · simp
  · simp
  · have hne : k + 1 + 1 + 1 + 1 + 1 ≠ 2 ∧ k + 1 + 1 + 1 + 1 + 1 ≠ 3 := ⟨by omega, by omega⟩
    rw [if_pos hne]
    have hs5 : k + 1 + 1 + 1 + 1 + 1 - 1 = k + 4 := rfl
    have heq5 : k + 1 + 1 + 1 + 1 + 1 = k + 5 := rfl
    rw [hs5, heq5]
    have hm : (k + 5) * 4 ≤ (k + 5) * (k + 4) := Nat.mul_le_mul_left (k + 5) (by omega)
    omega

private lemma two_mul_add_zero_pen_le_of_le_two {m : ℕ} (hm : m ≤ 2) :
    2 * m + (if m = 0 then 2 else 0) ≤ m * (m - 1) + 2 := by
  rcases m with _ | _ | _ | k <;> simp at hm ⊢

private noncomputable def edgesK4Two (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.filter (fun A => (edgeDeg4 F A).card = 2)

private noncomputable def edgesK4Four (F : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  F.filter (fun A => (edgeDeg4 F A).card = 4)

private noncomputable def interDeg4 (F : Finset (Finset ℕ)) (A B : Finset ℕ) : ℕ :=
  ((deg4Set F).filter (fun x => x ∈ A ∧ x ∈ B)).card

private noncomputable def degInF4 (F : Finset (Finset ℕ)) (x : ℕ) : ℕ :=
  ((edgesK4Four F).filter (x ∈ ·)).card

private noncomputable def x2Set (F : Finset (Finset ℕ)) : Finset ℕ :=
  (deg4Set F).filter (fun x => degInF4 F x = 2)

private lemma card_twelve_five_v19_n4_nine_forced_six_six {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv19 : (F.biUnion id).card = 19) (hn4 : (deg4Set F).card = 9) :
    (edgesK4Two F).card = 6 ∧ (edgesK4Four F).card = 6 ∧
      (∀ A ∈ F, (edgeDeg4 F A).card = 2 ∨ (edgeDeg4 F A).card = 4) ∧
      (∀ A ∈ F, ∀ B ∈ F.erase A, interDeg4 F A B ≤ 2) ∧
      (∑ A ∈ F, ∑ B ∈ F.erase A, interDeg4 F A B * (interDeg4 F A B - 1)) = 24 := by
  let F2 := F.filter (fun A => (edgeDeg4 F A).card = 2)
  let F4 := F.filter (fun A => (edgeDeg4 F A).card = 4)
  let V := F.biUnion id
  let V2 := V.filter (fun v => deg F v = 2)
  let V3 := V.filter (fun v => deg F v = 3)
  have hvc := card_twelve_five_vertex_count_eq hF h12
  have hd2_part := (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).1
  have hext := (card_twelve_five_v19_extremal_profile_constraints hF h12 hv19).2
  dsimp only at hvc hd2_part hext
  have hvc1 : V.card = V2.card + V3.card + (deg4Set F).card := hvc.1
  have hvc2 : 2 * V2.card + 3 * V3.card + 4 * (deg4Set F).card = 60 := hvc.2.1
  rw [hv19, hn4] at hvc1; rw [hn4] at hvc2
  have hV2_card : V2.card = 6 := by omega
  have hV3_card : V3.card = 4 := by omega
  have hall_k2 : ∀ A ∈ F, (A.filter (fun v => deg F v = 2)).card = 1 := by
    let deg2Edges := F.filter (fun A => (A.filter (fun v => deg F v = 2)).card = 1)
    have hd2_12 : deg2Edges.card = 12 := by
      change (F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1)).card = 12
      rw [hd2_part]; change 2 * V2.card = 12; omega
    have heq : deg2Edges = F := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ F) (by omega)
    intro A hA
    have hm : A ∈ deg2Edges := by rw [heq]; exact hA
    exact (Finset.mem_filter.mp hm).2
  have hall_d2 : ∀ E ∈ F, ∃ u ∈ E, (F.filter (u ∈ ·)).card = 2 := by
    intro E hE
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hall_k2 E hE]; omega)
    exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  have hall_k4 : ∀ A ∈ F,
      2 ≤ (edgeDeg4 F A).card ∧ (edgeDeg4 F A).card ≤ 4 ∧
        (A.filter (fun v => deg F v = 3)).card ≤ 2 ∧
        (A.filter (fun v => deg F v = 3)).card + (edgeDeg4 F A).card = 4 := by
    intro A hA
    exact hext hn4 A hA
  let c (x y : ℕ) := (F.filter (fun A => x ∈ A ∧ y ∈ A)).card
  let m (A B : Finset ℕ) := ((deg4Set F).filter (fun x => x ∈ A ∧ x ∈ B)).card
  have hQ_eq : (∑ x ∈ deg4Set F, ∑ y ∈ (deg4Set F).erase x, c x y * (c x y - 1)) =
      ∑ A ∈ F, ∑ B ∈ F.erase A, m A B * (m A B - 1) :=
    double_count_quadruples (deg4Set F) F
  have hc_bounds : ∀ x ∈ deg4Set F, ∀ y ∈ (deg4Set F).erase x, 1 ≤ c x y ∧ c x y ≤ 2 := by
    intro x hx y hy
    have hy_ne_x : y ≠ x := (Finset.mem_erase.mp hy).1
    have hyV4 : y ∈ deg4Set F := (Finset.mem_erase.mp hy).2
    have hx4 : deg F x = 4 := (Finset.mem_filter.mp hx).2
    have hy4 : deg F y = 4 := (Finset.mem_filter.mp hyV4).2
    obtain ⟨A, hAF, hxA, hyA⟩ := deg_four_pair_cooccur hF h12 hx4 hy4
    have hge1 : 1 ≤ c x y := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hxA, hyA⟩⟩
    have hle2 : c x y ≤ 2 :=
      erdosLovasz_five_deg2_edge_deg4_cooccur_le_two hF hall_d2 hy_ne_x.symm hx4 hy4
    exact ⟨hge1, hle2⟩
  have hsum_k4 : ∑ A ∈ F, (edgeDeg4 F A).card = 36 := by
    rw [sum_edgeDeg4_card_eq, hn4]
  have hF4_eq_F2 : F4.card = F2.card := by
    have hpt : ∀ A ∈ F,
        3 + (if (edgeDeg4 F A).card = 4 then 1 else 0) =
          (edgeDeg4 F A).card + (if (edgeDeg4 F A).card = 2 then 1 else 0) := by
      intro A hA; have hb := hall_k4 A hA; split_ifs <;> omega
    have hs := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq, h12, hsum_k4,
      ← card_filter_eq_sum_ite, ← card_filter_eq_sum_ite] at hs
    dsimp only [F2, F4]
    omega
  have hF2_le6 : F2.card ≤ 6 := by
    have hdisj : Disjoint F2 F4 := Finset.disjoint_filter.mpr fun _ _ h2 h4 => by omega
    have hsub : F2 ∪ F4 ⊆ F :=
      Finset.union_subset (Finset.filter_subset _ F) (Finset.filter_subset _ F)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, h12] at hle
    omega
  have hsum_c : (∑ x ∈ deg4Set F, ∑ y ∈ (deg4Set F).erase x, c x y) = 72 + 2 * F2.card := by
    rw [sum_cooccur_eq_sum_card_mul_pred (deg4Set F) F]
    have hrew : ∀ A ∈ F,
        ((deg4Set F).filter (· ∈ A)).card * (((deg4Set F).filter (· ∈ A)).card - 1) =
          (edgeDeg4 F A).card * ((edgeDeg4 F A).card - 1) := by
      intro A hA; rw [deg4Set_filter_mem_eq hA]
    rw [Finset.sum_congr rfl hrew]
    have hpt : ∀ A ∈ F,
        (edgeDeg4 F A).card * ((edgeDeg4 F A).card - 1) + 12 =
          6 * (edgeDeg4 F A).card + 2 * (if (edgeDeg4 F A).card = 2 then 1 else 0) := by
      intro A hA
      have hb := hall_k4 A hA
      rcases (by omega : (edgeDeg4 F A).card = 2 ∨ (edgeDeg4 F A).card = 3 ∨ (edgeDeg4 F A).card = 4)
        with hk | hk | hk <;> rw [hk] <;> simp
    have hs := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, sum_const_nat_eq, h12, Finset.sum_add_distrib,
      ← Finset.mul_sum, hsum_k4, ← Finset.mul_sum, ← card_filter_eq_sum_ite] at hs
    dsimp only [F2]
    omega
  have hQV : (∑ x ∈ deg4Set F, ∑ y ∈ (deg4Set F).erase x, c x y * (c x y - 1)) = 4 * F2.card := by
    have hpt : ∀ x ∈ deg4Set F, ∀ y ∈ (deg4Set F).erase x,
        c x y * (c x y - 1) + 2 = 2 * c x y := by
      intro x hx y hy
      have hb := hc_bounds x hx y hy
      rcases (by omega : c x y = 1 ∨ c x y = 2) with hc | hc <;> rw [hc]
    have h1 : ∀ x ∈ deg4Set F,
        (∑ y ∈ (deg4Set F).erase x, c x y * (c x y - 1)) + 16 =
          2 * ∑ y ∈ (deg4Set F).erase x, c x y := by
      intro x hx
      have hs := Finset.sum_congr rfl (hpt x hx)
      rw [Finset.sum_add_distrib, sum_const_nat_eq, Finset.card_erase_of_mem hx, hn4,
        ← Finset.mul_sum] at hs
      omega
    have htot := Finset.sum_congr rfl h1
    rw [Finset.sum_add_distrib, sum_const_nat_eq, hn4, ← Finset.mul_sum, hsum_c] at htot
    omega
  have hsum_m : (∑ A ∈ F, ∑ B ∈ F.erase A, m A B) = 108 := by
    rw [sum_inter_card_eq_sum_deg_mul_pred (deg4Set F) F]
    have hv : ∀ x ∈ deg4Set F, (F.filter (x ∈ ·)).card * ((F.filter (x ∈ ·)).card - 1) = 12 := by
      intro x hx; have hd : deg F x = 4 := (Finset.mem_filter.mp hx).2; change deg F x * (deg F x - 1) = 12; rw [hd]
    rw [Finset.sum_congr rfl hv, sum_const_nat_eq, hn4]
  let V23 := V.filter (fun w => deg F w = 2 ∨ deg F w = 3)
  have hsum_v23 : (∑ A ∈ F, ∑ B ∈ F.erase A, (V23.filter (fun w => w ∈ A ∧ w ∈ B)).card) = 36 := by
    rw [sum_inter_card_eq_sum_deg_mul_pred V23 F]
    have hsplit : V23 = V2 ∪ V3 := by
      ext w; simp only [V23, V2, V3, Finset.mem_filter, Finset.mem_union]
      exact ⟨fun ⟨hw, h⟩ => h.elim (fun h2 => Or.inl ⟨hw, h2⟩) (fun h3 => Or.inr ⟨hw, h3⟩),
        fun h => h.elim (fun ⟨hw, h2⟩ => ⟨hw, Or.inl h2⟩) (fun ⟨hw, h3⟩ => ⟨hw, Or.inr h3⟩)⟩
    have hdisj23 : Disjoint V2 V3 := Finset.disjoint_filter.mpr fun _ _ h2 h3 => by omega
    rw [hsplit, Finset.sum_union hdisj23]
    have hs2 : ∑ w ∈ V2, (F.filter (w ∈ ·)).card * ((F.filter (w ∈ ·)).card - 1) = 12 := by
      have hw : ∀ w ∈ V2, (F.filter (w ∈ ·)).card * ((F.filter (w ∈ ·)).card - 1) = 2 := by
        intro w hw; have hd := (Finset.mem_filter.mp hw).2; change deg F w * (deg F w - 1) = 2; rw [hd]
      rw [Finset.sum_congr rfl hw, sum_const_nat_eq, hV2_card]
    have hs3 : ∑ w ∈ V3, (F.filter (w ∈ ·)).card * ((F.filter (w ∈ ·)).card - 1) = 24 := by
      have hw : ∀ w ∈ V3, (F.filter (w ∈ ·)).card * ((F.filter (w ∈ ·)).card - 1) = 6 := by
        intro w hw; have hd := (Finset.mem_filter.mp hw).2; change deg F w * (deg F w - 1) = 6; rw [hd]
      rw [Finset.sum_congr rfl hw, sum_const_nat_eq, hV3_card]
    omega
  have hpos_m_le96 : (∑ A ∈ F, ∑ B ∈ F.erase A, if m A B = 0 then 0 else 1) ≤ 96 := by
    have hpt_AB : ∀ A ∈ F, ∀ B ∈ F.erase A,
        (V23.filter (fun w => w ∈ A ∧ w ∈ B)).card + (if m A B = 0 then 0 else 1) ≤ 1 := by
      intro A hA B hB
      by_cases hc0 : (V23.filter (fun w => w ∈ A ∧ w ∈ B)).card = 0
      · rw [hc0]; split_ifs <;> omega
      · obtain ⟨w, hw⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hc0)
        have hw23 := (Finset.mem_filter.mp hw).1
        have hwA := (Finset.mem_filter.mp hw).2.1
        have hwB := (Finset.mem_filter.mp hw).2.2
        have hAB_eq : A ∩ B = {w} := by
          rcases (Finset.mem_filter.mp hw23).2 with hd2 | hd3
          · have hds := erdosLovasz_five_deg2_dual_star_singleton_fibers hF hA hB hwA hwB hd2
            dsimp only at hds
            ext z; simp only [Finset.mem_inter, Finset.mem_singleton]
            refine ⟨fun ⟨hzA, hzB⟩ => ?_, fun hzw => hzw ▸ ⟨hwA, hwB⟩⟩
            by_contra hne
            exact Finset.disjoint_left.mp hds.1 (Finset.mem_erase.mpr ⟨hne, hzA⟩) hzB
          · obtain ⟨u0, hu0A, hdeg_u0⟩ := hall_d2 A hA
            exact erdosLovasz_five_deg2_edge_deg3_inter_eq_singleton hF hA hu0A hdeg_u0 hwA hd3 hB hwB
        have hle1 : (V23.filter (fun z => z ∈ A ∧ z ∈ B)).card ≤ 1 := by
          have hsub1 : V23.filter (fun z => z ∈ A ∧ z ∈ B) ⊆ {w} := by
            intro z hz
            have hzAB : z ∈ A ∩ B := Finset.mem_inter.mpr (Finset.mem_filter.mp hz).2
            rwa [hAB_eq] at hzAB
          exact (Finset.card_le_card hsub1).trans (by simp)
        have hm0 : m A B = 0 := by
          refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => ?_)
          have hx4 : deg F x = 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          have hxAB : x ∈ A ∩ B := Finset.mem_inter.mpr (Finset.mem_filter.mp hx).2
          rw [hAB_eq] at hxAB
          have hxw : x = w := Finset.mem_singleton.mp hxAB
          subst hxw
          rcases (Finset.mem_filter.mp hw23).2 with hd2 | hd3 <;> omega
        rw [if_pos hm0]; omega
    have h1 : ∀ A ∈ F,
        (∑ B ∈ F.erase A, (V23.filter (fun w => w ∈ A ∧ w ∈ B)).card) +
          (∑ B ∈ F.erase A, if m A B = 0 then 0 else 1) ≤ 11 := by
      intro A hA
      have hs := Finset.sum_le_sum (hpt_AB A hA)
      rw [Finset.sum_add_distrib, sum_const_nat_eq, Finset.card_erase_of_mem hA, h12, mul_one] at hs
      exact hs
    have htot := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, hsum_v23, sum_const_nat_eq, h12] at htot
    omega
  have hQE_lb : 24 + (∑ A ∈ F, ∑ B ∈ F.erase A, if 3 ≤ m A B then 2 else 0) ≤ 4 * F2.card := by
    have h1 : ∀ A ∈ F,
        2 * (∑ B ∈ F.erase A, m A B) + (∑ B ∈ F.erase A, if 3 ≤ m A B then 2 else 0) ≤
          (∑ B ∈ F.erase A, m A B * (m A B - 1)) +
            2 * (∑ B ∈ F.erase A, if m A B = 0 then 0 else 1) := by
      intro A _
      have hs := Finset.sum_le_sum (s := F.erase A) (fun B _ => two_mul_add_excess_le_mul_pred (m A B))
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hs
      exact hs
    have htot := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hsum_m, ← hQ_eq, hQV] at htot
    omega
  have hF2_eq6 : F2.card = 6 := by omega
  have hF4_eq6 : F4.card = 6 := by omega
  have hsum_ex0 : (∑ A ∈ F, ∑ B ∈ F.erase A, if 3 ≤ m A B then 2 else 0) = 0 := by omega
  have hm_le2 : ∀ A ∈ F, ∀ B ∈ F.erase A, m A B ≤ 2 := by
    intro A hA B hB
    have hA0 : (∑ B' ∈ F.erase A, if 3 ≤ m A B' then 2 else 0) = 0 :=
      (Finset.sum_eq_zero_iff.mp hsum_ex0) A hA
    have hB0 : (if 3 ≤ m A B then 2 else 0) = 0 :=
      (Finset.sum_eq_zero_iff.mp hA0) B hB
    by_contra hgt; rw [if_pos (by omega)] at hB0; omega
  have hF_part : ∀ A ∈ F, (edgeDeg4 F A).card = 2 ∨ (edgeDeg4 F A).card = 4 := by
    have hdisj : Disjoint F2 F4 := Finset.disjoint_filter.mpr fun _ _ h2 h4 => by omega
    have hsub : F2 ∪ F4 ⊆ F :=
      Finset.union_subset (Finset.filter_subset _ F) (Finset.filter_subset _ F)
    have heq : F2 ∪ F4 = F := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_union_of_disjoint hdisj, hF2_eq6, hF4_eq6, h12])
    intro A hA; rw [← heq] at hA
    rcases Finset.mem_union.mp hA with h2 | h4
    · exact Or.inl (Finset.mem_filter.mp h2).2
    · exact Or.inr (Finset.mem_filter.mp h4).2
  have hQE_24 : (∑ A ∈ F, ∑ B ∈ F.erase A, m A B * (m A B - 1)) = 24 := by
    rw [← hQ_eq, hQV, hF2_eq6]
  exact ⟨hF2_eq6, hF4_eq6, hF_part, hm_le2, hQE_24⟩


private lemma f2_unique_v4_neighbor {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F)
    (hall_d2 : ∀ E ∈ F, ∃ u ∈ E, (F.filter (u ∈ ·)).card = 2)
    (hV3_card : ((F.biUnion id).filter (fun v => deg F v = 3)).card = 4)
    {B B1 B2 : Finset ℕ}
    (hBF : B ∈ F) (hB1F : B1 ∈ F.erase B) (hB2F : B2 ∈ F.erase B)
    (hk3B : (B.filter (fun v => deg F v = 3)).card = 2)
    (hk3B1 : (B1.filter (fun v => deg F v = 3)).card = 2)
    (hk3B2 : (B2.filter (fun v => deg F v = 3)).card = 2)
    (hm1 : 1 ≤ ((deg4Set F).filter (fun x => x ∈ B ∧ x ∈ B1)).card)
    (hm2 : 1 ≤ ((deg4Set F).filter (fun x => x ∈ B ∧ x ∈ B2)).card) :
    B1 = B2 := by
  let V3 := (F.biUnion id).filter (fun v => deg F v = 3)
  let T3 (E : Finset ℕ) := E.filter (fun v => deg F v = 3)
  have hT3_sub : ∀ E ∈ F, T3 E ⊆ V3 := by
    intro E hE v hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨E, hE, (Finset.mem_filter.mp hv).1⟩,
      (Finset.mem_filter.mp hv).2⟩
  have hdisj_T3 : ∀ E ∈ F.erase B,
      1 ≤ ((deg4Set F).filter (fun x => x ∈ B ∧ x ∈ E)).card → Disjoint (T3 B) (T3 E) := by
    intro E hE hm
    rw [Finset.disjoint_left]
    intro v hvB hvE
    obtain ⟨u0, hu0B, hdeg_u0⟩ := hall_d2 B hBF
    have hBE_eq : B ∩ E = {v} :=
      erdosLovasz_five_deg2_edge_deg3_inter_eq_singleton hF hBF hu0B hdeg_u0
        (Finset.mem_filter.mp hvB).1 (Finset.mem_filter.mp hvB).2 hE (Finset.mem_filter.mp hvE).1
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < ((deg4Set F).filter (fun x => x ∈ B ∧ x ∈ E)).card)
    have hx4 : deg F x = 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
    have hxBE : x ∈ B ∩ E := Finset.mem_inter.mpr (Finset.mem_filter.mp hx).2
    rw [hBE_eq] at hxBE
    have hxv : x = v := Finset.mem_singleton.mp hxBE
    subst hxv
    have hv3 : deg F x = 3 := (Finset.mem_filter.mp hvB).2
    omega
  have hd1 := hdisj_T3 B1 hB1F hm1
  have hd2 := hdisj_T3 B2 hB2F hm2
  have hB1_in_F : B1 ∈ F := (Finset.mem_erase.mp hB1F).2
  have hB2_in_F : B2 ∈ F := (Finset.mem_erase.mp hB2F).2
  have hsdiff_card : (V3 \ T3 B).card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (hT3_sub B hBF), hV3_card, hk3B]
  have hsub1 : T3 B1 ⊆ V3 \ T3 B := fun v hv =>
    Finset.mem_sdiff.mpr ⟨hT3_sub B1 hB1_in_F hv, Finset.disjoint_right.mp hd1 hv⟩
  have hsub2 : T3 B2 ⊆ V3 \ T3 B := fun v hv =>
    Finset.mem_sdiff.mpr ⟨hT3_sub B2 hB2_in_F hv, Finset.disjoint_right.mp hd2 hv⟩
  have heq1 : T3 B1 = V3 \ T3 B := Finset.eq_of_subset_of_card_le hsub1 (by dsimp only [T3] at hsdiff_card ⊢; omega)
  have heq2 : T3 B2 = V3 \ T3 B := Finset.eq_of_subset_of_card_le hsub2 (by dsimp only [T3] at hsdiff_card ⊢; omega)
  have heq12 : T3 B1 = T3 B2 := heq1.trans heq2.symm
  by_contra hne
  obtain ⟨v1, hv1⟩ := Finset.card_pos.mp (by dsimp only [T3] at hsdiff_card ⊢; omega : 0 < (T3 B1).card)
  have hpos2 : 0 < ((T3 B1).erase v1).card := by
    rw [Finset.card_erase_of_mem hv1]; dsimp only [T3]; omega
  obtain ⟨v2, hv2⟩ := Finset.card_pos.mp hpos2
  have hv2_ne : v2 ≠ v1 := (Finset.mem_erase.mp hv2).1
  have hv2_T1 : v2 ∈ T3 B1 := (Finset.mem_erase.mp hv2).2
  have hv1_T2 : v1 ∈ T3 B2 := heq12 ▸ hv1
  have hv2_T2 : v2 ∈ T3 B2 := heq12 ▸ hv2_T1
  obtain ⟨u1, hu1B1, hdeg_u1⟩ := hall_d2 B1 hB1_in_F
  have hB2_er : B2 ∈ F.erase B1 := Finset.mem_erase.mpr ⟨Ne.symm hne, hB2_in_F⟩
  have hinter_eq : B1 ∩ B2 = {v1} :=
    erdosLovasz_five_deg2_edge_deg3_inter_eq_singleton hF hB1_in_F hu1B1 hdeg_u1
      (Finset.mem_filter.mp hv1).1 (Finset.mem_filter.mp hv1).2 hB2_er (Finset.mem_filter.mp hv1_T2).1
  have hv2_in : v2 ∈ B1 ∩ B2 :=
    Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hv2_T1).1, (Finset.mem_filter.mp hv2_T2).1⟩
  rw [hinter_eq] at hv2_in
  exact hv2_ne (Finset.mem_singleton.mp hv2_in)

private lemma card_twelve_five_v19_n4_nine_f4_degrees {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv19 : (F.biUnion id).card = 19) (hn4 : (deg4Set F).card = 9) :
    edgesK4Two F ∪ edgesK4Four F = F ∧ Disjoint (edgesK4Two F) (edgesK4Four F) ∧
      (∀ B ∈ edgesK4Two F, ∀ A ∈ F.erase B, interDeg4 F B A ≤ 1) ∧
      (∀ A ∈ edgesK4Four F, ∀ B ∈ (edgesK4Four F).erase A, 1 ≤ interDeg4 F A B) ∧
      (x2Set F).card = 3 ∧
      ((F.biUnion id).filter (fun v => deg F v = 3)).card = 4 ∧
      (∀ E ∈ F, ∃ u ∈ E, (F.filter (u ∈ ·)).card = 2) := by
  obtain ⟨hF2_card, hF4_card, hF_part, hm_le2, hQE_24⟩ :=
    card_twelve_five_v19_n4_nine_forced_six_six hF h12 hv19 hn4
  let V := F.biUnion id
  let V2 := V.filter (fun v => deg F v = 2)
  let V3 := V.filter (fun v => deg F v = 3)
  let c (x y : ℕ) := (F.filter (fun A => x ∈ A ∧ y ∈ A)).card
  have hvc := card_twelve_five_vertex_count_eq hF h12
  have hd2_part := (card_twelve_five_deg2_edges_card_eq_two_mul hF h12).1
  have hext := (card_twelve_five_v19_extremal_profile_constraints hF h12 hv19).2
  dsimp only at hvc hd2_part hext
  have hvc1 : V.card = V2.card + V3.card + (deg4Set F).card := hvc.1
  have hvc2 : 2 * V2.card + 3 * V3.card + 4 * (deg4Set F).card = 60 := hvc.2.1
  rw [hv19, hn4] at hvc1; rw [hn4] at hvc2
  have hV2_card : V2.card = 6 := by omega
  have hV3_card : V3.card = 4 := by omega
  have hall_k2 : ∀ A ∈ F, (A.filter (fun v => deg F v = 2)).card = 1 := by
    let deg2Edges := F.filter (fun A => (A.filter (fun v => deg F v = 2)).card = 1)
    have hd2_12 : deg2Edges.card = 12 := by
      change (F.filter (fun A => (A.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card = 1)).card = 12
      rw [hd2_part]; change 2 * V2.card = 12; omega
    have heq : deg2Edges = F := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ F) (by omega)
    intro A hA; have hmA : A ∈ deg2Edges := by rw [heq]; exact hA
    exact (Finset.mem_filter.mp hmA).2
  have hall_d2 : ∀ E ∈ F, ∃ u ∈ E, (F.filter (u ∈ ·)).card = 2 := by
    intro E hE
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by rw [hall_k2 E hE]; omega)
    exact ⟨u, (Finset.mem_filter.mp hu).1, (Finset.mem_filter.mp hu).2⟩
  have hm_symm : ∀ A B, (interDeg4 F) A B = (interDeg4 F) B A := by
    intro A B; unfold interDeg4
    refine congrArg Finset.card (Finset.filter_congr fun x _ => and_comm)
  have hF_union : (edgesK4Two F) ∪ (edgesK4Four F) = F := by
    have hdisj : Disjoint (edgesK4Two F) (edgesK4Four F) := Finset.disjoint_filter.mpr fun _ _ h2 h4 => by omega
    refine Finset.eq_of_subset_of_card_le
      (Finset.union_subset (Finset.filter_subset _ F) (Finset.filter_subset _ F)) ?_
    rw [Finset.card_union_of_disjoint hdisj]; rw [hF2_card, hF4_card, h12]
  have hF24_disj : Disjoint (edgesK4Two F) (edgesK4Four F) := Finset.disjoint_filter.mpr fun _ _ h2 h4 => by omega
  -- Step 1: Every B in (edgesK4Two F) has (interDeg4 F) B A <= 1 for all A in F.erase B
  have hm_F2_le1 : ∀ B ∈ (edgesK4Two F), ∀ A ∈ F.erase B, (interDeg4 F) B A ≤ 1 := by
    intro B hBF2
    have hBF : B ∈ F := (Finset.mem_filter.mp hBF2).1
    have hk4B : (edgeDeg4 F B).card = 2 := (Finset.mem_filter.mp hBF2).2
    have hk3B : (B.filter (fun v => deg F v = 3)).card = 2 := by
      have hb : (B.filter (fun v => deg F v = 3)).card + (edgeDeg4 F B).card = 4 := (hext hn4 B hBF).2.2.2; omega
    have hk2B : (B.filter (fun v => deg F v = 2)).card = 1 := hall_k2 B hBF
    have hsum_mB : (∑ A ∈ F.erase B, (interDeg4 F) B A) = 6 := by
      have h1 : ∀ A ∈ F.erase B, (interDeg4 F) B A = ∑ x ∈ edgeDeg4 F B, if x ∈ A then 1 else 0 := by
        intro A _
        rw [← card_filter_eq_sum_ite]
        refine congrArg Finset.card ?_
        ext x; simp only [Finset.mem_filter, edgeDeg4, deg4Set, Finset.mem_biUnion, id_eq]
        exact ⟨fun ⟨⟨_, hd4⟩, hxB, hxA⟩ => ⟨⟨hxB, hd4⟩, hxA⟩,
          fun ⟨⟨hxB, hd4⟩, hxA⟩ => ⟨⟨⟨B, hBF, hxB⟩, hd4⟩, hxB, hxA⟩⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ x ∈ edgeDeg4 F B, (∑ A ∈ F.erase B, if x ∈ A then 1 else 0) = 3 := by
        intro x hx
        rw [← card_filter_eq_sum_ite]
        have hfeq : (F.erase B).filter (x ∈ ·) = (F.filter (x ∈ ·)).erase B := by
          ext A; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hBF, (Finset.mem_filter.mp hx).1⟩)]
        have hd4 : deg F x = 4 := (Finset.mem_filter.mp hx).2
        change deg F x - 1 = 3; omega
      rw [Finset.sum_congr rfl h2, sum_const_nat_eq, hk4B]
    let LB := B.filter (fun w => deg F w = 2 ∨ deg F w = 3)
    have hB_eq_union : LB ∪ edgeDeg4 F B = B := by
      have hd : Disjoint LB (edgeDeg4 F B) := Finset.disjoint_filter.mpr fun _ _ h23 h4 => by omega
      have hsub : LB ∪ edgeDeg4 F B ⊆ B :=
        Finset.union_subset (Finset.filter_subset _ B) (Finset.filter_subset _ B)
      have hLB_eq : LB = B.filter (fun w => deg F w = 2) ∪ B.filter (fun w => deg F w = 3) := by
        ext w; simp only [LB, Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hw, h⟩ => h.elim (fun h2 => Or.inl ⟨hw, h2⟩) (fun h3 => Or.inr ⟨hw, h3⟩),
          fun h => h.elim (fun ⟨hw, h2⟩ => ⟨hw, Or.inl h2⟩) (fun ⟨hw, h3⟩ => ⟨hw, Or.inr h3⟩)⟩
      have hd23 : Disjoint (B.filter (fun w => deg F w = 2)) (B.filter (fun w => deg F w = 3)) :=
        Finset.disjoint_filter.mpr fun _ _ h2 h3 => by omega
      have hLB_card : LB.card = 3 := by rw [hLB_eq, Finset.card_union_of_disjoint hd23, hk2B, hk3B]
      refine Finset.eq_of_subset_of_card_le hsub ?_
      rw [Finset.card_union_of_disjoint hd, hLB_card, hk4B, hF.1 B hBF]
    have hsum_LB : (∑ A ∈ F.erase B, (LB.filter (· ∈ A)).card) = 5 := by
      have h1 : ∀ A ∈ F.erase B, (LB.filter (· ∈ A)).card = ∑ w ∈ LB, if w ∈ A then 1 else 0 :=
        fun A _ => card_filter_eq_sum_ite LB (· ∈ A)
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have hLB_eq : LB = B.filter (fun w => deg F w = 2) ∪ B.filter (fun w => deg F w = 3) := by
        ext w; simp only [LB, Finset.mem_filter, Finset.mem_union]
        exact ⟨fun ⟨hw, h⟩ => h.elim (fun h2 => Or.inl ⟨hw, h2⟩) (fun h3 => Or.inr ⟨hw, h3⟩),
          fun h => h.elim (fun ⟨hw, h2⟩ => ⟨hw, Or.inl h2⟩) (fun ⟨hw, h3⟩ => ⟨hw, Or.inr h3⟩)⟩
      have hd23 : Disjoint (B.filter (fun w => deg F w = 2)) (B.filter (fun w => deg F w = 3)) :=
        Finset.disjoint_filter.mpr fun _ _ h2 h3 => by omega
      rw [hLB_eq, Finset.sum_union hd23]
      have hw_er : ∀ w ∈ B, (∑ A ∈ F.erase B, if w ∈ A then 1 else 0) = deg F w - 1 := by
        intro w hwB
        rw [← card_filter_eq_sum_ite]
        have hfeq : (F.erase B).filter (w ∈ ·) = (F.filter (w ∈ ·)).erase B := by
          ext A; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
        rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hBF, hwB⟩)]; rfl
      have hs2 : (∑ w ∈ B.filter (fun w => deg F w = 2), ∑ A ∈ F.erase B, if w ∈ A then 1 else 0) = 1 := by
        have hpt : ∀ w ∈ B.filter (fun w => deg F w = 2), (∑ A ∈ F.erase B, if w ∈ A then 1 else 0) = 1 := by
          intro w hw; rw [hw_er w (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2]
        rw [Finset.sum_congr rfl hpt, sum_const_nat_eq, hk2B]
      have hs3 : (∑ w ∈ B.filter (fun w => deg F w = 3), ∑ A ∈ F.erase B, if w ∈ A then 1 else 0) = 4 := by
        have hpt : ∀ w ∈ B.filter (fun w => deg F w = 3), (∑ A ∈ F.erase B, if w ∈ A then 1 else 0) = 2 := by
          intro w hw; rw [hw_er w (Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2]
        rw [Finset.sum_congr rfl hpt, sum_const_nat_eq, hk3B]
      omega
    have hpt_mB : ∀ A ∈ F.erase B, 1 + (if 2 ≤ (interDeg4 F) B A then 1 else 0) ≤ (interDeg4 F) B A + (LB.filter (· ∈ A)).card := by
      intro A hA
      by_cases hm0 : (interDeg4 F) B A = 0
      · rw [hm0]
        obtain ⟨w, hwBA⟩ := hF.2.1 B hBF A (Finset.mem_erase.mp hA).2
        have hwB := (Finset.mem_inter.mp hwBA).1
        have hwA := (Finset.mem_inter.mp hwBA).2
        rw [← hB_eq_union] at hwB
        rcases Finset.mem_union.mp hwB with hwLB | hw4
        · have hpos : 1 ≤ (LB.filter (· ∈ A)).card :=
            Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hwLB, hwA⟩⟩
          have h20 : ¬(2 ≤ 0) := by omega
          rw [if_neg h20]; omega
        · exfalso
          have hpos : 1 ≤ (interDeg4 F) B A := Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨B, hBF, (Finset.mem_filter.mp hw4).1⟩,
              (Finset.mem_filter.mp hw4).2⟩, (Finset.mem_filter.mp hw4).1, hwA⟩⟩
          omega
      · split_ifs <;> omega
    have hs := Finset.sum_le_sum (s := F.erase B) hpt_mB
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_const_nat_eq,
      Finset.card_erase_of_mem hBF, h12, mul_one, hsum_mB, hsum_LB] at hs
    have hzero : (∑ A ∈ F.erase B, if 2 ≤ (interDeg4 F) B A then 1 else 0) = 0 := by omega
    intro A hA
    have hA0 := (Finset.sum_eq_zero_iff.mp hzero) A hA
    by_contra hgt; rw [if_pos (by omega)] at hA0; omega
  -- Step 2: Restrict Q = 24 to (edgesK4Four F) x (edgesK4Four F)
  have hQ_F4 : 24 ≤ ∑ A ∈ (edgesK4Four F), ∑ B ∈ (edgesK4Four F).erase A, (interDeg4 F) A B * ((interDeg4 F) A B - 1) := by
    have houter : ∀ A ∈ F,
        (∑ B ∈ F.erase A, (interDeg4 F) A B * ((interDeg4 F) A B - 1)) ≤
          if A ∈ (edgesK4Four F) then ∑ B ∈ (edgesK4Four F).erase A, (interDeg4 F) A B * ((interDeg4 F) A B - 1) else 0 := by
      intro A hAF
      by_cases hAF4 : A ∈ (edgesK4Four F)
      · rw [if_pos hAF4]
        have hinner : ∀ B ∈ F.erase A,
            (interDeg4 F) A B * ((interDeg4 F) A B - 1) ≤ if B ∈ (edgesK4Four F).erase A then (interDeg4 F) A B * ((interDeg4 F) A B - 1) else 0 := by
          intro B hB
          by_cases hBF4 : B ∈ (edgesK4Four F).erase A
          · rw [if_pos hBF4]
          · rw [if_neg hBF4]
            have hB_ne_A : B ≠ A := (Finset.mem_erase.mp hB).1
            have hBF : B ∈ F := (Finset.mem_erase.mp hB).2
            have hnot4 : B ∉ (edgesK4Four F) := fun h => hBF4 (Finset.mem_erase.mpr ⟨hB_ne_A, h⟩)
            have hBF2 : B ∈ (edgesK4Two F) := by
              rw [← hF_union] at hBF
              rcases Finset.mem_union.mp hBF with h2 | h4
              · exact h2
              · exact False.elim (hnot4 h4)
            have hA_er_B : A ∈ F.erase B := Finset.mem_erase.mpr ⟨hB_ne_A.symm, hAF⟩
            have hle1 : (interDeg4 F) A B ≤ 1 := by rw [hm_symm A B]; exact hm_F2_le1 B hBF2 A hA_er_B
            rcases (by omega : (interDeg4 F) A B = 0 ∨ (interDeg4 F) A B = 1) with hm0 | hm1
            · rw [hm0]
            · rw [hm1]
        have hs := Finset.sum_le_sum (s := F.erase A) hinner
        rw [← Finset.sum_filter] at hs
        have hfeq : (F.erase A).filter (· ∈ (edgesK4Four F).erase A) = (edgesK4Four F).erase A := by
          ext B; simp only [Finset.mem_filter, Finset.mem_erase]
          exact ⟨fun ⟨_, h⟩ => h, fun ⟨hne, h4⟩ => ⟨⟨hne, (Finset.mem_filter.mp h4).1⟩, hne, h4⟩⟩
        rwa [hfeq] at hs
      · rw [if_neg hAF4]
        have hAF2 : A ∈ (edgesK4Two F) := by
          rw [← hF_union] at hAF
          rcases Finset.mem_union.mp hAF with h2 | h4
          · exact h2
          · exact False.elim (hAF4 h4)
        have h0 : ∀ B ∈ F.erase A, (interDeg4 F) A B * ((interDeg4 F) A B - 1) = 0 := by
          intro B hB
          have hle1 := hm_F2_le1 A hAF2 B hB
          rcases (by omega : (interDeg4 F) A B = 0 ∨ (interDeg4 F) A B = 1) with hm0 | hm1
          · rw [hm0]
          · rw [hm1]
        rw [Finset.sum_congr rfl h0, sum_const_nat_eq, mul_zero]
    have hs := Finset.sum_le_sum (s := F) houter
    rw [← Finset.sum_filter] at hs
    have hfeq : F.filter (· ∈ (edgesK4Four F)) = (edgesK4Four F) := by
      ext A; simp only [Finset.mem_filter]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨(Finset.mem_filter.mp h).1, h⟩⟩
    rw [hfeq] at hs
    omega
  -- Also upper bound sum over (edgesK4Four F) <= Q_E = 24
  have hQ_F4_le24 : (∑ A ∈ (edgesK4Four F), ∑ B ∈ (edgesK4Four F).erase A, (interDeg4 F) A B * ((interDeg4 F) A B - 1)) ≤ 24 := by
    have h1 : ∀ A ∈ (edgesK4Four F),
        (∑ B ∈ (edgesK4Four F).erase A, (interDeg4 F) A B * ((interDeg4 F) A B - 1)) ≤ ∑ B ∈ F.erase A, (interDeg4 F) A B * ((interDeg4 F) A B - 1) := by
      intro A _
      refine Finset.sum_le_sum_of_subset fun B hB => ?_
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hB).1, (Finset.mem_filter.mp (Finset.mem_erase.mp hB).2).1⟩
    have hs := (Finset.sum_le_sum (s := (edgesK4Four F)) h1).trans
      (Finset.sum_le_sum_of_subset (Finset.filter_subset _ F))
    omega
  have hsum_d4 : (∑ x ∈ deg4Set F, (degInF4 F) x) = 24 := by
    have h1 : ∀ x ∈ deg4Set F, (degInF4 F) x = ∑ A ∈ (edgesK4Four F), if x ∈ A then 1 else 0 :=
      fun x _ => card_filter_eq_sum_ite (edgesK4Four F) (x ∈ ·)
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    have h2 : ∀ A ∈ (edgesK4Four F), (∑ x ∈ deg4Set F, if x ∈ A then 1 else 0) = 4 := by
      intro A hAF4
      rw [← card_filter_eq_sum_ite, deg4Set_filter_mem_eq (Finset.mem_filter.mp hAF4).1]
      exact (Finset.mem_filter.mp hAF4).2
    rw [Finset.sum_congr rfl h2, sum_const_nat_eq]; omega
  have hsum_mF4_lb : 42 + (∑ x ∈ deg4Set F, if (degInF4 F) x ≠ 2 ∧ (degInF4 F) x ≠ 3 then 2 else 0) ≤
      ∑ A ∈ (edgesK4Four F), ∑ B ∈ (edgesK4Four F).erase A, (interDeg4 F) A B := by
    have heq_m : ∑ A ∈ (edgesK4Four F), ∑ B ∈ (edgesK4Four F).erase A, (interDeg4 F) A B = ∑ x ∈ deg4Set F, (degInF4 F) x * ((degInF4 F) x - 1) :=
      sum_inter_card_eq_sum_deg_mul_pred (deg4Set F) (edgesK4Four F)
    rw [heq_m]
    have hs := Finset.sum_le_sum (s := deg4Set F) (fun x _ => four_mul_add_gap_le_mul_pred_add_six ((degInF4 F) x))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_d4,
      sum_const_nat_eq, hn4] at hs
    omega
  have hsum_mF4_ub : 2 * (∑ A ∈ (edgesK4Four F), ∑ B ∈ (edgesK4Four F).erase A, (interDeg4 F) A B) +
      (∑ A ∈ (edgesK4Four F), ∑ B ∈ (edgesK4Four F).erase A, if (interDeg4 F) A B = 0 then 2 else 0) ≤ 84 := by
    have h1 : ∀ A ∈ (edgesK4Four F),
        2 * (∑ B ∈ (edgesK4Four F).erase A, (interDeg4 F) A B) + (∑ B ∈ (edgesK4Four F).erase A, if (interDeg4 F) A B = 0 then 2 else 0) ≤
          (∑ B ∈ (edgesK4Four F).erase A, (interDeg4 F) A B * ((interDeg4 F) A B - 1)) + 10 := by
      intro A hAF4
      have hpt : ∀ B ∈ (edgesK4Four F).erase A,
          2 * (interDeg4 F) A B + (if (interDeg4 F) A B = 0 then 2 else 0) ≤ (interDeg4 F) A B * ((interDeg4 F) A B - 1) + 2 := by
        intro B hB
        have hAF : A ∈ F := (Finset.mem_filter.mp hAF4).1
        have hBer : B ∈ F.erase A := Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hB).1, (Finset.mem_filter.mp (Finset.mem_erase.mp hB).2).1⟩
        exact two_mul_add_zero_pen_le_of_le_two (hm_le2 A hAF B hBer)
      have hs := Finset.sum_le_sum (s := (edgesK4Four F).erase A) hpt
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_const_nat_eq,
        Finset.card_erase_of_mem hAF4] at hs
      omega
    have htot := Finset.sum_le_sum (s := (edgesK4Four F)) h1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, sum_const_nat_eq] at htot
    omega
  have hmF4_ge1 : ∀ A ∈ (edgesK4Four F), ∀ B ∈ (edgesK4Four F).erase A, 1 ≤ (interDeg4 F) A B := by
    have hz : (∑ A ∈ (edgesK4Four F), ∑ B ∈ (edgesK4Four F).erase A, if (interDeg4 F) A B = 0 then 2 else 0) = 0 := by omega
    intro A hA B hB
    have hA0 := (Finset.sum_eq_zero_iff.mp hz) A hA
    have hB0 := (Finset.sum_eq_zero_iff.mp hA0) B hB
    by_contra hlt; rw [if_pos (by omega)] at hB0; omega
  have hd4_23 : ∀ x ∈ deg4Set F, (degInF4 F) x = 2 ∨ (degInF4 F) x = 3 := by
    have hz : (∑ x ∈ deg4Set F, if (degInF4 F) x ≠ 2 ∧ (degInF4 F) x ≠ 3 then 2 else 0) = 0 := by omega
    intro x hx
    have hx0 := (Finset.sum_eq_zero_iff.mp hz) x hx
    by_cases h2 : (degInF4 F) x = 2
    · exact Or.inl h2
    · by_cases h3 : (degInF4 F) x = 3
      · exact Or.inr h3
      · rw [if_pos ⟨h2, h3⟩] at hx0; omega
  have hX2_card : (x2Set F).card = 3 := by
    have hpt : ∀ x ∈ deg4Set F, (degInF4 F) x + (if (degInF4 F) x = 2 then 1 else 0) = 3 := by
      intro x hx; rcases hd4_23 x hx with h2 | h3
      · simp [h2]
      · simp [h3]
    have hs := Finset.sum_congr rfl hpt
    rw [Finset.sum_add_distrib, hsum_d4, ← card_filter_eq_sum_ite, sum_const_nat_eq, hn4] at hs
    change 24 + (x2Set F).card = 9 * 3 at hs; omega
  exact ⟨hF_union, hF24_disj, hm_F2_le1, hmF4_ge1, hX2_card, hV3_card, hall_d2⟩

theorem card_twelve_five_v19_n4_ne_nine {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv19 : (F.biUnion id).card = 19) :
    ((F.biUnion id).filter (fun v => (F.filter (v ∈ ·)).card = 4)).card ≠ 9 := by
  intro hn4_raw
  have hn4 : (deg4Set F).card = 9 := hn4_raw
  have hext := (card_twelve_five_v19_extremal_profile_constraints hF h12 hv19).2
  have hf4d := card_twelve_five_v19_n4_nine_f4_degrees hF h12 hv19 hn4
  rcases hf4d with ⟨hF_union, hF24_disj, hm_F2_le1, hmF4_ge1, hX2_card, hV3_card, hall_d2⟩
  let c (x y : ℕ) := (F.filter (fun A => x ∈ A ∧ y ∈ A)).card
  have hm_symm : ∀ A B, (interDeg4 F) A B = (interDeg4 F) B A := by
    intro A B; unfold interDeg4
    refine congrArg Finset.card (Finset.filter_congr fun x _ => and_comm)
  -- Step 3: Pick x1 != x2 in (x2Set F), derive 4 + 6 <= 9 contradiction
  have hc_X2_eq1 : ∀ x ∈ (x2Set F), ∀ y ∈ (deg4Set F).erase x, c x y = 1 := by
    intro x hxX2
    have hxV4 : x ∈ deg4Set F := (Finset.mem_filter.mp hxX2).1
    have hd4x : (degInF4 F) x = 2 := (Finset.mem_filter.mp hxX2).2
    have hx4 : deg F x = 4 := (Finset.mem_filter.mp hxV4).2
    have hd2x : ((edgesK4Two F).filter (x ∈ ·)).card = 2 := by
      have hsplit : (F.filter (x ∈ ·)) = (edgesK4Two F).filter (x ∈ ·) ∪ (edgesK4Four F).filter (x ∈ ·) := by
        ext A; simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hAF, hxA⟩
          rw [← hF_union] at hAF
          rcases Finset.mem_union.mp hAF with h2 | h4
          · exact Or.inl ⟨h2, hxA⟩
          · exact Or.inr ⟨h4, hxA⟩
        · rintro (⟨h2, hxA⟩ | ⟨h4, hxA⟩)
          · exact ⟨(Finset.mem_filter.mp h2).1, hxA⟩
          · exact ⟨(Finset.mem_filter.mp h4).1, hxA⟩
      have hd : Disjoint ((edgesK4Two F).filter (x ∈ ·)) ((edgesK4Four F).filter (x ∈ ·)) :=
        Finset.disjoint_left.mpr fun A h2 h4 =>
          Finset.disjoint_left.mp hF24_disj (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h4).1
      have hc4 : (F.filter (x ∈ ·)).card = 4 := hx4
      rw [hsplit, Finset.card_union_of_disjoint hd] at hc4
      change ((edgesK4Four F).filter (x ∈ ·)).card = 2 at hd4x; omega
    have hsum_cx : (∑ y ∈ (deg4Set F).erase x, c x y) = 8 := by
      have h1 : ∀ y ∈ (deg4Set F).erase x, c x y = ∑ A ∈ F, if x ∈ A ∧ y ∈ A then 1 else 0 :=
        fun y _ => card_filter_eq_sum_ite F (fun A => x ∈ A ∧ y ∈ A)
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      have h2 : ∀ A ∈ F,
          (∑ y ∈ (deg4Set F).erase x, if x ∈ A ∧ y ∈ A then 1 else 0) =
            if x ∈ A then (edgeDeg4 F A).card - 1 else 0 := by
        intro A hA
        by_cases hxA : x ∈ A
        · rw [if_pos hxA]
          have hs : ∀ y ∈ (deg4Set F).erase x, (if x ∈ A ∧ y ∈ A then 1 else 0) = if y ∈ A then 1 else 0 :=
            fun _ _ => by simp [hxA]
          rw [Finset.sum_congr rfl hs, ← card_filter_eq_sum_ite]
          have hfeq : ((deg4Set F).erase x).filter (· ∈ A) = (edgeDeg4 F A).erase x := by
            rw [← deg4Set_filter_mem_eq hA]
            ext y; simp only [Finset.mem_filter, Finset.mem_erase]
            exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩⟩
          have hxe4 : x ∈ edgeDeg4 F A := Finset.mem_filter.mpr ⟨hxA, hx4⟩
          rw [hfeq, Finset.card_erase_of_mem hxe4]
        · rw [if_neg hxA]; simp [hxA]
      rw [Finset.sum_congr rfl h2]
      have hsplit_F : (∑ A ∈ (edgesK4Two F), if x ∈ A then (edgeDeg4 F A).card - 1 else 0) +
            (∑ A ∈ (edgesK4Four F), if x ∈ A then (edgeDeg4 F A).card - 1 else 0) =
          (∑ A ∈ F, if x ∈ A then (edgeDeg4 F A).card - 1 else 0) := by
        rw [← Finset.sum_union hF24_disj, hF_union]
      rw [← hsplit_F]
      have hsF2 : (∑ A ∈ (edgesK4Two F), if x ∈ A then (edgeDeg4 F A).card - 1 else 0) = 2 := by
        have hp : ∀ A ∈ (edgesK4Two F), (if x ∈ A then (edgeDeg4 F A).card - 1 else 0) = if x ∈ A then 1 else 0 := by
          intro A hA; rw [(Finset.mem_filter.mp hA).2]
        rw [Finset.sum_congr rfl hp, ← card_filter_eq_sum_ite, hd2x]
      have hsF4 : (∑ A ∈ (edgesK4Four F), if x ∈ A then (edgeDeg4 F A).card - 1 else 0) = 6 := by
        have hp : ∀ A ∈ (edgesK4Four F), (if x ∈ A then (edgeDeg4 F A).card - 1 else 0) = if x ∈ A then 3 else 0 := by
          intro A hA; rw [(Finset.mem_filter.mp hA).2]
        rw [Finset.sum_congr rfl hp, ← Finset.sum_filter, sum_const_nat_eq]; change ((edgesK4Four F).filter (x ∈ ·)).card = 2 at hd4x; rw [hd4x]
      omega
    have hpt : ∀ y ∈ (deg4Set F).erase x, 1 + (if 2 ≤ c x y then 1 else 0) ≤ c x y := by
      intro y hy
      have hyV4 : y ∈ deg4Set F := (Finset.mem_erase.mp hy).2
      obtain ⟨A, hAF, hxA, hyA⟩ := deg_four_pair_cooccur hF h12 hx4 (Finset.mem_filter.mp hyV4).2
      have hge1 : 1 ≤ c x y := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hxA, hyA⟩⟩
      split_ifs <;> omega
    have hs := Finset.sum_le_sum (s := (deg4Set F).erase x) hpt
    rw [Finset.sum_add_distrib, sum_const_nat_eq, Finset.card_erase_of_mem hxV4, hn4, mul_one, hsum_cx] at hs
    have hz : (∑ y ∈ (deg4Set F).erase x, if 2 ≤ c x y then 1 else 0) = 0 := by omega
    intro y hy
    have hy0 := (Finset.sum_eq_zero_iff.mp hz) y hy
    have hyV4 : y ∈ deg4Set F := (Finset.mem_erase.mp hy).2
    obtain ⟨A, hAF, hxA, hyA⟩ := deg_four_pair_cooccur hF h12 hx4 (Finset.mem_filter.mp hyV4).2
    have hge1 : 1 ≤ c x y := Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAF, hxA, hyA⟩⟩
    by_cases h2 : 2 ≤ c x y
    · rw [if_pos h2] at hy0; omega
    · omega
  have hd2_X2 : ∀ x ∈ (x2Set F), ((edgesK4Two F).filter (x ∈ ·)).card = 2 := by
    intro x hxX2
    have hxV4 : x ∈ deg4Set F := (Finset.mem_filter.mp hxX2).1
    have hd4x : (degInF4 F) x = 2 := (Finset.mem_filter.mp hxX2).2
    have hx4 : (F.filter (x ∈ ·)).card = 4 := (Finset.mem_filter.mp hxV4).2
    have hsplit : (F.filter (x ∈ ·)) = (edgesK4Two F).filter (x ∈ ·) ∪ (edgesK4Four F).filter (x ∈ ·) := by
      ext A; simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hAF, hxA⟩; rw [← hF_union] at hAF
        exact (Finset.mem_union.mp hAF).elim (fun h2 => Or.inl ⟨h2, hxA⟩) (fun h4 => Or.inr ⟨h4, hxA⟩)
      · rintro (⟨h2, hxA⟩ | ⟨h4, hxA⟩)
        · exact ⟨(Finset.mem_filter.mp h2).1, hxA⟩
        · exact ⟨(Finset.mem_filter.mp h4).1, hxA⟩
    have hd : Disjoint ((edgesK4Two F).filter (x ∈ ·)) ((edgesK4Four F).filter (x ∈ ·)) :=
      Finset.disjoint_left.mpr fun A h2 h4 =>
        Finset.disjoint_left.mp hF24_disj (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h4).1
    rw [hsplit, Finset.card_union_of_disjoint hd] at hx4
    change ((edgesK4Four F).filter (x ∈ ·)).card = 2 at hd4x; omega
  obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < (x2Set F).card)
  obtain ⟨x2, hx2_er⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hx1]; omega : 0 < ((x2Set F).erase x1).card)
  have hx2_ne_x1 : x2 ≠ x1 := (Finset.mem_erase.mp hx2_er).1
  have hx2 : x2 ∈ (x2Set F) := (Finset.mem_erase.mp hx2_er).2
  have hx1V4 : x1 ∈ deg4Set F := (Finset.mem_filter.mp hx1).1
  have hx2V4 : x2 ∈ deg4Set F := (Finset.mem_filter.mp hx2).1
  -- Helper: any x in (x2Set F) has two (edgesK4Two F)-edges B_a != B_b, and EVERY C in (edgesK4Two F) \ {B_a, B_b} has (interDeg4 F) B_a C = 0 and (interDeg4 F) B_b C = 0
  have hX2_F2_pair : ∀ x ∈ (x2Set F), ∃ Ba ∈ (edgesK4Two F), ∃ Bb ∈ (edgesK4Two F), Ba ≠ Bb ∧
      (edgesK4Two F).filter (x ∈ ·) = {Ba, Bb} ∧
      (∀ C ∈ (edgesK4Two F), C ≠ Ba → C ≠ Bb → (interDeg4 F) Ba C = 0 ∧ (interDeg4 F) Bb C = 0) := by
    intro x hx
    have hxV4 : x ∈ deg4Set F := (Finset.mem_filter.mp hx).1
    have hc2 := hd2_X2 x hx
    obtain ⟨Ba, hBa⟩ := Finset.card_pos.mp (by omega : 0 < ((edgesK4Two F).filter (x ∈ ·)).card)
    obtain ⟨Bb, hBb_er⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hBa]; omega : 0 < (((edgesK4Two F).filter (x ∈ ·)).erase Ba).card)
    have hBb_ne : Bb ≠ Ba := (Finset.mem_erase.mp hBb_er).1
    have hBb : Bb ∈ (edgesK4Two F).filter (x ∈ ·) := (Finset.mem_erase.mp hBb_er).2
    have hsub_pair : ({Ba, Bb} : Finset (Finset ℕ)) ⊆ (edgesK4Two F).filter (x ∈ ·) := by
      intro Y hY; simp only [Finset.mem_insert, Finset.mem_singleton] at hY
      rcases hY with rfl | rfl <;> assumption
    have heq_pair : ({Ba, Bb} : Finset (Finset ℕ)) = (edgesK4Two F).filter (x ∈ ·) :=
      Finset.eq_of_subset_of_card_le hsub_pair (by rw [Finset.card_pair hBb_ne.symm]; omega)
    have hBaF2 : Ba ∈ (edgesK4Two F) := (Finset.mem_filter.mp hBa).1
    have hBbF2 : Bb ∈ (edgesK4Two F) := (Finset.mem_filter.mp hBb).1
    have hxBa : x ∈ Ba := (Finset.mem_filter.mp hBa).2
    have hxBb : x ∈ Bb := (Finset.mem_filter.mp hBb).2
    have hm_ab : 1 ≤ (interDeg4 F) Ba Bb := Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hxV4, hxBa, hxBb⟩⟩
    have hm_ba : 1 ≤ (interDeg4 F) Bb Ba := by rw [hm_symm]; exact hm_ab
    have hk3_of_F2 : ∀ Y ∈ (edgesK4Two F), (Y.filter (fun v => deg F v = 3)).card = 2 := by
      intro Y hY
      have hb : (Y.filter (fun v => deg F v = 3)).card + (edgeDeg4 F Y).card = 4 := (hext hn4 Y (Finset.mem_filter.mp hY).1).2.2.2
      have hk4Y : (edgeDeg4 F Y).card = 2 := (Finset.mem_filter.mp hY).2; omega
    refine ⟨Ba, hBaF2, Bb, hBbF2, hBb_ne.symm, heq_pair.symm, fun C hCF2 hC_ne_a hC_ne_b => ⟨?_, ?_⟩⟩
    · by_contra hpos
      have hge1_bC : 1 ≤ ((deg4Set F).filter (fun x => x ∈ Ba ∧ x ∈ C)).card := by change 1 ≤ (interDeg4 F) Ba C; omega
      have heq_bC := f2_unique_v4_neighbor hF hall_d2 hV3_card
        (Finset.mem_filter.mp hBaF2).1
        (Finset.mem_erase.mpr ⟨hBb_ne, (Finset.mem_filter.mp hBbF2).1⟩)
        (Finset.mem_erase.mpr ⟨hC_ne_a, (Finset.mem_filter.mp hCF2).1⟩)
        (hk3_of_F2 Ba hBaF2) (hk3_of_F2 Bb hBbF2) (hk3_of_F2 C hCF2)
        hm_ab hge1_bC
      exact hC_ne_b heq_bC.symm
    · by_contra hpos
      have hge1_aC : 1 ≤ ((deg4Set F).filter (fun x => x ∈ Bb ∧ x ∈ C)).card := by change 1 ≤ (interDeg4 F) Bb C; omega
      have heq_aC := f2_unique_v4_neighbor hF hall_d2 hV3_card
        (Finset.mem_filter.mp hBbF2).1
        (Finset.mem_erase.mpr ⟨hBb_ne.symm, (Finset.mem_filter.mp hBaF2).1⟩)
        (Finset.mem_erase.mpr ⟨hC_ne_b, (Finset.mem_filter.mp hCF2).1⟩)
        (hk3_of_F2 Bb hBbF2) (hk3_of_F2 Ba hBaF2) (hk3_of_F2 C hCF2)
        hm_ba hge1_aC
      exact hC_ne_a heq_aC.symm
  obtain ⟨B1a, hB1aF2, B1b, hB1bF2, hB1_ne, hF2_x1, hB1_zero⟩ := hX2_F2_pair x1 hx1
  obtain ⟨B2a, hB2aF2, B2b, hB2bF2, hB2_ne, hF2_x2, hB2_zero⟩ := hX2_F2_pair x2 hx2
  -- Show {B1a, B1b} and {B2a, B2b} are disjoint!
  have hdisj_12 : Disjoint ({B1a, B1b} : Finset (Finset ℕ)) ({B2a, B2b} : Finset (Finset ℕ)) := by
    rw [Finset.disjoint_left]
    intro B hB1 hB2
    rw [← hF2_x1] at hB1; rw [← hF2_x2] at hB2
    have hBF2 : B ∈ (edgesK4Two F) := (Finset.mem_filter.mp hB1).1
    have hBF : B ∈ F := (Finset.mem_filter.mp hBF2).1
    have hx1B : x1 ∈ B := (Finset.mem_filter.mp hB1).2
    have hx2B : x2 ∈ B := (Finset.mem_filter.mp hB2).2
    -- Pick the other edge B1' of x1 and B2' of x2 in (edgesK4Two F) \ {B}:
    have hpos1 : 0 < (((edgesK4Two F).filter (x1 ∈ ·)).erase B).card := by
      rw [Finset.card_erase_of_mem hB1, hd2_X2 x1 hx1]; omega
    have hpos2 : 0 < (((edgesK4Two F).filter (x2 ∈ ·)).erase B).card := by
      rw [Finset.card_erase_of_mem hB2, hd2_X2 x2 hx2]; omega
    obtain ⟨B1', hB1'⟩ := Finset.card_pos.mp hpos1
    obtain ⟨B2', hB2'⟩ := Finset.card_pos.mp hpos2
    have hB1'_ne : B1' ≠ B := (Finset.mem_erase.mp hB1').1
    have hB1'_F2 : B1' ∈ (edgesK4Two F) := (Finset.mem_filter.mp (Finset.mem_erase.mp hB1').2).1
    have hx1B1' : x1 ∈ B1' := (Finset.mem_filter.mp (Finset.mem_erase.mp hB1').2).2
    have hB2'_ne : B2' ≠ B := (Finset.mem_erase.mp hB2').1
    have hB2'_F2 : B2' ∈ (edgesK4Two F) := (Finset.mem_filter.mp (Finset.mem_erase.mp hB2').2).1
    have hx2B2' : x2 ∈ B2' := (Finset.mem_filter.mp (Finset.mem_erase.mp hB2').2).2
    have hk3_of_F2 : ∀ Y ∈ (edgesK4Two F), (Y.filter (fun v => deg F v = 3)).card = 2 := by
      intro Y hY; have hb : (Y.filter (fun v => deg F v = 3)).card + (edgeDeg4 F Y).card = 4 := (hext hn4 Y (Finset.mem_filter.mp hY).1).2.2.2
      have hk4Y : (edgeDeg4 F Y).card = 2 := (Finset.mem_filter.mp hY).2; omega
    have heq12 := f2_unique_v4_neighbor hF hall_d2 hV3_card hBF
      (Finset.mem_erase.mpr ⟨hB1'_ne, (Finset.mem_filter.mp hB1'_F2).1⟩)
      (Finset.mem_erase.mpr ⟨hB2'_ne, (Finset.mem_filter.mp hB2'_F2).1⟩)
      (hk3_of_F2 B hBF2) (hk3_of_F2 B1' hB1'_F2) (hk3_of_F2 B2' hB2'_F2)
      (Finset.card_pos.mpr ⟨x1, Finset.mem_filter.mpr ⟨hx1V4, hx1B, hx1B1'⟩⟩)
      (Finset.card_pos.mpr ⟨x2, Finset.mem_filter.mpr ⟨hx2V4, hx2B, hx2B2'⟩⟩)
    subst heq12
    have hpair_sub : ({x1, x2} : Finset ℕ) ⊆ (deg4Set F).filter (fun x => x ∈ B ∧ x ∈ B1') := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hx1V4, hx1B, hx1B1'⟩
      · exact Finset.mem_filter.mpr ⟨hx2V4, hx2B, hx2B2'⟩
    have hm_ge2 : 2 ≤ (interDeg4 F) B B1' := by
      have hc2 : ({x1, x2} : Finset ℕ).card = 2 := Finset.card_pair hx2_ne_x1.symm
      exact hc2 ▸ Finset.card_le_card hpair_sub
    have hm_le1 := hm_F2_le1 B hBF2 B1' (Finset.mem_erase.mpr ⟨hB1'_ne, (Finset.mem_filter.mp hB1'_F2).1⟩)
    omega
  -- Pick E in F with x1 in E and x2 in E; show E in (edgesK4Four F) and its V2-partner BE is in (edgesK4Two F)
  obtain ⟨E, hEF, hx1E, hx2E⟩ :=
    deg_four_pair_cooccur hF h12 (Finset.mem_filter.mp hx1V4).2 (Finset.mem_filter.mp hx2V4).2
  have hEF4 : E ∈ (edgesK4Four F) := by
    rw [← hF_union] at hEF
    rcases Finset.mem_union.mp hEF with hEF2 | hEF4
    · exfalso
      have h1 : E ∈ ({B1a, B1b} : Finset (Finset ℕ)) := by
        rw [← hF2_x1]; exact Finset.mem_filter.mpr ⟨hEF2, hx1E⟩
      have h2 : E ∈ ({B2a, B2b} : Finset (Finset ℕ)) := by
        rw [← hF2_x2]; exact Finset.mem_filter.mpr ⟨hEF2, hx2E⟩
      exact Finset.disjoint_left.mp hdisj_12 h1 h2
    · exact hEF4
  obtain ⟨uE, huEE, hdeg_uE⟩ := hall_d2 E (Finset.mem_filter.mp hEF4).1
  obtain ⟨BE, hBE_er, huEBE⟩ := exists_second_edge_of_deg2 (Finset.mem_filter.mp hEF4).1 huEE hdeg_uE
  have hBEF : BE ∈ F := (Finset.mem_erase.mp hBE_er).2
  have hdsE := erdosLovasz_five_deg2_dual_star_singleton_fibers hF
    (Finset.mem_filter.mp hEF4).1 hBE_er huEE huEBE hdeg_uE
  dsimp only at hdsE
  have hm_EBE_0 : (interDeg4 F) E BE = 0 := by
    refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_)
    have hz4 : deg F z = 4 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz).1).2
    have hz_ne_uE : z ≠ uE := by intro h; subst h; change deg F z = 2 at hdeg_uE; omega
    exact Finset.disjoint_left.mp hdsE.1
      (Finset.mem_erase.mpr ⟨hz_ne_uE, (Finset.mem_filter.mp hz).2.1⟩)
      (Finset.mem_filter.mp hz).2.2
  have hBEF2 : BE ∈ (edgesK4Two F) := by
    rw [← hF_union] at hBEF
    rcases Finset.mem_union.mp hBEF with h2 | h4
    · exact h2
    · exfalso
      have h1 := hmF4_ge1 E hEF4 BE (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hBE_er).1, h4⟩)
      omega
  have hx1_not_BE : x1 ∉ BE := by
    intro hx1BE
    have hpos : 1 ≤ (interDeg4 F) E BE := Finset.card_pos.mpr ⟨x1, Finset.mem_filter.mpr ⟨hx1V4, hx1E, hx1BE⟩⟩
    omega
  have hx2_not_BE : x2 ∉ BE := by
    intro hx2BE
    have hpos : 1 ≤ (interDeg4 F) E BE := Finset.card_pos.mpr ⟨x2, Finset.mem_filter.mpr ⟨hx2V4, hx2E, hx2BE⟩⟩
    omega
  -- Construct 6 forbidden vertices in deg4Set F outside edgeDeg4 F E:
  let N1 := (edgeDeg4 F B1a).erase x1 ∪ (edgeDeg4 F B1b).erase x1
  let N2 := (edgeDeg4 F B2a).erase x2 ∪ (edgeDeg4 F B2b).erase x2
  let N3 := edgeDeg4 F BE
  have hx1_B1a : x1 ∈ edgeDeg4 F B1a := by
    have hm : B1a ∈ (edgesK4Two F).filter (x1 ∈ ·) := by rw [hF2_x1]; simp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).2, (Finset.mem_filter.mp hx1V4).2⟩
  have hx1_B1b : x1 ∈ edgeDeg4 F B1b := by
    have hm : B1b ∈ (edgesK4Two F).filter (x1 ∈ ·) := by rw [hF2_x1]; simp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).2, (Finset.mem_filter.mp hx1V4).2⟩
  have hx2_B2a : x2 ∈ edgeDeg4 F B2a := by
    have hm : B2a ∈ (edgesK4Two F).filter (x2 ∈ ·) := by rw [hF2_x2]; simp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).2, (Finset.mem_filter.mp hx2V4).2⟩
  have hx2_B2b : x2 ∈ edgeDeg4 F B2b := by
    have hm : B2b ∈ (edgesK4Two F).filter (x2 ∈ ·) := by rw [hF2_x2]; simp
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hm).2, (Finset.mem_filter.mp hx2V4).2⟩
  have hN1_card : N1.card = 2 := by
    have hd : Disjoint ((edgeDeg4 F B1a).erase x1) ((edgeDeg4 F B1b).erase x1) := by
      rw [Finset.disjoint_left]
      intro z hza hzb
      have hne : z ≠ x1 := (Finset.mem_erase.mp hza).1
      have hzV4 : z ∈ deg4Set F := Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨B1a, (Finset.mem_filter.mp hB1aF2).1,
          (Finset.mem_filter.mp (Finset.mem_erase.mp hza).2).1⟩,
          (Finset.mem_filter.mp (Finset.mem_erase.mp hza).2).2⟩
      have hsub2 : ({x1, z} : Finset ℕ) ⊆ (deg4Set F).filter (fun w => w ∈ B1a ∧ w ∈ B1b) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hx1V4, (Finset.mem_filter.mp hx1_B1a).1, (Finset.mem_filter.mp hx1_B1b).1⟩
        · exact Finset.mem_filter.mpr ⟨hzV4, (Finset.mem_filter.mp (Finset.mem_erase.mp hza).2).1,
            (Finset.mem_filter.mp (Finset.mem_erase.mp hzb).2).1⟩
      have hge2 : 2 ≤ (interDeg4 F) B1a B1b :=
        (Finset.card_pair hne.symm) ▸ Finset.card_le_card hsub2
      have hle1 := hm_F2_le1 B1a hB1aF2 B1b
        (Finset.mem_erase.mpr ⟨hB1_ne.symm, (Finset.mem_filter.mp hB1bF2).1⟩)
      omega
    dsimp only [N1]
    rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hx1_B1a,
      Finset.card_erase_of_mem hx1_B1b, (Finset.mem_filter.mp hB1aF2).2,
      (Finset.mem_filter.mp hB1bF2).2]
  have hN2_card : N2.card = 2 := by
    have hd : Disjoint ((edgeDeg4 F B2a).erase x2) ((edgeDeg4 F B2b).erase x2) := by
      rw [Finset.disjoint_left]
      intro z hza hzb
      have hne : z ≠ x2 := (Finset.mem_erase.mp hza).1
      have hzV4 : z ∈ deg4Set F := Finset.mem_filter.mpr
        ⟨Finset.mem_biUnion.mpr ⟨B2a, (Finset.mem_filter.mp hB2aF2).1,
          (Finset.mem_filter.mp (Finset.mem_erase.mp hza).2).1⟩,
          (Finset.mem_filter.mp (Finset.mem_erase.mp hza).2).2⟩
      have hsub2 : ({x2, z} : Finset ℕ) ⊆ (deg4Set F).filter (fun w => w ∈ B2a ∧ w ∈ B2b) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨hx2V4, (Finset.mem_filter.mp hx2_B2a).1, (Finset.mem_filter.mp hx2_B2b).1⟩
        · exact Finset.mem_filter.mpr ⟨hzV4, (Finset.mem_filter.mp (Finset.mem_erase.mp hza).2).1,
            (Finset.mem_filter.mp (Finset.mem_erase.mp hzb).2).1⟩
      have hge2 : 2 ≤ (interDeg4 F) B2a B2b :=
        (Finset.card_pair hne.symm) ▸ Finset.card_le_card hsub2
      have hle1 := hm_F2_le1 B2a hB2aF2 B2b
        (Finset.mem_erase.mpr ⟨hB2_ne.symm, (Finset.mem_filter.mp hB2bF2).1⟩)
      omega
    dsimp only [N2]
    rw [Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem hx2_B2a,
      Finset.card_erase_of_mem hx2_B2b, (Finset.mem_filter.mp hB2aF2).2,
      (Finset.mem_filter.mp hB2bF2).2]
  have hN3_card : N3.card = 2 := (Finset.mem_filter.mp hBEF2).2
  have hm0_disj : ∀ Y1 ∈ F, ∀ Y2 ∈ F, (interDeg4 F) Y1 Y2 = 0 → Disjoint (edgeDeg4 F Y1) (edgeDeg4 F Y2) := by
    intro Y1 hY1 Y2 _ hm0
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    have hzV4 : z ∈ deg4Set F := Finset.mem_filter.mpr
      ⟨Finset.mem_biUnion.mpr ⟨Y1, hY1, (Finset.mem_filter.mp hz1).1⟩, (Finset.mem_filter.mp hz1).2⟩
    have hpos : 1 ≤ (interDeg4 F) Y1 Y2 := Finset.card_pos.mpr
      ⟨z, Finset.mem_filter.mpr ⟨hzV4, (Finset.mem_filter.mp hz1).1, (Finset.mem_filter.mp hz2).1⟩⟩
    omega
  have hB2a_ne_1 : B2a ≠ B1a ∧ B2a ≠ B1b :=
    ⟨fun h => by
        have hm1 : B2a ∈ ({B1a, B1b} : Finset (Finset ℕ)) := by rw [h]; exact Finset.mem_insert_self _ _
        exact Finset.disjoint_left.mp hdisj_12 hm1 (Finset.mem_insert_self _ _),
     fun h => by
        have hm1 : B2a ∈ ({B1a, B1b} : Finset (Finset ℕ)) := by
          rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact Finset.disjoint_left.mp hdisj_12 hm1 (Finset.mem_insert_self _ _)⟩
  have hB2b_ne_1 : B2b ≠ B1a ∧ B2b ≠ B1b :=
    ⟨fun h => by
        have hm1 : B2b ∈ ({B1a, B1b} : Finset (Finset ℕ)) := by rw [h]; exact Finset.mem_insert_self _ _
        exact Finset.disjoint_left.mp hdisj_12 hm1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
     fun h => by
        have hm1 : B2b ∈ ({B1a, B1b} : Finset (Finset ℕ)) := by
          rw [h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact Finset.disjoint_left.mp hdisj_12 hm1 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hBE_ne_1 : BE ≠ B1a ∧ BE ≠ B1b :=
    ⟨fun h => hx1_not_BE (h ▸ (Finset.mem_filter.mp hx1_B1a).1),
     fun h => hx1_not_BE (h ▸ (Finset.mem_filter.mp hx1_B1b).1)⟩
  have hBE_ne_2 : BE ≠ B2a ∧ BE ≠ B2b :=
    ⟨fun h => hx2_not_BE (h ▸ (Finset.mem_filter.mp hx2_B2a).1),
     fun h => hx2_not_BE (h ▸ (Finset.mem_filter.mp hx2_B2b).1)⟩
  have hd_N1_N2 : Disjoint N1 N2 := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_union.mp hz1 with h1a | h1b <;> rcases Finset.mem_union.mp hz2 with h2a | h2b
    · exact Finset.disjoint_left.mp (hm0_disj B1a (Finset.mem_filter.mp hB1aF2).1 B2a
        (Finset.mem_filter.mp hB2aF2).1 (hB1_zero B2a hB2aF2 hB2a_ne_1.1 hB2a_ne_1.2).1)
        (Finset.erase_subset _ _ h1a) (Finset.erase_subset _ _ h2a)
    · exact Finset.disjoint_left.mp (hm0_disj B1a (Finset.mem_filter.mp hB1aF2).1 B2b
        (Finset.mem_filter.mp hB2bF2).1 (hB1_zero B2b hB2bF2 hB2b_ne_1.1 hB2b_ne_1.2).1)
        (Finset.erase_subset _ _ h1a) (Finset.erase_subset _ _ h2b)
    · exact Finset.disjoint_left.mp (hm0_disj B1b (Finset.mem_filter.mp hB1bF2).1 B2a
        (Finset.mem_filter.mp hB2aF2).1 (hB1_zero B2a hB2aF2 hB2a_ne_1.1 hB2a_ne_1.2).2)
        (Finset.erase_subset _ _ h1b) (Finset.erase_subset _ _ h2a)
    · exact Finset.disjoint_left.mp (hm0_disj B1b (Finset.mem_filter.mp hB1bF2).1 B2b
        (Finset.mem_filter.mp hB2bF2).1 (hB1_zero B2b hB2bF2 hB2b_ne_1.1 hB2b_ne_1.2).2)
        (Finset.erase_subset _ _ h1b) (Finset.erase_subset _ _ h2b)
  have hd_N12_N3 : Disjoint (N1 ∪ N2) N3 := by
    rw [Finset.disjoint_left]
    intro z hz12 hz3
    rcases Finset.mem_union.mp hz12 with hz1 | hz2
    · rcases Finset.mem_union.mp hz1 with h1a | h1b
      · exact Finset.disjoint_left.mp (hm0_disj B1a (Finset.mem_filter.mp hB1aF2).1 BE hBEF
          (hB1_zero BE hBEF2 hBE_ne_1.1 hBE_ne_1.2).1) (Finset.erase_subset _ _ h1a) hz3
      · exact Finset.disjoint_left.mp (hm0_disj B1b (Finset.mem_filter.mp hB1bF2).1 BE hBEF
          (hB1_zero BE hBEF2 hBE_ne_1.1 hBE_ne_1.2).2) (Finset.erase_subset _ _ h1b) hz3
    · rcases Finset.mem_union.mp hz2 with h2a | h2b
      · exact Finset.disjoint_left.mp (hm0_disj B2a (Finset.mem_filter.mp hB2aF2).1 BE hBEF
          (hB2_zero BE hBEF2 hBE_ne_2.1 hBE_ne_2.2).1) (Finset.erase_subset _ _ h2a) hz3
      · exact Finset.disjoint_left.mp (hm0_disj B2b (Finset.mem_filter.mp hB2bF2).1 BE hBEF
          (hB2_zero BE hBEF2 hBE_ne_2.1 hBE_ne_2.2).2) (Finset.erase_subset _ _ h2b) hz3
  have hd_E_N123 : Disjoint (edgeDeg4 F E) ((N1 ∪ N2) ∪ N3) := by
    rw [Finset.disjoint_left]
    intro z hzE hzN
    rcases Finset.mem_union.mp hzN with hz12 | hz3
    · rcases Finset.mem_union.mp hz12 with hz1 | hz2
      · have hzx1 : z ≠ x1 ∧ ∃ B ∈ (edgesK4Two F), z ∈ edgeDeg4 F B ∧ x1 ∈ B := by
          rcases Finset.mem_union.mp hz1 with h1a | h1b
          · exact ⟨(Finset.mem_erase.mp h1a).1, B1a, hB1aF2, (Finset.mem_erase.mp h1a).2,
              (Finset.mem_filter.mp hx1_B1a).1⟩
          · exact ⟨(Finset.mem_erase.mp h1b).1, B1b, hB1bF2, (Finset.mem_erase.mp h1b).2,
              (Finset.mem_filter.mp hx1_B1b).1⟩
        rcases hzx1 with ⟨hne, B, hBF2, hzB, hx1B⟩
        have hzV4 : z ∈ deg4Set F := Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨E, (Finset.mem_filter.mp hEF4).1, (Finset.mem_filter.mp hzE).1⟩,
            (Finset.mem_filter.mp hzE).2⟩
        have hc1 := hc_X2_eq1 x1 hx1 z (Finset.mem_erase.mpr ⟨hne, hzV4⟩)
        have hEB_ne : E ≠ B := fun h =>
          Finset.disjoint_left.mp hF24_disj hBF2 (h ▸ hEF4)
        have hsub2 : ({E, B} : Finset (Finset ℕ)) ⊆ F.filter (fun A => x1 ∈ A ∧ z ∈ A) := by
          intro Y hY; simp only [Finset.mem_insert, Finset.mem_singleton] at hY
          rcases hY with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hEF4).1, hx1E, (Finset.mem_filter.mp hzE).1⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hBF2).1, hx1B, (Finset.mem_filter.mp hzB).1⟩
        have hge2 : 2 ≤ c x1 z := (Finset.card_pair hEB_ne) ▸ Finset.card_le_card hsub2
        omega
      · have hzx2 : z ≠ x2 ∧ ∃ B ∈ (edgesK4Two F), z ∈ edgeDeg4 F B ∧ x2 ∈ B := by
          rcases Finset.mem_union.mp hz2 with h2a | h2b
          · exact ⟨(Finset.mem_erase.mp h2a).1, B2a, hB2aF2, (Finset.mem_erase.mp h2a).2,
              (Finset.mem_filter.mp hx2_B2a).1⟩
          · exact ⟨(Finset.mem_erase.mp h2b).1, B2b, hB2bF2, (Finset.mem_erase.mp h2b).2,
              (Finset.mem_filter.mp hx2_B2b).1⟩
        rcases hzx2 with ⟨hne, B, hBF2, hzB, hx2B⟩
        have hzV4 : z ∈ deg4Set F := Finset.mem_filter.mpr
          ⟨Finset.mem_biUnion.mpr ⟨E, (Finset.mem_filter.mp hEF4).1, (Finset.mem_filter.mp hzE).1⟩,
            (Finset.mem_filter.mp hzE).2⟩
        have hc1 := hc_X2_eq1 x2 hx2 z (Finset.mem_erase.mpr ⟨hne, hzV4⟩)
        have hEB_ne : E ≠ B := fun h =>
          Finset.disjoint_left.mp hF24_disj hBF2 (h ▸ hEF4)
        have hsub2 : ({E, B} : Finset (Finset ℕ)) ⊆ F.filter (fun A => x2 ∈ A ∧ z ∈ A) := by
          intro Y hY; simp only [Finset.mem_insert, Finset.mem_singleton] at hY
          rcases hY with rfl | rfl
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hEF4).1, hx2E, (Finset.mem_filter.mp hzE).1⟩
          · exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hBF2).1, hx2B, (Finset.mem_filter.mp hzB).1⟩
        have hge2 : 2 ≤ c x2 z := (Finset.card_pair hEB_ne) ▸ Finset.card_le_card hsub2
        omega
    · exact Finset.disjoint_left.mp
        (hm0_disj E (Finset.mem_filter.mp hEF4).1 BE hBEF hm_EBE_0) hzE hz3
  have hsub_V4 : edgeDeg4 F E ∪ ((N1 ∪ N2) ∪ N3) ⊆ deg4Set F := by
    have he4_sub : ∀ Y ∈ F, edgeDeg4 F Y ⊆ deg4Set F := by
      intro Y hY z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨Y, hY, (Finset.mem_filter.mp hz).1⟩,
        (Finset.mem_filter.mp hz).2⟩
    refine Finset.union_subset (he4_sub E (Finset.mem_filter.mp hEF4).1) (Finset.union_subset (Finset.union_subset ?_ ?_) (he4_sub BE hBEF))
    · exact Finset.union_subset ((Finset.erase_subset _ _).trans (he4_sub B1a (Finset.mem_filter.mp hB1aF2).1))
        ((Finset.erase_subset _ _).trans (he4_sub B1b (Finset.mem_filter.mp hB1bF2).1))
    · exact Finset.union_subset ((Finset.erase_subset _ _).trans (he4_sub B2a (Finset.mem_filter.mp hB2aF2).1))
        ((Finset.erase_subset _ _).trans (he4_sub B2b (Finset.mem_filter.mp hB2bF2).1))
  have hcard_10 : (edgeDeg4 F E ∪ ((N1 ∪ N2) ∪ N3)).card = 10 := by
    rw [Finset.card_union_of_disjoint hd_E_N123, Finset.card_union_of_disjoint hd_N12_N3,
      Finset.card_union_of_disjoint hd_N1_N2, (Finset.mem_filter.mp hEF4).2,
      hN1_card, hN2_card, hN3_card]
  have hle_9 := Finset.card_le_card hsub_V4
  omega

/-- Tightened vertex-degree bounds at `|V(F)| = 19` after computer-free elimination of both
`n4 = 5` and `n4 = 9`: `6 ≤ n4 ≤ 8`, `3 ≤ n2 ≤ 5`, and `6 ≤ n3 ≤ 10`. -/
theorem card_twelve_five_v19_tightened_n4_le_eight {F : Finset (Finset ℕ)}
    (hF : IsErdosLovaszFamily 5 F) (h12 : F.card = 12)
    (hv19 : (F.biUnion id).card = 19) :
    let V := F.biUnion id
    let n2 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 2)).card
    let n3 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 3)).card
    let n4 := (V.filter (fun v => (F.filter (v ∈ ·)).card = 4)).card
    6 ≤ n4 ∧ n4 ≤ 8 ∧ 3 ≤ n2 ∧ n2 ≤ 5 ∧ 6 ≤ n3 ∧ n3 ≤ 10 ∧
      n2 + 3 = n4 ∧ n3 + 2 * n4 = 22 := by
  intro V n2 n3 n4
  have hprev := card_twelve_five_v19_tightened_n4_ge_six hF h12 hv19
  have hne9 := card_twelve_five_v19_n4_ne_nine hF h12 hv19
  dsimp only [V, n2, n3, n4] at hprev hne9 ⊢
  omega

#print axioms erdosLovasz_five_deg2_edge_deg3_inter_eq_singleton
#print axioms erdosLovasz_five_deg2_edge_deg4_cooccur_le_two
#print axioms card_twelve_five_v19_n4_ne_nine
#print axioms card_twelve_five_v19_tightened_n4_le_eight

end Erdos21
end
