import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace Arxiv.«1609.08688»

def lt₂ {α : Type*} [LT α] (a b : Fin 3 → α) : Prop :=
  ∃ (i j : Fin 3), i ≠ j ∧ a i < b i ∧ a j < b j

local infix:50 " <₂ " =>
  lt₂

private theorem not_lt₂_of_exists {α : Type*} [LinearOrder α] {a b : Fin 3 → α}
    (i j : Fin 3) (hij : i ≠ j) (hi : b i ≤ a i) (hj : b j ≤ a j) :
    ¬a <₂ b := by
  rintro ⟨k, l, hkl, hk, hl⟩
  have hki : k ≠ i := fun h => not_lt.2 hi (h ▸ hk)
  have hkj : k ≠ j := fun h => not_lt.2 hj (h ▸ hk)
  have hli : l = i ∨ l = j := by omega
  rcases hli with rfl | rfl
  · exact not_lt.2 hi hl
  · exact not_lt.2 hj hl

def IsIncreasing₂ {α : Type*} [LT α] (s : List (Fin 3 → α)) : Prop := s.Pairwise lt₂

noncomputable def maximalLength (n : ℕ) : ℕ :=
  sSup { List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasing₂ s) }

local notation "F" =>
  maximalLength

private lemma length_set_nonempty (n : ℕ) :
    ({ List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (_ : IsIncreasing₂ s) } :
      Set ℕ).Nonempty :=
  ⟨0, [], by simp, List.Pairwise.nil, rfl⟩

private lemma exists_pair_of_mem_Icc {s : List (Fin 3 → ℕ)} {n : ℕ}
    (hs₁ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) (hs₂ : n ^ 2 < s.length) :
    ∃ (i j : Fin s.length), i ≠ j ∧ s[i] 0 = s[j] 0 ∧ s[i] 1 = s[j] 1 := by
  classical
  let f : Fin s.length → ℕ × ℕ := fun k => (s[k] 0, s[k] 1)
  let t : Finset (ℕ × ℕ) := Finset.Icc 1 n ×ˢ Finset.Icc 1 n
  have ht_card : t.card < (Finset.univ : Finset (Fin s.length)).card := by
    simp only [t, Finset.card_univ, Fintype.card_fin, Finset.card_product,
      Nat.card_Icc, Nat.add_sub_cancel, ← sq]
    exact hs₂
  have hf : ∀ k ∈ (Finset.univ : Finset (Fin s.length)), f k ∈ t := by
    intro k _
    have hmem : s[k] ∈ s := List.getElem_mem k.isLt
    have h0 := hs₁ _ hmem ⟨0, rfl⟩
    have h1 := hs₁ _ hmem ⟨1, rfl⟩
    rw [Set.mem_Icc] at h0 h1
    simp only [t, f, Finset.mem_product, Finset.mem_Icc]
    exact ⟨h0, h1⟩
  obtain ⟨i, _, j, _, hij, hfij⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to ht_card hf
  exact ⟨i, j, hij, congrArg Prod.fst hfij, congrArg Prod.snd hfij⟩

private lemma length_set_bddAbove (n : ℕ) :
    BddAbove ({ List.length s | (s) (_ : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n)
      (_ : IsIncreasing₂ s) } : Set ℕ) := by
  refine ⟨n ^ 2, ?_⟩
  rintro _ ⟨s, hs_range, hs_inc, rfl⟩
  by_contra hle
  have hs_length : n ^ 2 < s.length := Nat.lt_of_not_ge hle
  obtain ⟨i, j, hij, h0, h1⟩ := exists_pair_of_mem_Icc hs_range hs_length
  rcases lt_or_gt_of_ne hij with hij | hji
  · exact (not_lt₂_of_exists 0 1 Fin.zero_ne_one h0.ge h1.ge)
      (List.pairwise_iff_get.1 hs_inc i j hij)
  · exact (not_lt₂_of_exists 0 1 Fin.zero_ne_one h0.le h1.le)
      (List.pairwise_iff_get.1 hs_inc j i hji)

private lemma exists_attaining (n : ℕ) :
    ∃ s : List (Fin 3 → ℕ),
      (∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n) ∧ IsIncreasing₂ s ∧ s.length = F n := by
  have hmem := Nat.sSup_mem (length_set_nonempty n) (length_set_bddAbove n)
  rcases hmem with ⟨s, hs1, hs2, hs3⟩
  exact ⟨s, hs1, hs2, hs3⟩

private lemma maximalLength_mono {n m : ℕ} (hnm : n ≤ m) : F n ≤ F m := by
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_attaining n
  rw [← hs3, maximalLength]
  refine le_csSup (length_set_bddAbove m) ⟨s, ?_, hs2, rfl⟩
  intro a ha
  exact subset_trans (hs1 a ha) (Set.Icc_subset_Icc_right hnm)

private lemma one_le_maximalLength {n : ℕ} (hn : 1 ≤ n) : 1 ≤ F n := by
  rw [maximalLength]
  refine le_csSup (length_set_bddAbove n) ⟨[fun _ => 1], ?_, by simp [IsIncreasing₂], rfl⟩
  intro a ha
  rw [List.mem_singleton] at ha
  subst ha
  rintro _ ⟨i, rfl⟩
  exact ⟨le_rfl, hn⟩

private def prodSeq (m : ℕ) (s t : List (Fin 3 → ℕ)) : List (Fin 3 → ℕ) :=
  s.flatMap fun a => t.map fun b i => (a i - 1) * m + b i

private lemma prodSeq_length (m : ℕ) (s t : List (Fin 3 → ℕ)) :
    (prodSeq m s t).length = s.length * t.length := by
  unfold prodSeq
  induction s with
  | nil => simp
  | cons a s ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, ih]
    ring

private lemma prodSeq_range {n m : ℕ} {s t : List (Fin 3 → ℕ)}
    (hs : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n)
    (ht : ∀ b ∈ t, Set.range b ⊆ Set.Icc 1 m) :
    ∀ c ∈ prodSeq m s t, Set.range c ⊆ Set.Icc 1 (n * m) := by
  intro c hc
  simp only [prodSeq, List.mem_flatMap, List.mem_map] at hc
  rcases hc with ⟨a, ha, b, hb, rfl⟩
  rintro _ ⟨i, rfl⟩
  have hai := hs a ha ⟨i, rfl⟩
  have hbi := ht b hb ⟨i, rfl⟩
  rw [Set.mem_Icc] at hai hbi ⊢
  refine ⟨le_trans hbi.1 (Nat.le_add_left _ _), ?_⟩
  have heq : a i - 1 + 1 = a i := Nat.sub_add_cancel hai.1
  calc (a i - 1) * m + b i ≤ (a i - 1) * m + m := Nat.add_le_add_left hbi.2 _
    _ = (a i - 1 + 1) * m := by ring
    _ = a i * m := by rw [heq]
    _ ≤ n * m := Nat.mul_le_mul_right m hai.2

private lemma prodSeq_increasing {n m : ℕ} {s t : List (Fin 3 → ℕ)}
    (hs_range : ∀ a ∈ s, Set.range a ⊆ Set.Icc 1 n)
    (ht_range : ∀ b ∈ t, Set.range b ⊆ Set.Icc 1 m)
    (hs : IsIncreasing₂ s) (ht : IsIncreasing₂ t) :
    IsIncreasing₂ (prodSeq m s t) := by
  unfold IsIncreasing₂ at hs ht ⊢
  unfold prodSeq
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.pairwise_cons] at hs
    have hs_sub : ∀ a' ∈ s, Set.range a' ⊆ Set.Icc 1 n := fun a' ha' =>
      hs_range a' (List.mem_cons_of_mem a ha')
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨?_, ih hs_sub hs.2, ?_⟩
    · rw [List.pairwise_map]
      refine ht.imp ?_
      rintro b₁ b₂ ⟨i, j, hij, hi, hj⟩
      exact ⟨i, j, hij, Nat.add_lt_add_left hi _, Nat.add_lt_add_left hj _⟩
    · intro u hu v hv
      rw [List.mem_map] at hu
      rcases hu with ⟨b₁, hb₁, rfl⟩
      rw [List.mem_flatMap] at hv
      rcases hv with ⟨a₂, ha₂, hv⟩
      rw [List.mem_map] at hv
      rcases hv with ⟨b₂, hb₂, rfl⟩
      obtain ⟨i, j, hij, hi, hj⟩ := hs.1 a₂ ha₂
      have hai : 1 ≤ a i := (hs_range a List.mem_cons_self ⟨i, rfl⟩).1
      have haj : 1 ≤ a j := (hs_range a List.mem_cons_self ⟨j, rfl⟩).1
      have hb1i := ht_range b₁ hb₁ ⟨i, rfl⟩
      have hb1j := ht_range b₁ hb₁ ⟨j, rfl⟩
      have hb2i := ht_range b₂ hb₂ ⟨i, rfl⟩
      have hb2j := ht_range b₂ hb₂ ⟨j, rfl⟩
      rw [Set.mem_Icc] at hb1i hb1j hb2i hb2j
      have heqi : a i - 1 + 1 = a i := Nat.sub_add_cancel hai
      have heqj : a j - 1 + 1 = a j := Nat.sub_add_cancel haj
      refine ⟨i, j, hij, ?_, ?_⟩
      · calc (a i - 1) * m + b₁ i ≤ (a i - 1) * m + m := Nat.add_le_add_left hb1i.2 _
          _ = (a i - 1 + 1) * m := by ring
          _ = a i * m := by rw [heqi]
          _ ≤ (a₂ i - 1) * m := Nat.mul_le_mul_right m (by omega)
          _ < (a₂ i - 1) * m + b₂ i := Nat.lt_add_of_pos_right (by omega)
      · calc (a j - 1) * m + b₁ j ≤ (a j - 1) * m + m := Nat.add_le_add_left hb1j.2 _
          _ = (a j - 1 + 1) * m := by ring
          _ = a j * m := by rw [heqj]
          _ ≤ (a₂ j - 1) * m := Nat.mul_le_mul_right m (by omega)
          _ < (a₂ j - 1) * m + b₂ j := Nat.lt_add_of_pos_right (by omega)

private lemma maximalLength_mul_le (n m : ℕ) : F n * F m ≤ F (n * m) := by
  obtain ⟨s, hs1, hs2, hs3⟩ := exists_attaining n
  obtain ⟨t, ht1, ht2, ht3⟩ := exists_attaining m
  rw [← hs3, ← ht3, ← prodSeq_length m s t, maximalLength]
  exact le_csSup (length_set_bddAbove (n * m))
    ⟨prodSeq m s t, prodSeq_range hs1 ht1, prodSeq_increasing hs1 ht1 hs2 ht2, rfl⟩

private lemma maximalLength_pow_le (n k : ℕ) : (F n) ^ k ≤ F (n ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    exact one_le_maximalLength le_rfl
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (Nat.mul_le_mul_right (F n) ih) (maximalLength_mul_le (n ^ k) n)

private lemma self_le_pow_of_gt_one {n : ℕ} (hn : 1 < n) (k : ℕ) : k ≤ n ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : 1 ≤ n ^ k := Nat.one_le_pow k n (by omega)
    calc k + 1 ≤ n ^ k + n ^ k := by omega
      _ = n ^ k * 2 := by ring
      _ ≤ n ^ k * n := Nat.mul_le_mul_left _ (by omega)

theorem maximalLength_pow {n : ℕ} {e : ℝ} (hn : 1 < n) (h : F n = (n : ℝ) ^ e) :
    ∃ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ e ≤ F m := by
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨n ^ N, self_le_pow_of_gt_one hn N, ?_⟩
  have h1 : ((n ^ N : ℕ) : ℝ) ^ e = ((n : ℝ) ^ e) ^ N := by
    rw [Nat.cast_pow, ← Real.rpow_natCast ((n : ℝ) ^ e) N,
      ← Real.rpow_mul (Nat.cast_nonneg n), mul_comm, Real.rpow_mul (Nat.cast_nonneg n),
      Real.rpow_natCast]
  rw [h1, ← h]
  exact_mod_cast maximalLength_pow_le n N

theorem maximalLength_pow_eventually {n : ℕ} {e : ℝ} (hn : 1 < n) (h : F n = (n : ℝ) ^ e)
    {b : ℝ} (hb : b < e) :
    ∀ᶠ m : ℕ in Filter.atTop, (m : ℝ) ^ b ≤ F m := by
  rw [Filter.eventually_atTop]
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hFn1 : (1 : ℝ) ≤ (F n : ℝ) := by exact_mod_cast one_le_maximalLength (by omega : 1 ≤ n)
  have he_nonneg : 0 ≤ e := by
    by_contra he_neg
    have hneg : e < 0 := not_le.mp he_neg
    have hlt : (n : ℝ) ^ e < 1 := Real.rpow_lt_one_of_one_lt_of_neg hn1 hneg
    linarith [h]
  by_cases hb0 : b ≤ 0
  · refine ⟨1, fun m hm => ?_⟩
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hmb : (m : ℝ) ^ b ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm1 hb0
    have hFm : (1 : ℝ) ≤ (F m : ℝ) := by exact_mod_cast one_le_maximalLength hm
    exact le_trans hmb hFm
  · have hb_pos : 0 < b := not_le.mp hb0
    let K : ℕ := ⌈b / (e - b)⌉₊ + 1
    refine ⟨n ^ K, fun m hm => ?_⟩
    have hm_pos : m ≠ 0 := by
      have : 1 ≤ n ^ K := Nat.one_le_pow K n (by omega)
      omega
    let k : ℕ := Nat.log n m
    have hKk : K ≤ k := Nat.le_log_of_pow_le hn hm
    have hnk_le : n ^ k ≤ m := Nat.pow_log_le_self n hm_pos
    have hm_lt : m < n ^ (k + 1) := Nat.lt_pow_succ_log_self hn m
    have hmb_le : (m : ℝ) ^ b ≤ (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) * b) := by
      calc (m : ℝ) ^ b ≤ ((n ^ (k + 1) : ℕ) : ℝ) ^ b :=
            Real.rpow_le_rpow (Nat.cast_nonneg m) (by exact_mod_cast hm_lt.le) hb_pos.le
        _ = ((n : ℝ) ^ (k + 1)) ^ b := by rw [Nat.cast_pow]
        _ = (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) * b) := by
            rw [← Real.rpow_natCast (n : ℝ) (k + 1), ← Real.rpow_mul (Nat.cast_nonneg n)]
    have hexp : ((k + 1 : ℕ) : ℝ) * b ≤ (k : ℝ) * e := by
      have hdiff : 0 < e - b := sub_pos.mpr hb
      have hceil : b / (e - b) ≤ (K : ℝ) := by
        have hc : b / (e - b) ≤ (⌈b / (e - b)⌉₊ : ℝ) := Nat.le_ceil _
        have hK_ge : (⌈b / (e - b)⌉₊ : ℝ) ≤ (K : ℝ) := by exact_mod_cast Nat.le_succ _
        exact le_trans hc hK_ge
      have hkR : (K : ℝ) ≤ (k : ℝ) := by exact_mod_cast hKk
      have hbe : b ≤ (k : ℝ) * (e - b) :=
        (div_le_iff₀ hdiff).mp (le_trans hceil hkR)
      push_cast
      linarith
    have hpow_le : (n : ℝ) ^ (((k + 1 : ℕ) : ℝ) * b) ≤ (n : ℝ) ^ ((k : ℝ) * e) :=
      Real.rpow_le_rpow_of_exponent_le hn1.le hexp
    have hke : (n : ℝ) ^ ((k : ℝ) * e) = (F n : ℝ) ^ k := by
      rw [mul_comm, Real.rpow_mul (Nat.cast_nonneg n), Real.rpow_natCast, ← h]
    have hFnk : (F n : ℝ) ^ k ≤ (F (n ^ k) : ℝ) := by exact_mod_cast maximalLength_pow_le n k
    have hFmono : (F (n ^ k) : ℝ) ≤ (F m : ℝ) := by exact_mod_cast maximalLength_mono hnk_le
    linarith

end Arxiv.«1609.08688»
