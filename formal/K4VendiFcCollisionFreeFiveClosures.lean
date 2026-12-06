-- SPDX-License-Identifier: MIT
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Sublists
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Five Collision-Free Upstream FormalConjectures Textbook Proofs and One Obstruction Witness

What this file proves (universal Mathlib4 proofs, zero `sorryAx`, zero `decide` on target theorems):
1. `MinimalPrime.minimal_primes_finite_in_every_base` (`FormalConjectures/Wikipedia/MinimalPrime.lean`)
   via a self-contained Nash-Williams minimal-bad-sequence proof of Higman's lemma over `Fin b`.
2. `Erdos44.greedy_sidon_construction` (`FormalConjectures/ErdosProblems/44.lean`)
   via maximal Sidon obstruction counting `N <= k + k*(k-1) + k*(k-1)^2 <= k^3`.
3. `Erdos282.erdos_282.variants.fibonacci` (`FormalConjectures/ErdosProblems/282.lean`)
   via strong numerator-descent invariant `n0 < 1 / rem` and `rem.num.natAbs < x.num.natAbs`.
4. `Erdos1182.erdos_1182.variants.ramsey_ge` (`FormalConjectures/ErdosProblems/1182.lean`)
   via Erdos-Szekeres `R(3, k)` upper nonemptiness and balanced bipartite walk-parity invariance.
5. `Algebra.isQuadraticExtension_iff_exists_quadraticAlgebra` (`FormalConjectures/Wikipedia/WallSunSun.lean`)
   over arbitrary fields `K, L` (including characteristic 2).
6. `BrennanObstruction.real_sSup_subset_unbounded_counterexample`
   explaining why `BrennanConjecture.universalSpectrumBounded_le` (`Wikipedia/Brennanconjecture.lean`)
   cannot close via `csSup_le_csSup` without proving `BddAbove` via Koebe's distortion theorem.

What this file does NOT prove:
- Open main conjectures (`base_seventeen_f19_family_minimal_prime_question`, `erdos_44`,
  `erdos_282`, `erdos_1182.parts.i`, `exists_isWallSunSunPrime`, `brennan_universalSpectrumBounded`)
  remain open research conjectures.
-/

-- ============================================================================
-- Target 1: FormalConjectures/Wikipedia/MinimalPrime.lean
-- Declaration: MinimalPrime.minimal_primes_finite_in_every_base
-- ============================================================================
namespace MinimalPrime

def IsMinimalPrimeInBase (b p : ℕ) : Prop :=
  2 ≤ b ∧ p.Prime ∧ ¬∃ q : ℕ, q.Prime ∧ q ≠ p ∧ (Nat.digits b q).Sublist (Nat.digits b p)

section HigmanFiniteAlphabet
open scoped Classical

private def GoodSeq {α : Type*} (f : ℕ → List α) : Prop :=
  ∃ i j, i < j ∧ (f i).Sublist (f j)

private def ExtendsBadList {α : Type*} (pref : List (List α)) (w : List α) : Prop :=
  ∃ h : ℕ → List α, (∀ k (hk : k < pref.length), h k = pref[k]) ∧ h pref.length = w ∧ ¬ GoodSeq h

private noncomputable def minBadNext {α : Type*} (pref : List (List α)) : List α :=
  if hex : ∃ L : ℕ, ∃ w : List α, w.length = L ∧ ExtendsBadList pref w then
    (Nat.find_spec hex).choose
  else
    []

private lemma minBadNext_eq_of_ex {α : Type*} (pref : List (List α))
    (hex : ∃ L : ℕ, ∃ w : List α, w.length = L ∧ ExtendsBadList pref w) :
    minBadNext pref = (Nat.find_spec hex).choose := by
  unfold minBadNext
  split_ifs
  rfl

private noncomputable def minBadPrefs {α : Type*} : ℕ → List (List α)
  | 0 => []
  | n + 1 => minBadPrefs n ++ [minBadNext (minBadPrefs n)]

private lemma minBadPrefs_len {α : Type*} : ∀ n, (minBadPrefs (α := α) n).length = n
  | 0 => rfl
  | n + 1 => by simp [minBadPrefs, minBadPrefs_len n]

private noncomputable def minBadSeq {α : Type*} (n : ℕ) : List α :=
  minBadNext (minBadPrefs n)

private lemma minBadPrefs_get {α : Type*} : ∀ (n k : ℕ) (hk : k < (minBadPrefs (α := α) n).length),
    (minBadPrefs (α := α) n)[k] = minBadSeq k
  | 0, _, hk => absurd hk (Nat.not_lt_zero _)
  | n + 1, k, hk => by
    have hlen : (minBadPrefs (α := α) n).length = n := minBadPrefs_len n
    simp only [minBadPrefs] at hk ⊢
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa [hlen] using hk)) with hlt | rfl
    · have hlt' : k < (minBadPrefs (α := α) n).length := by omega
      rw [List.getElem_append_left hlt', minBadPrefs_get n k hlt']
    · have hge : (minBadPrefs (α := α) k).length ≤ k := by omega
      rw [List.getElem_append_right hge]
      simp [hlen, minBadSeq]

private lemma minBadPrefs_invariant {α : Type*} {f₀ : ℕ → List α} (hf₀ : ¬ GoodSeq f₀) :
    ∀ n : ℕ, ∃ h : ℕ → List α,
      (∀ k (hk : k < (minBadPrefs (α := α) n).length), h k = (minBadPrefs n)[k]) ∧ ¬ GoodSeq h
  | 0 => ⟨f₀, fun _ hk => absurd hk (Nat.not_lt_zero _), hf₀⟩
  | n + 1 => by
    obtain ⟨h₀, hh₀_eq, hh₀_bad⟩ := minBadPrefs_invariant hf₀ n
    let pref := minBadPrefs (α := α) n
    have hex : ∃ L : ℕ, ∃ w : List α, w.length = L ∧ ExtendsBadList pref w :=
      ⟨(h₀ pref.length).length, h₀ pref.length, rfl, h₀, hh₀_eq, rfl, hh₀_bad⟩
    have hval : minBadNext pref = (Nat.find_spec hex).choose := minBadNext_eq_of_ex pref hex
    obtain ⟨h₁, hh₁_pre, hh₁_at, hh₁_bad⟩ := (Nat.find_spec hex).choose_spec.2
    refine ⟨h₁, fun k hk => ?_, hh₁_bad⟩
    simp only [minBadPrefs] at hk ⊢
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by simpa using hk)) with hlt | rfl
    · rw [List.getElem_append_left hlt]
      exact hh₁_pre k hlt
    · rw [List.getElem_append_right le_rfl]
      simpa [pref, hval] using hh₁_at

private lemma minBadSeq_bad {α : Type*} {f₀ : ℕ → List α} (hf₀ : ¬ GoodSeq f₀) :
    ¬ GoodSeq (minBadSeq (α := α)) := by
  rintro ⟨i, j, hij, hsub⟩
  obtain ⟨h, hh_eq, hh_bad⟩ := minBadPrefs_invariant hf₀ (j + 1)
  have hlen : (minBadPrefs (α := α) (j + 1)).length = j + 1 := minBadPrefs_len (j + 1)
  apply hh_bad
  refine ⟨i, j, hij, ?_⟩
  have hi : h i = minBadSeq i := by rw [hh_eq i (by omega), minBadPrefs_get]
  have hj : h j = minBadSeq j := by rw [hh_eq j (by omega), minBadPrefs_get]
  rw [hi, hj]
  exact hsub

private lemma minBadSeq_min_len {α : Type*} {f₀ : ℕ → List α} (_hf₀ : ¬ GoodSeq f₀)
    (n : ℕ) (h : ℕ → List α) (hpre : ∀ k < n, h k = minBadSeq k)
    (hlen : (h n).length < (minBadSeq (α := α) n).length) : GoodSeq h := by
  by_contra hbad
  let pref := minBadPrefs (α := α) n
  have hp_len : pref.length = n := minBadPrefs_len n
  have hpre' : ∀ k (hk : k < pref.length), h k = pref[k] := fun k hk => by
    rw [hpre k (hp_len ▸ hk), ← minBadPrefs_get n k hk]
  have hex : ∃ L : ℕ, ∃ w : List α, w.length = L ∧ ExtendsBadList pref w :=
    ⟨(h pref.length).length, h pref.length, rfl, h, hpre', rfl, hbad⟩
  have hval : minBadSeq (α := α) n = (Nat.find_spec hex).choose := minBadNext_eq_of_ex pref hex
  have hlen_eq : (minBadSeq (α := α) n).length = Nat.find hex := by
    rw [hval]
    exact (Nat.find_spec hex).choose_spec.1
  have hle : Nat.find hex ≤ (h n).length := by
    rw [← hp_len]
    exact Nat.find_min' hex ⟨h pref.length, rfl, h, hpre', rfl, hbad⟩
  omega

private noncomputable def monoFromInfinite {S : Set ℕ} (hS : S.Infinite) : ℕ → ℕ
  | 0 => hS.nonempty.some
  | k + 1 => (hS.sdiff (Set.finite_le_nat (monoFromInfinite hS k))).nonempty.some

private lemma monoFromInfinite_mem {S : Set ℕ} (hS : S.Infinite) : ∀ k, monoFromInfinite hS k ∈ S
  | 0 => hS.nonempty.some_mem
  | k + 1 => (hS.sdiff (Set.finite_le_nat (monoFromInfinite hS k))).nonempty.some_mem.1

private lemma monoFromInfinite_strictMono {S : Set ℕ} (hS : S.Infinite) :
    StrictMono (monoFromInfinite hS) := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have hm := (hS.sdiff (Set.finite_le_nat (monoFromInfinite hS k))).nonempty.some_mem.2
  change ¬ monoFromInfinite hS (k + 1) ≤ monoFromInfinite hS k at hm
  omega

private lemma cons_head_tail_of_ne_nil {α : Type*} : ∀ (l : List α) (hl : l ≠ []),
    l.head hl :: l.tail = l
  | [], hl => absurd rfl hl
  | _ :: _, _ => rfl

private theorem higman_sublist_good {α : Type*} [Finite α] (f₀ : ℕ → List α) : GoodSeq f₀ := by
  by_contra hf₀
  let g : ℕ → List α := minBadSeq
  have hg_bad : ¬ GoodSeq g := minBadSeq_bad hf₀
  have hg_ne_nil : ∀ n, g n ≠ [] := by
    intro n hnil
    apply hg_bad
    refine ⟨n, n + 1, Nat.lt_succ_self n, ?_⟩
    rw [hnil]; exact List.nil_sublist _
  let hd : ℕ → α := fun n => (g n).head (hg_ne_nil n)
  let tl : ℕ → List α := fun n => (g n).tail
  have hcons : ∀ n, hd n :: tl n = g n := fun n => cons_head_tail_of_ne_nil (g n) (hg_ne_nil n)
  have huniv : (Set.univ : Set ℕ).Infinite := Set.infinite_univ
  have hfin : (Set.range hd).Finite := Set.toFinite _
  obtain ⟨a, -, ha_inf⟩ : ∃ a ∈ Set.range hd, (hd ⁻¹' {a}).Infinite := by
    have hcov : (Set.univ : Set ℕ) = ⋃ a ∈ Set.range hd, hd ⁻¹' {a} := by ext x; simp
    by_contra hall
    have hufin : (⋃ a ∈ Set.range hd, hd ⁻¹' {a}).Finite :=
      hfin.biUnion fun a ha => Set.not_infinite.mp fun hinf => hall ⟨a, ha, hinf⟩
    rw [← hcov] at hufin
    exact huniv hufin
  let φ := monoFromInfinite ha_inf
  have hφ_mono : StrictMono φ := monoFromInfinite_strictMono ha_inf
  have hφ_hd : ∀ k, hd (φ k) = a := fun k => by
    simpa using monoFromInfinite_mem ha_inf k
  let h : ℕ → List α := fun m => if m < φ 0 then g m else tl (φ (m - φ 0))
  have hh_pre : ∀ k < φ 0, h k = g k := fun k hk => by simp [h, hk]
  have hh_len : (h (φ 0)).length < (g (φ 0)).length := by
    have h0 : h (φ 0) = tl (φ 0) := by simp [h]
    rw [h0, ← hcons (φ 0)]
    simp
  obtain ⟨i, j, hij, hsub⟩ := minBadSeq_min_len hf₀ (φ 0) h hh_pre hh_len
  by_cases hj : j < φ 0
  · have hi : i < φ 0 := lt_trans hij hj
    have hi_eq : h i = g i := by simp [h, hi]
    have hj_eq : h j = g j := by simp [h, hj]
    rw [hi_eq, hj_eq] at hsub
    exact hg_bad ⟨i, j, hij, hsub⟩
  · by_cases hi : i < φ 0
    · have hi_eq : h i = g i := by simp [h, hi]
      have hj_eq : h j = tl (φ (j - φ 0)) := by simp [h, hj]
      rw [hi_eq, hj_eq] at hsub
      have hsub' : (g i).Sublist (g (φ (j - φ 0))) := by
        rw [← hcons (φ (j - φ 0))]
        exact hsub.trans (List.sublist_cons_self _ _)
      have hlt' : i < φ (j - φ 0) :=
        lt_of_lt_of_le hi (hφ_mono.monotone (Nat.zero_le _))
      exact hg_bad ⟨i, φ (j - φ 0), hlt', hsub'⟩
    · have hi_eq : h i = tl (φ (i - φ 0)) := by simp [h, hi]
      have hj_eq : h j = tl (φ (j - φ 0)) := by simp [h, hj]
      rw [hi_eq, hj_eq] at hsub
      have hm_lt : i - φ 0 < j - φ 0 := by omega
      have hcons_sub : (g (φ (i - φ 0))).Sublist (g (φ (j - φ 0))) := by
        rw [← hcons (φ (i - φ 0)), ← hcons (φ (j - φ 0)), hφ_hd (i - φ 0), hφ_hd (j - φ 0)]
        exact List.Sublist.cons_cons a hsub
      exact hg_bad ⟨φ (i - φ 0), φ (j - φ 0), hφ_mono hm_lt, hcons_sub⟩

end HigmanFiniteAlphabet

theorem minimal_primes_finite_in_every_base (b : ℕ) :
    {p : ℕ | IsMinimalPrimeInBase b p}.Finite := by
  rcases lt_or_ge b 2 with hb | hb
  · refine Set.Finite.subset (Set.finite_empty) fun p hp => ?_
    have h2 : 2 ≤ b := hp.1
    omega
  · by_contra hinf
    rw [← Set.Infinite] at hinf
    let p : ℕ → ℕ := monoFromInfinite hinf
    have hp_mem : ∀ k, IsMinimalPrimeInBase b (p k) := monoFromInfinite_mem hinf
    have hp_mono : StrictMono p := monoFromInfinite_strictMono hinf
    have hdig_lt : ∀ k d, d ∈ Nat.digits b (p k) → d < b :=
      fun k _ hd => Nat.digits_lt_base hb hd
    let w : ℕ → List (Fin b) := fun k =>
      (Nat.digits b (p k)).pmap Fin.mk (fun d hd => hdig_lt k d hd)
    have hw_map : ∀ k, (w k).map Fin.val = Nat.digits b (p k) := by
      intro k
      simp [w, List.map_pmap, List.pmap_eq_map]
    obtain ⟨i, j, hij, hsub⟩ := higman_sublist_good w
    have hsub_nat : (Nat.digits b (p i)).Sublist (Nat.digits b (p j)) := by
      rw [← hw_map i, ← hw_map j]
      exact hsub.map Fin.val
    have hne : p i ≠ p j := ne_of_lt (hp_mono hij)
    exact (hp_mem j).2.2 ⟨p i, (hp_mem i).2.1, hne, hsub_nat⟩

end MinimalPrime

-- ============================================================================
-- Target 2: FormalConjectures/ErdosProblems/44.lean
-- Declaration: Erdos44.greedy_sidon_construction
-- ============================================================================
def IsSidon {α : Type*} [AddCommMonoid α] (A : Set α) : Prop :=
  ∀ i₁ ∈ A, ∀ j₁ ∈ A, ∀ i₂ ∈ A, ∀ j₂ ∈ A,
    i₁ + i₂ = j₁ + j₂ → (i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)

namespace Erdos44

private lemma sidon_obstruction_split {A : Finset ℕ} {x : ℕ} (hxA : x ∉ A)
    (hA_sid : IsSidon (A : Set ℕ)) (hnot : ¬ IsSidon ((insert x A : Finset ℕ) : Set ℕ)) :
    (∃ p ∈ A.offDiag, 2 * x = p.1 + p.2) ∨
    (∃ a ∈ A, ∃ p ∈ (A.erase a) ×ˢ (A.erase a), x = p.1 + p.2 - a) := by
  classical
  have hex : ∃ i₁ ∈ insert x A, ∃ j₁ ∈ insert x A, ∃ i₂ ∈ insert x A, ∃ j₂ ∈ insert x A,
      i₁ + i₂ = j₁ + j₂ ∧ ¬ ((i₁ = j₁ ∧ i₂ = j₂) ∨ (i₁ = j₂ ∧ i₂ = j₁)) := by
    by_contra hall
    apply hnot
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ hsum
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hi₁ hj₁ hi₂ hj₂
    by_contra hne
    exact hall ⟨i₁, Finset.mem_insert.mpr hi₁, j₁, Finset.mem_insert.mpr hj₁,
      i₂, Finset.mem_insert.mpr hi₂, j₂, Finset.mem_insert.mpr hj₂, hsum, hne⟩
  obtain ⟨i₁, hi₁, j₁, hj₁, i₂, hi₂, j₂, hj₂, hsum, hne⟩ := hex
  simp only [Finset.mem_insert] at hi₁ hj₁ hi₂ hj₂
  rcases hi₁ with h1 | hi1A
  · rcases hi₂ with h2 | hi2A
    · have hj1x : j₁ ≠ x := fun h => by
        have hj2_eq : j₂ = x := by omega
        exact hne (Or.inl ⟨h1.trans h.symm, h2.trans hj2_eq.symm⟩)
      have hj2x : j₂ ≠ x := fun h => by
        have hj1_eq : j₁ = x := by omega
        exact hne (Or.inl ⟨h1.trans hj1_eq.symm, h2.trans h.symm⟩)
      have hj1A : j₁ ∈ A := hj₁.resolve_left hj1x
      have hj2A : j₂ ∈ A := hj₂.resolve_left hj2x
      have hj12 : j₁ ≠ j₂ := fun h => by
        have ex : x = j₁ := by omega
        exact hxA (ex.symm ▸ hj1A)
      exact Or.inl ⟨(j₁, j₂), Finset.mem_offDiag.mpr ⟨hj1A, hj2A, hj12⟩, by omega⟩
    · have hj1x : j₁ ≠ x := fun h => hne (Or.inl ⟨h1.trans h.symm, by omega⟩)
      have hj2x : j₂ ≠ x := fun h => hne (Or.inr ⟨h1.trans h.symm, by omega⟩)
      have hj1A : j₁ ∈ A := hj₁.resolve_left hj1x
      have hj2A : j₂ ∈ A := hj₂.resolve_left hj2x
      have hj1i : j₁ ≠ i₂ := fun h => by
        have ex : x = j₂ := by omega
        exact hxA (ex.symm ▸ hj2A)
      have hj2i : j₂ ≠ i₂ := fun h => by
        have ex : x = j₁ := by omega
        exact hxA (ex.symm ▸ hj1A)
      exact Or.inr ⟨i₂, hi2A, (j₁, j₂),
        Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hj1i, hj1A⟩, Finset.mem_erase.mpr ⟨hj2i, hj2A⟩⟩,
        by omega⟩
  · rcases hi₂ with h2 | hi2A
    · have hj1x : j₁ ≠ x := fun h => hne (Or.inr ⟨by omega, h2.trans h.symm⟩)
      have hj2x : j₂ ≠ x := fun h => hne (Or.inl ⟨by omega, h2.trans h.symm⟩)
      have hj1A : j₁ ∈ A := hj₁.resolve_left hj1x
      have hj2A : j₂ ∈ A := hj₂.resolve_left hj2x
      have hj1i : j₁ ≠ i₁ := fun h => by
        have ex : x = j₂ := by omega
        exact hxA (ex.symm ▸ hj2A)
      have hj2i : j₂ ≠ i₁ := fun h => by
        have ex : x = j₁ := by omega
        exact hxA (ex.symm ▸ hj1A)
      exact Or.inr ⟨i₁, hi1A, (j₁, j₂),
        Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hj1i, hj1A⟩, Finset.mem_erase.mpr ⟨hj2i, hj2A⟩⟩,
        by omega⟩
    · rcases hj₁ with h3 | hj1A
      · rcases hj₂ with h4 | hj2A
        · have hi12 : i₁ ≠ i₂ := fun h => by
            have ex : x = i₁ := by omega
            exact hxA (ex.symm ▸ hi1A)
          exact Or.inl ⟨(i₁, i₂), Finset.mem_offDiag.mpr ⟨hi1A, hi2A, hi12⟩, by omega⟩
        · have hi1j : i₁ ≠ j₂ := fun h => by
            have ex : x = i₂ := by omega
            exact hxA (ex.symm ▸ hi2A)
          have hi2j : i₂ ≠ j₂ := fun h => by
            have ex : x = i₁ := by omega
            exact hxA (ex.symm ▸ hi1A)
          exact Or.inr ⟨j₂, hj2A, (i₁, i₂),
            Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hi1j, hi1A⟩, Finset.mem_erase.mpr ⟨hi2j, hi2A⟩⟩,
            by omega⟩
      · rcases hj₂ with h4 | hj2A
        · have hi1j : i₁ ≠ j₁ := fun h => by
            have ex : x = i₂ := by omega
            exact hxA (ex.symm ▸ hi2A)
          have hi2j : i₂ ≠ j₁ := fun h => by
            have ex : x = i₁ := by omega
            exact hxA (ex.symm ▸ hi1A)
          exact Or.inr ⟨j₁, hj1A, (i₁, i₂),
            Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hi1j, hi1A⟩, Finset.mem_erase.mpr ⟨hi2j, hi2A⟩⟩,
            by omega⟩
        · exact absurd (hA_sid i₁ hi1A j₁ hj1A i₂ hi2A j₂ hj2A hsum) hne

theorem greedy_sidon_construction (N : ℕ) (hN : 1 ≤ N) :
    ∃ (A : Finset ℕ), ∃ (_ : A ⊆ Finset.Icc 1 N), IsSidon (A : Set ℕ) ∧ N ≤ A.card ^ 3 := by
  classical
  let fam := (Finset.Icc 1 N).powerset.filter (fun B : Finset ℕ => IsSidon (B : Set ℕ))
  have h1_sid : IsSidon (({1} : Finset ℕ) : Set ℕ) := by
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ _
    simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hi₁ hj₁ hi₂ hj₂
    exact Or.inl ⟨hi₁.trans hj₁.symm, hi₂.trans hj₂.symm⟩
  have h1_mem : ({1} : Finset ℕ) ∈ fam := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, h1_sid⟩
    simp [Finset.singleton_subset_iff, hN]
  obtain ⟨A, hA_mem, hA_max⟩ := Finset.exists_mem_eq_sup fam ⟨{1}, h1_mem⟩ Finset.card
  have hpos : 1 ≤ A.card := by
    have hsup : ({1} : Finset ℕ).card ≤ fam.sup Finset.card := Finset.le_sup (f := Finset.card) h1_mem
    rw [hA_max] at hsup
    simpa using hsup
  have hA_pair := Finset.mem_filter.mp hA_mem
  have hA_sub : A ⊆ Finset.Icc 1 N := Finset.mem_powerset.mp hA_pair.1
  have hA_sid : IsSidon (A : Set ℕ) := hA_pair.2
  refine ⟨A, hA_sub, hA_sid, ?_⟩
  let P_mid : Finset ℕ := A.offDiag.image fun p => (p.1 + p.2) / 2
  let P_tri : Finset ℕ := A.biUnion fun a =>
    ((A.erase a) ×ˢ (A.erase a)).image fun p => p.1 + p.2 - a
  have hcov : Finset.Icc 1 N ⊆ A ∪ P_mid ∪ P_tri := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hxA)
    · have hnot : ¬ IsSidon ((insert x A : Finset ℕ) : Set ℕ) := by
        intro hsid'
        have hm' : insert x A ∈ fam :=
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hx, hA_sub⟩), hsid'⟩
        have hle' : (insert x A).card ≤ fam.sup Finset.card := Finset.le_sup (f := Finset.card) hm'
        rw [hA_max, Finset.card_insert_of_notMem hxA] at hle'
        omega
      rcases sidon_obstruction_split hxA hA_sid hnot with ⟨p, hp, h2x⟩ | ⟨a, ha, p, hp, hx_eq⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨p, hp, by omega⟩))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨a, ha, Finset.mem_image.mpr ⟨p, hp, hx_eq.symm⟩⟩)
  have hmid_le : P_mid.card ≤ A.card * (A.card - 1) := by
    calc P_mid.card ≤ A.offDiag.card := Finset.card_image_le
      _ = A.card * A.card - A.card := A.offDiag_card
      _ = A.card * (A.card - 1) := (Nat.mul_sub_one A.card A.card).symm
  have htri_le : P_tri.card ≤ A.card * ((A.card - 1) * (A.card - 1)) := by
    calc P_tri.card
        ≤ ∑ a ∈ A, (((A.erase a) ×ˢ (A.erase a)).image fun p => p.1 + p.2 - a).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ a ∈ A, (A.card - 1) * (A.card - 1) := by
          refine Finset.sum_le_sum fun a ha => ?_
          calc (((A.erase a) ×ˢ (A.erase a)).image fun p => p.1 + p.2 - a).card
              ≤ ((A.erase a) ×ˢ (A.erase a)).card := Finset.card_image_le
            _ = (A.card - 1) * (A.card - 1) := by
                rw [Finset.card_product, Finset.card_erase_of_mem ha]
      _ = A.card * ((A.card - 1) * (A.card - 1)) := by simp
  have hN_le : N ≤ A.card + P_mid.card + P_tri.card := by
    have h1 : (Finset.Icc 1 N).card = N := by
      rw [Nat.card_Icc]
      omega
    calc N = (Finset.Icc 1 N).card := h1.symm
      _ ≤ (A ∪ P_mid ∪ P_tri).card := Finset.card_le_card hcov
      _ ≤ (A ∪ P_mid).card + P_tri.card := Finset.card_union_le _ _
      _ ≤ A.card + P_mid.card + P_tri.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  rcases k_eq : A.card with _ | m
  · omega
  · rw [k_eq] at hmid_le htri_le hN_le
    have hm1 : m + 1 - 1 = m := rfl
    rw [hm1] at hmid_le htri_le
    have hident : (m + 1) + (m + 1) * m + (m + 1) * (m * m) + m * (m + 1) = (m + 1) ^ 3 := by ring
    omega

end Erdos44

-- ============================================================================
-- Target 3: FormalConjectures/ErdosProblems/282.lean
-- Declaration: Erdos282.erdos_282.variants.fibonacci
-- ============================================================================
namespace Erdos282
open Filter

noncomputable def greedyUnitFractionRem (A : Set ℕ) (x : ℚ) (t : ℕ) : ℚ :=
  if x ≤ 0 then 0 else
    let n := sInf { n | n ∈ A ∧ 1 / x ≤ n }
    let rem := x - 1 / n
    match t with
    | 0 => rem
    | t + 1 => greedyUnitFractionRem (A \ {n}) rem t

private lemma rat_pos_num_natAbs_pos {x : ℚ} (hx : 0 < x) : 1 ≤ x.num.natAbs := by
  have hnum : 0 < x.num := Rat.num_pos.mpr hx
  omega

private lemma greedy_terminates_aux :
    ∀ (k : ℕ) (A : Set ℕ) (B : ℕ) (x : ℚ),
      x ≤ 0 ∨ (0 < x ∧ 1 ≤ B ∧ (B : ℚ) < 1 / x ∧ Set.Ioi B ⊆ A ∧ x.num.natAbs ≤ k) →
      ∀ t ≥ k, greedyUnitFractionRem A x t = 0
  | k, A, B, x, Or.inl hx0, t, _ => by
    unfold greedyUnitFractionRem
    simp [hx0]
  | 0, A, B, x, Or.inr ⟨hx, _, _, _, hnum⟩, _, _ => by
    have := rat_pos_num_natAbs_pos hx
    omega
  | k + 1, A, B, x, Or.inr ⟨hx, hB1, hBx, hsub, hnum⟩, t, htk => by
    have ht_pos : 1 ≤ t := by omega
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hnot_le : ¬ x ≤ 0 := not_le_of_gt hx
    let a : ℕ := x.num.natAbs
    let b : ℕ := x.den
    have ha_pos : 1 ≤ a := rat_pos_num_natAbs_pos hx
    have hb_pos : 1 ≤ b := Nat.succ_le_of_lt x.den_pos
    have hnum_cast : (a : ℚ) = (x.num : ℚ) := by
      have hnn : 0 ≤ x.num := le_of_lt (Rat.num_pos.mpr hx)
      have hz : (a : ℤ) = x.num := Int.natAbs_of_nonneg hnn
      exact congrArg Int.cast hz
    have hx_eq : x = (a : ℚ) / (b : ℚ) := by
      rw [hnum_cast, Rat.num_div_den]
    have hinv_eq : 1 / x = (b : ℚ) / (a : ℚ) := by
      rw [hx_eq, one_div_div]
    have ha_pos_q : (0 : ℚ) < (a : ℚ) := by exact_mod_cast ha_pos
    have hb_pos_q : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb_pos
    have hab_lt : a < b := by
      have hB_q : (1 : ℚ) ≤ (B : ℚ) := by exact_mod_cast hB1
      have h1lt : (1 : ℚ) < (b : ℚ) / (a : ℚ) := by
        calc (1 : ℚ) ≤ (B : ℚ) := hB_q
          _ < 1 / x := hBx
          _ = (b : ℚ) / (a : ℚ) := hinv_eq
      have hlt_q : (a : ℚ) < (b : ℚ) := (one_lt_div ha_pos_q).mp h1lt
      exact_mod_cast hlt_q
    let n0 : ℕ := (b + a - 1) / a
    have hdiv_mod := Nat.div_add_mod (b + a - 1) a
    have hmod_lt : (b + a - 1) % a < a := Nat.mod_lt _ ha_pos
    have hba_le : b ≤ a * n0 := by
      have : a * n0 = a * ((b + a - 1) / a) := rfl
      omega
    have han0_le : a * n0 ≤ b + a - 1 := by
      have : a * n0 = a * ((b + a - 1) / a) := rfl
      omega
    have hinv_le_n0 : 1 / x ≤ (n0 : ℚ) := by
      rw [hinv_eq, div_le_iff₀ ha_pos_q]
      have hmul_q : (b : ℚ) ≤ (n0 : ℚ) * (a : ℚ) := by
        have : b ≤ n0 * a := by rw [mul_comm]; exact hba_le
        exact_mod_cast this
      exact hmul_q
    have hB_lt_n0 : B < n0 := by
      have hlt_q : (B : ℚ) < (n0 : ℚ) := lt_of_lt_of_le hBx hinv_le_n0
      exact_mod_cast hlt_q
    have hn0_mem : n0 ∈ A := hsub hB_lt_n0
    have hn0_least : IsLeast { m : ℕ | m ∈ A ∧ 1 / x ≤ (m : ℚ) } n0 := by
      refine ⟨⟨hn0_mem, hinv_le_n0⟩, ?_⟩
      rintro m ⟨-, hxm⟩
      rw [hinv_eq, div_le_iff₀ ha_pos_q] at hxm
      have hbm : b ≤ m * a := by exact_mod_cast hxm
      have hmul_lt : b + a - 1 < (m + 1) * a := by
        have : (m + 1) * a = m * a + a := by ring
        omega
      have hdiv_lt : n0 < m + 1 := (Nat.div_lt_iff_lt_mul ha_pos).mpr hmul_lt
      omega
    have hsInf_eq : sInf { m : ℕ | m ∈ A ∧ 1 / x ≤ (m : ℚ) } = n0 := hn0_least.csInf_eq
    let r : ℕ := a * n0 - b
    have hr_le : r ≤ k := by omega
    have hn0_pos : 1 ≤ n0 := by omega
    have hn0_pos_q : (0 : ℚ) < (n0 : ℚ) := by exact_mod_cast hn0_pos
    let rem : ℚ := x - 1 / (n0 : ℚ)
    have hrem_eq : rem = (r : ℚ) / ((b * n0 : ℕ) : ℚ) := by
      have hr_cast : (r : ℚ) = (a : ℚ) * (n0 : ℚ) - (b : ℚ) := by
        change ((a * n0 - b : ℕ) : ℚ) = _
        rw [Nat.cast_sub hba_le, Nat.cast_mul]
      change x - 1 / (n0 : ℚ) = _
      rw [hx_eq, hr_cast, Nat.cast_mul]
      field_simp
    have hstep_eq : greedyUnitFractionRem A x (t' + 1) =
        greedyUnitFractionRem (A \ {n0}) rem t' := by
      conv_lhs => unfold greedyUnitFractionRem
      rw [ite_eq_right_iff.mpr fun hc => absurd hc hnot_le]
      dsimp only
      rw [hsInf_eq]
    rw [hstep_eq]
    rcases eq_or_ne r 0 with hr0 | hr_ne
    · have hrem0 : rem ≤ 0 := by rw [hrem_eq, hr0]; simp
      exact greedy_terminates_aux k (A \ {n0}) n0 rem (Or.inl hrem0) t' (by omega)
    · have hr_pos : 1 ≤ r := by omega
      have hbn_pos : (0 : ℚ) < ((b * n0 : ℕ) : ℚ) := by
        have : 1 ≤ b * n0 := Nat.mul_pos hb_pos hn0_pos
        exact_mod_cast this
      have hrem_pos : 0 < rem := by
        rw [hrem_eq]
        have hr_q : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr_pos
        exact div_pos hr_q hbn_pos
      have hrem_num_le : rem.num.natAbs ≤ r := by
        have hcross : (rem.num.natAbs : ℚ) * ((b * n0 : ℕ) : ℚ) = (r : ℚ) * (rem.den : ℚ) := by
          have h1 : (rem.num.natAbs : ℚ) = (rem.num : ℚ) := by
            have hnn : 0 ≤ rem.num := le_of_lt (Rat.num_pos.mpr hrem_pos)
            have hz : (rem.num.natAbs : ℤ) = rem.num := Int.natAbs_of_nonneg hnn
            exact congrArg Int.cast hz
          have h2 : rem = (rem.num : ℚ) / (rem.den : ℚ) := (Rat.num_div_den rem).symm
          rw [h1]
          have h3 : (rem.num : ℚ) / (rem.den : ℚ) = (r : ℚ) / ((b * n0 : ℕ) : ℚ) :=
            h2.symm.trans hrem_eq
          have hden_ne : (rem.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr rem.den_nz
          exact (div_eq_div_iff hden_ne (ne_of_gt hbn_pos)).mp h3
        have hcross_nat : rem.num.natAbs * (b * n0) = r * rem.den := by exact_mod_cast hcross
        have hdvd_mul : rem.num.natAbs ∣ r * rem.den := ⟨b * n0, hcross_nat.symm⟩
        have hdvd_r : rem.num.natAbs ∣ r := rem.reduced.dvd_of_dvd_mul_right hdvd_mul
        exact Nat.le_of_dvd hr_pos hdvd_r
      have hn0_lt_inv : (n0 : ℚ) < 1 / rem := by
        rw [hrem_eq, one_div_div]
        have hr_q : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr_pos
        rw [lt_div_iff₀ hr_q]
        have hr_lt_b : r < b := by omega
        have hmul_nat : n0 * r < b * n0 := by
          calc n0 * r = r * n0 := mul_comm _ _
            _ < b * n0 := Nat.mul_lt_mul_of_pos_right hr_lt_b hn0_pos
        exact_mod_cast hmul_nat
      have hsub' : Set.Ioi n0 ⊆ A \ {n0} := fun m hm => by
        have hm_gt : n0 < m := hm
        exact ⟨hsub (lt_trans hB_lt_n0 hm_gt), ne_of_gt hm_gt⟩
      exact greedy_terminates_aux k (A \ {n0}) n0 rem
        (Or.inr ⟨hrem_pos, hn0_pos, hn0_lt_inv, hsub', le_trans hrem_num_le hr_le⟩) t' (by omega)

theorem erdos_282.variants.fibonacci {x : ℚ} (hx : x ∈ Set.Ioo 0 1) :
    greedyUnitFractionRem .univ x =ᶠ[atTop] 0 := by
  rw [Filter.eventuallyEq_iff_exists_mem]
  refine ⟨Set.Ici x.num.natAbs, Filter.mem_atTop _, fun t ht => ?_⟩
  have hx0 : 0 < x := hx.1
  have hx1 : x < 1 := hx.2
  have h1_lt : ((1 : ℕ) : ℚ) < 1 / x := by
    rw [Nat.cast_one]
    exact one_lt_one_div hx0 hx1
  exact greedy_terminates_aux x.num.natAbs Set.univ 1 x
    (Or.inr ⟨hx0, le_rfl, h1_lt, Set.subset_univ _, le_rfl⟩) t ht

end Erdos282

-- ============================================================================
-- Target 4: FormalConjectures/ErdosProblems/1182.lean
-- Declaration: Erdos1182.erdos_1182.variants.ramsey_ge
-- ============================================================================
namespace SimpleGraph

noncomputable def graphRamsey {α β : Type*} [Fintype α] [Fintype β]
    (G : SimpleGraph α) (H : SimpleGraph β) : ℕ :=
  sInf { n : ℕ | ∀ (C : SimpleGraph (Fin n)), G.IsContained C ∨ H.IsContained Cᶜ }

end SimpleGraph

namespace Erdos1182

private def r3Bound : ℕ → ℕ
  | 0 => 0
  | k + 1 => r3Bound k + k + 1

private lemma ramsey_three_clique_aux :
    ∀ (k : ℕ) {V : Type*} [Fintype V] (C : SimpleGraph V),
      r3Bound k ≤ Fintype.card V →
      (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ (⊤ : SimpleGraph (Fin k)).IsContained Cᶜ
  | 0, V, _, C, _ => Or.inr ⟨⟨⟨Fin.elim0, fun {a} => Fin.elim0 a⟩, fun a => Fin.elim0 a⟩⟩
  | k + 1, V, _, C, hcard => by
    classical
    have hpos : 0 < Fintype.card V := by simp [r3Bound] at hcard; omega
    have hne : Nonempty V := Fintype.card_pos_iff.mp hpos
    let v : V := Classical.arbitrary V
    let Nv : Finset V := (Finset.univ.erase v).filter (fun u => C.Adj v u)
    let Mv : Finset V := (Finset.univ.erase v).filter (fun u => ¬ C.Adj v u)
    have hsum : Nv.card + Mv.card = Fintype.card V - 1 := by
      have hdisj : Disjoint Nv Mv := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
      have hun : Nv ∪ Mv = Finset.univ.erase v := by
        ext u
        simp only [Nv, Mv, Finset.mem_union, Finset.mem_filter]
        by_cases hc : C.Adj v u <;> simp [hc]
      rw [← Finset.card_union_of_disjoint hdisj, hun,
        Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    simp only [r3Bound] at hcard
    by_cases hN : k + 1 ≤ Nv.card
    · by_cases hadj : ∃ x ∈ Nv, ∃ y ∈ Nv, C.Adj x y
      · obtain ⟨x, hx, y, hy, hxy⟩ := hadj
        have hvx : C.Adj v x := (Finset.mem_filter.mp hx).2
        have hvy : C.Adj v y := (Finset.mem_filter.mp hy).2
        have hvx_ne : v ≠ x := Ne.symm (Finset.ne_of_mem_erase (Finset.mem_filter.mp hx).1)
        have hvy_ne : v ≠ y := Ne.symm (Finset.ne_of_mem_erase (Finset.mem_filter.mp hy).1)
        have hxy_ne : x ≠ y := C.ne_of_adj hxy
        refine Or.inl ⟨⟨⟨![v, x, y], ?_⟩, ?_⟩⟩
        · intro i j hij
          fin_cases i <;> fin_cases j
          · exact absurd rfl hij
          · exact hvx
          · exact hvy
          · exact hvx.symm
          · exact absurd rfl hij
          · exact hxy
          · exact hvy.symm
          · exact hxy.symm
          · exact absurd rfl hij
        · intro i j heq
          fin_cases i <;> fin_cases j <;> simp_all
      · have hindep : ∀ x ∈ Nv, ∀ y ∈ Nv, x ≠ y → Cᶜ.Adj x y := by
          intro x hx y hy hne_xy
          rw [SimpleGraph.compl_adj]
          exact ⟨hne_xy, fun hc => hadj ⟨x, hx, y, hy, hc⟩⟩
        have hcard_Nv : Fintype.card (Fin (k + 1)) ≤ Fintype.card Nv := by
          simpa [Fintype.card_coe] using hN
        obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hcard_Nv
        refine Or.inr ⟨⟨⟨fun i => (emb i).val, ?_⟩, ?_⟩⟩
        · intro i j hij
          have hne_i : i ≠ j := hij
          have hne_val : (emb i).val ≠ (emb j).val := fun h => hne_i (emb.injective (Subtype.ext h))
          exact hindep _ (emb i).2 _ (emb j).2 hne_val
        · intro i j heq
          exact emb.injective (Subtype.ext heq)
    · have hM : r3Bound k ≤ Fintype.card Mv := by
        rw [Fintype.card_coe]; omega
      rcases ramsey_three_clique_aux k (C.induce (Mv : Set V)) hM with h3 | hk
      · rcases h3 with ⟨f3⟩
        refine Or.inl ⟨⟨⟨fun i => (f3 i).val, ?_⟩, ?_⟩⟩
        · intro i j hij
          exact f3.toHom.map_rel hij
        · intro i j heq
          exact f3.injective (Subtype.ext heq)
      · rcases hk with ⟨fk⟩
        let g : Fin (k + 1) → V := Fin.snoc (fun i => (fk i).val) v
        refine Or.inr ⟨⟨⟨g, ?_⟩, ?_⟩⟩
        · intro i j hij
          have hne_ij : i ≠ j := hij
          rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
          · simp only [g, Fin.snoc_castSucc]
            have hij' : i' ≠ j' := fun e => hne_ij (congrArg Fin.castSucc e)
            have hadj' : (C.induce (Mv : Set V))ᶜ.Adj (fk i') (fk j') :=
              fk.toHom.map_rel hij'
            rw [SimpleGraph.compl_adj] at hadj' ⊢
            exact ⟨fun e => hadj'.1 (Subtype.ext e), hadj'.2⟩
          · simp only [g, Fin.snoc_castSucc, Fin.snoc_last, SimpleGraph.compl_adj]
            have hmem : (fk i').val ∈ Mv := (fk i').2
            have hfilt := Finset.mem_filter.mp hmem
            exact ⟨Finset.ne_of_mem_erase hfilt.1, fun hc => hfilt.2 hc.symm⟩
          · simp only [g, Fin.snoc_castSucc, Fin.snoc_last, SimpleGraph.compl_adj]
            have hmem : (fk j').val ∈ Mv := (fk j').2
            have hfilt := Finset.mem_filter.mp hmem
            exact ⟨Ne.symm (Finset.ne_of_mem_erase hfilt.1), hfilt.2⟩
          · exact absurd rfl hne_ij
        · intro i j heq
          change g i = g j at heq
          rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
          · simp only [g, Fin.snoc_castSucc] at heq
            exact congrArg Fin.castSucc (fk.injective (Subtype.ext heq))
          · simp only [g, Fin.snoc_castSucc, Fin.snoc_last] at heq
            exact absurd heq (Finset.ne_of_mem_erase (Finset.mem_filter.mp (fk i').2).1)
          · simp only [g, Fin.snoc_castSucc, Fin.snoc_last] at heq
            exact absurd heq.symm (Finset.ne_of_mem_erase (Finset.mem_filter.mp (fk j').2).1)
          · rfl

theorem erdos_1182.variants.ramsey_ge {n : ℕ} (G : SimpleGraph (Fin n)) (hG : G.Connected) :
    2 * n - 1 ≤ SimpleGraph.graphRamsey (⊤ : SimpleGraph (Fin 3)) G := by
  have hn_ne : Nonempty (Fin n) := hG.nonempty
  have hn_pos : 1 ≤ n := Nat.succ_le_of_lt (Fin.pos hn_ne.some)
  unfold SimpleGraph.graphRamsey
  have hnonempty : { N : ℕ | ∀ C : SimpleGraph (Fin N),
      (⊤ : SimpleGraph (Fin 3)).IsContained C ∨ G.IsContained Cᶜ }.Nonempty := by
    refine ⟨r3Bound n, fun C => ?_⟩
    rcases ramsey_three_clique_aux n C (by simp) with h3 | hn_c
    · exact Or.inl h3
    · rcases hn_c with ⟨fk⟩; refine Or.inr ⟨⟨⟨fk, fun {u v} huv => fk.toHom.map_rel (G.ne_of_adj huv)⟩, fk.injective⟩⟩
  refine le_csInf hnonempty fun N hN => ?_
  by_contra hlt
  rcases eq_or_lt_of_le hn_pos with rfl | hn2
  · have hN0 : N = 0 := by omega
    subst hN0
    rcases hN ⊥ with h3 | h1
    · rcases h3 with ⟨f3⟩; exact Fin.elim0 (f3 0)
    · rcases h1 with ⟨f1⟩; exact Fin.elim0 (f1 ⟨0, by omega⟩)
  · have hN_le : N ≤ 2 * n - 2 := by omega
    let side : Fin N → Bool := fun x => decide (x.val < n - 1)
    let C : SimpleGraph (Fin N) :=
      { Adj := fun x y => side x ≠ side y
        symm := ⟨fun _ _ h => Ne.symm h⟩
        loopless := ⟨fun _ h => h rfl⟩ }
    rcases hN C with h3 | hG
    · rcases h3 with ⟨f3⟩
      have hne01 : (0 : Fin 3) ≠ 1 := by omega
      have hne02 : (0 : Fin 3) ≠ 2 := by omega
      have hne12 : (1 : Fin 3) ≠ 2 := by omega
      have h01 : side (f3 0) ≠ side (f3 1) := f3.toHom.map_rel hne01
      have h02 : side (f3 0) ≠ side (f3 2) := f3.toHom.map_rel hne02
      have h12 : side (f3 1) ≠ side (f3 2) := f3.toHom.map_rel hne12
      cases hb0 : side (f3 0) <;> cases hb1 : side (f3 1) <;> cases hb2 : side (f3 2) <;> simp_all
    · rcases hG with ⟨fG⟩
      have hwalk_const : ∀ {u v : Fin n}, G.Walk u v → side (fG u) = side (fG v) := by
        intro u v w
        induction w with
        | nil => rfl
        | @cons u w v huw _ ih =>
          have hadj_c : Cᶜ.Adj (fG u) (fG w) := fG.toHom.map_rel huw
          rw [SimpleGraph.compl_adj] at hadj_c
          have heq : side (fG u) = side (fG w) := by
            by_contra hne_s
            exact hadj_c.2 hne_s
          exact heq.trans ih
      let v0 : Fin n := ⟨0, by omega⟩
      have hall_eq : ∀ u : Fin n, side (fG u) = side (fG v0) := fun u =>
        hwalk_const (hG.preconnected u v0).some
      cases hs0 : side (fG v0)
      · have hge_all : ∀ u : Fin n, n - 1 ≤ (fG u).val := by
          intro u
          have hu := hall_eq u
          rw [hs0] at hu
          simpa [side] using hu
        let g : Fin n → Fin (n - 1) := fun u => ⟨(fG u).val - (n - 1), by have := (fG u).isLt; omega⟩
        have hg_inj : Function.Injective g := by
          intro u v huv
          have hval : (fG u).val - (n - 1) = (fG v).val - (n - 1) := congrArg Fin.val huv
          have hu_ge := hge_all u
          have hv_ge := hge_all v
          have heq_f : fG u = fG v := Fin.ext (by omega)
          exact fG.injective heq_f
        have hcard_le := Fintype.card_le_of_injective g hg_inj
        simp only [Fintype.card_fin] at hcard_le
        omega
      · have hlt_all : ∀ u : Fin n, (fG u).val < n - 1 := by
          intro u
          have hu := hall_eq u
          rw [hs0] at hu
          simpa [side] using hu
        let g : Fin n → Fin (n - 1) := fun u => ⟨(fG u).val, hlt_all u⟩
        have hg_inj : Function.Injective g := by
          intro u v huv
          have hval : (g u).val = (g v).val := congrArg Fin.val huv
          dsimp only [g] at hval
          exact fG.injective (Fin.ext hval)
        have hcard_le := Fintype.card_le_of_injective g hg_inj
        simp only [Fintype.card_fin] at hcard_le
        omega

end Erdos1182

-- ============================================================================
-- Target 5: FormalConjectures/Wikipedia/WallSunSun.lean
-- Declaration: Algebra.isQuadraticExtension_iff_exists_quadraticAlgebra
-- ============================================================================
namespace Algebra
open QuadraticAlgebra
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

lemma isQuadraticExtension_iff_exists_quadraticAlgebra :
    IsQuadraticExtension K L ↔ ∃ a b, Nonempty (L ≃ₐ[K] QuadraticAlgebra K a b) where
  mp _ := IsQuadraticExtension.exists_algEquiv_quadraticAlgebra
  mpr := by
    rintro ⟨a, b, ⟨e⟩⟩
    exact ⟨by rw [e.toLinearEquiv.finrank_eq, QuadraticAlgebra.finrank_eq_two]⟩

end Algebra

-- ============================================================================
-- Obstruction Proof (IS-GUNDEM-02 'Kapanmayanlar icin neden'):
-- FormalConjectures/Wikipedia/Brennanconjecture.lean (universalSpectrumBounded_le)
-- ============================================================================
namespace BrennanObstruction

theorem real_sSup_subset_unbounded_counterexample :
    ∃ (S₁ S₂ : Set ℝ), S₁.Nonempty ∧ S₁ ⊆ S₂ ∧ ¬ (sSup S₁ ≤ sSup S₂) := by
  refine ⟨{(1 : ℝ)}, Set.Ici (1 : ℝ), ⟨1, rfl⟩, ?_, ?_⟩
  · intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    change (1 : ℝ) ≤ 1
    exact le_rfl
  · have hs1 : sSup ({(1 : ℝ)} : Set ℝ) = 1 := csSup_singleton 1
    have hnot_bdd : ¬ BddAbove (Set.Ici (1 : ℝ)) := by
      rintro ⟨M, hM⟩
      have h1 : max M 1 + 1 ∈ Set.Ici (1 : ℝ) := by
        change (1 : ℝ) ≤ max M 1 + 1
        linarith [le_max_right M 1]
      have h2 : max M 1 + 1 ≤ M := hM h1
      linarith [le_max_left M 1]
    have hs2 : sSup (Set.Ici (1 : ℝ)) = 0 := Real.sSup_of_not_bddAbove hnot_bdd
    rw [hs1, hs2]
    norm_num

end BrennanObstruction

#print axioms MinimalPrime.minimal_primes_finite_in_every_base
#print axioms Erdos44.greedy_sidon_construction
#print axioms Erdos282.erdos_282.variants.fibonacci
#print axioms Erdos1182.erdos_1182.variants.ramsey_ge
#print axioms Algebra.isQuadraticExtension_iff_exists_quadraticAlgebra
#print axioms BrennanObstruction.real_sSup_subset_unbounded_counterexample
