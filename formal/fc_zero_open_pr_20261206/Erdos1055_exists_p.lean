-- SPDX-License-Identifier: MIT
/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjecturesUtil

/-!
# Erdős Problem 1055

*Reference:* [erdosproblems.com/1055](https://www.erdosproblems.com/1055)
-/

@[expose] public section

namespace Erdos1055

def IsOfClass : ℕ+ → ℕ → Prop := fun r ↦
  PNat.caseStrongInductionOn (p := fun (_ : ℕ+) ↦ ℕ → Prop) r
    (fun p ↦ (p + 1).primeFactors ⊆ {2, 3})
    (fun n H p ↦
      (∀ (m : ℕ+) (hm : m ≤ n), ¬ H m hm p) ∧
      (∀ r ∈ (p + 1).primeFactors,
        ∃ (m : ℕ+) (hm : m ≤ n), H m hm r) ∧
      (∃ r ∈ (p + 1).primeFactors,
        ∀ (m : ℕ+) (hm : m ≤ n), H m hm r → m = n))

@[category API, AMS 11]
private lemma isOfClass_one (p : ℕ) :
    IsOfClass 1 p ↔ (p + 1).primeFactors ⊆ {2, 3} := by
  change PNat.caseStrongInductionOn (p := fun (_ : ℕ+) ↦ ℕ → Prop) 1 _ _ p ↔ _
  unfold PNat.caseStrongInductionOn
  rw [PNat.strongInductionOn]
  rfl

@[category API, AMS 11]
private lemma isOfClass_add_one (n : ℕ+) (p : ℕ) :
    IsOfClass (n + 1) p ↔
      (∀ m : ℕ+, m ≤ n → ¬ IsOfClass m p) ∧
      (∀ q ∈ (p + 1).primeFactors, ∃ m : ℕ+, m ≤ n ∧ IsOfClass m q) ∧
      (∃ q ∈ (p + 1).primeFactors, ∀ m : ℕ+, m ≤ n → IsOfClass m q → m = n) := by
  rcases n with ⟨k, hk⟩
  rcases k with _ | k
  · exact (lt_irrefl 0 hk).elim
  conv_lhs =>
    unfold IsOfClass PNat.caseStrongInductionOn
    rw [PNat.strongInductionOn]
  change
    ((∀ (m : ℕ+) (_ : m ≤ ⟨k + 1, hk⟩), ¬ IsOfClass m p) ∧
      (∀ q ∈ (p + 1).primeFactors, ∃ (m : ℕ+) (_ : m ≤ ⟨k + 1, hk⟩), IsOfClass m q) ∧
      (∃ q ∈ (p + 1).primeFactors, ∀ (m : ℕ+) (_ : m ≤ ⟨k + 1, hk⟩), IsOfClass m q → m = ⟨k + 1, hk⟩)) ↔ _
  simp only [exists_prop]

@[category API, AMS 11]
private lemma isOfClass_not_of_lt {a b : ℕ+} (hab : a < b) {p : ℕ} (ha : IsOfClass a p) :
    ¬ IsOfClass b p := by
  have hb2 : 2 ≤ b.1 := by
    have ha1 := a.2
    have hlt : a.1 < b.1 := hab
    omega
  let n : ℕ+ := ⟨b.1 - 1, by omega⟩
  have hbn : b = n + 1 := Subtype.ext (by change b.1 = (b.1 - 1) + 1; omega)
  have han : a ≤ n := by
    change a.1 ≤ b.1 - 1
    have hlt : a.1 < b.1 := hab
    omega
  rw [hbn, isOfClass_add_one]
  intro hb
  exact hb.1 a han ha

@[category API, AMS 11]
private lemma isOfClass_unique {r₁ r₂ : ℕ+} {p : ℕ}
    (h₁ : IsOfClass r₁ p) (h₂ : IsOfClass r₂ p) : r₁ = r₂ := by
  rcases lt_trichotomy r₁ r₂ with hlt | rfl | hgt
  · exact (isOfClass_not_of_lt hlt h₁ h₂).elim
  · rfl
  · exact (isOfClass_not_of_lt hgt h₂ h₁).elim

@[category API, AMS 11]
private lemma exists_class_of_prime : ∀ p : ℕ, p.Prime → ∃ r : ℕ+, IsOfClass r p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    by_cases hsub : (p + 1).primeFactors ⊆ {2, 3}
    · exact ⟨1, (isOfClass_one p).mpr hsub⟩
    · obtain ⟨q₀, hq₀_mem, hq₀_not⟩ := Finset.not_subset.mp hsub
      have hq₀_prime : q₀.Prime := (Nat.mem_primeFactors.mp hq₀_mem).1
      have hq₀_dvd : q₀ ∣ p + 1 := (Nat.mem_primeFactors.mp hq₀_mem).2.1
      have hq₀_le : q₀ ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hq₀_dvd
      have hq₀_ge5 : 5 ≤ q₀ := by
        have h2 := hq₀_prime.two_le
        have hne23 : q₀ ≠ 2 ∧ q₀ ≠ 3 := by
          simpa [Finset.mem_insert, Finset.mem_singleton] using hq₀_not
        have hne4 : q₀ ≠ 4 := by
          rintro rfl
          exact absurd hq₀_prime (by norm_num)
        omega
      have hp_ge4 : 4 ≤ p := by omega
      have hp_odd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · omega
        · exact hodd
      have h_lt : ∀ q ∈ (p + 1).primeFactors, q < p ∧ q.Prime := by
        intro q hq
        have hqp : q.Prime := (Nat.mem_primeFactors.mp hq).1
        have hqd : q ∣ p + 1 := (Nat.mem_primeFactors.mp hq).2.1
        refine ⟨?_, hqp⟩
        obtain ⟨k, hk⟩ := hqd
        rcases k with _ | _ | k
        · omega
        · have hqp2 := hqp.eq_two_or_odd
          omega
        · have hqk : q * (k + 2) = q * k + 2 * q := by ring
          rw [hqk] at hk
          omega
      have h_ex : ∀ q ∈ (p + 1).primeFactors, ∃ c : ℕ+, IsOfClass c q :=
        fun q hq ↦ ih q (h_lt q hq).1 (h_lt q hq).2
      classical
      let S := (p + 1).primeFactors
      have hS_ne : S.Nonempty := ⟨q₀, hq₀_mem⟩
      let cls : ℕ → ℕ+ := fun q ↦ if hq : q ∈ S then Classical.choose (h_ex q hq) else 1
      have hcls : ∀ q (hq : q ∈ S), IsOfClass (cls q) q := by
        intro q hq
        dsimp [cls]
        rw [dif_pos hq]
        exact Classical.choose_spec (h_ex q hq)
      let n : ℕ+ := (S.image cls).max' (hS_ne.image cls)
      have hn_mem : n ∈ S.image cls := Finset.max'_mem (S.image cls) (hS_ne.image cls)
      obtain ⟨q₁, hq₁_mem, hq₁_eq⟩ := Finset.mem_image.mp hn_mem
      have hq₁_cls : IsOfClass n q₁ := hq₁_eq ▸ hcls q₁ hq₁_mem
      refine ⟨n + 1, (isOfClass_add_one n p).mpr ⟨?_, ?_, ?_⟩⟩
      · intro m hmn hmp
        by_cases hm1 : m = 1
        · subst hm1
          exact hsub ((isOfClass_one p).mp hmp)
        · have hm2 : 2 ≤ m.1 := by
            have := m.2
            have : m.1 ≠ 1 := fun h ↦ hm1 (Subtype.ext h)
            omega
          let k : ℕ+ := ⟨m.1 - 1, by omega⟩
          have hmk : m = k + 1 := Subtype.ext (by change m.1 = (m.1 - 1) + 1; omega)
          rw [hmk] at hmp
          obtain ⟨m', hm'k, hm'q₁⟩ := ((isOfClass_add_one k p).mp hmp).2.1 q₁ hq₁_mem
          have hm'n : m' = n := isOfClass_unique hm'q₁ hq₁_cls
          have h1 : m'.1 ≤ m.1 - 1 := hm'k
          have h2 : m.1 ≤ n.1 := hmn
          have h3 : m'.1 = n.1 := congrArg Subtype.val hm'n
          omega
      · intro q hq
        exact ⟨cls q, Finset.le_max' (S.image cls) (cls q) (Finset.mem_image_of_mem cls hq),
          hcls q hq⟩
      · exact ⟨q₁, hq₁_mem, fun m _ hmq₁ ↦ isOfClass_unique hmq₁ hq₁_cls⟩

@[category API, AMS 11]
private lemma exists_pred_of_isOfClass_add_one {n : ℕ+} {p : ℕ} (h : IsOfClass (n + 1) p) :
    ∃ q, q.Prime ∧ IsOfClass n q := by
  obtain ⟨_, h2, q, hq_mem, h3⟩ := (isOfClass_add_one n p).mp h
  obtain ⟨m, hmn, hmq⟩ := h2 q hq_mem
  obtain rfl := h3 m hmn hmq
  exact ⟨q, (Nat.mem_primeFactors.mp hq_mem).1, hmq⟩

@[category API, AMS 11]
private lemma exists_prime_of_le_aux :
    ∀ (d : ℕ) {r c : ℕ+} {p : ℕ}, c.1 = r.1 + d → p.Prime → IsOfClass c p →
      ∃ q, q.Prime ∧ IsOfClass r q
  | 0, r, c, p, hcr, hp, hc => by
    have hceqr : c = r := Subtype.ext (by omega)
    exact ⟨p, hp, hceqr ▸ hc⟩
  | d + 1, r, c, p, hcr, _, hc => by
    let c' : ℕ+ := ⟨r.1 + d, by have := r.2; omega⟩
    have hc_eq : c = c' + 1 := Subtype.ext (by change c.1 = (r.1 + d) + 1; omega)
    obtain ⟨q, hqp, hqc'⟩ := exists_pred_of_isOfClass_add_one (hc_eq ▸ hc)
    exact exists_prime_of_le_aux d rfl hqp hqc'

/-- A prime `p` is in class `1` if the only prime divisors of `p + 1` are
`2` or `3`. In general, a prime `p` is in class `r` if every prime factor
of `p + 1` is in some class `≤ r - 1`, with equality for at least one prime factor.
Show that for each `r` there exists a prime `p` of class `r`. -/
@[category textbook, AMS 11]
theorem exists_p (r : ℕ+) : ∃ p, p.Prime ∧ IsOfClass r p := by
  induction r using PNat.recOn with
  | one =>
    refine ⟨2, Nat.prime_two, (isOfClass_one 2).mpr ?_⟩
    intro q hq
    have h1 := (Nat.mem_primeFactors.mp hq).1.two_le
    have h2 := Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp hq).2.1
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  | succ n ih =>
    obtain ⟨q, hq_prime, hq_n⟩ := ih
    have hq_ge2 : 2 ≤ q := hq_prime.two_le
    let k : ℕ := 5 * q - 1
    have hk1 : k + 1 = 5 * q := by omega
    have hcop : k.Coprime (k + 1) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right k)
    obtain ⟨p, _, hp_prime, hp_mod⟩ :=
      Nat.forall_exists_prime_gt_and_modEq 0 (q := k + 1) (a := k) (by omega) hcop
    have hp_mod1 : p + 1 ≡ k + 1 [MOD k + 1] := hp_mod.add_right 1
    rw [Nat.ModEq, Nat.mod_self] at hp_mod1
    have hdvd : 5 * q ∣ p + 1 := hk1 ▸ Nat.dvd_of_mod_eq_zero hp_mod1
    have h5_dvd : 5 ∣ p + 1 := dvd_trans (dvd_mul_right 5 q) hdvd
    have hq_dvd : q ∣ p + 1 := dvd_trans (dvd_mul_left q 5) hdvd
    have h5_mem : 5 ∈ (p + 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨by norm_num, h5_dvd, by omega⟩
    have hq_mem : q ∈ (p + 1).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd, by omega⟩
    obtain ⟨c, hc⟩ := exists_class_of_prime p hp_prime
    have hc_ne_one : c ≠ 1 := by
      rintro rfl
      have hsub := (isOfClass_one p).mp hc h5_mem
      simp at hsub
    have hc_ge2 : 2 ≤ c.1 := by
      have := c.2
      have : c.1 ≠ 1 := fun h ↦ hc_ne_one (Subtype.ext h)
      omega
    let c' : ℕ+ := ⟨c.1 - 1, by omega⟩
    have hc_eq : c = c' + 1 := Subtype.ext (by change c.1 = (c.1 - 1) + 1; omega)
    obtain ⟨m, hmc', hmq⟩ := ((isOfClass_add_one c' p).mp (hc_eq ▸ hc)).2.1 q hq_mem
    have hmn : m = n := isOfClass_unique hmq hq_n
    have hn_le : (n + 1).1 ≤ c.1 := by
      have hle : m.1 ≤ c.1 - 1 := hmc'
      have heq : m.1 = n.1 := congrArg Subtype.val hmn
      change n.1 + 1 ≤ c.1
      omega
    exact exists_prime_of_le_aux (c.1 - (n + 1).1) (by omega) hp_prime hc

end Erdos1055

#print axioms Erdos1055.exists_p
