-- SPDX-License-Identifier: MIT
module

public import FormalConjecturesUtil

@[expose] public section

namespace Erdos358

open Filter Finset

def intervalRepresentations (A : ℕ → ℕ) (n : ℕ) : Set (ℕ × ℕ) :=
  {(u, v) | 0 < u ∧ 0 < v ∧ n = ∑ i ∈ Icc u v, A i}

noncomputable def f (A : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.card (intervalRepresentations A n)

/--
When `A = id`, the function `f` defined above counts the number of odd divisors of `n`.
-/
@[category textbook, AMS 5 11]
theorem f_id : f id = fun n ↦ #{d ∈ n.divisors | Odd d} := by
  have two_mul_sum_add : ∀ u k : ℕ, 2 * ∑ i ∈ Icc u (u + k), i = (k + 1) * (2 * u + k) := by
    intro u k
    induction k with
    | zero =>
      simp only [Nat.add_zero, Icc_self, sum_singleton]
      ring
    | succ k ih =>
      have hIcc : Icc u (u + (k + 1)) = insert (u + k + 1) (Icc u (u + k)) := by
        ext x
        simp only [mem_Icc, mem_insert]
        omega
      have hmem : u + k + 1 ∉ Icc u (u + k) := by
        simp only [mem_Icc]
        omega
      rw [hIcc, sum_insert hmem, mul_add, ih]
      ring
  have two_mul_sum_Icc : ∀ {u v : ℕ}, u ≤ v → 2 * ∑ i ∈ Icc u v, i = (v - u + 1) * (u + v) := by
    intro u v huv
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le huv
    rw [two_mul_sum_add u k]
    have h1 : u + k - u + 1 = k + 1 := by omega
    have h2 : u + (u + k) = 2 * u + k := by omega
    rw [h1, h2]
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [Nat.divisors_zero, filter_empty, card_empty]
    have hinf : Infinite (intervalRepresentations id 0) := by
      refine Infinite.of_injective
        (fun k : ℕ ↦ (⟨(k + 2, 1), ?_⟩ : intervalRepresentations id 0)) ?_
      · show 0 < k + 2 ∧ 0 < 1 ∧ 0 = ∑ i ∈ Icc (k + 2) 1, id i
        refine ⟨by omega, by omega, ?_⟩
        rw [Icc_eq_empty (by omega), sum_empty]
      · intro a b hab
        have h1 : (a + 2, 1) = (b + 2, 1) := Subtype.mk.inj hab
        have h2 : a + 2 = b + 2 := (Prod.mk.inj h1).1
        omega
    rw [f, @Nat.card_eq_zero_of_infinite _ hinf]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    let S : Finset ℕ := {d ∈ n.divisors | Odd d}
    show f id n = #S
    rw [f]
    let fwd : ℕ → ℕ → ℕ := fun u v ↦
      if (v - u + 1) % 2 = 1 then v - u + 1 else u + v
    let bwd : ℕ → ℕ × ℕ := fun d ↦
      let q := n / d
      let a := min d (2 * q)
      let b := max d (2 * q)
      ((b - a + 1) / 2, (b + a - 1) / 2)
    have hfwd : ∀ r : intervalRepresentations id n, fwd r.1.1 r.1.2 ∈ S := by
      rintro ⟨⟨u, v⟩, hr⟩
      change 0 < u ∧ 0 < v ∧ n = ∑ i ∈ Icc u v, id i at hr
      rcases hr with ⟨hu, hv, hsum⟩
      simp only [id_eq] at hsum
      have huv : u ≤ v := by
        by_contra hlt
        rw [Icc_eq_empty hlt, sum_empty] at hsum
        omega
      have h2n : 2 * n = (v - u + 1) * (u + v) := by
        rw [hsum, two_mul_sum_Icc huv]
      simp only [S, mem_filter, Nat.mem_divisors]
      by_cases hpar : (v - u + 1) % 2 = 1
      · dsimp only [fwd]
        rw [if_pos hpar]
        have hev : u + v = 2 * ((u + v) / 2) := by omega
        have hmul : 2 * n = 2 * ((v - u + 1) * ((u + v) / 2)) := by
          calc 2 * n = (v - u + 1) * (u + v) := h2n
            _ = (v - u + 1) * (2 * ((u + v) / 2)) := by rw [← hev]
            _ = 2 * ((v - u + 1) * ((u + v) / 2)) := by ring
        exact ⟨⟨⟨(u + v) / 2, by omega⟩, hn⟩, ⟨(v - u + 1) / 2, by omega⟩⟩
      · dsimp only [fwd]
        rw [if_neg hpar]
        have hev : v - u + 1 = 2 * ((v - u + 1) / 2) := by omega
        have hmul : 2 * n = 2 * ((u + v) * ((v - u + 1) / 2)) := by
          calc 2 * n = (v - u + 1) * (u + v) := h2n
            _ = (2 * ((v - u + 1) / 2)) * (u + v) := by rw [← hev]
            _ = 2 * ((u + v) * ((v - u + 1) / 2)) := by ring
        exact ⟨⟨⟨(v - u + 1) / 2, by omega⟩, hn⟩, ⟨(u + v) / 2, by omega⟩⟩
    have hbwd : ∀ x : ↥S, bwd x.1 ∈ intervalRepresentations id n := by
      rintro ⟨d, hx⟩
      simp only [S, mem_filter, Nat.mem_divisors] at hx
      rcases hx with ⟨⟨⟨q, hnq⟩, _⟩, hd_odd⟩
      have hd_mod : d % 2 = 1 := by
        rcases hd_odd with ⟨k, hk⟩
        omega
      have hd_pos : 0 < d := by omega
      have hq_eq : n / d = q := by
        rw [hnq, Nat.mul_div_cancel_left _ hd_pos]
      have hq_pos : 0 < q := by
        rcases eq_or_ne q 0 with rfl | hq0
        · simp only [mul_zero] at hnq
          omega
        · omega
      let a := min d (2 * q)
      let b := max d (2 * q)
      let u := (b - a + 1) / 2
      let v := (b + a - 1) / 2
      have hbwd_eq : bwd d = (u, v) := by
        dsimp only [bwd, u, v, a, b]
        rw [hq_eq]
      rw [hbwd_eq]
      have hu_pos : 0 < u := by dsimp only [u, a, b]; omega
      have hv_pos : 0 < v := by dsimp only [v, a, b]; omega
      have huv : u ≤ v := by dsimp only [u, v, a, b]; omega
      have hva : v - u + 1 = a := by dsimp only [u, v, a, b]; omega
      have hub : u + v = b := by dsimp only [u, v, a, b]; omega
      have hab : a * b = 2 * n := by
        rcases le_total d (2 * q) with hle | hle
        · have ha : a = d := by dsimp only [a]; omega
          have hb : b = 2 * q := by dsimp only [b]; omega
          rw [ha, hb]
          calc d * (2 * q) = 2 * (d * q) := by ring
            _ = 2 * n := by rw [← hnq]
        · have ha : a = 2 * q := by dsimp only [a]; omega
          have hb : b = d := by dsimp only [b]; omega
          rw [ha, hb]
          calc (2 * q) * d = 2 * (d * q) := by ring
            _ = 2 * n := by rw [← hnq]
      have hsum2 : 2 * ∑ i ∈ Icc u v, i = 2 * n := by
        rw [two_mul_sum_Icc huv, hva, hub, hab]
      show 0 < u ∧ 0 < v ∧ n = ∑ i ∈ Icc u v, id i
      refine ⟨hu_pos, hv_pos, ?_⟩
      simp only [id_eq]
      omega
    let e : intervalRepresentations id n ≃ ↥S :=
      { toFun := fun r ↦ ⟨fwd r.1.1 r.1.2, hfwd r⟩
        invFun := fun x ↦ ⟨bwd x.1, hbwd x⟩
        left_inv := by
          rintro ⟨⟨u, v⟩, hr⟩
          apply Subtype.ext
          change bwd (fwd u v) = (u, v)
          change 0 < u ∧ 0 < v ∧ n = ∑ i ∈ Icc u v, id i at hr
          rcases hr with ⟨hu, hv, hsum⟩
          simp only [id_eq] at hsum
          have huv : u ≤ v := by
            by_contra hlt
            rw [Icc_eq_empty hlt, sum_empty] at hsum
            omega
          have h2n : 2 * n = (v - u + 1) * (u + v) := by
            rw [hsum, two_mul_sum_Icc huv]
          by_cases hpar : (v - u + 1) % 2 = 1
          · have hd : fwd u v = v - u + 1 := by
              dsimp only [fwd]
              rw [if_pos hpar]
            rw [hd]
            have hev : u + v = 2 * ((u + v) / 2) := by omega
            have hmul : 2 * n = 2 * ((v - u + 1) * ((u + v) / 2)) := by
              calc 2 * n = (v - u + 1) * (u + v) := h2n
                _ = (v - u + 1) * (2 * ((u + v) / 2)) := by rw [← hev]
                _ = 2 * ((v - u + 1) * ((u + v) / 2)) := by ring
            have hn_eq : n = (v - u + 1) * ((u + v) / 2) := by omega
            have hd_pos : 0 < v - u + 1 := by omega
            have hq_eq : n / (v - u + 1) = (u + v) / 2 := by
              rw [hn_eq, Nat.mul_div_cancel_left _ hd_pos]
            dsimp only [bwd]
            rw [hq_eq, ← hev]
            ext <;> dsimp only <;> omega
          · have hd : fwd u v = u + v := by
              dsimp only [fwd]
              rw [if_neg hpar]
            rw [hd]
            have hev : v - u + 1 = 2 * ((v - u + 1) / 2) := by omega
            have hmul : 2 * n = 2 * ((u + v) * ((v - u + 1) / 2)) := by
              calc 2 * n = (v - u + 1) * (u + v) := h2n
                _ = (2 * ((v - u + 1) / 2)) * (u + v) := by rw [← hev]
                _ = 2 * ((u + v) * ((v - u + 1) / 2)) := by ring
            have hn_eq : n = (u + v) * ((v - u + 1) / 2) := by omega
            have hd_pos : 0 < u + v := by omega
            have hq_eq : n / (u + v) = (v - u + 1) / 2 := by
              rw [hn_eq, Nat.mul_div_cancel_left _ hd_pos]
            dsimp only [bwd]
            rw [hq_eq, ← hev]
            ext <;> dsimp only <;> omega
        right_inv := by
          rintro ⟨d, hx⟩
          apply Subtype.ext
          change fwd (bwd d).1 (bwd d).2 = d
          simp only [S, mem_filter, Nat.mem_divisors] at hx
          rcases hx with ⟨⟨⟨q, hnq⟩, _⟩, hd_odd⟩
          have hd_mod : d % 2 = 1 := by
            rcases hd_odd with ⟨k, hk⟩
            omega
          have hd_pos : 0 < d := by omega
          have hq_eq : n / d = q := by
            rw [hnq, Nat.mul_div_cancel_left _ hd_pos]
          have hq_pos : 0 < q := by
            rcases eq_or_ne q 0 with rfl | hq0
            · simp only [mul_zero] at hnq
              omega
            · omega
          let a := min d (2 * q)
          let b := max d (2 * q)
          have hbwd_eq : bwd d = ((b - a + 1) / 2, (b + a - 1) / 2) := by
            dsimp only [bwd, a, b]
            rw [hq_eq]
          rw [hbwd_eq]
          have hva : (b + a - 1) / 2 - (b - a + 1) / 2 + 1 = a := by
            dsimp only [a, b]
            omega
          have hub : (b - a + 1) / 2 + (b + a - 1) / 2 = b := by
            dsimp only [a, b]
            omega
          dsimp only [fwd]
          rw [hva, hub]
          rcases le_total d (2 * q) with hle | hle
          · have ha : a = d := by dsimp only [a]; omega
            rw [ha, if_pos hd_mod]
          · have ha : a = 2 * q := by dsimp only [a]; omega
            have hb : b = d := by dsimp only [b]; omega
            have hna : ¬ a % 2 = 1 := by omega
            rw [if_neg hna, hb] }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

end Erdos358

#print axioms Erdos358.f_id
