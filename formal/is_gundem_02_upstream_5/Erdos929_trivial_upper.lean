-- SPDX-License-Identifier: MIT
module

public import FormalConjecturesUtil

@[expose] public section

open Filter Asymptotics

namespace Erdos929

/-- Each of the integers `n + 1, …, n + k` is divisible by some prime `≤ x`. -/
def AllHaveSmallPrimeFactor (x k n : ℕ) : Prop :=
  ∀ i ∈ Finset.Icc 1 k, ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ p ∣ n + i

/-- `S k` is the least `x` such that the set of `n` for which each of `n + 1, …, n + k` is
divisible by a prime `≤ x` has positive density. -/
noncomputable def S (k : ℕ) : ℕ :=
  sInf {x : ℕ | {n : ℕ | AllHaveSmallPrimeFactor x k n}.HasPosDensity}

/-- If the set of `n` such that each of `n + 1, …, n + k` is divisible by a prime `≤ x` has
positive density, then `S k ≤ x`. -/
@[category API, AMS 11]
theorem S_le {k x : ℕ} (h : {n : ℕ | AllHaveSmallPrimeFactor x k n}.HasPosDensity) :
    S k ≤ x := by
  unfold S
  exact Nat.sInf_le h

/--
It is trivial that `S k ≤ k + 1` since, for example, one can take `n ≡ 1 (mod (k + 1)!)`.
-/
@[category textbook, AMS 11]
theorem erdos_929.variants.trivial_upper (k : ℕ) : S k ≤ k + 1 := by
  apply S_le
  classical
  let P : ℕ → Prop := AllHaveSmallPrimeFactor (k + 1) k
  let d : ℕ := Nat.factorial (k + 1)
  have hd : 0 < d := Nat.factorial_pos (k + 1)
  have hper : ∀ n : ℕ, P (n + d) ↔ P n := by
    intro n
    simp only [P, AllHaveSmallPrimeFactor]
    refine forall₂_congr fun i _ ↦ exists_congr fun p ↦ and_congr_right fun hp ↦
      and_congr_right fun hpx ↦ ?_
    have hdvd : p ∣ d := Nat.dvd_factorial hp.pos hpx
    have heq : n + d + i = d + (n + i) := by omega
    rw [heq]
    exact Nat.dvd_add_right hdvd
  let f : ℕ → ℕ := fun n ↦ ((Finset.range n).filter P).card
  have hf_succ : ∀ n : ℕ, f (n + 1) = f n + if P n then 1 else 0 := by
    intro n
    simp only [f, Finset.range_add_one, Finset.filter_insert]
    split_ifs
    · rw [Finset.card_insert_of_notMem (by simp)]
    · omega
  have hf_mono : Monotone f :=
    monotone_nat_of_le_succ fun n ↦ by rw [hf_succ]; omega
  have hf_add : ∀ m : ℕ, f (m + d) = f m + f d := by
    intro m
    induction m with
    | zero => simp [f]
    | succ m ih =>
      have hmd : m + 1 + d = m + d + 1 := by omega
      rw [hmd, hf_succ (m + d), hf_succ m, ih, if_congr (hper m) rfl rfl]
      omega
  have hf_mul : ∀ q : ℕ, f (q * d) = q * f d := by
    intro q
    induction q with
    | zero => simp [f]
    | succ q ih =>
      have hqd : (q + 1) * d = q * d + d := by ring
      rw [hqd, hf_add (q * d), ih]
      ring
  have hP1 : P 1 := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    refine ⟨(1 + i).minFac, Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd (1 + i)⟩
    exact (Nat.minFac_le (by omega)).trans (by omega)
  have hfd_pos : 0 < f d := by
    rcases (by omega : d = 1 ∨ 1 < d) with hd1 | hd1
    · refine Finset.card_pos.2 ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 hd, ?_⟩⟩
      rw [← hper 0, zero_add, hd1]
      exact hP1
    · exact Finset.card_pos.2 ⟨1, Finset.mem_filter.2 ⟨Finset.mem_range.2 hd1, hP1⟩⟩
  have hcard : ∀ b : ℕ, ({n : ℕ | P n} ∩ Set.Iio b).ncard = f b := by
    intro b
    have hset : {n : ℕ | P n} ∩ Set.Iio b = ↑((Finset.range b).filter P) := by
      ext n
      simp [Set.mem_Iio]
      tauto
    rw [hset, Set.ncard_coe_finset]
  have hpd : ∀ b : ℕ, ({n : ℕ | P n}).partialDensity Set.univ b = (f b : ℝ) / (b : ℝ) := by
    intro b
    rw [Set.partialDensity, Set.inter_univ, Set.univ_inter, hcard, Nat.ncard_Iio]
  let α : ℝ := (f d : ℝ) / (d : ℝ)
  refine ⟨α, div_pos (Nat.cast_pos.2 hfd_pos) (Nat.cast_pos.2 hd), ?_⟩
  rw [Set.HasDensity]
  change Tendsto (fun b : ℕ ↦ ({n : ℕ | P n}).partialDensity Set.univ b) atTop (nhds α)
  simp only [hpd]
  have hbdd : ∀ b : ℕ, 1 ≤ b →
      α + -(f d : ℝ) * (1 / (b : ℝ)) ≤ (f b : ℝ) / (b : ℝ) ∧
        (f b : ℝ) / (b : ℝ) ≤ α + (f d : ℝ) * (1 / (b : ℝ)) := by
    intro b hb
    let q : ℕ := b / d
    have hdiv : d * q + b % d = b := Nat.div_add_mod b d
    have hmod : b % d < d := Nat.mod_lt b hd
    have hmul_comm : d * q = q * d := Nat.mul_comm d q
    have hq1 : q * d ≤ b := by omega
    have hq2 : b ≤ (q + 1) * d := by
      have hqd : (q + 1) * d = q * d + d := by ring
      omega
    have hfb_lo : q * f d ≤ f b := by rw [← hf_mul q]; exact hf_mono hq1
    have hfb_hi : f b ≤ (q + 1) * f d := by rw [← hf_mul (q + 1)]; exact hf_mono hq2
    have hnat_lo : b * f d ≤ d * f b + d * f d := calc
      b * f d ≤ (q + 1) * d * f d := Nat.mul_le_mul_right (f d) hq2
      _ = d * (q * f d) + d * f d := by ring
      _ ≤ d * f b + d * f d := Nat.add_le_add_right (Nat.mul_le_mul_left d hfb_lo) _
    have hnat_hi : d * f b ≤ b * f d + d * f d := calc
      d * f b ≤ d * ((q + 1) * f d) := Nat.mul_le_mul_left d hfb_hi
      _ = q * d * f d + d * f d := by ring
      _ ≤ b * f d + d * f d := Nat.add_le_add_right (Nat.mul_le_mul_right (f d) hq1) _
    have c_lo : (b : ℝ) * (f d : ℝ) ≤ (d : ℝ) * (f b : ℝ) + (d : ℝ) * (f d : ℝ) := by
      exact_mod_cast hnat_lo
    have c_hi : (d : ℝ) * (f b : ℝ) ≤ (b : ℝ) * (f d : ℝ) + (d : ℝ) * (f d : ℝ) := by
      exact_mod_cast hnat_hi
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb
    have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
    have hb_ne : (b : ℝ) ≠ 0 := hb0.ne'
    have hd_ne : (d : ℝ) ≠ 0 := hd0.ne'
    have hdb_pos : (0 : ℝ) < (d : ℝ) * (b : ℝ) := mul_pos hd0 hb0
    constructor
    · calc α + -(f d : ℝ) * (1 / (b : ℝ))
          = ((b : ℝ) * (f d : ℝ) - (d : ℝ) * (f d : ℝ)) / ((d : ℝ) * (b : ℝ)) := by
              dsimp [α]; field_simp; ring
        _ ≤ ((d : ℝ) * (f b : ℝ)) / ((d : ℝ) * (b : ℝ)) :=
              div_le_div_of_nonneg_right (by linarith) hdb_pos.le
        _ = (f b : ℝ) / (b : ℝ) := by field_simp
    · calc (f b : ℝ) / (b : ℝ)
          = ((d : ℝ) * (f b : ℝ)) / ((d : ℝ) * (b : ℝ)) := by field_simp
        _ ≤ ((b : ℝ) * (f d : ℝ) + (d : ℝ) * (f d : ℝ)) / ((d : ℝ) * (b : ℝ)) :=
              div_le_div_of_nonneg_right (by linarith) hdb_pos.le
        _ = α + (f d : ℝ) * (1 / (b : ℝ)) := by
              dsimp [α]; field_simp
  have hlim : ∀ c : ℝ, Tendsto (fun b : ℕ ↦ α + c * (1 / (b : ℝ))) atTop (nhds α) := by
    intro c
    simpa using Tendsto.const_add α (Tendsto.const_mul c tendsto_one_div_atTop_nhds_zero_nat)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hlim (-(f d : ℝ)))
    (hlim (f d : ℝ))
    (eventually_atTop.2 ⟨1, fun b hb ↦ (hbdd b hb).1⟩)
    (eventually_atTop.2 ⟨1, fun b hb ↦ (hbdd b hb).2⟩)

end Erdos929

#print axioms Erdos929.erdos_929.variants.trivial_upper
