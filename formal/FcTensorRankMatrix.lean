import Mathlib.Data.Holor
import Mathlib.Analysis.Matrix.Spectrum

namespace Arxiv.«0805.3777»

open scoped Topology

noncomputable scoped instance instTopologicalSpaceHolor {ds : List ℕ} :
    TopologicalSpace (Holor ℂ ds) :=
  inferInstanceAs <| TopologicalSpace (HolorIndex ds → ℂ)

def IsGenericRank (ds : List ℕ) (r : ℕ) : Prop :=
  ∃ U : Set (Holor ℂ ds), IsOpen U ∧ Dense U ∧ ∀ T ∈ U, T.cprank = r

private def idx2 {m n : ℕ} (i j : ℕ) (hi : i < m) (hj : j < n) : HolorIndex [m, n] :=
  ⟨[i, j], List.Forall₂.cons hi (List.Forall₂.cons hj List.Forall₂.nil)⟩

private lemma idx2_decomp {m n : ℕ} (idx : HolorIndex [m, n]) :
    ∃ (a b : ℕ) (ha : a < m) (hb : b < n), idx = idx2 a b ha hb := by
  rcases idx with ⟨is, his⟩
  rcases is with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
  · cases his
  · cases his with
    | cons _ h2 => cases h2
  · cases his with
    | cons ha h2 =>
      cases h2 with
      | cons hb h3 => exact ⟨a, b, ha, hb, rfl⟩
  · cases his with
    | cons _ h2 =>
      cases h2 with
      | cons _ h3 => cases h3

private lemma holor_sum_apply {ι : Type*} {m n : ℕ} (s : Finset ι)
    (f : ι → Holor ℂ [m, n]) (idx : HolorIndex [m, n]) :
    (∑ i ∈ s, f i) idx = ∑ i ∈ s, f i idx := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat, Finset.sum_insert hat]
    exact congrArg (f a idx + ·) ih

private def subMat {m n : ℕ} (T : Holor ℂ [m, n]) :
    Matrix (Fin (min m n)) (Fin (min m n)) ℂ :=
  fun i j => T (idx2 i.1 j.1 (lt_of_lt_of_le i.2 (Nat.min_le_left m n))
    (lt_of_lt_of_le j.2 (Nat.min_le_right m n)))

private lemma mul_eval_two {m n : ℕ} (u : Holor ℂ [m]) (v : Holor ℂ [n])
    (i j : ℕ) (hi : i < m) (hj : j < n) :
    (Holor.mul u v) (idx2 i j hi hj) =
      u ⟨[i], List.Forall₂.cons hi List.Forall₂.nil⟩ *
        v ⟨[j], List.Forall₂.cons hj List.Forall₂.nil⟩ := by
  rfl

private lemma cprankMax1_dim1 {d : ℕ} (v : Holor ℂ [d]) : Holor.CPRankMax1 v := by
  let one0 : Holor ℂ [] := fun _ => 1
  have heq : (Holor.mul v one0 : Holor ℂ [d]) = v := by
    funext idx
    rcases idx with ⟨is, his⟩
    rcases is with _ | ⟨a, _ | ⟨b, bs⟩⟩
    · cases his
    · cases his with
      | cons ha hnil =>
        change v ⟨[a], _⟩ * 1 = v ⟨[a], _⟩
        exact mul_one _
    · cases his with
      | cons _ h2 => cases h2
  rw [← heq]
  exact Holor.CPRankMax1.cons v one0 (Holor.CPRankMax1.nil one0)

private lemma cprankMax_outer {m n : ℕ} (u : Holor ℂ [m]) (v : Holor ℂ [n]) :
    Holor.CPRankMax 1 (Holor.mul u v) :=
  Holor.cprankMax_1 (Holor.CPRankMax1.cons u v (cprankMax1_dim1 v))

private def eBasis (d k : ℕ) : Holor ℂ [d] :=
  fun idx => if idx.1.head? = some k then 1 else 0

private lemma cprank_le_left (m n : ℕ) (T : Holor ℂ [m, n]) : T.cprank ≤ m := by
  classical
  let row : Fin m → Holor ℂ [n] := fun i idx =>
    T ⟨i.1 :: idx.1, List.Forall₂.cons i.2 idx.2⟩
  have hsum : (∑ i : Fin m, Holor.mul (eBasis m i.1) (row i)) = T := by
    funext idx
    obtain ⟨a, b, ha, hb, rfl⟩ := idx2_decomp idx
    rw [holor_sum_apply, Fintype.sum_eq_single ⟨a, ha⟩]
    · rw [mul_eval_two]; simp [eBasis, row, idx2]
    · intro i hne
      have hval : a ≠ i.1 := fun h => hne (Fin.ext h.symm)
      rw [mul_eval_two]; simp [eBasis, hval]
  have hcp : Holor.CPRankMax m T := by
    rw [← hsum]
    have h1 := Holor.cprankMax_sum (Finset.univ : Finset (Fin m))
      (fun i : Fin m => Holor.mul (eBasis m i.1) (row i))
      (fun i _ => cprankMax_outer _ _)
    simpa using h1
  let _ := Classical.decPred (fun k => Holor.CPRankMax k T)
  exact Nat.find_min' ⟨[m, n].prod, Holor.cprankMax_upper_bound T⟩ hcp

private lemma cprank_le_right (m n : ℕ) (T : Holor ℂ [m, n]) : T.cprank ≤ n := by
  classical
  let col : Fin n → Holor ℂ [m] := fun j idx =>
    match idx.1 with
    | a :: _ => if ha : a < m then T (idx2 a j.1 ha j.2) else 0
    | [] => 0
  have hsum : (∑ j : Fin n, Holor.mul (col j) (eBasis n j.1)) = T := by
    funext idx
    obtain ⟨a, b, ha, hb, rfl⟩ := idx2_decomp idx
    rw [holor_sum_apply, Fintype.sum_eq_single ⟨b, hb⟩]
    · rw [mul_eval_two]; simp [eBasis, col, ha]
    · intro j hne
      have hval : b ≠ j.1 := fun h => hne (Fin.ext h.symm)
      rw [mul_eval_two]; simp [eBasis, hval]
  have hcp : Holor.CPRankMax n T := by
    rw [← hsum]
    have h1 := Holor.cprankMax_sum (Finset.univ : Finset (Fin n))
      (fun j : Fin n => Holor.mul (col j) (eBasis n j.1))
      (fun j _ => cprankMax_outer _ _)
    simpa using h1
  let _ := Classical.decPred (fun k => Holor.CPRankMax k T)
  exact Nat.find_min' ⟨[m, n].prod, Holor.cprankMax_upper_bound T⟩ hcp

private lemma cprank_le_min (m n : ℕ) (T : Holor ℂ [m, n]) : T.cprank ≤ min m n :=
  le_min (cprank_le_left m n T) (cprank_le_right m n T)

private lemma exists_padded_factor {m n : ℕ} :
    ∀ (k : ℕ) (T : Holor ℂ [m, n]), Holor.CPRankMax k T → k ≤ min m n →
      ∃ (U V : Matrix (Fin (min m n)) (Fin (min m n)) ℂ),
        subMat T = U * V ∧ ∀ l : Fin (min m n), k ≤ l.1 → ∀ i, U i l = 0
  | 0, _, Holor.CPRankMax.zero, _ =>
    ⟨0, 0, by ext i j; simp [subMat]; rfl, fun _ _ _ => rfl⟩
  | k + 1, _, Holor.CPRankMax.succ _ _ Y hX hY, hle => by
    classical
    obtain ⟨UY, VY, hUVY, hzero⟩ := exists_padded_factor k Y hY (by omega)
    cases hX with
    | cons u v _ =>
      let r := min m n
      let k0 : Fin r := ⟨k, by omega⟩
      let u0 : Fin r → ℂ := fun i =>
        u ⟨[i.1], List.Forall₂.cons (lt_of_lt_of_le i.2 (Nat.min_le_left m n)) List.Forall₂.nil⟩
      let v0 : Fin r → ℂ := fun j =>
        v ⟨[j.1], List.Forall₂.cons (lt_of_lt_of_le j.2 (Nat.min_le_right m n)) List.Forall₂.nil⟩
      let U : Matrix (Fin r) (Fin r) ℂ := fun i l => if l = k0 then u0 i else UY i l
      let V : Matrix (Fin r) (Fin r) ℂ := fun l j => if l = k0 then v0 j else VY l j
      refine ⟨U, V, ?_, ?_⟩
      · ext i j
        change u0 i * v0 j + subMat Y i j = (U * V) i j
        rw [hUVY, Matrix.mul_apply, Matrix.mul_apply]
        have hsumU : ∑ x : Fin r, U i x * V x j =
            U i k0 * V k0 j + ∑ x ∈ Finset.univ.erase k0, U i x * V x j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ k0)).symm
        have hsumUY : ∑ x : Fin r, UY i x * VY x j =
            UY i k0 * VY k0 j + ∑ x ∈ Finset.univ.erase k0, UY i x * VY x j :=
          (Finset.add_sum_erase _ _ (Finset.mem_univ k0)).symm
        rw [hsumU, hsumUY]
        have hk0_zero : UY i k0 = 0 := hzero k0 le_rfl i
        have hrest : ∑ x ∈ Finset.univ.erase k0, U i x * V x j =
            ∑ x ∈ Finset.univ.erase k0, UY i x * VY x j := by
          refine Finset.sum_congr rfl fun x hx => ?_
          have hne : x ≠ k0 := (Finset.mem_erase.mp hx).1
          simp [U, V, hne]
        rw [hrest, hk0_zero, zero_mul, zero_add]
        simp [U, V]
      · intro l hl i
        have hne : l ≠ k0 := fun h => by subst h; simp [k0] at hl
        simp [U, hne, hzero l (by omega) i]

private lemma min_le_cprank_of_det_ne_zero {m n : ℕ} {T : Holor ℂ [m, n]}
    (hdet : (subMat T).det ≠ 0) : min m n ≤ T.cprank := by
  classical
  by_contra hlt'
  have hlt : T.cprank < min m n := not_le.mp hlt'
  let _ := Classical.decPred (fun k => Holor.CPRankMax k T)
  have hspec : Holor.CPRankMax T.cprank T :=
    Nat.find_spec (⟨[m, n].prod, Holor.cprankMax_upper_bound T⟩ : ∃ k, Holor.CPRankMax k T)
  obtain ⟨U, V, hUV, hzero⟩ := exists_padded_factor T.cprank T hspec hlt.le
  let k0 : Fin (min m n) := ⟨T.cprank, hlt⟩
  have hU0 : U.det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero k0 (fun i => hzero k0 le_rfl i)
  have hT0 : (subMat T).det = 0 := by
    rw [hUV, Matrix.det_mul, hU0, zero_mul]
  exact hdet hT0

private lemma continuous_subMat (m n : ℕ) : Continuous (subMat (m := m) (n := n)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact continuous_apply _

private lemma zSeq_inj : Function.Injective (fun k : ℕ => Complex.ofReal (((k : ℝ) + 1)⁻¹)) := by
  intro a b hab
  have hre : ((a : ℝ) + 1)⁻¹ = ((b : ℝ) + 1)⁻¹ := Complex.ofReal_inj.mp hab
  have heq : (a : ℝ) + 1 = (b : ℝ) + 1 := inv_inj.mp hre
  have habR : (a : ℝ) = (b : ℝ) := by linarith
  exact Nat.cast_inj.mp habR

theorem isGenericRank_matrix (m n : ℕ) : IsGenericRank [m, n] (min m n) := by
  classical
  let U : Set (Holor ℂ [m, n]) := {T | (subMat T).det ≠ 0}
  refine ⟨U, ?_, ?_, ?_⟩
  · have hcont : Continuous (fun T : Holor ℂ [m, n] => (subMat T).det) :=
      (continuous_subMat m n).matrix_det
    exact isOpen_compl_singleton.preimage hcont
  · rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
    intro T
    rw [mem_closure_iff_nhds]
    intro V hV
    let E0 : Holor ℂ [m, n] := fun idx =>
      match idx.1 with
      | [i, j] => if i = j ∧ i < min m n then 1 else 0
      | _ => 0
    have hE0 : subMat E0 = 1 := by
      ext i j
      simp only [subMat, E0, idx2, Matrix.one_apply, Fin.ext_iff]
      by_cases hij : i.1 = j.1
      · simp [hij, j.2]
      · simp [hij]
    let Pmat : Matrix (Fin (min m n)) (Fin (min m n)) (Polynomial ℂ) := fun i j =>
      Polynomial.C (subMat T i j) + Polynomial.X * Polynomial.C (subMat E0 i j - subMat T i j)
    let P : Polynomial ℂ := Pmat.det
    have hPeval : ∀ z : ℂ, P.eval z = (subMat (fun idx => T idx + z * (E0 idx - T idx))).det := by
      intro z
      change (Polynomial.evalRingHom z) Pmat.det = _
      rw [RingHom.map_det]
      congr 1
      ext i j
      change Polynomial.eval z (Pmat i j) = subMat (fun idx => T idx + z * (E0 idx - T idx)) i j
      simp [Pmat, subMat]
    have hP1 : P.eval 1 = 1 := by
      rw [hPeval 1]
      have heq : (fun idx => T idx + (1 : ℂ) * (E0 idx - T idx)) = E0 := by
        funext idx; ring
      rw [heq, hE0, Matrix.det_one]
    have hPne : P ≠ 0 := by
      intro h0
      rw [h0, Polynomial.eval_zero] at hP1
      exact zero_ne_one hP1
    let zSeq : ℕ → ℂ := fun k => Complex.ofReal (((k : ℝ) + 1)⁻¹)
    let γ : ℕ → Holor ℂ [m, n] := fun k idx => T idx + zSeq k * (E0 idx - T idx)
    have hr_tend : Filter.Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    have hz_tend : Filter.Tendsto zSeq Filter.atTop (𝓝 0) := by
      have h0 : (0 : ℂ) = Complex.ofReal 0 := by simp
      rw [h0]
      exact (Complex.continuous_ofReal.tendsto 0).comp hr_tend
    have hγ_tend : Filter.Tendsto γ Filter.atTop (𝓝 T) := by
      refine tendsto_pi_nhds.mpr fun idx => ?_
      have h0 : T idx = T idx + (0 : ℂ) * (E0 idx - T idx) := by ring
      rw [h0]
      exact tendsto_const_nhds.add (hz_tend.mul tendsto_const_nhds)
    have hev : ∀ᶠ k in Filter.atTop, γ k ∈ V := hγ_tend hV
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let R : Finset ℂ := P.roots.toFinset
    let S : Finset ℕ := Finset.Ico N (N + R.card + 1)
    have hS_card : R.card < S.card := by simp [S]; omega
    have hex_not_root : ∃ k ∈ S, zSeq k ∉ R := by
      by_contra hall
      have hmaps : ∀ k ∈ S, zSeq k ∈ R := fun k hk => by
        by_contra hnr
        exact hall ⟨k, hk, hnr⟩
      have hle := Finset.card_le_card_of_injOn zSeq hmaps (fun a _ b _ h => zSeq_inj h)
      omega
    obtain ⟨k, hkS, hknot⟩ := hex_not_root
    have hkN : N ≤ k := (Finset.mem_Ico.mp hkS).1
    have hkU : γ k ∈ U := by
      show (subMat (γ k)).det ≠ 0
      rw [← hPeval (zSeq k)]
      intro hroot
      apply hknot
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
      exact hroot
    exact ⟨γ k, hN k hkN, hkU⟩
  · intro T hT
    exact le_antisymm (cprank_le_min m n T) (min_le_cprank_of_det_ne_zero hT)

end Arxiv.«0805.3777»
