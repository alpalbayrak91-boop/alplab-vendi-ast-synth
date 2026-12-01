-- SPDX-License-Identifier: MIT
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Filter

namespace Erdos1032

def IsKCritical {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  G.IsCritical k ∧ ∀ e ∈ G.edgeSet, G.IsCriticalEdge e

private def cycleNatAdj (d a b : ℕ) : Prop :=
  a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b = 2 * d + 2) ∨ (b = 0 ∧ a = 2 * d + 2)

private def diracAdj (d : ℕ) (x y : Fin (4 * d + 6)) : Prop :=
  if x.val < 2 * d + 3 then
    if y.val < 2 * d + 3 then cycleNatAdj d x.val y.val else True
  else
    if y.val < 2 * d + 3 then True else cycleNatAdj d (x.val - (2 * d + 3)) (y.val - (2 * d + 3))

private def diracGraph (d : ℕ) : SimpleGraph (Fin (4 * d + 6)) where
  Adj := diracAdj d
  symm := ⟨fun x y h => by
    unfold diracAdj cycleNatAdj at h ⊢
    split_ifs at h ⊢ <;> omega⟩
  loopless := ⟨fun x h => by
    unfold diracAdj cycleNatAdj at h
    split_ifs at h <;> omega⟩

private def mkCol {V α : Type*} {G : SimpleGraph V} (f : V → α)
    (hf : ∀ {u v : V}, G.Adj u v → f u ≠ f v) : G.Coloring α where
  toFun := f
  map_rel' h := (SimpleGraph.top_adj _ _).mpr (hf h)

private lemma col_ne {V α : Type*} {G : SimpleGraph V} (c : G.Coloring α)
    {u v : V} (h : G.Adj u v) : c u ≠ c v :=
  (SimpleGraph.top_adj _ _).mp (c.map_adj h)

private lemma chrom_le_of_col {V : Type*} {G : SimpleGraph V} {n : ℕ}
    (hc : G.Colorable n) : G.chromaticNumber ≤ (n : ℕ∞) := by
  rw [← not_lt, SimpleGraph.lt_chromaticNumber_iff_not_colorable]
  exact fun hnot => hnot hc

private lemma not_cycleNatCol2 (d : ℕ) (f : Fin (2 * d + 3) → Fin 2)
    (hf : ∀ {u v : Fin (2 * d + 3)}, cycleNatAdj d u.val v.val → f u ≠ f v) : False := by
  have hstep : ∀ m : ℕ, (hm : 2 * m < 2 * d + 3) →
      (f ⟨2 * m, hm⟩).val = (f ⟨0, by omega⟩).val := by
    intro m
    induction m with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      have hm0 : 2 * m < 2 * d + 3 := by omega
      let u0 : Fin (2 * d + 3) := ⟨2 * m, hm0⟩
      let u1 : Fin (2 * d + 3) := ⟨2 * m + 1, by omega⟩
      let u2 : Fin (2 * d + 3) := ⟨2 * (m + 1), hm⟩
      have hadj01 : cycleNatAdj d u0.val u1.val := Or.inl rfl
      have hadj12 : cycleNatAdj d u1.val u2.val := Or.inl (by dsimp [u1, u2]; omega)
      have hne01 : (f u0).val ≠ (f u1).val := fun h => hf hadj01 (Fin.ext h)
      have hne12 : (f u1).val ≠ (f u2).val := fun h => hf hadj12 (Fin.ext h)
      have h0 := (f u0).isLt; have h1 := (f u1).isLt; have h2 := (f u2).isLt
      exact (show (f u2).val = (f u0).val by omega).trans (ih hm0)
  have hend := hstep (d + 1) (by omega)
  have hwrap : cycleNatAdj d 0 (2 * (d + 1)) := Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
  exact hf (u := ⟨0, by omega⟩) (v := ⟨2 * (d + 1), by omega⟩) hwrap (Fin.ext hend.symm)

private lemma cycle_three_colors (d : ℕ) (f : Fin (2 * d + 3) → Fin 5)
    (hf : ∀ {u v : Fin (2 * d + 3)}, cycleNatAdj d u.val v.val → f u ≠ f v) :
    ∃ u1 u2 u3 : Fin (2 * d + 3), f u1 ≠ f u2 ∧ f u1 ≠ f u3 ∧ f u2 ≠ f u3 := by
  by_contra hno
  let u0 : Fin (2 * d + 3) := ⟨0, by omega⟩
  let g : Fin (2 * d + 3) → Fin 2 := fun u => if f u = f u0 then 0 else 1
  apply not_cycleNatCol2 d g
  intro u v hadj heq
  have hne := hf hadj
  dsimp only [g] at heq
  by_cases hu : f u = f u0 <;> by_cases hv : f v = f u0
  · exact hne (hu.trans hv.symm)
  · rw [if_pos hu, if_neg hv] at heq; exact absurd (congrArg Fin.val heq) (by omega)
  · rw [if_neg hu, if_pos hv] at heq; exact absurd (congrArg Fin.val heq) (by omega)
  · exact hno ⟨u0, u, v, Ne.symm hu, Ne.symm hv, hne⟩

private def col6Val (d : ℕ) (x : Fin (4 * d + 6)) : ℕ :=
  if x.val < 2 * d + 3 then
    if x.val = 2 * d + 2 then 2 else x.val % 2
  else
    3 + (if x.val - (2 * d + 3) = 2 * d + 2 then 2 else (x.val - (2 * d + 3)) % 2)

private lemma dirac_colorable6 (d : ℕ) : (diracGraph d).Colorable 6 := by
  refine ⟨mkCol (fun x => ⟨col6Val d x, by unfold col6Val; split_ifs <;> omega⟩) ?_⟩
  intro x y hadj heq
  have hval : col6Val d x = col6Val d y := congrArg Fin.val heq
  have hx := x.isLt; have hy := y.isLt
  unfold col6Val at hval
  change diracAdj d x y at hadj
  unfold diracAdj cycleNatAdj at hadj
  split_ifs at hval hadj <;> omega

private lemma dirac_not_colorable5 (d : ℕ) : ¬ (diracGraph d).Colorable 5 := by
  rintro ⟨c⟩
  let f1 : Fin (2 * d + 3) → Fin 5 := fun u => c ⟨u.val, by omega⟩
  let f2 : Fin (2 * d + 3) → Fin 5 := fun v => c ⟨v.val + (2 * d + 3), by omega⟩
  have hf1 : ∀ {u v : Fin (2 * d + 3)}, cycleNatAdj d u.val v.val → f1 u ≠ f1 v := by
    intro u v hadj
    refine col_ne c ?_
    change diracAdj d ⟨u.val, _⟩ ⟨v.val, _⟩
    unfold diracAdj
    rw [if_pos u.isLt, if_pos v.isLt]
    exact hadj
  have hf2 : ∀ {u v : Fin (2 * d + 3)}, cycleNatAdj d u.val v.val → f2 u ≠ f2 v := by
    intro u v hadj
    refine col_ne c ?_
    change diracAdj d ⟨u.val + (2 * d + 3), _⟩ ⟨v.val + (2 * d + 3), _⟩
    unfold diracAdj; dsimp only
    rw [if_neg (by omega), if_neg (by omega)]
    simpa using hadj
  have hcross : ∀ (u v : Fin (2 * d + 3)), f1 u ≠ f2 v := by
    intro u v
    refine col_ne c ?_
    change diracAdj d ⟨u.val, _⟩ ⟨v.val + (2 * d + 3), _⟩
    unfold diracAdj; dsimp only
    rw [if_pos u.isLt, if_neg (by omega)]
    trivial
  obtain ⟨u1, u2, u3, hu12, hu13, hu23⟩ := cycle_three_colors d f1 hf1
  obtain ⟨v1, v2, v3, hv12, hv13, hv23⟩ := cycle_three_colors d f2 hf2
  let sixMap : Fin 6 → Fin 5 := fun i =>
    if i.val = 0 then f1 u1
    else if i.val = 1 then f1 u2
    else if i.val = 2 then f1 u3
    else if i.val = 3 then f2 v1
    else if i.val = 4 then f2 v2
    else f2 v3
  have hinj : Function.Injective sixMap := by
    intro i j hij
    have hi := i.isLt; have hj := j.isLt
    dsimp only [sixMap] at hij
    split_ifs at hij <;>
      first
      | exact Fin.ext (by omega)
      | exact absurd hij (by assumption)
      | exact absurd hij.symm (by assumption)
      | exact absurd hij (hcross _ _)
      | exact absurd hij.symm (hcross _ _)
  have hcard := Fintype.card_le_of_injective sixMap hinj
  simp only [Fintype.card_fin] at hcard
  omega

private lemma dirac_chrom_eq6 (d : ℕ) : (diracGraph d).chromaticNumber = 6 := by
  apply le_antisymm
  · exact chrom_le_of_col (dirac_colorable6 d)
  · exact (SimpleGraph.le_chromaticNumber_iff_not_colorable (n := 6) (by omega)).mpr (dirac_not_colorable5 d)

private def colDelVertVal (d : ℕ) (w x : Fin (4 * d + 6)) : ℕ :=
  let k := 2 * d + 3
  if w.val < k then
    if x.val < k then
      if x.val < w.val then x.val % 2 else (x.val + 1) % 2
    else
      2 + (if x.val - k = 2 * d + 2 then 2 else (x.val - k) % 2)
  else
    if x.val < k then
      2 + (if x.val = 2 * d + 2 then 2 else x.val % 2)
    else
      if x.val - k < w.val - k then (x.val - k) % 2 else (x.val - k + 1) % 2

private lemma dirac_isCriticalVert (d : ℕ) (w : Fin (4 * d + 6)) :
    (⊤ : (diracGraph d).Subgraph).IsCriticalVertex w := by
  unfold SimpleGraph.Subgraph.IsCriticalVertex SimpleGraph.Subgraph.IsCriticalVerts
  have htop : (⊤ : (diracGraph d).Subgraph).coe.chromaticNumber = 6 := by
    apply le_antisymm
    · apply chrom_le_of_col
      refine ⟨mkCol (fun x => ⟨col6Val d x.val, by unfold col6Val; split_ifs <;> omega⟩) ?_⟩
      intro x y hadj heq
      have hval : col6Val d x.val = col6Val d y.val := congrArg Fin.val heq
      have hadjG : diracAdj d x.val y.val := (SimpleGraph.Subgraph.coe_adj _ _ _).mp hadj |>.adj_sub
      have hx := x.val.isLt; have hy := y.val.isLt
      unfold col6Val at hval; unfold diracAdj cycleNatAdj at hadjG
      split_ifs at hval hadjG <;> omega
    · refine (SimpleGraph.le_chromaticNumber_iff_not_colorable (G := (⊤ : (diracGraph d).Subgraph).coe) (n := 6) (by omega)).mpr ?_
      rintro ⟨c⟩
      refine dirac_not_colorable5 d ⟨mkCol (fun v => c ⟨v, trivial⟩) ?_⟩
      intro u v hadj
      exact col_ne c ((SimpleGraph.Subgraph.coe_adj _ _ _).mpr ((SimpleGraph.Subgraph.top_adj).mpr hadj))
  rw [htop]
  apply lt_of_le_of_lt (b := (5 : ℕ∞))
  · apply chrom_le_of_col
    refine ⟨mkCol (fun x => ⟨colDelVertVal d w x.val, by unfold colDelVertVal; dsimp only; split_ifs <;> omega⟩) ?_⟩
    intro x y hadj heq
    have hval : colDelVertVal d w x.val = colDelVertVal d w y.val := congrArg Fin.val heq
    have hx_ne : x.val.val ≠ w.val := by
      intro h_eq
      have hx_mem := x.property
      simp [SimpleGraph.Subgraph.deleteVerts_verts] at hx_mem
      exact hx_mem (Fin.ext h_eq)
    have hy_ne : y.val.val ≠ w.val := by
      intro h_eq
      have hy_mem := y.property
      simp [SimpleGraph.Subgraph.deleteVerts_verts] at hy_mem
      exact hy_mem (Fin.ext h_eq)
    have hadjG : diracAdj d x.val y.val := ((SimpleGraph.Subgraph.coe_adj _ _ _).mp hadj).adj_sub
    have hx := x.val.isLt; have hy := y.val.isLt; have hw := w.isLt
    unfold colDelVertVal at hval; dsimp only at hval
    unfold diracAdj cycleNatAdj at hadjG
    split_ifs at hval hadjG <;> omega
  · norm_num

private def cutIdx (d a b : ℕ) : ℕ :=
  if a = 0 then
    if b = 2 * d + 2 then 2 * d + 2 else 0
  else if b = 0 then
    if a = 2 * d + 2 then 2 * d + 2 else 0
  else if a < b then a else b

private def colSameCycle (d a b u : ℕ) : ℕ :=
  if u ≤ cutIdx d a b then u % 2 else (u + 1) % 2

private def colOtherCycle (d u : ℕ) : ℕ :=
  2 + (if u = 2 * d + 2 then 2 else u % 2)

private def colPunc1 (w u : ℕ) : ℕ :=
  if u = w then 0 else 1 + (if u < w then u % 2 else (u + 1) % 2)

private def colPunc3 (w u : ℕ) : ℕ :=
  if u = w then 0 else 3 + (if u < w then u % 2 else (u + 1) % 2)

private lemma colSameCycle_lt (d a b u : ℕ) : colSameCycle d a b u < 5 := by
  unfold colSameCycle; split_ifs <;> omega

private lemma colOtherCycle_lt (d u : ℕ) : colOtherCycle d u < 5 := by
  unfold colOtherCycle; split_ifs <;> omega

private lemma colPunc1_lt (w u : ℕ) : colPunc1 w u < 5 := by
  unfold colPunc1; split_ifs <;> omega

private lemma colPunc3_lt (w u : ℕ) : colPunc3 w u < 5 := by
  unfold colPunc3; split_ifs <;> omega

private lemma colSameCycle_proper (d a b u v : ℕ)
    (ha : a < 2 * d + 3) (hb : b < 2 * d + 3) (hu : u < 2 * d + 3) (hv : v < 2 * d + 3)
    (hab : cycleNatAdj d a b) (huv : cycleNatAdj d u v)
    (hne1 : ¬ (u = a ∧ v = b)) (hne2 : ¬ (u = b ∧ v = a)) :
    colSameCycle d a b u ≠ colSameCycle d a b v := by
  unfold cycleNatAdj at hab huv
  unfold colSameCycle cutIdx
  split_ifs <;> omega

private lemma colOtherCycle_proper (d u v : ℕ)
    (hu : u < 2 * d + 3) (hv : v < 2 * d + 3) (huv : cycleNatAdj d u v) :
    colOtherCycle d u ≠ colOtherCycle d v := by
  unfold cycleNatAdj at huv
  unfold colOtherCycle
  split_ifs <;> omega

private lemma colPunc1_proper (d w u v : ℕ)
    (_hw : w < 2 * d + 3) (_hu : u < 2 * d + 3) (_hv : v < 2 * d + 3) (huv : cycleNatAdj d u v) :
    colPunc1 w u ≠ colPunc1 w v := by
  unfold cycleNatAdj at huv
  unfold colPunc1
  split_ifs <;> omega

private lemma colPunc3_proper (d w u v : ℕ)
    (_hw : w < 2 * d + 3) (_hu : u < 2 * d + 3) (_hv : v < 2 * d + 3) (huv : cycleNatAdj d u v) :
    colPunc3 w u ≠ colPunc3 w v := by
  unfold cycleNatAdj at huv
  unfold colPunc3
  split_ifs <;> omega

private lemma colSame_ne_other (d a b u v : ℕ) :
    colSameCycle d a b u ≠ colOtherCycle d v := by
  unfold colSameCycle colOtherCycle
  split_ifs <;> omega

private lemma colPunc1_ne_punc3 (w1 w2 u v : ℕ) (hne : ¬ (u = w1 ∧ v = w2)) :
    colPunc1 w1 u ≠ colPunc3 w2 v := by
  unfold colPunc1 colPunc3
  split_ifs <;> omega

private def colDelEdgeVal (d : ℕ) (w1 w2 x : Fin (4 * d + 6)) : ℕ :=
  let k := 2 * d + 3
  if w1.val < k then
    if w2.val < k then
      if x.val < k then colSameCycle d w1.val w2.val x.val else colOtherCycle d (x.val - k)
    else
      if x.val < k then colPunc1 w1.val x.val else colPunc3 (w2.val - k) (x.val - k)
  else
    if w2.val < k then
      if x.val < k then colPunc1 w2.val x.val else colPunc3 (w1.val - k) (x.val - k)
    else
      if x.val < k then colOtherCycle d x.val else colSameCycle d (w1.val - k) (w2.val - k) (x.val - k)

private lemma colDelEdgeVal_lt (d : ℕ) (w1 w2 x : Fin (4 * d + 6)) :
    colDelEdgeVal d w1 w2 x < 5 := by
  unfold colDelEdgeVal; dsimp only
  split_ifs
  · exact colSameCycle_lt _ _ _ _
  · exact colOtherCycle_lt _ _
  · exact colPunc1_lt _ _
  · exact colPunc3_lt _ _
  · exact colPunc1_lt _ _
  · exact colPunc3_lt _ _
  · exact colOtherCycle_lt _ _
  · exact colSameCycle_lt _ _ _ _

private lemma dirac_isCriticalEdge (d : ℕ) {e : Sym2 (Fin (4 * d + 6))} (he : e ∈ (diracGraph d).edgeSet) :
    (diracGraph d).IsCriticalEdge e := by
  induction e using Sym2.ind with
  | _ w1 w2 =>
    rw [SimpleGraph.mem_edgeSet] at he
    have hw_adj : diracAdj d w1 w2 := he
    unfold SimpleGraph.IsCriticalEdge SimpleGraph.IsCriticalEdges
    rw [dirac_chrom_eq6]
    apply lt_of_le_of_lt (b := (5 : ℕ∞))
    · apply chrom_le_of_col
      refine ⟨mkCol (fun x => ⟨colDelEdgeVal d w1 w2 x, colDelEdgeVal_lt d w1 w2 x⟩) ?_⟩
      intro x y hadj_del heq
      rw [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hadj_del
      rcases hadj_del with ⟨hadjG, hnot_edge⟩
      have hne1 : ¬ (x.val = w1.val ∧ y.val = w2.val) := fun ⟨a, b⟩ => hnot_edge (Or.inl ⟨Fin.ext a, Fin.ext b⟩)
      have hne2 : ¬ (x.val = w2.val ∧ y.val = w1.val) := fun ⟨a, b⟩ => hnot_edge (Or.inr ⟨Fin.ext a, Fin.ext b⟩)
      have hval : colDelEdgeVal d w1 w2 x = colDelEdgeVal d w1 w2 y := congrArg Fin.val heq
      have hx := x.isLt; have hy := y.isLt; have hw1 := w1.isLt; have hw2 := w2.isLt
      change diracAdj d x y at hadjG
      unfold colDelEdgeVal at hval; dsimp only at hval
      unfold diracAdj at hadjG hw_adj
      by_cases c_w1 : w1.val < 2 * d + 3 <;> by_cases c_w2 : w2.val < 2 * d + 3
      · rw [if_pos c_w1, if_pos c_w2, if_pos c_w1, if_pos c_w2] at hval
        rw [if_pos c_w1, if_pos c_w2] at hw_adj
        by_cases c_x : x.val < 2 * d + 3 <;> by_cases c_y : y.val < 2 * d + 3
        · rw [if_pos c_x, if_pos c_y] at hval hadjG
          exact colSameCycle_proper d w1.val w2.val x.val y.val c_w1 c_w2 c_x c_y hw_adj hadjG hne1 hne2 hval
        · rw [if_pos c_x, if_neg c_y] at hval
          exact colSame_ne_other _ _ _ _ _ hval
        · rw [if_neg c_x, if_pos c_y] at hval
          exact (colSame_ne_other _ _ _ _ _ hval.symm)
        · rw [if_neg c_x, if_neg c_y] at hval hadjG
          exact colOtherCycle_proper d (x.val - (2 * d + 3)) (y.val - (2 * d + 3)) (by omega) (by omega) hadjG hval
      · rw [if_pos c_w1, if_neg c_w2, if_pos c_w1, if_neg c_w2] at hval
        by_cases c_x : x.val < 2 * d + 3 <;> by_cases c_y : y.val < 2 * d + 3
        · rw [if_pos c_x, if_pos c_y] at hval hadjG
          exact colPunc1_proper d w1.val x.val y.val c_w1 c_x c_y hadjG hval
        · rw [if_pos c_x, if_neg c_y] at hval
          exact colPunc1_ne_punc3 w1.val (w2.val - (2 * d + 3)) x.val (y.val - (2 * d + 3)) (by omega) hval
        · rw [if_neg c_x, if_pos c_y] at hval
          exact colPunc1_ne_punc3 w1.val (w2.val - (2 * d + 3)) y.val (x.val - (2 * d + 3)) (by omega) hval.symm
        · rw [if_neg c_x, if_neg c_y] at hval hadjG
          exact colPunc3_proper d (w2.val - (2 * d + 3)) (x.val - (2 * d + 3)) (y.val - (2 * d + 3)) (by omega) (by omega) (by omega) hadjG hval
      · rw [if_neg c_w1, if_pos c_w2, if_neg c_w1, if_pos c_w2] at hval
        by_cases c_x : x.val < 2 * d + 3 <;> by_cases c_y : y.val < 2 * d + 3
        · rw [if_pos c_x, if_pos c_y] at hval hadjG
          exact colPunc1_proper d w2.val x.val y.val c_w2 c_x c_y hadjG hval
        · rw [if_pos c_x, if_neg c_y] at hval
          exact colPunc1_ne_punc3 w2.val (w1.val - (2 * d + 3)) x.val (y.val - (2 * d + 3)) (by omega) hval
        · rw [if_neg c_x, if_pos c_y] at hval
          exact colPunc1_ne_punc3 w2.val (w1.val - (2 * d + 3)) y.val (x.val - (2 * d + 3)) (by omega) hval.symm
        · rw [if_neg c_x, if_neg c_y] at hval hadjG
          exact colPunc3_proper d (w1.val - (2 * d + 3)) (x.val - (2 * d + 3)) (y.val - (2 * d + 3)) (by omega) (by omega) (by omega) hadjG hval
      · rw [if_neg c_w1, if_neg c_w2, if_neg c_w1, if_neg c_w2] at hval
        rw [if_neg c_w1, if_neg c_w2] at hw_adj
        by_cases c_x : x.val < 2 * d + 3 <;> by_cases c_y : y.val < 2 * d + 3
        · rw [if_pos c_x, if_pos c_y] at hval hadjG
          exact colOtherCycle_proper d x.val y.val c_x c_y hadjG hval
        · rw [if_pos c_x, if_neg c_y] at hval
          exact (colSame_ne_other _ _ _ _ _ hval.symm)
        · rw [if_neg c_x, if_pos c_y] at hval
          exact colSame_ne_other _ _ _ _ _ hval
        · rw [if_neg c_x, if_neg c_y] at hval hadjG
          exact colSameCycle_proper d (w1.val - (2 * d + 3)) (w2.val - (2 * d + 3)) (x.val - (2 * d + 3)) (y.val - (2 * d + 3)) (by omega) (by omega) (by omega) (by omega) hw_adj hadjG (by omega) (by omega) hval
    · norm_num
private def nbrMapVal (d : ℕ) (x : Fin (4 * d + 6)) (i : Fin (2 * d + 5)) : ℕ :=
  let k := 2 * d + 3
  if x.val < k then
    if i.val < k then i.val + k
    else if i.val = k then (if x.val = 0 then 2 * d + 2 else x.val - 1)
    else (if x.val = 2 * d + 2 then 0 else x.val + 1)
  else
    if i.val < k then i.val
    else if i.val = k then k + (if x.val - k = 0 then 2 * d + 2 else x.val - k - 1)
    else k + (if x.val - k = 2 * d + 2 then 0 else x.val - k + 1)

private def nbrMap (d : ℕ) (x : Fin (4 * d + 6)) (i : Fin (2 * d + 5)) : Fin (4 * d + 6) :=
  ⟨nbrMapVal d x i, by
    have hx := x.isLt; have hi := i.isLt
    unfold nbrMapVal; dsimp only; split_ifs <;> omega⟩

open scoped Classical in
private lemma dirac_minDegree_ge (d : ℕ) : 2 * d + 5 ≤ (diracGraph d).minDegree := by
  have : Nonempty (Fin (4 * d + 6)) := ⟨⟨0, by omega⟩⟩
  apply SimpleGraph.le_minDegree_of_forall_le_degree
  intro x
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hinj : Function.Injective (nbrMap d x) := by
    intro i j hij
    have hval : nbrMapVal d x i = nbrMapVal d x j := congrArg Fin.val hij
    have hx := x.isLt; have hi := i.isLt; have hj := j.isLt
    unfold nbrMapVal at hval; dsimp only at hval
    split_ifs at hval <;> exact Fin.ext (by omega)
  have hsub : Finset.univ.image (nbrMap d x) ⊆ (diracGraph d).neighborFinset x := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨i, _, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    change diracAdj d x (nbrMap d x i)
    have hx := x.isLt; have hi := i.isLt
    unfold nbrMap nbrMapVal diracAdj cycleNatAdj; dsimp only
    split_ifs <;> omega
  calc 2 * d + 5
    _ = (Finset.univ : Finset (Fin (2 * d + 5))).card := by simp
    _ = (Finset.univ.image (nbrMap d x)).card := (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((diracGraph d).neighborFinset x).card := Finset.card_le_card hsub

open scoped Classical in
theorem erdos_1032.variants.dirac_six :
    ∃ᶠ n : ℕ in atTop,
      ∃ G : SimpleGraph (Fin n), IsKCritical G 6 ∧ (n : ℝ) / 2 < (G.minDegree : ℝ) := by
  rw [Filter.frequently_atTop]
  intro N
  refine ⟨4 * N + 6, by omega, diracGraph N, ?_, ?_⟩
  · exact ⟨⟨dirac_chrom_eq6 N, dirac_isCriticalVert N⟩, fun e he => dirac_isCriticalEdge N he⟩
  · have hdeg : (2 * N + 5 : ℝ) ≤ ((diracGraph N).minDegree : ℝ) := by
      exact_mod_cast dirac_minDegree_ge N
    have hlt : ((4 * N + 6 : ℕ) : ℝ) / 2 < (2 * N + 5 : ℝ) := by
      push_cast; linarith
    exact lt_of_lt_of_le hlt hdeg

end Erdos1032
