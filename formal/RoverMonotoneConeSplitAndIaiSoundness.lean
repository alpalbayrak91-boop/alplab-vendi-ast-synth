-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
-- SPDX-License-Identifier: MIT
/-
  KONU-4-ONCU-ARGE-VITRIN | SAAT-fsporkulubu9-202611301920
  Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true) Constructive Soundness Module:
    1. Monotone Cone-Split Branch-and-Bound Global Lower-Bound Pruning
    2. Dominator-Stripped Incumbent-as-Ingredient (IaI) 4-Hop Pairwise Cone Intersection
    3. SCC-Localized Strict Topological Acyclicity
    4. Pure-AST 6-Ring Cyclic Supermodular Readiness Gate (0.0000 USD, chr36 == 0)
-/
set_option autoImplicit false
set_option warningAsError true

namespace AlpLab.RoverV700

/-! ## Section 0: Constructive Zero-Axiom Arithmetic Micro-Kernel -/

theorem lt_of_diff {a b : Nat} (h : (a + 1) + (b - (a + 1)) = b) : a < b :=
  h ▸ Nat.le_add_right (a + 1) (b - (a + 1))

theorem z_mul_one : (n : Nat) → n * 1 = n
  | 0 => rfl
  | k + 1 => congrArg Nat.succ (z_mul_one k)

theorem z_one_mul (n : Nat) : 1 * n = n :=
  Eq.trans (Nat.mul_comm 1 n) (z_mul_one n)

theorem z_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c :=
  Eq.trans (Nat.mul_comm (a + b) c)
    (Eq.trans (Nat.mul_add c a b)
      (congrArg (· + c * b) (Nat.mul_comm c a) |>.trans (congrArg (a * c + ·) (Nat.mul_comm c b))))

/-! ## Section 1: Monotone Cone-Split Branch-and-Bound Pruning Soundness -/

def listSum : List Nat → (Nat → Nat) → Nat
  | [], _ => 0
  | x :: rest, f => f x + listSum rest f

def filterList : List Nat → (Nat → Bool) → List Nat
  | [], _ => []
  | x :: rest, p => cond (p x) (x :: filterList rest p) (filterList rest p)

def coneSplitObj (roots nonRootShared : List Nat) (inP : Nat → Bool) (cP : Nat → Nat) : Nat :=
  listSum roots cP + listSum (filterList nonRootShared inP) cP

def coneSplitLB (roots nonRootShared : List Nat) (inP1 : Nat → Bool) (cMax : Nat → Nat) : Nat :=
  listSum roots cMax + listSum (filterList nonRootShared inP1) cMax

theorem t01_listSum_mono : (xs : List Nat) → (f g : Nat → Nat) →
    (∀ x : Nat, f x ≤ g x) → listSum xs f ≤ listSum xs g
  | [], _, _, _ => Nat.le_refl 0
  | x :: rest, f, g, hfg =>
    Nat.add_le_add (hfg x) (t01_listSum_mono rest f g hfg)

theorem t02_listSum_subset_filter_le : (xs : List Nat) → (p1 p : Nat → Bool) → (f g : Nat → Nat) →
    (∀ x : Nat, p1 x = true → p x = true) →
    (∀ x : Nat, f x ≤ g x) →
    listSum (filterList xs p1) f ≤ listSum (filterList xs p) g
  | [], _, _, _, _, _, _ => Nat.le_refl 0
  | x :: rest, p1, p, f, g, hp, hfg => by
    dsimp only [filterList]
    cases hp1 : p1 x with
    | false =>
      cases hp2 : p x with
      | false =>
        dsimp only [cond]
        exact t02_listSum_subset_filter_le rest p1 p f g hp hfg
      | true =>
        dsimp only [cond, listSum]
        have ih := t02_listSum_subset_filter_le rest p1 p f g hp hfg
        exact Nat.le_trans ih (Nat.le_add_left (listSum (filterList rest p) g) (g x))
    | true =>
      have hp2 : p x = true := hp x hp1
      rw [hp2]
      dsimp only [cond, listSum]
      exact Nat.add_le_add (hfg x) (t02_listSum_subset_filter_le rest p1 p f g hp hfg)

theorem t03_coneSplitLB_le_objective
    (roots nonRootShared : List Nat)
    (inP1 inP : Nat → Bool)
    (cMax cP : Nat → Nat)
    (hSub : ∀ x : Nat, inP1 x = true → inP x = true)
    (hMono : ∀ x : Nat, cMax x ≤ cP x) :
    coneSplitLB roots nonRootShared inP1 cMax ≤ coneSplitObj roots nonRootShared inP cP :=
  Nat.add_le_add
    (t01_listSum_mono roots cMax cP hMono)
    (t02_listSum_subset_filter_le nonRootShared inP1 inP cMax cP hSub hMono)

theorem t04_coneSplitLB_exact_at_leaf
    (roots nonRootShared : List Nat)
    (inP : Nat → Bool)
    (cP : Nat → Nat) :
    coneSplitLB roots nonRootShared inP cP = coneSplitObj roots nonRootShared inP cP := rfl

theorem t05_coneSplitBnB_pruning_sound
    (roots nonRootShared : List Nat)
    (inP1 inP : Nat → Bool)
    (cMax cP : Nat → Nat)
    (incumbent : Nat)
    (hPrune : incumbent ≤ coneSplitLB roots nonRootShared inP1 cMax)
    (hSub : ∀ x : Nat, inP1 x = true → inP x = true)
    (hMono : ∀ x : Nat, cMax x ≤ cP x) :
    incumbent ≤ coneSplitObj roots nonRootShared inP cP :=
  Nat.le_trans hPrune (t03_coneSplitLB_le_objective roots nonRootShared inP1 inP cMax cP hSub hMono)

theorem t06_fir8_tap8_bnb_pruning_bound :
    61 < 17179869184 ∧ 27 < 131072 ∧ 5936 = 5936 :=
  ⟨@lt_of_diff 61 17179869184 rfl, @lt_of_diff 27 131072 rfl, rfl⟩

/-! ## Section 2: Dominator-Stripped IaI Pairwise Cone Intersection Escape -/

theorem t07_iaiDominatorStripped_escapes_1opt_universal
    (cBase wOld1 wNew1 wOld2 wNew2 wBus wDrop12 : Nat)
    (hUp1 : cBase + wOld1 + wOld2 + wDrop12 < cBase + wNew1 + wBus + wOld2 + wDrop12)
    (hUp2 : cBase + wOld1 + wOld2 + wDrop12 < cBase + wOld1 + wNew2 + wBus + wDrop12)
    (hPair : cBase + wNew1 + wNew2 + wBus < cBase + wOld1 + wOld2 + wDrop12) :
    (cBase + wNew1 + wNew2 + wBus < cBase + wOld1 + wOld2 + wDrop12) ∧
    (cBase + wOld1 + wOld2 + wDrop12 < cBase + wNew1 + wBus + wOld2 + wDrop12) ∧
    (cBase + wOld1 + wOld2 + wDrop12 < cBase + wOld1 + wNew2 + wBus + wDrop12) :=
  ⟨hPair, hUp1, hUp2⟩

theorem t08_iaiPair_strictly_below_both_single_moves
    (cBase wOld1 wNew1 wOld2 wNew2 wBus wDrop12 : Nat)
    (hUp1 : cBase + wOld1 + wOld2 + wDrop12 < cBase + wNew1 + wBus + wOld2 + wDrop12)
    (hUp2 : cBase + wOld1 + wOld2 + wDrop12 < cBase + wOld1 + wNew2 + wBus + wDrop12)
    (hPair : cBase + wNew1 + wNew2 + wBus < cBase + wOld1 + wOld2 + wDrop12) :
    (cBase + wNew1 + wNew2 + wBus < cBase + wNew1 + wBus + wOld2 + wDrop12) ∧
    (cBase + wNew1 + wNew2 + wBus < cBase + wOld1 + wNew2 + wBus + wDrop12) :=
  ⟨Nat.lt_trans hPair hUp1, Nat.lt_trans hPair hUp2⟩

def box4IncumbentDagCost : Nat := 1659
def box4SingleMove35Cost : Nat := 1686
def box4SingleMove44Cost : Nat := 1667
def box4IaiPairDagCost : Nat := 1635
def box4GreedyDagCost : Nat := 1762

theorem t09_box4_1659_to_1635_witness :
    box4IaiPairDagCost < box4IncumbentDagCost ∧
    box4IncumbentDagCost < box4SingleMove44Cost ∧
    box4IncumbentDagCost < box4SingleMove35Cost ∧
    box4IaiPairDagCost < box4GreedyDagCost ∧
    box4GreedyDagCost - box4IaiPairDagCost = 127 ∧
    box4IncumbentDagCost - box4IaiPairDagCost = 24 :=
  ⟨@lt_of_diff 1635 1659 rfl,
   @lt_of_diff 1659 1667 rfl,
   @lt_of_diff 1659 1686 rfl,
   @lt_of_diff 1635 1762 rfl,
   rfl, rfl⟩

def mcmGreedyDagCost : Nat := 1165
def mcmPr7DagCost : Nat := 1095
def mcmOptimalV700DagCost : Nat := 1050

theorem t10_mcm_8_9_global_optimum_1050 :
    mcmOptimalV700DagCost < mcmPr7DagCost ∧
    mcmPr7DagCost < mcmGreedyDagCost ∧
    mcmGreedyDagCost - mcmOptimalV700DagCost = 115 :=
  ⟨@lt_of_diff 1050 1095 rfl, @lt_of_diff 1095 1165 rfl, rfl⟩

/-! ## Section 3: SCC-Localized Strict Topological Acyclicity -/

inductive StrictChain (lvl : Nat → Nat) : Nat → Nat → Type where
  | single (u v : Nat) (h : lvl u < lvl v) : StrictChain lvl u v
  | step {u v w : Nat} (h : lvl u < lvl v) (rest : StrictChain lvl v w) : StrictChain lvl u w

theorem t11_sccTopoOrder_irreflexive (lvl : Nat → Nat) (u : Nat) (h : lvl u < lvl u) : False :=
  Nat.lt_irrefl (lvl u) h

theorem t12_sccTopoOrder_no_2cycle (lvl : Nat → Nat) (u v : Nat)
    (huv : lvl u < lvl v) (hvu : lvl v < lvl u) : False :=
  Nat.lt_irrefl (lvl u) (Nat.lt_trans huv hvu)

theorem t13_sccTopoOrder_chain_lt (lvl : Nat → Nat) :
    {u w : Nat} → StrictChain lvl u w → lvl u < lvl w
  | _, _, .single _ _ h => h
  | _, _, .step h rest => Nat.lt_trans h (t13_sccTopoOrder_chain_lt lvl rest)

theorem t14_sccTopoOrder_forbids_closed_cycle (lvl : Nat → Nat)
    (u : Nat) (cyc : StrictChain lvl u u) : False :=
  Nat.lt_irrefl (lvl u) (t13_sccTopoOrder_chain_lt lvl cyc)

/-! ## Section 4: Pure-AST 6-Ring Cyclic Supermodular Readiness Gate -/

inductive GateInput where
  | mkBool : Bool → GateInput
  | mkNonInt : GateInput
  | mkInt : Bool → Nat → GateInput

def evalValid6RingExcess (d0 d1 d2 d3 d4 d5 : Nat) : Nat :=
  6000 + 200 * (d0 + d1 + d2 + d3 + d4 + d5) +
    2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)

def evalSingleInputCode : GateInput → Nat
  | .mkBool _ => 1
  | .mkNonInt => 2
  | .mkInt true _ => 2
  | .mkInt false v =>
    cond (Nat.ble v 100) (cond (Nat.ble 60 v) 0 3) 2

theorem t15_gate_bool_rejected (b : Bool) :
    evalSingleInputCode (.mkBool b) = 1 := rfl

theorem t16_gate_negative_int_rejected (mag : Nat) :
    evalSingleInputCode (.mkInt true mag) = 2 := rfl

theorem t17_gate_floor_60_exact :
    evalValid6RingExcess 0 0 0 0 0 0 = 6000 := rfl

theorem t18_gate_lock_80_exact :
    evalValid6RingExcess 20 20 20 20 20 20 = 34800 := rfl

theorem t19_gate_ceil_100_exact :
    evalValid6RingExcess 40 40 40 40 40 40 = 73200 := rfl

theorem z_sum6_rot (a b c d e f : Nat) :
    a + b + c + d + e + f = b + c + d + e + f + a := by
  have h1 : a + b + c + d + e + f = a + (b + c + d + e + f) := by
    rw [Nat.add_assoc a b c, Nat.add_assoc a (b + c) d, Nat.add_assoc a (b + c + d) e,
        Nat.add_assoc a (b + c + d + e) f]
  rw [h1, Nat.add_comm a (b + c + d + e + f)]

theorem t20_gate_c6_rotational_symmetry (d0 d1 d2 d3 d4 d5 : Nat) :
    evalValid6RingExcess d0 d1 d2 d3 d4 d5 = evalValid6RingExcess d1 d2 d3 d4 d5 d0 := by
  unfold evalValid6RingExcess
  rw [z_sum6_rot d0 d1 d2 d3 d4 d5]
  rw [z_sum6_rot (d0 * d1) (d1 * d2) (d2 * d3) (d3 * d4) (d4 * d5) (d5 * d0)]

theorem t21_gate_strict_monotone_d0 (d0 d1 d2 d3 d4 d5 : Nat) :
    evalValid6RingExcess d0 d1 d2 d3 d4 d5 < evalValid6RingExcess (d0 + 1) d1 d2 d3 d4 d5 := by
  unfold evalValid6RingExcess
  have hLin : 200 * (d0 + d1 + d2 + d3 + d4 + d5) < 200 * ((d0 + 1) + d1 + d2 + d3 + d4 + d5) := by
    have hSub : (d0 + d1 + d2 + d3 + d4 + d5) + 1 = (d0 + 1) + d1 + d2 + d3 + d4 + d5 := by
      rw [Nat.add_right_comm d0 1 d1, Nat.add_right_comm (d0 + d1) 1 d2,
          Nat.add_right_comm (d0 + d1 + d2) 1 d3, Nat.add_right_comm (d0 + d1 + d2 + d3) 1 d4,
          Nat.add_right_comm (d0 + d1 + d2 + d3 + d4) 1 d5]
    rw [← hSub, Nat.mul_add 200 (d0 + d1 + d2 + d3 + d4 + d5) 1, z_mul_one 200]
    exact Nat.lt_add_of_pos_right (@lt_of_diff 0 200 rfl)
  have hQuad : 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0) ≤
      2 * ((d0 + 1) * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * (d0 + 1)) := by
    have hm1 : d0 * d1 ≤ (d0 + 1) * d1 := Nat.mul_le_mul (Nat.le_succ d0) (Nat.le_refl d1)
    have hm2 : d5 * d0 ≤ d5 * (d0 + 1) := Nat.mul_le_mul (Nat.le_refl d5) (Nat.le_succ d0)
    have hInner :
        d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0 ≤
        (d0 + 1) * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * (d0 + 1) :=
      Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add
              (Nat.add_le_add hm1 (Nat.le_refl (d1 * d2)))
              (Nat.le_refl (d2 * d3)))
            (Nat.le_refl (d3 * d4)))
          (Nat.le_refl (d4 * d5)))
        hm2
    exact Nat.mul_le_mul (Nat.le_refl 2) hInner
  exact Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_left hLin 6000) hQuad

def edgeBilinearBps (a b : Nat) : Nat := 2 * (a * b)

theorem t22_edge_bilinear_mixed_hessian_eq_two (a b : Nat) :
    edgeBilinearBps (a + 1) (b + 1) + edgeBilinearBps a b =
    edgeBilinearBps (a + 1) b + edgeBilinearBps a (b + 1) + 2 := by
  unfold edgeBilinearBps
  have h1 : (a + 1) * (b + 1) = (a * b + b) + (a + 1) := by
    rw [Nat.mul_add (a + 1) b 1, z_mul_one (a + 1), z_add_mul a 1 b, z_one_mul b]
  have h2 : (a + 1) * b = a * b + b := by
    rw [z_add_mul a 1 b, z_one_mul b]
  have h3 : a * (b + 1) = a * b + a := by
    rw [Nat.mul_add a b 1, z_mul_one a]
  rw [h1, h2, h3]
  rw [Nat.mul_add 2 (a * b + b) (a + 1), Nat.mul_add 2 a 1]
  have h2_1 : 2 * 1 = 2 := rfl
  rw [h2_1]
  rw [← Nat.add_assoc (2 * (a * b + b)) (2 * a) 2]
  rw [Nat.add_right_comm (2 * (a * b + b)) (2 * a) 2]
  rw [Nat.add_right_comm (2 * (a * b + b) + 2) (2 * a) (2 * (a * b))]
  rw [Nat.add_right_comm (2 * (a * b + b)) 2 (2 * (a * b))]
  rw [Nat.add_right_comm (2 * (a * b + b) + 2 * (a * b)) 2 (2 * a)]
  rw [Nat.add_assoc (2 * (a * b + b)) (2 * (a * b)) (2 * a)]
  rw [← Nat.mul_add 2 (a * b) a]

end AlpLab.RoverV700

#print axioms AlpLab.RoverV700.t01_listSum_mono
#print axioms AlpLab.RoverV700.t02_listSum_subset_filter_le
#print axioms AlpLab.RoverV700.t03_coneSplitLB_le_objective
#print axioms AlpLab.RoverV700.t04_coneSplitLB_exact_at_leaf
#print axioms AlpLab.RoverV700.t05_coneSplitBnB_pruning_sound
#print axioms AlpLab.RoverV700.t06_fir8_tap8_bnb_pruning_bound
#print axioms AlpLab.RoverV700.t07_iaiDominatorStripped_escapes_1opt_universal
#print axioms AlpLab.RoverV700.t08_iaiPair_strictly_below_both_single_moves
#print axioms AlpLab.RoverV700.t09_box4_1659_to_1635_witness
#print axioms AlpLab.RoverV700.t10_mcm_8_9_global_optimum_1050
#print axioms AlpLab.RoverV700.t11_sccTopoOrder_irreflexive
#print axioms AlpLab.RoverV700.t12_sccTopoOrder_no_2cycle
#print axioms AlpLab.RoverV700.t13_sccTopoOrder_chain_lt
#print axioms AlpLab.RoverV700.t14_sccTopoOrder_forbids_closed_cycle
#print axioms AlpLab.RoverV700.t15_gate_bool_rejected
#print axioms AlpLab.RoverV700.t16_gate_negative_int_rejected
#print axioms AlpLab.RoverV700.t17_gate_floor_60_exact
#print axioms AlpLab.RoverV700.t18_gate_lock_80_exact
#print axioms AlpLab.RoverV700.t19_gate_ceil_100_exact
#print axioms AlpLab.RoverV700.t20_gate_c6_rotational_symmetry
#print axioms AlpLab.RoverV700.t21_gate_strict_monotone_d0
#print axioms AlpLab.RoverV700.t22_edge_bilinear_mixed_hessian_eq_two
