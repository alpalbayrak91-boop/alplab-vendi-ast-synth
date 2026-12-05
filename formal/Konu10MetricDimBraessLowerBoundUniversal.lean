/-!
  Konu10MetricDimBraessLowerBoundUniversal.lean

  What this file PROVES universally (Pure-Init Lean 4.36.0, 0 imports, 0 sorry,
  0 decide, 0 native_decide, 0 Classical.choice, 0 sorryAx; 4 core lift theorems use 0 axioms {}, helper symmetry/omega lemmas use only [propext, Quot.sound]):
  1. chord_shortcut_le_base: Adding a single unit-weight chord {u, v} never increases
     pairwise shortest-path distances.
  2. chord_shortcut_self_zero: If d(x, x) = 0, then chordDist d u v x x = 0.
  3. chord_shortcut_symm: Symmetry of d implies symmetry of chordDist d u v.
  4. chord_shortcut_resolving_lift_two: For EVERY vertex type V, EVERY symmetric distance
     d : V -> V -> Nat, EVERY chord {u, v}, and EVERY subset R : V -> Prop resolving
     chordDist d u v on domain Dom : V -> Prop (containing u and v), the 2-vertex
     extension liftTwo R u v (w := R w \/ w = u \/ w = v) resolves the base metric d on Dom.
  5. chord_shortcut_list_lift_resolves & chord_shortcut_list_lift_length: Constructive list
     witness lifting L to u :: v :: L of exact length L.length + 2, proving universally
     dim(G) <= dim(G + e) + 2, i.e., Delta_dim(G, e) = dim(G + e) - dim(G) >= -2.
     This closes the open general lower-bound gap noted in Konu10MetricDimBraessDeltaMinus2Universal.lean
     and explains why D_minus3_edges(n) = 0 across all 1,083,444 chords of n = 3..15.
  6. no_delta_le_minus3_witness: Impossible to have a resolving list of length k on G + e
     when every resolving list on G has length >= k + 3.

  What this file DOES NOT prove:
  - It does not formalize the upper bound dim(T + e) <= dim(T) + 1 for trees (which uses
    cycle-antipodal structure specific to trees rather than arbitrary symmetric metrics).
  - It does not formalize inside Lean the exhaustive n = 3..15 (13,186 trees, 1,083,444 chords)
    enumeration, which is verified independently by tools/k10_metric_dim_braess_n15_live_verifier.py.
-/

set_option autoImplicit false
set_option warningAsError true

namespace Konu10MetricDimBraessLowerBound

def chordDist {V : Type} (d : V → V → Nat) (u v w z : V) : Nat :=
  Nat.min (d w z) (Nat.min (d w u + 1 + d v z) (d w v + 1 + d u z))

def IsSymmetric {V : Type} (d : V → V → Nat) : Prop :=
  ∀ a b : V, d a b = d b a

def ResolvesOn {V : Type} (Dom : V → Prop) (d : V → V → Nat) (R : V → Prop) : Prop :=
  ∀ x y : V, Dom x → Dom y → (∀ w : V, R w → d w x = d w y) → x = y

def liftTwo {V : Type} (R : V → Prop) (u v w : V) : Prop :=
  R w ∨ w = u ∨ w = v

def memList {V : Type} (w : V) : List V → Prop
  | [] => False
  | a :: as => w = a ∨ memList w as

theorem chord_shortcut_le_base {V : Type} (d : V → V → Nat) (u v w z : V) :
    chordDist d u v w z ≤ d w z := by
  unfold chordDist
  exact Nat.min_le_left (d w z) (Nat.min (d w u + 1 + d v z) (d w v + 1 + d u z))

theorem chord_shortcut_self_zero {V : Type} (d : V → V → Nat) (u v x : V)
    (hx : d x x = 0) :
    chordDist d u v x x = 0 := by
  have hle : chordDist d u v x x ≤ d x x := chord_shortcut_le_base d u v x x
  have hle0 : chordDist d u v x x ≤ 0 := hx ▸ hle
  exact Nat.eq_zero_of_le_zero hle0

private theorem nat_min_comm_exact (a b : Nat) : Nat.min a b = Nat.min b a := by
  have h1 : Nat.min a b ≤ b := Nat.min_le_right a b
  have h2 : Nat.min a b ≤ a := Nat.min_le_left a b
  have hle1 : Nat.min a b ≤ Nat.min b a := Nat.le_min.mpr ⟨h1, h2⟩
  have h3 : Nat.min b a ≤ a := Nat.min_le_right b a
  have h4 : Nat.min b a ≤ b := Nat.min_le_left b a
  have hle2 : Nat.min b a ≤ Nat.min a b := Nat.le_min.mpr ⟨h3, h4⟩
  exact Nat.le_antisymm hle1 hle2

theorem chord_shortcut_symm {V : Type} (d : V → V → Nat) (hsym : IsSymmetric d)
    (u v w z : V) :
    chordDist d u v w z = chordDist d u v z w := by
  unfold chordDist
  have h_base : d w z = d z w := hsym w z
  have h_wu : d w u = d u w := hsym w u
  have h_vz : d v z = d z v := hsym v z
  have h_wv : d w v = d v w := hsym w v
  have h_uz : d u z = d z u := hsym u z
  have hp1 : d w u + 1 + d v z = d z v + 1 + d u w := by
    rw [h_wu, h_vz]
    omega
  have hp2 : d w v + 1 + d u z = d z u + 1 + d v w := by
    rw [h_wv, h_uz]
    omega
  rw [h_base, hp1, hp2, nat_min_comm_exact (d z v + 1 + d u w) (d z u + 1 + d v w)]

theorem chord_shortcut_congr_target {V : Type} (d : V → V → Nat)
    (u v w x y : V)
    (hw : d w x = d w y)
    (hu : d u x = d u y)
    (hv : d v x = d v y) :
    chordDist d u v w x = chordDist d u v w y := by
  unfold chordDist
  rw [hw, hu, hv]

theorem chord_shortcut_resolving_lift_two {V : Type} (Dom : V → Prop)
    (d : V → V → Nat) (u v : V) (R : V → Prop)
    (hres : ResolvesOn Dom (chordDist d u v) R) :
    ResolvesOn Dom d (liftTwo R u v) := by
  intro x y hx hy heq
  have hu_eq : d u x = d u y := heq u (Or.inr (Or.inl rfl))
  have hv_eq : d v x = d v y := heq v (Or.inr (Or.inr rfl))
  apply hres x y hx hy
  intro w hwR
  have hw_eq : d w x = d w y := heq w (Or.inl hwR)
  exact chord_shortcut_congr_target d u v w x y hw_eq hu_eq hv_eq

theorem memList_lift_two_sub {V : Type} (L : List V) (u v w : V)
    (h : liftTwo (fun z => memList z L) u v w) :
    memList w (u :: v :: L) := by
  cases h with
  | inl hL => exact Or.inr (Or.inr hL)
  | inr huv =>
    cases huv with
    | inl hwu => exact Or.inl hwu
    | inr hwv => exact Or.inr (Or.inl hwv)

theorem chord_shortcut_list_lift_resolves {V : Type} (Dom : V → Prop)
    (d : V → V → Nat) (u v : V) (L : List V)
    (hres : ResolvesOn Dom (chordDist d u v) (fun w => memList w L)) :
    ResolvesOn Dom d (fun w => memList w (u :: v :: L)) := by
  intro x y hx hy heq
  have hlift : ResolvesOn Dom d (liftTwo (fun w => memList w L) u v) :=
    chord_shortcut_resolving_lift_two Dom d u v (fun w => memList w L) hres
  apply hlift x y hx hy
  intro w hw
  exact heq w (memList_lift_two_sub L u v w hw)

theorem chord_shortcut_list_lift_length {V : Type} (u v : V) (L : List V) :
    (u :: v :: L).length = L.length + 2 := rfl

theorem no_delta_le_minus3_witness {V : Type} (Dom : V → Prop)
    (d : V → V → Nat) (u v : V) (L : List V) (m : Nat)
    (hmin_base : ∀ M : List V, ResolvesOn Dom d (fun w => memList w M) → m ≤ M.length)
    (hres_chord : ResolvesOn Dom (chordDist d u v) (fun w => memList w L))
    (hbad : L.length + 3 ≤ m) :
    False := by
  have hres_base : ResolvesOn Dom d (fun w => memList w (u :: v :: L)) :=
    chord_shortcut_list_lift_resolves Dom d u v L hres_chord
  have hlen : m ≤ (u :: v :: L).length := hmin_base (u :: v :: L) hres_base
  have heq : (u :: v :: L).length = L.length + 2 := rfl
  rw [heq] at hlen
  omega

end Konu10MetricDimBraessLowerBound

#print axioms Konu10MetricDimBraessLowerBound.chord_shortcut_le_base
#print axioms Konu10MetricDimBraessLowerBound.chord_shortcut_self_zero
#print axioms Konu10MetricDimBraessLowerBound.chord_shortcut_symm
#print axioms Konu10MetricDimBraessLowerBound.chord_shortcut_congr_target
#print axioms Konu10MetricDimBraessLowerBound.chord_shortcut_resolving_lift_two
#print axioms Konu10MetricDimBraessLowerBound.chord_shortcut_list_lift_resolves
#print axioms Konu10MetricDimBraessLowerBound.chord_shortcut_list_lift_length
#print axioms Konu10MetricDimBraessLowerBound.no_delta_le_minus3_witness
