-- SPDX-License-Identifier: MIT
/-
VersionedEGraphAISoundnessV79.lean

WHAT THIS FILE PROVES (universally quantified, Pure-Init Lean 4, no sorry, no native_decide):
1. Product-partition join (R1 cap R2) of two equivalence relations is an equivalence relation
   (reflexive, symmetric, transitive) and is sound w.r.t. both branches.
2. Optimality (greatest lower bound): any equivalence relation Q contained in both R1 and R2
   is contained in R1 cap R2.
3. Constructive separation: uncolored branch union (R1 cup R2) leaks branch-only equality
   (0 = 1), whereas versioned join (R1 cap R2) rejects it and preserves shared equalities.
4. Interval hull join [min l1 l2, max u1 u2] soundly over-approximates both [l1, u1] and [l2, u2]
   for all integers x : Int.
5. Local decreasing rewrite soundness: adding a semantically valid equality to a versioned
   abstract state preserves concrete soundness for all valuations.
6. Fail-closed and monotone basis-points specification of versioned_egraph_ai_v79_ast_gate.

WHAT THIS FILE DOES NOT PROVE:
- It does not formalize the Python union-find pointer compression implementation or floating-point
  Jacobi eigenvalue convergence of the Vendi Score Gram matrix.
- It models the abstract interpretation lattice semantics (arXiv:2612.00698v1) and the integer
  gate specification.
-/

namespace VersionedEGraphAIV79

/-- An abstract equivalence relation over a carrier type `α`. -/
structure EqRel (α : Type) where
  rel : α → α → Prop
  refl : ∀ x, rel x x
  symm : ∀ {x y}, rel x y → rel y x
  trans : ∀ {x y z}, rel x y → rel y z → rel x z

/-- Versioned e-graph CFG join: exact congruence intersection `R₁ ∩ R₂`. -/
def eqJoin {α : Type} (R₁ R₂ : EqRel α) : EqRel α where
  rel x y := R₁.rel x y ∧ R₂.rel x y
  refl x := ⟨R₁.refl x, R₂.refl x⟩
  symm h := ⟨R₁.symm h.1, R₂.symm h.2⟩
  trans h₁ h₂ := ⟨R₁.trans h₁.1 h₂.1, R₂.trans h₁.2 h₂.2⟩

/-- Theorem 1: Soundness of versioned join w.r.t. both branches. -/
theorem eqJoin_sound {α : Type} (R₁ R₂ : EqRel α) {x y : α}
    (h : (eqJoin R₁ R₂).rel x y) : R₁.rel x y ∧ R₂.rel x y := h

/-- Theorem 2: Optimality (greatest lower bound) of congruence intersection. -/
theorem eqJoin_glb {α : Type} (R₁ R₂ Q : EqRel α)
    (h₁ : ∀ x y, Q.rel x y → R₁.rel x y)
    (h₂ : ∀ x y, Q.rel x y → R₂.rel x y) :
    ∀ x y, Q.rel x y → (eqJoin R₁ R₂).rel x y :=
  fun x y hq => ⟨h₁ x y hq, h₂ x y hq⟩

/-- Constructive separation witness on `Nat`: branch 1 equates 0 and 1; branch 2 is identity. -/
def branch1Rel : EqRel Nat where
  rel x y := x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)
  refl x := Or.inl rfl
  symm := by
    intro x y h
    rcases h with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  trans := by
    intro x y z h₁ h₂
    rcases h₁ with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h₂
    · rcases h₂ with rfl | ⟨h0, _⟩ | ⟨_, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      · cases h0
      · exact Or.inl rfl
    · rcases h₂ with rfl | ⟨_, rfl⟩ | ⟨h1, _⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inl rfl
      · cases h1

def branch2Rel : EqRel Nat where
  rel x y := x = y
  refl _ := rfl
  symm h := h.symm
  trans h₁ h₂ := h₁.trans h₂

/-- Theorem 3: Uncolored union leaks `0 = 1`, whereas versioned join rejects `0 = 1`. -/
theorem uncolored_union_leaks_versioned_join_safe :
    (branch1Rel.rel 0 1 ∨ branch2Rel.rel 0 1) ∧ ¬ (eqJoin branch1Rel branch2Rel).rel 0 1 := by
  constructor
  · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))
  · intro h
    exact Nat.zero_ne_one h.2

/-- Concrete soundness of an equality relation under a valuation `ρ : α → Int`. -/
def SoundUnder {α : Type} (R : EqRel α) (ρ : α → Int) : Prop :=
  ∀ x y, R.rel x y → ρ x = ρ y

/-- Theorem 4: Adding a semantically valid equality (local decreasing rewrite) preserves soundness. -/
theorem decreasing_rewrite_preserves_soundness {α : Type} (R : EqRel α) (ρ : α → Int)
    (a b : α) (hR : SoundUnder R ρ) (hab : ρ a = ρ b) :
    ∀ x y, (R.rel x y ∨ (R.rel x a ∧ R.rel b y) ∨ (R.rel x b ∧ R.rel a y)) → ρ x = ρ y := by
  intro x y h
  rcases h with hxy | ⟨hxa, hby⟩ | ⟨hxb, hay⟩
  · exact hR x y hxy
  · exact (hR x a hxa).trans (hab.trans (hR b y hby))
  · exact (hR x b hxb).trans (hab.symm.trans (hR a y hay))

/-- Bounded integer interval membership. -/
def InInterval (l u x : Int) : Prop := l ≤ x ∧ x ≤ u

/-- Theorem 5: Interval hull join soundly over-approximates both branch intervals. -/
theorem interval_hull_sound (l₁ u₁ l₂ u₂ x : Int)
    (h : InInterval l₁ u₁ x ∨ InInterval l₂ u₂ x) :
    InInterval (min l₁ l₂) (max u₁ u₂) x := by
  rcases h with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · exact ⟨Int.le_trans (Int.min_le_left l₁ l₂) hl, Int.le_trans hu (Int.le_max_left u₁ u₂)⟩
  · exact ⟨Int.le_trans (Int.min_le_right l₁ l₂) hl, Int.le_trans hu (Int.le_max_right u₁ u₂)⟩

/-- Integer mirror of `versioned_egraph_ai_v79_ast_gate`. -/
def astGateV79 (leak joinPct loopPct vs1Milli : Int) : Int :=
  if leak < 0 ∨ joinPct < 0 ∨ joinPct > 100 ∨ loopPct < 0 ∨ loopPct > 100 ∨ vs1Milli < 0 ∨ vs1Milli > 100000 then
    -31000
  else if leak > 0 then
    -31000
  else if joinPct < 100 ∨ loopPct < 100 ∨ vs1Milli < 2500 then
    -28000
  else
    let bonus := (vs1Milli - 2500) * 4
    let capped := if bonus > 16800 then 16800 else bonus
    60000 + capped

/-- Theorem 6: Fail-closed separation on any context leak (`leak > 0`). -/
theorem astGateV79_fail_closed_on_leak (leak joinPct loopPct vs1Milli : Int)
    (hLeak : leak > 0) : astGateV79 leak joinPct loopPct vs1Milli = -31000 := by
  unfold astGateV79
  split
  · rfl
  · rfl

/-- Theorem 7: Passing states stay in `[60000, 76800]` bps. -/
theorem astGateV79_pass_bounds (vs1Milli : Int)
    (hLo : 2500 ≤ vs1Milli) (hHi : vs1Milli ≤ 100000) :
    60000 ≤ astGateV79 0 100 100 vs1Milli ∧ astGateV79 0 100 100 vs1Milli ≤ 76800 := by
  unfold astGateV79
  split
  · omega
  · split
    · omega
    · split
      · omega
      · dsimp only
        split <;> omega

/-- Theorem 8: Monotonicity of passing gate score in `vs1Milli`. -/
theorem astGateV79_monotone (v₁ v₂ : Int)
    (h1 : 2500 ≤ v₁) (h12 : v₁ ≤ v₂) (h2 : v₂ ≤ 100000) :
    astGateV79 0 100 100 v₁ ≤ astGateV79 0 100 100 v₂ := by
  unfold astGateV79
  split
  · omega
  · split
    · omega
    · split
      · omega
      · split
        · omega
        · split
          · omega
          · dsimp only
            split <;> split <;> omega

#print axioms eqJoin_sound
#print axioms eqJoin_glb
#print axioms uncolored_union_leaks_versioned_join_safe
#print axioms decreasing_rewrite_preserves_soundness
#print axioms interval_hull_sound
#print axioms astGateV79_fail_closed_on_leak
#print axioms astGateV79_pass_bounds
#print axioms astGateV79_monotone

end VersionedEGraphAIV79
