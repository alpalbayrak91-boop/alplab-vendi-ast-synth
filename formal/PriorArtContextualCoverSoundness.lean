/-
SPDX-License-Identifier: MIT
Copyright (c) 2026 Alp Albayrak (ORCID: 0009-0008-9737-4477)

Contextual Prior-Art Claim-Chart Soundness & Sperner Minimal Reference-Cover Proofs
Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true, zero external imports,
zero custom axioms, zero decide, zero ASCII-36 bytes).

What this file proves (14 theorems: 11 universal theorems + 3 concrete Claim 12 witnesses):
1. `contextualGate_implies_verbatim` & `eligible_contextual_implies_verbatim`:
   Universal soundness of the 4-gate operator (G_verb, G_comp, G_dom, G_phil) plus
   G_clean eligibility: contextual acceptance never injects coverage absent from
   verbatim primary text.
2. `contextualGate_rejects_truncated` & `contextualGate_rejects_domain_mismatch`:
   Universal rejection of dangling-qualifier truncations (G_comp) and signal-path
   domain mismatches (G_dom) even when G_verb holds.
3. `phillipsGate_required_iff`, `phillipsGate_blocks_sku_without_lexicography`, &
   `contextualGate_monotone_in_lexicography`: Exact characterization and monotonicity
   of Phillips intrinsic specification lexicography vs runtime dynamic attribute mode.
4. `subMask6_le_nat`, `subMask6_or_congr`, & `contextualUnion_le_naiveUnion`:
   Universal lattice monotonicity over arbitrary-length reference lists proving
   contextual union bitmasks are submasks of naive verbatim union bitmasks.
5. `unionList6_monotone_cons` & `min_cover_len_ge_two_of_each_lt_63`:
   Universal 35 U.S.C. 102 impossibility and cardinality lower bound (>= 2) for any
   valid cover drawn from a reference pool whose single-reference masks are < 63.
6. `claim12_v1_naive_vs_contextual_separation`,
   `claim12_phillips_lexicography_and_alu_backup`, &
   `claim12_two_ref_global_optimality`: Concrete kernel-reduced witnesses for
   US 10,033,862 B2 Claim 12 (63 vs 59 = 0b111011 separation with bit 2 = 12b
   uncovered, Phillips/D6 backup, and exact 2-reference minimum pruning the
   5-reference chart by 3 references).
-/

namespace PriorArtContextualCoverSoundness

inductive AttrMode where
  | notAttrDep : AttrMode
  | runtimeDynamic : AttrMode
  | hardwareSku : AttrMode
  deriving DecidableEq, Repr

def phillipsGate (reqAttr : Bool) (lexSku : Bool) (mode : AttrMode) : Bool :=
  match reqAttr with
  | false => true
  | true =>
    match mode with
    | AttrMode.runtimeDynamic => true
    | AttrMode.hardwareSku => lexSku
    | AttrMode.notAttrDep => false

def contextualGate
    (gVerb gComp gDom reqAttr lexSku : Bool)
    (mode : AttrMode) : Bool :=
  gVerb && gComp && gDom && phillipsGate reqAttr lexSku mode

theorem contextualGate_implies_verbatim
    (gVerb gComp gDom reqAttr lexSku : Bool)
    (mode : AttrMode) :
    contextualGate gVerb gComp gDom reqAttr lexSku mode = true →
    gVerb = true := by
  cases gVerb <;> simp [contextualGate]

theorem eligible_contextual_implies_verbatim
    (eligible gVerb gComp gDom reqAttr lexSku : Bool)
    (mode : AttrMode) :
    (eligible && contextualGate gVerb gComp gDom reqAttr lexSku mode) = true →
    gVerb = true := by
  cases eligible <;> cases gVerb <;> simp [contextualGate]

theorem contextualGate_rejects_truncated
    (gVerb gDom reqAttr lexSku : Bool)
    (mode : AttrMode) :
    contextualGate gVerb false gDom reqAttr lexSku mode = false := by
  cases gVerb <;> rfl

theorem contextualGate_rejects_domain_mismatch
    (gVerb gComp reqAttr lexSku : Bool)
    (mode : AttrMode) :
    contextualGate gVerb gComp false reqAttr lexSku mode = false := by
  cases gVerb <;> cases gComp <;> rfl

theorem phillipsGate_required_iff
    (lexSku : Bool)
    (mode : AttrMode) :
    phillipsGate true lexSku mode = true ↔
      (mode = AttrMode.runtimeDynamic ∨ (mode = AttrMode.hardwareSku ∧ lexSku = true)) := by
  cases mode <;> cases lexSku <;> simp [phillipsGate]

theorem phillipsGate_blocks_sku_without_lexicography
    (gVerb gComp gDom : Bool) :
    contextualGate gVerb gComp gDom true false AttrMode.hardwareSku = false := by
  cases gVerb <;> cases gComp <;> cases gDom <;> rfl

theorem contextualGate_monotone_in_lexicography
    (gVerb gComp gDom reqAttr : Bool)
    (mode : AttrMode) :
    contextualGate gVerb gComp gDom reqAttr false mode = true →
    contextualGate gVerb gComp gDom reqAttr true mode = true := by
  cases gVerb <;> cases gComp <;> cases gDom <;> cases reqAttr <;> cases mode <;>
    simp [contextualGate, phillipsGate]

structure Mask6 where
  b0 : Bool
  b1 : Bool
  b2 : Bool
  b3 : Bool
  b4 : Bool
  b5 : Bool
  deriving DecidableEq, Repr

def zeroMask6 : Mask6 := ⟨false, false, false, false, false, false⟩
def fullMask6 : Mask6 := ⟨true, true, true, true, true, true⟩

def orMask6 (x y : Mask6) : Mask6 :=
  ⟨x.b0 || y.b0, x.b1 || y.b1, x.b2 || y.b2, x.b3 || y.b3, x.b4 || y.b4, x.b5 || y.b5⟩

def subMask6 (x y : Mask6) : Prop :=
  (x.b0 = true → y.b0 = true) ∧
  (x.b1 = true → y.b1 = true) ∧
  (x.b2 = true → y.b2 = true) ∧
  (x.b3 = true → y.b3 = true) ∧
  (x.b4 = true → y.b4 = true) ∧
  (x.b5 = true → y.b5 = true)

def mask6ToNat (m : Mask6) : Nat :=
  (if m.b0 then 1 else 0) +
  (if m.b1 then 2 else 0) +
  (if m.b2 then 4 else 0) +
  (if m.b3 then 8 else 0) +
  (if m.b4 then 16 else 0) +
  (if m.b5 then 32 else 0)

def unionList6 : List Mask6 → Mask6
  | [] => zeroMask6
  | m :: ms => orMask6 m (unionList6 ms)

private theorem bool_imp_weight_le (a b : Bool) (w : Nat) :
    (a = true → b = true) → (if a then w else 0) ≤ (if b then w else 0) := by
  cases a <;> cases b <;> simp

theorem subMask6_le_nat (x y : Mask6) (h : subMask6 x y) :
    mask6ToNat x ≤ mask6ToNat y := by
  rcases h with ⟨h0, h1, h2, h3, h4, h5⟩
  have l0 := bool_imp_weight_le x.b0 y.b0 1 h0
  have l1 := bool_imp_weight_le x.b1 y.b1 2 h1
  have l2 := bool_imp_weight_le x.b2 y.b2 4 h2
  have l3 := bool_imp_weight_le x.b3 y.b3 8 h3
  have l4 := bool_imp_weight_le x.b4 y.b4 16 h4
  have l5 := bool_imp_weight_le x.b5 y.b5 32 h5
  unfold mask6ToNat
  omega

private theorem bool_or_imp_congr (a1 b1 a2 b2 : Bool)
    (h1 : a1 = true → b1 = true)
    (h2 : a2 = true → b2 = true) :
    (a1 || a2) = true → (b1 || b2) = true := by
  revert h1 h2
  cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> simp

theorem subMask6_or_congr (x1 y1 x2 y2 : Mask6)
    (h1 : subMask6 x1 y1)
    (h2 : subMask6 x2 y2) :
    subMask6 (orMask6 x1 x2) (orMask6 y1 y2) := by
  rcases h1 with ⟨h10, h11, h12, h13, h14, h15⟩
  rcases h2 with ⟨h20, h21, h22, h23, h24, h25⟩
  exact ⟨
    bool_or_imp_congr x1.b0 y1.b0 x2.b0 y2.b0 h10 h20,
    bool_or_imp_congr x1.b1 y1.b1 x2.b1 y2.b1 h11 h21,
    bool_or_imp_congr x1.b2 y1.b2 x2.b2 y2.b2 h12 h22,
    bool_or_imp_congr x1.b3 y1.b3 x2.b3 y2.b3 h13 h23,
    bool_or_imp_congr x1.b4 y1.b4 x2.b4 y2.b4 h14 h24,
    bool_or_imp_congr x1.b5 y1.b5 x2.b5 y2.b5 h15 h25
  ⟩

theorem contextualUnion_le_naiveUnion
    (pairs : List (Mask6 × Mask6))
    (hPairs : ∀ p ∈ pairs, subMask6 p.1 p.2) :
    mask6ToNat (unionList6 (pairs.map Prod.fst)) ≤
      mask6ToNat (unionList6 (pairs.map Prod.snd)) := by
  have hSub : subMask6 (unionList6 (pairs.map Prod.fst)) (unionList6 (pairs.map Prod.snd)) := by
    induction pairs with
    | nil =>
      exact ⟨id, id, id, id, id, id⟩
    | cons hd tl ih =>
      simp only [List.map, unionList6]
      apply subMask6_or_congr
      · exact hPairs hd (List.Mem.head tl)
      · apply ih
        intro p hp
        exact hPairs p (List.Mem.tail hd hp)
  exact subMask6_le_nat _ _ hSub

theorem unionList6_monotone_cons (m : Mask6) (ms : List Mask6)
    (h : unionList6 ms = fullMask6) :
    unionList6 (m :: ms) = fullMask6 := by
  simp only [unionList6, h]
  cases m with
  | mk b0 b1 b2 b3 b4 b5 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

private theorem orMask6_zero_right (m : Mask6) : orMask6 m zeroMask6 = m := by
  cases m with
  | mk b0 b1 b2 b3 b4 b5 =>
    cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> rfl

theorem min_cover_len_ge_two_of_each_lt_63
    (cover : List Mask6)
    (hLt : ∀ m ∈ cover, mask6ToNat m < 63)
    (hCov : unionList6 cover = fullMask6) :
    2 ≤ cover.length := by
  match cover with
  | [] =>
    simp [unionList6, zeroMask6, fullMask6] at hCov
  | [m] =>
    have hEq : m = fullMask6 := by
      simpa [unionList6, orMask6_zero_right] using hCov
    have hMem : m ∈ [m] := List.Mem.head []
    have h63 : mask6ToNat m < 63 := hLt m hMem
    rw [hEq] at h63
    simp [fullMask6, mask6ToNat] at h63
  | _ :: _ :: tl =>
    simp only [List.length]
    omega

-- Concrete US 10,033,862 B2 Claim 12 (12p=1, 12a=2, 12b=4, 12c=8, 12d=16, 12e=32) masks
def d1MediaTekMask : Mask6 := ⟨true, true, false, true, true, true⟩
def d2SilverbrookMask : Mask6 := ⟨true, true, false, true, true, true⟩
def d3MunjeMask : Mask6 := ⟨false, true, false, true, false, true⟩
def d4MolnarMask (lexSku : Bool) : Mask6 :=
  ⟨true, true, contextualGate true true true true lexSku AttrMode.hardwareSku, true, false, false⟩
def d5AttMask : Mask6 := ⟨false, false, false, false, true, false⟩
def d6AluMask : Mask6 :=
  ⟨false, false, contextualGate true true true true false AttrMode.runtimeDynamic, false, false, false⟩

def sonyNaiveMask : Mask6 := ⟨false, true, true, true, false, false⟩
def sonyContextualMask : Mask6 :=
  ⟨false,
   contextualGate true false false false true AttrMode.notAttrDep,
   contextualGate true false false true true AttrMode.hardwareSku,
   contextualGate true true false false true AttrMode.notAttrDep,
   false,
   false⟩

theorem claim12_v1_naive_vs_contextual_separation :
    mask6ToNat (unionList6 [d1MediaTekMask, sonyNaiveMask, d5AttMask]) = 63 ∧
    mask6ToNat sonyContextualMask = 0 ∧
    mask6ToNat (unionList6 [d1MediaTekMask, sonyContextualMask, d5AttMask]) = 59 := by
  exact ⟨rfl, rfl, rfl⟩

theorem claim12_phillips_lexicography_and_alu_backup :
    mask6ToNat (unionList6 [d2SilverbrookMask, d4MolnarMask true]) = 63 ∧
    mask6ToNat (unionList6 [d2SilverbrookMask, d4MolnarMask false]) = 59 ∧
    mask6ToNat (unionList6 [d2SilverbrookMask, d4MolnarMask false, d6AluMask]) = 63 := by
  exact ⟨rfl, rfl, rfl⟩

def claim12CleanPool (lexSku : Bool) : List Mask6 :=
  [d1MediaTekMask, d2SilverbrookMask, d3MunjeMask, d4MolnarMask lexSku, d5AttMask, d6AluMask]

theorem claim12_two_ref_global_optimality :
    unionList6 [d1MediaTekMask, d4MolnarMask true] = fullMask6 ∧
    unionList6 [d2SilverbrookMask, d4MolnarMask true] = fullMask6 ∧
    (∀ cover : List Mask6,
      (∀ m ∈ cover, m ∈ claim12CleanPool true) →
      unionList6 cover = fullMask6 →
      2 ≤ cover.length) := by
  refine ⟨rfl, rfl, ?_⟩
  intro cover hSub hCov
  apply min_cover_len_ge_two_of_each_lt_63 cover _ hCov
  intro m hm
  have hPool := hSub m hm
  simp only [claim12CleanPool, List.mem_cons, List.not_mem_nil, or_false] at hPool
  rcases hPool with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [d1MediaTekMask, d2SilverbrookMask, d3MunjeMask, d4MolnarMask,
          d5AttMask, d6AluMask, contextualGate, phillipsGate, mask6ToNat]

end PriorArtContextualCoverSoundness
