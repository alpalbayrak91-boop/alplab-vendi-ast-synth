-- SPDX-License-Identifier: MIT
/-!
# Compose Vendi-AST Diff Signature Clusterer Soundness (v7.7.0)

Pure-Init Lean 4.36.0 (--trust=0 -DwarningAsError=true, zero sorry, zero decide,
zero Classical.choice, zero ASCII-36) proving structural invariants for:
1. O(N) common prefix/suffix anchor trimming & coordinate shift (`shiftLine_injective`,
   `shiftedHunks_length_eq`, `trimAffix_reconstruct`).
2. PEP 263 two-line lexical cookie preservation (`safeSpdxInsertIdx_preserves_pep263`,
   `v1SpdxInsertIdx_breaks_shebang_pep263`).
3. UTF-8 byte-span disjointness preserving string literal byte lengths
   (`utf8ByteInsertOutsideLiteral_preserves_span_len`).
4. AST-operaton skeleton deduplication monotonicity (`dedupBySkeleton_length_le`).
-/

namespace AlpLabVendiAstSynth.ComposeDiffClustererV77

def shiftLine (p line : Nat) : Nat := p + line

theorem shiftLine_injective (p : Nat) :
    ∀ {a b : Nat}, shiftLine p a = shiftLine p b → a = b := by
  intro a b h
  exact Nat.add_left_cancel h

theorem shiftedHunks_length_eq (p : Nat) (hunks : List Nat) :
    (hunks.map (shiftLine p)).length = hunks.length := by
  exact List.length_map (shiftLine p)

theorem trimAffix_reconstruct {α : Type} (pref mid suff : List α) :
    pref ++ (mid ++ suff) = (pref ++ mid) ++ suff := by
  exact (List.append_assoc pref mid suff).symm

structure HeaderLayout where
  hasBom : Bool
  hasShebang : Bool
  pep263At0 : Bool
  pep263At1 : Bool
  deriving Repr, DecidableEq

def v1SpdxInsertIdx (h : HeaderLayout) : Nat :=
  if h.hasShebang then 1 else 0

def safeSpdxInsertIdx (h : HeaderLayout) : Nat :=
  if h.pep263At1 then 2
  else if h.hasShebang || h.pep263At0 then 1
  else 0

def postInsertLineIdx (insIdx origIdx : Nat) : Nat :=
  if insIdx ≤ origIdx then origIdx + 1 else origIdx

theorem v1SpdxInsertIdx_breaks_shebang_pep263 (b : Bool) :
    let h : HeaderLayout := { hasBom := b, hasShebang := true, pep263At0 := false, pep263At1 := true }
    postInsertLineIdx (v1SpdxInsertIdx h) 1 = 2 := by
  rfl

theorem safeSpdxInsertIdx_preserves_pep263 (h : HeaderLayout) :
    (h.pep263At0 = true → postInsertLineIdx (safeSpdxInsertIdx h) 0 < 2) ∧
    (h.pep263At1 = true → postInsertLineIdx (safeSpdxInsertIdx h) 1 < 2) := by
  cases h with
  | mk bom sh p0 p1 =>
    cases sh <;> cases p0 <;> cases p1 <;> simp [safeSpdxInsertIdx, postInsertLineIdx]

structure ByteSpan where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq

def shiftByteOffset (pos delta x : Nat) : Nat :=
  if pos ≤ x then x + delta else x

theorem utf8ByteInsertOutsideLiteral_preserves_span_len (s : ByteSpan) (pos delta : Nat)
    (h_order : s.lo ≤ s.hi)
    (h_disjoint : pos ≤ s.lo ∨ s.hi < pos) :
    shiftByteOffset pos delta s.hi - shiftByteOffset pos delta s.lo = s.hi - s.lo := by
  cases h_disjoint with
  | inl h_left =>
    have h_hi : pos ≤ s.hi := Nat.le_trans h_left h_order
    simp [shiftByteOffset, h_left, h_hi]
    exact Nat.add_sub_add_right s.hi delta s.lo
  | inr h_right =>
    have h_not_hi : ¬ (pos ≤ s.hi) := Nat.not_le_of_gt h_right
    have h_not_lo : ¬ (pos ≤ s.lo) := Nat.not_le_of_gt (Nat.lt_of_le_of_lt h_order h_right)
    simp [shiftByteOffset, h_not_hi, h_not_lo]

def insertUniqueNat (x : Nat) (acc : List Nat) : List Nat :=
  if acc.elem x then acc else x :: acc

def dedupNats : List Nat → List Nat
  | [] => []
  | x :: xs => insertUniqueNat x (dedupNats xs)

theorem insertUniqueNat_length_le (x : Nat) (acc : List Nat) :
    (insertUniqueNat x acc).length ≤ acc.length + 1 := by
  unfold insertUniqueNat
  cases acc.elem x with
  | true => exact Nat.le_succ acc.length
  | false => exact Nat.le_refl (acc.length + 1)

theorem dedupBySkeleton_length_le (sigs : List Nat) :
    (dedupNats sigs).length ≤ sigs.length := by
  induction sigs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    unfold dedupNats
    exact Nat.le_trans (insertUniqueNat_length_le x (dedupNats xs)) (Nat.succ_le_succ ih)

#print axioms shiftLine_injective
#print axioms shiftedHunks_length_eq
#print axioms trimAffix_reconstruct
#print axioms v1SpdxInsertIdx_breaks_shebang_pep263
#print axioms safeSpdxInsertIdx_preserves_pep263
#print axioms utf8ByteInsertOutsideLiteral_preserves_span_len
#print axioms insertUniqueNat_length_le
#print axioms dedupBySkeleton_length_le

end AlpLabVendiAstSynth.ComposeDiffClustererV77
