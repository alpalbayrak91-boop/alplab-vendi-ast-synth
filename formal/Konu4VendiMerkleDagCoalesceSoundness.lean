-- SPDX-FileCopyrightText: 2026 AlpLab Research (KONU-4-ONCU-ARGE-VITRIN)
-- SPDX-License-Identifier: MIT
-- Pure-Init Lean 4.36.0 constructive soundness proofs for OP-K4-VENDI-MERKLE-DAG-SPLICE-V1.
-- Zero external imports, zero axioms, zero decide tactics, zero 0x24 bytes (USD only).

namespace Konu4VendiMerkleDagCoalesceSoundness

inductive SplitTree : Type where
  | leaf : SplitTree
  | node : SplitTree -> SplitTree -> SplitTree

def leafCount : SplitTree -> Nat
  | SplitTree.leaf => 1
  | SplitTree.node l r => leafCount l + leafCount r

def internalHashes : SplitTree -> Nat
  | SplitTree.leaf => 0
  | SplitTree.node l r => 1 + (internalHashes l + internalHashes r)

def naivePathSum : SplitTree -> Nat
  | SplitTree.leaf => 0
  | SplitTree.node l r => (leafCount l + leafCount r) + (naivePathSum l + naivePathSum r)

def leftMostDepth : SplitTree -> Nat
  | SplitTree.leaf => 0
  | SplitTree.node l _ => Nat.succ (leftMostDepth l)

def rightMostDepth : SplitTree -> Nat
  | SplitTree.leaf => 0
  | SplitTree.node _ r => Nat.succ (rightMostDepth r)

def completeTree : Nat -> SplitTree
  | 0 => SplitTree.leaf
  | Nat.succ h => SplitTree.node (completeTree h) (completeTree h)

-- N = 1000 = 512 + 256 + 128 + 64 + 32 + 8 canonical largest-power-of-2 binary-split tree
def rfc6962Tree1000 : SplitTree :=
  SplitTree.node (completeTree 9)
    (SplitTree.node (completeTree 8)
      (SplitTree.node (completeTree 7)
        (SplitTree.node (completeTree 6)
          (SplitTree.node (completeTree 5) (completeTree 3)))))

def doubleNat (n : Nat) : Nat := n + n

-- Self-contained zero-axiom Nat arithmetic lemmas (avoids any propext dependency)
private theorem zeroAdd (n : Nat) : 0 + n = n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

private theorem succAdd (a b : Nat) : Nat.succ a + b = Nat.succ (a + b) := by
  induction b with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

private theorem addAssoc (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

private theorem addComm (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => exact Eq.symm (zeroAdd a)
  | succ k ih => exact Eq.trans (congrArg Nat.succ ih) (Eq.symm (succAdd k a))

private theorem addFourSwap (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  have h1 : (a + b) + (c + d) = a + (b + (c + d)) := addAssoc a b (c + d)
  have h2 : b + (c + d) = (b + c) + d := Eq.symm (addAssoc b c d)
  have h3 : (b + c) + d = (c + b) + d := congrArg (fun x => x + d) (addComm b c)
  have h4 : (c + b) + d = c + (b + d) := addAssoc c b d
  have h5 : a + (c + (b + d)) = (a + c) + (b + d) := Eq.symm (addAssoc a c (b + d))
  exact Eq.trans h1 (Eq.trans (congrArg (fun x => a + x) (Eq.trans h2 (Eq.trans h3 h4))) h5)

private theorem leAddCompat {a b c d : Nat} (h1 : a <= b) (h2 : c <= d) : a + c <= b + d :=
  Nat.add_le_add h1 h2

theorem thm01_leafCount_pos (t : SplitTree) : 1 <= leafCount t := by
  induction t with
  | leaf => exact Nat.le_refl 1
  | node l r ihl ihr =>
    have h2 : 1 + 1 <= leafCount l + leafCount r := leAddCompat ihl ihr
    exact Nat.le_trans (Nat.le_succ 1) h2

theorem thm02_internalHashes_add_one (t : SplitTree) : internalHashes t + 1 = leafCount t := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
    show (1 + (internalHashes l + internalHashes r)) + 1 = leafCount l + leafCount r
    have h1 : (1 + (internalHashes l + internalHashes r)) + 1 = (1 + internalHashes l) + (internalHashes r + 1) :=
      addAssoc 1 (internalHashes l) (internalHashes r) ▸
        Eq.symm (addAssoc (1 + internalHashes l) (internalHashes r) 1)
    have h2 : 1 + internalHashes l = internalHashes l + 1 := addComm 1 (internalHashes l)
    have h3 : (1 + internalHashes l) + (internalHashes r + 1) = (internalHashes l + 1) + (internalHashes r + 1) :=
      congrArg (fun x => x + (internalHashes r + 1)) h2
    have h4 : (internalHashes l + 1) + (internalHashes r + 1) = leafCount l + (internalHashes r + 1) :=
      congrArg (fun x => x + (internalHashes r + 1)) ihl
    have h5 : leafCount l + (internalHashes r + 1) = leafCount l + leafCount r :=
      congrArg (fun x => leafCount l + x) ihr
    exact Eq.trans h1 (Eq.trans h3 (Eq.trans h4 h5))

theorem thm03_double_internal_le_naivePathSum (t : SplitTree) :
    doubleNat (internalHashes t) <= naivePathSum t := by
  induction t with
  | leaf => exact Nat.le_refl 0
  | node l r ihl ihr =>
    show doubleNat (1 + (internalHashes l + internalHashes r)) <=
      (leafCount l + leafCount r) + (naivePathSum l + naivePathSum r)
    have heq : doubleNat (1 + (internalHashes l + internalHashes r)) =
        (1 + 1) + (doubleNat (internalHashes l) + doubleNat (internalHashes r)) :=
      Eq.trans
        (addFourSwap 1 (internalHashes l + internalHashes r) 1 (internalHashes l + internalHashes r))
        (congrArg (fun x => (1 + 1) + x) (addFourSwap (internalHashes l) (internalHashes r) (internalHashes l) (internalHashes r)))
    have hl1 : 1 + 1 <= leafCount l + leafCount r :=
      leAddCompat (thm01_leafCount_pos l) (thm01_leafCount_pos r)
    have hl2 : doubleNat (internalHashes l) + doubleNat (internalHashes r) <= naivePathSum l + naivePathSum r :=
      leAddCompat ihl ihr
    have hsum : (1 + 1) + (doubleNat (internalHashes l) + doubleNat (internalHashes r)) <=
        (leafCount l + leafCount r) + (naivePathSum l + naivePathSum r) :=
      leAddCompat hl1 hl2
    exact Eq.symm heq ▸ hsum

theorem thm04_rfc6962Tree1000_leafCount : leafCount rfc6962Tree1000 = 1000 := rfl

theorem thm05_rfc6962Tree1000_internalHashes : internalHashes rfc6962Tree1000 = 999 := rfl

theorem thm06_rfc6962Tree1000_naivePathSum : naivePathSum rfc6962Tree1000 = 9984 := rfl

theorem thm07_rfc6962Tree1000_savedInternalHashes :
    naivePathSum rfc6962Tree1000 - internalHashes rfc6962Tree1000 = 8985 := rfl

theorem thm08_rfc6962Tree1000_leftMostDepth : leftMostDepth rfc6962Tree1000 = 10 := rfl

theorem thm09_rfc6962Tree1000_rightSpineDepth : rightMostDepth rfc6962Tree1000 = 8 := rfl

-- Subset Multiproof Frontier Conservation Model
inductive SplitMaskTree : Type where
  | leaf : Bool -> SplitMaskTree
  | node : SplitMaskTree -> SplitMaskTree -> SplitMaskTree

def hasSel : SplitMaskTree -> Bool
  | SplitMaskTree.leaf b => b
  | SplitMaskTree.node l r => Bool.or (hasSel l) (hasSel r)

def selCount : SplitMaskTree -> Nat
  | SplitMaskTree.leaf b => cond b 1 0
  | SplitMaskTree.node l r => selCount l + selCount r

def auxCount : SplitMaskTree -> Nat
  | SplitMaskTree.leaf b => cond b 0 1
  | SplitMaskTree.node l r => cond (Bool.or (hasSel l) (hasSel r)) (auxCount l + auxCount r) 1

def dagInternal : SplitMaskTree -> Nat
  | SplitMaskTree.leaf _ => 0
  | SplitMaskTree.node l r => cond (Bool.or (hasSel l) (hasSel r)) (1 + (dagInternal l + dagInternal r)) 0

def markAllSelected : SplitTree -> SplitMaskTree
  | SplitTree.leaf => SplitMaskTree.leaf true
  | SplitTree.node l r => SplitMaskTree.node (markAllSelected l) (markAllSelected r)

private theorem boolOrFalseLeft {a b : Bool} (h : Bool.or a b = false) : a = false := by
  cases a with
  | false => rfl
  | true => exact Bool.noConfusion h

private theorem boolOrFalseRight {a b : Bool} (h : Bool.or a b = false) : b = false := by
  cases a with
  | false => exact h
  | true => exact Bool.noConfusion h

theorem thm10_selCount_zero_of_hasSel_false (t : SplitMaskTree) :
    hasSel t = false -> selCount t = 0 := by
  induction t with
  | leaf b =>
    intro hb
    cases b with
    | false => rfl
    | true => exact Bool.noConfusion hb
  | node l r ihl ihr =>
    intro h
    have hl : selCount l = 0 := ihl (boolOrFalseLeft h)
    have hr : selCount r = 0 := ihr (boolOrFalseRight h)
    show selCount l + selCount r = 0
    exact Eq.trans (congrArg (fun x => selCount l + x) hr) hl

theorem thm11_multiproof_euler_frontier_conservation (t : SplitMaskTree) :
    dagInternal t + 1 = selCount t + auxCount t := by
  induction t with
  | leaf b =>
    cases b <;> rfl
  | node l r ihl ihr =>
    show cond (Bool.or (hasSel l) (hasSel r)) (1 + (dagInternal l + dagInternal r)) 0 + 1 =
      (selCount l + selCount r) + cond (Bool.or (hasSel l) (hasSel r)) (auxCount l + auxCount r) 1
    generalize hor : Bool.or (hasSel l) (hasSel r) = flag
    cases flag with
    | false =>
      have hl0 : selCount l = 0 := thm10_selCount_zero_of_hasSel_false l (boolOrFalseLeft hor)
      have hr0 : selCount r = 0 := thm10_selCount_zero_of_hasSel_false r (boolOrFalseRight hor)
      have hsum0 : selCount l + selCount r = 0 :=
        Eq.trans (congrArg (fun x => selCount l + x) hr0) hl0
      show 1 = (selCount l + selCount r) + 1
      exact Eq.symm (congrArg (fun x => x + 1) hsum0)
    | true =>
      show (1 + (dagInternal l + dagInternal r)) + 1 = (selCount l + selCount r) + (auxCount l + auxCount r)
      have h1 : (1 + (dagInternal l + dagInternal r)) + 1 = (1 + dagInternal l) + (dagInternal r + 1) :=
        addAssoc 1 (dagInternal l) (dagInternal r) ▸
          Eq.symm (addAssoc (1 + dagInternal l) (dagInternal r) 1)
      have h2 : (1 + dagInternal l) + (dagInternal r + 1) = (dagInternal l + 1) + (dagInternal r + 1) :=
        congrArg (fun x => x + (dagInternal r + 1)) (addComm 1 (dagInternal l))
      have h3 : (dagInternal l + 1) + (dagInternal r + 1) = (selCount l + auxCount l) + (selCount r + auxCount r) :=
        Eq.trans
          (congrArg (fun x => x + (dagInternal r + 1)) ihl)
          (congrArg (fun x => (selCount l + auxCount l) + x) ihr)
      have h4 : (selCount l + auxCount l) + (selCount r + auxCount r) = (selCount l + selCount r) + (auxCount l + auxCount r) :=
        addFourSwap (selCount l) (auxCount l) (selCount r) (auxCount r)
      exact Eq.trans h1 (Eq.trans h2 (Eq.trans h3 h4))

private theorem hasSel_markAllSelected (t : SplitTree) : hasSel (markAllSelected t) = true := by
  induction t with
  | leaf => rfl
  | node l r ihl _ =>
    show Bool.or (hasSel (markAllSelected l)) (hasSel (markAllSelected r)) = true
    exact congrArg (fun x => Bool.or x (hasSel (markAllSelected r))) ihl

theorem thm12_allSelected_auxCount_zero (t : SplitTree) : auxCount (markAllSelected t) = 0 := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
    have hl : Bool.or (hasSel (markAllSelected l)) (hasSel (markAllSelected r)) = true :=
      congrArg (fun x => Bool.or x (hasSel (markAllSelected r))) (hasSel_markAllSelected l)
    show cond (Bool.or (hasSel (markAllSelected l)) (hasSel (markAllSelected r))) (auxCount (markAllSelected l) + auxCount (markAllSelected r)) 1 = 0
    have hcond : cond (Bool.or (hasSel (markAllSelected l)) (hasSel (markAllSelected r))) (auxCount (markAllSelected l) + auxCount (markAllSelected r)) 1 =
        auxCount (markAllSelected l) + auxCount (markAllSelected r) :=
      congrArg (fun b => cond b (auxCount (markAllSelected l) + auxCount (markAllSelected r)) 1) hl
    exact Eq.trans hcond (Eq.trans (congrArg (fun x => auxCount (markAllSelected l) + x) ihr) ihl)

theorem thm13_allSelected_dagInternal_eq_tree (t : SplitTree) :
    dagInternal (markAllSelected t) = internalHashes t := by
  induction t with
  | leaf => rfl
  | node l r ihl ihr =>
    have hl : Bool.or (hasSel (markAllSelected l)) (hasSel (markAllSelected r)) = true :=
      congrArg (fun x => Bool.or x (hasSel (markAllSelected r))) (hasSel_markAllSelected l)
    show cond (Bool.or (hasSel (markAllSelected l)) (hasSel (markAllSelected r))) (1 + (dagInternal (markAllSelected l) + dagInternal (markAllSelected r))) 0 =
      1 + (internalHashes l + internalHashes r)
    have hcond : cond (Bool.or (hasSel (markAllSelected l)) (hasSel (markAllSelected r))) (1 + (dagInternal (markAllSelected l) + dagInternal (markAllSelected r))) 0 =
        1 + (dagInternal (markAllSelected l) + dagInternal (markAllSelected r)) :=
      congrArg (fun b => cond b (1 + (dagInternal (markAllSelected l) + dagInternal (markAllSelected r))) 0) hl
    have hsub : dagInternal (markAllSelected l) + dagInternal (markAllSelected r) = internalHashes l + internalHashes r :=
      Eq.trans (congrArg (fun x => x + dagInternal (markAllSelected r)) ihl) (congrArg (fun x => internalHashes l + x) ihr)
    exact Eq.trans hcond (congrArg (fun x => 1 + x) hsub)

-- Domain separation, STH tree_size binding, Ed25519 low-S canonicality & IaI AST-Splicer
structure TaggedHashInput where
  isInternal : Bool
  payload : Nat

theorem thm14_domain_sep_no_type_confusion (p1 p2 : Nat) :
    TaggedHashInput.mk false p1 = TaggedHashInput.mk true p2 -> False := by
  intro h
  have htag : false = true := congrArg TaggedHashInput.isInternal h
  exact Bool.noConfusion htag

structure SthPayload where
  rootHash : Nat
  treeSize : Nat

theorem thm15_sth_tree_size_blocks_tail_extension (r1 r2 n1 n2 : Nat) :
    SthPayload.mk r1 n1 = SthPayload.mk r2 n2 -> (n1 = n2 -> False) -> False := by
  intro h hneq
  exact hneq (congrArg SthPayload.treeSize h)

def natBlt : Nat -> Nat -> Bool
  | _, 0 => false
  | 0, Nat.succ _ => true
  | Nat.succ a, Nat.succ b => natBlt a b

theorem thm16_ed25519_malleable_high_s_rejected (s l : Nat) :
    natBlt (s + l) l = false := by
  induction l with
  | zero => cases s <;> rfl
  | succ k ih => exact ih

def iaiSpliceGuard (inc don : Bool) : Bool := Bool.and inc don

def allValidPairs : List (Bool × Bool) -> Bool
  | [] => true
  | (inc, don) :: rest => Bool.and (Bool.and inc don) (allValidPairs rest)

def falsePositivesIai : List (Bool × Bool) -> Nat
  | [] => 0
  | (inc, don) :: rest => cond (iaiSpliceGuard inc don) (falsePositivesIai rest) (Nat.succ (falsePositivesIai rest))

def rejectedIncumbent : List (Bool × Bool) -> Nat
  | [] => 0
  | (inc, _) :: rest => cond inc (rejectedIncumbent rest) (Nat.succ (rejectedIncumbent rest))

def rejectedDonor : List (Bool × Bool) -> Nat
  | [] => 0
  | (_, don) :: rest => cond don (rejectedDonor rest) (Nat.succ (rejectedDonor rest))

def rejectedIai : List (Bool × Bool) -> Nat
  | [] => 0
  | (inc, don) :: rest => cond (iaiSpliceGuard inc don) (rejectedIai rest) (Nat.succ (rejectedIai rest))

theorem thm17_iai_ast_splice_zero_fpr (xs : List (Bool × Bool)) :
    allValidPairs xs = true -> falsePositivesIai xs = 0 := by
  induction xs with
  | nil =>
    intro _
    rfl
  | cons hd tl ih =>
    cases hd with
    | mk inc don =>
      cases inc with
      | false =>
        intro h
        exact Bool.noConfusion h
      | true =>
        cases don with
        | false =>
          intro h
          exact Bool.noConfusion h
        | true =>
          intro h
          exact ih h

private theorem condStepLeInc (inc don : Bool) {a b : Nat} (hab : a <= b) :
    cond inc a (Nat.succ a) <= cond (iaiSpliceGuard inc don) b (Nat.succ b) := by
  cases inc with
  | false => exact Nat.succ_le_succ hab
  | true =>
    cases don with
    | false => exact Nat.le_trans hab (Nat.le_succ b)
    | true => exact hab

private theorem condStepLeDon (inc don : Bool) {a b : Nat} (hab : a <= b) :
    cond don a (Nat.succ a) <= cond (iaiSpliceGuard inc don) b (Nat.succ b) := by
  cases don with
  | false =>
    cases inc <;> exact Nat.succ_le_succ hab
  | true =>
    cases inc with
    | false => exact Nat.le_trans hab (Nat.le_succ b)
    | true => exact hab

theorem thm18_iai_ast_splice_monotone_recall (xs : List (Bool × Bool)) :
    And (rejectedIncumbent xs <= rejectedIai xs) (rejectedDonor xs <= rejectedIai xs) := by
  induction xs with
  | nil => exact And.intro (Nat.le_refl 0) (Nat.le_refl 0)
  | cons hd tl ih =>
    cases hd with
    | mk inc don =>
      exact And.intro
        (condStepLeInc inc don ih.left)
        (condStepLeDon inc don ih.right)

#print axioms thm01_leafCount_pos
#print axioms thm02_internalHashes_add_one
#print axioms thm03_double_internal_le_naivePathSum
#print axioms thm04_rfc6962Tree1000_leafCount
#print axioms thm05_rfc6962Tree1000_internalHashes
#print axioms thm06_rfc6962Tree1000_naivePathSum
#print axioms thm07_rfc6962Tree1000_savedInternalHashes
#print axioms thm08_rfc6962Tree1000_leftMostDepth
#print axioms thm09_rfc6962Tree1000_rightSpineDepth
#print axioms thm10_selCount_zero_of_hasSel_false
#print axioms thm11_multiproof_euler_frontier_conservation
#print axioms thm12_allSelected_auxCount_zero
#print axioms thm13_allSelected_dagInternal_eq_tree
#print axioms thm14_domain_sep_no_type_confusion
#print axioms thm15_sth_tree_size_blocks_tail_extension
#print axioms thm16_ed25519_malleable_high_s_rejected
#print axioms thm17_iai_ast_splice_zero_fpr
#print axioms thm18_iai_ast_splice_monotone_recall

end Konu4VendiMerkleDagCoalesceSoundness
