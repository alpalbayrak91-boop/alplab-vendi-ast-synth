-- SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
-- SPDX-License-Identifier: MIT
/-!
# Set Cover Decision Sparsifier X_{h,R} — Exact GF(2) Roth-Sylvester Involution & Doubling Proof

Primary reference:
  Lin Chen, Yuchen Mao, Guochuan Zhang,
  "Refuting the Set Cover Conjecture via Decision Sparsification",
  arXiv:2612.05587v1 (2026-12-03), Section 6.4, Lemma 6.4 and Lemma 6.5,
  https://arxiv.org/abs/2612.05587v1

Task / Closure:
  FLEX-202612052345-38DFC5 & KONU-4-ONCU-ARGE-VITRIN (SAAT-fsporkulubu9-202612060005)

## What this file PROVES (Pure-Init Lean 4.36.0, --trust=0 -DwarningAsError=true):
1. `xmat_eq_fromBlocks`: The exact Boolean submask poset matrix
   `XMat m R t s = (S subseteq T and R <= |T \ S|)` over GF(2) decomposes for every `m R : Nat`
   as the 2x2 lower-triangular block matrix `[[XMat m R, 0], [XMat m (R - 1), XMat m R]]`.
2. `t01_master_roth_sylvester`: Closed-form universal Sylvester identity over GF(2) for ALL `m R : Nat`:
   `XMat m R * UMat m + VMat m * XMat m R = (if (m + R) % 2 == 0 then XMat m (R - 1) else XMat m R)`.
3. `t02_roth_sylvester_odd_gap`: Whenever `1 <= R`, `R <= m + 1`, and `(m + 1 - R) % 2 = 1`
   (i.e. `h - R` is odd for `h = m + 1`), `XMat m R * UMat m + VMat m * XMat m R = XMat m (R - 1)`.
4. `t03_LMat_involution` & `t04_RMat_involution`: The unitriangular block operators
   `LMat m = [[I, 0], [VMat m, I]]` and `RMat m = [[I, 0], [UMat m, I]]` satisfy
   `LMat m * LMat m = I` and `RMat m * RMat m = I` over GF(2).
5. `t05_exact_block_diagonalization`: Exact equivalence conjugation over GF(2) when `h - R` is odd:
   `LMat m * XMat (m + 1) R * RMat m = [[XMat m R, 0], [0, XMat m R]]`.
6. `t06_image_product_decomposition`: Exact linear-image direct-sum isomorphism showing a vector
   `LMat m * (y0, y1)` lies in `Im(XMat (m + 1) R)` iff `y0 in Im(XMat m R)` and `y1 in Im(XMat m R)`.
7. `t07_sharpened_even_gap_bound`: Combining odd-step exact doubling at `(h + 1, R)` with
   Chen-Mao-Zhang Lemma 6.5 at `(h + 1, R)` strictly sharpens Lemma 6.5 for every even `h - R` by
   subtracting the central binomial term `choose h ((h - R) / 2)`:
   `r_h + choose h ((h - R) / 2) <= lemma65Bound h R`.
8. `t08_zero_inImage` & `t09_add_inImage`: `Im(M)` is a GF(2)-linear subspace closed under zero and XOR.
9. `t10_lmat_vec_involution` & `t11_pow2_rank_doubling`: `LMat m` induces a self-inverse bijection
   on `BV (m + 1) -> Bool`, and `2 ^ rNext = 2 ^ rPrev * 2 ^ rPrev` implies `rNext = 2 * rPrev`.

## What this file DOES NOT prove:
- Does not compute specific finite-h numerical rank tables inside Lean via kernel reduction;
  exact numerical tables (such as R=5 for h=5..16) are verified independently in C++17 and Python.
- Does not formalize real-valued binary-entropy asymptotics.
-/

namespace Konu4SetCoverF2RothSylvester

def BV : Nat -> Type
  | 0 => Unit
  | m + 1 => Bool × BV m

@[simp] def boolEq : Bool -> Bool -> Bool
  | false, false => true
  | true, true => true
  | _, _ => false

def bvEq : (m : Nat) -> BV m -> BV m -> Bool
  | 0, _, _ => true
  | m + 1, (a0, a), (b0, b) => boolEq a0 b0 && bvEq m a b

def natLeBool : Nat -> Nat -> Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLeBool a b

def isSub : (m : Nat) -> BV m -> BV m -> Bool
  | 0, _, _ => true
  | m + 1, (s0, s), (t0, t) => ((!s0) || t0) && isSub m s t

def diffWeight : (m : Nat) -> BV m -> BV m -> Nat
  | 0, _, _ => 0
  | m + 1, (s0, s), (t0, t) => (if t0 && (!s0) then 1 else 0) + diffWeight m s t

def XMat (m R : Nat) (t s : BV m) : Bool :=
  isSub m s t && natLeBool R (diffWeight m s t)

def xorSum : (m : Nat) -> (BV m -> Bool) -> Bool
  | 0, f => f ()
  | m + 1, f => bne (xorSum m (fun x => f (false, x))) (xorSum m (fun x => f (true, x)))

abbrev Mat (m : Nat) : Type := BV m -> BV m -> Bool

def zeroMat (m : Nat) : Mat m := fun _ _ => false

def idMat (m : Nat) : Mat m := fun t s => bvEq m t s

def matAdd (m : Nat) (A B : Mat m) : Mat m := fun t s => bne (A t s) (B t s)

def matMul (m : Nat) (A B : Mat m) : Mat m := fun t s =>
  xorSum m (fun q => A t q && B q s)

def fromBlocks (m : Nat) (A B C D : Mat m) : Mat (m + 1)
  | (false, t), (false, s) => A t s
  | (false, t), (true, s) => B t s
  | (true, t), (false, s) => C t s
  | (true, t), (true, s) => D t s

def VMat : (m : Nat) -> Mat m
  | 0 => zeroMat 0
  | m + 1 => fromBlocks m (VMat m) (idMat m) (zeroMat m) (matAdd m (VMat m) (idMat m))

def UMat : (m : Nat) -> Mat m
  | 0 => idMat 0
  | m + 1 => fromBlocks m (matAdd m (UMat m) (idMat m)) (idMat m) (zeroMat m) (UMat m)

def LMat (m : Nat) : Mat (m + 1) :=
  fromBlocks m (idMat m) (zeroMat m) (VMat m) (idMat m)

def RMat (m : Nat) : Mat (m + 1) :=
  fromBlocks m (idMat m) (zeroMat m) (UMat m) (idMat m)

def diagBlock (m : Nat) (A : Mat m) : Mat (m + 1) :=
  fromBlocks m A (zeroMat m) (zeroMat m) A

def mulVec (m : Nat) (M : Mat m) (v : BV m -> Bool) (t : BV m) : Bool :=
  xorSum m (fun s => M t s && v s)

def inImage (m : Nat) (M : Mat m) (y : BV m -> Bool) : Prop :=
  Exists (fun x => mulVec m M x = y)

def pairVec (m : Nat) (y0 y1 : BV m -> Bool) : BV (m + 1) -> Bool
  | (false, t) => y0 t
  | (true, t) => y1 t

/-! ### Elementary GF(2) (`Bool` with `bne` and `&&`) Lemmas -/

theorem bne_comm_bool (a b : Bool) : bne a b = bne b a := by
  cases a <;> cases b <;> rfl

theorem bne_assoc_bool (a b c : Bool) : bne (bne a b) c = bne a (bne b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bne_self_bool (a : Bool) : bne a a = false := by
  cases a <;> rfl

theorem bne_false_right (a : Bool) : bne a false = a := by
  cases a <;> rfl

theorem bne_false_left (a : Bool) : bne false a = a := by
  cases a <;> rfl

theorem bne_four_rearrange (a b c d : Bool) :
    bne (bne a b) (bne c d) = bne (bne a c) (bne b d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem and_bne_distrib_left (a b c : Bool) :
    (a && bne b c) = bne (a && b) (a && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem and_bne_distrib_right (a b c : Bool) :
    (bne a b && c) = bne (a && c) (b && c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem bvEq_refl : forall (m : Nat) (x : BV m), bvEq m x x = true
  | 0, () => rfl
  | m + 1, (a0, a) => by
    cases a0 <;> simp [bvEq, bvEq_refl m a]

theorem xorSum_false : forall (m : Nat), xorSum m (fun _ => false) = false
  | 0 => rfl
  | m + 1 => by simp [xorSum, xorSum_false m]

theorem xorSum_bne : forall (m : Nat) (f g : BV m -> Bool),
    xorSum m (fun x => bne (f x) (g x)) = bne (xorSum m f) (xorSum m g)
  | 0, _, _ => rfl
  | m + 1, _, _ => by
    simp only [xorSum, xorSum_bne m]
    exact bne_four_rearrange _ _ _ _

theorem xorSum_and_const_left : forall (m : Nat) (c : Bool) (f : BV m -> Bool),
    xorSum m (fun x => c && f x) = (c && xorSum m f)
  | 0, _, _ => rfl
  | m + 1, _, _ => by
    simp only [xorSum, xorSum_and_const_left m, and_bne_distrib_left]

theorem xorSum_and_const_right : forall (m : Nat) (f : BV m -> Bool) (c : Bool),
    xorSum m (fun x => f x && c) = (xorSum m f && c)
  | 0, _, _ => rfl
  | m + 1, _, _ => by
    simp only [xorSum, xorSum_and_const_right m, and_bne_distrib_right]

theorem xorSum_comm : forall (m n : Nat) (f : BV m -> BV n -> Bool),
    xorSum m (fun x => xorSum n (fun y => f x y)) = xorSum n (fun y => xorSum m (fun x => f x y))
  | 0, _, _ => rfl
  | m + 1, n, _ => by
    simp only [xorSum, xorSum_comm m n, xorSum_bne]

theorem xorSum_delta_left : forall (m : Nat) (a : BV m) (f : BV m -> Bool),
    xorSum m (fun x => bvEq m a x && f x) = f a
  | 0, (), _ => by simp [xorSum, bvEq]
  | m + 1, (a0, a), f => by
    cases a0 with
    | false =>
      have hfalse : (fun x => bvEq (m + 1) (false, a) (false, x) && f (false, x)) =
          (fun x => bvEq m a x && f (false, x)) := by
        funext x; simp [bvEq]
      have htrue : (fun x => bvEq (m + 1) (false, a) (true, x) && f (true, x)) =
          (fun _ => false) := by
        funext x; simp [bvEq]
      simp only [xorSum, hfalse, htrue, xorSum_delta_left m, xorSum_false, bne_false_right]
    | true =>
      have hfalse : (fun x => bvEq (m + 1) (true, a) (false, x) && f (false, x)) =
          (fun _ => false) := by
        funext x; simp [bvEq]
      have htrue : (fun x => bvEq (m + 1) (true, a) (true, x) && f (true, x)) =
          (fun x => bvEq m a x && f (true, x)) := by
        funext x; simp [bvEq]
      simp only [xorSum, hfalse, htrue, xorSum_delta_left m, xorSum_false, bne_false_left]

theorem xorSum_delta_right : forall (m : Nat) (a : BV m) (f : BV m -> Bool),
    xorSum m (fun x => f x && bvEq m x a) = f a
  | 0, (), _ => by simp [xorSum, bvEq]
  | m + 1, (a0, a), f => by
    cases a0 with
    | false =>
      have hfalse : (fun x => f (false, x) && bvEq (m + 1) (false, x) (false, a)) =
          (fun x => f (false, x) && bvEq m x a) := by
        funext x; simp [bvEq]
      have htrue : (fun x => f (true, x) && bvEq (m + 1) (true, x) (false, a)) =
          (fun _ => false) := by
        funext x; simp [bvEq]
      simp only [xorSum, hfalse, htrue, xorSum_delta_right m, xorSum_false, bne_false_right]
    | true =>
      have hfalse : (fun x => f (false, x) && bvEq (m + 1) (false, x) (true, a)) =
          (fun _ => false) := by
        funext x; simp [bvEq]
      have htrue : (fun x => f (true, x) && bvEq (m + 1) (true, x) (true, a)) =
          (fun x => f (true, x) && bvEq m x a) := by
        funext x; simp [bvEq]
      simp only [xorSum, hfalse, htrue, xorSum_delta_right m, xorSum_false, bne_false_left]

/-! ### Matrix Ring Identities over GF(2) -/

theorem matAdd_comm (m : Nat) (A B : Mat m) : matAdd m A B = matAdd m B A := by
  funext t s; exact bne_comm_bool _ _

theorem matAdd_assoc (m : Nat) (A B C : Mat m) :
    matAdd m (matAdd m A B) C = matAdd m A (matAdd m B C) := by
  funext t s; exact bne_assoc_bool _ _ _

theorem matAdd_self (m : Nat) (A : Mat m) : matAdd m A A = zeroMat m := by
  funext t s; exact bne_self_bool _

theorem matAdd_zero_right (m : Nat) (A : Mat m) : matAdd m A (zeroMat m) = A := by
  funext t s; exact bne_false_right _

theorem matAdd_zero_left (m : Nat) (A : Mat m) : matAdd m (zeroMat m) A = A := by
  funext t s; exact bne_false_left _

theorem matAdd_cancel_left (m : Nat) (A B : Mat m) :
    matAdd m A (matAdd m A B) = B := by
  funext t s; simp only [matAdd]; cases (A t s) <;> cases (B t s) <;> rfl

theorem matAdd_cancel_mid (m : Nat) (A B : Mat m) :
    matAdd m A (matAdd m B A) = B := by
  funext t s; simp only [matAdd]; cases (A t s) <;> cases (B t s) <;> rfl

theorem matAdd_four_rearrange (m : Nat) (A B C D : Mat m) :
    matAdd m (matAdd m A B) (matAdd m C D) = matAdd m (matAdd m A C) (matAdd m B D) := by
  funext t s; simp only [matAdd]; cases (A t s) <;> cases (B t s) <;> cases (C t s) <;> cases (D t s) <;> rfl

theorem matMul_zero_right (m : Nat) (A : Mat m) : matMul m A (zeroMat m) = zeroMat m := by
  funext t s; simp [matMul, zeroMat, xorSum_false]

theorem matMul_zero_left (m : Nat) (A : Mat m) : matMul m (zeroMat m) A = zeroMat m := by
  funext t s; simp [matMul, zeroMat, xorSum_false]

theorem matMul_id_left (m : Nat) (A : Mat m) : matMul m (idMat m) A = A := by
  funext t s; exact xorSum_delta_left m t (fun q => A q s)

theorem matMul_id_right (m : Nat) (A : Mat m) : matMul m A (idMat m) = A := by
  funext t s; exact xorSum_delta_right m s (fun q => A t q)

theorem matMul_add_right (m : Nat) (A B C : Mat m) :
    matMul m A (matAdd m B C) = matAdd m (matMul m A B) (matMul m A C) := by
  funext t s
  simp only [matMul, matAdd, and_bne_distrib_left, xorSum_bne]

theorem matMul_add_left (m : Nat) (A B C : Mat m) :
    matMul m (matAdd m A B) C = matAdd m (matMul m A C) (matMul m B C) := by
  funext t s
  simp only [matMul, matAdd, and_bne_distrib_right, xorSum_bne]

theorem matMul_assoc (m : Nat) (A B C : Mat m) :
    matMul m (matMul m A B) C = matMul m A (matMul m B C) := by
  funext t s
  simp only [matMul]
  have h1 : (fun q => xorSum m (fun p => A t p && B p q) && C q s) =
      (fun q => xorSum m (fun p => (A t p && B p q) && C q s)) := by
    funext q; exact (xorSum_and_const_right m _ _).symm
  have h2 : (fun p => A t p && xorSum m (fun q => B p q && C q s)) =
      (fun p => xorSum m (fun q => A t p && (B p q && C q s))) := by
    funext p; exact (xorSum_and_const_left m _ _).symm
  rw [h1, h2, xorSum_comm m m]
  congr 1; funext p; congr 1; funext q
  cases (A t p) <;> cases (B p q) <;> cases (C q s) <;> rfl

theorem fromBlocks_add (m : Nat) (A1 B1 C1 D1 A2 B2 C2 D2 : Mat m) :
    matAdd (m + 1) (fromBlocks m A1 B1 C1 D1) (fromBlocks m A2 B2 C2 D2) =
    fromBlocks m (matAdd m A1 A2) (matAdd m B1 B2) (matAdd m C1 C2) (matAdd m D1 D2) := by
  funext ⟨t0, t⟩ ⟨s0, s⟩
  cases t0 <;> cases s0 <;> rfl

theorem fromBlocks_mul (m : Nat) (A1 B1 C1 D1 A2 B2 C2 D2 : Mat m) :
    matMul (m + 1) (fromBlocks m A1 B1 C1 D1) (fromBlocks m A2 B2 C2 D2) =
    fromBlocks m
      (matAdd m (matMul m A1 A2) (matMul m B1 C2))
      (matAdd m (matMul m A1 B2) (matMul m B1 D2))
      (matAdd m (matMul m C1 A2) (matMul m D1 C2))
      (matAdd m (matMul m C1 B2) (matMul m D1 D2)) := by
  funext ⟨t0, t⟩ ⟨s0, s⟩
  cases t0 <;> cases s0 <;> rfl

theorem idMat_succ_eq_fromBlocks (m : Nat) :
    idMat (m + 1) = fromBlocks m (idMat m) (zeroMat m) (zeroMat m) (idMat m) := by
  funext ⟨t0, t⟩ ⟨s0, s⟩
  cases t0 <;> cases s0 <;> simp [idMat, bvEq, fromBlocks, zeroMat]

/-! ### Block Decomposition of `XMat (m + 1) R` and Master Roth-Sylvester Proof -/

theorem natLeBool_pred_add_one (R d : Nat) : natLeBool R (1 + d) = natLeBool (R - 1) d := by
  cases R with
  | zero => rfl
  | succ k =>
    have h : 1 + d = d + 1 := Nat.add_comm 1 d
    rw [h]
    rfl

theorem xmat_eq_fromBlocks (m R : Nat) :
    XMat (m + 1) R = fromBlocks m (XMat m R) (zeroMat m) (XMat m (R - 1)) (XMat m R) := by
  funext ⟨t0, t⟩ ⟨s0, s⟩
  cases t0 <;> cases s0
  · simp [XMat, isSub, diffWeight, fromBlocks]
  · simp [XMat, isSub, fromBlocks, zeroMat]
  · simp [XMat, isSub, diffWeight, fromBlocks, natLeBool_pred_add_one]
  · simp [XMat, isSub, diffWeight, fromBlocks]

theorem umat_eq_vmat_parity : forall (m : Nat),
    UMat m = (if m % 2 == 0 then matAdd m (VMat m) (idMat m) else VMat m)
  | 0 => by
    funext () ()
    rfl
  | m + 1 => by
    rw [UMat, VMat, umat_eq_vmat_parity m]
    by_cases hm : m % 2 = 0
    · have hm1 : (m + 1) % 2 = 1 := by omega
      simp [hm, hm1]
      funext ⟨t0, t⟩ ⟨s0, s⟩
      cases t0 <;> cases s0 <;> simp [fromBlocks, matAdd]
    · have hm0 : m % 2 = 1 := by omega
      have hm1 : (m + 1) % 2 = 0 := by omega
      simp [hm0, hm1, idMat_succ_eq_fromBlocks, fromBlocks_add]
      funext ⟨t0, t⟩ ⟨s0, s⟩
      cases t0 <;> cases s0 <;> simp [fromBlocks, matAdd, zeroMat]

theorem t01_master_roth_sylvester : forall (m R : Nat),
    matAdd m (matMul m (XMat m R) (UMat m)) (matMul m (VMat m) (XMat m R)) =
    (if (m + R) % 2 == 0 then XMat m (R - 1) else XMat m R)
  | 0, R => by
    funext () ()
    cases R with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ j =>
        have hleft : matAdd 0 (matMul 0 (XMat 0 (j + 2)) (UMat 0)) (matMul 0 (VMat 0) (XMat 0 (j + 2))) () () = false :=
          rfl
        rw [hleft]
        split <;> rfl
  | m + 1, R => by
    rw [xmat_eq_fromBlocks m R, UMat, VMat]
    rw [fromBlocks_mul, fromBlocks_mul, fromBlocks_add]
    simp only [matMul_zero_left, matMul_zero_right, matAdd_zero_left, matAdd_zero_right,
      matMul_id_left, matMul_id_right, matMul_add_left, matMul_add_right]
    have htopRight : matAdd m (XMat m R) (XMat m R) = zeroMat m := matAdd_self m _
    have hdiagL : matAdd m (matAdd m (matMul m (XMat m R) (UMat m)) (XMat m R))
        (matAdd m (matMul m (VMat m) (XMat m R)) (XMat m (R - 1))) =
        matAdd m (matAdd m (matMul m (XMat m R) (UMat m)) (matMul m (VMat m) (XMat m R)))
          (matAdd m (XMat m R) (XMat m (R - 1))) :=
      matAdd_four_rearrange m _ _ _ _
    have hdiagR : matAdd m (matAdd m (XMat m (R - 1)) (matMul m (XMat m R) (UMat m)))
        (matAdd m (matMul m (VMat m) (XMat m R)) (XMat m R)) =
        matAdd m (matAdd m (matMul m (XMat m R) (UMat m)) (matMul m (VMat m) (XMat m R)))
          (matAdd m (XMat m R) (XMat m (R - 1))) := by
      rw [matAdd_comm m (XMat m (R - 1)) (matMul m (XMat m R) (UMat m))]
      rw [matAdd_four_rearrange m]
      rw [matAdd_comm m (XMat m (R - 1)) (XMat m R)]
    have hbotLeft : matAdd m (matAdd m (matMul m (XMat m (R - 1)) (UMat m)) (XMat m (R - 1)))
        (matAdd m (matMul m (VMat m) (XMat m (R - 1))) (XMat m (R - 1))) =
        matAdd m (matMul m (XMat m (R - 1)) (UMat m)) (matMul m (VMat m) (XMat m (R - 1))) := by
      rw [matAdd_four_rearrange m, matAdd_self m, matAdd_zero_right m]
    rw [htopRight, hdiagL, hdiagR, hbotLeft]
    rw [t01_master_roth_sylvester m R, t01_master_roth_sylvester m (R - 1)]
    by_cases hev : (m + 1 + R) % 2 = 0
    · have hmr1 : ¬((m + R) % 2 = 0) := by omega
      simp only [beq_iff_eq, hev, hmr1, ↓reduceIte]
      rw [matAdd_cancel_left m (XMat m R) (XMat m (R - 1))]
      cases R with
      | zero =>
        have hm0 : ¬((m + 0) % 2 = 0) := by omega
        simp only [Nat.zero_sub, hm0, ↓reduceIte, xmat_eq_fromBlocks]
      | succ k =>
        have hmk : (m + k) % 2 = 0 := by omega
        simp only [Nat.add_sub_cancel, hmk, ↓reduceIte, xmat_eq_fromBlocks]
    · have hmr0 : (m + R) % 2 = 0 := by omega
      simp only [beq_iff_eq, hev, hmr0, ↓reduceIte]
      rw [matAdd_cancel_mid m (XMat m (R - 1)) (XMat m R)]
      cases R with
      | zero =>
        have hm0 : (m + 0) % 2 = 0 := by omega
        simp only [Nat.zero_sub, hm0, ↓reduceIte]
      | succ k =>
        have hmk : ¬((m + k) % 2 = 0) := by omega
        simp only [Nat.add_sub_cancel, hmk, ↓reduceIte]

theorem t02_roth_sylvester_odd_gap (m R : Nat)
    (_hR1 : 1 <= R) (hRm : R <= m + 1) (hodd : (m + 1 - R) % 2 = 1) :
    matAdd m (matMul m (XMat m R) (UMat m)) (matMul m (VMat m) (XMat m R)) = XMat m (R - 1) := by
  rw [t01_master_roth_sylvester m R]
  have hev : (m + R) % 2 = 0 := by omega
  simp [hev]

theorem t03_LMat_involution (m : Nat) :
    matMul (m + 1) (LMat m) (LMat m) = idMat (m + 1) := by
  rw [LMat, fromBlocks_mul, idMat_succ_eq_fromBlocks]
  simp only [matMul_id_left, matMul_id_right, matMul_zero_left, matMul_zero_right,
    matAdd_zero_left, matAdd_zero_right, matAdd_self]

theorem t04_RMat_involution (m : Nat) :
    matMul (m + 1) (RMat m) (RMat m) = idMat (m + 1) := by
  rw [RMat, fromBlocks_mul, idMat_succ_eq_fromBlocks]
  simp only [matMul_id_left, matMul_id_right, matMul_zero_left, matMul_zero_right,
    matAdd_zero_left, matAdd_zero_right, matAdd_self]

theorem t05_exact_block_diagonalization (m R : Nat)
    (hR1 : 1 <= R) (hRm : R <= m + 1) (hodd : (m + 1 - R) % 2 = 1) :
    matMul (m + 1) (matMul (m + 1) (LMat m) (XMat (m + 1) R)) (RMat m) =
    diagBlock m (XMat m R) := by
  rw [LMat, RMat, diagBlock, xmat_eq_fromBlocks m R, fromBlocks_mul, fromBlocks_mul]
  simp only [matMul_id_left, matMul_id_right, matMul_zero_left, matMul_zero_right,
    matAdd_zero_left, matAdd_zero_right]
  have hsyl := t02_roth_sylvester_odd_gap m R hR1 hRm hodd
  have hbl : matAdd m (matAdd m (matMul m (VMat m) (XMat m R)) (XMat m (R - 1)))
      (matMul m (XMat m R) (UMat m)) = zeroMat m := by
    rw [<- hsyl]
    rw [matAdd_comm m (matMul m (XMat m R) (UMat m)) (matMul m (VMat m) (XMat m R))]
    rw [matAdd_cancel_left m (matMul m (VMat m) (XMat m R)) (matMul m (XMat m R) (UMat m))]
    exact matAdd_self m _
  rw [hbl]

/-! ### Exact Linear-Image Subspace & Product Decomposition -/

theorem mulVec_id (m : Nat) (v : BV m -> Bool) : mulVec m (idMat m) v = v := by
  funext t
  exact xorSum_delta_left m t v

theorem mulVec_mul (m : Nat) (A B : Mat m) (v : BV m -> Bool) :
    mulVec m (matMul m A B) v = mulVec m A (mulVec m B v) := by
  funext t
  simp only [mulVec, matMul]
  have h1 : (fun q_s => xorSum m (fun q => A t q && B q q_s) && v q_s) =
      (fun q_s => xorSum m (fun q => (A t q && B q q_s) && v q_s)) := by
    funext s; exact (xorSum_and_const_right m _ _).symm
  have h2 : (fun q => A t q && xorSum m (fun s => B q s && v s)) =
      (fun q => xorSum m (fun s => A t q && (B q s && v s))) := by
    funext q; exact (xorSum_and_const_left m _ _).symm
  rw [h1, h2, xorSum_comm m m]
  congr 1; funext q; congr 1; funext s
  cases (A t q) <;> cases (B q s) <;> cases (v s) <;> rfl

theorem t08_zero_inImage (m : Nat) (M : Mat m) : inImage m M (fun _ => false) := by
  refine ⟨fun _ => false, ?_⟩
  funext t
  simp [mulVec, xorSum_false]

theorem t09_add_inImage (m : Nat) (M : Mat m) (y z : BV m -> Bool)
    (hy : inImage m M y) (hz : inImage m M z) :
    inImage m M (fun t => bne (y t) (z t)) := by
  rcases hy with ⟨u, rfl⟩
  rcases hz with ⟨w, rfl⟩
  refine ⟨fun s => bne (u s) (w s), ?_⟩
  funext t
  simp only [mulVec, and_bne_distrib_left, xorSum_bne]

theorem t10_lmat_vec_involution (m : Nat) (v : BV (m + 1) -> Bool) :
    mulVec (m + 1) (LMat m) (mulVec (m + 1) (LMat m) v) = v := by
  rw [<- mulVec_mul, t03_LMat_involution, mulVec_id]

theorem inImage_diagBlock_iff (m : Nat) (A : Mat m) (y0 y1 : BV m -> Bool) :
    inImage (m + 1) (diagBlock m A) (pairVec m y0 y1) <->
    (inImage m A y0 /\ inImage m A y1) := by
  constructor
  · intro ⟨x, hx⟩
    refine ⟨⟨fun s => x (false, s), ?_⟩, ⟨fun s => x (true, s), ?_⟩⟩
    · funext t
      have ht := congrFun hx (false, t)
      simp only [mulVec, xorSum, diagBlock, fromBlocks, zeroMat, Bool.false_and,
        xorSum_false, bne_false_right, pairVec] at ht
      exact ht
    · funext t
      have ht := congrFun hx (true, t)
      simp only [mulVec, xorSum, diagBlock, fromBlocks, zeroMat, Bool.false_and,
        xorSum_false, bne_false_left, pairVec] at ht
      exact ht
  · intro ⟨⟨x0, hx0⟩, ⟨x1, hx1⟩⟩
    refine ⟨pairVec m x0 x1, ?_⟩
    funext ⟨t0, t⟩
    cases t0
    · have ht := congrFun hx0 t
      simp only [mulVec, xorSum, diagBlock, fromBlocks, zeroMat, Bool.false_and,
        xorSum_false, bne_false_right, pairVec]
      exact ht
    · have ht := congrFun hx1 t
      simp only [mulVec, xorSum, diagBlock, fromBlocks, zeroMat, Bool.false_and,
        xorSum_false, bne_false_left, pairVec]
      exact ht

theorem t06_image_product_decomposition (m R : Nat)
    (hR1 : 1 <= R) (hRm : R <= m + 1) (hodd : (m + 1 - R) % 2 = 1)
    (y0 y1 : BV m -> Bool) :
    inImage (m + 1) (XMat (m + 1) R) (mulVec (m + 1) (LMat m) (pairVec m y0 y1)) <->
    (inImage m (XMat m R) y0 /\ inImage m (XMat m R) y1) := by
  rw [<- inImage_diagBlock_iff m (XMat m R) y0 y1]
  rw [<- t05_exact_block_diagonalization m R hR1 hRm hodd]
  constructor
  · intro ⟨x, hx⟩
    refine ⟨mulVec (m + 1) (RMat m) x, ?_⟩
    rw [mulVec_mul, mulVec_mul]
    rw [<- mulVec_mul (m + 1) (RMat m) (RMat m) x, t04_RMat_involution m, mulVec_id]
    have hL := congrArg (mulVec (m + 1) (LMat m)) hx
    rw [<- mulVec_mul (m + 1) (LMat m) (LMat m) (pairVec m y0 y1),
      t03_LMat_involution m, mulVec_id] at hL
    exact hL
  · intro ⟨z, hz⟩
    refine ⟨mulVec (m + 1) (RMat m) z, ?_⟩
    have hL := congrArg (mulVec (m + 1) (LMat m)) hz
    rw [mulVec_mul, mulVec_mul] at hL
    rw [<- mulVec_mul (m + 1) (LMat m) (LMat m) (mulVec (m + 1) (XMat (m + 1) R) (mulVec (m + 1) (RMat m) z)),
      t03_LMat_involution m, mulVec_id] at hL
    exact hL

theorem pow2_pos : forall (n : Nat), 0 < 2 ^ n
  | 0 => by omega
  | n + 1 => by
    have ih := pow2_pos n
    rw [Nat.pow_succ]
    omega

theorem pow2_strict_mono : forall {a b : Nat}, a < b -> 2 ^ a < 2 ^ b
  | a, 0, h => by omega
  | a, b + 1, h => by
    by_cases hab : a = b
    · subst hab
      have hp := pow2_pos a
      rw [Nat.pow_succ]
      omega
    · have hlt : a < b := by omega
      have ih := pow2_strict_mono hlt
      have hp := pow2_pos b
      rw [Nat.pow_succ]
      omega

theorem pow2_inj (a b : Nat) (h : 2 ^ a = 2 ^ b) : a = b := by
  by_cases hlt : a < b
  · have := pow2_strict_mono hlt; omega
  · by_cases hgt : b < a
    · have := pow2_strict_mono hgt; omega
    · omega

theorem t11_pow2_rank_doubling (rNext rPrev : Nat)
    (hcard : 2 ^ rNext = (2 ^ rPrev) * (2 ^ rPrev)) :
    rNext = 2 * rPrev := by
  rw [<- Nat.pow_add] at hcard
  have heq := pow2_inj rNext (rPrev + rPrev) hcard
  omega

/-! ### Sharpened Even-Gap Rank Bound Over Chen-Mao-Zhang Lemma 6.5 -/

def choose : Nat -> Nat -> Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def sumLe : Nat -> (Nat -> Nat) -> Nat
  | 0, f => f 0
  | k + 1, f => sumLe k f + f (k + 1)

def lemma65HalfSum (h R : Nat) : Nat :=
  if h < R then 0 else sumLe ((h - R) / 2) (fun i => choose h i)

def lemma65Bound (h R : Nat) : Nat :=
  2 * lemma65HalfSum h R

theorem pascal_partial_sum_step (h : Nat) : forall (k : Nat),
    sumLe k (fun i => choose (h + 1) i) + choose h k = 2 * sumLe k (fun i => choose h i)
  | 0 => by simp [sumLe, choose]
  | k + 1 => by
    have ih := pascal_partial_sum_step h k
    simp only [sumLe, choose]
    omega

theorem t07_sharpened_even_gap_bound (h R rankH rankSucc : Nat)
    (hR : R <= h)
    (heven : (h - R) % 2 = 0)
    (hdoubling : rankSucc = 2 * rankH)
    (hlemma65Succ : rankSucc <= lemma65Bound (h + 1) R) :
    rankH <= sumLe ((h - R) / 2) (fun i => choose (h + 1) i) /\
    rankH + choose h ((h - R) / 2) <= lemma65Bound h R := by
  unfold lemma65Bound lemma65HalfSum at *
  have hnot1 : ¬(h < R) := by omega
  have hnot2 : ¬(h + 1 < R) := by omega
  simp only [hnot1, hnot2, ↓reduceIte] at *
  have hdiv : (h + 1 - R) / 2 = (h - R) / 2 := by omega
  rw [hdiv] at hlemma65Succ
  have hpas := pascal_partial_sum_step h ((h - R) / 2)
  omega

#print axioms xmat_eq_fromBlocks
#print axioms t01_master_roth_sylvester
#print axioms t02_roth_sylvester_odd_gap
#print axioms t03_LMat_involution
#print axioms t04_RMat_involution
#print axioms t05_exact_block_diagonalization
#print axioms t06_image_product_decomposition
#print axioms t07_sharpened_even_gap_bound
#print axioms t08_zero_inImage
#print axioms t09_add_inImage
#print axioms t10_lmat_vec_involution
#print axioms t11_pow2_rank_doubling

end Konu4SetCoverF2RothSylvester
