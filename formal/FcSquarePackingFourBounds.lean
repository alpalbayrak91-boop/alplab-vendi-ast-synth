import Mathlib.Analysis.InnerProductSpace.PiL2
-- SPDX-License-Identifier: MIT
/-!
# Formal Proofs of Four Upper-Bound Theorems in `FormalConjectures/Wikipedia/SquarePacking.lean`

Standalone kernel-checked Lean 4 + Mathlib4 formalization matching the exact definitions,
notation (`ℝ²`), and `IsometryEquiv` (`ℝ² ≃ᵢ ℝ²`) structure of upstream
`google-deepmind/formal-conjectures` (`FormalConjectures/Wikipedia/SquarePacking.lean`,
blob SHA `70b8955b8a82d1d0e0651873e58dc75f2a93c5d6`, `@[category textbook, AMS 51]`).

## Scope Disclosure
- What this module proves:
  1. `SquarePacking.eleven_square_packing_in_square_bound`:
     `Nonempty (Packing 11 UnitSquare (Square 3.877084))`
  2. `SquarePacking.seventeen_square_packing_in_square_bound`:
     `Nonempty (Packing 17 UnitSquare (Square 4.6756))`
  3. `SquarePacking.twenty_one_circle_packing_in_square_bound`:
     `Nonempty (Packing 21 UnitCircle (Square 9.359))`
  4. `SquarePacking.fifteen_circle_packing_in_circle_bound`:
     `Nonempty (Packing 15 UnitCircle (Circle (1 + NNReal.sqrt (6 + 2 / NNReal.sqrt 5 + 4 * NNReal.sqrt (1 + 2 / NNReal.sqrt 5)))))`
- Method disclosure:
  Finite integer rotational norms, bounding-box projections, separating-axis checks (11 and 17
  unit squares), rational grid squared-distance inequalities (21 unit circles), and exact
  biquadratic integer ring (`Z[sqrt 5, 5 * sqrt(1 + 2 / sqrt 5)]`) tangency/separation certificates
  (15 unit circles, overcoming zero-slack boundary tangency) are discharged via Lean's pure
  kernel `decide` tactic and lifted to continuous open sets in `ℝ²` via exact algebraic and
  analytic bridge lemmas (`evalSqEquiv`, `proj_bounds_real`, `q5bLower1000_le_mul_eval`, and
  `open_unit_disk_in_circle`).
- What this module does NOT prove:
  It does NOT prove the corresponding open `IsLeast` optimality conjectures
  (`least_eleven_square_packing_in_square`, `least_seventeen_square_packing_in_square`,
  `least_twenty_one_circle_packing_in_square`, `least_fifteen_circle_packing_in_circle`),
  nor `three_square_packing_in_circle_bound` (already covered by upstream PR #8636).

Author: Alp Albayrak, Independent researcher, Istanbul, Turkiye, ORCID 0009-0008-9737-4477.
-/

scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

open EuclideanGeometry
open scoped NNReal

namespace SquarePacking

/-- A square of a particular side length as an open subset of the Euclidean plane.
Matches `FormalConjectures/Wikipedia/SquarePacking.lean` verbatim. -/
def Square (side : ℝ) : Set ℝ² :=
  {p : ℝ² | 0 < p 0 ∧ p 0 < side ∧ 0 < p 1 ∧ p 1 < side}

/-- The open unit square as a subset of the Euclidean plane. -/
def UnitSquare : Set ℝ² := Square 1

/-- An open disk of radius `r` as a subset of the Euclidean plane.
Matches `FormalConjectures/Wikipedia/SquarePacking.lean` verbatim. -/
def Circle (r : ℝ≥0) : Set ℝ² :=
  {p : ℝ² | p 0 ^ 2 + p 1 ^ 2 < (r : ℝ) ^ 2}

/-- The open unit disk as a subset of the Euclidean plane. -/
def UnitCircle : Set ℝ² := Circle 1

/-- A packing of `n` isometric equivalences of `s` inside `S`.
Matches `FormalConjectures/Wikipedia/SquarePacking.lean` verbatim. -/
structure Packing (n : ℕ) (s : Set ℝ²) (S : Set ℝ²) where
  embeddings : Fin n → (ℝ² ≃ᵢ ℝ²)
  disjoint : Pairwise fun i j => Disjoint (embeddings i '' s) (embeddings j '' s)
  inside : ∀ i : Fin n, embeddings i '' s ⊆ S

/-! ## Part 1: Parametric Rigid-Motion & Separating-Axis Engine for Unit-Square Packings -/

private structure IntSq where
  cn : ℤ
  sn : ℤ
  txn : ℤ
  tyn : ℤ

private def projMinZ (M D : ℤ) (sq : IntSq) (ax ay : ℤ) : ℤ :=
  let u := D * (ax * sq.cn + ay * sq.sn)
  let v := D * (-ax * sq.sn + ay * sq.cn)
  M * (ax * sq.txn + ay * sq.tyn) + min 0 u + min 0 v

private def projMaxZ (M D : ℤ) (sq : IntSq) (ax ay : ℤ) : ℤ :=
  let u := D * (ax * sq.cn + ay * sq.sn)
  let v := D * (-ax * sq.sn + ay * sq.cn)
  M * (ax * sq.txn + ay * sq.tyn) + max 0 u + max 0 v

private def isUnitRot (M : ℤ) (sq : IntSq) : Bool :=
  decide (sq.cn * sq.cn + sq.sn * sq.sn = M * M)

private def isInBox (M D SD : ℤ) (sq : IntSq) : Bool :=
  decide (0 ≤ projMinZ M D sq 1 0 ∧ projMaxZ M D sq 1 0 ≤ M * SD ∧
          0 ≤ projMinZ M D sq 0 1 ∧ projMaxZ M D sq 0 1 ≤ M * SD)

private def separatedOn (M D : ℤ) (sq1 sq2 : IntSq) (ax ay : ℤ) : Bool :=
  decide (projMaxZ M D sq1 ax ay ≤ projMinZ M D sq2 ax ay ∨
          projMaxZ M D sq2 ax ay ≤ projMinZ M D sq1 ax ay)

private def pairSeparated (M D : ℤ) (axes : List (ℤ × ℤ)) (sq1 sq2 : IntSq) : Bool :=
  axes.any (fun (ax, ay) => separatedOn M D sq1 sq2 ax ay)

private lemma linear_bounds_strict {a b x y : ℝ} (h : a ≠ 0 ∨ b ≠ 0)
    (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1) :
    min 0 a + min 0 b < a * x + b * y ∧ a * x + b * y < max 0 a + max 0 b := by
  rcases lt_trichotomy a 0 with ha | rfl | ha <;> rcases lt_trichotomy b 0 with hb | rfl | hb
  · constructor <;> simp [min_eq_right_of_lt ha, min_eq_right_of_lt hb,
      max_eq_left_of_lt ha, max_eq_left_of_lt hb] <;> nlinarith
  · constructor <;> simp [min_eq_right_of_lt ha, max_eq_left_of_lt ha] <;> nlinarith
  · constructor <;> simp [min_eq_right_of_lt ha, min_eq_left_of_lt hb,
      max_eq_left_of_lt ha, max_eq_right_of_lt hb] <;> nlinarith
  · constructor <;> simp [min_eq_right_of_lt hb, max_eq_left_of_lt hb] <;> nlinarith
  · exact absurd h (by simp)
  · constructor <;> simp [min_eq_left_of_lt hb, max_eq_right_of_lt hb] <;> nlinarith
  · constructor <;> simp [min_eq_left_of_lt ha, min_eq_right_of_lt hb,
      max_eq_right_of_lt ha, max_eq_left_of_lt hb] <;> nlinarith
  · constructor <;> simp [min_eq_left_of_lt ha, max_eq_right_of_lt ha] <;> nlinarith
  · constructor <;> simp [min_eq_left_of_lt ha, min_eq_left_of_lt hb,
      max_eq_right_of_lt ha, max_eq_right_of_lt hb] <;> nlinarith

private noncomputable def evalSq (M D : ℤ) (sq : IntSq) (p : ℝ²) : ℝ² :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![((sq.cn : ℝ) / (M : ℝ)) * p 0 - ((sq.sn : ℝ) / (M : ℝ)) * p 1 + (sq.txn : ℝ) / (D : ℝ),
      ((sq.sn : ℝ) / (M : ℝ)) * p 0 + ((sq.cn : ℝ) / (M : ℝ)) * p 1 + (sq.tyn : ℝ) / (D : ℝ)]

private noncomputable def evalSqInv (M D : ℤ) (sq : IntSq) (q : ℝ²) : ℝ² :=
  let dx := q 0 - (sq.txn : ℝ) / (D : ℝ)
  let dy := q 1 - (sq.tyn : ℝ) / (D : ℝ)
  (EuclideanSpace.equiv (Fin 2) ℝ).symm
    ![((sq.cn : ℝ) / (M : ℝ)) * dx + ((sq.sn : ℝ) / (M : ℝ)) * dy,
      -((sq.sn : ℝ) / (M : ℝ)) * dx + ((sq.cn : ℝ) / (M : ℝ)) * dy]

private lemma evalSq_0 (M D : ℤ) (sq : IntSq) (p : ℝ²) :
    evalSq M D sq p 0 = ((sq.cn : ℝ) / (M : ℝ)) * p 0 - ((sq.sn : ℝ) / (M : ℝ)) * p 1 +
      (sq.txn : ℝ) / (D : ℝ) := by
  simp [evalSq]

private lemma evalSq_1 (M D : ℤ) (sq : IntSq) (p : ℝ²) :
    evalSq M D sq p 1 = ((sq.sn : ℝ) / (M : ℝ)) * p 0 + ((sq.cn : ℝ) / (M : ℝ)) * p 1 +
      (sq.tyn : ℝ) / (D : ℝ) := by
  simp [evalSq]

private lemma evalSqInv_0 (M D : ℤ) (sq : IntSq) (q : ℝ²) :
    evalSqInv M D sq q 0 = ((sq.cn : ℝ) / (M : ℝ)) * (q 0 - (sq.txn : ℝ) / (D : ℝ)) +
      ((sq.sn : ℝ) / (M : ℝ)) * (q 1 - (sq.tyn : ℝ) / (D : ℝ)) := by
  simp [evalSqInv]

private lemma evalSqInv_1 (M D : ℤ) (sq : IntSq) (q : ℝ²) :
    evalSqInv M D sq q 1 = -((sq.sn : ℝ) / (M : ℝ)) * (q 0 - (sq.txn : ℝ) / (D : ℝ)) +
      ((sq.cn : ℝ) / (M : ℝ)) * (q 1 - (sq.tyn : ℝ) / (D : ℝ)) := by
  simp [evalSqInv]

private lemma rot_unit_real {M : ℤ} (hM : (0 : ℝ) < (M : ℝ)) (sq : IntSq)
    (hrot : isUnitRot M sq = true) :
    ((sq.cn : ℝ) / (M : ℝ)) ^ 2 + ((sq.sn : ℝ) / (M : ℝ)) ^ 2 = 1 := by
  have hz : sq.cn * sq.cn + sq.sn * sq.sn = M * M := of_decide_eq_true hrot
  have hr : (sq.cn : ℝ) * (sq.cn : ℝ) + (sq.sn : ℝ) * (sq.sn : ℝ) = (M : ℝ) * (M : ℝ) := by
    exact_mod_cast hz
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hM
  field_simp [hMne]
  nlinarith

private lemma evalSq_isometry {M : ℤ} (hM : (0 : ℝ) < (M : ℝ)) (D : ℤ) (sq : IntSq)
    (hrot : isUnitRot M sq = true) : Isometry (evalSq M D sq) := by
  have hunit := rot_unit_real hM sq hrot
  rw [isometry_iff_dist_eq]
  intro x y
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  congr 1
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs, evalSq_0, evalSq_1]
  nlinarith [sq_nonneg (x 0 - y 0), sq_nonneg (x 1 - y 1)]

private noncomputable def evalSqEquiv {M : ℤ} (hM : (0 : ℝ) < (M : ℝ)) (D : ℤ) (sq : IntSq)
    (hrot : isUnitRot M sq = true) : ℝ² ≃ᵢ ℝ² where
  toFun := evalSq M D sq
  invFun := evalSqInv M D sq
  left_inv p := by
    have hunit := rot_unit_real hM sq hrot
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, evalSqInv_0, evalSq_0, evalSq_1]
      linear_combination p 0 * hunit
    · simp only [Fin.mk_one, evalSqInv_1, evalSq_0, evalSq_1]
      linear_combination p 1 * hunit
  right_inv q := by
    have hunit := rot_unit_real hM sq hrot
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, evalSq_0, evalSqInv_0, evalSqInv_1]
      linear_combination (q 0 - (sq.txn : ℝ) / (D : ℝ)) * hunit
    · simp only [Fin.mk_one, evalSq_1, evalSqInv_0, evalSqInv_1]
      linear_combination (q 1 - (sq.tyn : ℝ) / (D : ℝ)) * hunit
  isometry_toFun := evalSq_isometry hM D sq hrot

private lemma proj_bounds_real {M D : ℤ} (hM : (0 : ℝ) < (M : ℝ)) (hD : (0 : ℝ) < (D : ℝ))
    (sq : IntSq) (hrot : isUnitRot M sq = true)
    (ax ay : ℤ) (hax : (ax : ℝ) ^ 2 + (ay : ℝ) ^ 2 > 0)
    {p : ℝ²} (hp : p ∈ UnitSquare) :
    (projMinZ M D sq ax ay : ℝ) <
      (M : ℝ) * (D : ℝ) * ((ax : ℝ) * evalSq M D sq p 0 + (ay : ℝ) * evalSq M D sq p 1) ∧
    (M : ℝ) * (D : ℝ) * ((ax : ℝ) * evalSq M D sq p 0 + (ay : ℝ) * evalSq M D sq p 1) <
      (projMaxZ M D sq ax ay : ℝ) := by
  have hz : sq.cn * sq.cn + sq.sn * sq.sn = M * M := of_decide_eq_true hrot
  have hr : (sq.cn : ℝ) * (sq.cn : ℝ) + (sq.sn : ℝ) * (sq.sn : ℝ) = (M : ℝ) * (M : ℝ) := by
    exact_mod_cast hz
  have hMne : (M : ℝ) ≠ 0 := ne_of_gt hM
  have hDne : (D : ℝ) ≠ 0 := ne_of_gt hD
  set u : ℝ := (D : ℝ) * ((ax : ℝ) * (sq.cn : ℝ) + (ay : ℝ) * (sq.sn : ℝ))
  set v : ℝ := (D : ℝ) * (-(ax : ℝ) * (sq.sn : ℝ) + (ay : ℝ) * (sq.cn : ℝ))
  have huv : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h
    push Not at h
    have hsum : u ^ 2 + v ^ 2 = (D : ℝ) ^ 2 * ((ax : ℝ) ^ 2 + (ay : ℝ) ^ 2) *
        ((sq.cn : ℝ) * (sq.cn : ℝ) + (sq.sn : ℝ) * (sq.sn : ℝ)) := by ring
    rw [h.1, h.2, hr] at hsum
    have hpos : (D : ℝ) ^ 2 * ((ax : ℝ) ^ 2 + (ay : ℝ) ^ 2) * ((M : ℝ) * (M : ℝ)) > 0 := by
      positivity
    linarith
  have hlin := linear_bounds_strict huv hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have heq : (M : ℝ) * (D : ℝ) * ((ax : ℝ) * evalSq M D sq p 0 + (ay : ℝ) * evalSq M D sq p 1) =
      (M : ℝ) * ((ax : ℝ) * (sq.txn : ℝ) + (ay : ℝ) * (sq.tyn : ℝ)) + (u * p 0 + v * p 1) := by
    rw [evalSq_0, evalSq_1]
    field_simp [hMne, hDne]
    simp only [u, v]
    ring
  rw [heq]
  have hmin : (projMinZ M D sq ax ay : ℝ) =
      (M : ℝ) * ((ax : ℝ) * (sq.txn : ℝ) + (ay : ℝ) * (sq.tyn : ℝ)) + min 0 u + min 0 v := by
    simp only [projMinZ, u, v]; push_cast; rfl
  have hmax : (projMaxZ M D sq ax ay : ℝ) =
      (M : ℝ) * ((ax : ℝ) * (sq.txn : ℝ) + (ay : ℝ) * (sq.tyn : ℝ)) + max 0 u + max 0 v := by
    simp only [projMaxZ, u, v]; push_cast; rfl
  rw [hmin, hmax]
  constructor <;> linarith

private lemma build_square_packing {n : ℕ} {M D SD : ℤ} {side : ℝ}
    (hM : (0 : ℝ) < (M : ℝ)) (hD : (0 : ℝ) < (D : ℝ))
    (hSD : ((M * SD : ℤ) : ℝ) = (M : ℝ) * (D : ℝ) * side)
    (sqs : Fin n → IntSq) (axes : List (ℤ × ℤ))
    (haxes : ∀ ax ay, (ax, ay) ∈ axes → (ax : ℝ) ^ 2 + (ay : ℝ) ^ 2 > 0)
    (hrot : ∀ i : Fin n, isUnitRot M (sqs i) = true)
    (hbox : ∀ i : Fin n, isInBox M D SD (sqs i) = true)
    (hsep : ∀ i j : Fin n, i ≠ j → pairSeparated M D axes (sqs i) (sqs j) = true) :
    Nonempty (Packing n UnitSquare (Square side)) := by
  refine ⟨{
    embeddings := fun i => evalSqEquiv hM D (sqs i) (hrot i)
    disjoint := ?_
    inside := ?_
  }⟩
  · intro i j hij
    rw [Set.disjoint_left]
    intro q hqi hqj
    rcases hqi with ⟨p1, hp1, rfl⟩
    rcases hqj with ⟨p2, hp2, heq⟩
    have hs := hsep i j hij
    rw [pairSeparated, List.any_eq_true] at hs
    rcases hs with ⟨⟨ax, ay⟩, hmem, hsep_ax⟩
    have hnz := haxes ax ay hmem
    have hb1 := proj_bounds_real hM hD (sqs i) (hrot i) ax ay hnz hp1
    have hb2 := proj_bounds_real hM hD (sqs j) (hrot j) ax ay hnz hp2
    change evalSq M D (sqs j) p2 = evalSq M D (sqs i) p1 at heq
    rw [heq] at hb2
    rcases of_decide_eq_true hsep_ax with hle | hle
    · have hleR : (projMaxZ M D (sqs i) ax ay : ℝ) ≤ (projMinZ M D (sqs j) ax ay : ℝ) := by
        exact_mod_cast hle
      linarith
    · have hleR : (projMaxZ M D (sqs j) ax ay : ℝ) ≤ (projMinZ M D (sqs i) ax ay : ℝ) := by
        exact_mod_cast hle
      linarith
  · intro i q hq
    rcases hq with ⟨p, hp, rfl⟩
    have hb := of_decide_eq_true (hbox i)
    have hx := proj_bounds_real hM hD (sqs i) (hrot i) 1 0 (by norm_num) hp
    have hy := proj_bounds_real hM hD (sqs i) (hrot i) 0 1 (by norm_num) hp
    simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, zero_add] at hx hy
    have hMD : (0 : ℝ) < (M : ℝ) * (D : ℝ) := mul_pos hM hD
    have h1 : (0 : ℝ) ≤ (projMinZ M D (sqs i) 1 0 : ℝ) := by exact_mod_cast hb.1
    have h2 : (projMaxZ M D (sqs i) 1 0 : ℝ) ≤ ((M * SD : ℤ) : ℝ) := by exact_mod_cast hb.2.1
    have h3 : (0 : ℝ) ≤ (projMinZ M D (sqs i) 0 1 : ℝ) := by exact_mod_cast hb.2.2.1
    have h4 : (projMaxZ M D (sqs i) 0 1 : ℝ) ≤ ((M * SD : ℤ) : ℝ) := by exact_mod_cast hb.2.2.2
    change 0 < evalSq M D (sqs i) p 0 ∧ evalSq M D (sqs i) p 0 < side ∧
      0 < evalSq M D (sqs i) p 1 ∧ evalSq M D (sqs i) p 1 < side
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

/-! ## Theorem 1: `eleven_square_packing_in_square_bound` (Walter Trump 1979 witness) -/

private def M11 : ℤ := 9293881
private def D11 : ℤ := 1837844633097581889896396035930910000000
private def SD11 : ℤ := 7125478021468505184007078728571156266440

private def squares11 : Fin 11 → IntSq
  | 0 => ⟨9293881, 0, 0, 0⟩
  | 1 => ⟨9293881, 0, 5287633388370923294110682692640246266440, 0⟩
  | 2 => ⟨9293881, 0, 3735525694002201460572424474818534520107, 5287633388370923294110682692640246266440⟩
  | 3 => ⟨9293881, 0, 0, 5287633388370923294110682692640246266440⟩
  | 4 => ⟨9293881, 0, 1837844633097581889896396035930910000000, 5287633388370923294110682692640246266440⟩
  | 5 => ⟨9293881, 0, 0, 3449788755273341404214286656709336266440⟩
  | 6 => ⟨7100520, 5996569, 2229052670790810026736981417265468964800, 1374616327744717568615458000885592816000⟩
  | 7 => ⟨7100520, 5996569, 3492311604897883918653141707906778964800, 2727208783479259631155499251125382816000⟩
  | 8 => ⟨7100520, 5996569, 3449787158965575543842975735410633684800, 0⟩
  | 9 => ⟨7100520, 5996569, 4713046093072649435759136026051943684800, 1352592455734542062540041250239790000000⟩
  | 10 => ⟨7100520, 5996569, 5721365727131829024623592111833956266440, 3007057798911232202873348406481418468800⟩

private def axes11 : List (ℤ × ℤ) :=
  [(1, 0), (0, 1), (7100520, 5996569), (-5996569, 7100520)]

private theorem rot11_ok : ∀ i : Fin 11, isUnitRot M11 (squares11 i) = true := by decide
private theorem box11_ok : ∀ i : Fin 11, isInBox M11 D11 SD11 (squares11 i) = true := by decide
private theorem sep11_ok :
    ∀ i j : Fin 11, i ≠ j → pairSeparated M11 D11 axes11 (squares11 i) (squares11 j) = true := by
  decide

/-- Eleven unit squares can be packed into a square of side length `< 3.877084`. -/
theorem eleven_square_packing_in_square_bound :
    Nonempty (Packing 11 UnitSquare (Square 3.877084)) := by
  refine build_square_packing (by norm_num [M11]) (by norm_num [D11])
    (by norm_num [M11, D11, SD11]) squares11 axes11 ?_ rot11_ok box11_ok sep11_ok
  intro ax ay hmem
  simp only [axes11, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num

/-! ## Theorem 2: `seventeen_square_packing_in_square_bound` (Bidwell 1998 two-angle witness) -/

-- Exact product of two primitive Pythagorean hypotenuses: 530729 * 11468321 = 6086570536009
-- Triple 1: 407721^2 + (-339760)^2 = 530729^2
-- Triple 2: 9204129^2 + 6841520^2 = 11468321^2
private def M17 : ℤ := 6086570536009
private def D17 : ℤ := 100000000
private def SD17 : ℤ := 467560000

private def squares17 (i : Fin 17) : IntSq :=
  match i.val with
  | 0  => ⟨6086570536009, 0, 1290, 367558710⟩
  | 1  => ⟨6086570536009, 0, 100002490, 367558710⟩
  | 2  => ⟨6086570536009, 0, 1290, 267557510⟩
  | 3  => ⟨6086570536009, 0, 1290, 1290⟩
  | 4  => ⟨6086570536009, 0, 367558710, 367558710⟩
  | 5  => ⟨6086570536009, 0, 267557510, 367558710⟩
  | 6  => ⟨6086570536009, 0, 367558710, 267557510⟩
  | 7  => ⟨6086570536009, 0, 367558710, 1290⟩
  | 8  => ⟨4675875306441, -3896476742960, 1536, 190733241⟩
  | 9  => ⟨4675875306441, -3896476742960, 73186548, 122348293⟩
  | 10 => ⟨4675875306441, -3896476742960, 85256060, 249860579⟩
  | 11 => ⟨4675875306441, -3896476742960, 158441072, 181475630⟩
  | 12 => ⟨4675875306441, -3896476742960, 159111875, 318486635⟩
  | 13 => ⟨4675875306441, -3896476742960, 232296887, 250101686⟩
  | 14 => ⟨6086570536009, 0, 184735989, 1290⟩
  | 15 => ⟨4884898180041, 3630993068080, 314211367, 60349477⟩
  | _  => ⟨6086570536009, 0, 367558710, 156210161⟩

private def axes17 : List (ℤ × ℤ) :=
  [(1, 0), (0, 1), (407721, -339760), (339760, 407721), (9204129, 6841520), (-6841520, 9204129)]

private theorem rot17_ok : ∀ i : Fin 17, isUnitRot M17 (squares17 i) = true := by decide
private theorem box17_ok : ∀ i : Fin 17, isInBox M17 D17 SD17 (squares17 i) = true := by decide
private theorem sep17_ok :
    ∀ i j : Fin 17, i ≠ j → pairSeparated M17 D17 axes17 (squares17 i) (squares17 j) = true := by
  decide

/-- Seventeen unit squares can be packed into a square of side length `< 4.6756`. -/
theorem seventeen_square_packing_in_square_bound :
    Nonempty (Packing 17 UnitSquare (Square 4.6756)) := by
  refine build_square_packing (by norm_num [M17]) (by norm_num [D17])
    (by norm_num [M17, D17, SD17]) squares17 axes17 ?_ rot17_ok box17_ok sep17_ok
  intro ax ay hmem
  simp only [axes17, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num

/-! ## Theorem 3: `twenty_one_circle_packing_in_square_bound` -/

private def centers21Int (i : Fin 21) : ℤ × ℤ :=
  match i.val with
  | 0  => (83590, 49861)
  | 1  => (61888, 29930)
  | 2  => (27279, 30003)
  | 3  => (27325, 70080)
  | 4  => (63587, 10000)
  | 5  => (10000, 60082)
  | 6  => (10000, 83590)
  | 7  => (83590, 10000)
  | 8  => (46197, 62574)
  | 9  => (10000, 19926)
  | 10 => (10000, 40079)
  | 11 => (44604, 40000)
  | 12 => (83590, 83590)
  | 13 => (27367, 10000)
  | 14 => (27325, 50077)
  | 15 => (42076, 83590)
  | 16 => (81891, 29930)
  | 17 => (62078, 83590)
  | 18 => (45477, 18494)
  | 19 => (61966, 49933)
  | _  => (72834, 66725)

private theorem centers21Int_box :
    ∀ i : Fin 21,
      10000 ≤ (centers21Int i).1 ∧ (centers21Int i).1 ≤ 83590 ∧
      10000 ≤ (centers21Int i).2 ∧ (centers21Int i).2 ≤ 83590 := by
  decide

private theorem centers21Int_sep :
    ∀ i j : Fin 21, i ≠ j →
      400000000 ≤ ((centers21Int i).1 - (centers21Int j).1) ^ 2 +
                  ((centers21Int i).2 - (centers21Int j).2) ^ 2 := by
  decide

private noncomputable def center21 (i : Fin 21) : ℝ² :=
  WithLp.toLp 2 ![((centers21Int i).1 : ℝ) / 10000, ((centers21Int i).2 : ℝ) / 10000]

private theorem center21_apply_zero (i : Fin 21) :
    center21 i 0 = ((centers21Int i).1 : ℝ) / 10000 := rfl

private theorem center21_apply_one (i : Fin 21) :
    center21 i 1 = ((centers21Int i).2 : ℝ) / 10000 := rfl

/-- Twenty-one unit circles can be packed into a square of side length `< 9.359`. -/
theorem twenty_one_circle_packing_in_square_bound :
    Nonempty (Packing 21 UnitCircle (Square 9.359)) := by
  refine ⟨⟨fun i => IsometryEquiv.vaddConst (center21 i), ?_, ?_⟩⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro q ⟨u, hu, rfl⟩ ⟨v, hv, hEq⟩
    have hu' : u 0 ^ 2 + u 1 ^ 2 < 1 := by simpa [UnitCircle, Circle] using hu
    have hv' : v 0 ^ 2 + v 1 ^ 2 < 1 := by simpa [UnitCircle, Circle] using hv
    have h0 : v 0 + center21 j 0 = u 0 + center21 i 0 := by
      have := congrArg (fun p : ℝ² => p 0) hEq
      simpa [IsometryEquiv.vaddConst_apply, vadd_eq_add] using this
    have h1 : v 1 + center21 j 1 = u 1 + center21 i 1 := by
      have := congrArg (fun p : ℝ² => p 1) hEq
      simpa [IsometryEquiv.vaddConst_apply, vadd_eq_add] using this
    have hsepInt :
        (400000000 : ℝ) ≤
          (((centers21Int i).1 - (centers21Int j).1 : ℤ) : ℝ) ^ 2 +
          (((centers21Int i).2 - (centers21Int j).2 : ℤ) : ℝ) ^ 2 := by
      exact_mod_cast centers21Int_sep i j hij
    have hsep :
        4 ≤ (center21 i 0 - center21 j 0) ^ 2 + (center21 i 1 - center21 j 1) ^ 2 := by
      rw [center21_apply_zero, center21_apply_zero, center21_apply_one, center21_apply_one]
      push_cast at hsepInt
      nlinarith
    have hdiff0 : center21 i 0 - center21 j 0 = v 0 - u 0 := by linarith
    have hdiff1 : center21 i 1 - center21 j 1 = v 1 - u 1 := by linarith
    rw [hdiff0, hdiff1] at hsep
    nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1)]
  · intro i q hq
    rcases hq with ⟨u, hu, rfl⟩
    have hu' : u 0 ^ 2 + u 1 ^ 2 < 1 := by simpa [UnitCircle, Circle] using hu
    have hbox := centers21Int_box i
    have hxlo : (10000 : ℝ) ≤ ((centers21Int i).1 : ℝ) := by exact_mod_cast hbox.1
    have hxhi : ((centers21Int i).1 : ℝ) ≤ 83590 := by exact_mod_cast hbox.2.1
    have hylo : (10000 : ℝ) ≤ ((centers21Int i).2 : ℝ) := by exact_mod_cast hbox.2.2.1
    have hyhi : ((centers21Int i).2 : ℝ) ≤ 83590 := by exact_mod_cast hbox.2.2.2
    have h0 : (IsometryEquiv.vaddConst (center21 i) u) 0 = u 0 + ((centers21Int i).1 : ℝ) / 10000 := by
      simp [IsometryEquiv.vaddConst_apply, vadd_eq_add, center21_apply_zero]
    have h1 : (IsometryEquiv.vaddConst (center21 i) u) 1 = u 1 + ((centers21Int i).2 : ℝ) / 10000 := by
      simp [IsometryEquiv.vaddConst_apply, vadd_eq_add, center21_apply_one]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h0]; nlinarith [sq_nonneg (u 0 + 1), sq_nonneg (u 1)]
    · rw [h0]; nlinarith [sq_nonneg (u 0 - 1), sq_nonneg (u 1)]
    · rw [h1]; nlinarith [sq_nonneg (u 1 + 1), sq_nonneg (u 0)]
    · rw [h1]; nlinarith [sq_nonneg (u 1 - 1), sq_nonneg (u 0)]

/-! ## Theorem 4: `fifteen_circle_packing_in_circle_bound` (Pirl 1969 exact biquadratic witness) -/

/-- Element `a + b * sqrt 5 + c * beta + d * (sqrt 5 * beta)` where
`beta = 5 * sqrt (1 + 2 / sqrt 5)` (`beta ^ 2 = 25 + 10 * sqrt 5`). -/
private structure Q5Beta where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

private def q5bAdd (x y : Q5Beta) : Q5Beta :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩

private def q5bSub (x y : Q5Beta) : Q5Beta :=
  ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩

private def q5bMul (x y : Q5Beta) : Q5Beta :=
  ⟨x.a * y.a + 5 * x.b * y.b + 25 * x.c * y.c + 50 * (x.c * y.d + x.d * y.c) + 125 * x.d * y.d,
   x.a * y.b + x.b * y.a + 10 * x.c * y.c + 25 * (x.c * y.d + x.d * y.c) + 50 * x.d * y.d,
   x.a * y.c + x.c * y.a + 5 * (x.b * y.d + x.d * y.b),
   x.a * y.d + x.d * y.a + x.b * y.c + x.c * y.b⟩

private def q5bSq (x : Q5Beta) : Q5Beta := q5bMul x x

private noncomputable def s5 : ℝ := Real.sqrt 5
private noncomputable def beta5 : ℝ := 5 * Real.sqrt (1 + 2 / s5)

private noncomputable def q5bEval (z : Q5Beta) : ℝ :=
  (z.a : ℝ) + (z.b : ℝ) * s5 + (z.c : ℝ) * beta5 + (z.d : ℝ) * (s5 * beta5)

private lemma s5_mul_self : s5 * s5 = 5 := by
  unfold s5
  exact Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 5)

private lemma s5_pos : 0 < s5 := by
  unfold s5; positivity

private lemma beta5_mul_self : beta5 * beta5 = 25 + 10 * s5 := by
  have hpos : 0 ≤ 1 + 2 / s5 := by positivity [s5_pos]
  have hsq : Real.sqrt (1 + 2 / s5) * Real.sqrt (1 + 2 / s5) = 1 + 2 / s5 :=
    Real.mul_self_sqrt hpos
  have hs5ne : s5 ≠ 0 := ne_of_gt s5_pos
  unfold beta5
  calc
    (5 * Real.sqrt (1 + 2 / s5)) * (5 * Real.sqrt (1 + 2 / s5))
        = 25 * (Real.sqrt (1 + 2 / s5) * Real.sqrt (1 + 2 / s5)) := by ring
    _ = 25 * (1 + 2 / s5) := by rw [hsq]
    _ = 25 + 50 / s5 := by ring
    _ = 25 + 10 * s5 := by
      field_simp [hs5ne]
      linear_combination -10 * s5_mul_self

private lemma q5bEval_add (x y : Q5Beta) : q5bEval (q5bAdd x y) = q5bEval x + q5bEval y := by
  simp only [q5bEval, q5bAdd, Int.cast_add]; ring

private lemma q5bEval_sub (x y : Q5Beta) : q5bEval (q5bSub x y) = q5bEval x - q5bEval y := by
  simp only [q5bEval, q5bSub, Int.cast_sub]; ring

private lemma q5bEval_mul (x y : Q5Beta) : q5bEval (q5bMul x y) = q5bEval x * q5bEval y := by
  simp only [q5bEval, q5bMul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  linear_combination
    (-((x.b : ℝ) * (y.b : ℝ) +
       10 * ((x.c : ℝ) * (y.d : ℝ) + (x.d : ℝ) * (y.c : ℝ)) +
       ((x.b : ℝ) * (y.d : ℝ) + (x.d : ℝ) * (y.b : ℝ)) * beta5 +
       (x.d : ℝ) * (y.d : ℝ) * (beta5 * beta5))) * s5_mul_self +
    (-((x.c : ℝ) * (y.c : ℝ) +
       ((x.c : ℝ) * (y.d : ℝ) + (x.d : ℝ) * (y.c : ℝ)) * s5 +
       5 * (x.d : ℝ) * (y.d : ℝ))) * beta5_mul_self

private lemma q5bEval_sq (x : Q5Beta) : q5bEval (q5bSq x) = (q5bEval x) ^ 2 := by
  rw [q5bSq, q5bEval_mul, sq]

private lemma s5_bounds_10000 : (22360 : ℝ) / 10000 < s5 ∧ s5 < (22361 : ℝ) / 10000 := by
  have h0 : 0 ≤ s5 := le_of_lt s5_pos
  have hsq : s5 * s5 = 5 := s5_mul_self
  constructor <;> nlinarith

private lemma beta5_pos : 0 < beta5 := by
  unfold beta5
  have : 0 < 1 + 2 / s5 := by positivity [s5_pos]
  positivity

private lemma beta5_bounds_1000 : (6881 : ℝ) / 1000 < beta5 ∧ beta5 < (6882 : ℝ) / 1000 := by
  have hs := s5_bounds_10000
  have hb0 : 0 ≤ beta5 := le_of_lt beta5_pos
  have hbsq : beta5 * beta5 = 25 + 10 * s5 := beta5_mul_self
  constructor <;> nlinarith

private lemma s5_beta5_bounds_1000 :
    (15388 : ℝ) / 1000 < s5 * beta5 ∧ s5 * beta5 < (15389 : ℝ) / 1000 := by
  have hs := s5_bounds_10000
  have hsb0 : 0 ≤ s5 * beta5 := mul_nonneg (le_of_lt s5_pos) (le_of_lt beta5_pos)
  have hsbsq : (s5 * beta5) * (s5 * beta5) = 125 + 50 * s5 := by
    calc
      (s5 * beta5) * (s5 * beta5) = (s5 * s5) * (beta5 * beta5) := by ring
      _ = 5 * (25 + 10 * s5) := by rw [s5_mul_self, beta5_mul_self]
      _ = 125 + 50 * s5 := by ring
  constructor <;> nlinarith

private def q5bLower1000 (z : Q5Beta) : ℤ :=
  1000 * z.a
  + (if 0 ≤ z.b then 2236 * z.b else 2237 * z.b)
  + (if 0 ≤ z.c then 6881 * z.c else 6882 * z.c)
  + (if 0 ≤ z.d then 15388 * z.d else 15389 * z.d)

private lemma q5bLower1000_le_mul_eval (z : Q5Beta) :
    (q5bLower1000 z : ℝ) ≤ 1000 * q5bEval z := by
  have hs := s5_bounds_10000
  have hb := beta5_bounds_1000
  have hsb := s5_beta5_bounds_1000
  have hterm_b : ((if 0 ≤ z.b then 2236 * z.b else 2237 * z.b : ℤ) : ℝ) ≤
      1000 * ((z.b : ℝ) * s5) := by
    split_ifs with h
    · have hz : (0 : ℝ) ≤ (z.b : ℝ) := by exact_mod_cast h
      push_cast; nlinarith
    · have hz : (z.b : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge h
      push_cast; nlinarith
  have hterm_c : ((if 0 ≤ z.c then 6881 * z.c else 6882 * z.c : ℤ) : ℝ) ≤
      1000 * ((z.c : ℝ) * beta5) := by
    split_ifs with h
    · have hz : (0 : ℝ) ≤ (z.c : ℝ) := by exact_mod_cast h
      push_cast; nlinarith
    · have hz : (z.c : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge h
      push_cast; nlinarith
  have hterm_d : ((if 0 ≤ z.d then 15388 * z.d else 15389 * z.d : ℤ) : ℝ) ≤
      1000 * ((z.d : ℝ) * (s5 * beta5)) := by
    split_ifs with h
    · have hz : (0 : ℝ) ≤ (z.d : ℝ) := by exact_mod_cast h
      push_cast; nlinarith
    · have hz : (z.d : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge h
      push_cast; nlinarith
  simp only [q5bLower1000, q5bEval, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
  linarith

/-- Pirl's (1969) D_5-symmetric 15-circle centers scaled by `10` in `Z[sqrt 5, beta]`. -/
private def centers15Z : Fin 15 → Q5Beta × Q5Beta
  | 0  => (⟨0, 0, 2, 0⟩,    ⟨10, 0, 0, 0⟩)
  | 1  => (⟨0, 0, -3, 1⟩,   ⟨5, 5, 0, 0⟩)
  | 2  => (⟨0, 0, 2, -2⟩,   ⟨0, 0, 0, 0⟩)
  | 3  => (⟨0, 0, -3, 1⟩,   ⟨-5, -5, 0, 0⟩)
  | 4  => (⟨0, 0, 2, 0⟩,    ⟨-10, 0, 0, 0⟩)
  | 5  => (⟨20, 0, 2, 0⟩,   ⟨-10, 0, 0, 0⟩)
  | 6  => (⟨20, 0, 2, 0⟩,   ⟨10, 0, 0, 0⟩)
  | 7  => (⟨-5, 5, 2, 0⟩,   ⟨10, 0, 5, -1⟩)
  | 8  => (⟨-5, 5, -3, 1⟩,  ⟨5, 5, 5, -1⟩)
  | 9  => (⟨-5, -5, -3, 1⟩, ⟨5, 5, -5, 3⟩)
  | 10 => (⟨-5, -5, 2, -2⟩, ⟨0, 0, -5, 3⟩)
  | 11 => (⟨-5, -5, 2, -2⟩, ⟨0, 0, 5, -3⟩)
  | 12 => (⟨-5, -5, -3, 1⟩, ⟨-5, -5, 5, -3⟩)
  | 13 => (⟨-5, 5, -3, 1⟩,  ⟨-5, -5, -5, 1⟩)
  | 14 => (⟨-5, 5, 2, 0⟩,   ⟨-10, 0, -5, 1⟩)

-- 100 * R0^2 = 100 * (6 + 2 / sqrt 5 + 4 * sqrt(1 + 2 / sqrt 5)) = 600 + 40 * sqrt 5 + 80 * beta5
private def R0Sq100 : Q5Beta := ⟨600, 40, 80, 0⟩
private def FourD15Sq : Q5Beta := ⟨400, 0, 0, 0⟩

private theorem centers15Z_in_R0 :
    ∀ i : Fin 15,
      0 ≤ q5bLower1000
        (q5bSub R0Sq100 (q5bAdd (q5bSq (centers15Z i).1) (q5bSq (centers15Z i).2))) := by
  decide

private theorem centers15Z_sep :
    ∀ i j : Fin 15, i ≠ j →
      0 ≤ q5bLower1000
        (q5bSub
          (q5bAdd (q5bSq (q5bSub (centers15Z i).1 (centers15Z j).1))
                  (q5bSq (q5bSub (centers15Z i).2 (centers15Z j).2)))
          FourD15Sq) := by
  decide

private noncomputable def center15 (i : Fin 15) : ℝ² :=
  WithLp.toLp 2 ![q5bEval (centers15Z i).1 / 10, q5bEval (centers15Z i).2 / 10]

private theorem center15_apply_zero (i : Fin 15) :
    center15 i 0 = q5bEval (centers15Z i).1 / 10 := rfl

private theorem center15_apply_one (i : Fin 15) :
    center15 i 1 = q5bEval (centers15Z i).2 / 10 := rfl

private lemma open_unit_disk_in_circle {R0 c0 c1 u0 u1 : ℝ}
    (hR0 : 0 < R0) (hc : c0 ^ 2 + c1 ^ 2 ≤ R0 ^ 2) (hu : u0 ^ 2 + u1 ^ 2 < 1) :
    (u0 + c0) ^ 2 + (u1 + c1) ^ 2 < (1 + R0) ^ 2 := by
  have hid : R0 * ((1 + R0) ^ 2 - ((u0 + c0) ^ 2 + (u1 + c1) ^ 2)) =
      (R0 * u0 - c0) ^ 2 + (R0 * u1 - c1) ^ 2 +
      (1 + R0) * (R0 ^ 2 - (c0 ^ 2 + c1 ^ 2)) +
      R0 * (1 + R0) * (1 - (u0 ^ 2 + u1 ^ 2)) := by ring
  have hpos1 : 0 ≤ (R0 * u0 - c0) ^ 2 := sq_nonneg _
  have hpos2 : 0 ≤ (R0 * u1 - c1) ^ 2 := sq_nonneg _
  have hpos3 : 0 ≤ (1 + R0) * (R0 ^ 2 - (c0 ^ 2 + c1 ^ 2)) := by nlinarith
  have hpos4 : 0 < R0 * (1 + R0) * (1 - (u0 ^ 2 + u1 ^ 2)) := by nlinarith
  nlinarith

/-- Fifteen unit circles can be packed into a circle of radius
`1 + sqrt (6 + 2 / sqrt 5 + 4 * sqrt (1 + 2 / sqrt 5))`. -/
theorem fifteen_circle_packing_in_circle_bound :
    Nonempty (Packing 15 UnitCircle
      (Circle (1 + NNReal.sqrt (6 + 2 / NNReal.sqrt 5 +
        4 * NNReal.sqrt (1 + 2 / NNReal.sqrt 5))))) := by
  set r0_nn : ℝ≥0 :=
    NNReal.sqrt (6 + 2 / NNReal.sqrt 5 + 4 * NNReal.sqrt (1 + 2 / NNReal.sqrt 5))
  set R0 : ℝ := (r0_nn : ℝ)
  have hR0_eq : R0 = Real.sqrt (6 + 2 / s5 + 4 * Real.sqrt (1 + 2 / s5)) := by
    simp only [R0, r0_nn, s5, Real.coe_sqrt, NNReal.coe_add, NNReal.coe_div,
      NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_one]
  have hrad_pos : 0 < 6 + 2 / s5 + 4 * Real.sqrt (1 + 2 / s5) := by
    positivity [s5_pos]
  have hR0_pos : 0 < R0 := by
    rw [hR0_eq]; exact Real.sqrt_pos.mpr hrad_pos
  have hR0_sq : 100 * R0 ^ 2 = q5bEval R0Sq100 := by
    have hsq : R0 ^ 2 = 6 + 2 / s5 + 4 * Real.sqrt (1 + 2 / s5) := by
      rw [hR0_eq, Real.sq_sqrt (le_of_lt hrad_pos)]
    have hs5ne : s5 ≠ 0 := ne_of_gt s5_pos
    rw [hsq]
    simp only [R0Sq100, q5bEval, beta5, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero]
    field_simp [hs5ne]
    linear_combination -40 * s5_mul_self
  refine ⟨⟨fun i => IsometryEquiv.vaddConst (center15 i), ?_, ?_⟩⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro q ⟨u, hu, rfl⟩ ⟨v, hv, hEq⟩
    have hu' : u 0 ^ 2 + u 1 ^ 2 < 1 := by simpa [UnitCircle, Circle] using hu
    have hv' : v 0 ^ 2 + v 1 ^ 2 < 1 := by simpa [UnitCircle, Circle] using hv
    have h0 : v 0 + center15 j 0 = u 0 + center15 i 0 := by
      have := congrArg (fun p : ℝ² => p 0) hEq
      simpa [IsometryEquiv.vaddConst_apply, vadd_eq_add] using this
    have h1 : v 1 + center15 j 1 = u 1 + center15 i 1 := by
      have := congrArg (fun p : ℝ² => p 1) hEq
      simpa [IsometryEquiv.vaddConst_apply, vadd_eq_add] using this
    have hlow0 : (0 : ℝ) ≤ (q5bLower1000
        (q5bSub
          (q5bAdd (q5bSq (q5bSub (centers15Z i).1 (centers15Z j).1))
                  (q5bSq (q5bSub (centers15Z i).2 (centers15Z j).2)))
          FourD15Sq) : ℝ) := by
      exact_mod_cast centers15Z_sep i j hij
    have heval_nonneg := le_trans hlow0 (q5bLower1000_le_mul_eval _)
    simp only [q5bEval_sub, q5bEval_add, q5bEval_sq, q5bEval_sub] at heval_nonneg
    have h400 : q5bEval FourD15Sq = 400 := by
      simp [FourD15Sq, q5bEval]
    rw [h400] at heval_nonneg
    have hsep : 4 ≤ (center15 i 0 - center15 j 0) ^ 2 + (center15 i 1 - center15 j 1) ^ 2 := by
      rw [center15_apply_zero, center15_apply_zero, center15_apply_one, center15_apply_one]
      linarith
    have hdiff0 : center15 i 0 - center15 j 0 = v 0 - u 0 := by linarith
    have hdiff1 : center15 i 1 - center15 j 1 = v 1 - u 1 := by linarith
    rw [hdiff0, hdiff1] at hsep
    nlinarith [sq_nonneg (u 0 + v 0), sq_nonneg (u 1 + v 1)]
  · intro i q hq
    rcases hq with ⟨u, hu, rfl⟩
    have hu' : u 0 ^ 2 + u 1 ^ 2 < 1 := by simpa [UnitCircle, Circle] using hu
    have hlow0 : (0 : ℝ) ≤ (q5bLower1000
        (q5bSub R0Sq100 (q5bAdd (q5bSq (centers15Z i).1) (q5bSq (centers15Z i).2))) : ℝ) := by
      exact_mod_cast centers15Z_in_R0 i
    have heval_nonneg := le_trans hlow0 (q5bLower1000_le_mul_eval _)
    simp only [q5bEval_sub, q5bEval_add, q5bEval_sq] at heval_nonneg
    rw [← hR0_sq] at heval_nonneg
    have hc_le : center15 i 0 ^ 2 + center15 i 1 ^ 2 ≤ R0 ^ 2 := by
      rw [center15_apply_zero, center15_apply_one]
      linarith
    have h0 : (IsometryEquiv.vaddConst (center15 i) u) 0 = u 0 + center15 i 0 := by
      simp [IsometryEquiv.vaddConst_apply, vadd_eq_add]
    have h1 : (IsometryEquiv.vaddConst (center15 i) u) 1 = u 1 + center15 i 1 := by
      simp [IsometryEquiv.vaddConst_apply, vadd_eq_add]
    change (IsometryEquiv.vaddConst (center15 i) u) 0 ^ 2 +
        (IsometryEquiv.vaddConst (center15 i) u) 1 ^ 2 <
      (((1 + r0_nn : ℝ≥0) : ℝ)) ^ 2
    rw [h0, h1, NNReal.coe_add, NNReal.coe_one]
    exact open_unit_disk_in_circle hR0_pos hc_le hu'

#print axioms eleven_square_packing_in_square_bound
#print axioms seventeen_square_packing_in_square_bound
#print axioms twenty_one_circle_packing_in_square_bound
#print axioms fifteen_circle_packing_in_circle_bound

end SquarePacking
