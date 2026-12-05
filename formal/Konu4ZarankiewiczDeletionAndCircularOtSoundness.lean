-- SPDX-License-Identifier: MIT
/-!
# KONU-4 Formal Soundness: Zarankiewicz Deletion Bounds, Z_12 Circular Metric, and 1D Midpoint Split

Pure-Init Lean 4 module (`0` external imports, no `sorry`, no `decide`, no `native_decide`).
Covers the deductive arithmetic skeletons of all three tasks in `GOREV-K4-SAAT19-TAKIP-20261207`:
1. `Borsuk.borsuk_conjecture.one` 1D midpoint interval cover diameter-halving inequality over `Int`.
2. Zarankiewicz `K_{3,3}`-free column-deletion pigeonhole upper bounds (`z(15,20;3,3) <= 146`,
   `z(16,20;3,3) <= 154`) from Afrasyab (2026, arXiv:2608.08154).
3. `Z_12` chromatic circle metric axioms (`self`, `symm`, `le_six`, `triangle`) and 4-voice SATB
   counterpoint transport bound.
-/

namespace Konu4Saat19Soundness

def intAbsDiff (u v : Int) : Int :=
  if u <= v then v - u else u - v

theorem midpoint_left_piece_diam_halved (a b x y : Int)
    (hab : a < b)
    (hxa : a <= x) (hxm : 2 * x <= a + b)
    (hya : a <= y) (hym : 2 * y <= a + b) :
    2 * intAbsDiff x y <= b - a /\ b - a < 2 * (b - a) := by
  unfold intAbsDiff
  split <;> omega

theorem midpoint_right_piece_diam_halved (a b x y : Int)
    (hab : a < b)
    (hxm : a + b <= 2 * x) (hxb : x <= b)
    (hym : a + b <= 2 * y) (hyb : y <= b) :
    2 * intAbsDiff x y <= b - a /\ b - a < 2 * (b - a) := by
  unfold intAbsDiff
  split <;> omega

theorem midpoint_cover_exhaustive (a b x : Int) :
    2 * x <= a + b \/ a + b <= 2 * x := by
  omega

theorem zarankiewicz_15x20_deletion_upper_bound (z15_18 z15_19 z15_20 : Nat)
    (h18 : z15_18 <= 132)
    (hdel19 : 18 * z15_19 <= 19 * z15_18)
    (hdel20 : 19 * z15_20 <= 20 * z15_19) :
    z15_19 <= 139 /\ z15_20 <= 146 := by
  omega

theorem zarankiewicz_16x20_deletion_upper_bound (z16_17 z16_18 z16_19 z16_20 : Nat)
    (h17 : z16_17 <= 133)
    (hdel18 : 17 * z16_18 <= 18 * z16_17)
    (hdel19 : 18 * z16_19 <= 19 * z16_18)
    (hdel20 : 19 * z16_20 <= 20 * z16_19) :
    z16_18 <= 140 /\ z16_19 <= 147 /\ z16_20 <= 154 := by
  omega

def z12Dist (a b : Nat) : Nat :=
  if (a - b) + (b - a) <= 12 - ((a - b) + (b - a))
  then (a - b) + (b - a)
  else 12 - ((a - b) + (b - a))

theorem z12Dist_self (a : Nat) (_ha : a < 12) : z12Dist a a = 0 := by
  unfold z12Dist
  split <;> omega

theorem z12Dist_symm (a b : Nat) (_ha : a < 12) (_hb : b < 12) :
    z12Dist a b = z12Dist b a := by
  unfold z12Dist
  split <;> split <;> omega

theorem z12Dist_le_six (a b : Nat) (_ha : a < 12) (_hb : b < 12) :
    z12Dist a b <= 6 := by
  unfold z12Dist
  split <;> omega

theorem z12Dist_triangle (a b c : Nat) (ha : a < 12) (hb : b < 12) (hc : c < 12) :
    z12Dist a c <= z12Dist a b + z12Dist b c := by
  unfold z12Dist
  split <;> split <;> split <;> omega

def satbCost4 (x0 x1 x2 x3 y0 y1 y2 y3 : Nat) : Nat :=
  z12Dist x0 y0 + z12Dist x1 y1 + z12Dist x2 y2 + z12Dist x3 y3

theorem satbCost4_le_twentyfour (x0 x1 x2 x3 y0 y1 y2 y3 : Nat)
    (hx0 : x0 < 12) (hx1 : x1 < 12) (hx2 : x2 < 12) (hx3 : x3 < 12)
    (hy0 : y0 < 12) (hy1 : y1 < 12) (hy2 : y2 < 12) (hy3 : y3 < 12) :
    satbCost4 x0 x1 x2 x3 y0 y1 y2 y3 <= 24 := by
  have h0 := z12Dist_le_six x0 y0 hx0 hy0
  have h1 := z12Dist_le_six x1 y1 hx1 hy1
  have h2 := z12Dist_le_six x2 y2 hx2 hy2
  have h3 := z12Dist_le_six x3 y3 hx3 hy3
  unfold satbCost4
  omega

#print axioms midpoint_left_piece_diam_halved
#print axioms midpoint_right_piece_diam_halved
#print axioms midpoint_cover_exhaustive
#print axioms zarankiewicz_15x20_deletion_upper_bound
#print axioms zarankiewicz_16x20_deletion_upper_bound
#print axioms z12Dist_self
#print axioms z12Dist_symm
#print axioms z12Dist_le_six
#print axioms z12Dist_triangle
#print axioms satbCost4_le_twentyfour

end Konu4Saat19Soundness
