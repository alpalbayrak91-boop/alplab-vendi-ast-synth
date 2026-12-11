# SPDX-License-Identifier: MIT
"""Independent COI=0 dual-method audit and verification suite for FcSquarePackingFourBounds.lean.

Covers all four unclaimed upper-bound theorems in upstream
google-deepmind/formal-conjectures (FormalConjectures/Wikipedia/SquarePacking.lean,
blob SHA 70b8955b8a82d1d0e0651873e58dc75f2a93c5d6):
  1. SquarePacking.eleven_square_packing_in_square_bound (side 3.877084)
  2. SquarePacking.seventeen_square_packing_in_square_bound (side 4.6756)
  3. SquarePacking.twenty_one_circle_packing_in_square_bound (side 9.359)
  4. SquarePacking.fifteen_circle_packing_in_circle_bound (Pirl 1969 exact biquadratic radius)

Also performs static upstream-compatibility and regression checks for the four
compiler/signature/hygiene defects (D1..D4) identified during COI=0 audit of BLG-OM-56C0664E.
Zero external dependencies (Python standard library only), zero ASCII-36 bytes, zero host paths.
"""

from __future__ import annotations

from decimal import Decimal, getcontext
from fractions import Fraction
import pathlib
import re
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
LEAN_PATH = REPO_ROOT / "formal" / "FcSquarePackingFourBounds.lean"
_HOST_PREFIX = "/" + "home" + "/"


def _strip_lean_comments(text: str) -> str:
    """Remove nested /- ... -/ block comments and -- line comments from Lean 4 source."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if depth == 0:
            if in_str:
                if ch == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                out.append(" ")
                i += 1
                continue
            if ch == '"':
                in_str = True
                out.append(" ")
                i += 1
                continue
            if ch == "/" and nxt == "-":
                depth = 1
                i += 2
                continue
            if ch == "-" and nxt == "-":
                while i < n and text[i] != "\n":
                    i += 1
                continue
            out.append(ch)
            i += 1
        else:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
    return "".join(out)


def audit_upstream_squarepacking_lean(raw_bytes: bytes) -> list[str]:
    """Return list of defect codes (D1..D4) detected in a candidate SquarePacking Lean module."""
    defects: list[str] = []
    if raw_bytes.count(36) > 0:
        defects.append("D4_CHR36_FORBIDDEN")
    text = raw_bytes.decode("utf-8", errors="replace")
    if _HOST_PREFIX in text:
        defects.append("D4_HOST_PATH_LEAK")

    # Defect D1: `import` must precede any `/-! ... -/` module docstring or declaration.
    seen_non_import = False
    lines = text.splitlines()
    block_depth = 0
    for line in lines:
        s = line.strip()
        if not s:
            continue
        if block_depth > 0:
            block_depth += s.count("/-") - s.count("-/")
            continue
        if s.startswith("--"):
            continue
        if s.startswith("/-!"):
            seen_non_import = True
            block_depth += s.count("/-") - s.count("-/")
            continue
        if s.startswith("/-"):
            block_depth += s.count("/-") - s.count("-/")
            continue
        if s.startswith("import "):
            if seen_non_import:
                defects.append("D1_IMPORT_AFTER_DOCSTRING_OR_DECL")
                break
        else:
            seen_non_import = True

    stripped = _strip_lean_comments(text)

    # Defect D2: upstream `Packing` must use `embeddings : Fin n -> (R^2 equiv_i R^2)` and `inside`.
    if 'scoped[EuclideanGeometry] notation "ℝ²" => EuclideanSpace ℝ (Fin 2)' not in text:
        defects.append("D3_MISSING_EUCLIDEAN_R2_NOTATION")
    if "embeddings : Fin n → (ℝ² ≃ᵢ ℝ²)" not in stripped:
        defects.append("D2_WRONG_PACKING_EMBEDDINGS_SIGNATURE")
    if "inside : ∀ i : Fin n, embeddings i '' s ⊆ S" not in stripped:
        defects.append("D2_WRONG_PACKING_INSIDE_FIELD")
    if "{p : ℝ² | 0 < p 0 ∧ p 0 < side ∧ 0 < p 1 ∧ p 1 < side}" not in stripped:
        defects.append("D3_WRONG_SQUARE_PREDICATE")

    for bad_tok in ("sorry" + "Ax", "sor" + "ry", "adm" + "it", "native_" + "decide", "ofReduce" + "Bool"):
        if re.search(r"\b" + re.escape(bad_tok) + r"\b", stripped):
            defects.append(f"D4_FORBIDDEN_TOKEN_{bad_tok.upper()}")
    if re.search(r"(?m)^[ \t]*(?:private[ \t]+|protected[ \t]+)?axiom\b", stripped):
        defects.append("D4_CUSTOM_AXIOM")

    return defects


def _parse_int_squares(section_text: str, count: int) -> list[tuple[int, int, int, int]]:
    pattern = re.compile(
        r"\|\s*(?:\d+|_)\s*=>\s*⟨(-?\d+),\s*(-?\d+),\s*(-?\d+),\s*(-?\d+)⟩"
    )
    matches = pattern.findall(section_text)
    if len(matches) != count:
        raise AssertionError(f"Expected {count} IntSq rows, got {len(matches)}")
    return [(int(a), int(b), int(c), int(d)) for a, b, c, d in matches]


def _square_corners(sq: tuple[int, int, int, int], m_val: int, d_val: int) -> list[tuple[Fraction, Fraction]]:
    cn, sn, txn, tyn = sq
    c = Fraction(cn, m_val)
    s = Fraction(sn, m_val)
    tx = Fraction(txn, d_val)
    ty = Fraction(tyn, d_val)
    # Ordered counterclockwise around unit square: (0,0), (1,0), (1,1), (0,1)
    return [
        (tx, ty),
        (tx + c, ty + s),
        (tx + c - s, ty + s + c),
        (tx - s, ty + c),
    ]


def _cross2d(o: tuple[Fraction, Fraction], a: tuple[Fraction, Fraction], b: tuple[Fraction, Fraction]) -> Fraction:
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def _point_strictly_inside_ccw_quad(
    pt: tuple[Fraction, Fraction], quad: list[tuple[Fraction, Fraction]]
) -> bool:
    return all(_cross2d(quad[k], quad[(k + 1) % 4], pt) > 0 for k in range(4))


def _open_segments_properly_cross(
    a1: tuple[Fraction, Fraction],
    a2: tuple[Fraction, Fraction],
    b1: tuple[Fraction, Fraction],
    b2: tuple[Fraction, Fraction],
) -> bool:
    c1 = _cross2d(a1, a2, b1)
    c2 = _cross2d(a1, a2, b2)
    c3 = _cross2d(b1, b2, a1)
    c4 = _cross2d(b1, b2, a2)
    return (c1 * c2 < 0) and (c3 * c4 < 0)


def _open_squares_disjoint_polygon_method(
    q1: list[tuple[Fraction, Fraction]], q2: list[tuple[Fraction, Fraction]]
) -> bool:
    """Method B (independent of SAT): two open unit squares are disjoint iff:
    1. Their centers do not coincide;
    2. No vertex of q1 lies strictly inside q2 and vice versa;
    3. No open edge of q1 properly crosses an open edge of q2;
    4. Midpoint of q1 is not strictly inside q2 and vice versa.
    """
    mid1 = ((q1[0][0] + q1[2][0]) / 2, (q1[0][1] + q1[2][1]) / 2)
    mid2 = ((q2[0][0] + q2[2][0]) / 2, (q2[0][1] + q2[2][1]) / 2)
    if mid1 == mid2:
        return False
    if _point_strictly_inside_ccw_quad(mid1, q2) or _point_strictly_inside_ccw_quad(mid2, q1):
        return False
    for v in q1:
        if _point_strictly_inside_ccw_quad(v, q2):
            return False
    for v in q2:
        if _point_strictly_inside_ccw_quad(v, q1):
            return False
    for i in range(4):
        a1, a2 = q1[i], q1[(i + 1) % 4]
        for j in range(4):
            b1, b2 = q2[j], q2[(j + 1) % 4]
            if _open_segments_properly_cross(a1, a2, b1, b2):
                return False
    return True


def _q5b_add(x: tuple[int, int, int, int], y: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def _q5b_sub(x: tuple[int, int, int, int], y: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def _q5b_mul(x: tuple[int, int, int, int], y: tuple[int, int, int, int]) -> tuple[int, int, int, int]:
    ax, bx, cx, dx = x
    ay, by, cy, dy = y
    return (
        ax * ay + 5 * bx * by + 25 * cx * cy + 50 * (cx * dy + dx * cy) + 125 * dx * dy,
        ax * by + bx * ay + 10 * cx * cy + 25 * (cx * dy + dx * cy) + 50 * dx * dy,
        ax * cy + cx * ay + 5 * (bx * dy + dx * by),
        ax * dy + dx * ay + bx * cy + cx * by,
    )


def _q5b_lower1000(z: tuple[int, int, int, int]) -> int:
    a, b, c, d = z
    return (
        1000 * a
        + (2236 * b if b >= 0 else 2237 * b)
        + (6881 * c if c >= 0 else 6882 * c)
        + (15388 * d if d >= 0 else 15389 * d)
    )


class TestFcSquarePackingFourBoundsCoi0(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        if not LEAN_PATH.is_file():
            raise AssertionError(f"Missing Lean module: {LEAN_PATH}")
        cls.raw_bytes = LEAN_PATH.read_bytes()
        cls.lean_text = cls.raw_bytes.decode("utf-8")

    def test_01_hygiene_and_upstream_signature_gate(self) -> None:
        self.assertEqual(pathlib.Path(__file__).read_bytes().count(36), 0)
        self.assertEqual(self.raw_bytes.count(36), 0)
        defects = audit_upstream_squarepacking_lean(self.raw_bytes)
        self.assertEqual(defects, [])

        stripped = _strip_lean_comments(self.lean_text)
        expected_theorems = [
            "theorem eleven_square_packing_in_square_bound :\n    Nonempty (Packing 11 UnitSquare (Square 3.877084))",
            "theorem seventeen_square_packing_in_square_bound :\n    Nonempty (Packing 17 UnitSquare (Square 4.6756))",
            "theorem twenty_one_circle_packing_in_square_bound :\n    Nonempty (Packing 21 UnitCircle (Square 9.359))",
            "theorem fifteen_circle_packing_in_circle_bound :\n    Nonempty (Packing 15 UnitCircle\n      (Circle (1 + NNReal.sqrt (6 + 2 / NNReal.sqrt 5 +\n        4 * NNReal.sqrt (1 + 2 / NNReal.sqrt 5)))))",
        ]
        for sig in expected_theorems:
            self.assertIn(sig, stripped)

    def test_02_adversarial_detection_of_blg_om_56c0664e_defects_d1_to_d4(self) -> None:
        # Defect D1: module docstring before `import` (exact failure mode of BLG-OM-56C0664E line 11)
        d1_sample = (
            "/-!\nHeader before import\n-/\nimport Mathlib.Analysis.InnerProductSpace.PiL2\n"
        ).encode("utf-8")
        self.assertIn("D1_IMPORT_AFTER_DOCSTRING_OR_DECL", audit_upstream_squarepacking_lean(d1_sample))

        # Defect D2 & D3: one-way `f : Fin n -> E2 -> E2` + `Set.Ioo` instead of `IsometryEquiv` + `R^2`
        d2_sample = (
            "import Mathlib.Analysis.InnerProductSpace.PiL2\n"
            "structure Packing (n : ℕ) (s S : Set E2) where\n"
            "  f : Fin n → E2 → E2\n"
            "  subset : ∀ i, f i '' s ⊆ S\n"
        ).encode("utf-8")
        d2_defects = audit_upstream_squarepacking_lean(d2_sample)
        self.assertIn("D2_WRONG_PACKING_EMBEDDINGS_SIGNATURE", d2_defects)
        self.assertIn("D2_WRONG_PACKING_INSIDE_FIELD", d2_defects)
        self.assertIn("D3_MISSING_EUCLIDEAN_R2_NOTATION", d2_defects)

        # Defect D4: host path leak
        d4_sample = (
            "import Mathlib.Analysis.InnerProductSpace.PiL2\n-- path: " + _HOST_PREFIX + "user/file.lean\n"
        ).encode("utf-8")
        self.assertIn("D4_HOST_PATH_LEAK", audit_upstream_squarepacking_lean(d4_sample))

    def test_03_eleven_squares_dual_method_exact_rational(self) -> None:
        sec = self.lean_text.split("## Theorem 1:", 1)[1].split("## Theorem 2:", 1)[0]
        squares11 = _parse_int_squares(sec, 11)
        m11 = 9293881
        d11 = 1837844633097581889896396035930910000000
        side11 = Fraction(3877084, 1000000)
        axes11 = [(1, 0), (0, 1), (7100520, 5996569), (-5996569, 7100520)]

        quads: list[list[tuple[Fraction, Fraction]]] = []
        for cn, sn, txn, tyn in squares11:
            self.assertEqual(cn * cn + sn * sn, m11 * m11)
            q = _square_corners((cn, sn, txn, tyn), m11, d11)
            for x, y in q:
                self.assertGreaterEqual(x, Fraction(0))
                self.assertLessEqual(x, side11)
                self.assertGreaterEqual(y, Fraction(0))
                self.assertLessEqual(y, side11)
            quads.append(q)

        for i in range(11):
            for j in range(i + 1, 11):
                # Method A: 4-axis SAT
                sat_ok = False
                for ax, ay in axes11:
                    p1 = [ax * x + ay * y for x, y in quads[i]]
                    p2 = [ax * x + ay * y for x, y in quads[j]]
                    if max(p1) <= min(p2) or max(p2) <= min(p1):
                        sat_ok = True
                        break
                self.assertTrue(sat_ok, f"11-square SAT failed on pair {(i, j)}")
                # Method B: Exact CCW polygon non-crossing & non-containment
                self.assertTrue(
                    _open_squares_disjoint_polygon_method(quads[i], quads[j]),
                    f"11-square polygon disjointness failed on pair {(i, j)}",
                )

    def test_04_seventeen_squares_dual_method_exact_rational(self) -> None:
        sec = self.lean_text.split("## Theorem 2:", 1)[1].split("## Theorem 3:", 1)[0]
        squares17 = _parse_int_squares(sec, 17)
        m17 = 6086570536009
        self.assertEqual(m17, 530729 * 11468321)
        self.assertEqual(407721 ** 2 + (-339760) ** 2, 530729 ** 2)
        self.assertEqual(9204129 ** 2 + 6841520 ** 2, 11468321 ** 2)
        d17 = 100000000
        side17 = Fraction(46756, 10000)
        axes17 = [
            (1, 0),
            (0, 1),
            (407721, -339760),
            (339760, 407721),
            (9204129, 6841520),
            (-6841520, 9204129),
        ]

        quads: list[list[tuple[Fraction, Fraction]]] = []
        min_wall_margin = side17
        for cn, sn, txn, tyn in squares17:
            self.assertEqual(cn * cn + sn * sn, m17 * m17)
            q = _square_corners((cn, sn, txn, tyn), m17, d17)
            for x, y in q:
                self.assertGreater(x, Fraction(0))
                self.assertLess(x, side17)
                self.assertGreater(y, Fraction(0))
                self.assertLess(y, side17)
                min_wall_margin = min(min_wall_margin, x, side17 - x, y, side17 - y)
            quads.append(q)
        self.assertGreaterEqual(min_wall_margin, Fraction(129, 10000000))

        for i in range(17):
            for j in range(i + 1, 17):
                # Method A: 6-axis SAT with strict positive gap on every pair
                max_axis_gap = Fraction(-1)
                for ax, ay in axes17:
                    p1 = [ax * x + ay * y for x, y in quads[i]]
                    p2 = [ax * x + ay * y for x, y in quads[j]]
                    gap = max(min(p2) - max(p1), min(p1) - max(p2))
                    if gap > max_axis_gap:
                        max_axis_gap = gap
                self.assertGreater(max_axis_gap, Fraction(0), f"17-square SAT failed on {(i, j)}")
                # Method B: Exact CCW polygon non-crossing & non-containment
                self.assertTrue(
                    _open_squares_disjoint_polygon_method(quads[i], quads[j]),
                    f"17-square polygon disjointness failed on {(i, j)}",
                )

    def test_05_twenty_one_circles_exact_rational(self) -> None:
        sec = self.lean_text.split("## Theorem 3:", 1)[1].split("## Theorem 4:", 1)[0]
        rows = re.findall(r"\|\s*(?:\d+|_)\s*=>\s*\((-?\d+),\s*(-?\d+)\)", sec)
        self.assertEqual(len(rows), 21)
        centers = [(Fraction(int(x), 10000), Fraction(int(y), 10000)) for x, y in rows]
        hi = Fraction(8359, 1000)
        for cx, cy in centers:
            self.assertGreaterEqual(cx, Fraction(1))
            self.assertLessEqual(cx, hi)
            self.assertGreaterEqual(cy, Fraction(1))
            self.assertLessEqual(cy, hi)
        for i in range(21):
            for j in range(i + 1, 21):
                dx = centers[i][0] - centers[j][0]
                dy = centers[i][1] - centers[j][1]
                self.assertGreaterEqual(dx * dx + dy * dy, Fraction(4))

    def test_06_fifteen_circles_biquadratic_ring_and_80digit_decimal(self) -> None:
        sec = self.lean_text.split("## Theorem 4:", 1)[1]
        rows = re.findall(
            r"\|\s*\d+\s*=>\s*\(⟨(-?\d+),\s*(-?\d+),\s*(-?\d+),\s*(-?\d+)⟩,"
            r"\s*⟨(-?\d+),\s*(-?\d+),\s*(-?\d+),\s*(-?\d+)⟩\)",
            sec,
        )
        self.assertEqual(len(rows), 15)
        centers_z = [
            ((int(r[0]), int(r[1]), int(r[2]), int(r[3])), (int(r[4]), int(r[5]), int(r[6]), int(r[7])))
            for r in rows
        ]

        # Method A: Exact integer biquadratic ring Z[sqrt 5, beta]
        r0_sq_100 = (600, 40, 80, 0)
        four_d15_sq = (400, 0, 0, 0)
        zero_q = (0, 0, 0, 0)

        boundary_tangent_count = 0
        for cx_z, cy_z in centers_z:
            norm_sq = _q5b_add(_q5b_mul(cx_z, cx_z), _q5b_mul(cy_z, cy_z))
            diff = _q5b_sub(r0_sq_100, norm_sq)
            if diff == zero_q:
                boundary_tangent_count += 1
            else:
                self.assertEqual(diff, (400, 0, 80, 0))
            self.assertGreaterEqual(_q5b_lower1000(diff), 0)
        self.assertEqual(boundary_tangent_count, 10)

        pair_tangent_count = 0
        min_non_tangent_lower = None
        for i in range(15):
            for j in range(i + 1, 15):
                dx = _q5b_sub(centers_z[i][0], centers_z[j][0])
                dy = _q5b_sub(centers_z[i][1], centers_z[j][1])
                dist_sq = _q5b_add(_q5b_mul(dx, dx), _q5b_mul(dy, dy))
                diff = _q5b_sub(dist_sq, four_d15_sq)
                low = _q5b_lower1000(diff)
                self.assertGreaterEqual(low, 0)
                if diff == zero_q:
                    pair_tangent_count += 1
                else:
                    if min_non_tangent_lower is None or low < min_non_tangent_lower:
                        min_non_tangent_lower = low
        self.assertEqual(pair_tangent_count, 20)
        self.assertEqual(min_non_tangent_lower, 152600)

        # Method B: Independent 80-digit arbitrary-precision Decimal evaluation
        getcontext().prec = 80
        s5 = Decimal(5).sqrt()
        beta = Decimal(5) * (Decimal(1) + Decimal(2) / s5).sqrt()
        r0 = (Decimal(6) + Decimal(2) / s5 + Decimal(4) * (Decimal(1) + Decimal(2) / s5).sqrt()).sqrt()
        tol = Decimal("1e-70")

        def eval_dec(z: tuple[int, int, int, int]) -> Decimal:
            return (Decimal(z[0]) + Decimal(z[1]) * s5 + Decimal(z[2]) * beta + Decimal(z[3]) * s5 * beta) / Decimal(10)

        centers_dec = [(eval_dec(cx), eval_dec(cy)) for cx, cy in centers_z]
        for cx, cy in centers_dec:
            self.assertLessEqual(cx * cx + cy * cy, r0 * r0 + tol)
        for i in range(15):
            for j in range(i + 1, 15):
                dx = centers_dec[i][0] - centers_dec[j][0]
                dy = centers_dec[i][1] - centers_dec[j][1]
                self.assertGreaterEqual(dx * dx + dy * dy, Decimal(4) - tol)


if __name__ == "__main__":
    unittest.main()
