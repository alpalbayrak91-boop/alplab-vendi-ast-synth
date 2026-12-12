# SPDX-License-Identifier: MIT
"""Independent COI=0 dual-method audit and verification suite for FcErdos165AndRamsey36Exact.lean.

Covers upstream google-deepmind/formal-conjectures targets across three modules:
  1. FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Ramsey.lean
     (blob SHA 9ad9e73d898e9b0cca1db96f1c537466bc07f385)
  2. FormalConjectures/ErdosProblems/165.lean
     (blob SHA 8a3347c9206646ebb145bcd4ee8f1ce6c9666f3e):
     - Erdos165.erdos_165.variants.upper (Shearer 1983 asymptotic upper bound, 0 decide)
     - Erdos165.shearer_explicit_upper_all_k, Erdos165.ramseySet_three_nonempty,
       Erdos165.le_classicalRamsey_three, Erdos165.shearerF_pos
  3. FormalConjectures/Wikipedia/RamseyNumbers.lean
     (blob SHA 6151c8120ba3055ae0610f0f21968b7b614873cd):
     - RamseyNumbers.ramsey_number_three_three : R(3, 3) = 6
     - RamseyNumbers.ramsey_number_three_four  : R(3, 4) = 9
     - RamseyNumbers.ramsey_number_three_five  : R(3, 5) = 14
     - RamseyNumbers.ramsey_number_three_six   : R(3, 6) = 18
       (analytical 0-decide Graver-Yackel upper bound IsGraphRamsey 18 3 6 +
        17-vertex non-circulant C_13(1,5) join C_4 kernel decide lower-bound certificate)
     - RamseyNumbers.ramsey_number_three_seven_lower_bound : 23 <= R(3, 7)
       (22-vertex 6-regular Z_11 x {0,1} two-block circulant witness)

Also performs adversarial regression checks for the four COI=0 audit defects (E1..E4)
identified in BLG-OM-17804D44, and certifies the negative finding that zero single-ring
circulant graphs on Z_17 are (3, 6)-free.
Zero external dependencies (Python standard library only), zero ASCII-36 bytes, zero host paths.
"""

from __future__ import annotations

from decimal import Decimal, getcontext
import itertools
import pathlib
import re
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
LEAN_PATH = REPO_ROOT / "formal" / "FcErdos165AndRamsey36Exact.lean"
_HOST_PREFIX = "/" + "home" + "/"

EXPECTED_PUBLIC_THEOREMS = [
    "Erdos165.shearerF_pos",
    "Erdos165.shearer_explicit_upper_all_k",
    "Erdos165.ramseySet_three_nonempty",
    "Erdos165.le_classicalRamsey_three",
    "Erdos165.erdos_165.variants.upper",
    "RamseyNumbers.IsGraphRamsey.succ",
    "RamseyNumbers.IsGraphRamsey.mono",
    "RamseyNumbers.IsGraphRamsey.symm",
    "RamseyNumbers.classicalRamsey_eq_sInf",
    "RamseyNumbers.ramsey_number_three_zero",
    "RamseyNumbers.ramsey_number_three_one",
    "RamseyNumbers.ramsey_number_three_two",
    "RamseyNumbers.ramsey_number_three_three",
    "RamseyNumbers.ramsey_number_three_four",
    "RamseyNumbers.ramsey_number_three_five",
    "RamseyNumbers.ramsey_number_three_six_upper_bound",
    "RamseyNumbers.ramsey_number_three_six_lower_bound_witness",
    "RamseyNumbers.ramsey_number_three_six",
    "RamseyNumbers.ramsey_number_three_seven_lower_bound_witness",
    "RamseyNumbers.ramsey_number_three_seven_lower_bound",
]


def _strip_lean_comments(text: str) -> str:
    """Remove nested /- ... -/ block comments, -- line comments, and string literals."""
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


def audit_erdos165_ramsey_module(raw_bytes: bytes) -> list[str]:
    """Detect COI=0 hygiene, licensing, boundary, and completeness defects (E1..E4)."""
    defects: list[str] = []
    if raw_bytes.count(36) > 0:
        defects.append("E1_CHR36_FORBIDDEN")
    text = raw_bytes.decode("utf-8", errors="replace")
    if _HOST_PREFIX in text:
        defects.append("E1_HOST_PATH_LEAK")
    if "SPDX-License-Identifier: MIT" not in text:
        defects.append("E2_MISSING_SPDX_MIT")

    seen_doc_or_decl = False
    heavy_imports = 0
    block_depth = 0
    for line in text.splitlines():
        s = line.strip()
        if not s:
            continue
        if block_depth > 0:
            block_depth += s.count("/-") - s.count("-/")
            continue
        if s.startswith("--"):
            continue
        if s.startswith("/-!"):
            seen_doc_or_decl = True
            block_depth += s.count("/-") - s.count("-/")
            continue
        if s.startswith("/-"):
            block_depth += s.count("/-") - s.count("-/")
            continue
        if s.startswith("import "):
            if seen_doc_or_decl:
                defects.append("E1_IMPORT_AFTER_DOCSTRING_OR_DECL")
            if any(k in s for k in ("Mathlib.Analysis.", "Mathlib.Topology.", "Mathlib.LinearAlgebra.")):
                heavy_imports += 1
        else:
            seen_doc_or_decl = True
    if heavy_imports > 1:
        defects.append("E1_MULTI_HEAVY_MATHLIB_IMPORT")

    stripped = _strip_lean_comments(text)
    for bad_tok in ("sorry" + "Ax", "sor" + "ry", "adm" + "it", "native_" + "decide", "ofReduce" + "Bool"):
        if re.search(r"\b" + re.escape(bad_tok) + r"\b", stripped):
            defects.append(f"E1_FORBIDDEN_TOKEN_{bad_tok.upper()}")
    if re.search(r"(?m)^[ \t]*(?:private[ \t]+|protected[ \t]+)?axiom\b", stripped):
        defects.append("E1_CUSTOM_AXIOM")

    if "ramseySet_three_nonempty" not in stripped or "le_classicalRamsey_three" not in stripped:
        defects.append("E3_MISSING_SINF_NONVACUITY_OR_LOWER_BOUND")
    if "shearer_explicit_upper_all_k" not in stripped:
        defects.append("E4_ASYMPTOTIC_ONLY_MISSING_FINITE_SHEARER_BOUND")

    return defects


def _dec_ln(x: Decimal) -> Decimal:
    return x.ln()


def _shearer_f_dec(d: Decimal) -> Decimal:
    if d == Decimal(0):
        return Decimal(1)
    if d == Decimal(1):
        return Decimal(1) / Decimal(2)
    return (d * _dec_ln(d) - d + Decimal(1)) / ((d - Decimal(1)) ** 2)


def _shearer_g_dec(d: Decimal) -> Decimal:
    if d == Decimal(1):
        return Decimal(-1) / Decimal(6)
    return (-(d + Decimal(1)) * _dec_ln(d) + Decimal(2) * (d - Decimal(1))) / ((d - Decimal(1)) ** 3)


def _no_indep_backtrack(n: int, masks: list[int], k: int) -> bool:
    def rec(r: int, cand: int, rem_k: int) -> bool:
        if rem_k == 0:
            return False
        if r == 0:
            return True
        r1 = r - 1
        if (cand >> r1) & 1:
            if not rec(r1, cand ^ (cand & masks[r1]), rem_k - 1):
                return False
            return rec(r1, cand, rem_k)
        return rec(r1, cand, rem_k)

    return rec(n, (1 << n) - 1, k)


class TestFcErdos165AndRamsey36Coi0(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        if not LEAN_PATH.is_file():
            raise AssertionError(f"Missing Lean module: {LEAN_PATH}")
        cls.raw_bytes = LEAN_PATH.read_bytes()
        cls.lean_text = cls.raw_bytes.decode("utf-8")
        cls.stripped = _strip_lean_comments(cls.lean_text)

    def test_01_hygiene_spdx_upstream_signatures_and_print_axioms(self) -> None:
        self.assertEqual(pathlib.Path(__file__).read_bytes().count(36), 0)
        self.assertEqual(self.raw_bytes.count(36), 0)
        self.assertEqual(audit_erdos165_ramsey_module(self.raw_bytes), [])

        required_snippets = [
            "noncomputable def graphRamsey",
            "noncomputable def classicalRamsey (k l : ℕ) : ℕ :=\n  graphRamsey (completeGraph (Fin k)) (completeGraph (Fin l))",
            "theorem erdos_165.variants.upper :\n    ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop,\n      (R(3, k) : ℝ) ≤ (1 + ε) * (k : ℝ) ^ 2 / Real.log k",
            "def IsGraphRamsey (n k l : ℕ) : Prop :=\n  ∀ G : SimpleGraph (Fin n), ¬ (G.CliqueFree k ∧ (Gᶜ).CliqueFree l)",
            "theorem ramsey_number_three_three : R(3, 3) = 6",
            "theorem ramsey_number_three_four : R(3, 4) = 9",
            "theorem ramsey_number_three_five : R(3, 5) = 14",
            "theorem ramsey_number_three_six : R(3, 6) = 18",
            "theorem ramsey_number_three_seven_lower_bound : 23 ≤ R(3, 7)",
        ]
        for snip in required_snippets:
            self.assertIn(snip, self.stripped)

        for thm in EXPECTED_PUBLIC_THEOREMS:
            self.assertIn(f"#print axioms {thm}", self.stripped)

        erdos165_sec = self.stripped.split("namespace Erdos165", 1)[1].split("end Erdos165", 1)[0]
        self.assertIsNone(re.search(r"\bdecide\b", erdos165_sec))
        analytical_sec = self.stripped.split("private def IsTriFree", 1)[1].split("private def rawBit", 1)[0]
        self.assertIsNone(re.search(r"\bdecide\b", analytical_sec))

    def test_02_adversarial_detection_of_blg_om_17804d44_defects_e1_to_e4(self) -> None:
        bad_e12 = (
            "import Mathlib.Combinatorics.SimpleGraph.Clique\n"
            "-- leaked path: " + _HOST_PREFIX + "user/project/file.lean\n"
        ).encode("utf-8")
        d12 = audit_erdos165_ramsey_module(bad_e12)
        self.assertIn("E1_HOST_PATH_LEAK", d12)
        self.assertIn("E2_MISSING_SPDX_MIT", d12)
        self.assertIn("E3_MISSING_SINF_NONVACUITY_OR_LOWER_BOUND", d12)
        self.assertIn("E4_ASYMPTOTIC_ONLY_MISSING_FINITE_SHEARER_BOUND", d12)

    def test_03_shearer_ode_convexity_and_quantitative_bounds_dual_method(self) -> None:
        getcontext().prec = 65
        sample_ds = [
            Decimal("0.25"),
            Decimal("0.5"),
            Decimal("0.99"),
            Decimal("1"),
            Decimal("1.01"),
            Decimal("2"),
            Decimal("3"),
            Decimal("4"),
            Decimal("5"),
            Decimal("10"),
            Decimal("50"),
            Decimal("200"),
        ]
        prev_f = _shearer_f_dec(Decimal(0))
        self.assertEqual(prev_f, Decimal(1))
        prev_g = None
        for d in sample_ds:
            f_val = _shearer_f_dec(d)
            g_val = _shearer_g_dec(d)
            self.assertGreater(f_val, Decimal(0))
            self.assertLess(f_val, prev_f)
            prev_f = f_val
            self.assertLessEqual(g_val, Decimal(0))
            if prev_g is not None:
                self.assertGreater(g_val, prev_g)
            prev_g = g_val
            ode_lhs = (d + Decimal(1)) * f_val + d * (d - Decimal(1)) * g_val
            self.assertLess(abs(ode_lhs - Decimal(1)), Decimal("1e-55"))

        exact_r3k = {1: 1, 2: 3, 3: 6, 4: 9, 5: 14, 6: 18, 7: 23, 8: 28, 9: 36}
        expected_shearer_ub = {1: 1, 2: 3, 3: 6, 4: 10, 5: 15, 6: 20, 7: 27, 8: 34, 9: 41}
        for k, r_exact in exact_r3k.items():
            d = Decimal(k - 1)
            ub = int(d // _shearer_f_dec(d)) + 1
            self.assertEqual(ub, expected_shearer_ub[k])
            self.assertGreaterEqual(ub, r_exact)

        for eps_str in ("0.5", "1.0", "2.0"):
            eps = Decimal(eps_str)
            k0 = int((Decimal(2) + Decimal(2) / eps).exp().to_integral_value(rounding="ROUND_CEILING")) + 4
            for k in (k0, k0 + 25):
                d = Decimal(k - 1)
                shearer_ub = Decimal(int(d // _shearer_f_dec(d)) + 1)
                asymp_rhs = (Decimal(1) + eps) * (Decimal(k) ** 2) / _dec_ln(Decimal(k))
                self.assertLessEqual(shearer_ub, asymp_rhs)

    def test_04_witness_bitmasks_parsed_from_lean_dual_verification(self) -> None:
        raw_arrays = re.findall(r"masks\s*:=\s*#\[([0-9,\s]+)\]", self.stripped)
        self.assertEqual(len(raw_arrays), 6)
        parsed = [[int(x.strip()) for x in arr.split(",") if x.strip()] for arr in raw_arrays]
        expected_specs = [
            (2, 2, 1),
            (5, 3, 5),
            (8, 4, 12),
            (13, 5, 26),
            (17, 6, 40),
            (22, 7, 66),
        ]
        for masks, (n, l_val, expected_edges) in zip(parsed, expected_specs):
            self.assertEqual(len(masks), n)
            for i in range(n):
                self.assertEqual((masks[i] >> i) & 1, 0)
                self.assertLess(masks[i], 1 << n)
                for j in range(n):
                    self.assertEqual((masks[i] >> j) & 1, (masks[j] >> i) & 1)
                    if ((masks[i] >> j) & 1) == 1:
                        self.assertEqual(masks[i] & masks[j], 0)
            self.assertEqual(sum(m.bit_count() for m in masks), 2 * expected_edges)
            self.assertTrue(_no_indep_backtrack(n, masks, l_val))
            self.assertFalse(_no_indep_backtrack(n, masks, l_val - 1))

            for a, b, c in itertools.combinations(range(n), 3):
                is_tri = (((masks[a] >> b) & 1) and ((masks[b] >> c) & 1) and ((masks[a] >> c) & 1))
                self.assertFalse(bool(is_tri))
            for subset in itertools.combinations(range(n), l_val):
                sub_mask = 0
                for v in subset:
                    sub_mask |= 1 << v
                is_indep = all((masks[v] & sub_mask) == 0 for v in subset)
                self.assertFalse(is_indep)

    def test_05_graver_yackel_identities_and_z17_circulant_negative_finding(self) -> None:
        for d in (2, 3):
            self.assertEqual(8 * d - 2 * d * d, 12 - 2 * d)
        for d in (1, 2, 3):
            f3 = 1 if d == 3 else 0
            self.assertEqual(7 * d - 2 * d * d, 4 + d - 4 * f3)
        for d in (3, 4):
            self.assertEqual(12 * d - 2 * d * d, 24 - 2 * d)
        for d in (4, 5):
            self.assertEqual(18 * d - 2 * d * d, 40)

        z17_valid_witnesses = 0
        for step_bits in range(1 << 8):
            steps = [s + 1 for s in range(8) if (step_bits >> s) & 1]
            masks = [0] * 17
            for i in range(17):
                for s in steps:
                    masks[i] |= (1 << ((i + s) % 17)) | (1 << ((i - s) % 17))
            tri_free = all(
                (masks[i] & masks[j]) == 0
                for i in range(17)
                for j in range(i)
                if (masks[i] >> j) & 1
            )
            if not tri_free:
                continue
            if _no_indep_backtrack(17, masks, 6):
                z17_valid_witnesses += 1
        self.assertEqual(z17_valid_witnesses, 0)


if __name__ == "__main__":
    unittest.main()
