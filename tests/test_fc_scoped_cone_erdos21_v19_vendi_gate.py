"""Unit tests for fc_scoped_cone_erdos21_v19_vendi_gate and unified 6-theorem Lean module."""
from __future__ import annotations
import pathlib, sys, unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
for p in (ROOT / "src" / "alplab_vendi_ast_synth", ROOT / "src"):
    if p.is_dir() and str(p) not in sys.path:
        sys.path.insert(0, str(p))

import fc_scoped_cone_erdos21_v19_vendi_gate as mod

SAMPLE = """
/- Nested /- comment with fake sorry and native_decide -/ -/
namespace SampleMulti
private lemma clean_helper (n : Nat) : n + 0 = n := by rfl
theorem sibling_open_conjecture (n : Nat) : n = n + 1 := by sorry
theorem closed_textbook_target (h : False) : type_of% sibling_open_conjecture := by
  intro n; have _ := clean_helper n; exact False.elim h
private lemma poisoned_helper : 2 = 3 := by sorry
theorem transitive_poisoned_target : 2 = 3 := by exact poisoned_helper
theorem decide_numeric_target : 2 + 2 = 4 := by decide
end SampleMulti
"""

class TestFcScopedConeVendiGate(unittest.TestCase):
    def test_trt4736d30b_and_type_of_isolation(self) -> None:
        res = mod.audit_lean_scoped_sorry_cone(SAMPLE, ["SampleMulti.closed_textbook_target"])
        self.assertTrue(res["passed"])
        self.assertTrue(res["pure_symbolic_zero_decide"])
        self.assertIn("SampleMulti.sibling_open_conjecture", res["sibling_open_sorries_isolated"])

    def test_catches_transitive_private_sorry(self) -> None:
        res = mod.audit_lean_scoped_sorry_cone(SAMPLE, ["SampleMulti.transitive_poisoned_target"])
        self.assertFalse(res["passed"])
        self.assertIn("SampleMulti.poisoned_helper", res["cone_hazards"])

    def test_tracks_explicit_decide(self) -> None:
        res = mod.audit_lean_scoped_sorry_cone(SAMPLE, ["SampleMulti.decide_numeric_target"])
        self.assertTrue(res["passed"])
        self.assertFalse(res["pure_symbolic_zero_decide"])

    def test_real_six_theorem_lean_cone_and_centered_schur_vendi(self) -> None:
        lean_path = ROOT / "formal" / "FcFiveTextbookClosuresAndErdos21DegLeTwo.lean"
        lean_src = lean_path.read_text(encoding="utf-8")
        cone = mod.audit_lean_scoped_sorry_cone(lean_src, [
            "Mahler32.mahler_conjecture.variants.consequence",
            "MaximalPrimeGap.infinite_maximalPrimeGapIndex",
            "Mersenne.sq_dvd_mersenne_iff_isWieferichPrime",
            "EswarathasanLevineConjecture.harmonicNumDivisibleSet_two_empty",
            "OeisA193279.a_eq_self_of_perfect_of_even",
            "Erdos21.erdosLovasz_deg_le_two_at_most_one_per_edge",
        ])
        self.assertTrue(cone["passed"])
        self.assertTrue(cone["pure_symbolic_zero_decide"])
        parts = {}
        for ns in ("Mahler32", "MaximalPrimeGap", "Mersenne", "EswarathasanLevineConjecture", "OeisA193279", "Erdos21"):
            s = lean_src.index(f"namespace {ns}")
            e = lean_src.index(f"end {ns}") + len(f"end {ns}")
            parts[ns] = lean_src[s:e]
        vendi = mod.compute_centered_schur_vendi(parts)
        self.assertLess(vendi["uncentered_vs1"], 3.0)
        self.assertGreaterEqual(vendi["centered_schur_vs1"], 3.0)
        self.assertGreaterEqual(vendi["centered_schur_vs2"], 3.0)
        self.assertTrue(vendi["vendi_target_3_passed"])

    def test_pure_ast_gate_and_chr36_hygiene(self) -> None:
        self.assertEqual(mod.fc_scoped_cone_vendi_gate_bps.__code__.co_names, ())
        self.assertEqual(mod.fc_scoped_cone_vendi_gate_bps(1, 5, 1, 5923, 1), 55692)
        for p in (pathlib.Path(mod.__file__), ROOT / "formal" / "FcFiveTextbookClosuresAndErdos21DegLeTwo.lean"):
            self.assertNotIn(chr(36), p.read_text(encoding="utf-8"))

if __name__ == "__main__":
    unittest.main()
