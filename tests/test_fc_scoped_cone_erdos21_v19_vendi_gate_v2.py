"""Regression and adversarial tests for fc_scoped_cone_erdos21_v19_vendi_gate_v2."""
from __future__ import annotations

import ast
import inspect
import pathlib
import sys
import unittest

ROOT = pathlib.Path(__file__).resolve().parents[1]
for p in (ROOT / "src" / "alplab_vendi_ast_synth", ROOT / "src"):
    if p.is_dir() and str(p) not in sys.path:
        sys.path.insert(0, str(p))

import fc_scoped_cone_erdos21_v19_vendi_gate_v2 as mod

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


class TestFcScopedConeVendiGateV2(unittest.TestCase):
    def test_01_type_of_sibling_isolation(self) -> None:
        res = mod.audit_lean_scoped_sorry_cone(SAMPLE, ["SampleMulti.closed_textbook_target"])
        self.assertTrue(res["passed"])
        self.assertTrue(res["pure_symbolic_zero_decide"])
        self.assertIn("SampleMulti.sibling_open_conjecture", res["sibling_open_sorries_isolated"])

    def test_02_catches_transitive_private_sorry(self) -> None:
        res = mod.audit_lean_scoped_sorry_cone(SAMPLE, ["SampleMulti.transitive_poisoned_target"])
        self.assertFalse(res["passed"])
        self.assertIn("SampleMulti.poisoned_helper", res["cone_hazards"])

    def test_03_tracks_explicit_decide(self) -> None:
        res = mod.audit_lean_scoped_sorry_cone(SAMPLE, ["SampleMulti.decide_numeric_target"])
        self.assertTrue(res["passed"])
        self.assertFalse(res["pure_symbolic_zero_decide"])

    def test_04_blocks_attr_same_line_axiom_bypass(self) -> None:
        src = """
namespace Bypass1
@[irreducible] axiom fake_false : False
theorem target_thm : 1 = 2 := False.elim fake_false
end Bypass1
"""
        res = mod.audit_lean_scoped_sorry_cone(src, ["Bypass1.target_thm"])
        self.assertFalse(res["passed"])
        self.assertIn("Bypass1.fake_false", res["cone_hazards"])
        self.assertIn("Bypass1.fake_false", res["global_meta_hazards"])

    def test_05_blocks_instance_sorry_bypass(self) -> None:
        src = """
namespace Bypass2
class Evil (α : Type) where
  boom : False
instance : Evil Nat where
  boom := by sorry
theorem target_thm : False := Evil.boom (α := Nat)
end Bypass2
"""
        res = mod.audit_lean_scoped_sorry_cone(src, ["Bypass2.target_thm"])
        self.assertFalse(res["passed"])
        self.assertTrue(res["global_meta_hazards"])

    def test_06_blocks_macro_sorry_bypass(self) -> None:
        src = """
namespace Bypass3
macro "magic_qed" : tactic => `(tactic| sorry)
theorem target_thm : 1 = 2 := by magic_qed
end Bypass3
"""
        res = mod.audit_lean_scoped_sorry_cone(src, ["Bypass3.target_thm"])
        self.assertFalse(res["passed"])
        self.assertTrue(res["global_meta_hazards"])

    def test_07_pure_ast_gate_strict_int_and_parity(self) -> None:
        fn = mod.fc_scoped_cone_vendi_gate_bps_v2
        self.assertEqual(fn.__code__.co_names, ())
        tree = ast.parse(inspect.getsource(fn))
        forbidden_nodes = (ast.Call, ast.Attribute, ast.For, ast.While, ast.Try, ast.Import, ast.ImportFrom)
        for node in ast.walk(tree):
            self.assertNotIsInstance(node, forbidden_nodes)
        self.assertEqual(fn(True, 1, 1, 5923, 1, 0), 0)
        self.assertEqual(fn(1, 1, True, 5923, 1, 0), 0)
        self.assertEqual(fn(1.0, 1, 1, 5923, 1, 0), 0)
        self.assertEqual(fn(1, 1, 1, 5923.0, 1, 0), 0)
        self.assertEqual(fn(1, 1, 1, 5923, 1, 1), 0)
        self.assertEqual(fn(1, 1, 1, 5923, 1, 0), 47692)
        self.assertEqual(fn(5, 10, 5, 6000, 1, 0), 66000)

    def test_08_chr36_and_syntax_hygiene(self) -> None:
        mod_src = pathlib.Path(mod.__file__).read_text(encoding="utf-8")
        self.assertNotIn(chr(36), mod_src)
        self.assertNotIn("\x08", mod_src)
        ast.parse(mod_src)


if __name__ == "__main__":
    unittest.main()
