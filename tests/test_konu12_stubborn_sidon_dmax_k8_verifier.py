# SPDX-License-Identifier: MIT
"""Unit tests for konu12_stubborn_sidon_dmax_k8_verifier."""

from __future__ import annotations

import importlib.util
import pathlib
import sys
import unittest


def _load_verifier_module():
    repo_root = pathlib.Path(__file__).resolve().parents[1]
    mod_path = repo_root / "tools" / "konu12_stubborn_sidon_dmax_k8_verifier.py"
    spec = importlib.util.spec_from_file_location(
        "konu12_stubborn_sidon_dmax_k8_verifier", mod_path
    )
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    return module


class TestKonu12StubbornSidonDmaxK8Verifier(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.mod = _load_verifier_module()

    def test_01_dual_engine_exact_agreement_k2_to_5(self) -> None:
        for k, d_cap in ((2, 4), (3, 7), (4, 15), (5, 25)):
            eng_a = self.mod.enumerate_stubborn_reflection_engine(k)
            eng_b = self.mod.enumerate_stubborn_naive_dfs(k, d_cap)
            self.assertEqual(eng_a, eng_b)

    def test_02_exact_k6_census_and_hole_healing(self) -> None:
        by_d = self.mod.enumerate_stubborn_reflection_engine(6)
        self.assertEqual(min(by_d.keys()), 17)
        self.assertEqual(max(by_d.keys()), 35)
        self.assertEqual(list(by_d.keys()), list(range(17, 36)))
        self.assertEqual(sum(len(v) for v in by_d.values()), 1378)
        self.assertEqual(by_d[35][0], (0, 1, 3, 21, 30, 35))

    def test_03_zeolite_a008210_refuted_by_k7_and_k8_witnesses(self) -> None:
        w7 = [0, 1, 8, 23, 50, 56, 59]
        w8_93 = [0, 1, 19, 28, 81, 88, 91, 93]
        w8_95 = [0, 1, 8, 35, 74, 86, 92, 95]
        self.assertEqual(self.mod.minimal_modular_sidon_modulus(w7), 119)
        self.assertEqual(self.mod.minimal_modular_sidon_modulus(w8_93), 187)
        self.assertEqual(self.mod.minimal_modular_sidon_modulus(w8_95), 191)
        self.assertTrue(self.mod.is_maximally_stubborn_fast(w7))
        self.assertTrue(self.mod.is_maximally_stubborn_fast(w8_93))
        self.assertTrue(self.mod.is_maximally_stubborn_fast(w8_95))
        w8_refl = [95 - x for x in reversed(w8_95)]
        self.assertNotEqual(w8_refl, w8_95)
        self.assertEqual(self.mod.minimal_modular_sidon_modulus(w8_refl), 191)

    def test_04_universal_zero_to_five_sumset_obstruction_small_check(self) -> None:
        for r in range(1, 7):
            for sub in __import__("itertools").combinations(range(6), r):
                if self.mod.is_sidon_set(sub):
                    ps = {a + b for a in sub for b in sub}
                    self.assertFalse({0, 1, 2, 3, 4, 5}.issubset(ps))

    def test_05_trt_91f1e2a4_burning_b3_offset_5_2(self) -> None:
        counts = self.mod.tree_burning_b3_small_counts()
        self.assertEqual([counts[n] for n in range(1, 8)], [0, 0, 0, 0, 1, 4, 9])

    def test_06_opsec_zero_chr36(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parents[1]
        for rel in (
            "formal/Konu12StubbornSidonReflectionAndAnchorLaw.lean",
            "tools/konu12_stubborn_sidon_dmax_k8_verifier.py",
            "tests/test_konu12_stubborn_sidon_dmax_k8_verifier.py",
        ):
            target = repo_root / rel
            if target.exists():
                self.assertEqual(target.read_bytes().count(36), 0, rel)


if __name__ == "__main__":
    unittest.main()
