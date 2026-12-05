# SPDX-License-Identifier: MIT
"""Verification suite for IS-GUNDEM-02 5 upstream formal-conjectures proofs."""
from __future__ import annotations

import pathlib
import re
import unittest

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
PROOF_DIR = REPO_ROOT / "formal" / "is_gundem_02_upstream_5"

EXPECTED_TARGETS = {
    "Erdos311_delta_ge_inv_lcm.lean": (
        "theorem delta_ge_inv_lcm (N : ℕ) : 1 / (((Icc 1 N).lcm id : ℕ) : ℝ) ≤ delta N",
        "#print axioms Erdos311.delta_ge_inv_lcm",
    ),
    "Erdos358_f_id.lean": (
        "theorem f_id : f id = fun n ↦ #{d ∈ n.divisors | Odd d}",
        "#print axioms Erdos358.f_id",
    ),
    "Erdos929_trivial_upper.lean": (
        "theorem erdos_929.variants.trivial_upper (k : ℕ) : S k ≤ k + 1",
        "#print axioms Erdos929.erdos_929.variants.trivial_upper",
    ),
    "Erdos954_variants_lower.lean": (
        "theorem erdos_954.variants.lower : ∀ x : ℕ, x ≤ solutionCount x",
        "#print axioms Erdos954.erdos_954.variants.lower",
    ),
    "OEIS193279_even_perfect.lean": (
        "theorem a_eq_self_of_perfect_of_even (n : ℕ) (hperf : n.Perfect) (heven : Even n) :",
        "#print axioms OeisA193279.a_eq_self_of_perfect_of_even",
    ),
}


def _strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return chr(10).join(line.split("--")[0] for line in no_block.splitlines())


class TestIsGundem02Upstream5Proofs(unittest.TestCase):
    def test_all_five_upstream_proofs_present_zero_sorry_and_kural3_clean(self) -> None:
        for fname, (sig, ax_cmd) in EXPECTED_TARGETS.items():
            fpath = PROOF_DIR / fname
            self.assertTrue(fpath.is_file(), f"Missing {fname}")
            raw = fpath.read_text(encoding="utf-8")
            self.assertEqual(raw.count(chr(36)), 0, f"chr(36) found in {fname}")
            self.assertIn("public import FormalConjecturesUtil", raw)
            self.assertIn(sig, raw)
            self.assertIn(ax_cmd, raw)
            stripped = _strip_lean_comments(raw)
            self.assertNotIn("sorry", stripped, f"sorry found in {fname}")
            self.assertNotIn("axiom ", stripped, f"custom axiom found in {fname}")


if __name__ == "__main__":
    unittest.main()
