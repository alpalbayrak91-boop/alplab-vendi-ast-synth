# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit tests for interval_transversal_dm_s16_verifier (COI=0 audit of BLG-39A1E4A9 / OEIS-41517-CB191B-2)."""

from __future__ import annotations

import pathlib
import unittest

from alplab_vendi_ast_synth.interval_transversal_dm_s16_verifier import (
    VERIFIED_S_1_TO_16,
    audit_dm_vs_subinterval_equivalence,
    compute_sn_bottom_up_row_python,
    compute_sn_diff_invariant_python,
    expected_bottom_up_final_states,
    format_oeis_bfile_s1_to_s16,
    self_hygiene_report,
)


class TestIntervalTransversalDmS16(unittest.TestCase):
    def test_exhaustive_dm_equivalence_and_primal_counterexample(self) -> None:
        res = audit_dm_vs_subinterval_equivalence(5)
        self.assertTrue(res["zero_dm_dual_mismatches"])
        dm_seq = [r["dm_irreducible"] for r in res["rows"]]
        dual_seq = [r["dual_subinterval"] for r in res["rows"]]
        self.assertEqual(dm_seq, [1, 0, 1, 9, 117])
        self.assertEqual(dual_seq, [1, 0, 1, 9, 117])
        primal_fp = [r["primal_false_positives"] for r in res["rows"]]
        self.assertEqual(primal_fp, [0, 0, 0, 4, 95])
        self.assertEqual(res["minimal_primal_counterexample_n4"], [(1, 2), (1, 4), (2, 4), (3, 3)])

    def test_triple_engine_parity_up_to_n11(self) -> None:
        eng2 = compute_sn_diff_invariant_python(11)
        eng3, fstates = compute_sn_bottom_up_row_python(10)
        self.assertEqual(eng2, list(VERIFIED_S_1_TO_16[:11]))
        self.assertEqual(eng3, list(VERIFIED_S_1_TO_16[:10]))
        for idx, cnt in enumerate(fstates, start=2):
            self.assertEqual(cnt, expected_bottom_up_final_states(idx))
        try:
            from alplab_vendi_ast_synth.interval_transversal_matroid_vendi import (
                compute_irreducible_bases,
            )
        except ModuleNotFoundError:
            compute_irreducible_bases = None
        if compute_irreducible_bases is not None:
            orig = [compute_irreducible_bases(n) for n in range(1, 10)]
            self.assertEqual(orig, list(VERIFIED_S_1_TO_16[:9]))

    def test_bfile_and_hygiene(self) -> None:
        btxt = format_oeis_bfile_s1_to_s16()
        self.assertIn("13 64339687416513", btxt)
        self.assertIn("16 8869999981119615369", btxt)
        mod_path = (
            pathlib.Path(__file__).resolve().parents[1]
            / "src"
            / "alplab_vendi_ast_synth"
            / "interval_transversal_dm_s16_verifier.py"
        )
        rep1 = self_hygiene_report(mod_path.read_text(encoding="utf-8"))
        rep2 = self_hygiene_report(pathlib.Path(__file__).resolve().read_text(encoding="utf-8"))
        self.assertEqual(rep1["ascii36"], 0)
        self.assertEqual(rep1["ast_assert"], 0)
        self.assertEqual(rep2["ascii36"], 0)
        self.assertEqual(rep2["ast_assert"], 0)


if __name__ == "__main__":
    unittest.main()
