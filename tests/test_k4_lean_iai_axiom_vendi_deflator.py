#!/usr/bin/env python3
"""
Unit & property tests for KONU-4 OP-K4-IAI-AXIOM-VENDI-DEFLATOR (EYLEM-818-11301350).
KURAL-3 compliant: zero chr(36) bytes.
"""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parent.parent
TOOLS_DIR = ROOT / "tools"
if str(TOOLS_DIR) not in sys.path:
    sys.path.insert(0, str(TOOLS_DIR))

from k4_lean_iai_axiom_vendi_deflator import (  # noqa: E402
    BASELINE_AG7_STDOUT,
    DEFLATED_AG7_V21_STDOUT,
    TheoremAxiomRecord,
    audit_lean_anti_patterns,
    compute_proof_vendi_metrics,
    jacobi_eigenvalues_symmetric,
    parse_print_axioms_log,
    run_eylem818_showcase_benchmark,
    verify_incumbent_vs_constructive_ag7_parity,
)


class TestK4LeanIaIAxiomVendiDeflator(unittest.TestCase):
    def test_01_baseline_18_and_first_15_sorry_free(self) -> None:
        recs = parse_print_axioms_log(BASELINE_AG7_STDOUT)
        self.assertEqual(len(recs), 18)
        self.assertTrue(all(not r.has_sorry for r in recs[:15]))
        self.assertTrue(all(not r.has_sorry for r in recs))
        self.assertEqual(sum(1 for r in recs if r.is_zero_axiom), 1)
        self.assertEqual(sum(r.scaled_quality_4 for r in recs), 36)

    def test_02_deflated_20_all_zero_axiom(self) -> None:
        recs = parse_print_axioms_log(DEFLATED_AG7_V21_STDOUT)
        self.assertEqual(len(recs), 20)
        self.assertTrue(all(r.is_zero_axiom for r in recs))
        self.assertTrue(all(not r.has_sorry for r in recs))
        self.assertEqual(sum(r.scaled_quality_4 for r in recs), 80)

    def test_03_multiline_print_axioms_parser(self) -> None:
        sample = (
            "'M.t1' depends on axioms: [propext,\n Classical.choice,\n Quot.sound]\n"
            "'M.t2' does not depend on any axioms\n"
        )
        recs = parse_print_axioms_log(sample)
        self.assertEqual(len(recs), 2)
        self.assertEqual(recs[0].axioms, ("propext", "Classical.choice", "Quot.sound"))
        self.assertEqual(recs[0].scaled_quality_4, 1)
        self.assertEqual(recs[1].scaled_quality_4, 4)

    def test_04_sorry_fail_closed_collapses_q_vendi_to_zero(self) -> None:
        recs = [
            TheoremAxiomRecord("M.a", "a", ()),
            TheoremAxiomRecord("M.b", "b", ("sorryAx",)),
        ]
        m = compute_proof_vendi_metrics(recs, {"a": "rfl", "b": "cases cond"})
        self.assertEqual(m["sorry_count"], 1)
        self.assertFalse(m["all_sorry_free"])
        self.assertEqual(m["mean_quality"], 0.0)
        self.assertEqual(m["q_vendi_score"], 0.0)

    def test_05_jacobi_psd_trace_and_identity_extremes(self) -> None:
        ident_scaled = [[0.25 if i == j else 0.0 for j in range(4)] for i in range(4)]
        eigs_id = jacobi_eigenvalues_symmetric(ident_scaled)
        self.assertAlmostEqual(sum(eigs_id), 1.0, places=9)
        rank1_scaled = [[0.25 for _ in range(4)] for _ in range(4)]
        eigs_r1 = jacobi_eigenvalues_symmetric(rank1_scaled)
        self.assertAlmostEqual(eigs_r1[0], 1.0, places=9)
        self.assertAlmostEqual(sum(eigs_r1[1:]), 0.0, places=9)

    def test_06_q_vendi_strictly_increases_after_deflation(self) -> None:
        rep = run_eylem818_showcase_benchmark()
        b_metrics = rep["baseline_ag7_v20"]["metrics"]
        d_metrics = rep["deflated_ag7_v21"]["metrics"]
        self.assertEqual(b_metrics["mean_quality"], 0.5)
        self.assertEqual(d_metrics["mean_quality"], 1.0)
        self.assertGreater(d_metrics["vendi_score"], b_metrics["vendi_score"])
        self.assertGreater(d_metrics["q_vendi_score"], 2.0 * b_metrics["q_vendi_score"])

    def test_07_differential_parity_10000_steps(self) -> None:
        par = verify_incumbent_vs_constructive_ag7_parity(steps=10_000, seed=20261130)
        self.assertTrue(par["parity_pass"])
        self.assertEqual(par["mismatches"], 0)
        self.assertEqual(par["invariant_violations"], 0)

    def test_08_anti_pattern_detector_distinguishes_incumbent_and_v21(self) -> None:
        inc_stub = "namespace X\ndef f (a : Nat) := if a <= 1 then 0 else 1\ntheorem t : 1 = 1 := by omega\n#print axioms t\nend X\n"
        con_stub = "set_option autoImplicit false\nset_option warningAsError true\nnamespace X\ndef f (b : Bool) := cond b 0 1\ntheorem t : 1 = 1 := rfl\n#print axioms t\nend X\n"
        a_inc = audit_lean_anti_patterns(inc_stub)
        a_con = audit_lean_anti_patterns(con_stub)
        self.assertFalse(a_inc["strict_header_ok"])
        self.assertGreater(a_inc["anti_patterns"]["AP2_PROP_ITE_BRANCH"], 0)
        self.assertTrue(a_con["strict_header_ok"])
        self.assertEqual(sum(a_con["anti_patterns"].values()), 0)

    def test_09_kural3_zero_chr36_across_eylem818_artifacts(self) -> None:
        targets = [
            ROOT / "tools" / "k4_lean_iai_axiom_vendi_deflator.py",
            ROOT / "tests" / "test_k4_lean_iai_axiom_vendi_deflator.py",
            ROOT / "formal" / "Konu9Ag7ConstructiveZeroAxiomTraceSoundness.lean",
            ROOT / "formal" / "Konu4LeanIaIAxiomVendiDeflatorSoundness.lean",
        ]
        for p in targets:
            if p.exists():
                self.assertEqual(p.read_bytes().count(36), 0, f"Forbidden ASCII-36 in {p}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
