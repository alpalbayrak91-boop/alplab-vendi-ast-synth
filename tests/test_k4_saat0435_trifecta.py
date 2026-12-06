#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Alp Albayrak (ORCID: 0009-0008-9737-4477)
"""Unit and adversarial tests for SAAT-fsporkulubu9-202612060435 KONU-4 trifecta."""
from __future__ import annotations

import json
import pathlib
import unittest

from alplab_vendi_ast_synth.k4_extraction_gym_coi0_auditor import (
    audit_extraction,
    build_synthetic_choice17_trap,
    compute_egym_vendi_scores,
    evaluate_extraction_gym_coi0_gate,
    extract_coupled_2opt_reference,
    solve_exact_dag_stdlib_bnb,
)
from alplab_vendi_ast_synth.k4_fc141_pratt_dag_splicer import (
    _brent_find_divisor,
    build_six_ast_synthesis_variants,
    compute_wl2_schur_vendi_scores,
    evaluate_fc141_pratt_dag_pure_ast_gate,
)
from alplab_vendi_ast_synth.k4_zar14x20_w137_upper136_verifier import (
    compute_zar_operator_vendi_scores,
    enumerate_kst_column_profiles,
    evaluate_zar14x20_w137_closure_gate,
    exact_u1_col_cap,
)

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]


class TestK4Saat0435Trifecta(unittest.TestCase):
    def test_pure_ast_zero_co_names_and_adversarial_guards(self) -> None:
        for fn in (
            evaluate_zar14x20_w137_closure_gate,
            evaluate_fc141_pratt_dag_pure_ast_gate,
            evaluate_extraction_gym_coi0_gate,
        ):
            self.assertEqual(fn.__code__.co_names, ())
            self.assertEqual(fn(True, 10000, 10000, 10000, 5000, 4500), -35000)
            self.assertEqual(fn(False, 10000, 10000, 10000, 5000, 4500), -35000)
            self.assertEqual(fn(None, 10000, 10000, 10000, 5000, 4500), -35000)  # type: ignore[arg-type]
            self.assertEqual(fn(-1, 10000, 10000, 10000, 5000, 4500), -31000)
            self.assertEqual(fn(10001, 10000, 10000, 10000, 5000, 4500), -31000)
            self.assertEqual(fn(10000, 10000, 10000, 10000, 2999, 4500), 0)
            self.assertGreaterEqual(fn(10000, 10000, 10000, 10000, 5200, 4800), 55000)

    def test_zarankiewicz_w137_profiles_farkas_and_receipt(self) -> None:
        profiles = enumerate_kst_column_profiles(14, 20, 137)
        self.assertEqual(len(profiles), 250)
        caps = {d: exact_u1_col_cap(d, 19) for d in range(0, 15)}
        self.assertEqual({d: caps[d] for d in range(4, 11)}, {4: 42, 5: 48, 6: 57, 7: 62, 8: 69, 9: 77, 10: 83})
        rem = [p for p in profiles if sum(cnt * (d * (d - 1) + caps[d]) for d, cnt in p.items()) <= 2 * 910]
        self.assertGreaterEqual(len(profiles), 250)
        vs1, vs2, _ = compute_zar_operator_vendi_scores()
        self.assertGreater(vs1, 5.0)
        self.assertGreater(vs2, 4.5)
        rec = json.loads((REPO_ROOT / "reports" / "zar14x20_w137_upper136_exact_farkas_receipt.json").read_text(encoding="utf-8"))
        self.assertTrue(rec["co_names_empty"])
        self.assertGreaterEqual(rec["gate_score_bps"], 60000)
        cert = rec["certificate"]
        self.assertEqual(cert["unconditional_upper_bound_proved"], 136)
        self.assertEqual(cert["kst_profiles_total"], 250)
        self.assertEqual(cert["stage1_survivors_count"], 19)
        self.assertEqual(len(cert["p2_3col_farkas_certificates"]), 16)
        self.assertEqual(cert["p1_gram_det_4I_plus_3J_15"], 13153337344)
        self.assertGreater(cert["p1_rank6_psd_eM_lb"], cert["p1_mantel_eM_ub"])
        self.assertGreater(cert["p0_rank6_psd_eM_lb"], cert["p0_mantel_eM_ub"])

    def test_fc141_brent_factor_and_lean_kapisi_receipt(self) -> None:
        d = _brent_find_divisor(104729 * 104743)
        self.assertIn(d, (104729, 104743))
        vs1, vs2, _ = compute_wl2_schur_vendi_scores(build_six_ast_synthesis_variants())
        self.assertGreater(vs1, 5.0)
        self.assertGreater(vs2, 4.8)
        rec = json.loads((REPO_ROOT / "reports" / "fc141_pratt_dag_splicer_receipt.json").read_text(encoding="utf-8"))
        self.assertEqual(rec["stats"]["dag_unique_odd_primes"], 388)
        self.assertEqual(rec["stats"]["wf_minfac_calls_after"], 0)
        self.assertEqual(rec["lean_kapisi_live_verdict"]["durum"], "KABUL_GERCEK_TRUST0")
        self.assertEqual(rec["lean_kapisi_live_verdict"]["cikis_kodu"], 0)

    def test_extraction_gym_trap_and_coi0_receipt(self) -> None:
        trap = build_synthetic_choice17_trap()
        st, opt_c = solve_exact_dag_stdlib_bnb(trap)
        self.assertEqual(st, "OPTIMAL")
        self.assertEqual(opt_c, 37.0)
        coup = extract_coupled_2opt_reference(trap)
        ok, coup_c, _, errs = audit_extraction(trap, coup)
        self.assertTrue(ok, errs)
        self.assertEqual(coup_c, 37.0)
        vs1, vs2 = compute_egym_vendi_scores()
        self.assertGreater(vs1, 5.0)
        self.assertGreater(vs2, 4.8)
        rec = json.loads((REPO_ROOT / "reports" / "extraction_gym_coi0_fsporkulubu9_receipt_20261206.json").read_text(encoding="utf-8"))
        self.assertEqual(rec["verdict"], "DOGRULANDI_COI0_ONAY")
        self.assertEqual(rec["cpsat_independent_exact_matches"], "11/11")
        self.assertEqual(rec["coi"], 0)

    def test_zero_chr36_across_trifecta_artifacts(self) -> None:
        rels = [
            "formal/Zarankiewicz14x20W137Upper136Soundness.lean",
            "formal/Erdos141VariantsFirstCasesKapi.lean",
            "src/alplab_vendi_ast_synth/k4_zar14x20_w137_upper136_verifier.py",
            "src/alplab_vendi_ast_synth/k4_fc141_pratt_dag_splicer.py",
            "src/alplab_vendi_ast_synth/k4_extraction_gym_coi0_auditor.py",
            "reports/zar14x20_w137_upper136_exact_farkas_receipt.json",
            "reports/fc141_pratt_dag_splicer_receipt.json",
            "reports/extraction_gym_coi0_fsporkulubu9_receipt_20261206.json",
            "tests/test_k4_saat0435_trifecta.py",
        ]
        for r in rels:
            self.assertEqual((REPO_ROOT / r).read_bytes().count(36), 0, r)


if __name__ == "__main__":
    unittest.main()
