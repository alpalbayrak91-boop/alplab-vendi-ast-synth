# SPDX-License-Identifier: MIT
"""
Unittest & Pytest Parity Suite (7 tests) for ZeroTrust-ConeNull-Cert v1.2
(KONU-12-NE-YAPABILIRIZ | KONU-4-ONCU-ARGE-VITRIN | DEVIR-KONU12-FPR-20261130)
"""

from __future__ import annotations

import math
import os
from pathlib import Path
import random
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

from tools.konu12_zerotrust_conenull_cert_v1 import (  # noqa: E402
    CONE_CERTIFIED,
    CONE_CERTIFIED_RELATIVE,
    CONE_NOT_CERTIFIED,
    FAIL_CLOSED_MARGIN_BPS,
    VERDICT_KERNEL_VERIFIED,
    VERDICT_NON_FALSIFIED,
    AspRule,
    BooleanRupConeChecker,
    ClarkTightnessDefineGuard,
    DescendantPinnedZeroTrustCache,
    ExactFarkasConeChecker,
    FarkasStep,
    InputFreeNullMarginAuditor,
    LinearConstraint,
    ScopedFrozenSpec,
    dual_checker_quorum,
    konu12_zerotrust_conenull_gate_5arg_bps,
    run_full_verification_suite,
    run_live_disk_forensic_audits,
)


class TestKonu12ZeroTrustConeNullCertV1(unittest.TestCase):
    def test_01_pure_ast_supermodular_gate_and_hostile_probes(self) -> None:
        res = run_full_verification_suite()
        gate = res["pure_ast_gate_audit"]
        self.assertEqual(gate["ast_forbidden_count"], 0)
        self.assertEqual(gate["hostile_probes_rejected"], "150/150")
        self.assertEqual(gate["pockets"], 0)
        self.assertEqual(gate["hessian_k4"], [2, 2, 2, 2, 2, 2])
        self.assertEqual(gate["hessian_sum"], 12)
        self.assertEqual(gate["pass_range_bps"], [4200, 8100])
        self.assertEqual(gate["separation_gap_bps"], 30200)
        self.assertEqual(konu12_zerotrust_conenull_gate_5arg_bps(-1, 5, 5, 5, 0), -29000)
        self.assertEqual(konu12_zerotrust_conenull_gate_5arg_bps(5, 5, 5, 5, 2), -29000)
        self.assertEqual(konu12_zerotrust_conenull_gate_5arg_bps(5, 5, 5, 5, 1), -26000)

    def test_02_farkas_cone_live_and_push_pop_relativization(self) -> None:
        spec = ScopedFrozenSpec()
        spec.assert_linear("a_lb", {"x": -1}, -10)
        spec.push()
        spec.assert_linear("scoped_ub", {"x": 1}, 6)
        steps = [
            FarkasStep(1, "assumption", "a_lb", LinearConstraint("a_lb", {"x": -1}, -10)),
            FarkasStep(2, "assumption", "scoped_ub", LinearConstraint("scoped_ub", {"x": 1}, 6)),
            FarkasStep(3, "comb", hint_steps=(1, 2), weights=(1, 1)),
        ]
        r_before_pop = ExactFarkasConeChecker.verify_certificate(spec, steps, root_step_id=3)
        self.assertEqual(r_before_pop["verdict"], CONE_CERTIFIED)

        spec.pop()
        r_after_pop = ExactFarkasConeChecker.verify_certificate(spec, steps, root_step_id=3)
        self.assertEqual(r_after_pop["verdict"], CONE_CERTIFIED_RELATIVE)
        self.assertIn("scoped_ub", r_after_pop["non_live_assumptions"])

    def test_03_boolean_rup_and_dual_quorum(self) -> None:
        live = {"c1": {1, 2}, "c2": {-1, 2}, "c3": {1, -2}, "c4": {-1, -2}}
        steps = [
            {"id": 1, "kind": "input", "name": "c1", "clause": [1, 2]},
            {"id": 2, "kind": "input", "name": "c2", "clause": [-1, 2]},
            {"id": 3, "kind": "input", "name": "c3", "clause": [1, -2]},
            {"id": 4, "kind": "input", "name": "c4", "clause": [-1, -2]},
            {"id": 5, "kind": "rup", "clause": [2], "hints": [1, 2]},
            {"id": 6, "kind": "rup", "clause": [], "hints": [5, 3, 4]},
        ]
        r = BooleanRupConeChecker.verify_lrat_cone(live, steps, empty_step_id=6)
        self.assertEqual(r["verdict"], CONE_CERTIFIED)
        self.assertEqual(dual_checker_quorum(CONE_CERTIFIED, CONE_CERTIFIED_RELATIVE), CONE_CERTIFIED_RELATIVE)
        self.assertEqual(dual_checker_quorum(CONE_CERTIFIED, CONE_NOT_CERTIFIED), CONE_NOT_CERTIFIED)

    def test_04_nontight_clark_and_stratified_define(self) -> None:
        atoms = ("p", "q", "r")
        rules = (
            AspRule("p", ("q",), ()),
            AspRule("q", ("p",), ()),
            AspRule("p", (), ("r",)),
            AspRule("r", (), ("p",)),
        )
        self.assertFalse(ClarkTightnessDefineGuard.is_tight(atoms, rules))
        models = ClarkTightnessDefineGuard.enumerate_clark_models(atoms, rules)
        self.assertEqual(len(models), 2)
        rej = ClarkTightnessDefineGuard.audit_extension_step(atoms, rules, "rat_with_deletion_and_loop_nogood")
        self.assertFalse(rej["accepted"])
        acc = ClarkTightnessDefineGuard.audit_extension_step(
            atoms, rules, "stratified_define", fresh_atom="d_new", defined_over=("p", "q")
        )
        self.assertTrue(acc["accepted"])

    def test_05_live_disk_forensics_s5_and_zt1_closed(self) -> None:
        audit = run_live_disk_forensic_audits()
        self.assertEqual(audit["zerotrust_sla_dual_verdict"], CONE_CERTIFIED)
        self.assertEqual(audit["zerotrust_popped_scope_verdict"], CONE_CERTIFIED_RELATIVE)
        self.assertTrue(audit["zt_s5_t2_preserved_after_unrelated"])
        if audit["alpess_module_loaded"]:
            self.assertTrue(audit["alpess_accepts_injected_assume_false"])
        if audit["osv_module_loaded"]:
            self.assertTrue(audit["osv_s5_root_l0_evicted_by_unrelated"])
            self.assertTrue(audit["osv_s5_t2_broken_by_unrelated"])

    def test_06_lean_pep_exact_rational_and_null_margin(self) -> None:
        res = run_full_verification_suite()
        pep = res["lean_pep_exact_consumer_arxiv_2611_17618"]
        self.assertTrue(pep["pg2_verified"])
        self.assertEqual(pep["normalized_bound"], "62500/499999")
        self.assertEqual(pep["rescaled_bound_L2_R3"], "1125000/499999")
        self.assertTrue(pep["spoofed_target_rejected"])

        nm = res["null_margin_benchmark_100_folds_arxiv_2611_33786"]
        self.assertGreaterEqual(nm["uncalibrated_parrot_fpr_pct"], 80.0)
        self.assertEqual(nm["null_margin_parrot_fpr_pct"], 0.0)
        self.assertEqual(nm["subspace_blend_parrot_fpr_pct"], 0.0)
        self.assertGreaterEqual(nm["subspace_blend_max_single_margin_bps"], 150)
        self.assertLessEqual(nm["subspace_blend_max_subspace_margin_bps"], 0)
        self.assertGreaterEqual(nm["null_margin_grounded_tpr_pct"], 95.0)
        self.assertEqual(nm["parrot_max_null_margin_bps"], 201)
        self.assertLess(nm["parrot_max_mrr_z"], 2.0)
        self.assertGreater(nm["grounded_min_mrr_z"], 8.0)

        t_steps, f_bins = 16, 8
        shared_envelope = [
            [
                0.80 * math.sin(math.pi * (t + 1) / (t_steps + 1)) + 0.35 * math.cos(0.5 * f)
                for f in range(f_bins)
            ]
            for t in range(t_steps)
        ]
        fold39_rng = random.Random(20261127 + 1000 + 39)
        train39 = []
        for _ in range(12):
            sp = fold39_rng.uniform(-0.25, 0.25)
            train39.append([
                [
                    shared_envelope[t][f] + 0.38 * math.sin(0.6 * t + sp + 0.3 * f) + fold39_rng.gauss(0.0, 0.06)
                    for f in range(f_bins)
                ]
                for t in range(t_steps)
            ])
        tp39 = fold39_rng.choice([-0.85, 0.85])
        sig39 = [
            [
                shared_envelope[t][f] + 0.42 * math.sin(0.6 * t + tp39 + 0.3 * f) + fold39_rng.gauss(0.0, 0.05)
                for f in range(f_bins)
            ]
            for t in range(t_steps)
        ]
        _, tmpl39 = InputFreeNullMarginAuditor.fit_input_free_controls(train39)
        parrot39 = [[tmpl39[t][f] + fold39_rng.gauss(0.0, 0.08) for f in range(f_bins)] for t in range(t_steps)]
        ev39 = InputFreeNullMarginAuditor.evaluate_predictor(train39, sig39, parrot39, min_margin_bps=150)
        self.assertEqual(ev39["null_margin_bps"], 201)
        self.assertEqual(ev39["mrr_critical_margin_bps"], 326)
        self.assertGreater(ev39["mrr_critical_margin_bps"], ev39["null_margin_bps"])
        self.assertFalse(ev39["input_grounded_pass"])

        ev_clone = InputFreeNullMarginAuditor.evaluate_predictor(train39, sig39, tmpl39, min_margin_bps=150)
        self.assertEqual(ev_clone["mrr_critical_margin_bps"], 0)
        self.assertEqual(ev_clone["calibrated_min_margin_bps"], 150)
        self.assertFalse(ev_clone["input_grounded_pass"])

        fl_deg, _ = InputFreeNullMarginAuditor.meng_dependent_null_floor_bps(0.5, 0.9, 0.8, n_cells=3)
        self.assertEqual(fl_deg, FAIL_CLOSED_MARGIN_BPS)
        ev_tiny = InputFreeNullMarginAuditor.evaluate_predictor(
            [[[0.0, 0.5, 1.0]]], [[0.0, 0.4, 1.0]], [[0.0, 0.41, 1.0]], min_margin_bps=10
        )
        self.assertFalse(ev_tiny["input_grounded_pass"])

        rng_orth = random.Random(20261130)
        orth_train = [
            [[0.55 * math.cos(0.4 * f) + 0.55 * math.sin(0.5 * t) for f in range(8)] for t in range(16)]
        ]
        orth_target = [
            [0.55 * math.cos(0.4 * f) + 0.55 * math.sin(0.5 * t) + rng_orth.gauss(0.0, 0.35) for f in range(8)]
            for t in range(16)
        ]
        orth_stat, orth_tmpl = InputFreeNullMarginAuditor.fit_input_free_controls(orth_train)
        orth_blend = [[0.50 * orth_stat[t][f] + 0.50 * orth_tmpl[t][f] for f in range(8)] for t in range(16)]
        ev_orth_blend = InputFreeNullMarginAuditor.evaluate_predictor(orth_train, orth_target, orth_blend, min_margin_bps=150)
        self.assertLessEqual(ev_orth_blend["subspace_margin_bps"], 0)
        self.assertFalse(ev_orth_blend["input_grounded_pass"])

        for extra_seed in (100000, 200000, 300000):
            extra_res = run_full_verification_suite(seed=extra_seed)["null_margin_benchmark_100_folds_arxiv_2611_33786"]
            self.assertEqual(extra_res["null_margin_parrot_fpr_pct"], 0.0)
            self.assertEqual(extra_res["subspace_blend_parrot_fpr_pct"], 0.0)
            self.assertGreaterEqual(extra_res["null_margin_grounded_tpr_pct"], 95.0)

        with open(os.path.abspath(__file__), "r", encoding="utf-8") as fh:
            self.assertNotIn(chr(36), fh.read())

    def test_07_relative_verdict_cannot_forge_kernel_verified(self) -> None:
        cache = DescendantPinnedZeroTrustCache(secret_key=b"test-key", max_bytes=1024)
        e_rel = cache.create_and_admit(
            "h_rel", "env1", (), CONE_CERTIFIED_RELATIVE, VERDICT_KERNEL_VERIFIED, compute_ms=5.0
        )
        self.assertIsNotNone(e_rel)
        assert e_rel is not None
        self.assertEqual(e_rel.epistemic_verdict, VERDICT_NON_FALSIFIED)
        self.assertEqual(cache.lookup_effective(e_rel.node_key, "env1"), VERDICT_NON_FALSIFIED)
        self.assertIsNone(cache.create_and_admit("h_bad", "env1", (), CONE_NOT_CERTIFIED, VERDICT_NON_FALSIFIED, 1.0))


if __name__ == "__main__":
    unittest.main()
