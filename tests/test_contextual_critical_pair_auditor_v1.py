# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Unit & Regression Suite for Contextual Critical-Pair Confluence Auditor v1.0 & v5.9.0 Sync."""
from __future__ import annotations

import dis
import pathlib
import sys
import unittest

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
_CAND_SRCS = [
    _REPO_ROOT / "src",
    _REPO_ROOT / "alplab-vendi-ast-synth" / "src",
]
for _p in _CAND_SRCS:
    if _p.exists() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from alplab_vendi_ast_synth.contextual_critical_pair_auditor_v1 import (  # noqa: E402
    GuardedExpr,
    SampleTariffEnv,
    assert_zero_chr36,
    audit_contextual_critical_pairs,
    audit_package_init_eager_import_cliff,
    audit_specialization_strategy_comparison,
    build_audit_receipt,
    eval_guarded_expr,
)
from alplab_vendi_ast_synth._v590_singleton_gate import (  # noqa: E402
    konu4_v59_opteqsat_doubleratchet_vig_gate_bps,
)
from alplab_vendi_ast_synth.v590_opteqsat_doubleratchet_vig import (  # noqa: E402
    DeepContextualTariffSynthesizerV59,
    DirectProductSemiringValV59,
    MercerNormalizedRuzickaVigAuditorV59,
    OptimisticCycleStratifiedAnalyzerV59,
    PalomarContextualCertVerifierV59,
    ProductGuardCtxV59,
    ProofCertV59,
    TariffEnvV59,
    TermV59,
    eval_term_v59,
    inspect_pure_init_lean_v59,
    parse_waybill_hardened_v59,
    sanitize_sarif_uri_v59,
)


class TestContextualCriticalPairAuditorAndV590Sync(unittest.TestCase):
    def test_01_legacy_uncompleted_critical_pair_escape_caught(self) -> None:
        rep = audit_contextual_critical_pairs(completed=False)
        self.assertFalse(rep["confluent"])
        self.assertEqual(rep["critical_pair_escape_count"], 3)
        cases = {d["case"] for d in rep["defects"]}
        self.assertIn("hinge_same_branch_critical_pair", cases)
        self.assertIn("hinge_pre_specialized_then_zero", cases)
        self.assertIn("composite_hinge_and_clamp", cases)

    def test_02_completed_v590_rules_zero_escape_and_inverted_bounds_sound(self) -> None:
        rep = audit_contextual_critical_pairs(completed=True)
        self.assertTrue(rep["confluent"])
        self.assertEqual(rep["critical_pair_escape_count"], 0)
        self.assertEqual(rep["semantic_env_checks"], 144)
        # Inverted bounds (lo=220 > hi=90) clamp idempotence check
        raw = GuardedExpr("varEbafRaw")
        cl1 = GuardedExpr("clamp", (GuardedExpr("varEbafLo"), GuardedExpr("varEbafHi"), raw))
        cl2 = GuardedExpr("clamp", (GuardedExpr("varEbafLo"), GuardedExpr("varEbafHi"), cl1))
        for eb in (20, 90, 150, 220, 300):
            env = SampleTariffEnv(65, 50, eb, 220, 90)
            self.assertEqual(eval_guarded_expr(env, cl1), eval_guarded_expr(env, cl2))

    def test_03_nondestructive_eclass_vs_destructive_strategy_comparison(self) -> None:
        comp = audit_specialization_strategy_comparison()
        self.assertEqual(comp["destructive_uncompleted_escapes"], 3)
        self.assertEqual(comp["critical_pair_completed_escapes"], 0)
        self.assertEqual(comp["nondestructive_eclass_escapes"], 0)

    def test_04_live_v590_deep_subroot_hinge_and_clamp_elision_regression(self) -> None:
        z0 = TermV59("lit", (0,))
        hinge_d = TermV59("max2", (z0, TermV59("sub", (TermV59("varD"), TermV59("varInclD")))))
        ebaf_clamp = TermV59("clamp", (TermV59("varEbafLo"), TermV59("varEbafHi"), TermV59("varEbafRaw")))
        double_clamp = TermV59("clamp", (TermV59("varEbafLo"), TermV59("varEbafHi"), ebaf_clamp))
        comp = TermV59(
            "add",
            (
                TermV59("add", (TermV59("varB"), TermV59("iteGuard", ("distLeInc", hinge_d, hinge_d)))),
                TermV59("iteGuard", ("ebafInBand", ebaf_clamp, double_clamp)),
            ),
        )
        opt_t, cert, _ = DeepContextualTariffSynthesizerV59.optimize_deep(comp)
        self.assertEqual(PalomarContextualCertVerifierV59.verify_cert(ProductGuardCtxV59(), cert), (comp, opt_t))
        self.assertNotIn("iteGuard", opt_t.render())
        for lo_v, hi_v in ((40, 180), (220, 90)):
            for eb_v in (20, 110, 260):
                env = TariffEnvV59(55, 50, 5000, 120, 3, eb_v, lo_v, hi_v)
                self.assertEqual(eval_term_v59(env, comp), eval_term_v59(env, opt_t))

    def test_05_live_v590_singleton_555_is_op_31972_bps_and_d1_d4_d5_guards(self) -> None:
        is_ops = sum(1 for ins in dis.get_instructions(konu4_v59_opteqsat_doubleratchet_vig_gate_bps) if ins.opname == "IS_OP")
        self.assertEqual(is_ops, 555)
        self.assertEqual(konu4_v59_opteqsat_doubleratchet_vig_gate_bps.__code__.co_names, ())
        self.assertEqual(konu4_v59_opteqsat_doubleratchet_vig_gate_bps(1, 1, 99, 98, 100), 31972)
        self.assertEqual(konu4_v59_opteqsat_doubleratchet_vig_gate_bps(1, 1, 100, 100, 100), 32920)
        self.assertFalse(DirectProductSemiringValV59.trop_better(None, 1))
        z0 = TermV59("lit", (0,))
        bad_cert = ProofCertV59("Refl", (z0,), DirectProductSemiringValV59.zero())
        self.assertIsNone(PalomarContextualCertVerifierV59.verify_cert(ProductGuardCtxV59(), bad_cert))
        cyc = OptimisticCycleStratifiedAnalyzerV59.run_24case_cyclic_ablation()
        self.assertEqual(cyc["stratified_optimistic_v59"]["tight_loop_bounds"], 24)
        self.assertEqual(cyc["stratified_optimistic_v59"]["unsound_cases"], 0)
        orth = MercerNormalizedRuzickaVigAuditorV59.compute_normalized_psd_vendi([[100.0, 0.0], [0.0, 1.0]])
        self.assertEqual(orth["vs1"], 2.0)
        wb = parse_waybill_hardened_v59("Gonderici:\nAlici: Kaya Nakliyat\nTonaj: 0,500 kg\nFreight Charge: USD 1,250\n")
        self.assertIsNone(wb["gonderici_unvan"])
        self.assertEqual(wb["tonaj_kg"], "0.50")
        self.assertEqual(wb["navlun_tutar_str"], "1250.00")
        with self.assertRaises(ValueError):
            sanitize_sarif_uri_v59("--trust=1024.lean")

    def test_06_init_eager_cliff_audit_and_lean_formal_hygiene(self) -> None:
        for cand in (_REPO_ROOT / "src" / "alplab_vendi_ast_synth" / "__init__.py", _REPO_ROOT / "alplab-vendi-ast-synth" / "src" / "alplab_vendi_ast_synth" / "__init__.py"):
            if cand.is_file():
                init_rep = audit_package_init_eager_import_cliff(cand)
                self.assertGreaterEqual(init_rep["distinct_eager_submodules"], 1)
                receipt = build_audit_receipt(cand)
                self.assertEqual(len(receipt["sha256_receipt"]), 64)
                break
        import tempfile
        with tempfile.TemporaryDirectory() as td:
            cliff_p = pathlib.Path(td) / "__init__.py"
            cliff_p.write_text("\n".join(f"from .mod_{i} import sym_{i}" for i in range(25)) + "\n", encoding="utf-8")
            self.assertTrue(audit_package_init_eager_import_cliff(cliff_p)["eager_cliff_detected"])
            pep562_p = pathlib.Path(td) / "lazy_init.py"
            pep562_p.write_text("def __getattr__(name):\n    raise AttributeError(name)\n", encoding="utf-8")
            pep_rep = audit_package_init_eager_import_cliff(pep562_p)
            self.assertTrue(pep_rep["has_pep562_lazy_getattr"])
            self.assertFalse(pep_rep["eager_cliff_detected"])
        for lean_rel in ("formal/ContextualEqSatCriticalPairConfluenceSoundness.lean", "formal/ProofGateOptEqSatDoubleRatchetVigV59Soundness.lean"):
            for base in (_REPO_ROOT, _REPO_ROOT / "alplab-vendi-ast-synth"):
                lp = base / lean_rel
                if lp.is_file():
                    ltxt = lp.read_text(encoding="utf-8")
                    assert_zero_chr36(ltxt)
                    lrep = inspect_pure_init_lean_v59(lp.stem, ltxt)
                    self.assertTrue(lrep["passed"], msg=str(lrep))
                    break


if __name__ == "__main__":
    unittest.main()
