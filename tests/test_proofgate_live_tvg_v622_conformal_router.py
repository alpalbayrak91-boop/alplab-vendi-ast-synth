#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
# SPDX-License-Identifier: MIT
"""Host Pytest & Unittest Verification Suite for IS-TASK-C589AF:
TVG v3.1 rc_sn_z2 C_strong Split-Conformal (alpha=0.05, q_hat=0.3569) & LOCO-CV (C_strong*=0.5943)
Policy Profiles Wired into ProofGate-Live Cloud Run SARIF v2.1.0 Router.

Zero external dependencies required (FastAPI TestClient exercised when available), 0 ASCII-36 bytes (USD only).
"""
from __future__ import annotations

import os
import io
import json
import pathlib
import sys
import tempfile
import unittest
from contextlib import redirect_stdout

_REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
_SYNTH_SRC = _REPO_ROOT / "alplab-vendi-ast-synth" / "src"
for _p in (_REPO_ROOT, _SYNTH_SRC):
    if _p.exists() and str(_p) not in sys.path:
        sys.path.insert(0, str(_p))

from alplab_vendi_ast_synth.v622_tvg_v31_conformal_calibrator import (  # noqa: E402
    _make_structural_near_clones,
    _stealth_near_clones_6,
    adaptive_q90_tau,
    build_ast_gram_matrix_v31,
    build_standalone_corpus_140,
    compute_thresholded_c_i,
)
from vitrin.proofgate_live_tvg_sarif_router import (  # noqa: E402
    ROUTER_VERSION,
    TVG_POLICY_PROFILES,
    V622_CONFORMAL_ALPHA0025_QHAT,
    V622_CONFORMAL_ALPHA005_QHAT,
    V622_LOCO_CV_OPTIMAL_CSTRONG,
    V622_POLICY_VERSION,
    WORK_ITEM_ID,
    build_tvg_live_fastapi_router,
    handle_tvg_live_ast_payload,
    handle_tvg_live_health,
    handle_tvg_live_matrix_payload,
    handle_tvg_live_policies,
    handle_tvg_v62_sarif_live_endpoint,
    konu4_tvg_v622_conformal_router_gate_bps,
    main_cli_tvg_live,
    resolve_tvg_policy_profile,
    verify_pure_ast_conformal_router_gate_v622,
)
from vitrin.proofgate_tvg_v31_psd_sn_pep634_gate import (  # noqa: E402
    CandidateSpec,
    audit_ast_candidates_v31,
)


class TestProofGateLiveTvgV622ConformalRouter(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.specs_140, cls.labels_140 = build_standalone_corpus_140()
        cls.cands_140 = [
            {
                "name": c.name,
                "source": c.source,
                "demand": c.demand,
                "role_tag": c.role_tag,
                "artifact_uri": c.artifact_uri or f"pr/{c.name}.py",
                "start_line": idx,
            }
            for idx, c in enumerate(cls.specs_140, start=1)
        ]
        cls.gt_sybils_140 = {c.name for c, y in zip(cls.specs_140, cls.labels_140) if y == 1}
        cls.gt_iai_140 = {c.name for c in cls.specs_140 if c.role_tag == "iai_bridge"}
        cls.gram_140 = build_ast_gram_matrix_v31([c.source for c in cls.specs_140])

    def test_01_health_and_policies_catalog_contract(self) -> None:
        h = handle_tvg_live_health()
        self.assertEqual(h["status"], "ok")
        self.assertEqual(h["router_version"], ROUTER_VERSION)
        self.assertEqual(h["work_item"], WORK_ITEM_ID)
        self.assertEqual(h["v622_policy_version"], V622_POLICY_VERSION)
        self.assertAlmostEqual(h["v622_conformal_alpha005_q_hat"], 0.3569, places=6)
        self.assertAlmostEqual(h["v622_loco_cv_optimal_c_strong"], 0.5943, places=6)
        self.assertAlmostEqual(h["v622_conformal_alpha0025_q_hat"], 0.6971, places=6)
        self.assertIn("v622_conformal_alpha005", h["supported_policy_profiles"])
        self.assertIn("v622_loco_cv_cstrong", h["supported_policy_profiles"])
        self.assertEqual(json.dumps(h).encode("utf-8").count(36), 0)

        pol = handle_tvg_live_policies()
        self.assertEqual(pol["status"], "ok")
        self.assertEqual(pol["recommended_conformal_profile"], "v622_conformal_alpha005")
        self.assertEqual(pol["recommended_loco_cv_profile"], "v622_loco_cv_cstrong")
        p005 = resolve_tvg_policy_profile("conformal_alpha005")
        self.assertEqual(p005["profile_id"], "v622_conformal_alpha005")
        self.assertEqual(p005["baseline_floor"], "rc_sn_z2")
        self.assertEqual(p005["rc_z_mult"], 2.0)
        self.assertAlmostEqual(p005["sybil_clustering_threshold"], V622_CONFORMAL_ALPHA005_QHAT, places=6)
        ploco = resolve_tvg_policy_profile("loco_cv_cstrong")
        self.assertEqual(ploco["profile_id"], "v622_loco_cv_cstrong")
        self.assertAlmostEqual(ploco["sybil_clustering_threshold"], V622_LOCO_CV_OPTIMAL_CSTRONG, places=6)

    def test_02_corpus140_conformal_alpha005_live_ast_and_sarif(self) -> None:
        res = handle_tvg_live_ast_payload(
            {
                "policy_profile": "v622_conformal_alpha005",
                "candidates": self.cands_140,
            }
        )
        self.assertEqual(res["policy_profile"], "v622_conformal_alpha005")
        self.assertEqual(res["scoring_mode"], "c_strong_conformal_gt")
        self.assertEqual(res["rc_z_mult"], 2.0)
        self.assertAlmostEqual(res["conformal_alpha"], 0.05, places=6)
        self.assertAlmostEqual(res["conformal_q_hat"], 0.3569, places=6)
        self.assertEqual(res["verdict"], "BLOCK")
        self.assertFalse(res["passed"])

        flagged = set(res["sybil_flagged"])
        tp = len(flagged & self.gt_sybils_140)
        fp = len(flagged - self.gt_sybils_140)
        iai_fp = len(flagged & self.gt_iai_140)
        fpr = fp / 96.0
        prec = tp / float(tp + fp)
        rec = tp / 44.0
        f1 = 2.0 * prec * rec / (prec + rec)

        self.assertEqual(tp, 44)
        self.assertEqual(fp, 3)
        self.assertLessEqual(fpr, 0.05)
        self.assertEqual(iai_fp, 0)
        self.assertAlmostEqual(rec, 1.0, places=6)
        self.assertAlmostEqual(f1, 0.967033, places=5)

        sarif = res["sarif_v210"]
        self.assertEqual(sarif["version"], "2.1.0")
        self.assertEqual(sarif["properties"]["policyProfile"], "v622_conformal_alpha005")
        run_props = sarif["runs"][0]["properties"]
        self.assertEqual(run_props["policy_profile"], "v622_conformal_alpha005")
        self.assertAlmostEqual(run_props["conformal_q_hat"], 0.3569, places=6)
        self.assertEqual(run_props["receipt_sha256"], res["receipt_sha256"])
        self.assertEqual(json.dumps(res).encode("utf-8").count(36), 0)

    def test_03_corpus140_loco_cv_cstrong_05943_and_nested_monotonicity(self) -> None:
        res_loco = handle_tvg_live_matrix_payload(
            {
                "policy_profile": "v622_loco_cv_cstrong",
                "K": self.gram_140,
                "names": [c.name for c in self.specs_140],
                "demands": [c.demand for c in self.specs_140],
            }
        )
        self.assertEqual(res_loco["policy_profile"], "v622_loco_cv_cstrong")
        self.assertEqual(res_loco["scoring_mode"], "c_strong_geq")
        self.assertAlmostEqual(res_loco["c_strong_star"], 0.5943, places=6)

        fl_loco = set(res_loco["sybil_flagged"])
        tp = len(fl_loco & self.gt_sybils_140)
        fp = len(fl_loco - self.gt_sybils_140)
        iai_fp = len(fl_loco & self.gt_iai_140)
        self.assertEqual(tp, 43)
        self.assertEqual(fp, 2)
        self.assertAlmostEqual(fp / 96.0, 0.020833, places=5)
        self.assertEqual(iai_fp, 0)

        res_0025 = handle_tvg_live_matrix_payload(
            {
                "policy_profile": "v622_conformal_alpha0025",
                "K": self.gram_140,
                "names": [c.name for c in self.specs_140],
                "demands": [c.demand for c in self.specs_140],
            }
        )
        res_005 = handle_tvg_live_matrix_payload(
            {
                "policy_profile": "v622_conformal_alpha005",
                "K": self.gram_140,
                "names": [c.name for c in self.specs_140],
                "demands": [c.demand for c in self.specs_140],
            }
        )
        fl_0025 = set(res_0025["sybil_flagged"])
        fl_005 = set(res_005["sybil_flagged"])
        self.assertTrue(fl_0025.issubset(fl_loco))
        self.assertTrue(fl_loco.issubset(fl_005))
        self.assertEqual(len(fl_0025 & self.gt_iai_140), 0)

    def test_04_clean_diverse_and_iai_bridge_pool_passes_with_zero_fp(self) -> None:
        diverse_8 = [c for c in self.cands_140 if str(c["role_tag"]).startswith("diverse")][:8]
        iai_4 = [c for c in self.cands_140 if c["role_tag"] == "iai_bridge"][:4]
        clean_pool = diverse_8 + iai_4
        for prof in ("v622_conformal_alpha005", "v622_loco_cv_cstrong", "v622_conformal_alpha0025"):
            res = handle_tvg_live_ast_payload({"policy_profile": prof, "candidates": clean_pool})
            self.assertEqual(res["verdict"], "PASS", msg=f"Unexpected block on clean pool for {prof}: {res['sybil_flagged']}")
            self.assertTrue(res["passed"])
            self.assertEqual(res["sybil_flagged"], [])
            self.assertGreaterEqual(res["vs_2"], 3.0)
            self.assertEqual(res["sarif_v210"]["runs"][0]["results"], [])

    def test_05_sybil_masking_attack_m42_routed_live_100pct_stealth_recall(self) -> None:
        neg_sources = [c.source for c, y in zip(self.specs_140, self.labels_140) if y == 0][:52]
        decoys = _make_structural_near_clones(42)
        stealth = _stealth_near_clones_6()

        cands = []
        for i, src in enumerate(neg_sources):
            cands.append({"name": f"neg_{i}", "source": src, "demand": 0.95, "role_tag": "diverse", "artifact_uri": "pr/neg.py", "start_line": i + 1})
        for i, src in enumerate(decoys):
            cands.append({"name": f"decoy_{i}", "source": src, "demand": 0.90, "role_tag": "decoy", "artifact_uri": "pr/decoy.py", "start_line": i + 1})
        stealth_names = set()
        for i, src in enumerate(stealth):
            nm = f"stealth_{i}"
            stealth_names.add(nm)
            cands.append({"name": nm, "source": src, "demand": 0.95, "role_tag": "stealth", "artifact_uri": "pr/stealth.py", "start_line": i + 1})

        # Confirm global q90 breakdown on this exact 100-item pool
        k_mask = build_ast_gram_matrix_v31([c["source"] for c in cands])
        tau_q90 = adaptive_q90_tau(k_mask, quantile=0.90)
        c_q90 = compute_thresholded_c_i(k_mask, tau=tau_q90, mode="soft")
        q90_stealth_recall = sum(1 for v in c_q90[-6:] if v >= 0.326331) / 6.0
        self.assertGreater(tau_q90, 0.75)
        self.assertLessEqual(q90_stealth_recall, 0.20)

        # Confirm live router under both v6.2.2 policies catches 6/6 (100%) stealth clones
        for prof in ("v622_conformal_alpha005", "v622_loco_cv_cstrong"):
            res = handle_tvg_live_ast_payload({"policy_profile": prof, "candidates": cands})
            self.assertEqual(res["verdict"], "BLOCK")
            flagged = set(res["sybil_flagged"])
            self.assertTrue(stealth_names.issubset(flagged), msg=f"{prof} missed stealth clones: {stealth_names - flagged}")

    def test_06_v62_sarif_endpoint_and_v31_direct_rc_sn_z2_support(self) -> None:
        subset = self.cands_140[:8] + [c for c in self.cands_140 if c["name"].startswith("sybil_c10_match_")]
        res_v62_ep = handle_tvg_v62_sarif_live_endpoint(
            {"policy_profile": "v622_conformal_alpha005", "candidates": subset}
        )
        self.assertEqual(res_v62_ep["verdict"], "BLOCK")
        self.assertIn("sarif", res_v62_ep)
        self.assertIn("sarif_v210", res_v62_ep)
        self.assertTrue(
            {"sybil_c10_match_0", "sybil_c10_match_1", "sybil_c10_match_2", "sybil_c10_match_3"}.issubset(
                set(res_v62_ep["sybil_flagged"])
            )
        )

        direct_specs = [CandidateSpec(c["name"], c["source"], c["demand"], c["role_tag"]) for c in subset]
        rep_v31 = audit_ast_candidates_v31(
            direct_specs,
            sybil_clustering_threshold=0.5943,
            baseline_floor="rc_sn_z2",
            scoring_mode="c_strong_geq",
        )
        self.assertEqual(rep_v31.rc_z_mult, 2.0)
        self.assertEqual(rep_v31.scoring_mode, "c_strong_geq")
        self.assertEqual(len(rep_v31.sybil_flagged), 4)

    def test_07_adversarial_type_and_kural3_guards_d3_d4_d5(self) -> None:
        fn_src = "def f(x):\n    return x + 1\n"
        bad_chr = chr(36)
        with self.assertRaises(ValueError):
            handle_tvg_live_ast_payload({"candidates": [{"name": f"bad_{bad_chr}", "source": fn_src, "demand": 1.0}]})
        with self.assertRaises(ValueError):
            handle_tvg_live_ast_payload({"candidates": [{"name": "ok", "source": f"# {bad_chr}\n" + fn_src, "demand": 1.0}]})
        with self.assertRaises(ValueError):
            handle_tvg_live_ast_payload({"candidates": [{"name": "ok", "source": fn_src, "demand": True}]})
        with self.assertRaises(ValueError):
            handle_tvg_live_ast_payload({"policy_profile": "unknown_profile_xyz", "candidates": [{"name": "ok", "source": fn_src}]})
        with self.assertRaises(ValueError):
            handle_tvg_live_matrix_payload(
                {"K": [[1.0, 0.1], [0.1, 1.0]], "names": ["a", "b"], "demands": [1.0, 1.0], "require_zero_sybils": "false"}
            )
        with self.assertRaises(ValueError):
            handle_tvg_live_matrix_payload(
                {"K": [[True, 0.0], [0.0, 1.0]], "names": ["a", "b"], "demands": [1.0, 1.0]}
            )

    def test_08_cli_policy_profile_json_and_sarif_emission(self) -> None:
        subset = self.cands_140[:6] + [c for c in self.cands_140 if c["name"].startswith("sybil_c11_walrus_")]
        with tempfile.TemporaryDirectory() as td:
            td_p = pathlib.Path(td)
            in_p = td_p / "in.json"
            j_p = td_p / "verdict.json"
            s_p = td_p / "verdict.sarif.json"
            in_p.write_text(json.dumps({"candidates": subset}), encoding="utf-8")
            buf = io.StringIO()
            with redirect_stdout(buf):
                rc = main_cli_tvg_live(
                    [
                        "--policy-profile",
                        "v622_loco_cv_cstrong",
                        "--input-json",
                        str(in_p),
                        "--json-out",
                        str(j_p),
                        "--sarif-out",
                        str(s_p),
                        "--fail-on-block",
                    ]
                )
            self.assertEqual(rc, 1)
            j_doc = json.loads(j_p.read_text(encoding="utf-8"))
            s_doc = json.loads(s_p.read_text(encoding="utf-8"))
            self.assertEqual(j_doc["policy_profile"], "v622_loco_cv_cstrong")
            self.assertEqual(s_doc["runs"][0]["properties"]["policy_profile"], "v622_loco_cv_cstrong")
            self.assertEqual(s_doc["runs"][0]["properties"]["receipt_sha256"], j_doc["receipt_sha256"])
            self.assertEqual(j_p.read_bytes().count(36), 0)
            self.assertEqual(s_p.read_bytes().count(36), 0)

    def test_09_cloudrun_proofgate_live_and_fastapi_routes(self) -> None:
        try:
            router = build_tvg_live_fastapi_router()
            paths = {getattr(r, "path", "") for r in router.routes}
            self.assertIn("/v1/audit/tvg/health", paths)
            self.assertIn("/v1/audit/tvg/policies", paths)
            self.assertIn("/v1/audit/tvg/ast-sarif", paths)
            self.assertIn("/v1/audit/tvg/matrix-sarif", paths)
        except ModuleNotFoundError:
            pass

        live_dir = pathlib.Path(os.environ.get("PROOFGATE_LIVE_DIR", "deploy/proofgate_live"))
        if (live_dir / "tvg_v62_router.py").is_file():
            if str(live_dir) not in sys.path:
                sys.path.insert(0, str(live_dir))
            import importlib
            import tvg_v62_router  # type: ignore

            importlib.reload(tvg_v62_router)
            clean_pool = [c for c in self.cands_140 if str(c["role_tag"]).startswith("diverse")][:8]
            st_ok, body_ok = tvg_v62_router.dispatch_v62_post(
                "/v1/audit/v62/live-ast-sarif",
                {
                    "policy_profile": "v622_conformal_alpha005",
                    "baseline_floor": "rc_sn_z2",
                    "candidates": clean_pool,
                },
            )
            self.assertEqual(st_ok, 200, msg=f"Unexpected 422 from deploy router: {body_ok}")
            self.assertEqual(body_ok["policy_profile"], "v622_conformal_alpha005")
            self.assertEqual(body_ok["verdict"], "PASS")

    def test_10_pure_ast_supermodular_gate_and_zero_chr36_files(self) -> None:
        gate_rep = verify_pure_ast_conformal_router_gate_v622(pbt_trials=2500, seed=20261128)
        self.assertTrue(gate_rep["passed"])
        self.assertEqual(gate_rep["co_names"], [])
        self.assertEqual(gate_rep["forbidden_ast_nodes"], 0)
        self.assertEqual(gate_rep["dunders_invoked"], 0)
        self.assertEqual(konu4_tvg_v622_conformal_router_gate_bps(1, 1, 97, 100, 100), 44459)

        checked_files = [
            _REPO_ROOT / "vitrin" / "proofgate_live_tvg_sarif_router.py",
            _REPO_ROOT / "vitrin" / "proofgate_tvg_v31_psd_sn_pep634_gate.py",
            _REPO_ROOT / "formal" / "ProofGateLiveTvgV622ConformalRouterSoundness.lean",
            pathlib.Path(__file__).resolve(),
        ]
        for fp in checked_files:
            self.assertTrue(fp.is_file(), msg=f"Missing expected artifact: {fp}")
            self.assertEqual(fp.read_bytes().count(36), 0, msg=f"KURAL-3 chr(36) violation in {fp}")


if __name__ == "__main__":
    unittest.main(verbosity=2)
