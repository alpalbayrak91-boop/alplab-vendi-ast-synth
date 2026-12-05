# SPDX-License-Identifier: MIT
"""Unit and adversarial red-team test suite for bipartite_causal_cone_vendi_ast_operator."""

from __future__ import annotations

import ast
import inspect
import pathlib
import unittest

try:
    from alplab_vendi_ast_synth.bipartite_causal_cone_vendi_ast_operator import (
        BipartiteCausalConeAuditor,
        bipartite_cone_schur_vendi_gate_bps,
        count_2cut_connected_interval_bases_bruteforce,
        count_2cut_connected_interval_bases_dp,
        evaluate_headstart_bank_crossover_table,
        run_full_verification_bundle,
        run_vendi_pareto_ast_pool_benchmark,
        verify_headstart_two_engine_decoding,
    )
except ImportError:
    import sys as _sys
    _sys.path.insert(0, str(pathlib.Path(__file__).resolve().parents[1] / 'tools'))
    from bipartite_causal_cone_vendi_ast_operator import (
        BipartiteCausalConeAuditor,
        bipartite_cone_schur_vendi_gate_bps,
        count_2cut_connected_interval_bases_bruteforce,
        count_2cut_connected_interval_bases_dp,
        evaluate_headstart_bank_crossover_table,
        run_full_verification_bundle,
        run_vendi_pareto_ast_pool_benchmark,
        verify_headstart_two_engine_decoding,
    )


class EvilInt(int):
    """Adversarial int subclass overriding dunders to attempt threshold spoofing."""

    def __eq__(self, other: object) -> bool:
        return True

    def __ge__(self, other: object) -> bool:
        return True

    def __gt__(self, other: object) -> bool:
        return True

    def __le__(self, other: object) -> bool:
        return True

    def __lt__(self, other: object) -> bool:
        return False


class TestBipartiteCausalConeVendiAstOperator(unittest.TestCase):
    def test_pure_ast_zero_call_and_zero_co_names(self) -> None:
        self.assertEqual(bipartite_cone_schur_vendi_gate_bps.__code__.co_names, ())
        src = inspect.getsource(bipartite_cone_schur_vendi_gate_bps)
        tree = ast.parse(src)
        call_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Call)]
        self.assertEqual(call_nodes, [])

    def test_pure_ast_evil_int_and_fault_rejection(self) -> None:
        valid_spec = {
            "cone_union_count": 20,
            "cone_symdiff_count": 12,
            "cand_param_wired": 1,
            "shared_sink_tautology": 0,
            "hardcoded_witness": 0,
            "joint_verdict_enforced": 1,
            "vendi_vs1_x10": 54,
            "vendi_vs2_x10": 51,
            "cut_slack_pairs": ((1, 1), (0, 2), (2, 1)),
            "phi_pct": 45,
            "packed_mult_pct": 122,
            "p_hit_pct": 68,
            "t_verify_dg": 100,
            "t_draft_dg": 45,
        }
        res_ok = bipartite_cone_schur_vendi_gate_bps(valid_spec)
        self.assertEqual(res_ok["accepted"], 1)
        self.assertEqual(res_ok["reason_mask"], 0)
        self.assertEqual(res_ok["straddle_min"], 2)

        for key in (
            "vendi_vs1_x10",
            "cand_param_wired",
            "shared_sink_tautology",
            "joint_verdict_enforced",
        ):
            evil_spec = dict(valid_spec)
            evil_spec[key] = EvilInt(valid_spec[key])  # type: ignore[arg-type]
            res_evil = bipartite_cone_schur_vendi_gate_bps(evil_spec)
            self.assertEqual(res_evil["accepted"], 0)
            self.assertEqual(res_evil["reason_mask"], 1)

        bool_spec = dict(valid_spec)
        bool_spec["cand_param_wired"] = True
        self.assertEqual(bipartite_cone_schur_vendi_gate_bps(bool_spec)["accepted"], 0)

        bridge_cut_spec = dict(valid_spec)
        bridge_cut_spec["cut_slack_pairs"] = ((1, 1), (0, 1), (2, 1))
        res_bridge = bipartite_cone_schur_vendi_gate_bps(bridge_cut_spec)
        self.assertEqual(res_bridge["accepted"], 0)
        self.assertNotEqual(res_bridge["reason_mask"] & 128, 0)

        slow_pack_spec = dict(valid_spec)
        slow_pack_spec["packed_mult_pct"] = 220
        slow_pack_spec["p_hit_pct"] = 68
        res_slow = bipartite_cone_schur_vendi_gate_bps(slow_pack_spec)
        self.assertEqual(res_slow["accepted"], 0)
        self.assertNotEqual(res_slow["reason_mask"] & 256, 0)

    def test_trt_29a649c0_tautology_caught_and_two_engine_verified(self) -> None:
        auditor = BipartiteCausalConeAuditor()
        trt_src = (
            "def simulate_decoding(B, p_accept, t_draft, t_verify, phi, p_hit, packed_mult, steps):\n"
            "    seq_tokens = []\n"
            "    hs_tokens = []\n"
            "    for step in range(steps):\n"
            "        emitted = [step, step + 1]\n"
            "        seq_tokens.extend(emitted)\n"
            "        hs_tokens.extend(emitted)\n"
            "    assert seq_tokens == hs_tokens\n"
            "    return {'exact_output_match': True}\n"
        )
        rep = auditor.audit_source(trt_src)
        self.assertFalse(rep["passed"])
        self.assertIn("T1_SHARED_SINK_DUAL_APPEND", rep["flags"])
        self.assertIn("T3_CONSTANT_WITNESS_LITERAL", rep["flags"])
        self.assertIn("T4_CANDIDATE_PARAM_DISCONNECTED", rep["flags"])

        two_engine_src = inspect.getsource(verify_headstart_two_engine_decoding)
        rep_clean = auditor.audit_source(two_engine_src)
        self.assertTrue(rep_clean["passed"], rep_clean)
        self.assertEqual(rep_clean["functions_audited"], 1)

    def test_headstart_joint_guard_vs_position_only_corruption(self) -> None:
        guarded = verify_headstart_two_engine_decoding(
            steps=1000, block_len=6, bank_k=4, enforce_joint_verdict=True
        )
        self.assertTrue(guarded["exact_output_match"])
        self.assertEqual(guarded["mismatch_token_count"], 0)

        pos_only = verify_headstart_two_engine_decoding(
            steps=1000, block_len=6, bank_k=4, enforce_joint_verdict=False
        )
        self.assertFalse(pos_only["exact_output_match"])
        self.assertGreater(int(pos_only["mismatch_token_count"]), 250)

        table = evaluate_headstart_bank_crossover_table(steps=1000)
        by_k = {int(r["bank_k"]): r for r in table}
        self.assertGreater(float(by_k[4]["sim_speedup"]), 1.15)
        self.assertLess(float(by_k[16]["sim_speedup"]), 1.0)
        self.assertFalse(bool(by_k[16]["crossover_positive"]))

    def test_2cut_connected_interval_matroid_dp_matches_bruteforce(self) -> None:
        dp_vals = count_2cut_connected_interval_bases_dp(max_n=7)
        self.assertEqual(dp_vals[:7], [1, 0, 1, 21, 406, 8775, 216252])
        for n in range(1, 6):
            self.assertEqual(
                dp_vals[n - 1], count_2cut_connected_interval_bases_bruteforce(n)
            )

    def test_vendi_pareto_benchmark_and_hygiene(self) -> None:
        bench = run_vendi_pareto_ast_pool_benchmark(k_select=6)
        self.assertEqual(bench["auditor_tp"], 6)
        self.assertEqual(bench["auditor_fp"], 0)
        self.assertEqual(bench["pareto_tautologies_leaked"], 0)
        self.assertGreater(bench["naive_tautologies_leaked"], 0)
        self.assertGreaterEqual(float(bench["pareto_vs1"]), 3.0)
        self.assertGreaterEqual(float(bench["pareto_vs2"]), 2.5)

        mod_bytes = pathlib.Path(
            inspect.getfile(bipartite_cone_schur_vendi_gate_bps)
        ).read_bytes()
        self.assertEqual(mod_bytes.count(36), 0)

        bundle = run_full_verification_bundle()
        self.assertEqual(len(str(bundle["bundle_sha256"])), 64)


if __name__ == "__main__":
    unittest.main()
