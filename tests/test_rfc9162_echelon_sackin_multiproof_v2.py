# SPDX-FileCopyrightText: 2026 AlpLab Research (KONU-4-ONCU-ARGE-VITRIN)
# SPDX-License-Identifier: MIT
"""Unit & property tests for rfc9162_echelon_sackin_multiproof_v2 (zero chr36)."""

from __future__ import annotations

import importlib.util
import pathlib
import shutil
import sys
import unittest


def _load_v2_module():
    here = pathlib.Path(__file__).resolve()
    candidates = [
        here.parent.parent / "src" / "alplab_vendi_ast_synth" / "rfc9162_echelon_sackin_multiproof_v2.py",
        here.parent / "rfc9162_echelon_sackin_multiproof_v2.py",
    ]
    for path in candidates:
        if path.is_file():
            spec = importlib.util.spec_from_file_location("rfc9162_echelon_sackin_multiproof_v2", path)
            assert spec is not None and spec.loader is not None
            mod = importlib.util.module_from_spec(spec)
            sys.modules[spec.name] = mod
            spec.loader.exec_module(mod)
            return mod, path
    raise FileNotFoundError("rfc9162_echelon_sackin_multiproof_v2.py not found")


MOD, MOD_PATH = _load_v2_module()


class TestRfc9162EchelonSackinMultiproofV2(unittest.TestCase):
    def test_01_sackin_closed_form_matches_recursion_up_to_2048(self) -> None:
        for n in range(1, 2049):
            self.assertEqual(
                MOD.sackin_echelon_recursive(n),
                MOD.sackin_echelon_closed_form(n),
                f"Mismatch at n={n}",
            )
        self.assertEqual(MOD.sackin_echelon_closed_form(1000), 9984)
        self.assertEqual(MOD.rfc9162_sibling_savings_delta(1000), 16)

    def test_02_oeis_candidate_delta_prefix_and_dyadic_zeros(self) -> None:
        expected_delta_34 = [
            0, 0, 1, 0, 2, 2, 1, 0, 3, 4, 4, 4, 2, 2, 1, 0,
            4, 6, 7, 8, 7, 8, 8, 8, 3, 4, 4, 4, 2, 2, 1, 0,
            5, 8,
        ]
        computed = [MOD.rfc9162_sibling_savings_delta(n) for n in range(1, 35)]
        self.assertEqual(computed, expected_delta_34)
        for k in range(0, 12):
            self.assertEqual(MOD.rfc9162_sibling_savings_delta(1 << k), 0)

    def test_03_exact_leaf_depth_closed_form_matches_tree_paths_n1000(self) -> None:
        n = 1000
        depths_closed = [MOD.exact_leaf_depth_closed_form(n, i) for i in range(n)]
        depths_walk = [len(MOD.derive_expected_sides(n, i)) for i in range(n)]
        self.assertEqual(depths_closed, depths_walk)
        self.assertEqual(depths_closed.count(10), 992)
        self.assertEqual(depths_closed.count(8), 8)
        self.assertEqual(sum(depths_closed), 9984)

    def test_04_rfc8032_vector1_and_order8_torsion_rejection(self) -> None:
        seed = bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
        pub = MOD.ed25519_public_key_from_seed(seed)
        sig = MOD.ed25519_sign(seed, b"")
        self.assertFalse(MOD.is_ed25519_small_order_torsion8(pub))
        self.assertTrue(MOD.ed25519_verify_hardened(pub, b"", sig))

        identity_enc = b"\x01" + (b"\x00" * 31)
        zero_sig = identity_enc + (b"\x00" * 32)
        self.assertTrue(MOD.is_ed25519_small_order_torsion8(identity_enc))
        self.assertFalse(MOD.ed25519_verify_hardened(identity_enc, b"forged", zero_sig))

        order2_enc = bytes.fromhex("ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f")
        self.assertTrue(MOD.is_ed25519_small_order_torsion8(order2_enc))
        self.assertFalse(MOD.ed25519_verify_hardened(order2_enc, b"forged", order2_enc + b"\x00" * 32))

    def test_05_rfc9162_consistency_proofs_and_tamper_rejection(self) -> None:
        n = 1000
        payloads = [MOD.deterministic_agent_payload(MOD.DEFAULT_SEED, i) for i in range(n)]
        leaves = [MOD.merkle_leaf_hash(p) for p in payloads]
        full_tree = MOD.build_rfc9162_merkle_tree(leaves)
        for m in (1, 7, 16, 128, 500, 512, 992, 999, 1000):
            sub_tree = MOD.build_rfc9162_merkle_tree(leaves[:m])
            proof = MOD.build_consistency_proof(full_tree, m)
            self.assertTrue(MOD.verify_consistency_proof(m, n, sub_tree.root, full_tree.root, proof))
            if m < n:
                forged_old = bytes([sub_tree.root[0] ^ 0x01]) + sub_tree.root[1:]
                self.assertFalse(MOD.verify_consistency_proof(m, n, forged_old, full_tree.root, proof))

    def test_06_frontier_multiproof_euler_identity_and_tamper_guards(self) -> None:
        n = 1000
        payloads = [MOD.deterministic_agent_payload("euler-check", i) for i in range(n)]
        leaves = [MOD.merkle_leaf_hash(p) for p in payloads]
        tree = MOD.build_rfc9162_merkle_tree(leaves)
        seed = b"\x33" * 32
        pub = MOD.ed25519_public_key_from_seed(seed)
        sig = MOD.ed25519_sign(seed, MOD.build_sth_payload(n, tree.root))

        for sub in ([0], [999], [0, 511, 512, 991, 992, 999], list(range(0, 1000, 16)), list(range(1000))):
            aux = MOD.build_frontier_multiproof(tree, sub)
            cnt = MOD.CryptoOpCounter()
            ok, reason = MOD.verify_frontier_multiproof(
                pub_key32=pub,
                sth_sig64=sig,
                expected_tree_size=n,
                claimed_tree_size=n,
                root32=tree.root,
                sorted_indices=sub,
                payloads_by_pos=[payloads[i] for i in sub],
                aux_hashes=aux,
                counter=cnt,
            )
            self.assertTrue(ok, reason)
            self.assertEqual(cnt.sha256_internal + 1, len(sub) + len(aux))

    def test_07_vendi10_diversity_and_iai_zero_conames_ast_guard(self) -> None:
        rep = MOD.evaluate_vendi10_and_iai_v2(valid_trials=1000)
        self.assertAlmostEqual(rep["vendi_score_q1_10family"], 10.0, places=5)
        self.assertEqual(rep["incumbent_co_names"], [])
        self.assertEqual(rep["spliced_co_names"], [])
        self.assertEqual(rep["incumbent_recall"], "5/10")
        self.assertEqual(rep["spliced_recall"], "10/10")
        self.assertEqual(rep["false_positives_on_1000"], 0)

    def test_08_webcrypto_cross_runtime_parity_and_zero_chr36(self) -> None:
        here = pathlib.Path(__file__).resolve()
        mjs_candidates = [
            MOD_PATH.parent.parent.parent / "tools" / "webcrypto_1000_pg17_echelon_multiproof_bench.mjs",
            here.parent.parent / "tools" / "webcrypto_1000_pg17_echelon_multiproof_bench.mjs",
        ]
        mjs_path = next((p for p in mjs_candidates if p.is_file()), None)
        self.assertIsNotNone(mjs_path)
        assert mjs_path is not None

        for p in (MOD_PATH, mjs_path, here):
            self.assertEqual(p.read_bytes().count(36), 0, f"chr(36) byte detected in {p}")

        res = MOD.run_cross_runtime_verification(agent_count=1000, mjs_path=mjs_path)
        self.assertEqual(res["cost_usd"], "0.0000 USD")
        self.assertTrue(res["dag_ok"])
        self.assertEqual(res["dag_internal_hashes"], 999)
        if shutil.which("node") is not None:
            wp = res["webcrypto_parity"]
            self.assertTrue(wp["checked"])
            self.assertTrue(wp["root_bit_exact"])
            self.assertTrue(wp["leaf_0_bit_exact"])
            self.assertTrue(wp["leaf_999_bit_exact"])
            self.assertTrue(wp["proof_999_bit_exact"])
            self.assertTrue(wp["py_verifies_webcrypto_root_sig"])
            self.assertTrue(wp["py_verifies_webcrypto_sth_sig"])


if __name__ == "__main__":
    unittest.main()
