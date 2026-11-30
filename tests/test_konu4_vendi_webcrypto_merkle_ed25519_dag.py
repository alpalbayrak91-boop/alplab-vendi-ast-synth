# SPDX-FileCopyrightText: 2026 AlpLab Research (KONU-4-ONCU-ARGE-VITRIN)
# SPDX-License-Identifier: MIT
"""Unit & adversarial tests for OP-K4-VENDI-MERKLE-DAG-SPLICE-V1 (zero chr36)."""

from __future__ import annotations

import importlib.util
import pathlib
import shutil
import sys
import unittest


def _load_splicer_module():
    here = pathlib.Path(__file__).resolve()
    candidates = [
        here.parent.parent / "tools" / "k4_vendi_merkle_ed25519_ast_splicer.py",
        here.parent / "k4_vendi_merkle_ed25519_ast_splicer.py",
    ]
    for path in candidates:
        if path.is_file():
            spec = importlib.util.spec_from_file_location("k4_vendi_merkle_ed25519_ast_splicer", path)
            assert spec is not None and spec.loader is not None
            mod = importlib.util.module_from_spec(spec)
            sys.modules[spec.name] = mod
            spec.loader.exec_module(mod)
            return mod, path
    raise FileNotFoundError("k4_vendi_merkle_ed25519_ast_splicer.py not found")


SPLICER, SPLICER_PATH = _load_splicer_module()


class TestKonu4VendiWebCryptoMerkleEd25519Dag(unittest.TestCase):
    def test_01_rfc8032_vector1_and_malleable_high_s_rejection(self) -> None:
        seed = bytes.fromhex("9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60")
        expected_pub = bytes.fromhex("d75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a")
        expected_sig = bytes.fromhex(
            "e5564300c360ac729086e2cc806e828a84877f1eb8e5d974d873e06522490155"
            "5fb8821590a33bacc61e39701cf9b46bd25bf5f0595bbe24655141438e7a100b"
        )
        pub = SPLICER.ed25519_public_key_from_seed(seed)
        sig = SPLICER.ed25519_sign(seed, b"")
        self.assertEqual(pub, expected_pub)
        self.assertEqual(sig, expected_sig)
        self.assertTrue(SPLICER.ed25519_verify(pub, b"", sig, enforce_low_s=True))

        s_orig = int.from_bytes(sig[32:64], "little")
        s_high = s_orig + SPLICER._ED_L
        malleable_sig = sig[:32] + s_high.to_bytes(32, "little")
        self.assertFalse(SPLICER.is_canonical_ed25519_low_s(malleable_sig))
        self.assertFalse(SPLICER.ed25519_verify(pub, b"", malleable_sig, enforce_low_s=True))

    def test_02_n1000_binary_split_depths_and_euler_frontier_conservation(self) -> None:
        n = 1000
        payloads = [SPLICER.deterministic_agent_payload(SPLICER.DEFAULT_SEED, i) for i in range(n)]
        cnt = SPLICER.HashOpCounter()
        leaves = [SPLICER.merkle_leaf_hash(p, cnt) for p in payloads]
        tree = SPLICER.build_binary_split_merkle_tree(leaves, cnt)

        self.assertEqual(cnt.sha256_leaf, 1000)
        self.assertEqual(cnt.sha256_internal, 999)
        self.assertEqual(
            tree.root.hex(),
            "8cddf31f1751897ecb683352db5ce3dd857a358ded659529fba75bc934d691ec",
        )

        depths = [len(SPLICER.derive_expected_sides_bottom_up(n, i)) for i in range(n)]
        self.assertEqual(depths.count(10), 992)
        self.assertEqual(depths.count(8), 8)
        self.assertEqual(sum(depths), 9984)
        self.assertTrue(all(d == 8 for d in depths[992:]))

        key_seed = b"\x42" * 32
        pub = SPLICER.ed25519_public_key_from_seed(key_seed)
        sth = SPLICER.build_sth_payload(n, tree.root)
        sig = SPLICER.ed25519_sign(key_seed, sth)

        subsets = [
            [0],
            [999],
            list(range(0, 1000, 125)),
            list(range(0, 512)),
            list(range(0, 1000, 2)),
            list(range(1000)),
        ]
        for sub in subsets:
            aux = SPLICER.build_compact_multiproof(tree, sub)
            vc = SPLICER.HashOpCounter()
            ok, reason = SPLICER.verify_multiproof_dag(
                pub_key32=pub,
                sth_sig64=sig,
                expected_tree_size=n,
                claimed_tree_size=n,
                root32=tree.root,
                sorted_indices=sub,
                payloads_by_pos=[payloads[i] for i in sub],
                aux_hashes=aux,
                counter=vc,
            )
            self.assertTrue(ok, reason)
            self.assertEqual(vc.ed25519_verify, 1)
            self.assertEqual(vc.sha256_internal + 1, len(sub) + len(aux))

    def test_03_multiproof_adversarial_tamper_rejections(self) -> None:
        n = 64
        payloads = [SPLICER.deterministic_agent_payload("adv-seed", i) for i in range(n)]
        leaves = [SPLICER.merkle_leaf_hash(p) for p in payloads]
        tree = SPLICER.build_binary_split_merkle_tree(leaves)
        key_seed = b"\x11" * 32
        pub = SPLICER.ed25519_public_key_from_seed(key_seed)
        sig = SPLICER.ed25519_sign(key_seed, SPLICER.build_sth_payload(n, tree.root))
        sub = [0, 7, 19, 63]
        aux = SPLICER.build_compact_multiproof(tree, sub)

        ok_sz, r_sz = SPLICER.verify_multiproof_dag(
            pub_key32=pub,
            sth_sig64=sig,
            expected_tree_size=n,
            claimed_tree_size=n + 4,
            root32=tree.root,
            sorted_indices=sub,
            payloads_by_pos=[payloads[i] for i in sub],
            aux_hashes=aux,
        )
        self.assertFalse(ok_sz)
        self.assertEqual(r_sz, "STH_TREE_SIZE_MISMATCH")

        ok_tr, r_tr = SPLICER.verify_multiproof_dag(
            pub_key32=pub,
            sth_sig64=sig,
            expected_tree_size=n,
            claimed_tree_size=n,
            root32=tree.root,
            sorted_indices=sub,
            payloads_by_pos=[payloads[i] for i in sub],
            aux_hashes=aux + [b"\x00" * 32],
        )
        self.assertFalse(ok_tr)
        self.assertEqual(r_tr, "AUX_PROOF_TRAILING_BYTES")

        ok_dup, r_dup = SPLICER.verify_multiproof_dag(
            pub_key32=pub,
            sth_sig64=sig,
            expected_tree_size=n,
            claimed_tree_size=n,
            root32=tree.root,
            sorted_indices=[0, 7, 7, 63],
            payloads_by_pos=[payloads[0], payloads[7], payloads[7], payloads[63]],
            aux_hashes=aux,
        )
        self.assertFalse(ok_dup)
        self.assertEqual(r_dup, "NON_STRICT_SORTED_INDICES")

    def test_04_vendi_diversity_and_iai_pure_ast_co_names_zero(self) -> None:
        rep = SPLICER.evaluate_vendi_and_iai_guard_ablation(valid_trials=1000)
        vd = rep["vendi_diversity"]
        self.assertAlmostEqual(vd["vs1_homogeneous_bitflip_8"], 1.0, places=5)
        self.assertAlmostEqual(vd["vs1_naive_5family"], 5.0, places=5)
        self.assertAlmostEqual(vd["vs1_orthogonal_8family"], 8.0, places=5)

        iai = rep["iai_ast_splicer"]
        self.assertEqual(iai["incumbent_co_names"], [])
        self.assertEqual(iai["donor_co_names"], [])
        self.assertEqual(iai["spliced_co_names"], [])
        self.assertEqual(iai["incumbent_recall"], "5/8")
        self.assertEqual(iai["spliced_recall"], "8/8")
        self.assertEqual(iai["false_positives_spliced"], 0)

    def test_05_cross_runtime_webcrypto_parity_and_kural3_hygiene(self) -> None:
        js_candidates = [
            SPLICER_PATH.parent / "k4_vendi_webcrypto_merkle_ed25519_dag_vitrin.js",
            pathlib.Path(__file__).resolve().parent / "k4_vendi_webcrypto_merkle_ed25519_dag_vitrin.js",
        ]
        js_path = next((p for p in js_candidates if p.is_file()), None)
        self.assertIsNotNone(js_path)
        assert js_path is not None

        for p in (SPLICER_PATH, js_path, pathlib.Path(__file__).resolve()):
            self.assertEqual(p.read_bytes().count(36), 0, f"chr(36) found in {p}")

        suite = SPLICER.run_python_merkle_ed25519_suite(agent_count=1000, js_script_path=js_path)
        self.assertEqual(suite["cost_usd"], "0.0000 USD")
        self.assertTrue(suite["dag_coalesced_ok"])
        self.assertEqual(suite["dag_internal_hashes_1000"], 999)
        self.assertTrue(all(row["euler_frontier_identity_holds"] for row in suite["batch_scaling"]))
        wc = suite["webcrypto_cross_runtime_parity"]
        if shutil.which("node") is not None:
            self.assertTrue(wc["checked"])
            self.assertTrue(wc["root_hash_bit_exact"])
            self.assertTrue(wc["leaf_0_bit_exact"])
            self.assertTrue(wc["leaf_999_bit_exact"])
            self.assertTrue(wc["proof_999_bit_exact"])
            self.assertTrue(wc["py_verifies_webcrypto_root_sig"])
            self.assertTrue(wc["py_verifies_webcrypto_sth_sig"])


if __name__ == "__main__":
    unittest.main()
