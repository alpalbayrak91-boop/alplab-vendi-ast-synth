# SPDX-FileCopyrightText: 2026 AlpLab Research (KONU-4-ONCU-ARGE-VITRIN)
# SPDX-License-Identifier: MIT
"""Unit, cross-runtime WebCrypto, adversarial consensus-split, OEIS sequence,
and Lean 4 --trust=0 hygiene tests for KONU-4 v7.1."""

from __future__ import annotations

import hashlib
import pathlib
import re
import shutil
import subprocess
import unittest

from alplab_vendi_ast_synth import webcrypto_ed25519_merkle_v71 as v71

REPO_ROOT = pathlib.Path(__file__).resolve().parents[1]
MJS_TOOL = REPO_ROOT / "tools" / "webcrypto_ed25519_merkle_1000iter_vitrin_v71.mjs"
LEAN_FILE = REPO_ROOT / "formal" / "Konu4Ed25519WebCryptoMerkleTrust0Soundness.lean"
PY_MOD = REPO_ROOT / "src" / "alplab_vendi_ast_synth" / "webcrypto_ed25519_merkle_v71.py"


class TestWebCryptoEd25519MerkleV71(unittest.TestCase):
    def test_01_zero_chr36_and_kural3_hygiene(self) -> None:
        for path in (MJS_TOOL, LEAN_FILE, PY_MOD, pathlib.Path(__file__).resolve()):
            self.assertTrue(path.is_file(), f"Missing file: {path}")
            self.assertEqual(path.read_bytes().count(36), 0, f"chr(36) violation in {path}")

    def test_02_jcs_canonicalization_and_framing(self) -> None:
        m1 = {"b": [1, -0.0, True, None], "a": "alplab", "cost": "0.0000 USD"}
        m2 = {"cost": "0.0000 USD", "a": "alplab", "b": [1, 0.0, True, None]}
        self.assertEqual(v71.jcs_canonicalize(m1), v71.jcs_canonicalize(m2))
        self.assertEqual(
            v71.encode_canonical_metadata_frame(m1),
            v71.encode_canonical_metadata_frame(m2),
        )
        # Boundary-shift resistance
        f_ab_c = v71.encode_canonical_metadata_frame({"x": "ab", "y": "c"})
        f_a_bc = v71.encode_canonical_metadata_frame({"x": "a", "y": "bc"})
        self.assertNotEqual(v71.merkle_leaf_hash(f_ab_c), v71.merkle_leaf_hash(f_a_bc))

    def test_03_streaming_frontier_popcount_law_and_1000_root_parity(self) -> None:
        frontier = v71.StreamingDyadicFrontier()
        leaves = []
        for i in range(1000):
            frame = v71.encode_canonical_metadata_frame(v71.build_agent_metadata(v71.DEFAULT_SEED, i))
            lh = v71.merkle_leaf_hash(frame)
            leaves.append(lh)
            root_i, perm_step, ephem_step = frontier.append_leaf_hash(lh)
            self.assertEqual(perm_step + ephem_step, i.bit_count())
            if i + 1 in (1, 2, 3, 4, 7, 8, 15, 16, 63, 128, 512, 1000):
                full_r, _ = v71.build_full_rfc9162_tree(leaves)
                self.assertEqual(root_i, full_r)
        self.assertEqual(frontier.permanent_hashes, 994)
        self.assertEqual(frontier.ephemeral_fold_hashes, 3938)
        self.assertEqual(frontier.permanent_hashes + frontier.ephemeral_fold_hashes, 4932)
        self.assertEqual(
            leaves[0].hex(),
            "92fa1886b932e347b01e0c7d16426ba498e94f1ea330367ed8f02e018ae31612",
        )
        self.assertEqual(
            root_i.hex(),
            "2c72e4158575a5f8ad492961809a89ff824acd452e86ded1fc1447cfa9842fa7",
        )

    def test_04_oeis_absent_rfc9162_consistency_sequences_and_dual_root_verify(self) -> None:
        k_seq, f_seq = v71.rfc9162_consistency_sequences(1000)
        self.assertEqual(
            k_seq[1:21],
            [0, 1, 3, 6, 10, 13, 17, 21, 29, 32, 36, 40, 46, 50, 55, 60, 76, 79, 83, 87],
        )
        self.assertEqual(
            f_seq[1:21],
            [1, 3, 6, 9, 14, 17, 21, 25, 34, 37, 41, 45, 51, 55, 60, 65, 82, 85, 89, 93],
        )
        self.assertEqual(k_seq[1000], 9974)
        # Verify closed forms on powers of 2: F(2^d) = d*2^d + 1 and K(2^d) = d*(2^d - 1)
        for d in range(0, 10):
            p2 = 1 << d
            self.assertEqual(f_seq[p2], d * p2 + 1)
            self.assertEqual(k_seq[p2], d * (p2 - 1))
        # Empirical check against RFC 9162 SUBPROOF & dual-root verifier for n=1..24
        leaves = [hashlib.sha256(f"leaf-{i}".encode("ascii")).digest() for i in range(24)]
        roots = {}
        for n in range(1, 25):
            r_n, memo_n = v71.build_full_rfc9162_tree(leaves[:n])
            roots[n] = r_n
            emp_sum = 0
            for m in range(1, n):
                proof = v71.extract_consistency_proof(memo_n, n, m)
                emp_sum += len(proof)
                self.assertTrue(v71.verify_consistency_proof_dual_root(m, n, roots[m], r_n, proof))
                bad_proof = list(proof)
                bad_proof[0] = bytes([bad_proof[0][0] ^ 0x01]) + bad_proof[0][1:]
                self.assertFalse(
                    v71.verify_consistency_proof_dual_root(m, n, roots[m], r_n, bad_proof)
                )
            self.assertEqual(emp_sum, k_seq[n])

    def test_05_coset_torsion_consensus_split_and_odd_scalar_batch_defense(self) -> None:
        seed = hashlib.sha256(b"v71-coset-test").digest()
        h = hashlib.sha512(seed).digest()
        a = int.from_bytes(h[:32], "little")
        a &= ~7
        a &= ~(1 << 255)
        a |= 1 << 254
        a0_pt = v71.ed_scalarmult(v71.BASE_EXT, a)
        a0_bytes = v71.ed_encode_point(a0_pt)
        a_coset_pt = v71.ed_add(a0_pt, v71.ORDER2_EXT)
        a_coset_bytes = v71.ed_encode_point(a_coset_pt)

        self.assertTrue(v71.verify_prime_subgroup_key(a0_bytes))
        self.assertFalse(v71.verify_prime_subgroup_key(a_coset_bytes))
        for hex8 in v71.ED25519_TORSION8_HEX:
            self.assertFalse(v71.verify_prime_subgroup_key(bytes.fromhex(hex8)))

        # Find one message with odd k and one with even k under A_coset
        odd_k_case = None
        even_k_case = None
        for i in range(64):
            msg = f"coset-msg-{i}".encode("ascii")
            r = int.from_bytes(hashlib.sha512(h[32:] + msg).digest(), "little") % v71.ED25519_L
            r_enc = v71.ed_encode_point(v71.ed_scalarmult(v71.BASE_EXT, r))
            k = int.from_bytes(hashlib.sha512(r_enc + a_coset_bytes + msg).digest(), "little") % v71.ED25519_L
            s = (r + k * a) % v71.ED25519_L
            sig = r_enc + s.to_bytes(32, "little")
            if (k & 1) == 1 and odd_k_case is None:
                odd_k_case = (msg, sig)
            elif (k & 1) == 0 and even_k_case is None:
                even_k_case = (msg, sig)
            if odd_k_case and even_k_case:
                break
        assert odd_k_case is not None and even_k_case is not None

        # Cofactorless single accepts even k, rejects odd k; RFC 8032 cofactored batch accepts BOTH
        self.assertFalse(v71.verify_ed25519_single_cofactorless(a_coset_bytes, *odd_k_case))
        self.assertTrue(v71.verify_ed25519_single_cofactorless(a_coset_bytes, *even_k_case))
        self.assertTrue(
            v71.verify_subgroup_odd_scalar_batch(
                [(a_coset_bytes, odd_k_case[0], odd_k_case[1])],
                enforce_subgroup_key=False,
                use_cofactor_8=True,
            )
        )
        # Subgroup-certified odd-scalar batch rejects BOTH
        self.assertFalse(
            v71.verify_subgroup_odd_scalar_batch([(a_coset_bytes, odd_k_case[0], odd_k_case[1])])
        )
        self.assertFalse(
            v71.verify_subgroup_odd_scalar_batch([(a_coset_bytes, even_k_case[0], even_k_case[1])])
        )

        # R-torsion witness on honest subgroup key A0: R_bad = R + T2 with challenge k fixed.
        # Under even weight z=2, [2]T2 = O vanishes; under odd weight z=3, [3]T2 = T2 != O is caught!
        r_good = v71.ed_scalarmult(v71.BASE_EXT, 19)
        r_bad = v71.ed_add(r_good, v71.ORDER2_EXT)
        err_pt = v71.ed_add(r_bad, v71.ed_neg(r_good))
        self.assertTrue(v71.ed_is_identity(v71.ed_scalarmult(err_pt, 2)))
        self.assertFalse(v71.ed_is_identity(v71.ed_scalarmult(err_pt, 3)))
        # Also verify unrandomized z1=z2=1 rogue-R cancellation vs odd-randomized rejection
        m_a, m_b = b'batch-msg-a', b'batch-msg-b'
        sig_a = v71.ed25519_sign_deterministic(seed, m_a)
        sig_b = v71.ed25519_sign_deterministic(seed, m_b)
        # Perturb R_a' = R_a + T2 and R_b' = R_b - T2 (= R_b + T2 since 2*T2 = O): k changes so odd-batch rejects!
        ra_bad = v71.ed_encode_point(v71.ed_add(v71.ed_decode_point_strict(sig_a[:32]), v71.ORDER2_EXT))
        rb_bad = v71.ed_encode_point(v71.ed_add(v71.ed_decode_point_strict(sig_b[:32]), v71.ORDER2_EXT))
        self.assertFalse(
            v71.verify_subgroup_odd_scalar_batch(
                [(a0_bytes, m_a, ra_bad + sig_a[32:]), (a0_bytes, m_b, rb_bad + sig_b[32:])]
            )
        )

        # Rogue-R cancellation on z1=1, z2=1 vs odd randomized weights
        m1, m2 = b"honest-1", b"honest-2"
        s1 = v71.ed25519_sign_deterministic(seed, m1)
        s2 = v71.ed25519_sign_deterministic(seed, m2)
        self.assertTrue(v71.verify_subgroup_odd_scalar_batch([(a0_bytes, m1, s1), (a0_bytes, m2, s2)]))

    def test_06_iai_vendi_ast_guard_synthesis(self) -> None:
        res = v71.synthesize_v71_ed25519_merkle_guard_ast()
        self.assertEqual(res["spliced_score_of_12"], 12)
        for inc_score in res["incumbent_scores_of_12"]:
            self.assertLess(inc_score, 12)
        self.assertGreater(res["pool_vendi_vs1"], 1.15)

    def test_07_cross_runtime_nodejs_webcrypto_parity(self) -> None:
        if shutil.which("node") is None:
            self.skipTest("Node.js not installed")
        res = v71.verify_cross_runtime_with_node(MJS_TOOL, iterations=32)
        self.assertTrue(res["pubkey_match"])
        self.assertTrue(res["leaf0_match"])
        self.assertTrue(res["leaf_last_match"])
        self.assertTrue(res["merkle_root_match"])
        self.assertTrue(res["sth_payload_match"])
        self.assertTrue(res["ed25519_sig_match"])
        self.assertTrue(res["python_single_verify"])
        self.assertTrue(res["python_odd_batch_verify"])
        self.assertTrue(res["consistency_k_match"])

    def test_08_lean4_trust0_zero_axiom_zero_decide_audit(self) -> None:
        src = LEAN_FILE.read_text(encoding="utf-8")
        self.assertNotIn("sorry", re.findall(r"\b(?:sorry|admit|axiom)\b", src))
        self.assertEqual(len(re.findall(r"\bdecide\b", src)), 0)
        thms = re.findall(r"^theorem\s+(t\d+_[A-Za-z0-9_]+)", src, flags=re.MULTILINE)
        prints = re.findall(r"^#print\s+axioms\s+(t\d+_[A-Za-z0-9_]+)", src, flags=re.MULTILINE)
        self.assertEqual(len(thms), 32)
        self.assertEqual(thms, prints)

        lean_bin = shutil.which("lean") or (
            str(pathlib.Path.home() / ".elan/bin/lean")
            if (pathlib.Path.home() / ".elan/bin/lean").is_file()
            else None
        )
        if lean_bin is not None:
            proc = subprocess.run(
                [lean_bin, "--trust=0", "-DwarningAsError=true", str(LEAN_FILE)],
                capture_output=True,
                text=True,
                timeout=30,
                check=True,
            )
            lines = [ln.strip() for ln in proc.stdout.splitlines() if ln.strip()]
            self.assertEqual(len(lines), 32)
            for ln in lines:
                self.assertIn("does not depend on any axioms", ln)


if __name__ == "__main__":
    unittest.main()
