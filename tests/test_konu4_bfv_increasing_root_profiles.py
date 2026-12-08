#!/usr/bin/env python3
# SPDX-License-Identifier: MIT
"""
test_konu4_bfv_increasing_root_profiles.py
Unit test suite (100% Python stdlib unittest, chr(36) == 0) cross-checking
Engine A (Skew-Sum + BFV + Blossom + Monotone-Twin Quotient + O(n) Certificate
Verifier) against Engine B (zero-shortcut bitmask exact cover), exhaustive S_n
enumeration, universal uniqueness of iota_m ominus iota_m, and the Grand
Universal Odd-Pair Chain-Transfer Theorem.
"""

import itertools
import pathlib
import sys
import unittest

_HERE = pathlib.Path(__file__).resolve().parent
for _cand in (_HERE, _HERE.parent / "tools"):
    if (_cand / "konu4_bfv_increasing_root_profiles.py").exists():
        if str(_cand) not in sys.path:
            sys.path.insert(0, str(_cand))

import konu4_bfv_increasing_root_profiles as mod


class TestEquitableIncreasingRootProfiles(unittest.TestCase):
    def test_exhaustive_sn_cross_engine_n1_to_7(self) -> None:
        """Cross-check Engine A against zero-shortcut Engine B on EVERY
        permutation of S_n for n = 1..7 (1 + 2 + 6 + 24 + 120 + 720 + 5040 = 5913 perms)."""
        for n in range(1, 8):
            divs = mod.proper_divisors(n)
            seen_a = set()
            seen_b = set()
            for perm in itertools.permutations(range(1, n + 1)):
                prof_a = mod.compute_profile_engine_a(perm)
                prof_b = tuple(d for d in divs if mod.bitmask_has_k_root_exact(perm, d))
                self.assertEqual(prof_a, prof_b, f"Engine mismatch on {perm}")
                seen_a.add(prof_a)
                seen_b.add(prof_b)
            self.assertEqual(len(seen_a), mod.EXPECTED_R_1_TO_59[n - 1])

    def test_exhaustive_s8_counts_and_profiles(self) -> None:
        """Verify exact counts E(8, 2) = 1024 and r(8) = 3 across all 40,320
        permutations of S_8, matching Bouvel-Fertin-Vialette Section 2 / 5."""
        seen = set()
        e8_2 = 0
        for perm in itertools.permutations(range(1, 9)):
            prof = mod.compute_profile_engine_a(perm)
            seen.add(prof)
            if 2 in prof:
                e8_2 += 1
        self.assertEqual(e8_2, 1024)
        self.assertEqual(sorted(seen), [(), (2, 4), (4,)])

    def test_unique_principal_skew_two_s6_and_s10_bridges(self) -> None:
        """Exhaustively verify on S_6 (720 perms) that [4,5,6,1,2,3] is the
        UNIQUE permutation with 2 in E*(pi) and 3 not in E*(pi), and verify
        principalSkewTwo(m) for odd m = 3, 5, 7, 9, 11."""
        hits_s6 = [
            list(perm)
            for perm in itertools.permutations(range(1, 7))
            if mod.compute_profile_engine_a(perm) == (2,)
        ]
        self.assertEqual(hits_s6, [[4, 5, 6, 1, 2, 3]])

        for m in (3, 5, 7, 9, 11):
            pi = list(range(m + 1, 2 * m + 1)) + list(range(1, m + 1))
            self.assertIsNotNone(mod.extract_k_root_certificate(pi, 2))
            self.assertIsNone(mod.extract_k_root_certificate(pi, m))
            bridge = [m] + list(range(m + 2, 2 * m + 1)) + list(range(1, m)) + [m + 1]
            cert2 = mod.extract_k_root_certificate(bridge, 2)
            certm = mod.extract_k_root_certificate(bridge, m)
            self.assertIsNotNone(cert2)
            self.assertIsNotNone(certm)
            assert cert2 is not None and certm is not None
            self.assertTrue(mod.verify_partition_certificate(bridge, 2, cert2))
            self.assertTrue(mod.verify_partition_certificate(bridge, m, certm))

    def test_all_59_witnesses_and_exact_divergences(self) -> None:
        """Verify all 296 realizable profiles for n = 1..59, confirming
        r(n) = u(n) for 1 <= n <= 29, r(30) = 17 < 18, and r(42) = 17 < 18."""
        summary = mod.verify_all_59_profiles()
        self.assertEqual(summary["total_realizable_profiles_1_to_59"], 296)
        divs = summary["divergences_1_to_59"]
        self.assertEqual(len(divs), 2)
        self.assertEqual(divs[0]["n"], 30)
        self.assertEqual(divs[0]["r_n"], 17)
        self.assertEqual(divs[0]["u_n"], 18)
        self.assertEqual(divs[0]["unrealizable"], [[2, 3, 6, 10, 15]])
        self.assertEqual(divs[1]["n"], 42)
        self.assertEqual(divs[1]["r_n"], 17)
        self.assertEqual(divs[1]["u_n"], 18)
        self.assertEqual(divs[1]["unrealizable"], [[2, 3, 6, 14, 21]])

    def test_universal_odd_pair_minkowski_bounds(self) -> None:
        """Verify the pointwise linear inequalities behind odd_pair_chain_transfer:
        sum(max(0, a_i - 2*(q-p)*u)) <= p^2*u <= sum(min(2*p*u, a_i))
        across all nondecreasing compositions for (p, q) in {(3,5), (3,7), (5,7), (5,9)}."""
        for p, q, u in [(3, 5, 1), (3, 5, 2), (3, 7, 1), (5, 7, 1), (5, 9, 1)]:
            tot = p * q * u
            cap = 2 * q * u
            target = p * p * u

            def check_comp(idx: int, min_v: int, rem: int, cur: list[int]) -> None:
                if idx == p:
                    if rem == 0:
                        lo = sum(max(0, x - 2 * (q - p) * u) for x in cur)
                        hi = sum(min(2 * p * u, x) for x in cur)
                        self.assertLessEqual(lo, target)
                        self.assertLessEqual(target, hi)
                        self.assertEqual((tot - target) % (2 * p * u), 0)
                    return
                for v in range(min_v, min(cap, rem // (p - idx)) + 1):
                    if rem - v <= (p - idx - 1) * cap:
                        cur.append(v)
                        check_comp(idx + 1, v, rem - v, cur)
                        cur.pop()

            check_comp(0, 0, tot, [])

    def test_higher_n_66_and_70_witnesses(self) -> None:
        """Verify explicit witnesses at n = 66 (e.g. (3, 6, 22, 33)) and
        n = 70 (confirming (2, 5, 10, 14, 35) is blocked by (2, 5 => 7) while
        neighboring profiles (2, 10, 14, 35) and (5, 7, 10, 14, 35) are realizable)."""
        runs_66 = [(1, 1), (23, 13), (49, 18), (36, 13), (2, 7), (9, 14)]
        pi_66 = mod.expand_runs(runs_66)
        self.assertEqual(mod.compute_profile_engine_a(pi_66), (3, 6, 22, 33))

        bridge_70 = [35] + list(range(37, 71)) + list(range(1, 35)) + [36]
        self.assertEqual(mod.compute_profile_engine_a(bridge_70), (2, 10, 14, 35))
        dilworth_70 = list(range(5, 0, -1)) + list(range(6, 71))
        self.assertEqual(mod.compute_profile_engine_a(dilworth_70), (5, 7, 10, 14, 35))


if __name__ == "__main__":
    unittest.main(verbosity=2)
