# SPDX-License-Identifier: MIT
import unittest

from tools.konu4_bfv_av321_and_w5_obstruction import (
    SURGICAL_G4_WITNESSES,
    W5_CANONICAL_61_ORBITS,
    build_block_k_root_certificate,
    inflate_template,
    is_impossible_by_2chain_minkowski,
    proper_divisors,
    run_all,
    verify_avoids_321_and_permutation,
    verify_explicit_k_root_partition,
)


class TestKonu4BfvAv321AndW5Obstruction(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.result = run_all(live_oeis=False)

    def test_av321_exact_census_1_to_100(self) -> None:
        av = self.result["av321"]
        self.assertEqual(av["total_sn_profiles"], 712)
        self.assertEqual(av["total_realized_av321"], 700)
        self.assertEqual(av["blocked_rigidity_count"], 10)
        self.assertEqual(av["blocked_minkowski_count"], 2)
        self.assertEqual(av["gap_dims_le_100"], [30, 42, 60, 66, 70, 78, 84, 90])

    def test_key_three_way_separations(self) -> None:
        r_av = self.result["av321"]["r_av321_1_to_100"]
        r_sn = self.result["av321"]["r_sn_1_to_100"]
        # First divergence at n = 30: r_Av321(30) = 16 < 17 = r(30) < 18 = u(30)
        self.assertEqual(r_av[:29], r_sn[:29])
        self.assertEqual((r_av[29], r_sn[29]), (16, 17))
        self.assertEqual((r_av[41], r_sn[41]), (16, 17))
        self.assertEqual((r_av[59], r_sn[59]), (42, 44))
        self.assertEqual((r_av[83], r_sn[83]), (41, 43))
        self.assertEqual((r_av[89], r_sn[89]), (40, 43))

    def test_catalan_bruteforce_n1_to_10(self) -> None:
        # Sum of Catalan numbers C_1 + ... + C_10 = 1+2+5+14+42+132+429+1430+4862+16796 = 23713
        self.assertEqual(self.result["catalan_bruteforce_perms_checked_n1_10"], 23713)

    def test_all_13_surgical_g4_witnesses(self) -> None:
        self.assertEqual(len(SURGICAL_G4_WITNESSES), 13)
        for (n, prof), (sig, sz) in SURGICAL_G4_WITNESSES.items():
            pi = inflate_template(sig, sz)
            self.assertEqual(len(pi), n)
            verify_avoids_321_and_permutation(pi)
            for k in prof:
                cert = build_block_k_root_certificate(sig, sz, k)
                verify_explicit_k_root_partition(pi, k, cert)

    def test_two_prime_factor_separation_at_108(self) -> None:
        divs108 = proper_divisors(108)
        self.assertTrue(is_impossible_by_2chain_minkowski(108, (4, 12, 18, 36, 54), divs108))

    def test_w5_orbits_and_k44_counterexample(self) -> None:
        w5 = self.result["w5_and_k44"]
        self.assertEqual(len(W5_CANONICAL_61_ORBITS), 61)
        self.assertEqual(w5["w5_canonical_orbits"], 61)
        self.assertEqual(w5["w5_full_exception_triples"], 4310)
        self.assertEqual(w5["w5_total_triples"], 50100050)
        self.assertEqual(w5["k44_valid_matrices"], 0)


if __name__ == "__main__":
    unittest.main()
