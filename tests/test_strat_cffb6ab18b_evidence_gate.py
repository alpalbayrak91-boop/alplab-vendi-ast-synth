#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
import pathlib
import sys
import tempfile
import unittest

_HERE = pathlib.Path(__file__).resolve().parent
for _cand in (
    _HERE.parent / 'tools',
    _HERE.parent / 'artefakt' / 'tools',
    pathlib.Path('/home/alp/workspace/agent-hub/projects/github/alplab-vendi-ast-synth/tools'),
):
    if _cand.is_dir() and str(_cand) not in sys.path:
        sys.path.insert(0, str(_cand))

import strat_cffb6ab18b_evidence_gate as gate  # noqa: E402


class TestStratCffb6ab18bEvidenceGate(unittest.TestCase):
    def _find_lean_dir(self) -> pathlib.Path:
        for cand in (
            _HERE.parent / 'lean',
            _HERE.parent / 'artefakt' / 'strat_cffb6ab18b' / 'lean',
            _HERE.parent / 'artefakt' / 'lean',
        ):
            if (cand / 'Erdos272FormalSkeleton.lean').is_file():
                return cand
        self.fail('Could not locate Lean formalization skeleton directory')

    def test_01_full_evidence_audit_and_theorem_counts(self) -> None:
        lean_dir = self._find_lean_dir()
        report = gate.run_full_evidence_audit(lean_dir)
        self.assertTrue(report['all_gate_checks_passed'])
        self.assertEqual(len(report['lean_skeletons']), 3)
        total_universal = sum(len(s['universal_theorems']) for s in report['lean_skeletons'])
        total_decide = sum(len(s['finite_decide_theorems']) for s in report['lean_skeletons'])
        total_sorry = sum(len(s['sorry_inventory']) for s in report['lean_skeletons'])
        self.assertEqual(total_universal, 25)
        self.assertEqual(total_decide, 9)
        self.assertEqual(total_sorry, 10)
        for s in report['lean_skeletons']:
            self.assertEqual(s['chr36_count'], 0)
            self.assertEqual(s['undisclosed_decide_violations'], [])
            self.assertFalse(s['claim_can_be_marked_fully_solved'])

    def test_02_undisclosed_decide_is_flagged(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            p = pathlib.Path(td) / 'BadDecide.lean'
            p.write_text(
                '-- Missing [FINITE_DECIDE] disclosure\n'
                'theorem sneaky_claim : 2 + 2 = 4 := by\n  decide\n',
                encoding='utf-8',
            )
            res = gate.audit_lean_skeleton_file(p)
            self.assertEqual(res['undisclosed_decide_violations'], ['sneaky_claim'])

    def test_03_zarankiewicz_non_isomorphic_witnesses_and_algebraic_closure(self) -> None:
        zar = gate.verify_zarankiewicz_3plane_witnesses()
        self.assertTrue(zar['witness_24x24_valid'])
        self.assertEqual(zar['witness_24x24_ones'], 240)
        self.assertEqual(zar['witness_24x24_3x3_plane_weights'], [[24, 40, 16], [16, 24, 40], [40, 16, 24]])
        self.assertTrue(zar['witness_23x24_valid'])
        self.assertEqual(zar['witness_23x24_ones'], 230)
        self.assertEqual(zar['witness_23x24_3x3_plane_weights'], [[24, 40, 16], [16, 24, 40], [35, 14, 21]])
        self.assertTrue(zar['witness_c12xc2_24x24_valid'])
        self.assertTrue(zar['witness_c12xc2_23x24_valid'])
        self.assertTrue(zar['legacy_bug_regression_verified'])
        self.assertTrue(zar['w234_a2_algebraic_excess_ge_48_verified'])
        self.assertTrue(zar['w233_r8_c8_mutual_exclusion_verified'])

    def test_04_erdos272_starred_nonstarred_and_chromatic_n6_n7(self) -> None:
        e272 = gate.verify_erdos272_witnesses_and_greedy_star()
        self.assertTrue(e272['strong_kernel_counterexamples_N3_N4_valid'])
        self.assertTrue(e272['hilton_milner_N3_to_N11_valid'])
        self.assertTrue(e272['szabo_starred_N5_to_N8_valid'])
        self.assertTrue(e272['greedy_chromatic_N6_all_within_C6_2'])
        self.assertTrue(e272['greedy_chromatic_N7_all_within_C7_2'])

    def test_05_erdos_gyarfas_g8538_farkas_and_agl29(self) -> None:
        eg64 = gate.verify_erdos_gyarfas_identities()
        self.assertTrue(eg64['h7_min_u_eq_2_and_min_vw_eq_3'])
        self.assertTrue(eg64['polacek_702_249H7_order_8538'])
        self.assertTrue(eg64['polacek_702_248H7_order_8546'])
        self.assertTrue(eg64['biggs_hoare_620_87H7_order_8604'])
        self.assertTrue(eg64['farkas_floors_7986_and_8060'])
        self.assertEqual(eg64['agl_1_29_simultaneous_nt4_nt6_feasible_count'], 0)


if __name__ == '__main__':
    unittest.main()
