# SPDX-FileCopyrightText: 2026 Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit and adversarial regression tests for KONU-4 / EYLEM-95146
`lean4_unary_whnf_bulkhead_guard`."""

from __future__ import annotations

import json
from pathlib import Path
import sys
import unittest

try:
    from alplab_vendi_ast_synth.lean4_unary_whnf_bulkhead_guard import (
        OUTCOME_COMPILE_ERROR,
        OUTCOME_NEGATIVE_QUARANTINE,
        OUTCOME_POSITIVE_CACHE,
        OUTCOME_TRANSIENT_RETRY,
        classify_lean_sandbox_outcome,
        compute_order2_vendi_score,
        scan_lean4_unary_whnf_hazards,
        strip_lean4_comments_and_strings,
        summarize_bulkhead_failure_vendi,
        synthesize_parametric_ceildiv_lemma,
    )
except ImportError:
    ROOT = Path(__file__).resolve().parents[1]
    if str(ROOT) not in sys.path:
        sys.path.insert(0, str(ROOT))
    from konu4.lean4_unary_whnf_bulkhead_guard import (  # type: ignore[no-redef]
        OUTCOME_COMPILE_ERROR,
        OUTCOME_NEGATIVE_QUARANTINE,
        OUTCOME_POSITIVE_CACHE,
        OUTCOME_TRANSIENT_RETRY,
        classify_lean_sandbox_outcome,
        compute_order2_vendi_score,
        scan_lean4_unary_whnf_hazards,
        strip_lean4_comments_and_strings,
        summarize_bulkhead_failure_vendi,
        synthesize_parametric_ceildiv_lemma,
    )


UNMODIFIED_TEG20_SNIPPET = """-- SPDX-FileCopyrightText: 2026 Alp Albayrak
set_option autoImplicit false
namespace DriftWatchTobitEbLitellmDec05Soundness
def ceilDivNat (num den : Nat) : Nat :=
  if den = 0 then 0 else (num + den - 1) / den
theorem teg20_rfc3339_nanosecond_delta_no_collision
    (createNs expireNs : Nat)
    (hPos : createNs < expireNs) :
    ceilDivNat (expireNs - createNs) 1000000000 ≥ 1 := by
  unfold ceilDivNat
  simp
  omega
end DriftWatchTobitEbLitellmDec05Soundness
"""

REPAIRED_TEG20_SNIPPET = """-- SPDX-FileCopyrightText: 2026 Alp Albayrak
set_option autoImplicit false
namespace DriftWatchTobitEbLitellmDec05Soundness
def ceilDivNat (num den : Nat) : Nat :=
  if den = 0 then 0 else (num + den - 1) / den
theorem ceilDivNat_pos {num den : Nat} (hNum : 1 ≤ num) (hDen : 1 ≤ den) :
    ceilDivNat num den ≥ 1 := by
  unfold ceilDivNat
  split
  · omega
  · exact Nat.div_pos (by omega) (by omega)
theorem teg20_rfc3339_nanosecond_delta_no_collision
    (createNs expireNs : Nat)
    (hPos : createNs < expireNs) :
    ceilDivNat (expireNs - createNs) 1000000000 ≥ 1 :=
  ceilDivNat_pos (by omega) (by omega)
end DriftWatchTobitEbLitellmDec05Soundness
"""

CLEAN_TEG19_21_22_SNIPPET = """
def inUtcWindowSecPure (startSec endSec curSec : Nat) : Bool :=
  if curSec ≥ 86400 ∨ endSec > 86400 ∨ startSec ≥ 86400 ∨ startSec = endSec then false
  else if startSec < endSec then Nat.ble startSec curSec && Nat.ble (curSec + 1) endSec
  else Nat.ble startSec curSec || Nat.ble (curSec + 1) endSec

theorem teg19_midnight_wrap_window_soundness
    (startSec endSec curSec : Nat) (hWrap : endSec < startSec)
    (hStart : startSec < 86400) (hCur : curSec < 86400) :
    inUtcWindowSecPure startSec endSec curSec = true ↔ (startSec ≤ curSec ∨ curSec < endSec) := by
  unfold inUtcWindowSecPure
  omega
"""


class TestLean4UnaryWhnfBulkheadGuard(unittest.TestCase):
    def test_01_catches_unmodified_teg20_unary_whnf_bomb(self) -> None:
        hazards = scan_lean4_unary_whnf_hazards(UNMODIFIED_TEG20_SNIPPET)
        self.assertEqual(len(hazards), 1)
        self.assertEqual(hazards[0].declaration, "teg20_rfc3339_nanosecond_delta_no_collision")
        self.assertEqual(hazards[0].pattern_kind, "UNFOLDED_CEILDIV_CONCRETE_DENOMINATOR")
        self.assertEqual(hazards[0].literal_value, 1_000_000_000)
        self.assertIn("ceilDivNat_pos", hazards[0].remediation)

    def test_02_accepts_repaired_parametric_teg20_and_teg19(self) -> None:
        self.assertEqual(scan_lean4_unary_whnf_hazards(REPAIRED_TEG20_SNIPPET), [])
        self.assertEqual(scan_lean4_unary_whnf_hazards(CLEAN_TEG19_21_22_SNIPPET), [])

    def test_03_catches_direct_symbolic_add_sub_and_nat_pred(self) -> None:
        direct_src = (
            "theorem bad_direct (x : Nat) : (x + 1_000_000 - 1) / 1_000_000 ≥ 0 := by\n"
            "  simp\n"
        )
        pred_src = (
            "theorem bad_pred (x : Nat) : Nat.pred (x + 50000) ≥ 0 := by\n"
            "  omega\n"
        )
        h1 = scan_lean4_unary_whnf_hazards(direct_src)
        h2 = scan_lean4_unary_whnf_hazards(pred_src)
        self.assertEqual(len(h1), 1)
        self.assertEqual(h1[0].pattern_kind, "DIRECT_SYMBOLIC_ADD_SUB_LITERAL")
        self.assertEqual(h1[0].literal_value, 1_000_000)
        self.assertEqual(len(h2), 1)
        self.assertEqual(h2[0].pattern_kind, "NAT_PRED_SYMBOLIC_ADD_LITERAL")
        self.assertEqual(h2[0].literal_value, 50_000)

    def test_04_nested_block_comments_and_strings_do_not_false_positive(self) -> None:
        commented = (
            "/- outer /- nested\n"
            + UNMODIFIED_TEG20_SNIPPET
            + "-/ still comment -/\n"
            + 'def msg : String := "(x + 1000000000 - 1)"\n'
            + "theorem safe_thm (n : Nat) : n = n := by rfl\n"
        )
        stripped = strip_lean4_comments_and_strings(commented)
        self.assertNotIn("1000000000", stripped)
        self.assertEqual(scan_lean4_unary_whnf_hazards(commented), [])

    def test_05_mesgul_oom137_and_timed_out_never_poison_positive_cache(self) -> None:
        mesgul_env = json.dumps(
            {
                "content": [
                    {
                        "type": "text",
                        "text": json.dumps(
                            {
                                "durum": "MESGUL",
                                "mesaj": "Baska bir Lean derlemesi suruyor; 2 dk sonra tekrar dene.",
                            }
                        ),
                    }
                ],
                "isError": False,
            }
        )
        oom_env = json.dumps(
            {
                "content": [
                    {
                        "type": "text",
                        "text": json.dumps(
                            {"exit_code": 137, "stdout": "", "stderr": "", "timed_out": False}
                        ),
                    }
                ],
                "isError": False,
            }
        )
        sigkill_env = json.dumps(
            {
                "content": [
                    {
                        "type": "text",
                        "text": json.dumps(
                            {"exit_code": -9, "stdout": "", "stderr": "", "timed_out": True}
                        ),
                    }
                ],
                "isError": False,
            }
        )
        shed_env = json.dumps(
            {
                "content": [
                    {
                        "type": "text",
                        "text": "Error executing tool sandbox_lean: BULKHEAD_SHED_503 [LANE_HEAVY_SANDBOX]",
                    }
                ],
                "isError": True,
            }
        )

        d_mesgul = classify_lean_sandbox_outcome(mesgul_env, 15)
        self.assertEqual(d_mesgul.outcome, OUTCOME_TRANSIENT_RETRY)
        self.assertFalse(d_mesgul.is_positive_cacheable)
        self.assertFalse(d_mesgul.is_negative_quarantine)

        d_oom = classify_lean_sandbox_outcome(oom_env, 120_000)
        self.assertEqual(d_oom.outcome, OUTCOME_NEGATIVE_QUARANTINE)
        self.assertFalse(d_oom.is_positive_cacheable)
        self.assertTrue(d_oom.is_negative_quarantine)
        self.assertEqual(d_oom.exit_code, 137)

        d_sigkill = classify_lean_sandbox_outcome(sigkill_env, 120_000)
        self.assertEqual(d_sigkill.outcome, OUTCOME_NEGATIVE_QUARANTINE)
        self.assertFalse(d_sigkill.is_positive_cacheable)
        self.assertTrue(d_sigkill.is_negative_quarantine)

        d_shed = classify_lean_sandbox_outcome(shed_env, 250)
        self.assertEqual(d_shed.outcome, OUTCOME_TRANSIENT_RETRY)
        self.assertFalse(d_shed.is_positive_cacheable)

    def test_06_clean_zero_exit_and_deterministic_compile_error_separated(self) -> None:
        ok_env = json.dumps(
            {
                "content": [
                    {
                        "type": "text",
                        "text": json.dumps(
                            {
                                "exit_code": 0,
                                "stdout": "depends on axioms: [propext]",
                                "stderr": "",
                                "timed_out": False,
                            }
                        ),
                    }
                ],
                "isError": False,
            }
        )
        err_env = json.dumps(
            {
                "content": [
                    {
                        "type": "text",
                        "text": json.dumps(
                            {
                                "exit_code": 1,
                                "stdout": "/tmp/Job.lean:12:4: error: unsolved goals",
                                "stderr": "",
                                "timed_out": False,
                            }
                        ),
                    }
                ],
                "isError": False,
            }
        )
        d_ok = classify_lean_sandbox_outcome(ok_env, 1500)
        self.assertEqual(d_ok.outcome, OUTCOME_POSITIVE_CACHE)
        self.assertTrue(d_ok.is_positive_cacheable)
        self.assertFalse(d_ok.is_negative_quarantine)

        d_err = classify_lean_sandbox_outcome(err_env, 1500)
        self.assertEqual(d_err.outcome, OUTCOME_COMPILE_ERROR)
        self.assertFalse(d_err.is_positive_cacheable)
        self.assertFalse(d_err.is_negative_quarantine)
        self.assertEqual(d_err.exit_code, 1)

    def test_07_synthesizer_and_vendi_failure_diversity_bounds(self) -> None:
        lemma = synthesize_parametric_ceildiv_lemma("ceilDivNat")
        self.assertIn("theorem ceilDivNat_pos", lemma)
        self.assertIn("Nat.div_pos", lemma)
        with self.assertRaises(ValueError):
            synthesize_parametric_ceildiv_lemma("bad-name!")

        # Identical vectors -> VS_2 = 1.0; orthogonal basis -> VS_2 = K
        self.assertAlmostEqual(compute_order2_vendi_score([[1.0, 0.0], [2.0, 0.0]]), 1.0, places=6)
        self.assertAlmostEqual(compute_order2_vendi_score([[1.0, 0.0], [0.0, 1.0]]), 2.0, places=6)

        summary = summarize_bulkhead_failure_vendi(
            {
                "PURE_INIT_SLOT_BUSY": 161,
                "HEAVY_SANDBOX_SHED_503": 168,
                "GLOBAL_FLOCK_MESGUL": 1008,
                "UNARY_WHNF_OOM_137": 17,
                "SIGKILL_TIMEOUT_NEG9": 197,
                "MATHLIB_PREFLIGHT_GUARD": 47,
            }
        )
        self.assertEqual(summary["active_modes"], 6.0)
        self.assertGreater(summary["vendi_q2"], 5.2)
        self.assertLessEqual(summary["vendi_q2"], 6.0)

    def test_08_zero_chr36_hygiene(self) -> None:
        this_file = Path(__file__).read_bytes()
        self.assertEqual(this_file.count(36), 0)


if __name__ == "__main__":
    unittest.main()
