# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Unit, Vendi-AST diversity, and Lean-certificate parity tests for
`setcover_r5_c3_carry_verifier` and `formal/SetCoverR5C3CarryAndTrifurcation.lean`.
"""

from __future__ import annotations

import ast
import inspect
from pathlib import Path
import sys
import tempfile
import unittest

REPO_ROOT = Path(__file__).resolve().parents[1]
SRC_DIR = REPO_ROOT / "src"
if str(SRC_DIR) not in sys.path:
    sys.path.insert(0, str(SRC_DIR))

from alplab_vendi_ast_synth import setcover_r5_c3_carry_verifier as mod


class TestSetCoverR5C3CarryVerifier(unittest.TestCase):
    def test_01_four_engines_exact_agreement_h0_to_h12(self) -> None:
        for h in range(0, 13):
            a = mod.rank_primal_bitmask_gf2(h, 5)
            b = mod.rank_zeta_lucas_gf2(h, 5)
            c = mod.rank_c3_carry_module(h, 5)
            d = mod.rank_r5_closed_form(h)
            self.assertEqual(a, b, f"A!=B at h={h}")
            self.assertEqual(b, c, f"B!=C at h={h}")
            self.assertEqual(c, d, f"C!=D at h={h}")

    def test_02_candidate_terms_h5_to_h16_and_h17_and_trifurcation(self) -> None:
        h5_16 = tuple(mod.rank_c3_carry_module(h, 5) for h in range(5, 17))
        self.assertEqual(h5_16, (1, 2, 8, 16, 46, 92, 232, 464, 1094, 2188, 4960, 9920))
        self.assertEqual(mod.rank_c3_carry_module(17, 5), 21932)
        self.assertEqual(mod.rank_r5_closed_form(17), 21932)

        tri = mod.verify_trifurcation_at_ninth_term()
        self.assertEqual(tri["shared_odd_prefix_n3_to_n6"], [1, 8, 46, 232])
        self.assertEqual(tri["ninth_term_r4_h12"], 1092)
        self.assertEqual(tri["fifth_odd_a182542_n7"], 1093)
        self.assertEqual(tri["ninth_term_r5_h13"], 1094)
        self.assertEqual(mod.rank_primal_bitmask_gf2(12, 4), 1092)

    def test_03_c3_closed_form_and_order9_recurrence_to_h60(self) -> None:
        rec = mod.rank_r5_recurrence_sequence(60)
        self.assertEqual(len(rec), 56)
        for h in range(5, 61):
            c_val = mod.rank_c3_carry_module(h, 5)
            cf_val = mod.rank_r5_closed_form(h)
            r_val = rec[h - 5]
            self.assertEqual(c_val, cf_val, f"C3!=CF at h={h}")
            self.assertEqual(cf_val, r_val, f"CF!=Rec at h={h}")
            if h % 2 == 0:
                self.assertEqual(cf_val, 2 * mod.rank_r5_closed_form(h - 1))
            self.assertLessEqual(cf_val, mod.chen_mao_zhang_lemma65_upper_bound(h, 5))

    def test_04_konu4_vendi_vs2_ast_selector_rejects_alpha_clones(self) -> None:
        src_primal = inspect.getsource(mod.rank_primal_bitmask_gf2)
        src_clone_a = src_primal.replace("t_mask", "alpha_t").replace("s_mask", "beta_s").replace("pivot", "msb_col")
        src_clone_b = src_primal.replace("t_mask", "u_outer").replace("s_mask", "v_inner").replace("basis", "echelon")
        src_c3 = inspect.getsource(mod._decompose_c3_binary_weights)
        src_cf = inspect.getsource(mod.rank_r5_closed_form)
        src_rec = inspect.getsource(mod.rank_r5_recurrence_sequence)

        pool = {
            "eng_00_primal_incumbent": src_primal,
            "eng_01_alpha_clone_a": src_clone_a,
            "eng_02_alpha_clone_b": src_clone_b,
            "eng_03_c3_carry_module": src_c3,
            "eng_04_period16_closed_form": src_cf,
            "eng_05_order9_recurrence": src_rec,
        }
        res = mod.select_diverse_setcover_r5_ast_engines(
            pool,
            k=3,
            incumbent_id="eng_00_primal_incumbent",
        )
        self.assertEqual(res["selected_ids"][0], "eng_00_primal_incumbent")
        self.assertNotIn("eng_01_alpha_clone_a", res["selected_ids"])
        self.assertNotIn("eng_02_alpha_clone_b", res["selected_ids"])
        self.assertGreater(res["vendi_vs2_float"], res["naive_vs2_float"])

    def test_05_bfile_cli_hygiene_and_lean_certificate(self) -> None:
        src_path = Path(mod.__file__).resolve()
        raw = src_path.read_bytes()
        self.assertEqual(raw.count(36), 0, "Source must contain zero ASCII-36 bytes")
        tree = ast.parse(raw.decode("utf-8"))
        assert_nodes = [n for n in ast.walk(tree) if isinstance(n, ast.Assert)]
        self.assertEqual(len(assert_nodes), 0, "Production module must contain zero ast.Assert")

        with tempfile.TemporaryDirectory() as tmp:
            bpath = Path(tmp) / "bfile.txt"
            jpath = Path(tmp) / "audit.json"
            rc = mod.main(["--bfile-out", str(bpath), "--json-out", str(jpath)])
            self.assertEqual(rc, 0)
            lines = [ln for ln in bpath.read_text(encoding="utf-8").splitlines() if not ln.startswith("#")]
            self.assertEqual(len(lines), 96)
            self.assertEqual(lines[0], "5 1")
            self.assertEqual(lines[12], "17 21932")

        cert = mod.audit_setcover_r5_lean_certificate(REPO_ROOT, run_compiler=True, timeout_sec=60)
        self.assertTrue(cert["spdx_mit"])
        self.assertEqual(cert["chr36_count"], 0)
        self.assertEqual(cert["set_option_count"], 0)
        self.assertEqual(cert["sorry_token_count"], 0)
        self.assertGreaterEqual(cert["public_theorem_count"], 9)
        self.assertEqual(cert["print_axioms_count"], 9)
        if cert["compiler_checked"]:
            self.assertEqual(cert["compiler_returncode"], 0)
            self.assertEqual(cert["compiler_stderr"], "")
            self.assertEqual(cert["sorry_ax_in_output"], 0)


if __name__ == "__main__":
    unittest.main()
