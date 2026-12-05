# SPDX-License-Identifier: MIT
"""Unit tests for Palomar v0.4 Schema-Policy Drift Verifier and Lean 4 Import Pruner (v8.2)."""

from __future__ import annotations

from pathlib import Path
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
SRC = ROOT / "src"
if str(SRC) not in sys.path:
    sys.path.insert(0, str(SRC))

from alplab_vendi_ast_synth.palomar_preflight_import_pruner_v82 import (  # noqa: E402
    audit_palomar_metadata,
    check_lean_module_header,
    compute_closure_vendi_efficiency,
    prune_lean4_module,
)


class TestPalomarPreflightImportPrunerV82(unittest.TestCase):
    def test_catches_pre_fix_erdos482_drifts(self) -> None:
        pre_fix_yaml = {
            "version": "v0.4",
            "project": {
                "name": "Erdos Problem 482: Stoll explicit base-g construction",
                "description": "Explicit base-g floor recurrence proof.",
                "authors": ["Alp Albayrak"],
                "license": "Apache-2.0",
                "responsible_maintainers": ["Alp Albayrak"],
            },
            "sources": [
                {
                    "title": "On families of nonlinear recurrences related to digits",
                    "authors": ["Thomas Stoll"],
                    "type": "article",
                    "relationship": "independently-proves",
                },
                {
                    "title": "FormalConjectures/ErdosProblems/482.lean",
                    "id": "https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/482.lean",
                    "type": "formalization",
                    "relationship": "other",
                },
                {
                    "title": "Erdos Problem 482",
                    "id": "https://www.erdosproblems.com/482",
                    "type": "web page",
                    "relationship": "background",
                },
            ],
            "related_formalizations": [],
            "status": {
                "sorry_count": 0,
                "sorry_in_definitions": 0,
                "axioms": [],
            },
        }
        comparator = {
            "challenge_module": "Challenge",
            "solution_module": "Solution",
            "theorem_names": ["Erdos482.erdos_482.variants.stoll_explicit"],
            "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
        }
        findings = audit_palomar_metadata(pre_fix_yaml, comparator_config=comparator)
        codes = {f.code for f in findings}
        self.assertIn("SOURCE_TYPE_DRIFT", codes)
        self.assertIn("SOURCE_VS_RELATED_MISPLACEMENT", codes)
        self.assertIn("AXIOM_UNDISCLOSED_DRIFT", codes)

    def test_catches_hallucinated_related_formalizations_keys(self) -> None:
        bad_related = {
            "version": "v0.4",
            "project": {
                "name": "Test",
                "description": "Valid description.",
                "authors": ["Alp Albayrak"],
                "license": "Apache-2.0",
                "responsible_maintainers": ["Alp Albayrak"],
            },
            "sources": [
                {
                    "title": "Paper",
                    "type": "paper",
                    "relationship": "independently-proves",
                }
            ],
            "related_formalizations": [
                {
                    "title": "lean-gallery",
                    "url": "https://github.com/gotrevor/lean-gallery",
                    "proof_assistant": "Lean 4",
                }
            ],
            "status": {
                "axioms": ["propext", "Classical.choice", "Quot.sound"],
            },
        }
        findings = audit_palomar_metadata(bad_related)
        codes = {f.code for f in findings}
        self.assertIn("RELATED_SCHEMA_DRIFT", codes)
        self.assertIn("RELATED_MISSING_ID", codes)

    def test_accepts_remediated_erdos482_metadata(self) -> None:
        clean_yaml = {
            "version": "v0.4",
            "project": {
                "name": "Erdos Problem 482: Stoll's explicit base-g construction",
                "description": "Machine-checked Lean 4 proof of Stoll's Theorem 1.3.",
                "authors": ["Alp Albayrak"],
                "license": "Apache-2.0",
                "responsible_maintainers": ["Alp Albayrak"],
            },
            "sources": [
                {
                    "title": "On families of nonlinear recurrences related to digits",
                    "authors": ["Thomas Stoll"],
                    "id": "https://cs.uwaterloo.ca/journals/JIS/VOL8/Stoll/stoll56.html",
                    "type": "paper",
                    "location": "J. Integer Seq. 8 (2005), Article 05.3.2, Theorem 1.3",
                    "relationship": "independently-proves",
                },
                {
                    "title": "Erdos Problem 482",
                    "id": "https://www.erdosproblems.com/482",
                    "type": "other",
                    "relationship": "background",
                },
            ],
            "related_formalizations": [
                {
                    "id": "https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/482.lean",
                    "relationship": "builds-on",
                    "note": "Verbatim source of generalRecurrence and stoll_explicit.",
                },
                {
                    "id": "https://github.com/gotrevor/lean-gallery/blob/main/LeanGallery/NumberTheory/Erdos482/General/Thm13Closed.lean",
                    "relationship": "independent",
                    "note": "1-indexed Real.digits formulation.",
                },
                {
                    "id": "https://github.com/plby/lean-proofs/blob/main/src/latest/ErdosProblems/Erdos482.lean",
                    "relationship": "independent",
                    "note": "Base-2 case.",
                },
            ],
            "status": {
                "sorry_count": 0,
                "sorry_in_definitions": 0,
                "axioms": ["propext", "Classical.choice", "Quot.sound"],
            },
        }
        comparator = {
            "challenge_module": "Challenge",
            "solution_module": "Solution",
            "theorem_names": ["Erdos482.erdos_482.variants.stoll_explicit"],
            "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
            "enable_nanoda": True,
        }
        readme = "Submit through https://submit.palomar-registry.org/ after checking."
        findings = audit_palomar_metadata(
            clean_yaml,
            comparator_config=comparator,
            readme_text=readme,
            observed_kernel_axioms=["propext", "Classical.choice", "Quot.sound"],
        )
        self.assertEqual(findings, [])

    def test_origin_exclusivity_violation(self) -> None:
        mixed_origin = {
            "version": "v0.4",
            "project": {
                "name": "Mixed",
                "description": "Desc",
                "authors": ["Alp Albayrak"],
                "license": "Apache-2.0",
                "responsible_maintainers": ["Alp Albayrak"],
            },
            "sources": [
                {"title": "New", "type": "original-proof", "relationship": "other"},
                {"title": "Old", "type": "paper", "relationship": "formalizes"},
            ],
        }
        codes = {f.code for f in audit_palomar_metadata(mixed_origin)}
        self.assertIn("ORIGIN_EXCLUSIVITY_VIOLATION", codes)

    def test_prunes_explicit_lean_umbrella_and_if_deprecations(self) -> None:
        sample = (
            "/-\nCopyright 2026 Alp Albayrak.\n-/\n"
            "module\n\n"
            "public import Erdos482Stoll.Defs\n"
            "public import Mathlib.Tactic\n"
            "public import Mathlib.Tactic.Ring\n"
            "public import Mathlib.Tactic.FieldSimp\n\n"
            "-- comment mentioning omega and positivity and rw [if_pos fake]\n"
            "/-- docstring mentioning norm_num -/\n"
            "theorem demo : True := by\n"
            "  have h1 : (1 : Int) = 1 := by exact_mod_cast rfl\n"
            "  rw [generalRecurrence, if_pos hev, ih]\n"
            "  rw [h2k2, generalRecurrence, if_neg hnot_ev, h_odd]\n"
            "  nlinarith\n"
        )
        report = prune_lean4_module(sample)
        self.assertTrue(report.has_module_header)
        self.assertEqual(report.removed_umbrella_imports, ("Mathlib.Tactic",))
        self.assertIn("Mathlib.Tactic.Linarith", report.added_narrow_imports)
        self.assertIn("Mathlib.Tactic.NormCast", report.added_narrow_imports)
        self.assertNotIn("Mathlib.Tactic.Omega", report.added_narrow_imports)
        self.assertNotIn("Mathlib.Tactic.Positivity", report.added_narrow_imports)
        self.assertNotIn("Mathlib.Tactic.NormNum", report.added_narrow_imports)
        self.assertEqual(report.replaced_if_pos_count, 1)
        self.assertEqual(report.replaced_if_neg_count, 1)
        self.assertIn("rw [generalRecurrence, ite_eq_left hev, ih]", report.rewritten_source)
        self.assertIn("rw [h2k2, generalRecurrence, ite_eq_right hnot_ev, h_odd]", report.rewritten_source)
        # Comment text must stay untouched
        self.assertIn("rw [if_pos fake]", report.rewritten_source)

    def test_module_header_rejects_docstring_before_module(self) -> None:
        bad = "/-! Module doc before module keyword -/\nmodule\n"
        good = "/- Plain copyright header -/\nmodule\n"
        self.assertFalse(check_lean_module_header(bad))
        self.assertTrue(check_lean_module_header(good))

    def test_erdos482_closure_vendi_metrics(self) -> None:
        metrics = compute_closure_vendi_efficiency(
            umbrella_jobs=6614,
            pruned_jobs=2035,
            module_tactic_footprints=[
                ("linarith", "nlinarith", "ring", "field_simp", "exact_mod_cast", "push_cast"),
                ("omega", "ring"),
            ],
        )
        self.assertAlmostEqual(metrics["closure_compression_ratio"], 1.0 - 2035 / 6614, places=5)
        self.assertGreater(metrics["vendi_q2"], 1.5)
        self.assertLessEqual(metrics["vendi_q2"], 2.0)

    def test_zero_chr36_hygiene(self) -> None:
        mod_file = SRC / "alplab_vendi_ast_synth" / "palomar_preflight_import_pruner_v82.py"
        test_file = Path(__file__).resolve()
        self.assertNotIn(chr(36), mod_file.read_text(encoding="utf-8"))
        self.assertNotIn(chr(36), test_file.read_text(encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
