# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Alp Albayrak (ORCID: 0009-0008-9737-4477)
"""Unit and adversarial tests for prior_art_contextual_cover_gate."""

from __future__ import annotations

import pathlib
import unittest

from alplab_vendi_ast_synth.prior_art_contextual_cover_gate import (
    AttributeEvidenceMode,
    CandidateReference,
    ClaimLimitationSpec,
    PassageMapping,
    build_us10033862_claim12_benchmark,
    check_clause_completeness_gate,
    check_domain_gate,
    check_phillips_attribute_gate,
    check_reference_eligibility,
    check_verbatim_gate,
    compute_reference_masks,
    compute_sperner_minimal_covers,
)


class TestPriorArtContextualCoverGate(unittest.TestCase):
    """Verify 4-gate contextual soundness and Sperner minimal covers."""

    def test_clause_completeness_blocks_dangling_qualifier_truncation(self) -> None:
        truncated = PassageMapping(
            limitation_id="12a",
            quoted_excerpt="continuously monitors and logs user state data",
            primary_source_text=(
                "The sensor continuously monitors and logs user state data "
                "such as pulse rate, respiratory rate, and blood pressure."
            ),
            domain_tags=frozenset({"pre_event_ambient_capture"}),
        )
        self.assertTrue(check_verbatim_gate(truncated))
        self.assertFalse(check_clause_completeness_gate(truncated))

        ellipsis_truncated = PassageMapping(
            limitation_id="12a",
            quoted_excerpt="continuously monitors ... blood pressure.",
            primary_source_text=(
                "The sensor continuously monitors and logs user state data "
                "such as pulse rate, respiratory rate, and blood pressure."
            ),
            domain_tags=frozenset({"pre_event_ambient_capture"}),
        )
        self.assertFalse(check_clause_completeness_gate(ellipsis_truncated))

        complete = PassageMapping(
            limitation_id="12a",
            quoted_excerpt=(
                "The mobile phone continuously records video and audio into a "
                "loop buffer."
            ),
            primary_source_text=(
                "The mobile phone continuously records video and audio into a "
                "loop buffer."
            ),
            domain_tags=frozenset({"pre_event_ambient_capture"}),
        )
        self.assertTrue(check_verbatim_gate(complete))
        self.assertTrue(check_clause_completeness_gate(complete))

    def test_domain_gate_blocks_playback_buffer_false_positive(self) -> None:
        spec_12c = ClaimLimitationSpec(
            "12c",
            3,
            required_domains=frozenset({"continuous_circular_capture_buffer"}),
            excluded_domains=frozenset({"speaker_playback_delay_buffer"}),
        )
        playback = PassageMapping(
            limitation_id="12c",
            quoted_excerpt="stores audio samples in a circular buffer during call setup.",
            primary_source_text=(
                "The speaker output unit stores audio samples in a circular "
                "buffer during call setup."
            ),
            domain_tags=frozenset({"speaker_playback_delay_buffer"}),
        )
        self.assertTrue(check_verbatim_gate(playback))
        self.assertTrue(check_clause_completeness_gate(playback))
        self.assertFalse(check_domain_gate(playback, spec_12c))

    def test_phillips_attribute_gate_characterization(self) -> None:
        spec_12b = ClaimLimitationSpec(
            "12b",
            2,
            required_domains=frozenset({"media_type_selection"}),
            requires_attribute_selection=True,
            intrinsic_lexicography_allows_sku=True,
        )
        sku_mapping = PassageMapping(
            limitation_id="12b",
            quoted_excerpt="For mobile phones without cameras, only the audio data is recorded.",
            primary_source_text="For mobile phones without cameras, only the audio data is recorded.",
            domain_tags=frozenset({"media_type_selection"}),
            attribute_mode=AttributeEvidenceMode.HARDWARE_CAPABILITY_SKU,
        )
        dyn_mapping = PassageMapping(
            limitation_id="12b",
            quoted_excerpt="switches to low-power audio-only recording when battery falls below threshold.",
            primary_source_text="switches to low-power audio-only recording when battery falls below threshold.",
            domain_tags=frozenset({"media_type_selection"}),
            attribute_mode=AttributeEvidenceMode.RUNTIME_DYNAMIC,
        )
        none_mapping = PassageMapping(
            limitation_id="12b",
            quoted_excerpt="records audio and video together.",
            primary_source_text="records audio and video together.",
            domain_tags=frozenset({"media_type_selection"}),
            attribute_mode=AttributeEvidenceMode.NOT_ATTRIBUTE_DEPENDENT,
        )
        self.assertTrue(
            check_phillips_attribute_gate(sku_mapping, spec_12b, True)
        )
        self.assertFalse(
            check_phillips_attribute_gate(sku_mapping, spec_12b, False)
        )
        self.assertTrue(
            check_phillips_attribute_gate(dyn_mapping, spec_12b, False)
        )
        self.assertTrue(
            check_phillips_attribute_gate(dyn_mapping, spec_12b, True)
        )
        self.assertFalse(
            check_phillips_attribute_gate(none_mapping, spec_12b, True)
        )

    def test_us10033862_claim12_v1_separation_and_family_taint(self) -> None:
        bench = build_us10033862_claim12_benchmark()
        specs = bench["specs"]
        priority = bench["target_priority_date_iso"]
        known = bench["known_references"]
        refs = bench["references"]

        res_d1 = compute_reference_masks(refs["D1_MediaTek"], specs, priority, known)
        res_sony = compute_reference_masks(refs["N1_SonyMobile"], specs, priority, known)
        res_att = compute_reference_masks(refs["D5_ATT"], specs, priority, known)
        res_lag = compute_reference_masks(refs["N2_Lagassey"], specs, priority, known)

        self.assertTrue(res_d1["eligible"])
        self.assertEqual(res_d1["contextual_mask"], 59)
        self.assertTrue(res_d1["submask_invariant_holds"])

        self.assertTrue(res_sony["eligible"])
        self.assertEqual(res_sony["naive_mask"], 0b001110)
        self.assertEqual(res_sony["contextual_mask"], 0)

        v1_naive_union = (
            int(res_d1["naive_mask"])
            | int(res_sony["naive_mask"])
            | int(res_att["naive_mask"])
        )
        v1_ctx_union = (
            int(res_d1["contextual_mask"])
            | int(res_sony["contextual_mask"])
            | int(res_att["contextual_mask"])
        )
        self.assertEqual(v1_naive_union, 63)
        self.assertEqual(v1_ctx_union, 59)

        self.assertFalse(res_lag["eligible"])
        self.assertEqual(res_lag["contextual_mask"], 0)
        self.assertTrue(
            any(
                "US20060092043A1" in r
                for r in res_lag["eligibility_rejections"]
            )
        )

    def test_us10033862_claim12_sperner_minimal_covers_and_alu_backup(self) -> None:
        bench = build_us10033862_claim12_benchmark()
        specs = bench["specs"]
        priority = bench["target_priority_date_iso"]
        known = bench["known_references"]
        refs = bench["references"]

        v2rev_5ref_names = (
            "D1_MediaTek",
            "D2_Silverbrook",
            "D3_Munje",
            "D4_Molnar",
            "D5_ATT",
        )
        masks_phillips = {}
        margins = {}
        for name in v2rev_5ref_names:
            r = compute_reference_masks(
                refs[name],
                specs,
                priority,
                known,
                override_intrinsic_lexicography=True,
            )
            self.assertTrue(r["submask_invariant_holds"])
            masks_phillips[name] = int(r["contextual_mask"])
            margins[name] = refs[name].priority_margin_days

        sperner = compute_sperner_minimal_covers(masks_phillips, 6, margins)
        self.assertEqual(sperner["full_mask"], 63)
        self.assertFalse(sperner["has_single_ref_102_anticipation"])
        self.assertEqual(sperner["minimum_cardinality"], 2)
        self.assertEqual(
            set(sperner["minimum_cardinality_covers"]),
            {(
                "D1_MediaTek",
                "D4_Molnar",
            ), (
                "D2_Silverbrook",
                "D4_Molnar",
            )},
        )
        for cover in sperner["sperner_minimal_covers"]:
            for dropped in cover:
                sub_acc = 0
                for kept in cover:
                    if kept != dropped:
                        sub_acc |= masks_phillips[kept]
                self.assertNotEqual(sub_acc, 63)

        masks_strict_runtime = {}
        for name in (*v2rev_5ref_names, "D6_ALU"):
            r = compute_reference_masks(
                refs[name],
                specs,
                priority,
                known,
                override_intrinsic_lexicography=False,
            )
            masks_strict_runtime[name] = int(r["contextual_mask"])

        self.assertEqual(
            masks_strict_runtime["D2_Silverbrook"] | masks_strict_runtime["D4_Molnar"],
            59,
        )
        self.assertEqual(
            masks_strict_runtime["D2_Silverbrook"] | masks_strict_runtime["D6_ALU"],
            63,
        )
        sperner_strict = compute_sperner_minimal_covers(masks_strict_runtime, 6)
        self.assertEqual(sperner_strict["minimum_cardinality"], 2)
        self.assertEqual(
            set(sperner_strict["minimum_cardinality_covers"]),
            {("D1_MediaTek", "D6_ALU"), ("D2_Silverbrook", "D6_ALU")},
        )

    def test_priority_cutoff_disqualifies_post_filing_reference(self) -> None:
        late_ref = CandidateReference(
            ref_id="LateRef",
            publication_number="US20140000001A1",
            publication_date_iso="2014-01-01",
            priority_margin_days=-150,
            mappings=(),
        )
        eligible, reasons = check_reference_eligibility(
            late_ref, "2013-08-05", frozenset()
        )
        self.assertFalse(eligible)
        self.assertIn("G_CLEAN_NOT_PRIOR_ART", reasons)

    def test_zero_chr36_and_formal_lean_presence(self) -> None:
        repo_root = pathlib.Path(__file__).resolve().parents[1]
        targets = (
            repo_root
            / "src"
            / "alplab_vendi_ast_synth"
            / "prior_art_contextual_cover_gate.py",
            repo_root / "formal" / "PriorArtContextualCoverSoundness.lean",
            repo_root / "tests" / "test_prior_art_contextual_cover_gate.py",
        )
        for path in targets:
            self.assertTrue(path.is_file(), f"Missing expected file: {path.name}")
            self.assertEqual(
                path.read_bytes().count(36),
                0,
                f"Forbidden ASCII-36 byte in {path.name}",
            )


if __name__ == "__main__":
    unittest.main()
