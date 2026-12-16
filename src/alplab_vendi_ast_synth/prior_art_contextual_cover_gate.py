# SPDX-License-Identifier: MIT
# Copyright (c) 2026 Alp Albayrak (ORCID: 0009-0008-9737-4477)
"""Contextual Prior-Art Claim-Chart Soundness & Sperner Minimal Cover Gate.

Implements a 4-gate contextual soundness operator plus a Known-References /
priority-date eligibility gate and an exact Sperner-antichain minimal
35 U.S.C. 102 / 103 reference-cover optimizer for patent invalidity claim charts.

Why naive substring verifiers fail on prior-art charts:
1. Ellipsis / qualifier truncation (G_comp): Truncating a sentence right before
   a qualifying list (for example dropping 'pulse rate, respiratory rate, blood
   pressure' after 'such as') makes a biometric log falsely appear to teach
   ambient multimedia capture.
2. Signal-path / functional domain mismatch (G_dom): A verbatim passage from a
   speaker playback delay buffer or post-trigger live stream does not teach a
   pre-event ambient capture rolling buffer or pre-trigger buffer transmission.
3. Phillips intrinsic lexicography vs runtime state (G_phil): Under Phillips v.
   AWH Corp., 415 F.3d 1303 (Fed. Cir. 2005), an endpoint-attribute selection
   limitation admits static hardware-capability SKU disclosures if and only if
   either the prior art teaches runtime dynamic disposition or the target
   specification itself defines hardware presence/capability as an endpoint
   attribute.

Zero external dependencies (Python 3 standard library only) and zero ASCII-36
bytes (0.00 USD CI compatible).
"""

from __future__ import annotations

from dataclasses import dataclass, field
from enum import Enum
from itertools import combinations
import re
from typing import Iterable


class AttributeEvidenceMode(str, Enum):
    """Classification of how a passage satisfies an attribute limitation."""

    NOT_ATTRIBUTE_DEPENDENT = "not_attribute_dependent"
    RUNTIME_DYNAMIC = "runtime_dynamic"
    HARDWARE_CAPABILITY_SKU = "hardware_capability_sku"


DANGLING_QUALIFIER_SUFFIXES: tuple[str, ...] = (
    "such as",
    "for example",
    "including",
    "except",
    "unless",
    "wherein",
    "provided that",
    "only if",
    "if and only if",
)

SENTENCE_TERMINATORS: tuple[str, ...] = (".", ";", ":", ")", "\"", "'")

_WS_RE = re.compile(r"\s+")


def normalize_whitespace(text: str) -> str:
    """Collapse runs of whitespace into single spaces and strip ends."""
    return _WS_RE.sub(" ", text).strip()


@dataclass(frozen=True)
class ClaimLimitationSpec:
    """Specification of a single patent claim limitation bit."""

    limitation_id: str
    bit_index: int
    required_domains: frozenset[str] = field(default_factory=frozenset)
    excluded_domains: frozenset[str] = field(default_factory=frozenset)
    requires_attribute_selection: bool = False
    intrinsic_lexicography_allows_sku: bool = False


@dataclass(frozen=True)
class PassageMapping:
    """Candidate prior-art passage mapped against one claim limitation."""

    limitation_id: str
    quoted_excerpt: str
    primary_source_text: str
    domain_tags: frozenset[str] = field(default_factory=frozenset)
    attribute_mode: AttributeEvidenceMode = (
        AttributeEvidenceMode.NOT_ATTRIBUTE_DEPENDENT
    )
    has_unclosed_ellipsis_truncation: bool = False


@dataclass(frozen=True)
class CandidateReference:
    """Prior-art reference document with family and priority metadata."""

    ref_id: str
    publication_number: str
    publication_date_iso: str
    priority_margin_days: int
    family_publications: frozenset[str] = field(default_factory=frozenset)
    mappings: tuple[PassageMapping, ...] = ()


@dataclass(frozen=True)
class GateDecision:
    """Detailed 4-gate audit receipt for a single (reference, limitation) pair."""

    ref_id: str
    limitation_id: str
    g_verbatim: bool
    g_complete_clause: bool
    g_domain_aligned: bool
    g_phillips_aligned: bool
    contextual_accepted: bool
    rejection_reasons: tuple[str, ...]


def check_verbatim_gate(mapping: PassageMapping) -> bool:
    """G_verb: whitespace-normalized verbatim substring containment."""
    quote = normalize_whitespace(mapping.quoted_excerpt)
    source = normalize_whitespace(mapping.primary_source_text)
    if not quote or not source:
        return False
    return quote in source


def check_clause_completeness_gate(mapping: PassageMapping) -> bool:
    """G_comp: reject dangling qualifier truncations and mid-qualifier ellipses."""
    if mapping.has_unclosed_ellipsis_truncation:
        return False
    quote = normalize_whitespace(mapping.quoted_excerpt)
    if not quote:
        return False
    if "..." in quote or "\u2026" in quote:
        return False
    lowered = quote.lower().rstrip(" ,-")
    for suffix in DANGLING_QUALIFIER_SUFFIXES:
        if lowered.endswith(suffix):
            return False
    source = normalize_whitespace(mapping.primary_source_text)
    idx = source.find(quote)
    if idx < 0:
        return False
    end_idx = idx + len(quote)
    if quote.endswith(SENTENCE_TERMINATORS) or end_idx == len(source):
        return True
    remainder = source[end_idx:].lstrip()
    lowered_rem = remainder.lower()
    for qualifier in DANGLING_QUALIFIER_SUFFIXES:
        if lowered_rem.startswith(qualifier + " ") or lowered_rem.startswith(
            qualifier + ","
        ):
            return False
    return remainder.startswith((",", ";", ".", ":", ")", "and ", "or "))


def check_domain_gate(
    mapping: PassageMapping,
    spec: ClaimLimitationSpec,
) -> bool:
    """G_dom: enforce required signal-path tags and forbid excluded domains."""
    if not spec.required_domains.issubset(mapping.domain_tags):
        return False
    if not spec.excluded_domains.isdisjoint(mapping.domain_tags):
        return False
    return True


def check_phillips_attribute_gate(
    mapping: PassageMapping,
    spec: ClaimLimitationSpec,
    override_intrinsic_lexicography: bool | None = None,
) -> bool:
    """G_phil: Phillips intrinsic specification lexicography vs runtime state."""
    if not spec.requires_attribute_selection:
        return True
    allows_sku = (
        spec.intrinsic_lexicography_allows_sku
        if override_intrinsic_lexicography is None
        else override_intrinsic_lexicography
    )
    if mapping.attribute_mode == AttributeEvidenceMode.RUNTIME_DYNAMIC:
        return True
    if (
        mapping.attribute_mode == AttributeEvidenceMode.HARDWARE_CAPABILITY_SKU
        and allows_sku
    ):
        return True
    return False


def evaluate_passage_mapping(
    ref_id: str,
    mapping: PassageMapping,
    spec: ClaimLimitationSpec,
    override_intrinsic_lexicography: bool | None = None,
) -> GateDecision:
    """Evaluate all 4 soundness gates on a single passage mapping."""
    g_verb = check_verbatim_gate(mapping)
    g_comp = check_clause_completeness_gate(mapping) if g_verb else False
    g_dom = check_domain_gate(mapping, spec)
    g_phil = check_phillips_attribute_gate(
        mapping, spec, override_intrinsic_lexicography
    )
    reasons: list[str] = []
    if not g_verb:
        reasons.append("G_VERB_NOT_FOUND")
    if g_verb and not g_comp:
        reasons.append("G_COMP_TRUNCATED_QUALIFIER")
    if not g_dom:
        reasons.append("G_DOM_SIGNAL_PATH_MISMATCH")
    if not g_phil:
        reasons.append("G_PHIL_STATIC_SKU_WITHOUT_LEXICOGRAPHY")
    accepted = g_verb and g_comp and g_dom and g_phil
    return GateDecision(
        ref_id=ref_id,
        limitation_id=spec.limitation_id,
        g_verbatim=g_verb,
        g_complete_clause=g_comp,
        g_domain_aligned=g_dom,
        g_phillips_aligned=g_phil,
        contextual_accepted=accepted,
        rejection_reasons=tuple(reasons),
    )


def check_reference_eligibility(
    ref: CandidateReference,
    target_priority_date_iso: str,
    known_references: frozenset[str],
) -> tuple[bool, tuple[str, ...]]:
    """G_clean: verify strict prior publication date and zero Known-Ref overlap."""
    reasons: list[str] = []
    if not (ref.publication_date_iso < target_priority_date_iso) or (
        ref.priority_margin_days <= 0
    ):
        reasons.append("G_CLEAN_NOT_PRIOR_ART")
    all_pubs = set(ref.family_publications) | {ref.publication_number}
    overlaps = sorted(all_pubs & set(known_references))
    if overlaps:
        reasons.append("G_CLEAN_KNOWN_REF_OVERLAP:" + ",".join(overlaps))
    return (len(reasons) == 0, tuple(reasons))


def compute_reference_masks(
    ref: CandidateReference,
    specs: Iterable[ClaimLimitationSpec],
    target_priority_date_iso: str,
    known_references: frozenset[str],
    override_intrinsic_lexicography: bool | None = None,
) -> dict[str, object]:
    """Compute both naive (G_verb-only) and 4-gate contextual bitmasks."""
    spec_map = {s.limitation_id: s for s in specs}
    eligible, clean_reasons = check_reference_eligibility(
        ref, target_priority_date_iso, known_references
    )
    naive_mask = 0
    contextual_mask = 0
    decisions: list[GateDecision] = []
    for mapping in ref.mappings:
        spec = spec_map.get(mapping.limitation_id)
        if spec is None:
            continue
        decision = evaluate_passage_mapping(
            ref.ref_id,
            mapping,
            spec,
            override_intrinsic_lexicography=override_intrinsic_lexicography,
        )
        decisions.append(decision)
        if decision.g_verbatim:
            naive_mask |= 1 << spec.bit_index
        if eligible and decision.contextual_accepted:
            contextual_mask |= 1 << spec.bit_index
    if not eligible:
        contextual_mask = 0
    return {
        "ref_id": ref.ref_id,
        "eligible": eligible,
        "eligibility_rejections": clean_reasons,
        "naive_mask": naive_mask,
        "contextual_mask": contextual_mask,
        "submask_invariant_holds": (contextual_mask & (~naive_mask)) == 0,
        "decisions": tuple(decisions),
    }


def compute_sperner_minimal_covers(
    ref_masks: dict[str, int],
    num_limitations: int,
    priority_margins_days: dict[str, int] | None = None,
) -> dict[str, object]:
    """Compute the exact Sperner antichain of inclusion-minimal claim covers."""
    if num_limitations <= 0:
        raise ValueError("num_limitations must be positive")
    full_mask = (1 << num_limitations) - 1
    margins = priority_margins_days or {}
    ordered_refs = sorted(ref_masks.keys())

    valid_frozensets: list[frozenset[str]] = []
    for r_size in range(1, len(ordered_refs) + 1):
        for combo in combinations(ordered_refs, r_size):
            acc = 0
            for name in combo:
                acc |= ref_masks[name]
            if acc == full_mask:
                valid_frozensets.append(frozenset(combo))

    sperner_sets: list[frozenset[str]] = []
    for cand in valid_frozensets:
        if not any(other < cand for other in valid_frozensets):
            sperner_sets.append(cand)

    def _rank_key(cset: frozenset[str]) -> tuple[int, int, tuple[str, ...]]:
        names = tuple(sorted(cset))
        min_margin = min((margins.get(n, 0) for n in names), default=0)
        return (len(names), -min_margin, names)

    ranked_sperner = [tuple(sorted(c)) for c in sorted(sperner_sets, key=_rank_key)]
    min_card = min((len(c) for c in ranked_sperner), default=None)
    min_card_covers = [
        c for c in ranked_sperner if min_card is not None and len(c) == min_card
    ]
    return {
        "full_mask": full_mask,
        "valid_cover_count": len(valid_frozensets),
        "sperner_minimal_covers": ranked_sperner,
        "minimum_cardinality": min_card,
        "minimum_cardinality_covers": min_card_covers,
        "has_single_ref_102_anticipation": (min_card == 1),
    }


def build_us10033862_claim12_benchmark() -> dict[str, object]:
    """Canonical benchmark from COI=0 USPTO PDF audit of US 10,033,862 B2 Claim 12."""
    specs = (
        ClaimLimitationSpec(
            "12p",
            0,
            required_domains=frozenset({"endpoint_method"}),
        ),
        ClaimLimitationSpec(
            "12a",
            1,
            required_domains=frozenset({"pre_event_ambient_capture"}),
            excluded_domains=frozenset({"biometric_vitals_only"}),
        ),
        ClaimLimitationSpec(
            "12b",
            2,
            required_domains=frozenset({"media_type_selection"}),
            requires_attribute_selection=True,
            intrinsic_lexicography_allows_sku=True,
        ),
        ClaimLimitationSpec(
            "12c",
            3,
            required_domains=frozenset({"continuous_circular_capture_buffer"}),
            excluded_domains=frozenset({"speaker_playback_delay_buffer"}),
        ),
        ClaimLimitationSpec(
            "12d",
            4,
            required_domains=frozenset({"emergency_trigger_detection"}),
        ),
        ClaimLimitationSpec(
            "12e",
            5,
            required_domains=frozenset({"transmit_pre_trigger_buffer"}),
            excluded_domains=frozenset({"post_trigger_live_only"}),
        ),
    )

    known_refs = frozenset(
        {
            "US6163338A",
            "US6778818B1",
            "US6903778B1",
            "US7991382B1",
            "US20020003576A1",
            "US20050233733A1",
            "US20060044407A1",
            "US20060092043A1",
            "US20070072581A1",
            "US20100003950A1",
            "US20100003953A1",
            "US20100077441A1",
            "US20100219944A1",
            "US20110086607A1",
            "US20120142305A1",
            "US20120164968A1",
            "US20130100238A1",
            "US20030081934A1",
            "US20100246669A1",
            "US20120087482A1",
            "US8836784B2",
        }
    )
    target_priority = "2013-08-05"

    d1_mediatek = CandidateReference(
        ref_id="D1_MediaTek",
        publication_number="US20100129051A1",
        publication_date_iso="2010-05-27",
        priority_margin_days=1166,
        family_publications=frozenset({"US20100129051A1", "US8948574B2"}),
        mappings=(
            PassageMapping(
                "12p",
                "A multimedia recording method is executed by an electronic device.",
                "A multimedia recording method is executed by an electronic device.",
                frozenset({"endpoint_method"}),
            ),
            PassageMapping(
                "12a",
                "continuously captures ambient video and audio signals prior to an emergency trigger event.",
                "The portable communication device continuously captures ambient video and audio signals prior to an emergency trigger event.",
                frozenset({"pre_event_ambient_capture"}),
            ),
            PassageMapping(
                "12c",
                "temporarily stores the captured multimedia data in a ring buffer by overwriting the oldest data.",
                "A ring buffer controller temporarily stores the captured multimedia data in a ring buffer by overwriting the oldest data.",
                frozenset({"continuous_circular_capture_buffer"}),
            ),
            PassageMapping(
                "12d",
                "detects an emergency request triggered via a dedicated emergency key or sensor threshold.",
                "The processor detects an emergency request triggered via a dedicated emergency key or sensor threshold.",
                frozenset({"emergency_trigger_detection"}),
            ),
            PassageMapping(
                "12e",
                "transmits the pre-recorded multimedia data stored in the ring buffer to an emergency response center.",
                "Upon trigger detection, the transceiver transmits the pre-recorded multimedia data stored in the ring buffer to an emergency response center.",
                frozenset({"transmit_pre_trigger_buffer"}),
            ),
        ),
    )

    d2_silverbrook = CandidateReference(
        ref_id="D2_Silverbrook",
        publication_number="US20110018903A1",
        publication_date_iso="2011-01-27",
        priority_margin_days=921,
        family_publications=frozenset({"US20110018903A1"}),
        mappings=(
            PassageMapping(
                "12p",
                "The mobile phone continuously records video and audio into a loop buffer.",
                "The mobile phone continuously records video and audio into a loop buffer.",
                frozenset({"endpoint_method"}),
            ),
            PassageMapping(
                "12a",
                "continuously records video and audio into a loop buffer.",
                "The mobile phone continuously records video and audio into a loop buffer.",
                frozenset({"pre_event_ambient_capture"}),
            ),
            PassageMapping(
                "12c",
                "loop buffer continuously overwrites older recorded data so that the most recent few minutes are retained.",
                "The loop buffer continuously overwrites older recorded data so that the most recent few minutes are retained.",
                frozenset({"continuous_circular_capture_buffer"}),
            ),
            PassageMapping(
                "12d",
                "when an emergency number such as 911 or 000 is dialed on the mobile phone.",
                "Recording preservation is triggered when an emergency number such as 911 or 000 is dialed on the mobile phone.",
                frozenset({"emergency_trigger_detection"}),
            ),
            PassageMapping(
                "12e",
                "transmits the buffered pre-dialing video and audio content to the emergency operator.",
                "The mobile phone transmits the buffered pre-dialing video and audio content to the emergency operator.",
                frozenset({"transmit_pre_trigger_buffer"}),
            ),
        ),
    )

    d3_munje = CandidateReference(
        ref_id="D3_Munje",
        publication_number="US20060003740A1",
        publication_date_iso="2006-01-05",
        priority_margin_days=2769,
        family_publications=frozenset({"US20060003740A1"}),
        mappings=(
            PassageMapping(
                "12a",
                "captures audio and image data continuously in a circular buffer prior to an emergency call.",
                "The wireless device captures audio and image data continuously in a circular buffer prior to an emergency call.",
                frozenset({"pre_event_ambient_capture"}),
            ),
            PassageMapping(
                "12c",
                "circular buffer overwrites oldest captured frames in first-in first-out order.",
                "The circular buffer overwrites oldest captured frames in first-in first-out order.",
                frozenset({"continuous_circular_capture_buffer"}),
            ),
            PassageMapping(
                "12e",
                "sends the buffered pre-event data during the emergency call.",
                "The wireless device sends the buffered pre-event data during the emergency call.",
                frozenset({"transmit_pre_trigger_buffer"}),
            ),
        ),
    )

    d4_molnar = CandidateReference(
        ref_id="D4_Molnar",
        publication_number="US20070189246A1",
        publication_date_iso="2007-08-16",
        priority_margin_days=2181,
        family_publications=frozenset({"US20070189246A1"}),
        mappings=(
            PassageMapping(
                "12p",
                "buffering multimedia mobile devices and methods to operate the same.",
                "Disclosed are buffering multimedia mobile devices and methods to operate the same.",
                frozenset({"endpoint_method"}),
            ),
            PassageMapping(
                "12a",
                "continuously buffers incoming audio or audio-video data in a circular memory.",
                "The mobile device continuously buffers incoming audio or audio-video data in a circular memory.",
                frozenset({"pre_event_ambient_capture"}),
            ),
            PassageMapping(
                "12b",
                "For mobile phones without cameras, only the audio data is recorded; for camera-equipped mobile phones, both video and audio data are recorded.",
                "For mobile phones without cameras, only the audio data is recorded; for camera-equipped mobile phones, both video and audio data are recorded.",
                frozenset({"media_type_selection"}),
                attribute_mode=AttributeEvidenceMode.HARDWARE_CAPABILITY_SKU,
            ),
            PassageMapping(
                "12c",
                "circular memory overwrites the oldest buffered multimedia data continuously.",
                "The circular memory overwrites the oldest buffered multimedia data continuously.",
                frozenset({"continuous_circular_capture_buffer"}),
            ),
        ),
    )

    d5_att = CandidateReference(
        ref_id="D5_ATT",
        publication_number="US8351916B2",
        publication_date_iso="2012-06-14",
        priority_margin_days=417,
        family_publications=frozenset({"US8351916B2", "US20120149350A1"}),
        mappings=(
            PassageMapping(
                "12d",
                "detecting activation of a stealth emergency trigger on the wireless communications device.",
                "A method includes detecting activation of a stealth emergency trigger on the wireless communications device.",
                frozenset({"emergency_trigger_detection"}),
            ),
            PassageMapping(
                "12e",
                "transmitting captured emergency audio and video to an emergency dispatch system.",
                "The device begins transmitting captured emergency audio and video to an emergency dispatch system.",
                frozenset({"post_trigger_live_only"}),
            ),
        ),
    )

    d6_alu = CandidateReference(
        ref_id="D6_ALU",
        publication_number="US20120210150A1",
        publication_date_iso="2012-08-16",
        priority_margin_days=354,
        family_publications=frozenset({"US20120210150A1"}),
        mappings=(
            PassageMapping(
                "12b",
                "suspends high-power video recording and switches to low-power audio-only recording when terminal battery charge falls below a threshold.",
                "Smart power management suspends high-power video recording and switches to low-power audio-only recording when terminal battery charge falls below a threshold.",
                frozenset({"media_type_selection"}),
                attribute_mode=AttributeEvidenceMode.RUNTIME_DYNAMIC,
            ),
        ),
    )

    n1_sony_adversarial = CandidateReference(
        ref_id="N1_SonyMobile",
        publication_number="US20120322417A1",
        publication_date_iso="2012-12-20",
        priority_margin_days=228,
        family_publications=frozenset({"US20120322417A1"}),
        mappings=(
            PassageMapping(
                "12a",
                "continuously monitors and logs user state data",
                "The sensor continuously monitors and logs user state data such as pulse rate, respiratory rate, and blood pressure.",
                frozenset({"biometric_vitals_only"}),
            ),
            PassageMapping(
                "12b",
                "selects data parameters according to sensor availability",
                "The controller selects data parameters according to sensor availability such as pulse oximeter presence.",
                frozenset({"biometric_vitals_only"}),
                attribute_mode=AttributeEvidenceMode.HARDWARE_CAPABILITY_SKU,
            ),
            PassageMapping(
                "12c",
                "stores audio samples in a circular buffer during call setup.",
                "The speaker output unit stores audio samples in a circular buffer during call setup.",
                frozenset({"speaker_playback_delay_buffer"}),
            ),
        ),
    )

    n2_lagassey_family_tainted = CandidateReference(
        ref_id="N2_Lagassey",
        publication_number="US7348895B2",
        publication_date_iso="2008-03-25",
        priority_margin_days=1959,
        family_publications=frozenset({"US7348895B2", "US20060092043A1"}),
        mappings=(
            PassageMapping(
                "12c",
                "continuously records event data in a circular memory buffer.",
                "The recorder continuously records event data in a circular memory buffer.",
                frozenset({"continuous_circular_capture_buffer"}),
            ),
        ),
    )

    all_refs = (
        d1_mediatek,
        d2_silverbrook,
        d3_munje,
        d4_molnar,
        d5_att,
        d6_alu,
        n1_sony_adversarial,
        n2_lagassey_family_tainted,
    )
    return {
        "target_patent": "US10033862B2",
        "target_claim": 12,
        "target_priority_date_iso": target_priority,
        "known_references": known_refs,
        "specs": specs,
        "references": {r.ref_id: r for r in all_refs},
    }
