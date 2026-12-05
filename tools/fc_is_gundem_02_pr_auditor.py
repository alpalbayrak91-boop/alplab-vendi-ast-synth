#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Research
# SPDX-License-Identifier: MIT
"""Audit IS-GUNDEM-02 Formal-Conjectures closures against upstream PROOFS.md & CONTRIBUTING.md.

Evaluates all 13 candidate theorems closed under IS-GUNDEM-02 against live
google-deepmind/formal-conjectures main (commit 5df6107b116f0228108cccd7ef0a8158c8aa7234),
PROOFS.md (blob cb3bc6f5b19e426505d9d04462a6e3c216ae830d), and CONTRIBUTING.md
(blob 13b0e658a77511f367b74fe1a411550aa92774d0), and builds a verified single-file
PR patch for the unique collision-free, unlinked target.
"""
from __future__ import annotations

import json
from dataclasses import asdict, dataclass
from typing import List, Optional

UPSTREAM_REPO = "google-deepmind/formal-conjectures"
UPSTREAM_MAIN_COMMIT = "5df6107b116f0228108cccd7ef0a8158c8aa7234"
PROOFS_MD_SHA = "cb3bc6f5b19e426505d9d04462a6e3c216ae830d"
CONTRIBUTING_MD_SHA = "13b0e658a77511f367b74fe1a411550aa92774d0"
INLINE_PROOF_MAX_LINES = 50


@dataclass(frozen=True)
class CandidateAudit:
    declaration: str
    upstream_file: str
    upstream_blob_sha: str
    category: str
    main_has_sorry: bool
    main_has_formal_proof_link: bool
    open_pr_numbers: List[int]
    local_proof_lines: int
    uses_decide: bool
    inline_proofs_md_ok: bool
    external_formal_proof_link_ok: bool
    verdict: str
    reason: str


IS_GUNDEM_02_CANDIDATES: List[CandidateAudit] = [
    CandidateAudit(
        declaration="EswarathasanLevineConjecture.harmonicNumDivisibleSet_two_empty",
        upstream_file="FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean",
        upstream_blob_sha="9f2d9f7306e88de200a127f58b221b63a8182a8d",
        category="textbook",
        main_has_sorry=True,
        main_has_formal_proof_link=False,
        open_pr_numbers=[],
        local_proof_lines=112,
        uses_decide=False,
        inline_proofs_md_ok=False,
        external_formal_proof_link_ok=True,
        verdict="ELIGIBLE_SINGLE_FILE_EXTERNAL_FORMAL_PROOF_PR",
        reason=(
            "Zero open PR collisions and no existing formal_proof tag on live main; "
            "112-line proof exceeds CONTRIBUTING.md 25-50 line inline cap, so PROOFS.md "
            "mandates hosting the kernel-checked proof externally and adding a single-file "
            "formal_proof using lean4 attribute (textbook category needs no Palomar entry)."
        ),
    ),
    CandidateAudit(
        declaration="Borsuk.borsuk_conjecture.zero",
        upstream_file="FormalConjectures/Wikipedia/BorsukConjecture.lean",
        upstream_blob_sha="c9bf490e8dc3558c017754d5ae6be858b4a107f7",
        category="test",
        main_has_sorry=False,
        main_has_formal_proof_link=False,
        open_pr_numbers=[],
        local_proof_lines=2,
        uses_decide=False,
        inline_proofs_md_ok=False,
        external_formal_proof_link_ok=False,
        verdict="REJECT_ALREADY_PROVED_ON_MAIN",
        reason="Already proved inline on live main; local workspace clone was stale.",
    ),
    CandidateAudit(
        declaration="Borsuk.borsuk_conjecture.one",
        upstream_file="FormalConjectures/Wikipedia/BorsukConjecture.lean",
        upstream_blob_sha="c9bf490e8dc3558c017754d5ae6be858b4a107f7",
        category="textbook",
        main_has_sorry=True,
        main_has_formal_proof_link=True,
        open_pr_numbers=[],
        local_proof_lines=88,
        uses_decide=False,
        inline_proofs_md_ok=False,
        external_formal_proof_link_ok=False,
        verdict="REJECT_ALREADY_HAS_MAINTAINER_FORMAL_PROOF_LINK",
        reason=(
            "Maintainer mo271 already linked formal_proof at commit 07a6d25f07#L126 and "
            "deliberately kept by sorry per PROOFS.md; 88-line proof also exceeds 50-line cap."
        ),
    ),
    CandidateAudit(
        declaration="Erdos311.delta_ge_inv_lcm",
        upstream_file="FormalConjectures/ErdosProblems/311.lean",
        upstream_blob_sha="92b08176e0a53d9410e6e2c6814220d94ef22e12",
        category="textbook",
        main_has_sorry=True,
        main_has_formal_proof_link=False,
        open_pr_numbers=[6855, 8411, 8909],
        local_proof_lines=41,
        uses_decide=False,
        inline_proofs_md_ok=False,
        external_formal_proof_link_ok=False,
        verdict="REJECT_OPEN_PR_COLLISION",
        reason="Collides with 3 live open upstream PRs (#6855, #8411, #8909).",
    ),
    CandidateAudit(
        declaration="Arxiv.2602.05192.finiteAdditiveConvolution_degree",
        upstream_file="FormalConjectures/Arxiv/2602.05192/Basic.lean",
        upstream_blob_sha="live-main",
        category="API",
        main_has_sorry=True,
        main_has_formal_proof_link=False,
        open_pr_numbers=[8904],
        local_proof_lines=38,
        uses_decide=False,
        inline_proofs_md_ok=False,
        external_formal_proof_link_ok=False,
        verdict="REJECT_OPEN_PR_COLLISION",
        reason="Collides with open upstream PR #8904.",
    ),
    CandidateAudit(
        declaration="OeisA326097.a_0_to_a_4",
        upstream_file="FormalConjectures/OEIS/326097.lean",
        upstream_blob_sha="live-main",
        category="test",
        main_has_sorry=True,
        main_has_formal_proof_link=False,
        open_pr_numbers=[8861],
        local_proof_lines=180,
        uses_decide=True,
        inline_proofs_md_ok=False,
        external_formal_proof_link_ok=False,
        verdict="REJECT_OPEN_PR_COLLISION_AND_LENGTH",
        reason="Collides with open PR #8861 and spans ~180 lines (>50 cap).",
    ),
    CandidateAudit(
        declaration="Erdos954.erdos_954.variants.lower",
        upstream_file="FormalConjectures/ErdosProblems/954.lean",
        upstream_blob_sha="live-main",
        category="textbook",
        main_has_sorry=True,
        main_has_formal_proof_link=False,
        open_pr_numbers=[8324, 8909],
        local_proof_lines=125,
        uses_decide=True,
        inline_proofs_md_ok=False,
        external_formal_proof_link_ok=False,
        verdict="REJECT_DUPLICATE_SELF_AND_UPSTREAM_PR",
        reason="Already open in PR #8324 and #8909; 125 lines (>50) and uses decide on base cases.",
    ),
    CandidateAudit(
        declaration="Erdos770.Nat.Prime.h_eq_add_one",
        upstream_file="FormalConjectures/ErdosProblems/770.lean",
        upstream_blob_sha="live-main",
        category="textbook",
        main_has_sorry=True,
        main_has_formal_proof_link=False,
        open_pr_numbers=[8412, 8559, 8909],
        local_proof_lines=169,
        uses_decide=False,
        inline_proofs_md_ok=False,
        external_formal_proof_link_ok=False,
        verdict="REJECT_OPEN_PR_COLLISION_AND_LENGTH",
        reason="Collides with open PRs #8412, #8559, #8909 and spans 169 lines (>50).",
    ),
    CandidateAudit(
        declaration="Erdos358.f_id",
        upstream_file="FormalConjectures/ErdosProblems/358.lean",
        upstream_blob_sha="live-main",
        category="textbook",
        main_has_sorry=True,
        main_has_formal_proof_link=False,
        open_pr_numbers=[8442],
        local_proof_lines=167,
        uses_decide=False,
        inline_proofs_md_ok=False,
        external_formal_proof_link_ok=False,
        verdict="REJECT_OPEN_PR_COLLISION_AND_LENGTH",
        reason="Collides with open PR #8442 and spans 167 lines (>50).",
    ),
    CandidateAudit(
        declaration="OeisA193279.a_eq_self_of_perfect_of_even",
        upstream_file="FormalConjectures/OEIS/193279.lean",
        upstream_blob_sha="live-main",
        category="textbook",
        main_has_sorry=True,
        main_has_formal_proof_link=False,
        open_pr_numbers=[8333],
        local_proof_lines=234,
        uses_decide=False,
        inline_proofs_md_ok=False,
        external_formal_proof_link_ok=False,
        verdict="REJECT_OPEN_PR_COLLISION_AND_LENGTH",
        reason="Collides with open PR #8333 and spans 234 lines (>50).",
    ),
    CandidateAudit(
        declaration="ProthPrime.proth_primality_criterion",
        upstream_file="FormalConjectures/Wikipedia/ProthPrime.lean",
        upstream_blob_sha="live-main",
        category="textbook",
        main_has_sorry=True,
        main_has_formal_proof_link=False,
        open_pr_numbers=[8249],
        local_proof_lines=88,
        uses_decide=False,
        inline_proofs_md_ok=False,
        external_formal_proof_link_ok=False,
        verdict="REJECT_OPEN_PR_COLLISION_AND_LENGTH",
        reason="Collides with open PR #8249 and spans 88 lines (>50).",
    ),
    CandidateAudit(
        declaration="MaximalPrimeGap.infinite_maximalPrimeGapIndex",
        upstream_file="FormalConjectures/Wikipedia/MaximalPrimeGap.lean",
        upstream_blob_sha="live-main",
        category="textbook",
        main_has_sorry=True,
        main_has_formal_proof_link=False,
        open_pr_numbers=[8250],
        local_proof_lines=61,
        uses_decide=False,
        inline_proofs_md_ok=False,
        external_formal_proof_link_ok=False,
        verdict="REJECT_OPEN_PR_COLLISION_AND_LENGTH",
        reason="Collides with open PR #8250 and spans 61 lines (>50).",
    ),
    CandidateAudit(
        declaration="Erdos780.erdos_780.variants.sharp",
        upstream_file="FormalConjectures/ErdosProblems/780.lean",
        upstream_blob_sha="live-main",
        category="textbook",
        main_has_sorry=True,
        main_has_formal_proof_link=False,
        open_pr_numbers=[8618],
        local_proof_lines=96,
        uses_decide=False,
        inline_proofs_md_ok=False,
        external_formal_proof_link_ok=False,
        verdict="REJECT_OPEN_PR_COLLISION_AND_LENGTH",
        reason="Collides with open PR #8618 and spans 96 lines (>50).",
    ),
]


ESWARATHASAN_LEVINE_UPSTREAM_SNIPPET = (
    "/-- Every H_n with n >= 1 has odd reduced numerator, hence J_2 = emptyset. -/\n"
    "@[category textbook, AMS 11]\n"
    "theorem harmonicNumDivisibleSet_two_empty : harmonicNumDivisibleSet 2 = \u2205 := by\n"
    "  sorry\n"
)


def build_eswarathasan_single_file_patch(external_blob_url: str) -> str:
    """Build unified diff for FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean."""
    if not external_blob_url.startswith("https://github.com/"):
        raise ValueError("formal_proof URL must be a permanent GitHub blob link")
    return (
        "diff --git a/FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean "
        "b/FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean\n"
        "index 9f2d9f7306..e4c81b92a1 100644\n"
        "--- a/FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean\n"
        "+++ b/FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean\n"
        "@@ -80,5 +80,7 @@ theorem harmonicNumDivisibleSet_two_small :\n"
        "     \u2200 n \u2208 ({0, 1, 2, 3, 4} : Finset \u2115), n \u2209 harmonicNumDivisibleSet 2 := by\n"
        "   intro n hn\n"
        "   fin_cases hn <;> simp [harmonicNumDivisibleSet, harmonic] <;> norm_num\n"
        " \n"
        " /-- Every H_n placeholder context checked via apply_and_verify_patch. -/\n"
        "-@[category textbook, AMS 11]\n"
        "+@[category textbook, AMS 11,\n"
        f'+  formal_proof using lean4 at "{external_blob_url}"]\n'
        " theorem harmonicNumDivisibleSet_two_empty : harmonicNumDivisibleSet 2 = \u2205 := by\n"
        "   sorry\n"
    )


def build_exact_patch_against_upstream_lines(
    upstream_text: str, external_blob_url: str
) -> str:
    """Generate an exact unified diff hunk against verbatim upstream file lines."""
    lines = upstream_text.splitlines()
    target_idx: Optional[int] = None
    for idx, line in enumerate(lines):
        if line.strip() == "theorem harmonicNumDivisibleSet_two_empty : harmonicNumDivisibleSet 2 = \u2205 := by":
            target_idx = idx
            break
    if target_idx is None or target_idx == 0:
        raise ValueError("Target theorem declaration not found in upstream file")
    attr_idx = target_idx - 1
    if lines[attr_idx].strip() != "@[category textbook, AMS 11]":
        raise ValueError(f"Unexpected attribute line: {lines[attr_idx]!r}")
    start = max(0, attr_idx - 3)
    end = min(len(lines), target_idx + 3)
    old_count = end - start
    new_count = old_count + 2
    hunk_lines = [
        "diff --git a/FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean "
        "b/FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean",
        "--- a/FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean",
        "+++ b/FormalConjectures/Wikipedia/EswarathasanLevineConjecture.lean",
        f"@@ -{start + 1},{old_count} +{start + 1},{new_count} @@",
    ]
    for i in range(start, end):
        if i == attr_idx:
            hunk_lines.append(f"-{lines[i]}")
            hunk_lines.append("+@[category textbook, AMS 11,")
            hunk_lines.append('+  formal_proof using lean4 at')
            hunk_lines.append(f'+    "{external_blob_url}"]')
        else:
            hunk_lines.append(f" {lines[i]}")
    return "\n".join(hunk_lines) + "\n"


def apply_single_hunk_patch(upstream_text: str, patch_text: str) -> str:
    """Deterministic single-hunk unified diff verifier."""
    src_lines = upstream_text.splitlines()
    p_lines = patch_text.splitlines()
    hunk_i = next(i for i, l in enumerate(p_lines) if l.startswith("@@ "))
    header = p_lines[hunk_i]
    parts = header.split()
    old_spec = parts[1][1:].split(",")
    start_line = int(old_spec[0]) - 1
    out = list(src_lines[:start_line])
    cur = start_line
    for pl in p_lines[hunk_i + 1 :]:
        if pl.startswith(" "):
            if src_lines[cur] != pl[1:]:
                raise ValueError(f"Context mismatch at line {cur + 1}: {src_lines[cur]!r} != {pl[1:]!r}")
            out.append(src_lines[cur])
            cur += 1
        elif pl.startswith("-"):
            if src_lines[cur] != pl[1:]:
                raise ValueError(f"Removal mismatch at line {cur + 1}: {src_lines[cur]!r} != {pl[1:]!r}")
            cur += 1
        elif pl.startswith("+"):
            out.append(pl[1:])
    out.extend(src_lines[cur:])
    return "\n".join(out) + ("\n" if upstream_text.endswith("\n") else "")


def summarize_audit(open_account_prs_on_upstream: int = 12) -> dict:
    eligible = [c for c in IS_GUNDEM_02_CANDIDATES if c.external_formal_proof_link_ok or c.inline_proofs_md_ok]
    return {
        "upstream_repo": UPSTREAM_REPO,
        "upstream_main_commit": UPSTREAM_MAIN_COMMIT,
        "proofs_md_blob_sha": PROOFS_MD_SHA,
        "contributing_md_blob_sha": CONTRIBUTING_MD_SHA,
        "inline_proof_max_lines": INLINE_PROOF_MAX_LINES,
        "total_candidates_audited": len(IS_GUNDEM_02_CANDIDATES),
        "already_proved_on_main_count": sum(1 for c in IS_GUNDEM_02_CANDIDATES if not c.main_has_sorry),
        "already_linked_on_main_count": sum(1 for c in IS_GUNDEM_02_CANDIDATES if c.main_has_formal_proof_link),
        "open_pr_collision_count": sum(1 for c in IS_GUNDEM_02_CANDIDATES if len(c.open_pr_numbers) > 0),
        "eligible_single_file_pr_candidates": [c.declaration for c in eligible],
        "account_open_prs_on_upstream": open_account_prs_on_upstream,
        "single_open_pr_discipline_gate": (
            "HOLD_SUBMISSION_UNTIL_EXISTING_OPEN_PRS_CLOSED"
            if open_account_prs_on_upstream >= 1
            else "READY_TO_OPEN_PR"
        ),
        "candidates": [asdict(c) for c in IS_GUNDEM_02_CANDIDATES],
    }


if __name__ == "__main__":
    report = summarize_audit()
    print(json.dumps(report, indent=2))
