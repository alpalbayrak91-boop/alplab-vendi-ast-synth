# SPDX-License-Identifier: MIT
"""Palomar v0.4 Schema-Policy Drift Verifier and Lean 4 Tactic-Cone Import Pruner (v8.2).

Bridges the gap between permissive mathlib-initiative formalization.yaml v0.4
JSON Schema validation and PalomarRegistry/PalomarPolicy mechanical verification,
while pruning umbrella Lean 4 Mathlib.Tactic imports and rewriting deprecated
if_pos/if_neg rewrite rules for zero-warning lake --wfail builds.
"""

from __future__ import annotations

from dataclasses import dataclass, field
import math
import re
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple


PALOMAR_SOURCE_TYPES: Set[str] = {
    "paper",
    "book",
    "web discussion",
    "folklore",
    "original-proof",
    "other",
}

PALOMAR_SOURCE_RELATIONSHIPS: Set[str] = {
    "formalizes",
    "adapts",
    "independently-proves",
    "background",
    "other",
}

SUBSTANTIVE_SOURCE_RELATIONSHIPS: Set[str] = {
    "formalizes",
    "adapts",
    "independently-proves",
}

PALOMAR_RELATED_RELATIONSHIPS: Set[str] = {
    "builds-on",
    "adapts",
    "independent",
    "supersedes",
    "other",
}

ALLOWED_COMPARATOR_AXIOMS: Set[str] = {
    "propext",
    "Classical.choice",
    "Quot.sound",
}

TACTIC_MODULE_RULES: Tuple[Tuple[str, Tuple[str, ...]], ...] = (
    ("Mathlib.Tactic.Linarith", ("linarith", "nlinarith")),
    ("Mathlib.Tactic.Ring", ("ring", "ring_nf")),
    ("Mathlib.Tactic.FieldSimp", ("field_simp",)),
    ("Mathlib.Tactic.Positivity", ("positivity",)),
    ("Mathlib.Tactic.NormNum", ("norm_num",)),
    ("Mathlib.Tactic.NormCast", ("exact_mod_cast", "push_cast", "norm_cast", "assumption_mod_cast")),
    ("Mathlib.Tactic.Omega", ("omega",)),
)

TEMPLATE_SENTINEL_RE = re.compile(r"\ATEMPLATE(?::|\Z)")
RETIRED_FORM_RE = re.compile(r"PalomarSubmission/issues/new")
CANONICAL_SUBMIT_URL = "https://submit.palomar-registry.org/"


@dataclass(frozen=True)
class DriftFinding:
    code: str
    path: str
    message: str
    blocking: bool = True


@dataclass(frozen=True)
class PruneReport:
    rewritten_source: str
    removed_umbrella_imports: Tuple[str, ...]
    added_narrow_imports: Tuple[str, ...]
    replaced_if_pos_count: int
    replaced_if_neg_count: int
    has_module_header: bool
    tactic_footprint: Tuple[str, ...]


def _collect_template_sentinels(value: Any, path: str = "root") -> List[str]:
    hits: List[str] = []
    if isinstance(value, dict):
        for k, child in value.items():
            hits.extend(_collect_template_sentinels(child, f"{path}.{k}"))
    elif isinstance(value, list):
        for idx, child in enumerate(value):
            hits.extend(_collect_template_sentinels(child, f"{path}[{idx}]"))
    elif isinstance(value, str):
        if TEMPLATE_SENTINEL_RE.match(value.lstrip()):
            hits.append(path)
    return hits


def audit_palomar_metadata(
    metadata: Dict[str, Any],
    comparator_config: Optional[Dict[str, Any]] = None,
    readme_text: Optional[str] = None,
    observed_kernel_axioms: Optional[Sequence[str]] = None,
) -> List[DriftFinding]:
    """Return blocking and advisory schema-vs-policy findings for a Palomar repository."""
    findings: List[DriftFinding] = []

    if metadata.get("version") != "v0.4":
        findings.append(
            DriftFinding(
                code="VERSION_MISMATCH",
                path="version",
                message=f"Expected version 'v0.4', got {metadata.get('version')!r}.",
            )
        )

    for sentinel_path in _collect_template_sentinels(metadata):
        findings.append(
            DriftFinding(
                code="TEMPLATE_SENTINEL_RETAINED",
                path=sentinel_path,
                message="Unreplaced TEMPLATE sentinel string retained in formalization.yaml.",
            )
        )

    project = metadata.get("project")
    if not isinstance(project, dict):
        findings.append(DriftFinding("MISSING_PROJECT", "project", "Missing project mapping."))
    else:
        desc = project.get("description", "")
        if not isinstance(desc, str) or not (1 <= len(desc.strip()) <= 10000):
            findings.append(
                DriftFinding(
                    "INVALID_DESCRIPTION",
                    "project.description",
                    "project.description must be nonempty UTF-8 text of at most 10,000 characters.",
                )
            )
        for field_name in ("authors", "responsible_maintainers"):
            entries = project.get(field_name)
            if not isinstance(entries, list) or not entries or not all(isinstance(x, str) and x.strip() for x in entries):
                findings.append(
                    DriftFinding(
                        "INVALID_HUMAN_ROLE_LIST",
                        f"project.{field_name}",
                        f"project.{field_name} must be a nonempty list of human names.",
                    )
                )

    sources = metadata.get("sources")
    has_original_proof = False
    has_substantive_rel = False
    if not isinstance(sources, list) or not sources:
        findings.append(DriftFinding("MISSING_SOURCES", "sources", "sources must be a nonempty list."))
    else:
        for idx, src in enumerate(sources):
            spath = f"sources[{idx}]"
            if not isinstance(src, dict):
                findings.append(DriftFinding("INVALID_SOURCE_ITEM", spath, "Source item must be a mapping."))
                continue
            stype = src.get("type")
            if stype is not None and stype not in PALOMAR_SOURCE_TYPES:
                findings.append(
                    DriftFinding(
                        code="SOURCE_TYPE_DRIFT",
                        path=f"{spath}.type",
                        message=(
                            f"Source type {stype!r} passes permissive v0.4 JSON Schema "
                            f"but fails Palomar mechanical intake (allowed: {sorted(PALOMAR_SOURCE_TYPES)})."
                        ),
                    )
                )
            srel = src.get("relationship")
            if srel not in PALOMAR_SOURCE_RELATIONSHIPS:
                findings.append(
                    DriftFinding(
                        code="SOURCE_RELATIONSHIP_DRIFT",
                        path=f"{spath}.relationship",
                        message=f"Source relationship {srel!r} must be one of {sorted(PALOMAR_SOURCE_RELATIONSHIPS)}.",
                    )
                )
            if stype == "original-proof":
                has_original_proof = True
                if srel != "other":
                    findings.append(
                        DriftFinding(
                            code="ORIGINAL_PROOF_REL_VIOLATION",
                            path=f"{spath}.relationship",
                            message="An original-proof source entry must set relationship to 'other'.",
                        )
                    )
            if srel in SUBSTANTIVE_SOURCE_RELATIONSHIPS:
                has_substantive_rel = True
            sid = str(src.get("id", ""))
            if "github.com/" in sid and sid.endswith(".lean"):
                findings.append(
                    DriftFinding(
                        code="SOURCE_VS_RELATED_MISPLACEMENT",
                        path=f"{spath}.id",
                        message="Lean source repository belongs in related_formalizations rather than sources.",
                    )
                )

        if has_original_proof and has_substantive_rel:
            findings.append(
                DriftFinding(
                    code="ORIGIN_EXCLUSIVITY_VIOLATION",
                    path="sources",
                    message="Cannot mix type 'original-proof' with substantive source relationships.",
                )
            )
        elif not has_original_proof and not has_substantive_rel:
            findings.append(
                DriftFinding(
                    code="ORIGIN_MISSING_SUBSTANTIVE_SOURCE",
                    path="sources",
                    message="Source-based entries require at least one formalizes/adapts/independently-proves source.",
                )
            )

    related = metadata.get("related_formalizations", [])
    if not isinstance(related, list):
        findings.append(
            DriftFinding(
                "INVALID_RELATED_FORMALIZATIONS",
                "related_formalizations",
                "related_formalizations must be a list.",
            )
        )
    else:
        for idx, rel in enumerate(related):
            rpath = f"related_formalizations[{idx}]"
            if not isinstance(rel, dict):
                findings.append(DriftFinding("INVALID_RELATED_ITEM", rpath, "Item must be a mapping."))
                continue
            bad_keys = sorted(set(rel.keys()) - {"id", "relationship", "note"})
            if bad_keys:
                findings.append(
                    DriftFinding(
                        code="RELATED_SCHEMA_DRIFT",
                        path=rpath,
                        message=f"Non-canonical keys {bad_keys} in related_formalizations; use id, relationship, note.",
                    )
                )
            if not isinstance(rel.get("id"), str) or not rel["id"].strip():
                findings.append(
                    DriftFinding(
                        code="RELATED_MISSING_ID",
                        path=f"{rpath}.id",
                        message="Each related_formalizations entry requires a nonempty 'id'.",
                    )
                )
            rrel = rel.get("relationship")
            if rrel is not None and rrel not in PALOMAR_RELATED_RELATIONSHIPS:
                findings.append(
                    DriftFinding(
                        code="RELATED_RELATIONSHIP_DRIFT",
                        path=f"{rpath}.relationship",
                        message=f"Relationship {rrel!r} not in {sorted(PALOMAR_RELATED_RELATIONSHIPS)}.",
                    )
                )

    status = metadata.get("status")
    if isinstance(status, dict):
        axioms = status.get("axioms")
        expected_axioms: Set[str] = set(observed_kernel_axioms or ())
        if comparator_config and isinstance(comparator_config.get("permitted_axioms"), list):
            expected_axioms.update(comparator_config["permitted_axioms"])
        if isinstance(axioms, list) and len(axioms) == 0 and expected_axioms:
            findings.append(
                DriftFinding(
                    code="AXIOM_UNDISCLOSED_DRIFT",
                    path="status.axioms",
                    message=(
                        f"status.axioms is [] while comparator/kernel uses {sorted(expected_axioms)}; "
                        "v0.4 requires listing standard axioms explicitly."
                    ),
                )
            )

    if comparator_config is not None:
        allowed_keys = {
            "challenge_module",
            "solution_module",
            "theorem_names",
            "definition_names",
            "permitted_axioms",
            "enable_nanoda",
        }
        extra_comp = sorted(set(comparator_config.keys()) - allowed_keys)
        if extra_comp:
            findings.append(
                DriftFinding(
                    code="COMPARATOR_FORBIDDEN_KEY",
                    path="comparator.json",
                    message=f"Unsupported comparator.json keys rejected by Palomar: {extra_comp}.",
                )
            )
        perm = set(comparator_config.get("permitted_axioms", []))
        illegal_ax = sorted(perm - ALLOWED_COMPARATOR_AXIOMS)
        if illegal_ax:
            findings.append(
                DriftFinding(
                    code="COMPARATOR_ILLEGAL_AXIOM",
                    path="comparator.json.permitted_axioms",
                    message=f"Illegal axioms in comparator.json: {illegal_ax}.",
                )
            )

    if readme_text is not None:
        if CANONICAL_SUBMIT_URL not in readme_text:
            findings.append(
                DriftFinding(
                    code="README_MISSING_SUBMIT_URL",
                    path="README.md",
                    message=f"README.md must reference {CANONICAL_SUBMIT_URL}.",
                )
            )
        if RETIRED_FORM_RE.search(readme_text):
            findings.append(
                DriftFinding(
                    code="README_RETIRED_SUBMIT_FORM",
                    path="README.md",
                    message="README.md contains retired PalomarSubmission/issues/new URL.",
                )
            )

    return findings


def strip_lean_comments_and_strings(source: str) -> str:
    """Replace comments and string literals with whitespace of identical line structure."""
    out: List[str] = []
    i = 0
    n = len(source)
    while i < n:
        if source.startswith("--", i):
            end = source.find("\n", i + 2)
            if end < 0:
                out.append(" " * (n - i))
                break
            out.append(" " * (end - i) + "\n")
            i = end + 1
        elif source.startswith("/-", i):
            depth = 1
            j = i + 2
            while j < n and depth > 0:
                if source.startswith("/-", j):
                    depth += 1
                    j += 2
                elif source.startswith("-/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            segment = source[i:j]
            out.append("".join("\n" if ch == "\n" else " " for ch in segment))
            i = j
        elif source[i] == '"':
            j = i + 1
            while j < n:
                if source[j] == "\\":
                    j += 2
                elif source[j] == '"':
                    j += 1
                    break
                else:
                    j += 1
            segment = source[i:j]
            out.append("".join("\n" if ch == "\n" else " " for ch in segment))
            i = j
        else:
            out.append(source[i])
            i += 1
    return "".join(out)


def check_lean_module_header(source: str) -> bool:
    """Check whether a Lean 4 file begins with the `module` keyword outside plain comments."""
    idx = 0
    n = len(source)
    while idx < n:
        if source[idx] in " \r\n":
            idx += 1
        elif source.startswith("--", idx):
            end = source.find("\n", idx + 2)
            idx = n if end < 0 else end + 1
        elif source.startswith("/-", idx) and not source.startswith(("/--", "/-!"), idx):
            idx += 3
            depth = 1
            while idx < n and depth > 0:
                if source.startswith("/-", idx):
                    depth += 1
                    idx += 2
                elif source.startswith("-/", idx):
                    depth -= 1
                    idx += 2
                else:
                    idx += 1
            if depth > 0:
                return False
        else:
            if not source.startswith("module", idx):
                return False
            after = idx + 6
            return after == n or source[after] in " \t\r\n"
    return False


_RW_BRACKET_RE = re.compile(r"\b(rw|simp|simp_rw|erw)(\s*(?:only)?\s*\[)([^\]]*)(\])")
_IF_POS_ITEM_RE = re.compile(r"(?<![\w.])if_pos(?=\s+[^\],]+|\s*,|\s*\Z)")
_IF_NEG_ITEM_RE = re.compile(r"(?<![\w.])if_neg(?=\s+[^\],]+|\s*,|\s*\Z)")
_IMPORT_LINE_RE = re.compile(r"^(\s*(?:public\s+)?import\s+)([A-Za-z0-9_.]+)\s*\Z")


def prune_lean4_module(source: str) -> PruneReport:
    """Prune umbrella Mathlib.Tactic imports and rewrite deprecated if_pos/if_neg inside rw/simp."""
    masked = strip_lean_comments_and_strings(source)
    has_header = check_lean_module_header(source)

    used_modules: List[str] = []
    footprint: List[str] = []
    for mod_name, keywords in TACTIC_MODULE_RULES:
        matched_any = False
        for kw in keywords:
            if re.search(rf"(?<![A-Za-z0-9_'.]){re.escape(kw)}(?![A-Za-z0-9_'.])", masked):
                matched_any = True
                footprint.append(kw)
        if matched_any:
            used_modules.append(mod_name)

    lines = source.splitlines(keepends=True)
    masked_lines = masked.splitlines(keepends=True)

    existing_imports: Set[str] = set()
    for mline in masked_lines:
        m = _IMPORT_LINE_RE.match(mline.rstrip("\r\n"))
        if m:
            existing_imports.add(m.group(2))

    removed_umbrellas: List[str] = []
    added_narrows: List[str] = []
    new_lines: List[str] = []

    for orig_line, mask_line in zip(lines, masked_lines):
        m = _IMPORT_LINE_RE.match(mask_line.rstrip("\r\n"))
        if m and m.group(2) in {"Mathlib.Tactic", "Mathlib"}:
            prefix = m.group(1)
            umbrella = m.group(2)
            removed_umbrellas.append(umbrella)
            newline = "\r\n" if orig_line.endswith("\r\n") else ("\n" if orig_line.endswith("\n") else "")
            for mod_name in used_modules:
                if mod_name not in existing_imports:
                    new_lines.append(f"{prefix}{mod_name}{newline}")
                    existing_imports.add(mod_name)
                    added_narrows.append(mod_name)
            continue
        new_lines.append(orig_line)

    joined = "".join(new_lines)
    masked_after = strip_lean_comments_and_strings(joined)

    if_pos_count = 0
    if_neg_count = 0
    rebuilt: List[str] = []
    last_idx = 0
    for match in _RW_BRACKET_RE.finditer(masked_after):
        start_inner, end_inner = match.span(3)
        rebuilt.append(joined[last_idx:start_inner])
        inner_orig = joined[start_inner:end_inner]
        inner_mask = masked_after[start_inner:end_inner]
        if inner_orig == inner_mask:
            inner_new, n_pos = _IF_POS_ITEM_RE.subn("ite_eq_left", inner_orig)
            inner_new, n_neg = _IF_NEG_ITEM_RE.subn("ite_eq_right", inner_new)
            if_pos_count += n_pos
            if_neg_count += n_neg
            rebuilt.append(inner_new)
        else:
            rebuilt.append(inner_orig)
        last_idx = end_inner
    rebuilt.append(joined[last_idx:])

    return PruneReport(
        rewritten_source="".join(rebuilt),
        removed_umbrella_imports=tuple(removed_umbrellas),
        added_narrow_imports=tuple(added_narrows),
        replaced_if_pos_count=if_pos_count,
        replaced_if_neg_count=if_neg_count,
        has_module_header=has_header,
        tactic_footprint=tuple(footprint),
    )


def compute_closure_vendi_efficiency(
    umbrella_jobs: int,
    pruned_jobs: int,
    module_tactic_footprints: Sequence[Sequence[str]],
) -> Dict[str, float]:
    """Compute Lake job-closure compression and order-2 Vendi effective diversity across modules."""
    if umbrella_jobs <= 0 or pruned_jobs <= 0 or pruned_jobs > umbrella_jobs:
        raise ValueError("Job counts must satisfy 0 < pruned_jobs <= umbrella_jobs.")
    compression_ratio = 1.0 - (pruned_jobs / float(umbrella_jobs))

    vocab = sorted({tok for fp in module_tactic_footprints for tok in fp})
    m = len(module_tactic_footprints)
    if m == 0 or not vocab:
        return {
            "closure_compression_ratio": round(compression_ratio, 6),
            "vendi_q2": 1.0 if m > 0 else 0.0,
            "effective_cone_efficiency": round(compression_ratio, 6),
        }

    vecs: List[List[float]] = []
    for fp in module_tactic_footprints:
        counts = {tok: 0.0 for tok in vocab}
        for tok in fp:
            counts[tok] += 1.0
        norm = math.sqrt(sum(v * v for v in counts.values()))
        if norm > 0.0:
            vecs.append([counts[tok] / norm for tok in vocab])
        else:
            vecs.append([0.0 for _ in vocab])

    # Normalized cosine kernel K_ij / m; order-2 Vendi score = 1 / sum_{i,j} (K_ij / m)^2
    frob_sq = 0.0
    for i in range(m):
        for j in range(m):
            dot = sum(vecs[i][d] * vecs[j][d] for d in range(len(vocab)))
            frob_sq += (dot / m) ** 2
    vendi_q2 = (1.0 / frob_sq) if frob_sq > 0.0 else 1.0

    return {
        "closure_compression_ratio": round(compression_ratio, 6),
        "vendi_q2": round(vendi_q2, 6),
        "effective_cone_efficiency": round(compression_ratio * vendi_q2, 6),
    }
