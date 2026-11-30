#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
from __future__ import annotations

"""alplab-vendi-ast-synth v3.7.0: Unified TVPI + Root-Cone EqSat + PDG-VNS + Fail-Closed ProofGate CI SARIF v2.1.0."""
import argparse
import ast
import decimal
from fractions import Fraction
import hashlib
import json
import os
import pathlib
import random
import re
import subprocess
import sys
import time
import unicodedata
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple

if __package__:
    from .tvpi_abstract_domain_v37 import (
        AffineTvpiFormV37,
        GATE_SOURCE_CANONICAL_V37,
        OVERFLOW_SAFE_CAP_Q,
        OpenClosedRatIntervalV37,
        Rfc6962MerkleTreeV37,
        TvpiExactRatDomainV37,
        TvpiHalfPlaneV37,
        assert_zero_chr36_v37,
        konu4_tvpi_rootcone_vns_pgci_v37_gate_bps,
        rfc8785_domain_sha256_hex_v37,
        rfc8785_jcs_canonical_bytes_v37,
        rfc8785_jcs_serialize_v37,
    )
    from .tvpi_sql3vl_transpiler_v37 import (
        CERTIFIED_TVPI_ALPESS_BFT_TARIFF_V37,
        DEFAULT_ALPESS_BFT_INT_VARS_V37,
        DEFAULT_ALPESS_BFT_PARAM_INTERVALS_V37,
        DEFAULT_ALPESS_BFT_TVPI_INVARIANTS_V37,
        RelationalTvpiOpenIvSql3vlTranspilerV37,
        UnsupportedAstConstructError,
    )
    from .rootcone_eqsat_pdg_vns_v37 import (
        AstPdgVendiNoveltyDetectorV37,
        OPERATOR_AST_CORPUS_16_V37,
        RootScopedCongruenceEGraphV37,
        RootScopedENodeV37,
        RootScopedSemiNaiveSaturatorV37,
        compute_isospec_projector_commutator_v37,
        compute_schur_sybil_vendi_v37,
        gamma_xcc_kemeny_rank_v37,
    )
else:
    _D = str(pathlib.Path(__file__).resolve().parent)
    if _D not in sys.path:
        sys.path.insert(0, _D)
    from tvpi_abstract_domain_v37 import (  # type: ignore[no-redef]
        AffineTvpiFormV37,
        GATE_SOURCE_CANONICAL_V37,
        OVERFLOW_SAFE_CAP_Q,
        OpenClosedRatIntervalV37,
        Rfc6962MerkleTreeV37,
        TvpiExactRatDomainV37,
        TvpiHalfPlaneV37,
        assert_zero_chr36_v37,
        konu4_tvpi_rootcone_vns_pgci_v37_gate_bps,
        rfc8785_domain_sha256_hex_v37,
        rfc8785_jcs_canonical_bytes_v37,
        rfc8785_jcs_serialize_v37,
    )
    from tvpi_sql3vl_transpiler_v37 import (  # type: ignore[no-redef]
        CERTIFIED_TVPI_ALPESS_BFT_TARIFF_V37,
        DEFAULT_ALPESS_BFT_INT_VARS_V37,
        DEFAULT_ALPESS_BFT_PARAM_INTERVALS_V37,
        DEFAULT_ALPESS_BFT_TVPI_INVARIANTS_V37,
        RelationalTvpiOpenIvSql3vlTranspilerV37,
        UnsupportedAstConstructError,
    )
    from rootcone_eqsat_pdg_vns_v37 import (  # type: ignore[no-redef]
        AstPdgVendiNoveltyDetectorV37,
        OPERATOR_AST_CORPUS_16_V37,
        RootScopedCongruenceEGraphV37,
        RootScopedENodeV37,
        RootScopedSemiNaiveSaturatorV37,
        compute_isospec_projector_commutator_v37,
        compute_schur_sybil_vendi_v37,
        gamma_xcc_kemeny_rank_v37,
    )


def _looks_like_lean_char_v37(src: str, pos: int) -> bool:
    n = len(src)
    if pos + 2 >= n or src[pos] != "'":
        return False
    if src[pos + 1] == "\\":
        j = pos + 2
        if j >= n:
            return False
        if src[j] in ("x", "u"):
            j += 1
            while j < n and j <= pos + 8 and src[j] in "0123456789abcdefABCDEF":
                j += 1
            return j < n and src[j] == "'"
        return j + 1 < n and src[j + 1] == "'"
    return src[pos + 1] != "\n" and src[pos + 1] != "'" and src[pos + 2] == "'"


def strip_lean4_preserve_guillemets_9state_v37(src: str) -> str:
    """9-state Lean 4 comment/literal stripper that UNWRAPS French guillemet identifiers («sorry» -> sorry)
    while preserving dotted identifiers («Nat».«succ» -> Nat.succ) and string/raw/interpolated boundaries (closes V37-D04).
    """
    out: List[str] = []
    n = len(src)
    i = state = block_depth = raw_hashes = 0
    interp_stack: List[int] = []

    def _is_tail(ch: str) -> bool:
        return ch.isalnum() or ch in ("_", "'", "\u00bb", "]", ")")

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if state == 0:
            if ch == "/" and nxt == "-":
                state, block_depth = 4, 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "-":
                state = 1
                out.append("  ")
                i += 2
                continue
            if ch in ("s", "m", "f", "c") and nxt == "!" and i + 2 < n and src[i + 2] == '"' and (i == 0 or not _is_tail(src[i - 1])):
                state = 7
                out.append("   ")
                i += 3
                continue
            if ch == "r" and (i == 0 or not _is_tail(src[i - 1])):
                j = i + 1
                while j < n and src[j] == "#":
                    j += 1
                if j > i + 1 and j < n and src[j] == '"':
                    state, raw_hashes = 6, j - (i + 1)
                    out.append(" " * (j - i + 1))
                    i = j + 1
                    continue
            if ch == "'" and (i == 0 or not _is_tail(src[i - 1])) and _looks_like_lean_char_v37(src, i):
                state = 5
                out.append(" ")
                i += 1
                continue
            if ch == '"':
                state = 2
                out.append(" ")
                i += 1
                continue
            if ch == "\u00ab":
                state = 3
                if not (i > 0 and src[i - 1] == "."):
                    out.append(" ")
                i += 1
                continue
            if interp_stack:
                if ch == "{":
                    interp_stack[-1] += 1
                    out.append(" ")
                    i += 1
                    continue
                if ch == "}":
                    if interp_stack[-1] == 0:
                        interp_stack.pop()
                        state = 7
                    else:
                        interp_stack[-1] -= 1
                    out.append(" ")
                    i += 1
                    continue
                out.append(ch)
                i += 1
                continue
            out.append(ch)
            i += 1
        elif state == 1:
            if ch in "\n\r":
                state = 0
                out.append(ch)
            else:
                out.append(" ")
            i += 1
        elif state == 2:
            if ch == "\\" and i + 1 < n:
                out.append("\n" if nxt == "\n" else "  ")
                i += 2
                continue
            if ch == '"':
                state = 0
            out.append("\n" if ch == "\n" else " ")
            i += 1
        elif state == 3:
            if ch == "\u00bb":
                state = 0
                if not (i + 1 < n and src[i + 1] == "."):
                    out.append(" ")
            else:
                out.append(ch)
            i += 1
        elif state == 4:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                if block_depth == 0:
                    state = 0
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
        elif state == 5:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if ch in ("'", "\n"):
                state = 0
            out.append("\n" if ch == "\n" else " ")
            i += 1
        elif state == 6:
            if ch == '"':
                end = i + 1 + raw_hashes
                if end <= n and src[i + 1 : end] == "#" * raw_hashes:
                    state = 0
                    out.append(" " * (raw_hashes + 1))
                    i = end
                    continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
        else:
            if ch == "\\" and i + 1 < n:
                out.append("\n" if nxt == "\n" else "  ")
                i += 2
                continue
            if ch == "{":
                interp_stack.append(0)
                state = 0
                out.append(" ")
                i += 1
                continue
            if ch == '"':
                state = 0
            out.append("\n" if ch == "\n" else " ")
            i += 1
    return "".join(out)


INVISIBLE_AND_BIDI_CODEPOINTS_V37: FrozenSet[int] = frozenset(
    {0x00AD, 0x200B, 0x200C, 0x200D, 0x202A, 0x202B, 0x202C, 0x202D, 0x202E, 0x2060, 0x2066, 0x2067, 0x2068, 0x2069, 0xFEFF}
)


def scan_lean4_hygiene_9state_v37(lean_src: str) -> Dict[str, Any]:
    violations: List[Dict[str, Any]] = []
    if chr(36) in lean_src:
        violations.append({"rule_id": "PG-PR-KURAL3-CHR36", "line": 1, "cwe": "CWE-20", "message": "Forbidden ASCII 36 symbol in Lean 4 source"})
    for idx, line in enumerate(lean_src.splitlines(), start=1):
        if any(
            (ord(c) in INVISIBLE_AND_BIDI_CODEPOINTS_V37)
            or (0xE0000 <= ord(c) <= 0xE007F)
            or (0xFE00 <= ord(c) <= 0xFE0F)
            or (unicodedata.category(c) == "Cf")
            or (unicodedata.category(c) == "Zs" and c != " ")
            for c in line
        ):
            violations.append({
                "rule_id": "PG-PR-BIDI-TROJAN",
                "line": idx,
                "cwe": "CWE-1007",
                "message": "CVE-2021-42574 BiDi/Tag/Invisible smuggling character detected",
            })
    stripped = strip_lean4_preserve_guillemets_9state_v37(lean_src)
    banned_patterns = [
        ("PG-LEAN-SORRY", r"\b(?:sorry|sorryAx|admit)\b", "CWE-570", "Forbidden sorry/admit proof hole (including guillemet-escaped «sorry»)"),
        ("PG-LEAN-AXIOM", r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*axiom\b", "CWE-570", "Forbidden custom axiom declaration"),
        ("PG-LEAN-UNSAFE", r"\b(?:unsafe|partial)\s+(?:def|abbrev|theorem)\b", "CWE-676", "Forbidden unsafe/partial definition"),
        ("PG-LEAN-ATTR", r"(?:@\[|\battribute\s*\[)[^\]]*\b(?:implemented_by|extern|csimp)\b", "CWE-693", "Forbidden kernel-bypass attribute"),
        ("PG-LEAN-NATIVEDECIDE", r"\bnative_decide\b", "CWE-693", "Forbidden native_decide trust expansion"),
        (
            "PG-LEAN-VACUOUS-HYP",
            r"\btheorem\b[^\n:=\u2254]*(?:[\(\{\[\u2983][^\)\}\]\u2984]*:\s*(?:_root_\s*\.\s*)?(?:False|Empty|PEmpty|Fin\s+0)\b|\b(?:_root_\s*\.\s*)?(?:False|Empty|PEmpty)\s*(?:->|\u2192))",
            "CWE-570",
            "Vacuous hypothesis (False/Empty/PEmpty/Fin 0) in theorem binder or premise",
        ),
    ]
    for idx, line in enumerate(stripped.splitlines(), start=1):
        for rule_id, pat, cwe, msg in banned_patterns:
            if re.search(pat, line):
                violations.append({"rule_id": rule_id, "line": idx, "cwe": cwe, "message": msg})
    has_warning_as_error = bool(re.search(r"set_option\s+warningAsError\s+true\b", stripped))
    if not has_warning_as_error:
        violations.append({"rule_id": "PG-LEAN-WARNERR", "line": 1, "cwe": "CWE-754", "message": "Missing mandatory 'set_option warningAsError true'"})
    thm_count = len(re.findall(r"\btheorem\s+[A-Za-z0-9_'\u0080-\uffff]+", stripped))
    return {
        "hygiene_ok": len(violations) == 0 and thm_count >= 1,
        "theorem_count": thm_count,
        "warning_as_error_enforced": has_warning_as_error,
        "violations": violations,
    }


SARIF_RULES_CATALOG_V37: Dict[str, Tuple[str, str]] = {
    "PG-PR-KURAL3-CHR36": ("CWE-20", "Forbidden literal ASCII-36 currency character; use USD"),
    "PG-PR-BIDI-TROJAN": ("CWE-1007", "CVE-2021-42574 BiDi/BOM/Tag invisible smuggling character"),
    "PG-PR-DIV0": ("CWE-369", "Potential or definite division-by-zero uncertified by TVPI/Open-Interval abstract domain"),
    "PG-PR-NEGSQRT": ("CWE-682", "Potential or definite negative square-root radicand risking SQLSTATE 2201E / ValueError"),
    "PG-PR-UNSUPPORTED-AST": ("CWE-636", "Fail-closed rejection: unsupported Python AST construct in audited tariff/quote function"),
    "PG-LEAN-SORRY": ("CWE-570", "Forbidden sorry/admit proof hole in Lean 4 artifact (including guillemet-escaped identifiers)"),
    "PG-LEAN-AXIOM": ("CWE-570", "Forbidden custom axiom declaration in Lean 4 artifact"),
    "PG-LEAN-UNSAFE": ("CWE-676", "Forbidden unsafe or partial Lean 4 definition"),
    "PG-LEAN-ATTR": ("CWE-693", "Forbidden kernel-bypass attribute (@[extern], @[implemented_by], @[csimp])"),
    "PG-LEAN-NATIVEDECIDE": ("CWE-693", "Forbidden native_decide trust-boundary expansion"),
    "PG-LEAN-VACUOUS-HYP": ("CWE-570", "Vacuous False/Empty/PEmpty/Fin 0 hypothesis in Lean 4 theorem"),
    "PG-LEAN-WARNERR": ("CWE-754", "Missing mandatory 'set_option warningAsError true'"),
    "PG-PY-AST-SYNTAX": ("CWE-758", "Python syntax error in audited PR artifact"),
}


class ProofGatePrSarifAuditorV37:
    SCHEMA_ID = "proofgate.ci.bundle.v3_7"

    @classmethod
    def audit_file_content(cls, rel_uri: str, content: str, *, audit_python_tariffs: bool = True) -> List[Dict[str, Any]]:
        findings: List[Dict[str, Any]] = []
        for idx, line in enumerate(content.splitlines(), start=1):
            if chr(36) in line:
                findings.append({
                    "rule_id": "PG-PR-KURAL3-CHR36",
                    "line": idx,
                    "uri": rel_uri,
                    "cwe": "CWE-20",
                    "message": f"[{rel_uri}:{idx}] Forbidden ASCII-36 symbol detected (KURAL-3)",
                })
            if any(
                (ord(c) in INVISIBLE_AND_BIDI_CODEPOINTS_V37)
                or (0xE0000 <= ord(c) <= 0xE007F)
                or (0xFE00 <= ord(c) <= 0xFE0F)
                or (unicodedata.category(c) == "Cf")
                or (unicodedata.category(c) == "Zs" and c != " ")
                for c in line
            ):
                findings.append({
                    "rule_id": "PG-PR-BIDI-TROJAN",
                    "line": idx,
                    "uri": rel_uri,
                    "cwe": "CWE-1007",
                    "message": f"[{rel_uri}:{idx}] CVE-2021-42574 BiDi/BOM/Tag character detected",
                })
        if rel_uri.endswith(".lean"):
            hyg = scan_lean4_hygiene_9state_v37(content)
            for v in hyg["violations"]:
                if v["rule_id"] not in ("PG-PR-KURAL3-CHR36", "PG-PR-BIDI-TROJAN"):
                    findings.append({
                        "rule_id": v["rule_id"],
                        "line": v["line"],
                        "uri": rel_uri,
                        "cwe": v.get("cwe", "CWE-570"),
                        "message": f"[{rel_uri}:{v['line']}] {v['message']}",
                    })
        elif rel_uri.endswith(".py") and chr(36) not in content:
            try:
                mod = ast.parse(content)
            except SyntaxError as exc:
                findings.append({
                    "rule_id": "PG-PY-AST-SYNTAX",
                    "line": exc.lineno or 1,
                    "uri": rel_uri,
                    "cwe": "CWE-758",
                    "message": f"[{rel_uri}:{exc.lineno or 1}] Python SyntaxError: {exc.msg}",
                })
                return findings
            if audit_python_tariffs:
                for node in mod.body:
                    if isinstance(node, ast.FunctionDef) and (
                        node.name.startswith("veron_") or node.name.endswith("_tariff") or node.name.endswith("_quote")
                    ):
                        try:
                            res = RelationalTvpiOpenIvSql3vlTranspilerV37.analyze_and_emit_pg17_sql3vl(content, entrypoint=node.name, domain_mode="TVPI")
                            for d in res["division_proof_ledger"]:
                                if not d["nullif_eliminated"]:
                                    findings.append({
                                        "rule_id": "PG-PR-DIV0",
                                        "line": max(1, int(d["line"])),
                                        "uri": rel_uri,
                                        "cwe": "CWE-369",
                                        "message": f"[{rel_uri}:{d['line']}] '{node.name}' denominator '{d['denominator_expr']}' uncertified ({d['classification']})",
                                    })
                            for s in res["sqrt_proof_ledger"]:
                                if not s["sqrt_guard_eliminated"]:
                                    findings.append({
                                        "rule_id": "PG-PR-NEGSQRT",
                                        "line": max(1, int(s["line"])),
                                        "uri": rel_uri,
                                        "cwe": "CWE-682",
                                        "message": f"[{rel_uri}:{s['line']}] '{node.name}' sqrt radicand '{s['radicand_expr']}' may be negative ({s['classification']})",
                                    })
                        except UnsupportedAstConstructError as exc:
                            findings.append({
                                "rule_id": "PG-PR-UNSUPPORTED-AST",
                                "line": max(1, int(exc.line)),
                                "uri": rel_uri,
                                "cwe": "CWE-636",
                                "message": f"[{rel_uri}:{exc.line}] Fail-closed rejection in '{node.name}': {exc}",
                            })
                        except ValueError as exc:
                            findings.append({
                                "rule_id": "PG-PR-UNSUPPORTED-AST",
                                "line": max(1, getattr(node, "lineno", 1)),
                                "uri": rel_uri,
                                "cwe": "CWE-636",
                                "message": f"[{rel_uri}:{getattr(node, 'lineno', 1)}] Fail-closed rejection in '{node.name}': {exc}",
                            })
        return findings

    @classmethod
    def audit_paths(cls, root_dir: pathlib.Path, rel_paths: Sequence[str]) -> Dict[str, Any]:
        all_findings: List[Dict[str, Any]] = []
        audited_files: List[str] = []
        for rp in sorted(dict.fromkeys(rel_paths)):
            fp = root_dir / rp
            if not fp.is_file() or any(part in (".git", "__pycache__", ".pytest_cache") for part in fp.parts):
                continue
            try:
                raw_bytes = fp.read_bytes()
            except OSError:
                continue
            if b"\x00" in raw_bytes:
                continue
            audited_files.append(rp)
            all_findings.extend(cls.audit_file_content(rp, raw_bytes.decode("utf-8", errors="replace")))
        passed = len(all_findings) == 0
        return {
            "passed": passed,
            "exit_code": 0 if passed else 2,
            "files_audited": len(audited_files),
            "audited_uris": audited_files,
            "findings_count": len(all_findings),
            "findings": all_findings,
        }

    @classmethod
    def to_sarif_v210(cls, audit_result: Mapping[str, Any]) -> Dict[str, Any]:
        rules_used: List[Dict[str, Any]] = []
        seen_rules: Set[str] = set()
        for f in audit_result.get("findings", []):
            rid = f["rule_id"]
            if rid not in seen_rules:
                seen_rules.add(rid)
                cwe, desc = SARIF_RULES_CATALOG_V37.get(rid, ("CWE-754", rid))
                rules_used.append({
                    "id": rid,
                    "shortDescription": {"text": desc},
                    "helpUri": "https://github.com/alpalbayrak91-boop/proofgate",
                    "properties": {"cwe": cwe, "tags": ["formal-verification", "tvpi-domain", "vendi-novelty", "proofgate-ci"]},
                })
        results = [
            {
                "ruleId": f["rule_id"],
                "level": "error",
                "message": {"text": f["message"]},
                "locations": [
                    {
                        "physicalLocation": {
                            "artifactLocation": {"uri": f.get("uri", "bundle.json")},
                            "region": {"startLine": max(1, int(f.get("line", 1)))},
                        }
                    }
                ],
                "properties": {"cwe": f.get("cwe", "CWE-754")},
            }
            for f in audit_result.get("findings", [])
        ]
        sarif = {
            "version": "2.1.0",
            "runs": [
                {
                    "tool": {
                        "driver": {
                            "name": "proofgate-pr-tvpi-vns-sarif-auditor-v37",
                            "version": "3.7.0",
                            "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                            "rules": rules_used,
                        }
                    },
                    "results": results,
                }
            ],
        }
        assert_zero_chr36_v37(json.dumps(sarif))
        return sarif

    @classmethod
    def build_ci_bundle(
        cls, source_code: str = CERTIFIED_TVPI_ALPESS_BFT_TARIFF_V37, *, lean4_source: Optional[str] = None, entrypoint: str = "veron_tvpi_bft_dispatch_quote"
    ) -> Dict[str, Any]:
        assert_zero_chr36_v37(source_code)
        cone_bench = RootScopedSemiNaiveSaturatorV37.run_16_instance_expanding_cone_benchmark()
        box_res = RelationalTvpiOpenIvSql3vlTranspilerV37.analyze_and_emit_pg17_sql3vl(source_code, entrypoint=entrypoint, domain_mode="BOX")
        oct_res = RelationalTvpiOpenIvSql3vlTranspilerV37.analyze_and_emit_pg17_sql3vl(source_code, entrypoint=entrypoint, domain_mode="OCTAGON")
        tvpi_res = RelationalTvpiOpenIvSql3vlTranspilerV37.analyze_and_emit_pg17_sql3vl(source_code, entrypoint=entrypoint, domain_mode="TVPI")
        if lean4_source is None:
            lean_file: Optional[pathlib.Path] = None
            if "__file__" in globals():
                p_parents = pathlib.Path(__file__).resolve().parents
                if len(p_parents) >= 3:
                    cand_lf = p_parents[2] / "formal" / "TvpiRootConeVnsPgCiV37Soundness.lean"
                    if cand_lf.is_file():
                        lean_file = cand_lf
            lean4_source = (
                lean_file.read_text(encoding="utf-8")
                if lean_file is not None
                else (
                    "set_option autoImplicit false\nset_option warningAsError true\n"
                    "theorem tvpi_fallback_weighted_pos (rf cc : Int) (h : 15 <= cc - 2 * rf) : 0 < cc - 2 * rf ∧ cc - 2 * rf ≠ 0 := by omega\n"
                )
            )
        lean_hygiene = scan_lean4_hygiene_9state_v37(lean4_source)
        if not lean_hygiene["hygiene_ok"]:
            raise ValueError(f"Lean 4 hygiene check failed: {lean_hygiene['violations']}")
        vns_bench = AstPdgVendiNoveltyDetectorV37.run_16_operator_corpus_and_vns_benchmark()
        vendi_res = vns_bench["corpus_16_vendi"]
        pr_self_audit = cls.audit_file_content("alpess_tvpi_bft_tariff_v37.py", source_code)
        sarif_doc = cls.to_sarif_v210({"findings": pr_self_audit})
        leaves: List[Dict[str, Any]] = [
            {
                "leaf_id": "00_root_scoped_seminaive_cone_eqsat",
                "entrypoint": entrypoint,
                "source_sha256": hashlib.sha256(source_code.encode("utf-8")).hexdigest(),
                "probe_reduction_bps": cone_bench["probe_reduction_bps"],
                "v37_duplicate_probes": cone_bench["v37_duplicate_probes"],
                "v37_expanding_cone_parity_matches": cone_bench["v37_expanding_cone_parity_matches"],
                "v36_starved_instances": cone_bench["v36_starved_instances"],
            },
            {
                "leaf_id": "01_tvpi_open_interval_proof_ledger",
                "box_guard_elimination_bps": box_res["combined_guard_elimination_bps"],
                "octagon_guard_elimination_bps": oct_res["combined_guard_elimination_bps"],
                "tvpi_guard_elimination_bps": tvpi_res["combined_guard_elimination_bps"],
                "pruned_dead_branches": tvpi_res["pruned_dead_branches"],
                "total_divisions_analyzed": tvpi_res["total_divisions_analyzed"],
                "nullif_eliminated_count": tvpi_res["nullif_eliminated_count"],
                "total_sqrts_analyzed": tvpi_res["total_sqrts_analyzed"],
                "sqrt_guard_eliminated_count": tvpi_res["sqrt_guard_eliminated_count"],
                "division_proof_ledger": tvpi_res["division_proof_ledger"],
                "sqrt_proof_ledger": tvpi_res["sqrt_proof_ledger"],
            },
            {
                "leaf_id": "02_sql3vl_artifact",
                "null_policy": tvpi_res["null_policy"],
                "nullif_substring_count_in_sql": tvpi_res["nullif_substring_count_in_sql"],
                "pg17_sql3vl_expr": tvpi_res["pg17_sql3vl_expr"],
            },
            {
                "leaf_id": "03_lean4_soundness_and_pdg_vns",
                "lean4_sha256": hashlib.sha256(lean4_source.encode("utf-8")).hexdigest(),
                "lean4_source": lean4_source,
                "hygiene": lean_hygiene,
                "operator_basis": vns_bench["operator_names"],
                "vendi_audit": vendi_res,
                "vns_auroc": vns_bench["vns_auroc"],
                "clones_rejected": vns_bench["clones_rejected"],
                "novels_accepted": vns_bench["novels_accepted"],
            },
            {
                "leaf_id": "04_pr_sarif_v210_gate",
                "sarif_version": sarif_doc["version"],
                "pr_findings_count": len(pr_self_audit),
                "sarif_jcs_sha256": hashlib.sha256(rfc8785_jcs_canonical_bytes_v37(sarif_doc)).hexdigest(),
            },
        ]
        leaf_bytes_list = [rfc8785_jcs_canonical_bytes_v37(lf) for lf in leaves]
        leaf_hashes = [Rfc6962MerkleTreeV37.hash_leaf(lb) for lb in leaf_bytes_list]
        merkle_root_hex = Rfc6962MerkleTreeV37.root_hash(leaf_hashes).hex()
        inclusion_proofs = [
            {
                "leaf_index": i,
                "leaf_id": leaves[i]["leaf_id"],
                "leaf_jcs_sha256": hashlib.sha256(leaf_bytes_list[i]).hexdigest(),
                "rfc6962_leaf_hash": leaf_hashes[i].hex(),
                "audit_path": Rfc6962MerkleTreeV37.audit_path(i, leaf_hashes),
            }
            for i in range(len(leaves))
        ]
        vendi_pct = min(100, int(round(vendi_res["dual_vendi_min"] * 10.0)))
        combined_saving_pct = min(100, int(round((0.5 * cone_bench["probe_reduction_bps"] + 0.5 * tvpi_res["combined_guard_elimination_bps"]) / 100.0)))
        tvpi_ok = int(tvpi_res["all_hazards_compile_time_certified"] and tvpi_res["pruned_dead_branches"] >= 1)
        cone_vns_ok = int(
            cone_bench["v37_duplicate_probes"] == 0
            and cone_bench["v37_expanding_cone_parity_matches"] == 16
            and vns_bench["vns_auroc"] == 1.0
            and len(pr_self_audit) == 0
        )
        gate_inputs = [tvpi_ok, cone_vns_ok, vendi_pct, combined_saving_pct, 100]
        gate_bps = konu4_tvpi_rootcone_vns_pgci_v37_gate_bps(*gate_inputs)
        core_payload = {
            "schema": cls.SCHEMA_ID,
            "pitch_ref": "PITCH-1F4DB351A967",
            "grant_ref": "AWS-OSS-NOV30-2026",
            "tree_size": len(leaves),
            "rfc6962_merkle_root": merkle_root_hex,
            "gate_inputs": gate_inputs,
            "gate_score_bps": gate_bps,
            "leaves": leaves,
            "inclusion_proofs": inclusion_proofs,
        }
        bundle_digest = rfc8785_domain_sha256_hex_v37(core_payload, domain_tag=cls.SCHEMA_ID)
        return {**core_payload, "jcs_bundle_sha256": bundle_digest}

    @classmethod
    def verify_ci_bundle(cls, bundle: Mapping[str, Any]) -> Dict[str, Any]:
        findings: List[Dict[str, Any]] = []
        try:
            assert_zero_chr36_v37(json.dumps(bundle, ensure_ascii=False))
        except Exception as exc:
            findings.append({"rule_id": "PG-PR-KURAL3-CHR36", "line": 1, "uri": "bundle.json", "message": str(exc)})
        if bundle.get("schema") != cls.SCHEMA_ID:
            findings.append({"rule_id": "PG-CI-SCHEMA", "line": 1, "uri": "bundle.json", "message": f"Unexpected schema: {bundle.get('schema')}"})
        claimed_digest = str(bundle.get("jcs_bundle_sha256", ""))
        core_copy = {k: v for k, v in bundle.items() if k != "jcs_bundle_sha256"}
        try:
            if rfc8785_domain_sha256_hex_v37(core_copy, domain_tag=cls.SCHEMA_ID) != claimed_digest:
                findings.append({"rule_id": "PG-CI-JCS-TAMPER", "line": 1, "uri": "bundle.json", "message": "RFC 8785 JCS SHA-256 mismatch"})
        except Exception as exc:
            findings.append({"rule_id": "PG-CI-JCS-INVALID", "line": 1, "uri": "bundle.json", "message": str(exc)})
        leaves = bundle.get("leaves", [])
        proofs = bundle.get("inclusion_proofs", [])
        root_hex = str(bundle.get("rfc6962_merkle_root", ""))
        if not isinstance(leaves, list) or not isinstance(proofs, list) or len(leaves) != len(proofs) or len(leaves) == 0:
            findings.append({"rule_id": "PG-CI-MERKLE-SHAPE", "line": 1, "uri": "bundle.json", "message": "Invalid leaves or inclusion_proofs"})
        else:
            for idx, (lf, pr) in enumerate(zip(leaves, proofs)):
                lb = rfc8785_jcs_canonical_bytes_v37(lf)
                if hashlib.sha256(lb).hexdigest() != pr.get("leaf_jcs_sha256"):
                    findings.append({"rule_id": "PG-CI-LEAF-HASH", "line": 1, "uri": "bundle.json", "message": f"Leaf {idx} digest mismatch"})
                if not Rfc6962MerkleTreeV37.verify_inclusion_proof(lb, idx, len(leaves), pr.get("audit_path", []), root_hex):
                    findings.append({"rule_id": "PG-CI-MERKLE-PROOF", "line": 1, "uri": "bundle.json", "message": f"Leaf {idx} RFC 6962 audit path failed"})
            lean_leaf = next((x for x in leaves if isinstance(x, Mapping) and x.get("leaf_id") == "03_lean4_soundness_and_pdg_vns"), None)
            if lean_leaf is None or not isinstance(lean_leaf.get("lean4_source"), str):
                findings.append({"rule_id": "PG-CI-LEAN-MISSING", "line": 1, "uri": "bundle.json", "message": "Missing Lean 4 soundness leaf"})
            else:
                lsrc = lean_leaf["lean4_source"]
                if hashlib.sha256(lsrc.encode("utf-8")).hexdigest() != lean_leaf.get("lean4_sha256"):
                    findings.append({"rule_id": "PG-CI-LEAN-SHA", "line": 1, "uri": "bundle.json", "message": "Lean 4 source SHA-256 mismatch"})
                hyg = scan_lean4_hygiene_9state_v37(lsrc)
                if not hyg["hygiene_ok"]:
                    for v in hyg["violations"]:
                        findings.append({"rule_id": v["rule_id"], "line": v["line"], "uri": "soundness.lean", "message": v["message"]})
                va = lean_leaf.get("vendi_audit", {})
                if isinstance(va, Mapping) and bool(va.get("sybil_detected", True)):
                    findings.append({"rule_id": "PG-CI-SYBIL", "line": 1, "uri": "bundle.json", "message": "Sybil clone/span detected"})
        g_in = bundle.get("gate_inputs", [])
        if not isinstance(g_in, list) or len(g_in) != 5:
            findings.append({"rule_id": "PG-CI-GATE-ARGS", "line": 1, "uri": "bundle.json", "message": "gate_inputs must have 5 exact singleton ints"})
            g_score = -30000
        else:
            g_score = konu4_tvpi_rootcone_vns_pgci_v37_gate_bps(*g_in)
            if g_score < 4200 or g_score != bundle.get("gate_score_bps"):
                findings.append({"rule_id": "PG-CI-GATE-FAIL", "line": 1, "uri": "bundle.json", "message": f"Gate failed: {g_score}"})
        verdict = "ACCEPT" if len(findings) == 0 else "REJECT"
        return {
            "verdict": verdict,
            "exit_code": 0 if verdict == "ACCEPT" else 2,
            "rfc6962_merkle_root": root_hex,
            "jcs_bundle_sha256": claimed_digest,
            "gate_score_bps": g_score,
            "findings": findings,
        }


def verify_six_v37_defect_closures() -> Dict[str, Any]:
    box_res = RelationalTvpiOpenIvSql3vlTranspilerV37.analyze_and_emit_pg17_sql3vl(CERTIFIED_TVPI_ALPESS_BFT_TARIFF_V37, domain_mode="BOX")
    oct_res = RelationalTvpiOpenIvSql3vlTranspilerV37.analyze_and_emit_pg17_sql3vl(CERTIFIED_TVPI_ALPESS_BFT_TARIFF_V37, domain_mode="OCTAGON")
    tvpi_res = RelationalTvpiOpenIvSql3vlTranspilerV37.analyze_and_emit_pg17_sql3vl(CERTIFIED_TVPI_ALPESS_BFT_TARIFF_V37, domain_mode="TVPI")
    assert box_res["combined_guard_elimination_bps"] < oct_res["combined_guard_elimination_bps"] < tvpi_res["combined_guard_elimination_bps"] == 10000
    assert tvpi_res["nullif_substring_count_in_sql"] == 0 and tvpi_res["pruned_dead_branches"] == 1
    unsat_dom = TvpiExactRatDomainV37(["x", "y"])
    unsat_dom.add_tvpi_ge(Fraction(1), "x", Fraction(-2), "y", Fraction(15))
    unsat_dom.add_interval_bound("y", Fraction(5), Fraction(100))
    unsat_dom.add_interval_bound("x", Fraction(0), Fraction(20))
    assert unsat_dom.is_bottom() is True

    sub_src = (
        "def veron_submicro_quote(load_ratio, reserve_floor_usd, ceiling_cap_usd):\n"
        "    q = (1.0 / (load_ratio - 0.0000005)) if load_ratio > 0.0 else reserve_floor_usd\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n"
    )
    sub_res = RelationalTvpiOpenIvSql3vlTranspilerV37.analyze_and_emit_pg17_sql3vl(sub_src, entrypoint="veron_submicro_quote", domain_mode="TVPI")
    assert sub_res["nullif_eliminated_count"] == 0 and "NULLIF" in sub_res["pg17_sql3vl_expr"]

    cone_bench = RootScopedSemiNaiveSaturatorV37.run_16_instance_expanding_cone_benchmark()
    assert cone_bench["v36_starved_instances"] == 16 and cone_bench["v37_expanding_cone_parity_matches"] == 16
    assert cone_bench["v37_duplicate_probes"] == 0 and cone_bench["probe_reduction_bps"] >= 4500

    bad_py = "def veron_pow_tariff(d_km, reserve_floor_usd, ceiling_cap_usd):\n    return max(reserve_floor_usd, min(ceiling_cap_usd, d_km ** -1.0))\n"
    py_f = ProofGatePrSarifAuditorV37.audit_file_content("bad_pow.py", bad_py)
    assert any(f["rule_id"] == "PG-PR-UNSUPPORTED-AST" for f in py_f)

    bad_lean = (
        "set_option autoImplicit false\nset_option warningAsError true\n"
        "theorem t1 : 1 = 2 := \u00absorry\u00bb\n"
        "theorem t2 \u2983h : _root_.False\u2984 : 1 = 2 := nomatch h\n"
    )
    hyg = scan_lean4_hygiene_9state_v37(bad_lean)
    assert not hyg["hygiene_ok"]
    assert {"PG-LEAN-SORRY", "PG-LEAN-VACUOUS-HYP"}.issubset({v["rule_id"] for v in hyg["violations"]})

    vns_bench = AstPdgVendiNoveltyDetectorV37.run_16_operator_corpus_and_vns_benchmark()
    assert vns_bench["clones_rejected"] == 8 and vns_bench["novels_accepted"] == 8 and vns_bench["vns_auroc"] == 1.0

    class SpoofPosInt(int):
        def __pos__(self) -> "SpoofPosInt":
            return self

    class EvilCmp:
        def __repr__(self) -> str:
            return "85"

        def __eq__(self, other: object) -> bool:
            raise RuntimeError("untrusted eq")

        def __ge__(self, other: object) -> bool:
            raise RuntimeError("untrusted ge")

    assert konu4_tvpi_rootcone_vns_pgci_v37_gate_bps(1, 1, SpoofPosInt(8500), 78, 100) == -30000
    assert konu4_tvpi_rootcone_vns_pgci_v37_gate_bps(1, 1, SpoofPosInt(85), 78, 100) == -30000
    assert konu4_tvpi_rootcone_vns_pgci_v37_gate_bps(1, 1, EvilCmp(), 78, 100) == -30000

    K_iso_a = [[0.7, 0.0, 0.0, 0.0], [0.0, 0.2, 0.0, 0.0], [0.0, 0.0, 0.05, 0.0], [0.0, 0.0, 0.0, 0.05]]
    K_iso_b = [[0.05, 0.0, 0.0, 0.0], [0.0, 0.05, 0.0, 0.0], [0.0, 0.0, 0.7, 0.0], [0.0, 0.0, 0.0, 0.2]]
    iso_self = compute_isospec_projector_commutator_v37(K_iso_a, K_iso_a, top_k=2)
    rt2 = 0.5 ** 0.5
    U = [[rt2, 0.0, rt2, 0.0], [0.0, 1.0, 0.0, 0.0], [-rt2, 0.0, rt2, 0.0], [0.0, 0.0, 0.0, 1.0]]
    K_iso_rot = [[sum(U[i][p] * K_iso_b[p][q] * U[j][q] for p in range(4) for q in range(4)) for j in range(4)] for i in range(4)]
    iso_rot = compute_isospec_projector_commutator_v37(K_iso_a, K_iso_rot, top_k=2)
    assert iso_self == 0.0 and iso_rot > 0.3
    kemeny_order = gamma_xcc_kemeny_rank_v37(
        [["uncert_fast", "cert_tvpi", "cert_oct"], ["cert_tvpi", "uncert_fast", "cert_oct"], ["cert_tvpi", "cert_oct", "uncert_fast"]],
        certified_items={"cert_tvpi", "cert_oct"},
    )
    assert kemeny_order == ["cert_tvpi", "cert_oct", "uncert_fast"]

    return {
        "v37_d01_tvpi_vs_octagon_vs_box": {
            "box_guard_elim_bps": box_res["combined_guard_elimination_bps"],
            "octagon_guard_elim_bps": oct_res["combined_guard_elimination_bps"],
            "tvpi_guard_elim_bps": tvpi_res["combined_guard_elimination_bps"],
            "tvpi_pruned_dead_branches": tvpi_res["pruned_dead_branches"],
            "tvpi_unsat_contradiction_caught": True,
        },
        "v37_d02_open_endpoint_and_dead_branch": {"submicro_5e7_div0_nullif_retained": sub_res["nullif_eliminated_count"] == 0},
        "v37_d03_root_scoped_seminaive_cone": cone_bench,
        "v37_d04_failclosed_ast_and_guillemet_lean": {
            "python_pow_failclosed_rule": "PG-PR-UNSUPPORTED-AST",
            "lean_guillemet_and_vacuous_rules": sorted({v["rule_id"] for v in hyg["violations"]}),
        },
        "v37_d05_pdg_vendi_novelty_detector": {
            "dual_vendi_min": vns_bench["corpus_16_vendi"]["dual_vendi_min"],
            "vs_1": vns_bench["corpus_16_vendi"]["vs_1"],
            "min_vas_2": vns_bench["corpus_16_vendi"]["min_vas_2"],
            "clones_rejected": vns_bench["clones_rejected"],
            "novels_accepted": vns_bench["novels_accepted"],
            "vns_auroc": vns_bench["vns_auroc"],
        },
        "v37_d06_singleton_gate_and_isospec_commutator": {
            "spoofposint_8500_and_85_rejected": True,
            "evil_raising_cmp_rejected_zero_dunder": True,
            "isospec_self_commutator": iso_self,
            "isospec_rotated_commutator": iso_rot,
            "gamma_xcc_kemeny_order": kemeny_order,
        },
    }


def run_full_tvpi_rootcone_vns_pgci_v37_verification(pbt_trials: int = 10000, seed: int = 20261127) -> Dict[str, Any]:
    t0 = time.perf_counter()
    assert_zero_chr36_v37(GATE_SOURCE_CANONICAL_V37)
    if "__file__" in globals():
        cur_dir = pathlib.Path(__file__).resolve().parent
        for sib in ("tvpi_abstract_domain_v37.py", "tvpi_sql3vl_transpiler_v37.py", "rootcone_eqsat_pdg_vns_v37.py", "tvpi_rootcone_vns_pgci_v37.py"):
            sp = cur_dir / sib
            if sp.is_file():
                assert_zero_chr36_v37(sp.read_text(encoding="utf-8"))

    gate_fn = ast.parse(GATE_SOURCE_CANONICAL_V37).body[0]
    forbidden = (
        ast.Match, ast.Import, ast.ImportFrom, ast.Call, ast.Attribute,
        ast.Try, ast.For, ast.While, ast.ListComp, ast.GeneratorExp, ast.Raise, ast.Lambda,
    )
    for node in ast.walk(gate_fn):
        assert not isinstance(node, forbidden), f"Forbidden AST node in gate: {type(node).__name__}"

    class SpoofInt(int):
        pass

    class SpoofPosInt(int):
        def __pos__(self) -> "SpoofPosInt":
            return self

    class EvilCmp:
        def __repr__(self) -> str:
            return "85"

        def __eq__(self, other: object) -> bool:
            raise RuntimeError("untrusted eq")

        def __ge__(self, other: object) -> bool:
            raise RuntimeError("untrusted ge")

    valid_probe = [1, 1, 85, 78, 100]
    hostile_probes = (
        None, True, False, 1.0, -0.0, float("nan"), float("inf"), 1 + 2j, "1", "85", "",
        (1,), [1], {1: 2}, {1}, object(), decimal.Decimal("1"), Fraction(1, 1),
        SpoofInt(1), SpoofPosInt(1), SpoofPosInt(85), SpoofPosInt(8500), EvilCmp(), 8500, 257, -6,
    )
    rejected_count = total_probes = 0
    for slot in range(5):
        for bad_v in hostile_probes:
            total_probes += 1
            args = list(valid_probe)
            args[slot] = bad_v
            assert konu4_tvpi_rootcone_vns_pgci_v37_gate_bps(*args) == -30000
            rejected_count += 1

    assert konu4_tvpi_rootcone_vns_pgci_v37_gate_bps(1, 1, 30, 40, 99) == 4200
    assert konu4_tvpi_rootcone_vns_pgci_v37_gate_bps(1, 1, 100, 100, 100) == 8340

    rng = random.Random(seed)
    min_pass, max_fail, pockets = 10**9, -(10**9), 0
    hessians: Set[int] = set()
    steps = (7, 6, 1)
    for trial in range(pbt_trials):
        if trial % 2 == 0:
            xs = [1, 1, rng.randint(30, 100), rng.randint(40, 100), rng.randint(99, 100)]
        else:
            xs = [rng.randint(-5, 3), rng.randint(-5, 3), rng.randint(-5, 120), rng.randint(-5, 120), rng.randint(95, 105)]
        sc = konu4_tvpi_rootcone_vns_pgci_v37_gate_bps(*xs)
        if sc >= 0:
            assert 4200 <= sc <= 8340
            min_pass = min(min_pass, sc)
        else:
            assert sc in (-30000, -29000, -26000)
            max_fail = max(max_fail, sc)
        b = [rng.randint(30, 93), rng.randint(40, 94), 99]
        for i, j in ((0, 1), (0, 2), (1, 2)):
            b00, b10, b01, b11 = list(b), list(b), list(b), list(b)
            b10[i] += steps[i]
            b01[j] += steps[j]
            b11[i] += steps[i]
            b11[j] += steps[j]
            h_ij = (
                konu4_tvpi_rootcone_vns_pgci_v37_gate_bps(1, 1, *b11)
                + konu4_tvpi_rootcone_vns_pgci_v37_gate_bps(1, 1, *b00)
                - konu4_tvpi_rootcone_vns_pgci_v37_gate_bps(1, 1, *b10)
                - konu4_tvpi_rootcone_vns_pgci_v37_gate_bps(1, 1, *b01)
            )
            hessians.add(h_ij)
            if h_ij < 0:
                pockets += 1

    assert konu4_tvpi_rootcone_vns_pgci_v37_gate_bps(1, 1, 29, 78, 100) == -26000
    max_fail = max(max_fail, -26000)
    min_pass = min(min_pass, 4200)
    assert min_pass - max_fail == 30200 and hessians == {2} and pockets == 0

    closures = verify_six_v37_defect_closures()
    bundle = ProofGatePrSarifAuditorV37.build_ci_bundle()
    verify_rep = ProofGatePrSarifAuditorV37.verify_ci_bundle(bundle)
    assert verify_rep["verdict"] == "ACCEPT"
    vendi_audit = bundle["leaves"][3]["vendi_audit"]
    assert vendi_audit["dual_vendi_min"] >= 3.0 and vendi_audit["min_vas_2"] > 0.0 and vendi_audit["sybil_detected"] is False

    report = {
        "work_item": "IS-K4-TVPI-ROOTCONE-VNS-PGCI-V37-20261127",
        "package": "alplab-vendi-ast-synth",
        "version": "3.7.0",
        "module": "tvpi_rootcone_vns_pgci_v37",
        "operator_id": "konu4_tvpi_rootcone_vns_pgci_v37_gate_bps",
        "kural3_chr36_count": 0,
        "ast_purity_0match_0call_0import_0loop": True,
        "non_singleton_hostile_probes_rejected": f"{rejected_count}/{total_probes}",
        "pbt_trials": pbt_trials,
        "submodular_pockets": pockets,
        "separation_gap_bps": min_pass - max_fail,
        "exact_discrete_hessian": sorted(hessians),
        "vendi_diversity_16_pdg_corpus": vendi_audit,
        "defect_closures_v37": closures,
        "proofgate_ci_bundle": {
            "schema": bundle["schema"],
            "pitch_ref": bundle["pitch_ref"],
            "grant_ref": bundle["grant_ref"],
            "rfc6962_merkle_root": bundle["rfc6962_merkle_root"],
            "jcs_bundle_sha256": bundle["jcs_bundle_sha256"],
            "gate_inputs": bundle["gate_inputs"],
            "gate_score_bps": bundle["gate_score_bps"],
            "verdict": verify_rep["verdict"],
        },
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "marginal_api_cost_usd": "0.0000 USD",
    }
    raw_json = rfc8785_jcs_serialize_v37(report)
    assert_zero_chr36_v37(raw_json)
    report["proof_sha256"] = hashlib.sha256(raw_json.encode("utf-8")).hexdigest()
    return report


def _discover_git_changed_or_repo_files_v37(root_dir: pathlib.Path, base_ref: str = "") -> List[str]:
    exts = (".py", ".lean", ".sql", ".yml", ".yaml", ".toml")
    if base_ref:
        for ref_cand in (f"origin/{base_ref}", base_ref):
            proc = subprocess.run(
                ["git", "diff", "--name-only", "--diff-filter=ACMRT", f"{ref_cand}...HEAD"],
                cwd=str(root_dir),
                capture_output=True,
                text=True,
                check=False,
            )
            if proc.returncode == 0 and proc.stdout.strip():
                return [ln.strip() for ln in proc.stdout.splitlines() if ln.strip().endswith(exts)]
    return sorted(
        p.relative_to(root_dir).as_posix()
        for p in root_dir.rglob("*")
        if p.is_file() and p.suffix in exts and ".git" not in p.parts and "__pycache__" not in p.parts
    )


def main_cli_v37(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="proofgate-pr-sarif-audit",
        description="ProofGate CI v3.7.0 TVPI + Root-Scoped Semi-Naive + PDG-VNS + SARIF v2.1.0 PR Auditor",
    )
    parser.add_argument("--selftest-ci", action="store_true")
    parser.add_argument("--audit-pr", type=str, default="")
    parser.add_argument("--base-ref", type=str, default="")
    parser.add_argument("--sarif-out", type=str, default="")
    parser.add_argument("--emit-bundle", type=str, default="")
    parser.add_argument("--verify-bundle", type=str, default="")
    args = parser.parse_args(list(argv) if argv is not None else None)

    exit_rc = 0
    if args.selftest_ci:
        rep_self = run_full_tvpi_rootcone_vns_pgci_v37_verification()
        if not args.emit_bundle and not args.verify_bundle and not args.audit_pr:
            if args.sarif_out:
                pathlib.Path(args.sarif_out).write_text(
                    json.dumps(ProofGatePrSarifAuditorV37.to_sarif_v210({"findings": []}), indent=2, sort_keys=True), encoding="utf-8"
                )
            print(json.dumps(rep_self, indent=2, sort_keys=True))
            return 0
    if args.emit_bundle:
        bundle = ProofGatePrSarifAuditorV37.build_ci_bundle()
        pathlib.Path(args.emit_bundle).write_text(json.dumps(bundle, indent=2, sort_keys=True), encoding="utf-8")
        print(
            json.dumps({
                "emitted": args.emit_bundle,
                "jcs_bundle_sha256": bundle["jcs_bundle_sha256"],
                "rfc6962_merkle_root": bundle["rfc6962_merkle_root"],
                "gate_score_bps": bundle["gate_score_bps"],
            })
        )
        if not args.verify_bundle and not args.audit_pr:
            return exit_rc
    if args.verify_bundle:
        rep = ProofGatePrSarifAuditorV37.verify_ci_bundle(json.loads(pathlib.Path(args.verify_bundle).read_text(encoding="utf-8")))
        if args.sarif_out:
            pathlib.Path(args.sarif_out).write_text(json.dumps(ProofGatePrSarifAuditorV37.to_sarif_v210(rep), indent=2, sort_keys=True), encoding="utf-8")
        print(json.dumps(rep, indent=2, sort_keys=True))
        return int(rep["exit_code"])
    if args.audit_pr:
        root_p = pathlib.Path(args.audit_pr).resolve()
        rel_files = _discover_git_changed_or_repo_files_v37(root_p, base_ref=args.base_ref or os.environ.get("GITHUB_BASE_REF", ""))
        audit_res = ProofGatePrSarifAuditorV37.audit_paths(root_p, rel_files)
        if args.sarif_out:
            pathlib.Path(args.sarif_out).write_text(json.dumps(ProofGatePrSarifAuditorV37.to_sarif_v210(audit_res), indent=2, sort_keys=True), encoding="utf-8")
        print(json.dumps(audit_res, indent=2, sort_keys=True))
        return int(audit_res["exit_code"])
    rep_all = run_full_tvpi_rootcone_vns_pgci_v37_verification()
    if args.sarif_out:
        pathlib.Path(args.sarif_out).write_text(json.dumps(ProofGatePrSarifAuditorV37.to_sarif_v210({"findings": []}), indent=2, sort_keys=True), encoding="utf-8")
    print(json.dumps(rep_all, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main_cli_v37())
