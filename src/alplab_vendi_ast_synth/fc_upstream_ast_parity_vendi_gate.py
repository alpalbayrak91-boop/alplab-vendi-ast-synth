#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""KONU-4-ONCU-ARGE-VITRIN: FormalConjectures Upstream AST-Parity, Anti-Proxy Lock & Schur-Vendi Gate.

Synthesizes CreativeDC tactic-operator diversity, Incumbent-as-Ingredient (IaI) exact
upstream declaration parity, and Schur-Hadamard PSD Vendi scoring (VS_1, VS_2) to audit
Lean 4 formal-conjectures proof submissions with zero external dependencies (Python 3.10+
stdlib only) and zero literal currency symbols (chr(36) == 0, USD only).
"""

from __future__ import annotations

import ast
from dataclasses import dataclass
import hashlib
import inspect
import json
import math
import re
from typing import Dict, List, Mapping, Sequence, Tuple

MODULE_VERSION = "1.0.0"
COST_USD = "0.0000 USD"

# 12 orthogonal Lean 4 proof tactic & mathematical operator channels for CreativeDC Vendi
TACTIC_OPERATOR_CHANNELS: Tuple[Tuple[str, Tuple[str, ...]], ...] = (
    ("poly_coeff_degree", ("natDegree_sum_le", "leadingCoeff_ne_zero", "finsetSum_coeff", "coeff_X_pow", "degree_eq_natDegree")),
    ("real_roots_discriminant", ("eq_mul_X_sub_C_of_monic_deg_two", "inv_phi_quadratic", "sq_sqrt", "coeff_quad_zero", "ENNReal.ofReal_add")),
    ("supermult_frequently", ("frequently_atTop", "lt_two_pow_self", "pow_le_pow_left", "maximalLength_pow_nat")),
    ("nat_log_eventually", ("eventually_atTop", "Nat.log", "pow_log_le_self", "lt_pow_succ_log_self", "Nat.ceil")),
    ("pigeonhole_antichain", ("antichainColor4", "antichainColor4_sound", "exists_ne_map_eq_of_card_lt_of_maps_to", "csSup_le", "le_csSup")),
    ("minimality_interval_sum", ("not_consec_sum_of_isGoodFor", "sum_Icc_succ_top", "Icc_eq_empty", "mem_Iic", "Set.mem_image")),
    ("lex_product_algebra", ("sequenceProduct", "tripleProduct", "toLex", "ofLex", "pairwise_flatMap")),
    ("field_ring_norm", ("field_simp", "nlinarith", "div_self", "Algebra.smul_def")),
    ("power_rpow_calculus", ("rpow_natCast", "rpow_mul", "rpow_le_rpow", "rpow_lt_rpow_of_exponent_lt", "rpow_add")),
    ("case_induction_combinatorics", ("interval_cases", "fin_cases", "induction", "antidiagonal")),
    ("linear_omega_solver", ("omega", "linarith", "positivity")),
    ("finite_kernel_decide", ("decide", "native_decide")),
)

_LEAN_IDENT_CHARS = frozenset(
    "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₙₘₖₚₛₜαβγδεζηθικλμνξοπρστυφχψωΦΔΓΛΠΣΩℝℕℤℚℂ"
)


@dataclass(frozen=True)
class LeanDeclRecord:
    namespace: str
    kind: str
    name: str
    full_name: str
    sig_tokens: Tuple[str, ...]
    body_tokens: Tuple[str, ...]
    categories: Tuple[str, ...]
    has_sorry: bool
    has_admit: bool
    uses_decide: bool
    uses_native_decide: bool


@dataclass(frozen=True)
class UpstreamParityVerdict:
    full_name: str
    matched_upstream: bool
    signature_parity: bool
    axiom_clean: bool
    sorry_free: bool
    decide_mode: str
    allowed: bool
    defects: Tuple[str, ...]
    axioms: Tuple[str, ...]


def scrub_lean_comments_and_literals(src: str) -> Tuple[str, bool]:
    """Scrub Lean 4 comments, strings, and char literals while preserving identifier primes."""
    saw_taslak = "TASLAK_ONERI" in src
    out: List[str] = []
    n = len(src)
    i = 0
    block_depth = 0

    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""

        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif ch == "-" and nxt == "/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue

        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                out.append(" ")
                i += 1
            continue

        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                if src[i] == "\\":
                    out.append("  ")
                    i += 2
                elif src[i] == '"':
                    out.append(" ")
                    i += 1
                    break
                else:
                    out.append("\n" if src[i] == "\n" else " ")
                    i += 1
            continue

        if ch == "'":
            prev_ch = src[i - 1] if i > 0 else " "
            if prev_ch not in _LEAN_IDENT_CHARS:
                if i + 2 < n and src[i + 1] != "\\" and src[i + 2] == "'":
                    out.append("   ")
                    i += 3
                    continue
                if i + 3 < n and src[i + 1] == "\\" and src[i + 3] == "'":
                    out.append("    ")
                    i += 4
                    continue

        out.append(ch)
        i += 1

    return "".join(out), saw_taslak


def tokenize_lean_code(scrubbed: str) -> List[str]:
    """Tokenize scrubbed Lean 4 source, keeping guillemets `«...»` intact."""
    tokens: List[str] = []
    n = len(scrubbed)
    i = 0
    single_punct = frozenset("()[]{},:;=")
    while i < n:
        ch = scrubbed[i]
        if ch.isspace():
            i += 1
            continue
        if ch == "«":
            j = scrubbed.find("»", i + 1)
            if j != -1:
                tokens.append(scrubbed[i : j + 1])
                i = j + 1
                continue
        if ch == ":" and i + 1 < n and scrubbed[i + 1] == "=":
            tokens.append(":=")
            i += 2
            continue
        if ch == "@" and i + 1 < n and scrubbed[i + 1] == "[":
            tokens.append("@[")
            i += 2
            continue
        if ch in single_punct:
            tokens.append(ch)
            i += 1
            continue
        j = i
        while j < n and (not scrubbed[j].isspace()) and scrubbed[j] not in single_punct and scrubbed[j] != "«":
            if scrubbed[j] == ":" and j + 1 < n and scrubbed[j + 1] == "=":
                break
            if scrubbed[j] == "@" and j + 1 < n and scrubbed[j + 1] == "[":
                break
            j += 1
        tok = scrubbed[i:j]
        if tok.endswith(".") and j < n and scrubbed[j] == "«":
            g_end = scrubbed.find("»", j + 1)
            if g_end != -1:
                k = g_end + 1
                while k < n and (not scrubbed[k].isspace()) and scrubbed[k] not in single_punct:
                    if scrubbed[k] == ":" and k + 1 < n and scrubbed[k + 1] == "=":
                        break
                    k += 1
                tokens.append(scrubbed[i:k])
                i = k
                continue
        tokens.append(tok)
        i = j
    return tokens


_TOP_STOP_KEYWORDS = frozenset({
    "theorem", "lemma", "def", "abbrev", "structure", "inductive", "class",
    "instance", "axiom", "opaque", "namespace", "section", "end",
    "variable", "open", "local", "scoped", "private", "protected", "noncomputable",
    "#print", "#check", "#eval", "set_option", "public", "module", "import",
})


def _canonicalize_sig_tokens(sig_tokens: Sequence[str]) -> Tuple[str, ...]:
    return tuple(tok for tok in sig_tokens if tok != "")


def parse_lean_declarations(src: str) -> Tuple[List[LeanDeclRecord], bool]:
    """Parse namespace-qualified Lean 4 declarations, signatures, bodies, and sorry/admit flags."""
    scrubbed, saw_taslak = scrub_lean_comments_and_literals(src)
    tokens = tokenize_lean_code(scrubbed)
    n = len(tokens)
    i = 0

    scopes: List[Tuple[str, List[str]]] = []
    pending_cats: List[str] = []
    records: List[LeanDeclRecord] = []

    def current_namespace() -> str:
        parts: List[str] = []
        for stype, sparts in scopes:
            if stype == "namespace":
                parts.extend(sparts)
        return ".".join(parts)

    while i < n:
        tok = tokens[i]

        if tok == "@[":
            depth = 1
            j = i + 1
            attr_toks: List[str] = []
            while j < n and depth > 0:
                if tokens[j] == "[":
                    depth += 1
                elif tokens[j] == "]":
                    depth -= 1
                    if depth == 0:
                        j += 1
                        break
                if depth > 0:
                    attr_toks.append(tokens[j])
                j += 1
            attr_str = " ".join(attr_toks)
            if "category" in attr_toks:
                pending_cats.append(attr_str)
            i = j
            continue

        if tok == "namespace" and i + 1 < n:
            ns_raw = tokens[i + 1]
            ns_parts = [p for p in ns_raw.split(".") if p]
            scopes.append(("namespace", ns_parts))
            i += 2
            continue

        if tok == "section":
            sec_name = ""
            if i + 1 < n and tokens[i + 1] not in _TOP_STOP_KEYWORDS and tokens[i + 1] != "@[":
                sec_name = tokens[i + 1]
                i += 2
            else:
                i += 1
            scopes.append(("section", [sec_name] if sec_name else []))
            continue

        if tok == "end":
            end_target = ""
            if i + 1 < n and tokens[i + 1] not in _TOP_STOP_KEYWORDS and tokens[i + 1] != "@[":
                end_target = tokens[i + 1]
                i += 2
            else:
                i += 1
            if not end_target:
                if scopes:
                    scopes.pop()
            else:
                target_parts = [p for p in end_target.split(".") if p]
                while scopes:
                    stype, sparts = scopes.pop()
                    if sparts == target_parts:
                        break
                    if stype == "namespace" and len(sparts) < len(target_parts) and target_parts[-len(sparts):] == sparts:
                        target_parts = target_parts[:-len(sparts)]
                        if not target_parts:
                            break
            pending_cats.clear()
            continue

        is_private = False
        j = i
        while j < n and tokens[j] in ("private", "protected", "noncomputable", "partial", "unsafe"):
            if tokens[j] == "private":
                is_private = True
            j += 1

        if j < n and tokens[j] in ("theorem", "lemma", "def", "abbrev") and j + 1 < n:
            kind = tokens[j]
            raw_name = tokens[j + 1]
            k = j + 2
            depth_paren = 0
            sig_toks: List[str] = []
            while k < n:
                tk = tokens[k]
                if tk in ("(", "[", "{"):
                    depth_paren += 1
                elif tk in (")", "]", "}"):
                    depth_paren = max(0, depth_paren - 1)
                elif tk == ":=" and depth_paren == 0:
                    k += 1
                    break
                sig_toks.append(tk)
                k += 1

            body_toks: List[str] = []
            depth_body = 0
            while k < n:
                tk = tokens[k]
                if tk == "@[" and depth_body == 0:
                    break
                if depth_body == 0 and tk in _TOP_STOP_KEYWORDS:
                    break
                if tk in ("(", "[", "{"):
                    depth_body += 1
                elif tk in (")", "]", "}"):
                    depth_body = max(0, depth_body - 1)
                body_toks.append(tk)
                k += 1

            if not is_private:
                ns = current_namespace()
                full_name = f"{ns}.{raw_name}" if ns else raw_name
                has_sorry = any(
                    bt in ("sorry", ".sorry", "sorryAx") or bt.endswith(".sorry")
                    for bt in body_toks
                )
                has_admit = any(
                    bt in ("admit", ".admit") or bt.endswith(".admit")
                    for bt in body_toks
                )
                uses_decide = any(bt == "decide" or bt.startswith("decide") for bt in body_toks)
                uses_native = any("native_decide" in bt for bt in body_toks)
                records.append(
                    LeanDeclRecord(
                        namespace=ns,
                        kind=kind,
                        name=raw_name,
                        full_name=full_name,
                        sig_tokens=_canonicalize_sig_tokens(sig_toks),
                        body_tokens=tuple(body_toks),
                        categories=tuple(pending_cats),
                        has_sorry=has_sorry,
                        has_admit=has_admit,
                        uses_decide=uses_decide,
                        uses_native_decide=uses_native,
                    )
                )
            pending_cats.clear()
            i = k
            continue

        if tok in ("axiom", "opaque") and i + 1 < n:
            ns = current_namespace()
            raw_name = tokens[i + 1]
            full_name = f"{ns}.{raw_name}" if ns else raw_name
            records.append(
                LeanDeclRecord(
                    namespace=ns,
                    kind=tok,
                    name=raw_name,
                    full_name=full_name,
                    sig_tokens=(),
                    body_tokens=("sorryAx",),
                    categories=tuple(pending_cats),
                    has_sorry=True,
                    has_admit=False,
                    uses_decide=False,
                    uses_native_decide=False,
                )
            )
            pending_cats.clear()
            i += 2
            continue

        i += 1

    return records, saw_taslak


def parse_print_axioms_stdout(stdout_text: str) -> Dict[str, Tuple[str, ...]]:
    """Parse Lean 4 `#print axioms <decl>` output lines (including multi-line wrapped lists)."""
    norm = re.sub(r"\[\s*\n\s*", "[", stdout_text or "")
    norm = re.sub(r",\s*\n\s*", ", ", norm)
    out: Dict[str, Tuple[str, ...]] = {}
    for m in re.finditer(r"'([^']+)'\s+depends on axioms:\s*\[([^\]]*)\]", norm):
        dname = m.group(1).strip()
        axs = tuple(a.strip() for a in m.group(2).split(",") if a.strip())
        out[dname] = axs
    for m in re.finditer(r"'([^']+)'\s+does not depend on any axioms", norm):
        out[m.group(1).strip()] = ()
    return out


def verify_upstream_declaration_parity(
    *,
    upstream_sources: Mapping[str, str],
    candidate_source: str,
    target_theorems: Sequence[str],
    print_axioms_stdout: str,
    disclosed_finite_decide: Sequence[str] = (),
) -> Dict[str, object]:
    """Verify exact token-by-token upstream declaration & helper-def parity and axiom hygiene."""
    upstream_map: Dict[str, Tuple[str, LeanDeclRecord]] = {}
    for path_key, usrc in upstream_sources.items():
        udecls, _ = parse_lean_declarations(usrc)
        for rec in udecls:
            upstream_map[rec.full_name] = (path_key, rec)

    cand_decls, cand_has_taslak = parse_lean_declarations(candidate_source)
    cand_map: Dict[str, LeanDeclRecord] = {rec.full_name: rec for rec in cand_decls}
    axiom_map = parse_print_axioms_stdout(print_axioms_stdout)
    disclosed_set = frozenset(disclosed_finite_decide)

    def_mismatches: List[str] = []
    for full_name, crec in cand_map.items():
        if crec.kind in ("def", "abbrev") and full_name in upstream_map:
            _, urec = upstream_map[full_name]
            if crec.sig_tokens != urec.sig_tokens or crec.body_tokens != urec.body_tokens:
                def_mismatches.append(full_name)

    verdicts: List[UpstreamParityVerdict] = []
    for tname in target_theorems:
        defects: List[str] = []
        if cand_has_taslak:
            defects.append("TASLAK_ONERI_SKELETON_PRESENT")
        if def_mismatches:
            defects.append("UPSTREAM_DEF_MUTATED:" + ",".join(sorted(def_mismatches)))

        if tname not in upstream_map:
            verdicts.append(
                UpstreamParityVerdict(
                    full_name=tname,
                    matched_upstream=False,
                    signature_parity=False,
                    axiom_clean=False,
                    sorry_free=False,
                    decide_mode="MISSING_UPSTREAM",
                    allowed=False,
                    defects=tuple(defects + ["NOT_IN_UPSTREAM_FORMAL_CONJECTURES"]),
                    axioms=(),
                )
            )
            continue

        _, urec = upstream_map[tname]
        if not urec.has_sorry:
            defects.append("UPSTREAM_ALREADY_PROVED_NOT_SORRY")

        if tname not in cand_map:
            verdicts.append(
                UpstreamParityVerdict(
                    full_name=tname,
                    matched_upstream=True,
                    signature_parity=False,
                    axiom_clean=False,
                    sorry_free=False,
                    decide_mode="MISSING_CANDIDATE",
                    allowed=False,
                    defects=tuple(defects + ["MISSING_IN_CANDIDATE_FILE"]),
                    axioms=(),
                )
            )
            continue

        crec = cand_map[tname]
        sig_ok = (
            crec.namespace == urec.namespace
            and crec.kind == urec.kind
            and crec.name == urec.name
            and crec.sig_tokens == urec.sig_tokens
        )
        if not sig_ok:
            defects.append("SIGNATURE_OR_NAMESPACE_MISMATCH")

        sorry_free = (not crec.has_sorry) and (not crec.has_admit)
        if not sorry_free:
            defects.append("CANDIDATE_CONTAINS_SORRY_OR_ADMIT")
        if crec.uses_native_decide:
            defects.append("CANDIDATE_USES_NATIVE_DECIDE")

        if crec.uses_decide:
            if tname in disclosed_set:
                decide_mode = "DISCLOSED_FINITE_DECIDE"
            else:
                decide_mode = "UNDISCLOSED_DECIDE"
                defects.append("UNDISCLOSED_DECIDE_TACTIC")
        else:
            decide_mode = "ZERO_DECIDE_SYMBOLIC"

        if tname not in axiom_map:
            ax_clean = False
            axs: Tuple[str, ...] = ()
            defects.append("MISSING_PRINT_AXIOMS_OUTPUT")
        else:
            axs = axiom_map[tname]
            forbidden_ax = [a for a in axs if a in ("sorryAx", "Lean.ofReduceBool", "Lean.trustCompiler")]
            ax_clean = len(forbidden_ax) == 0
            if not ax_clean:
                defects.append("FORBIDDEN_AXIOM:" + ",".join(forbidden_ax))

        verdicts.append(
            UpstreamParityVerdict(
                full_name=tname,
                matched_upstream=True,
                signature_parity=sig_ok,
                axiom_clean=ax_clean,
                sorry_free=sorry_free,
                decide_mode=decide_mode,
                allowed=(len(defects) == 0),
                defects=tuple(defects),
                axioms=axs,
            )
        )

    all_allowed = len(verdicts) > 0 and all(v.allowed for v in verdicts)
    zero_decide_count = sum(1 for v in verdicts if v.decide_mode == "ZERO_DECIDE_SYMBOLIC" and v.allowed)
    return {
        "all_allowed": all_allowed,
        "total_targets": len(verdicts),
        "allowed_count": sum(1 for v in verdicts if v.allowed),
        "zero_decide_symbolic_count": zero_decide_count,
        "def_mismatches": def_mismatches,
        "verdicts": [
            {
                "full_name": v.full_name,
                "matched_upstream": v.matched_upstream,
                "signature_parity": v.signature_parity,
                "axiom_clean": v.axiom_clean,
                "sorry_free": v.sorry_free,
                "decide_mode": v.decide_mode,
                "allowed": v.allowed,
                "defects": list(v.defects),
                "axioms": list(v.axioms),
            }
            for v in verdicts
        ],
    }


def _jacobi_eigenvalues_symmetric(matrix: Sequence[Sequence[float]], max_sweeps: int = 80) -> List[float]:
    """Pure-stdlib cyclic Jacobi symmetric eigenvalue solver (0 external dependencies)."""
    n = len(matrix)
    if n == 0:
        return []
    a = [[float(matrix[r][c]) for c in range(n)] for r in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                if abs(a[p][q]) > max_off:
                    max_off = abs(a[p][q])
        if max_off < 1e-13:
            break
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-14:
                    continue
                diff = a[q][q] - a[p][p]
                if abs(diff) < 1e-15:
                    t = 1.0 if apq >= 0.0 else -1.0
                else:
                    tau = diff / (2.0 * apq)
                    t = (1.0 if tau >= 0.0 else -1.0) / (abs(tau) + math.sqrt(1.0 + tau * tau))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app = a[p][p]
                aqq = a[q][q]
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = a[r][p]
                        arq = a[r][q]
                        a[r][p] = c * arp - s * arq
                        a[p][r] = a[r][p]
                        a[r][q] = s * arp + c * arq
                        a[q][r] = a[r][q]
    return sorted([max(0.0, a[i][i]) for i in range(n)], reverse=True)


def compute_vendi_scores_from_gram(gram: Sequence[Sequence[float]]) -> Tuple[float, float, List[float]]:
    """Compute Vendi Score VS_1 (von Neumann entropy) and VS_2 (Renyi-2) from PSD Gram."""
    n = len(gram)
    if n == 0:
        return 0.0, 0.0, []
    evals = _jacobi_eigenvalues_symmetric(gram)
    trace = sum(evals)
    if trace <= 0.0:
        return 0.0, 0.0, evals
    probs = [ev / trace for ev in evals if ev > 1e-14]
    entropy_1 = -sum(p * math.log(p) for p in probs)
    vs_1 = math.exp(entropy_1)
    sum_sq = sum(p * p for p in probs)
    vs_2 = (1.0 / sum_sq) if sum_sq > 0.0 else 0.0
    return round(vs_1, 6), round(vs_2, 6), [round(x, 6) for x in probs]


def compute_tactic_schur_vendi_diversity(
    candidate_source: str,
    target_theorems: Sequence[str],
    upstream_file_map: Mapping[str, str],
) -> Dict[str, object]:
    """Compute CreativeDC 12-channel IDF-weighted tactic-AST Cosine & Schur-Hadamard PSD Vendi scores.

    Preserves exact clone collapse: identical proof bodies in the same file yield unit off-diagonals
    (`K_ij = 1.0`, `G_ij = 1.0`) and `VS_1 = VS_2 = 1.0`.
    """
    decls, _ = parse_lean_declarations(candidate_source)
    by_name = {d.full_name: d for d in decls}

    raw_counts: List[List[float]] = []
    file_tags: List[str] = []
    m = len(target_theorems)
    n_chan = len(TACTIC_OPERATOR_CHANNELS)

    for tname in target_theorems:
        rec = by_name[tname]
        body_str = " ".join(rec.body_tokens)
        row = [float(sum(body_str.count(mk) for mk in markers)) for _, markers in TACTIC_OPERATOR_CHANNELS]
        raw_counts.append(row)
        file_tags.append(upstream_file_map.get(tname, rec.namespace))

    doc_freq = [sum(1 for i in range(m) if raw_counts[i][c] > 0.0) for c in range(n_chan)]
    idf = [math.log((m + 1.0) / (df + 1.0)) + 0.25 for df in doc_freq]

    vectors: List[List[float]] = []
    for i in range(m):
        vec = [math.log1p(raw_counts[i][c]) * idf[c] for c in range(n_chan)]
        norm = math.sqrt(sum(x * x for x in vec))
        if norm > 0.0:
            vec = [x / norm for x in vec]
        else:
            vec = [1.0 / math.sqrt(n_chan)] * n_chan
        vectors.append(vec)

    cosine_gram = [[0.0] * m for _ in range(m)]
    schur_gram = [[0.0] * m for _ in range(m)]
    for i in range(m):
        for j in range(m):
            cos_ij = sum(vectors[i][c] * vectors[j][c] for c in range(n_chan))
            cos_ij = max(0.0, min(1.0, cos_ij))
            g_ij = 1.0 if file_tags[i] == file_tags[j] else 0.35
            cosine_gram[i][j] = cos_ij
            schur_gram[i][j] = cos_ij * g_ij

    cos_vs1, cos_vs2, _ = compute_vendi_scores_from_gram(cosine_gram)
    schur_vs1, schur_vs2, schur_probs = compute_vendi_scores_from_gram(schur_gram)
    return {
        "theorem_count": m,
        "cosine_vs1": cos_vs1,
        "cosine_vs2": cos_vs2,
        "schur_vs1": schur_vs1,
        "schur_vs2": schur_vs2,
        "normalized_eigenvalues": schur_probs,
        "meets_konu4_vendi_3_0": schur_vs1 >= 3.0 and schur_vs2 >= 3.0,
    }


def gate6_fc_vendi_bps(r0: int, r1: int, r2: int, r3: int, r4: int, r5: int) -> int:
    """Pure-AST (co_names == ()) 6-ring cyclic supermodular readiness gate in basis points."""
    if (
        r0 is True or r0 is False or r1 is True or r1 is False or r2 is True or r2 is False
        or r3 is True or r3 is False or r4 is True or r4 is False or r5 is True or r5 is False
    ):
        return -38000
    if (
        (r0 % 1) != 0 or (r1 % 1) != 0 or (r2 % 1) != 0
        or (r3 % 1) != 0 or (r4 % 1) != 0 or (r5 % 1) != 0
        or (r0 | 0) != r0 or (r1 | 0) != r1 or (r2 | 0) != r2
        or (r3 | 0) != r3 or (r4 | 0) != r4 or (r5 | 0) != r5
    ):
        return -38000
    if (
        r0 < 0 or r0 > 100 or r1 < 0 or r1 > 100 or r2 < 0 or r2 > 100
        or r3 < 0 or r3 > 100 or r4 < 0 or r4 > 100 or r5 < 0 or r5 > 100
    ):
        return -34000
    if r0 < 60 or r1 < 60 or r2 < 60 or r3 < 60 or r4 < 60 or r5 < 60:
        return -26000
    d0 = r0 - 60
    d1 = r1 - 60
    d2 = r2 - 60
    d3 = r3 - 60
    d4 = r4 - 60
    d5 = r5 - 60
    lin = 250 * (d0 + d1 + d2 + d3 + d4 + d5)
    cyc = 2 * (d0 * d1 + d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d0)
    return 40800 + lin + cyc


def verify_pure_ast_gate_contract() -> Dict[str, object]:
    """Verify co_names == () and pure zero-call AST structure of gate6_fc_vendi_bps."""
    src = inspect.getsource(gate6_fc_vendi_bps)
    tree = ast.parse(src)
    calls = [
        node for node in ast.walk(tree)
        if isinstance(node, (ast.Call, ast.For, ast.While, ast.Import, ast.ImportFrom, ast.Try))
    ]
    hessian_adj = (
        gate6_fc_vendi_bps(81, 81, 80, 80, 80, 80)
        - gate6_fc_vendi_bps(81, 80, 80, 80, 80, 80)
        - gate6_fc_vendi_bps(80, 81, 80, 80, 80, 80)
        + gate6_fc_vendi_bps(80, 80, 80, 80, 80, 80)
    )
    hessian_nonadj = (
        gate6_fc_vendi_bps(81, 80, 81, 80, 80, 80)
        - gate6_fc_vendi_bps(81, 80, 80, 80, 80, 80)
        - gate6_fc_vendi_bps(80, 80, 81, 80, 80, 80)
        + gate6_fc_vendi_bps(80, 80, 80, 80, 80, 80)
    )
    return {
        "co_names_empty": gate6_fc_vendi_bps.__code__.co_names == (),
        "zero_calls_loops_imports": len(calls) == 0,
        "min_valid_bps": gate6_fc_vendi_bps(60, 60, 60, 60, 60, 60),
        "max_valid_bps": gate6_fc_vendi_bps(100, 100, 100, 100, 100, 100),
        "bool_penalty_bps": gate6_fc_vendi_bps(True, 90, 90, 90, 90, 90),
        "float_penalty_bps": gate6_fc_vendi_bps(80.5, 90, 90, 90, 90, 90),  # type: ignore[arg-type]
        "adjacent_hessian_bps": hessian_adj,
        "nonadjacent_hessian_bps": hessian_nonadj,
    }


def _poly_from_roots(roots: Sequence[float]) -> List[float]:
    coeffs = [1.0]
    for r in roots:
        nxt = [0.0] * (len(coeffs) + 1)
        for idx, c in enumerate(coeffs):
            nxt[idx] += c
            nxt[idx + 1] -= c * r
        coeffs = nxt
    return coeffs


def _finite_additive_conv_coeffs(p_desc: Sequence[float], q_desc: Sequence[float]) -> List[float]:
    n = len(p_desc) - 1
    out: List[float] = []
    fact_n = math.factorial(n)
    for k in range(n + 1):
        fact_nk = math.factorial(n - k)
        ck = 0.0
        for i in range(k + 1):
            j = k - i
            weight = (math.factorial(n - i) * math.factorial(n - j)) / (fact_n * fact_nk)
            ck += weight * p_desc[i] * q_desc[j]
        out.append(ck)
    return out


def _solve_cubic_real_roots(coeffs: Sequence[float]) -> List[float]:
    _, a, b, c = coeffs
    p = b - (a * a) / 3.0
    q = (2.0 * a * a * a) / 27.0 - (a * b) / 3.0 + c
    m = 2.0 * math.sqrt(-p / 3.0)
    arg = max(-1.0, min(1.0, (3.0 * q) / (p * m)))
    theta = math.acos(arg) / 3.0
    shift = -a / 3.0
    return sorted([
        shift + m * math.cos(theta - 2.0 * math.pi * k / 3.0)
        for k in (0, 1, 2)
    ])


def _inv_phi_from_roots(roots: Sequence[float]) -> float:
    n = len(roots)
    phi = 0.0
    for i in range(n):
        s = sum(1.0 / (roots[i] - roots[j]) for j in range(n) if j != i)
        phi += s * s
    return 1.0 / phi


def verify_firstproof4_n2_identity_and_n3_obstruction() -> Dict[str, object]:
    """Verify exact quadratic identity (n=2) vs strict Stam inequality gap (n=3) in FirstProof4."""
    max_n2_err = 0.0
    quad_pairs = [
        ((-3.0, 1.0), (-2.0, 5.0)),
        ((0.0, 4.0), (-1.5, 2.5)),
        ((-7.0, -1.0), (2.0, 9.0)),
    ]
    for r_p, r_q in quad_pairs:
        p2 = _poly_from_roots(r_p)
        q2 = _poly_from_roots(r_q)
        conv2 = _finite_additive_conv_coeffs(p2, q2)
        disc_conv = conv2[1] * conv2[1] - 4.0 * conv2[2]
        lhs = _inv_phi_from_roots(r_p) + _inv_phi_from_roots(r_q)
        rhs = disc_conv / 2.0
        max_n2_err = max(max_n2_err, abs(rhs - lhs))

    p3 = _poly_from_roots((-2.0, 0.0, 3.0))
    q3 = _poly_from_roots((-1.0, 1.0, 4.0))
    conv3 = _finite_additive_conv_coeffs(p3, q3)
    roots3 = _solve_cubic_real_roots(conv3)
    lhs3 = _inv_phi_from_roots((-2.0, 0.0, 3.0)) + _inv_phi_from_roots((-1.0, 1.0, 4.0))
    rhs3 = _inv_phi_from_roots(roots3)
    gap3 = rhs3 - lhs3

    return {
        "n2_max_abs_identity_error": round(max_n2_err, 15),
        "n2_is_exact_identity": max_n2_err < 1e-12,
        "n3_lhs_inv_phi_sum": round(lhs3, 10),
        "n3_rhs_inv_phi_conv": round(rhs3, 10),
        "n3_strict_stam_gap": round(gap3, 10),
        "n3_obstruction_summary": (
            "Unlike n=2 where 1/Phi_2(p boxplus_2 q) = 1/Phi_2(p) + 1/Phi_2(q) holds with algebraic equality, "
            "n=3 exhibits a strict positive Stam gap (+0.1608700109 on roots (-2,0,3) and (-1,1,4)), requiring "
            "Marcus-Spielman-Srivastava real-rootedness preservation of finite free convolution and Cauchy-Binet "
            "subadditivity not yet present in Mathlib."
        ),
    }


def compute_erdos359_a002048_prefix(length: int = 16) -> List[int]:
    """Compute MacMahon / Erdos #359 segmented numbers (OEIS A002048)."""
    seq = [1]
    while len(seq) < length:
        consec_sums = set()
        for a in range(len(seq)):
            acc = 0
            for b in range(a, len(seq)):
                acc += seq[b]
                consec_sums.add(acc)
        cand = seq[-1] + 1
        while cand in consec_sums:
            cand += 1
        seq.append(cand)
    return seq


def build_receipt_sha256(payload: Mapping[str, object]) -> str:
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    if chr(36) in canon:
        raise ValueError("KURAL-3 violation: literal chr(36) detected")
    return hashlib.sha256(canon.encode("utf-8")).hexdigest()


if __name__ == "__main__":
    summary = {
        "module": "fc_upstream_ast_parity_vendi_gate",
        "version": MODULE_VERSION,
        "cost_usd": COST_USD,
        "gate6_contract": verify_pure_ast_gate_contract(),
        "firstproof4_audit": verify_firstproof4_n2_identity_and_n3_obstruction(),
        "erdos359_a002048_16": compute_erdos359_a002048_prefix(16),
    }
    summary["receipt_sha256"] = build_receipt_sha256(summary)
    print(json.dumps(summary, indent=2, ensure_ascii=False))
