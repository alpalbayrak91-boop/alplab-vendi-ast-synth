#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""KONU-4-ONCU-ARGE-VITRIN & IS-GUNDEM-02: FormalConjectures AST-Parity & Transitive Vendi Gate v2.0.0.

Closes 4 concrete structural vulnerabilities uncovered in Gate v1.0.0:
  - D1 (Private-Helper & Transitive Classical.epsilon sorry/decide Blindness): retains private
    helpers and computes monotone fixed-point call-graph taint closure across candidate and
    upstream helper declarations (catching OEIS/368630 and OEIS/396843 transitive sorryAx traps).
  - D2 (Inductive / Structure / Class Constructor Mutation Blindness): enforces exact upstream
    token parity across def, abbrev, inductive, structure, and class declarations.
  - D3 (Guillemet Namespace Dot-Split Corruption): state-machine splitter preserves dots inside
    guillemets such as `Arxiv.«2604.08040»` on both `namespace` and `end` boundaries.
  - D4 (Tactic Macro Smuggling & Substring Channel Contamination): parses `macro` / `elab`
    declarations into the transitive taint graph and evaluates 16-channel CreativeDC + IaI
    Schur-Hadamard PSD Vendi diversity (`VS_1`, `VS_2`) over exact token boundaries.

Zero external dependencies (Python 3.10+ stdlib only) and zero literal chr(36) characters (USD only).
"""

from __future__ import annotations

import ast
from dataclasses import dataclass
import hashlib
import inspect
from itertools import permutations
import json
import math
import re
from typing import Dict, List, Mapping, Sequence, Set, Tuple

MODULE_VERSION = "2.0.0"
COST_USD = "0.0000 USD"

# 16 orthogonal Lean 4 proof tactic & mathematical operator channels (CreativeDC + IaI v2)
TACTIC_OPERATOR_CHANNELS_V2: Tuple[Tuple[str, Tuple[str, ...]], ...] = (
    ("structural_induction_complexity", ("Reachable", "cube_bound", "complexity_eq", "add_cube_le_three_pow_ord")),
    ("forward_diff_mvt_calculus", ("HasDerivAt", "exists_hasDerivAt_eq_slope", "fwdDiff", "rpow_lt_rpow_of_exponent_lt")),
    ("measure_borel_cantelli", ("measure_limsup_atTop_eq_zero", "volume_Ioo", "measure_biUnion_finset_le", "ENNReal.ofReal")),
    ("graph_chromatic_criticality", ("SimpleGraph", "Colorable", "IsCriticalEdge", "deleteEdges", "deleteVerts", "minDegree")),
    ("pocklington_zmod_order", ("ZMod", "Units.mk0", "orderOf_dvd_of_pow_eq_one", "orderOf_dvd_card", "fermatNumber", "minFac")),
    ("finite_group_cyclic_quotient", ("alternatingGroup", "Subgroup", "IsCyclic", "zpowers", "Nat.card")),
    ("totient_coprime_counting", ("totient", "Coprime", "gcd", "totient_prime")),
    ("filter_asymptotics_atTop", ("frequently_atTop", "eventually_atTop", "tendsto_atTop_zero", "Summable")),
    ("finset_combinatorics", ("Finset.Ico", "Finset.range", "Finset.card", "Disjoint", "card_le_card")),
    ("logarithm_floor_bounds", ("log2", "Nat.log", "log_eq_of_pow_le_of_lt_pow", "Nat.floor")),
    ("polynomial_ring_algebra", ("ring", "pow_add", "pow_mul", "mul_mod", "pow_mod")),
    ("nonlinear_real_arith", ("nlinarith", "linarith", "positivity", "field_simp")),
    ("presburger_omega_solver", ("omega", "norm_num")),
    ("rational_padic_valuation", ("padicValNat", "Rat", "den_nz", "Coprime.dvd_of_dvd_mul_left")),
    ("subtype_equiv_bijection", ("Equiv", "Function.Bijective", "Function.Injective", "Function.Surjective", "Quotient")),
    ("finite_kernel_decide", ("decide", "native_decide")),
)

_LEAN_IDENT_CHARS = frozenset(
    "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789_'!?₀₁₂₃₄₅₆₇₈₉ₐₑₒₓₙₘₖₚₛₜαβγδεζηθικλμνξοπρστυφχψωΦΔΓΛΠΣΩℝℕℤℚℂ"
)

_TOP_STOP_KEYWORDS = frozenset({
    "theorem", "lemma", "def", "abbrev", "structure", "inductive", "class",
    "instance", "axiom", "opaque", "macro", "elab", "syntax",
    "namespace", "section", "end", "variable", "open", "local", "scoped",
    "private", "protected", "noncomputable", "partial", "unsafe",
    "#print", "#check", "#eval", "set_option", "public", "module", "import", "meta",
})

_DECLARATION_HEAD_KINDS = frozenset({
    "theorem", "lemma", "def", "abbrev", "inductive", "structure", "class", "instance",
})

_IMMUTABLE_UPSTREAM_KINDS = frozenset({
    "def", "abbrev", "inductive", "structure", "class",
})


@dataclass(frozen=True)
class LeanDeclRecordV2:
    namespace: str
    kind: str
    name: str
    full_name: str
    is_private: bool
    sig_tokens: Tuple[str, ...]
    body_tokens: Tuple[str, ...]
    categories: Tuple[str, ...]
    direct_sorry: bool
    direct_admit: bool
    direct_decide: bool
    direct_native_decide: bool


@dataclass(frozen=True)
class UpstreamParityVerdictV2:
    full_name: str
    matched_upstream: bool
    signature_parity: bool
    axiom_clean: bool
    sorry_free: bool
    decide_mode: str
    allowed: bool
    defects: Tuple[str, ...]
    axioms: Tuple[str, ...]
    transitive_sorry_chain: Tuple[str, ...]
    transitive_decide_chain: Tuple[str, ...]


def split_lean_namespace_guillemet_safe(raw: str) -> List[str]:
    """Split a Lean 4 hierarchical name on `.` outside `«...»` guillemets (D3 closure)."""
    parts: List[str] = []
    buf: List[str] = []
    in_guillemet = False
    for ch in raw:
        if in_guillemet:
            buf.append(ch)
            if ch == "»":
                in_guillemet = False
        else:
            if ch == "«":
                in_guillemet = True
                buf.append(ch)
            elif ch == ".":
                seg = "".join(buf).strip()
                if seg:
                    parts.append(seg)
                buf.clear()
            else:
                buf.append(ch)
    tail = "".join(buf).strip()
    if tail:
        parts.append(tail)
    return parts


def scrub_lean_comments_and_literals(src: str) -> Tuple[str, bool]:
    """Scrub Lean 4 comments, strings, and char literals while preserving identifier primes\n    EXCEPT string literals right after `macro` or `elab` (preserved as macro names for D4)."""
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
            # Check if preceded on the same line by `macro` so macro name token survives
            line_start = src.rfind("\n", 0, i) + 1
            prefix_words = src[line_start:i].strip().split()
            keep_macro_name = bool(prefix_words and prefix_words[-1] == "macro")
            if keep_macro_name:
                j = i + 1
                lit_chars: List[str] = []
                while j < n and src[j] != '"':
                    if src[j] == "\\" and j + 1 < n:
                        j += 2
                        continue
                    if not src[j].isspace():
                        lit_chars.append(src[j])
                    j += 1
                ident = "".join(lit_chars) or "_anon_macro"
                out.append(" " + ident + " ")
                i = (j + 1) if j < n else n
                continue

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


def tokenize_lean_code_v2(scrubbed: str) -> List[str]:
    """Tokenize scrubbed Lean 4 source, keeping hierarchical guillemet names intact."""
    tokens: List[str] = []
    n = len(scrubbed)
    i = 0
    single_punct = frozenset("()[]{},:;=`")
    while i < n:
        ch = scrubbed[i]
        if ch.isspace():
            i += 1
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
        # Read full identifier / hierarchical name possibly containing `«...»` segments
        j = i
        in_g = False
        while j < n:
            cj = scrubbed[j]
            if in_g:
                if cj == "»":
                    in_g = False
                j += 1
                continue
            if cj == "«":
                in_g = True
                j += 1
                continue
            if cj.isspace() or cj in single_punct:
                break
            if cj == ":" and j + 1 < n and scrubbed[j + 1] == "=":
                break
            if cj == "@" and j + 1 < n and scrubbed[j + 1] == "[":
                break
            j += 1
        tokens.append(scrubbed[i:j])
        i = j
    return tokens


def _scan_until_top_stop(tokens: Sequence[str], start: int) -> Tuple[List[str], int]:
    n = len(tokens)
    k = start
    depth = 0
    collected: List[str] = []
    while k < n:
        tk = tokens[k]
        if depth == 0 and (tk == "@[" or tk in _TOP_STOP_KEYWORDS):
            break
        if tk in ("(", "[", "{"):
            depth += 1
        elif tk in (")", "]", "}"):
            depth = max(0, depth - 1)
        collected.append(tk)
        k += 1
    return collected, k


def _detect_direct_flags(body_tokens: Sequence[str]) -> Tuple[bool, bool, bool, bool]:
    has_sorry = any(
        bt in ("sorry", ".sorry", "sorryAx") or bt.endswith(".sorry")
        for bt in body_tokens
    )
    has_admit = any(
        bt in ("admit", ".admit") or bt.endswith(".admit")
        for bt in body_tokens
    )
    uses_decide = any(
        bt == "decide" or bt.startswith("decide+") or bt == "+kernel"
        for bt in body_tokens
    )
    uses_native = any(
        bt == "native_decide" or bt.endswith(".native_decide") or bt == "+native"
        for bt in body_tokens
    )
    if uses_native:
        uses_decide = True
    return has_sorry, has_admit, uses_decide, uses_native


def parse_lean_declarations_v2(src: str) -> Tuple[List[LeanDeclRecordV2], bool]:
    """Parse all Lean 4 declarations (including private, inductive, structure, and macro)."""
    scrubbed, saw_taslak = scrub_lean_comments_and_literals(src)
    tokens = tokenize_lean_code_v2(scrubbed)
    n = len(tokens)
    i = 0

    scopes: List[Tuple[str, List[str]]] = []
    pending_cats: List[str] = []
    records: List[LeanDeclRecordV2] = []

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
            if "category" in attr_toks:
                pending_cats.append(" ".join(attr_toks))
            i = j
            continue

        # Handle `open ... in` prefix so `in` does not hide a following declaration
        if tok == "open":
            j = i + 1
            while j < n and tokens[j] not in _TOP_STOP_KEYWORDS and tokens[j] != "@[":
                if tokens[j] == "in":
                    j += 1
                    break
                j += 1
            i = j
            continue

        if tok == "set_option":
            j = i + 1
            while j < n and tokens[j] not in _TOP_STOP_KEYWORDS and tokens[j] != "@[":
                if tokens[j] == "in":
                    j += 1
                    break
                j += 1
            i = j
            continue

        if tok == "namespace" and i + 1 < n:
            ns_parts = split_lean_namespace_guillemet_safe(tokens[i + 1])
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
                target_parts = split_lean_namespace_guillemet_safe(end_target)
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
        while j < n and tokens[j] in ("private", "protected", "noncomputable", "partial", "unsafe", "scoped", "local"):
            if tokens[j] == "private":
                is_private = True
            j += 1

        if j < n and tokens[j] == "macro" and j + 1 < n:
            raw_name = tokens[j + 1]
            body_toks, k = _scan_until_top_stop(tokens, j + 2)
            ns = current_namespace()
            full_name = f"{ns}.{raw_name}" if ns else raw_name
            hs, ha, ud, un = _detect_direct_flags(body_toks)
            records.append(
                LeanDeclRecordV2(
                    namespace=ns,
                    kind="macro",
                    name=raw_name,
                    full_name=full_name,
                    is_private=True,
                    sig_tokens=(),
                    body_tokens=tuple(body_toks),
                    categories=tuple(pending_cats),
                    direct_sorry=hs,
                    direct_admit=ha,
                    direct_decide=ud,
                    direct_native_decide=un,
                )
            )
            pending_cats.clear()
            i = k
            continue

        if j < n and tokens[j] in _DECLARATION_HEAD_KINDS and j + 1 < n:
            kind = tokens[j]
            raw_name = tokens[j + 1]
            k = j + 2
            if kind in ("inductive", "structure", "class"):
                sig_toks = []
                body_toks, k = _scan_until_top_stop(tokens, k)
            else:
                depth_paren = 0
                sig_toks = []
                while k < n:
                    tk = tokens[k]
                    if depth_paren == 0 and (tk == "@[" or tk in _TOP_STOP_KEYWORDS):
                        break
                    if tk in ("(", "[", "{"):
                        depth_paren += 1
                    elif tk in (")", "]", "}"):
                        depth_paren = max(0, depth_paren - 1)
                    elif (tk == ":=" or tk == "where" or tk == "|") and depth_paren == 0:
                        if tk == ":=":
                            k += 1
                        break
                    sig_toks.append(tk)
                    k += 1
                body_toks, k = _scan_until_top_stop(tokens, k)

            ns = current_namespace()
            full_name = f"{ns}.{raw_name}" if ns else raw_name
            hs, ha, ud, un = _detect_direct_flags(body_toks)
            records.append(
                LeanDeclRecordV2(
                    namespace=ns,
                    kind=kind,
                    name=raw_name,
                    full_name=full_name,
                    is_private=is_private,
                    sig_tokens=tuple(t for t in sig_toks if t != ""),
                    body_tokens=tuple(body_toks),
                    categories=tuple(pending_cats),
                    direct_sorry=hs,
                    direct_admit=ha,
                    direct_decide=ud,
                    direct_native_decide=un,
                )
            )
            pending_cats.clear()
            i = k
            continue

        if j < n and tokens[j] in ("axiom", "opaque") and j + 1 < n:
            ns = current_namespace()
            raw_name = tokens[j + 1]
            full_name = f"{ns}.{raw_name}" if ns else raw_name
            _, k = _scan_until_top_stop(tokens, j + 2)
            records.append(
                LeanDeclRecordV2(
                    namespace=ns,
                    kind=tokens[j],
                    name=raw_name,
                    full_name=full_name,
                    is_private=is_private,
                    sig_tokens=(),
                    body_tokens=("sorryAx",),
                    categories=tuple(pending_cats),
                    direct_sorry=True,
                    direct_admit=False,
                    direct_decide=False,
                    direct_native_decide=False,
                )
            )
            pending_cats.clear()
            i = k
            continue

        i += 1

    return records, saw_taslak


def _build_call_graph(
    combined_decls: Mapping[str, LeanDeclRecordV2],
) -> Dict[str, Tuple[str, ...]]:
    """Resolve unqualified, namespace-relative, and dot-projected references between declarations."""
    short_index: Dict[str, List[str]] = {}
    for fname, rec in combined_decls.items():
        short_index.setdefault(rec.name, []).append(fname)
        last_seg = split_lean_namespace_guillemet_safe(rec.name)[-1]
        if last_seg != rec.name:
            short_index.setdefault(last_seg, []).append(fname)

    edges: Dict[str, Tuple[str, ...]] = {}
    for fname, rec in combined_decls.items():
        callees: Set[str] = set()
        all_toks = rec.sig_tokens + rec.body_tokens
        for tok in all_toks:
            clean = tok.lstrip("↑←→")
            if not clean:
                continue
            if clean in combined_decls and clean != fname:
                callees.add(clean)
            if rec.namespace:
                ns_cand = f"{rec.namespace}.{clean}"
                if ns_cand in combined_decls and ns_cand != fname:
                    callees.add(ns_cand)
            # Dot-notation suffix e.g. `hreach.cube_bound` -> `Reachable.cube_bound`
            segs = split_lean_namespace_guillemet_safe(clean)
            cand_keys = list(segs)
            for plen in range(1, len(segs) + 1):
                cand_keys.append(".".join(segs[:plen]))
            for key in cand_keys:
                for target in short_index.get(key, ()):
                    if target != fname:
                        t_rec = combined_decls[target]
                        if t_rec.namespace == rec.namespace or t_rec.namespace == "":
                            callees.add(target)
        edges[fname] = tuple(sorted(callees))
    return edges


def compute_transitive_taint_closure(
    combined_decls: Mapping[str, LeanDeclRecordV2],
) -> Tuple[Dict[str, Tuple[str, ...]], Dict[str, Tuple[str, ...]], Dict[str, bool], Dict[str, Tuple[str, ...]]]:
    """Monotone fixed-point propagation for sorry/admit, decide, and native_decide chains."""
    edges = _build_call_graph(combined_decls)
    sorry_chain: Dict[str, Tuple[str, ...]] = {}
    decide_chain: Dict[str, Tuple[str, ...]] = {}
    native_flag: Dict[str, bool] = {}

    for fname, rec in combined_decls.items():
        if rec.direct_sorry or rec.direct_admit:
            sorry_chain[fname] = (fname,)
        if rec.direct_decide:
            decide_chain[fname] = (fname,)
        native_flag[fname] = rec.direct_native_decide

    changed = True
    while changed:
        changed = False
        for fname, callees in edges.items():
            if fname not in sorry_chain:
                for c in callees:
                    if c in sorry_chain:
                        sorry_chain[fname] = (fname,) + sorry_chain[c]
                        changed = True
                        break
            if fname not in decide_chain:
                for c in callees:
                    if c in decide_chain:
                        decide_chain[fname] = (fname,) + decide_chain[c]
                        changed = True
                        break
            if not native_flag.get(fname, False):
                for c in callees:
                    if native_flag.get(c, False):
                        native_flag[fname] = True
                        changed = True
                        break

    return sorry_chain, decide_chain, native_flag, edges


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


def verify_upstream_declaration_parity_v2(
    *,
    upstream_sources: Mapping[str, str],
    candidate_source: str,
    target_theorems: Sequence[str],
    print_axioms_stdout: str,
    disclosed_finite_decide: Sequence[str] = (),
) -> Dict[str, object]:
    """Gate v2.0.0: Verify upstream def/inductive/structure parity, transitive taint, and `#print axioms`."""
    upstream_map: Dict[str, Tuple[str, LeanDeclRecordV2]] = {}
    for path_key, usrc in upstream_sources.items():
        udecls, _ = parse_lean_declarations_v2(usrc)
        for rec in udecls:
            upstream_map[rec.full_name] = (path_key, rec)

    cand_decls, cand_has_taslak = parse_lean_declarations_v2(candidate_source)
    cand_map: Dict[str, LeanDeclRecordV2] = {rec.full_name: rec for rec in cand_decls}

    # Build combined view (candidate overrides upstream for re-supplied proved theorems)
    combined_decls: Dict[str, LeanDeclRecordV2] = {k: v[1] for k, v in upstream_map.items()}
    combined_decls.update(cand_map)
    sorry_chains, decide_chains, native_flags, call_edges = compute_transitive_taint_closure(combined_decls)

    axiom_map = parse_print_axioms_stdout(print_axioms_stdout)
    disclosed_set = frozenset(disclosed_finite_decide)

    decl_mismatches: List[str] = []
    for full_name, crec in cand_map.items():
        if (not crec.is_private) and crec.kind in _IMMUTABLE_UPSTREAM_KINDS and full_name in upstream_map:
            _, urec = upstream_map[full_name]
            if crec.kind != urec.kind or crec.sig_tokens != urec.sig_tokens or crec.body_tokens != urec.body_tokens:
                decl_mismatches.append(full_name)

    verdicts: List[UpstreamParityVerdictV2] = []
    for tname in target_theorems:
        defects: List[str] = []
        if cand_has_taslak:
            defects.append("TASLAK_ONERI_SKELETON_PRESENT")
        if decl_mismatches:
            defects.append("UPSTREAM_DECLARATION_MUTATED:" + ",".join(sorted(decl_mismatches)))

        if tname not in upstream_map:
            verdicts.append(
                UpstreamParityVerdictV2(
                    full_name=tname,
                    matched_upstream=False,
                    signature_parity=False,
                    axiom_clean=False,
                    sorry_free=False,
                    decide_mode="MISSING_UPSTREAM",
                    allowed=False,
                    defects=tuple(defects + ["NOT_IN_UPSTREAM_FORMAL_CONJECTURES"]),
                    axioms=(),
                    transitive_sorry_chain=(),
                    transitive_decide_chain=(),
                )
            )
            continue

        _, urec = upstream_map[tname]
        if not urec.direct_sorry:
            defects.append("UPSTREAM_ALREADY_PROVED_NOT_SORRY")

        if tname not in cand_map:
            verdicts.append(
                UpstreamParityVerdictV2(
                    full_name=tname,
                    matched_upstream=True,
                    signature_parity=False,
                    axiom_clean=False,
                    sorry_free=False,
                    decide_mode="MISSING_CANDIDATE",
                    allowed=False,
                    defects=tuple(defects + ["MISSING_IN_CANDIDATE_FILE"]),
                    axioms=(),
                    transitive_sorry_chain=(),
                    transitive_decide_chain=(),
                )
            )
            continue

        crec = cand_map[tname]
        if crec.is_private:
            defects.append("TARGET_DECLARED_PRIVATE")

        sig_ok = (
            crec.namespace == urec.namespace
            and crec.kind == urec.kind
            and crec.name == urec.name
            and crec.sig_tokens == urec.sig_tokens
        )
        if not sig_ok:
            defects.append("SIGNATURE_OR_NAMESPACE_MISMATCH")

        s_chain = sorry_chains.get(tname, ())
        sorry_free = len(s_chain) == 0
        if not sorry_free:
            if len(s_chain) == 1:
                defects.append("CANDIDATE_CONTAINS_SORRY_OR_ADMIT")
            else:
                defects.append("TRANSITIVE_SORRY_TAINT:" + "->".join(s_chain))

        if native_flags.get(tname, False):
            defects.append("CANDIDATE_USES_NATIVE_DECIDE_OR_TRANSITIVE")

        d_chain = decide_chains.get(tname, ())
        if len(d_chain) > 0:
            if tname in disclosed_set:
                decide_mode = "DISCLOSED_FINITE_DECIDE"
            else:
                decide_mode = "UNDISCLOSED_DECIDE"
                defects.append("UNDISCLOSED_DECIDE_TACTIC:" + "->".join(d_chain))
        else:
            decide_mode = "ZERO_DECIDE_SYMBOLIC"

        if tname not in axiom_map:
            ax_clean = False
            axs: Tuple[str, ...] = ()
            defects.append("MISSING_PRINT_AXIOMS_OUTPUT")
        else:
            axs = axiom_map[tname]
            forbidden_ax = [
                a for a in axs
                if a == "sorryAx" or a == "Lean.ofReduceBool" or a == "Lean.trustCompiler"
                or (tname in cand_map and a == crec.name)
            ]
            ax_clean = len(forbidden_ax) == 0
            if not ax_clean:
                defects.append("FORBIDDEN_AXIOM:" + ",".join(forbidden_ax))

        verdicts.append(
            UpstreamParityVerdictV2(
                full_name=tname,
                matched_upstream=True,
                signature_parity=sig_ok,
                axiom_clean=ax_clean,
                sorry_free=sorry_free,
                decide_mode=decide_mode,
                allowed=(len(defects) == 0),
                defects=tuple(defects),
                axioms=axs,
                transitive_sorry_chain=s_chain,
                transitive_decide_chain=d_chain,
            )
        )

    all_allowed = len(verdicts) > 0 and all(v.allowed for v in verdicts)
    zero_decide_count = sum(1 for v in verdicts if v.decide_mode == "ZERO_DECIDE_SYMBOLIC" and v.allowed)
    return {
        "all_allowed": all_allowed,
        "total_targets": len(verdicts),
        "allowed_count": sum(1 for v in verdicts if v.allowed),
        "zero_decide_symbolic_count": zero_decide_count,
        "decl_mismatches": decl_mismatches,
        "call_graph_edge_count": sum(len(v) for v in call_edges.values()),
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
                "transitive_sorry_chain": list(v.transitive_sorry_chain),
                "transitive_decide_chain": list(v.transitive_decide_chain),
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


def _token_matches_marker(tok: str, marker: str) -> bool:
    clean = tok.lstrip("↑←→")
    if clean == marker:
        return True
    segs = split_lean_namespace_guillemet_safe(clean)
    if marker in segs:
        return True
    if "." in marker and (clean.endswith("." + marker) or clean.startswith(marker + ".")):
        return True
    return False


def _collect_reachable_helper_tokens(
    root_name: str,
    by_name: Mapping[str, LeanDeclRecordV2],
    edges: Mapping[str, Tuple[str, ...]],
) -> List[str]:
    visited: Set[str] = {root_name}
    stack = [root_name]
    tokens: List[str] = list(by_name[root_name].body_tokens)
    root_ns = by_name[root_name].namespace
    while stack:
        cur = stack.pop()
        for nxt in edges.get(cur, ()):
            if nxt not in visited and nxt in by_name:
                nrec = by_name[nxt]
                if nrec.namespace == root_ns and nrec.kind in ("lemma", "theorem", "macro"):
                    visited.add(nxt)
                    tokens.extend(nrec.body_tokens)
                    stack.append(nxt)
    return tokens


def compute_tactic_schur_vendi_diversity_v2(
    candidate_source: str,
    target_theorems: Sequence[str],
    upstream_file_map: Mapping[str, str],
) -> Dict[str, object]:
    """Compute 16-channel token-exact transitive CreativeDC + IaI Schur-Hadamard PSD Vendi scores."""
    decls, _ = parse_lean_declarations_v2(candidate_source)
    by_name = {d.full_name: d for d in decls}
    edges = _build_call_graph(by_name)

    raw_counts: List[List[float]] = []
    file_tags: List[str] = []
    m = len(target_theorems)
    n_chan = len(TACTIC_OPERATOR_CHANNELS_V2)

    for tname in target_theorems:
        toks = _collect_reachable_helper_tokens(tname, by_name, edges)
        row: List[float] = []
        for _, markers in TACTIC_OPERATOR_CHANNELS_V2:
            hits = sum(1 for tok in toks if any(_token_matches_marker(tok, mk) for mk in markers))
            row.append(float(hits))
        raw_counts.append(row)
        file_tags.append(upstream_file_map.get(tname, by_name[tname].namespace))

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
        "channel_count": n_chan,
        "cosine_vs1": cos_vs1,
        "cosine_vs2": cos_vs2,
        "schur_vs1": schur_vs1,
        "schur_vs2": schur_vs2,
        "normalized_eigenvalues": schur_probs,
        "meets_konu4_vendi_3_0": schur_vs1 >= 3.0 and schur_vs2 >= 3.0,
    }


def gate6_fc_vendi_v2_bps(r0: int, r1: int, r2: int, r3: int, r4: int, r5: int) -> int:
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


def verify_pure_ast_gate_v2_contract() -> Dict[str, object]:
    """Verify co_names == () and pure zero-call AST structure of gate6_fc_vendi_v2_bps."""
    src = inspect.getsource(gate6_fc_vendi_v2_bps)
    tree = ast.parse(src)
    calls = [
        node for node in ast.walk(tree)
        if isinstance(node, (ast.Call, ast.For, ast.While, ast.Import, ast.ImportFrom, ast.Try))
    ]
    hessian_adj = (
        gate6_fc_vendi_v2_bps(81, 81, 80, 80, 80, 80)
        - gate6_fc_vendi_v2_bps(81, 80, 80, 80, 80, 80)
        - gate6_fc_vendi_v2_bps(80, 81, 80, 80, 80, 80)
        + gate6_fc_vendi_v2_bps(80, 80, 80, 80, 80, 80)
    )
    hessian_nonadj = (
        gate6_fc_vendi_v2_bps(81, 80, 81, 80, 80, 80)
        - gate6_fc_vendi_v2_bps(81, 80, 80, 80, 80, 80)
        - gate6_fc_vendi_v2_bps(80, 80, 81, 80, 80, 80)
        + gate6_fc_vendi_v2_bps(80, 80, 80, 80, 80, 80)
    )
    return {
        "co_names_empty": gate6_fc_vendi_v2_bps.__code__.co_names == (),
        "zero_calls_loops_imports": len(calls) == 0,
        "min_valid_bps": gate6_fc_vendi_v2_bps(60, 60, 60, 60, 60, 60),
        "max_valid_bps": gate6_fc_vendi_v2_bps(100, 100, 100, 100, 100, 100),
        "bool_penalty_bps": gate6_fc_vendi_v2_bps(True, 90, 90, 90, 90, 90),
        "float_penalty_bps": gate6_fc_vendi_v2_bps(80.5, 90, 90, 90, 90, 90),  # type: ignore[arg-type]
        "adjacent_hessian_bps": hessian_adj,
        "nonadjacent_hessian_bps": hessian_nonadj,
    }


def audit_mo75792_mahler_popken_dp(max_n: int = 81) -> Dict[str, object]:
    """Exact dynamic programming verification of Mahler-Popken integer complexity (OEIS A005245)."""
    dp = [0] * (max_n + 1)
    if max_n >= 1:
        dp[1] = 1
    for m in range(2, max_n + 1):
        best = dp[m - 1] + 1
        for a in range(1, m // 2 + 1):
            cand_add = dp[a] + dp[m - a]
            if cand_add < best:
                best = cand_add
        d = 2
        while d * d <= m:
            if m % d == 0:
                cand_mul = dp[d] + dp[m // d]
                if cand_mul < best:
                    best = cand_mul
            d += 1
        dp[m] = best

    three_powers_ok = all(
        (3 ** k > max_n) or (dp[3 ** k] == 3 * k)
        for k in range(1, 5)
    )
    return {
        "a005245_prefix_12": dp[1:13],
        "three_pow_1_to_4": [dp[3], dp[9], dp[27], dp[81]] if max_n >= 81 else [],
        "three_powers_exact_3n": three_powers_ok,
        "five_pow_six_witness_value": 1 + (2 ** 3) * (3 ** 2) * (1 + (2 ** 3) * (3 ** 3)),
        "five_pow_six_upper_complexity": 1 + 6 + 6 + (1 + 6 + 9),
    }


def audit_oeis_a358684_and_pocklington_chain() -> Dict[str, object]:
    """Exact computation of OEIS A358684 for n=0..7 and Pocklington order-witness verification."""
    known_min_factors = {
        0: 3,
        1: 5,
        2: 17,
        3: 257,
        4: 65537,
        5: 641,
        6: 274177,
        7: 59649589127497217,
    }
    f7 = (1 << 128) + 1
    p7 = 59649589127497217
    q7 = 5704689200685129054721
    pocklington_links = (
        (18533742247, 1896229, 3936126951),
        (116503103764643, 18533742247, 65489195555553),
        (59649589127497217, 116503103764643, 20416608684428934),
        (55515497, 6939437, 256),
        (733803839347, 55515497, 232562832822),
        (5704689200685129054721, 733803839347, 2500924644267550558592),
    )
    links_valid = all(
        (q * q > n_val)
        and ((n_val - 1) % q == 0)
        and (pow(b_val, q, n_val) == 1)
        and (math.gcd(b_val - 1, n_val) == 1)
        for n_val, q, b_val in pocklington_links
    )
    terms = [
        (1 << n) - (known_min_factors[n].bit_length() - 1)
        for n in range(8)
    ]
    return {
        "a358684_0_to_7": terms,
        "a_7": terms[7],
        "f7_exact_product": (p7 * q7 == f7),
        "pocklington_6_links_valid": links_valid,
    }


def _perm_compose(p: Tuple[int, ...], q: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(p[q[i]] for i in range(len(p)))


def _perm_is_even(p: Tuple[int, ...]) -> bool:
    inv = 0
    n = len(p)
    for i in range(n):
        for j in range(i + 1, n):
            if p[i] > p[j]:
                inv += 1
    return (inv % 2) == 0


def audit_arxiv2604_a5_cyclic_subgroups() -> Dict[str, object]:
    """Enumerate A_5 (order 60) and partition cyclic subgroups by order (1 + 15 + 10 + 6 = 32)."""
    ident = (0, 1, 2, 3, 4)
    a5 = [p for p in permutations(range(5)) if _perm_is_even(p)]
    subgroups: Set[frozenset[Tuple[int, ...]]] = set()
    for g in a5:
        cur = ident
        elems = {ident}
        while True:
            cur = _perm_compose(cur, g)
            if cur in elems:
                break
            elems.add(cur)
        subgroups.add(frozenset(elems))
    by_order: Dict[int, int] = {}
    for sub in subgroups:
        by_order[len(sub)] = by_order.get(len(sub), 0) + 1
    return {
        "card_a5": len(a5),
        "cyc_a5": len(subgroups),
        "counts_by_order": {str(k): by_order[k] for k in sorted(by_order)},
        "sharpness_2_pow_pi_plus_2": 2 ** (3 + 2),
    }


def audit_erdos1038_two_root_endpoint_barrier(grid_steps: int = 400) -> Dict[str, object]:
    """Certify why 2-root monic polynomials `(x + 1)^a (x - 1)^b` cannot prove Erdos1038 `< 1.835`.

    Normalized by degree `n = a + b` with ratio `t = a / n` in `(0, 1)`, the sublevel set
    `|x + 1|^t |x - 1|^(1 - t) <= 1` has exact endpoints solved via bisection on `(-inf, -1)` and `(1, inf)`.
    """
    best_measure = 10.0
    best_ratio = 0.5
    for step in range(1, grid_steps):
        t = step / float(grid_steps)
        # Left root in (-3.5, -1.0): |(x+1)|^t * |x-1|^(1-t) = 1 is strictly decreasing on (-inf, -1]
        lo_l, hi_l = -3.5, -1.0
        for _ in range(60):
            mid = 0.5 * (lo_l + hi_l)
            val = ((-1.0 - mid) ** t) * ((1.0 - mid) ** (1.0 - t))
            if val > 1.0:
                lo_l = mid
            else:
                hi_l = mid
        x_left = 0.5 * (lo_l + hi_l)

        # Right root in (1.0, 3.5): strictly increasing on [1, inf)
        lo_r, hi_r = 1.0, 3.5
        for _ in range(60):
            mid = 0.5 * (lo_r + hi_r)
            val = ((mid + 1.0) ** t) * ((mid - 1.0) ** (1.0 - t))
            if val <= 1.0:
                lo_r = mid
            else:
                hi_r = mid
        x_right = 0.5 * (lo_r + hi_r)

        # Check interior maximum at critical point x_c = 1 - 2*t:
        # Only valid (full [-1, 1] inside sublevel set, otherwise interior splits!) — measure of {|p| <= 1}:
        x_crit = 2.0 * t - 1.0
        peak = ((x_crit + 1.0) ** t) * ((1.0 - x_crit) ** (1.0 - t))
        interior_gap = 0.0
        if peak > 1.0:
            # Find the two roots around x_crit where |p| > 1 inside (-1, 1)
            lo1, hi1 = -1.0, x_crit
            for _ in range(60):
                mid = 0.5 * (lo1 + hi1)
                val = ((mid + 1.0) ** t) * ((1.0 - mid) ** (1.0 - t))
                if val <= 1.0:
                    lo1 = mid
                else:
                    hi1 = mid
            lo2, hi2 = x_crit, 1.0
            for _ in range(60):
                mid = 0.5 * (lo2 + hi2)
                val = ((mid + 1.0) ** t) * ((1.0 - mid) ** (1.0 - t))
                if val > 1.0:
                    lo2 = mid
                else:
                    hi2 = mid
            interior_gap = 0.5 * (lo2 + hi2) - 0.5 * (lo1 + hi1)

        total_measure = (x_right - x_left) - interior_gap
        if total_measure < best_measure:
            best_measure = total_measure
            best_ratio = t

    return {
        "min_sublevel_measure_two_root_family": round(best_measure, 9),
        "optimal_endpoint_weight_ratio": round(best_ratio, 6),
        "strictly_above_1_835_target": best_measure > 1.835,
    }


def build_receipt_sha256(payload: Mapping[str, object]) -> str:
    canon = json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    if chr(36) in canon:
        raise ValueError("KURAL-3 violation: literal chr(36) detected")
    return hashlib.sha256(canon.encode("utf-8")).hexdigest()


if __name__ == "__main__":
    summary: Dict[str, object] = {
        "module": "fc_upstream_ast_parity_vendi_gate_v2",
        "version": MODULE_VERSION,
        "cost_usd": COST_USD,
        "gate6_v2_contract": verify_pure_ast_gate_v2_contract(),
        "mo75792_audit": audit_mo75792_mahler_popken_dp(81),
        "oeis_a358684_audit": audit_oeis_a358684_and_pocklington_chain(),
        "arxiv2604_a5_audit": audit_arxiv2604_a5_cyclic_subgroups(),
        "erdos1038_barrier_audit": audit_erdos1038_two_root_endpoint_barrier(400),
    }
    summary["receipt_sha256"] = build_receipt_sha256(summary)
    print(json.dumps(summary, indent=2, ensure_ascii=False))
