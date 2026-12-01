# SPDX-License-Identifier: MIT
"""ProofGate G77 v2.0.0 (Hardened) + KONU-4 OpenAlex 5-Pair Method-Transfer AST Synthesizer
===========================================================================================
Closes 6 structural escape families (18 counterexamples, G77-V1-D1..D6) discovered in
`vitrin/proofgate_g77_semanteq_auxspec_eg_vendi_gate.py` (v0.77.1), while operationalizing
5 zero-overlap OpenAlex method-transfer pairs (IS-GUNDEM-08, 0/26 overlap in PG17) into
executable, Vendi-diversified Python AST synthesis & verification operators:

  - MT-K4-BCGTB-1: Brzozowski derivative (CS 489 -> Arts/Music Tech 2, Laplace 163.33x)
      -> Op1_BrzozowskiSymbolicRegexAstSplicer (builds on BLG-DCA85F47 linear regex safety)
  - MT-K4-BCGTB-2: Craig interpolation (CS 1424 -> Decision Sciences 2, Laplace 475.00x)
      -> Op2_CraigInterpolantTariffContractSynthesizer (builds on BLG-BF595DAC B >= r*D)
  - MT-K4-BCGTB-3: Tutte polynomial (Math 2389 -> Neuroscience 1, Laplace 1195.00x)
      -> Op3_TutteDeletionContractionReliabilityPruner (builds on BLG-81F11F44 call-DAG)
  - MT-K4-BCGTB-4: Groebner basis (CS 4253 -> Neuroscience 3, Laplace 1063.50x)
      -> Op4_GroebnerPolynomialNormalFormCanonicalizer (exact Fraction Buchberger NF)
  - MT-K4-BCGTB-5: Bisimulation (CS 16610 -> Economics/Finance 8, Laplace 1845.67x)
      -> Op5_PaigeTarjanBisimulationQuotientMinimizer (builds on BLG-DC5842AF & SemantEq)

Literature Grounding (verified live Nov 30, 2026):
  - Li, Ammanamanchi, Bhat & Biderman (Oct 2026), "SemantEq: Faithful Bidirectional
    Equivalence of Formal Statements", https://arxiv.org/html/2610.32919v1
  - Acar et al. (Nov 2026), "Safe Autoformalization: Sufficiency and Necessity with
    Entailment Graphs", https://arxiv.org/html/2611.31571v1
  - Kyng et al. (Nov 2026), "AuXSpec: Learning to Autoformalize Program Specifications
    via Executable Postconditions", https://arxiv.org/html/2611.21421v1
  - Pasarkar & Dieng (Nov 2026), "Vendi Anomaly Scores for Efficient and Accurate
    Anomaly Detection", https://arxiv.org/html/2611.12871
  - Friedman & Dieng (2023), "The Vendi Score: A Diversity Evaluation Metric for
    Machine Learning", https://arxiv.org/abs/2210.02410

License: MIT | KURAL-3 Compliance: 0 chr(36) characters; currency strictly USD.
"""

from __future__ import annotations

import ast
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import math
import re
from typing import Callable, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple

__version__ = "2.0.0"

FORBIDDEN_PROOF_TOKENS_V2: Tuple[str, ...] = (
    "sorry",
    "admit",
    "SorryAx",
    "sorryAx",
    "native_decide",
    "trustCompiler",
    "implemented_by",
    "extern",
    "csimp",
    "unsafe",
    "partial",
    "debug_sorry",
    "lcProof",
    "ofReduceBool",
    "ofReduceNat",
    "skipKernelTC",
)

_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
_DECL_HEAD_RE = re.compile(
    r"^\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(theorem|lemma|def|abbrev)\s+([A-Za-z_][A-Za-z0-9_']*)",
    re.MULTILINE,
)
_AXIOM_HEAD_RE = re.compile(
    r"(?:^|[;\n])\s*(?:@\[[^\]]*\]\s*)*(?:private\s+|protected\s+|noncomputable\s+)*"
    r"(axiom|constant|opaque)\b",
    re.MULTILINE,
)
_NATIVE_CONFIG_RE = re.compile(
    r"(?:\bdecide\s*\+\s*native\b|\bnative\s*:=\s*true\b|\b_native\.|\bset_option\s+debug\.)"
)


# ============================================================================
# G77-V1-D2 Closure: Recursive Brace-Safe Lean 4 Lexer & Native-Config Guard
# ============================================================================

def _is_ident_continue(ch: str) -> bool:
    return ch.isalnum() or ch in ("_", "'")


def _consume_interpolated_brace_expr(source: str, start_idx: int) -> Tuple[str, int]:
    """Consume `{ ... }` inside a Lean 4 interpolated string starting right after `{`,
    correctly tracking nested strings, raw strings, char literals, comments, and
    nested interpolated strings so `"}"` or `'}'` never desynchronizes `brace_depth`.
    """
    n = len(source)
    i = start_idx
    brace_depth = 1
    buf: List[str] = []
    block_depth = 0

    while i < n and brace_depth > 0:
        if block_depth > 0:
            if source.startswith("/-", i):
                block_depth += 1
                i += 2
            elif source.startswith("-/", i):
                block_depth -= 1
                i += 2
            else:
                if source[i] == "\n":
                    buf.append("\n")
                i += 1
            continue

        if source.startswith("/-", i):
            block_depth = 1
            i += 2
            continue

        if source.startswith("--", i):
            while i < n and source[i] != "\n":
                i += 1
            continue

        # Character literal inside interpolation expression: '}' or '\"'
        if source[i] == "'":
            if i + 2 < n and source[i + 1] != "\\" and source[i + 2] == "'":
                buf.append(" ")
                i += 3
                continue
            if i + 3 < n and source[i + 1] == "\\" and source[i + 3] == "'":
                buf.append(" ")
                i += 4
                continue

        # Raw string inside interpolation expression: r#"..."#
        if (
            source[i] == "r"
            and (i == start_idx or not _is_ident_continue(source[i - 1]))
            and i + 1 < n
            and source[i + 1] == "#"
        ):
            j = i + 1
            hashes = 0
            while j < n and source[j] == "#":
                hashes += 1
                j += 1
            if hashes > 0 and j < n and source[j] == '"':
                close_seq = '"' + ("#" * hashes)
                end_raw = source.find(close_seq, j + 1)
                i = n if end_raw == -1 else end_raw + len(close_seq)
                buf.append(" ")
                continue

        # Nested interpolated string inside `{ ... }`: s!"...", m!"...", f!"..."
        if (
            source[i] in ("s", "m", "f")
            and (i == start_idx or not _is_ident_continue(source[i - 1]))
            and i + 2 < n
            and source[i + 1] == "!"
            and source[i + 2] == '"'
        ):
            nested_out, next_i = _consume_interpolated_string(source, i + 3)
            buf.append(" ")
            buf.append(nested_out)
            buf.append(" ")
            i = next_i
            continue

        # Plain string literal inside `{ ... }`: "}" must NOT decrement brace_depth!
        if source[i] == '"':
            i += 1
            while i < n and source[i] != '"':
                if source[i] == "\\":
                    i += 2
                else:
                    i += 1
            if i < n:
                i += 1
            buf.append(" ")
            continue

        if source[i] == "{":
            brace_depth += 1
            buf.append("{")
            i += 1
            continue

        if source[i] == "}":
            brace_depth -= 1
            if brace_depth > 0:
                buf.append("}")
            i += 1
            continue

        buf.append(source[i])
        i += 1

    cleaned_inner = strip_lean_comments_and_strings_v2("".join(buf))
    return cleaned_inner, i


def _consume_interpolated_string(source: str, start_idx: int) -> Tuple[str, int]:
    """Consume body of `s!"..."` starting right after opening `"`."""
    n = len(source)
    i = start_idx
    extracted_exprs: List[str] = []
    while i < n and source[i] != '"':
        if source[i] == "\\":
            i += 2
            continue
        if source.startswith("{{", i) or source.startswith("}}", i):
            i += 2
            continue
        if source[i] == "{":
            expr_clean, next_i = _consume_interpolated_brace_expr(source, i + 1)
            extracted_exprs.append(f" ({expr_clean}) ")
            i = next_i
            continue
        i += 1
    if i < n and source[i] == '"':
        i += 1
    return "".join(extracted_exprs), i


def strip_lean_comments_and_strings_v2(source: str) -> str:
    """Hardened Lean 4 comment/string stripper (closes G77-V1-D2a/b/c)."""
    if not isinstance(source, str):
        raise TypeError("Lean source must be a str")
    out: List[str] = []
    i = 0
    n = len(source)
    block_depth = 0

    while i < n:
        if block_depth > 0:
            if source.startswith("/-", i):
                block_depth += 1
                i += 2
            elif source.startswith("-/", i):
                block_depth -= 1
                i += 2
            else:
                if source[i] == "\n":
                    out.append("\n")
                i += 1
            continue

        if source.startswith("/-", i):
            block_depth = 1
            i += 2
            continue

        if source.startswith("--", i):
            while i < n and source[i] != "\n":
                i += 1
            continue

        if source[i] == "\u00ab":
            end_g = source.find("\u00bb", i + 1)
            if end_g == -1:
                out.append(" ")
                i += 1
                continue
            out.append(" ")
            out.append(source[i + 1 : end_g])
            out.append(" ")
            i = end_g + 1
            continue

        if source[i] == "'":
            if i + 2 < n and source[i + 1] != "\\" and source[i + 2] == "'":
                out.append(" ")
                i += 3
                continue
            if i + 3 < n and source[i + 1] == "\\" and source[i + 3] == "'":
                out.append(" ")
                i += 4
                continue

        if (
            source[i] == "r"
            and (i == 0 or not _is_ident_continue(source[i - 1]))
            and i + 1 < n
            and source[i + 1] == "#"
        ):
            j = i + 1
            hashes = 0
            while j < n and source[j] == "#":
                hashes += 1
                j += 1
            if hashes > 0 and j < n and source[j] == '"':
                close_seq = '"' + ("#" * hashes)
                end_raw = source.find(close_seq, j + 1)
                i = n if end_raw == -1 else end_raw + len(close_seq)
                out.append(" ")
                continue

        if (
            (i == 0 or not _is_ident_continue(source[i - 1]))
            and source[i].isalpha()
            and i + 2 < n
            and source[i + 1] == "!"
            and source[i + 2] == '"'
        ):
            interp_out, next_i = _consume_interpolated_string(source, i + 3)
            out.append(" ")
            out.append(interp_out)
            out.append(" ")
            i = next_i
            continue

        if source[i] == '"':
            i += 1
            while i < n and source[i] != '"':
                if source[i] == "\\":
                    i += 2
                else:
                    i += 1
            if i < n:
                i += 1
            out.append(" ")
            continue

        out.append(source[i])
        i += 1

    return "".join(out)


def scan_forbidden_tokens_v2(source: str) -> List[str]:
    """Scan Lean 4 source for forbidden tokens, axioms, and `+native`/debug escapes."""
    cleaned = strip_lean_comments_and_strings_v2(source)
    tokens = set(_IDENT_RE.findall(cleaned))
    found = [tok for tok in FORBIDDEN_PROOF_TOKENS_V2 if tok in tokens]
    for m in _AXIOM_HEAD_RE.finditer(cleaned):
        kw = m.group(1)
        if kw not in found:
            found.append(kw)
    if _NATIVE_CONFIG_RE.search(cleaned):
        found.append("native_or_debug_escape")
    if "\u00ab" in source and "\u00bb" not in source:
        found.append("unclosed_guillemet")
    return sorted(set(found))


# ============================================================================
# G77-V1-D3 Closure: Control-Flow & Subgoal-Aware SemantEq Witness Gate v2.0
# ============================================================================

@dataclass(frozen=True)
class SemantEqAuditResultV2:
    verdict: str
    reason_codes: Tuple[str, ...]
    has_mp: bool
    has_mpr: bool
    mp_uses_hyp: bool
    mpr_uses_hyp: bool
    forbidden_tokens: Tuple[str, ...]


def _canonicalize_prop_text(prop: str) -> str:
    s = strip_lean_comments_and_strings_v2(prop).strip()
    while s.startswith("(") and s.endswith(")"):
        inner = s[1:-1].strip()
        depth = 0
        ok = True
        for ch in inner:
            if ch == "(":
                depth += 1
            elif ch == ")":
                depth -= 1
                if depth < 0:
                    ok = False
                    break
        if ok and depth == 0:
            s = inner
        else:
            break
    s = re.sub(r"\s+", " ", s).strip()
    return s


def _split_top_level_pair(expr: str) -> Optional[Tuple[str, str]]:
    s = expr.strip()
    for open_b, close_b in (("\u27e8", "\u27e9"), ("<", ">")):
        if s.startswith(open_b) and s.endswith(close_b):
            inner = s[len(open_b) : -len(close_b)].strip()
            depth = 0
            for idx, ch in enumerate(inner):
                if ch in "([{\u27e8":
                    depth += 1
                elif ch in ")]}\u27e9":
                    depth = max(0, depth - 1)
                elif ch == "," and depth == 0:
                    return inner[:idx].strip(), inner[idx + 1 :].strip()
    if s.startswith("Iff.intro"):
        rest = s[len("Iff.intro") :].strip()
        args: List[str] = []
        i = 0
        n = len(rest)
        while i < n and len(args) < 2:
            while i < n and rest[i].isspace():
                i += 1
            if i >= n:
                break
            if len(args) == 1:
                args.append(rest[i:].strip())
                break
            if rest[i] in "(\u27e8":
                open_c = rest[i]
                close_c = ")" if open_c == "(" else "\u27e9"
                depth = 1
                j = i + 1
                while j < n and depth > 0:
                    if rest[j] == open_c:
                        depth += 1
                    elif rest[j] == close_c:
                        depth -= 1
                    j += 1
                args.append(rest[i:j].strip())
                i = j
            else:
                j = i
                while j < n and not rest[j].isspace():
                    j += 1
                args.append(rest[i:j].strip())
                i = j
        if len(args) == 2:
            return args[0], args[1]
    return None


def _prune_dead_control_flow(body: str) -> Tuple[str, bool]:
    """Prune statically dead `if True/False` and `match True/False/true/false` branches,
    and flag dead-branch decoys (`had_dead_branch = True`).
    """
    s = body.strip()
    m_if = re.match(
        r"^if\s+(True|False|true|false)\s+then\s+(.+?)\s+else\s+(.+)\Z",
        s,
        re.DOTALL,
    )
    if m_if:
        cond, t_br, f_br = m_if.group(1), m_if.group(2).strip(), m_if.group(3).strip()
        live = t_br if cond in ("True", "true") else f_br
        pruned_live, _ = _prune_dead_control_flow(live)
        return pruned_live, True

    m_match = re.match(
        r"^match\s+(True|False|true|false)\s+with\s+(.+)\Z",
        s,
        re.DOTALL,
    )
    if m_match:
        scrut = m_match.group(1).lower()
        arms_raw = [a.strip() for a in m_match.group(2).split("|") if a.strip()]
        for arm in arms_raw:
            if "=>" in arm:
                pat, rhs = arm.split("=>", 1)
                pat_l = pat.strip().lower()
                if pat_l in (scrut, "_"):
                    pruned_live, _ = _prune_dead_control_flow(rhs.strip())
                    return pruned_live, True
        return "", True

    return s, False


def _has_dead_detour_v2(body: str, binder: str) -> bool:
    pruned, had_static_dead_branch = _prune_dead_control_flow(body)
    if had_static_dead_branch and binder not in _IDENT_RE.findall(pruned):
        return True

    tokens = _IDENT_RE.findall(pruned)
    if "const" in tokens and "Function.const" in pruned:
        return True

    if re.search(r"(?:\bfun\b|\u03bb)\s*\(?\s*_\b[^=]*=>", pruned):
        return True

    # Conditional decoy where one branch ignores `binder` via constant witness
    m_any_if = re.match(r"^if\s+(.+?)\s+then\s+(.+?)\s+else\s+(.+)\Z", pruned, re.DOTALL)
    if m_any_if:
        cond_s, t_s, f_s = m_any_if.group(1), m_any_if.group(2), m_any_if.group(3)
        if binder not in _IDENT_RE.findall(cond_s):
            if binder not in _IDENT_RE.findall(t_s) or binder not in _IDENT_RE.findall(f_s):
                return True

    for pat in (
        r"\b(?:let|have)\s+_\s*(?::[^:=]+)?\s*:=\s*([^;\n]+)[;\n](.+)",
    ):
        m_wild = re.search(pat, pruned, re.DOTALL)
        if m_wild:
            rhs, rest = m_wild.group(1), m_wild.group(2)
            if binder in _IDENT_RE.findall(rhs) and binder not in _IDENT_RE.findall(rest):
                return True

    m_named = re.search(
        r"\b(?:let|have)\s+([A-Za-z_][A-Za-z0-9_']*)\s*(?::[^:=]+)?\s*:=\s*([^;\n]+)[;\n](.+)",
        pruned,
        re.DOTALL,
    )
    if m_named:
        alias, rhs, rest = m_named.group(1), m_named.group(2), m_named.group(3)
        rest_tokens = set(_IDENT_RE.findall(rest))
        if binder in _IDENT_RE.findall(rhs) and alias not in rest_tokens and binder not in rest_tokens:
            return True

    return False


def _audit_directional_branch_v2(branch_code: str) -> Tuple[bool, bool, bool]:
    s = branch_code.strip()
    while s.startswith("(") and s.endswith(")"):
        s = s[1:-1].strip()
    if not s:
        return False, False, False
    if re.match(r"^(?:fun|\u03bb)\s+_(?:\s*:[^=]+)?\s*=>", s):
        return True, False, True
    m = re.match(
        r"^(?:fun|\u03bb)\s+\(?([A-Za-z_][A-Za-z0-9_']*)(?:\s*:[^)=]+)?\)?\s*=>\s*(.+)\Z",
        s,
        re.DOTALL,
    )
    if m:
        binder = m.group(1)
        body = m.group(2).strip()
        if binder == "_":
            return True, False, True
        pruned, _ = _prune_dead_control_flow(body)
        uses = binder in _IDENT_RE.findall(pruned)
        dead_detour = _has_dead_detour_v2(body, binder)
        return True, (uses and not dead_detour), dead_detour
    if "Function.const" in s:
        return True, False, True
    if re.match(r"^[A-Za-z_][A-Za-z0-9_'.]*\Z", s):
        return True, True, False
    return True, False, False


def _audit_tactic_subgoal_v2(subgoal: str) -> bool:
    """Verify a tactic subgoal introduces a named hypothesis `h` via `intro h` / `rintro h`
    and actually consumes `h` in a subsequent tactic step.
    """
    steps = [st.strip() for st in re.split(r"[;\n]", subgoal) if st.strip()]
    if not steps:
        return False
    m_intro = re.match(r"^(?:\u00b7\s*|case\s+\S+\s*=>\s*)?(?:intro|rintro)\s+([A-Za-z_][A-Za-z0-9_']*)\b(.*)\Z", steps[0])
    if not m_intro:
        return False
    binder = m_intro.group(1)
    if binder == "_":
        return False
    rest_text = " ; ".join(steps[1:])
    if not rest_text:
        return False
    if _has_dead_detour_v2(rest_text, binder):
        return False
    return binder in _IDENT_RE.findall(rest_text)


def audit_semanteq_witness_v2(
    lhs_prop: str,
    rhs_prop: str,
    proof_term: str,
) -> SemantEqAuditResultV2:
    """Hardened SemantEq bidirectional equivalence gate (closes G77-V1-D3a/b/c)."""
    reasons: List[str] = []
    lhs_canon = _canonicalize_prop_text(lhs_prop)
    rhs_canon = _canonicalize_prop_text(rhs_prop)
    proof_clean = strip_lean_comments_and_strings_v2(proof_term).strip()

    forbidden = scan_forbidden_tokens_v2(lhs_prop + "\n" + rhs_prop + "\n" + proof_term)
    if forbidden:
        reasons.append("FORBIDDEN_TOKEN:" + ",".join(forbidden))

    if lhs_canon in ("True", "False") or rhs_canon in ("True", "False"):
        reasons.append("TRIVIAL_PROP_ENDPOINT")
    if lhs_canon == rhs_canon:
        reasons.append("SYNTHETIC_REFLEXIVE_CLONE")

    body = proof_clean
    if ":=" in body:
        body = body.split(":=", 1)[1].strip()
    if body.startswith("by"):
        tactic_rest = body[2:].strip()
        if tactic_rest.startswith("exact "):
            body = tactic_rest[len("exact ") :].strip()
        elif tactic_rest.startswith("refine "):
            body = tactic_rest[len("refine ") :].strip()

    has_mp = False
    has_mpr = False
    mp_uses_hyp = False
    mpr_uses_hyp = False

    if body in ("Iff.rfl", "rfl", "by rfl", "Eq.to_iff rfl"):
        reasons.append("DEFINITIONAL_RFL_NOT_NONTRIVIAL_EQUIV")
    else:
        pair = _split_top_level_pair(body)
        if pair is not None:
            mp_code, mpr_code = pair
            has_mp, mp_uses_hyp, mp_dead = _audit_directional_branch_v2(mp_code)
            has_mpr, mpr_uses_hyp, mpr_dead = _audit_directional_branch_v2(mpr_code)
            if has_mp and not mp_uses_hyp:
                reasons.append("VACUOUS_MP_IGNORES_HYPOTHESIS")
            if mp_dead:
                reasons.append("DEAD_BINDING_DETOUR_MP")
            if has_mpr and not mpr_uses_hyp:
                reasons.append("VACUOUS_MPR_IGNORES_HYPOTHESIS")
            if mpr_dead:
                reasons.append("DEAD_BINDING_DETOUR_MPR")
        elif "constructor" in body:
            after_ctor = body.split("constructor", 1)[1].strip().lstrip(";").strip()
            if "\u00b7" in after_ctor:
                parts = [p.strip() for p in after_ctor.split("\u00b7") if p.strip()]
            elif "case " in after_ctor:
                parts = [
                    "case " + p.strip()
                    for p in re.split(r"\bcase\s+", after_ctor)
                    if p.strip()
                ]
            else:
                intro_splits = re.split(r"(?=\b(?:intro|rintro)\b)", after_ctor)
                parts = [p.strip().rstrip(";") for p in intro_splits if p.strip()]

            if len(parts) == 2:
                has_mp = True
                has_mpr = True
                mp_uses_hyp = _audit_tactic_subgoal_v2(parts[0])
                mpr_uses_hyp = _audit_tactic_subgoal_v2(parts[1])
                if not mp_uses_hyp:
                    reasons.append("VACUOUS_TACTIC_MP_SUBGOAL")
                if not mpr_uses_hyp:
                    reasons.append("VACUOUS_TACTIC_MPR_SUBGOAL")
            else:
                reasons.append("UNSTRUCTURED_CONSTRUCTOR_TACTIC")
        else:
            reasons.append("MISSING_BIDIRECTIONAL_WITNESS_STRUCTURE")

    verdict = (
        "ACCEPTED"
        if (not reasons and has_mp and has_mpr and mp_uses_hyp and mpr_uses_hyp)
        else "REJECTED"
    )
    return SemantEqAuditResultV2(
        verdict=verdict,
        reason_codes=tuple(reasons),
        has_mp=has_mp,
        has_mpr=has_mpr,
        mp_uses_hyp=mp_uses_hyp,
        mpr_uses_hyp=mpr_uses_hyp,
        forbidden_tokens=tuple(forbidden),
    )


def audit_python_ast_dead_control_flow(py_source: str, param_name: str) -> bool:
    """Detect Python AST equivalence witness functions that only mention `param_name`
    inside dead `if False:`, `while False:`, `for _ in ():`, or overwritten branches.
    Returns True iff `param_name` is constructively used on live paths.
    """
    tree = ast.parse(py_source)

    def _live_reads(stmts: Sequence[ast.stmt]) -> Tuple[Set[str], bool]:
        reads: Set[str] = set()
        for st in stmts:
            if isinstance(st, ast.If):
                if isinstance(st.test, ast.Constant) and isinstance(st.test.value, bool):
                    chosen = st.body if st.test.value else st.orelse
                    sub_r, terminated = _live_reads(chosen)
                    reads |= sub_r
                    if terminated:
                        return reads, True
                    continue
                r_test = {n.id for n in ast.walk(st.test) if isinstance(n, ast.Name)}
                r_body, term_b = _live_reads(st.body)
                r_else, term_e = _live_reads(st.orelse)
                if param_name not in r_test and st.orelse:
                    if param_name not in r_body or param_name not in r_else:
                        return set(), True
                reads |= r_test | r_body | r_else
                if term_b and term_e:
                    return reads, True
            elif isinstance(st, ast.While):
                if isinstance(st.test, ast.Constant) and not bool(st.test.value):
                    continue
                reads |= {n.id for n in ast.walk(st) if isinstance(n, ast.Name)}
            elif isinstance(st, ast.For):
                if isinstance(st.iter, (ast.Tuple, ast.List, ast.Set)) and len(st.iter.elts) == 0:
                    continue
                reads |= {n.id for n in ast.walk(st) if isinstance(n, ast.Name)}
            elif isinstance(st, ast.Return):
                if st.value is not None:
                    reads |= {n.id for n in ast.walk(st.value) if isinstance(n, ast.Name)}
                return reads, True
            else:
                reads |= {n.id for n in ast.walk(st) if isinstance(n, ast.Name)}
        return reads, False

    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            live_r, _ = _live_reads(node.body)
            return param_name in live_r
    return False


# ============================================================================
# G77-V1-D4 Closure: Balanced Top-Level Header Splitter & Symbol-Shadow Guard
# ============================================================================

@dataclass(frozen=True)
class AuxSpecFreezeResultV2:
    verdict: str
    target_name: str
    target_sha256_before: str
    target_sha256_after: str
    aux_lemma_names: Tuple[str, ...]
    forbidden_tokens: Tuple[str, ...]
    reason_codes: Tuple[str, ...]


def split_lean_decl_head_v2(decl_source: str) -> Tuple[str, str, Set[str]]:
    """Extract (decl_name, normalized_full_signature_before_top_level_assign, spec_symbols)
    without prematurely splitting on `:=` inside default binder arguments `(k : Nat := 0)`.
    """
    cleaned = strip_lean_comments_and_strings_v2(decl_source).strip()
    if re.search(r"(?:^|[;\n])\s*variable\b", cleaned):
        raise ValueError("Injected `variable` context declarations are forbidden inside target/aux items")

    depth_p = 0
    depth_b = 0
    depth_c = 0
    split_pos: Optional[int] = None
    n = len(cleaned)
    i = 0
    while i < n:
        ch = cleaned[i]
        if ch in "(\u27e8":
            depth_p += 1
        elif ch in ")\u27e9":
            depth_p = max(0, depth_p - 1)
        elif ch == "[":
            depth_b += 1
        elif ch == "]":
            depth_b = max(0, depth_b - 1)
        elif ch == "{":
            depth_c += 1
        elif ch == "}":
            depth_c = max(0, depth_c - 1)
        elif depth_p == 0 and depth_b == 0 and depth_c == 0:
            if cleaned.startswith(":=", i):
                split_pos = i
                break
            if (i == 0 or cleaned[i - 1].isspace()) and cleaned.startswith("where", i):
                end_w = i + 5
                if end_w == n or cleaned[end_w].isspace():
                    split_pos = i
                    break
            if ch == "|" and i > 0 and cleaned[i - 1] in (" ", "\n", "\t"):
                split_pos = i
                break
        i += 1

    if split_pos is None:
        raise ValueError(f"Declaration missing top-level `:=`, `where`, or equation `|`: {decl_source!r}")

    head = cleaned[:split_pos].strip()
    m = _DECL_HEAD_RE.match(head)
    if not m:
        raise ValueError(f"Declaration must start directly with theorem/lemma/def/abbrev: {decl_source!r}")
    decl_name = m.group(2)
    norm = re.sub(r"\s+", " ", head).strip()

    # Collect non-keyword symbols referenced in the signature after decl_name
    after_name = head[m.end() :]
    lean_kw = {
        "theorem", "lemma", "def", "abbrev", "Prop", "Type", "Sort",
        "Nat", "Int", "Bool", "True", "False", "fun", "forall", "let", "if", "then", "else",
    }
    spec_syms = {tok for tok in _IDENT_RE.findall(after_name) if tok not in lean_kw and tok != decl_name}
    return decl_name, norm, spec_syms


def audit_auxspec_round_v2(
    original_target_decl: str,
    post_round_target_decl: str,
    auxiliary_lemmas: Sequence[str],
) -> AuxSpecFreezeResultV2:
    """Hardened AuXSpec freeze gate (closes G77-V1-D4a/b/c)."""
    reasons: List[str] = []
    try:
        orig_name, orig_norm, orig_syms = split_lean_decl_head_v2(original_target_decl)
    except ValueError as exc:
        return AuxSpecFreezeResultV2(
            verdict="REJECTED",
            target_name="<invalid_orig>",
            target_sha256_before="",
            target_sha256_after="",
            aux_lemma_names=(),
            forbidden_tokens=(),
            reason_codes=(f"ORIG_HEADER_ERROR:{exc}",),
        )

    sha_before = hashlib.sha256(orig_norm.encode("utf-8")).hexdigest()
    try:
        post_name, post_norm, _ = split_lean_decl_head_v2(post_round_target_decl)
        sha_after = hashlib.sha256(post_norm.encode("utf-8")).hexdigest()
    except ValueError as exc:
        post_name = "<invalid_post>"
        sha_after = ""
        reasons.append(f"POST_HEADER_ERROR:{exc}")

    if post_name != "<invalid_post>":
        if orig_name != post_name:
            reasons.append(f"TARGET_NAME_MUTATED:{orig_name}->{post_name}")
        if sha_before != sha_after:
            reasons.append("TARGET_SPEC_HASH_DRIFT")

    aux_names: List[str] = []
    seen_aux: Set[str] = set()
    all_forbidden: List[str] = []

    for idx, aux_src in enumerate(auxiliary_lemmas):
        forb = scan_forbidden_tokens_v2(aux_src)
        if forb:
            all_forbidden.extend(forb)
            reasons.append(f"AUX_{idx}_FORBIDDEN_TOKEN:" + ",".join(forb))
        try:
            a_name, _, _ = split_lean_decl_head_v2(aux_src)
            aux_names.append(a_name)
            if a_name == orig_name:
                reasons.append(f"AUX_SHADOWS_TARGET_NAME:{a_name}")
            if a_name in orig_syms:
                reasons.append(f"AUX_SHADOWS_SPEC_SYMBOL:{a_name}")
            if a_name in seen_aux:
                reasons.append(f"DUPLICATE_AUX_NAME:{a_name}")
            seen_aux.add(a_name)
        except ValueError:
            reasons.append(f"AUX_{idx}_MALFORMED_HEADER")

    forb_target = scan_forbidden_tokens_v2(post_round_target_decl)
    if forb_target:
        all_forbidden.extend(forb_target)
        reasons.append("TARGET_FORBIDDEN_TOKEN:" + ",".join(forb_target))

    verdict = "ACCEPTED" if not reasons else "REJECTED"
    return AuxSpecFreezeResultV2(
        verdict=verdict,
        target_name=orig_name,
        target_sha256_before=sha_before,
        target_sha256_after=sha_after,
        aux_lemma_names=tuple(aux_names),
        forbidden_tokens=tuple(sorted(set(all_forbidden))),
        reason_codes=tuple(reasons),
    )


# ============================================================================
# G77-V1-D5 & D6 Closure: Exact Jacobi Eigenspectrum PSD & Non-Negative Vendi/VAS
# ============================================================================

@dataclass(frozen=True)
class VendiAnomalyAuditResultV2:
    n_items: int
    vs1_full: float
    vs2_full: float
    min_eigenvalue: float
    vas2_scores: Tuple[float, ...]
    duplicate_indices: Tuple[int, ...]
    outlier_indices: Tuple[int, ...]


def _validate_real_scalar(val: object, label: str) -> float:
    if type(val) not in (int, float):
        raise TypeError(f"{label} must be exact int or float (got {type(val).__name__})")
    fval = float(val)
    if not math.isfinite(fval):
        raise ValueError(f"{label} must be finite")
    return fval


def jacobi_symmetric_eigenvalues(matrix: Sequence[Sequence[float]], max_sweeps: int = 80) -> List[float]:
    """Deterministic cyclic Jacobi eigenvalue solver for real symmetric N x N matrices."""
    n = len(matrix)
    a = [[float(matrix[i][j]) for j in range(n)] for i in range(n)]
    if n == 1:
        return [a[0][0]]
    for _ in range(max_sweeps):
        off_norm_sq = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                off_norm_sq += a[i][j] * a[i][j]
        if math.sqrt(off_norm_sq) < 1e-13:
            break
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) < 1e-15:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.sqrt(1.0 + tau * tau))) if tau >= 0.0 else (-1.0 / (-tau + math.sqrt(1.0 + tau * tau)))
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                app = a[p][p] - t * apq
                aqq = a[q][q] + t * apq
                a[p][p] = app
                a[q][q] = aqq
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
    return sorted(a[i][i] for i in range(n))


def validate_vendi_psd_kernel_v2(
    kernel: Sequence[Sequence[float]],
    tol: float = 1e-7,
    require_nonnegative: bool = True,
) -> List[float]:
    """Validate unit-diagonal symmetric PSD similarity kernel via exact Jacobi spectrum
    AND enforce non-negative entries (`K[i][j] >= -tol`) so antipodal vectors `(-1)`
    cannot masquerade as clones (`K_ij^2 = 1`) in `VS_2` / `VAS_2` (Fixes G77-V1-D5 & D6).
    """
    n = len(kernel)
    if n == 0:
        raise ValueError("Kernel matrix must be non-empty")
    a: List[List[float]] = []
    for i, row in enumerate(kernel):
        if len(row) != n:
            raise ValueError("Kernel matrix must be square")
        a.append([_validate_real_scalar(val, f"kernel[{i}][{j}]") for j, val in enumerate(row)])

    for i in range(n):
        if abs(a[i][i] - 1.0) > 1e-6:
            raise ValueError(f"Kernel diagonal kernel[{i}][{i}]={a[i][i]} must be 1.0")
        for j in range(i + 1, n):
            if abs(a[i][j] - a[j][i]) > 1e-7:
                raise ValueError(f"Kernel matrix is not symmetric at ({i}, {j})")
            if a[i][j] > 1.0 + 1e-6 or a[i][j] < -1.0 - 1e-6:
                raise ValueError(f"Kernel entry kernel[{i}][{j}]={a[i][j]} out of [-1, 1]")
            if require_nonnegative and a[i][j] < -tol:
                raise ValueError(
                    f"Negative similarity kernel[{i}][{j}]={a[i][j]:.6f} violates non-negative Vendi similarity; use mode='shifted' or 'schur_hadamard'"
                )

    eigs = jacobi_symmetric_eigenvalues(a)
    if eigs[0] < -tol:
        raise ValueError(
            f"Kernel matrix is indefinite: min_eigenvalue={eigs[0]:.8e} < -{tol:.1e}"
        )
    return eigs


def psd_similarity_matrix_v2(
    vectors: Sequence[Sequence[float]],
    mode: str = "schur_hadamard",
) -> List[List[float]]:
    """Construct a guaranteed PSD, non-negative, unit-diagonal similarity matrix:
      - 'shifted': K_ij = 0.5 * (1 + cos_ij) in [0, 1] (PSD rank <= d+1; antipodal -> 0.0!)
      - 'schur_hadamard': K_ij = 0.5 * (0.5*(1+cos_ij) + (0.5*(1+cos_ij))^2) in [0, 1] (Schur-product PSD!)
    """
    if mode not in ("shifted", "schur_hadamard", "nonneg_schur"):
        raise ValueError(f"Unsupported PSD non-negative similarity mode: {mode!r}")
    n = len(vectors)
    if n == 0:
        raise ValueError("vectors must be non-empty")
    clean_vecs: List[List[float]] = []
    norms: List[float] = []
    for idx, v in enumerate(vectors):
        cv = [_validate_real_scalar(x, f"vectors[{idx}]") for x in v]
        nrm = math.sqrt(sum(x * x for x in cv))
        if nrm <= 0.0:
            raise ValueError(f"Zero-norm feature vector at index {idx}")
        clean_vecs.append(cv)
        norms.append(nrm)

    mat = [[0.0] * n for _ in range(n)]
    if mode == "nonneg_schur":
        for idx, cv in enumerate(clean_vecs):
            if any(x < 0.0 for x in cv):
                raise ValueError(f"nonneg_schur requires non-negative vectors (negative entry at {idx})")
    for i in range(n):
        mat[i][i] = 1.0
        for j in range(i + 1, n):
            dot = sum(a * b for a, b in zip(clean_vecs[i], clean_vecs[j]))
            cos_ij = max(-1.0, min(1.0, dot / (norms[i] * norms[j])))
            if mode == "nonneg_schur":
                g = max(0.0, cos_ij)
                val = 0.5 * (g + g * g)
            else:
                sh = 0.5 * (1.0 + cos_ij)
                val = sh if mode == "shifted" else 0.5 * (sh + sh * sh)
            mat[i][j] = val
            mat[j][i] = val
    return mat


def vendi_vs1_vs2_and_loo_vas2_v2(
    kernel: Sequence[Sequence[float]],
    duplicate_threshold: float = 0.05,
    outlier_threshold: float = 0.75,
) -> VendiAnomalyAuditResultV2:
    """Compute exact Shannon Vendi Score VS_1 = exp(-sum p_i log p_i), Order-2 VS_2,
    and O(N^2) Leave-One-Out VAS_2 over a Jacobi-certified non-negative PSD kernel.
    """
    eigs = validate_vendi_psd_kernel_v2(kernel, tol=1e-7, require_nonnegative=True)
    n = len(kernel)
    if n < 2:
        raise ValueError("At least 2 items required for Leave-One-Out VAS_2")

    # Normalized eigenvalues p_i = max(0, lambda_i) / N
    probs = [max(0.0, lam) / float(n) for lam in eigs]
    p_sum = sum(probs)
    entropy = 0.0
    for p in probs:
        pn = p / p_sum if p_sum > 0.0 else 0.0
        if pn > 1e-15:
            entropy -= pn * math.log(pn)
    vs1_all = math.exp(entropy)

    row_sq_sums = [sum(val * val for val in kernel[i]) for i in range(n)]
    total_frob_sq = sum(row_sq_sums)
    vs2_all = (n * n) / total_frob_sq

    vas2_list: List[float] = []
    dup_indices: List[int] = []
    out_indices: List[int] = []
    for i in range(n):
        s_minus_i = total_frob_sq - 2.0 * row_sq_sums[i] + 1.0
        vs2_minus_i = ((n - 1) * (n - 1)) / s_minus_i
        vas2_i = vs2_all - vs2_minus_i
        vas2_list.append(vas2_i)
        if vas2_i <= duplicate_threshold:
            dup_indices.append(i)
        if vas2_i >= outlier_threshold:
            out_indices.append(i)

    return VendiAnomalyAuditResultV2(
        n_items=n,
        vs1_full=vs1_all,
        vs2_full=vs2_all,
        min_eigenvalue=eigs[0],
        vas2_scores=tuple(vas2_list),
        duplicate_indices=tuple(dup_indices),
        outlier_indices=tuple(out_indices),
    )


# ============================================================================
# G77-V1-D1 Closure: Zero-Call, Zero-Dunder Immortal-Singleton 6-Ring Gate
# ============================================================================

def evaluate_g77_v2_six_ring_gate(
    s1_semanteq: int,
    s2_auxspec: int,
    s3_entailment: int,
    s4_vas2_psd: int,
    s5_lexer_ast: int,
    s6_lean_trust0: int,
) -> int:
    """Zero-call (`co_names == ()`) AND zero-dunder CPython immortal-singleton 6-ring
    supermodular certification gate matching `ProofGateG77V2HardenedSemantEqVendiSoundness.lean`.

    Uses ONLY `is` pointer identity against the 101 CPython immortal `int` singletons `0..100`
    before any arithmetic or `<` comparison executes:
      - `bool` (`True`/`False`)          -> -35000 bps
      - non-int / `SubclassedInt` / `Dunder` / OOD (<0 or >100) -> -31000 bps
      - sub-60 floor violation (0..59)   -> -25000 bps (cliff = 29800 bps at 60^6 = 4800 bps)
      - Anchors: 60^6 -> 4800 bps, 80^6 -> 39600 bps, 100^6 -> 84000 bps
      - Live witness (96, 95, 98, 94, 97, 99) -> 75524 bps
    """
    if (
        s1_semanteq is True
        or s1_semanteq is False
        or s2_auxspec is True
        or s2_auxspec is False
        or s3_entailment is True
        or s3_entailment is False
        or s4_vas2_psd is True
        or s4_vas2_psd is False
        or s5_lexer_ast is True
        or s5_lexer_ast is False
        or s6_lean_trust0 is True
        or s6_lean_trust0 is False
    ):
        return -35000

    singletons = (
        0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
        20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39,
        40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59,
        60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79,
        80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99,
        100,
    )
    v1 = -1
    v2 = -1
    v3 = -1
    v4 = -1
    v5 = -1
    v6 = -1
    for k in singletons:
        if s1_semanteq is k:
            v1 = k
        if s2_auxspec is k:
            v2 = k
        if s3_entailment is k:
            v3 = k
        if s4_vas2_psd is k:
            v4 = k
        if s5_lexer_ast is k:
            v5 = k
        if s6_lean_trust0 is k:
            v6 = k

    if v1 < 0 or v2 < 0 or v3 < 0 or v4 < 0 or v5 < 0 or v6 < 0:
        return -31000
    if v1 < 60 or v2 < 60 or v3 < 60 or v4 < 60 or v5 < 60 or v6 < 60:
        return -25000

    d1 = v1 - 60
    d2 = v2 - 60
    d3 = v3 - 60
    d4 = v4 - 60
    d5 = v5 - 60
    d6 = v6 - 60

    linear_term = 80 * ((v1 - 50) + (v2 - 50) + (v3 - 50) + (v4 - 50) + (v5 - 50) + (v6 - 50))
    cyclic_cross = 2 * (d1 * d2 + d2 * d3 + d3 * d4 + d4 * d5 + d5 * d6 + d6 * d1)
    if v1 >= 80 and v2 >= 80 and v3 >= 80 and v4 >= 80 and v5 >= 80 and v6 >= 80:
        lock_bonus = 20400 + 170 * ((v1 - 80) + (v2 - 80) + (v3 - 80) + (v4 - 80) + (v5 - 80) + (v6 - 80))
    else:
        lock_bonus = 0
    return linear_term + cyclic_cross + lock_bonus


# ============================================================================
# Part A: IS-GUNDEM-08 Live OpenAlex 5-Pair Ledger & KONU-4 AST Operators
# ============================================================================

@dataclass(frozen=True)
class OpenAlexTransferPair:
    pair_id: str
    method_name: str
    global_count: int
    field_a_name: str
    field_a_id: str
    field_a_total: int
    count_a: int
    canonical_a_work: str
    canonical_a_doi: str
    field_b_name: str
    field_b_id: str
    field_b_total: int
    count_b: int
    bridge_b_work: str
    bridge_b_doi: str
    openalex_group_url: str

    @property
    def raw_ratio(self) -> Fraction:
        return Fraction(self.count_a, self.count_b)

    @property
    def laplace_ratio(self) -> Fraction:
        return Fraction(self.count_a + 1, self.count_b + 1)

    @property
    def field_normalized_lq_ratio(self) -> Fraction:
        # (count_a / field_a_total) / (count_b / field_b_total)
        return Fraction(self.count_a * self.field_b_total, self.count_b * self.field_a_total)

    @property
    def info_gain_bits(self) -> float:
        return math.log2(float(self.laplace_ratio))


LIVE_OPENALEX_5PAIRS_20261130: Tuple[OpenAlexTransferPair, ...] = (
    OpenAlexTransferPair(
        pair_id="MT-K4-BCGTB-1",
        method_name="Brzozowski derivative",
        global_count=505,
        field_a_name="Computer Science",
        field_a_id="https://openalex.org/fields/17",
        field_a_total=12123239,
        count_a=489,
        canonical_a_work="https://openalex.org/W2081938726",
        canonical_a_doi="https://doi.org/10.1016/0167-6423(92)90005-v",
        field_b_name="Arts and Humanities (Music Technology)",
        field_b_id="https://openalex.org/fields/12",
        field_b_total=30790779,
        count_b=2,
        bridge_b_work="https://openalex.org/W2028862920",
        bridge_b_doi="https://doi.org/10.1145/2643135.2643158",
        openalex_group_url="https://api.openalex.org/works?search=%22Brzozowski%20derivative%22&group_by=primary_topic.field.id",
    ),
    OpenAlexTransferPair(
        pair_id="MT-K4-BCGTB-2",
        method_name="Craig interpolation",
        global_count=1589,
        field_a_name="Computer Science",
        field_a_id="https://openalex.org/fields/17",
        field_a_total=12123239,
        count_a=1424,
        canonical_a_work="https://openalex.org/W2010883554",
        canonical_a_doi="https://doi.org/10.1145/147508.147524",
        field_b_name="Decision Sciences (Game Theory & OR)",
        field_b_id="https://openalex.org/fields/18",
        field_b_total=2126628,
        count_b=2,
        bridge_b_work="https://openalex.org/W2950068638",
        bridge_b_doi="https://doi.org/10.1109/tit.2020.3033305",
        openalex_group_url="https://api.openalex.org/works?search=%22Craig%20interpolation%22&group_by=primary_topic.field.id",
    ),
    OpenAlexTransferPair(
        pair_id="MT-K4-BCGTB-3",
        method_name="Tutte polynomial",
        global_count=3710,
        field_a_name="Mathematics",
        field_a_id="https://openalex.org/fields/26",
        field_a_total=4152367,
        count_a=2389,
        canonical_a_work="https://openalex.org/W2004308928",
        canonical_a_doi="https://doi.org/10.1007/978-1-4612-0619-4",
        field_b_name="Neuroscience (Brain Connectomics)",
        field_b_id="https://openalex.org/fields/28",
        field_b_total=3507135,
        count_b=1,
        bridge_b_work="https://openalex.org/W2194756638",
        bridge_b_doi="https://doi.org/10.1117/12.2189788",
        openalex_group_url="https://api.openalex.org/works?search=%22Tutte%20polynomial%22&group_by=primary_topic.field.id",
    ),
    OpenAlexTransferPair(
        pair_id="MT-K4-BCGTB-4",
        method_name="Groebner basis",
        global_count=7622,
        field_a_name="Computer Science",
        field_a_id="https://openalex.org/fields/17",
        field_a_total=12123239,
        count_a=4253,
        canonical_a_work="https://openalex.org/W1583295953",
        canonical_a_doi="https://doi.org/10.1017/cbo9781139172752",
        field_b_name="Neuroscience (Circadian & Neural Dynamics)",
        field_b_id="https://openalex.org/fields/28",
        field_b_total=3507135,
        count_b=3,
        bridge_b_work="https://openalex.org/W3108667608",
        bridge_b_doi="https://doi.org/10.82444/warw.33816472",
        openalex_group_url="https://api.openalex.org/works?search=%22Groebner%20basis%22&group_by=primary_topic.field.id",
    ),
    OpenAlexTransferPair(
        pair_id="MT-K4-BCGTB-5",
        method_name="bisimulation",
        global_count=18220,
        field_a_name="Computer Science",
        field_a_id="https://openalex.org/fields/17",
        field_a_total=12123239,
        count_a=16610,
        canonical_a_work="https://openalex.org/W2128932399",
        canonical_a_doi="https://doi.org/10.1016/0890-5401(92)90008-4",
        field_b_name="Economics, Econometrics and Finance",
        field_b_id="https://openalex.org/fields/20",
        field_b_total=7365854,
        count_b=8,
        bridge_b_work="https://openalex.org/W2584725492",
        bridge_b_doi="https://doi.org/10.48550/arxiv.1612.08048",
        openalex_group_url="https://api.openalex.org/works?search=%22bisimulation%22&group_by=primary_topic.field.id",
    ),
)


# ----------------------------------------------------------------------------
# Operator 1: Brzozowski Derivative Symbolic Regex -> Zero-Backtrack AST
# (Builds on BLG-DCA85F47 ReDoS-free freight waybill & score pattern parsing)
# ----------------------------------------------------------------------------

@dataclass(frozen=True)
class RegexTerm:
    kind: str  # "EMPTY", "EPS", "CHAR", "ALT", "SEQ", "STAR"
    ch: str = ""
    children: Tuple["RegexTerm", ...] = ()


RE_EMPTY = RegexTerm("EMPTY")
RE_EPS = RegexTerm("EPS")


def re_char(c: str) -> RegexTerm:
    return RegexTerm("CHAR", ch=c)


def re_alt(*items: RegexTerm) -> RegexTerm:
    flat: List[RegexTerm] = []
    for it in items:
        if it.kind == "EMPTY":
            continue
        if it.kind == "ALT":
            flat.extend(it.children)
        else:
            flat.append(it)
    # ACI canonicalization: sort & deduplicate (Brzozowski finiteness theorem!)
    uniq = sorted(set(flat), key=repr)
    if not uniq:
        return RE_EMPTY
    if len(uniq) == 1:
        return uniq[0]
    return RegexTerm("ALT", children=tuple(uniq))


def re_seq(*items: RegexTerm) -> RegexTerm:
    flat: List[RegexTerm] = []
    for it in items:
        if it.kind == "EMPTY":
            return RE_EMPTY
        if it.kind == "EPS":
            continue
        if it.kind == "SEQ":
            flat.extend(it.children)
        else:
            flat.append(it)
    if not flat:
        return RE_EPS
    if len(flat) == 1:
        return flat[0]
    return RegexTerm("SEQ", children=tuple(flat))


def re_star(inner: RegexTerm) -> RegexTerm:
    if inner.kind in ("EMPTY", "EPS"):
        return RE_EPS
    if inner.kind == "STAR":
        return inner
    return RegexTerm("STAR", children=(inner,))


def brzozowski_nullable(r: RegexTerm) -> bool:
    if r.kind == "EMPTY" or r.kind == "CHAR":
        return False
    if r.kind in ("EPS", "STAR"):
        return True
    if r.kind == "ALT":
        return any(brzozowski_nullable(c) for c in r.children)
    if r.kind == "SEQ":
        return all(brzozowski_nullable(c) for c in r.children)
    raise ValueError(f"Unknown RegexTerm kind: {r.kind}")


def brzozowski_deriv(r: RegexTerm, sym: str) -> RegexTerm:
    if r.kind in ("EMPTY", "EPS"):
        return RE_EMPTY
    if r.kind == "CHAR":
        return RE_EPS if r.ch == sym else RE_EMPTY
    if r.kind == "ALT":
        return re_alt(*(brzozowski_deriv(c, sym) for c in r.children))
    if r.kind == "STAR":
        return re_seq(brzozowski_deriv(r.children[0], sym), r)
    if r.kind == "SEQ":
        head = r.children[0]
        tail = re_seq(*r.children[1:])
        d_head = re_seq(brzozowski_deriv(head, sym), tail)
        if brzozowski_nullable(head):
            return re_alt(d_head, brzozowski_deriv(tail, sym))
        return d_head
    raise ValueError(f"Unknown RegexTerm kind: {r.kind}")


def compile_brzozowski_dfa_ast(
    pattern: RegexTerm,
    alphabet: Sequence[str],
    fn_name: str = "match_waybill_dfa",
) -> str:
    """Compile an ACI-canonicalized Brzozowski derivative DFA into a zero-backtracking
    Python AST function (`O(len(text))` worst-case time, immune to `(a+)+b` ReDoS!).
    """
    states: Dict[RegexTerm, int] = {pattern: 0}
    queue: List[RegexTerm] = [pattern]
    trans: Dict[Tuple[int, str], int] = {}
    accepting: Set[int] = set()

    while queue:
        cur = queue.pop(0)
        sid = states[cur]
        if brzozowski_nullable(cur):
            accepting.add(sid)
        for sym in alphabet:
            nxt = brzozowski_deriv(cur, sym)
            if nxt not in states:
                states[nxt] = len(states)
                queue.append(nxt)
            trans[(sid, sym)] = states[nxt]

    lines = [
        f"def {fn_name}(token_seq: str) -> bool:",
        "    state = 0",
        "    for ch in token_seq:",
        "        match (state, ch):",
    ]
    for (sid, sym), dst in sorted(trans.items()):
        lines.append(f"            case ({sid}, {sym!r}):")
        lines.append(f"                state = {dst}")
    lines.append("            case _:")
    lines.append("                return False")
    acc_expr = " or ".join(f"(state == {a})" for a in sorted(accepting)) if accepting else "False"
    lines.append(f"    return {acc_expr}")
    src = "\n".join(lines)
    ast.parse(src)
    return src


# ----------------------------------------------------------------------------
# Operator 2: Craig Interpolation over Difference/Tariff Bounds -> Guard AST
# (Builds on BLG-BF595DAC Alpess B >= r*D no-arbitrage & AuXSpec postconditions)
# ----------------------------------------------------------------------------

def synthesize_craig_tariff_interpolant_ast(
    private_floor_per_km_cents: int,
    private_overhead_cents: int,
    safety_margin_Floor_per_km_cents: int,
    fn_name: str = "verify_craig_tariff_interpolant",
) -> Tuple[str, int]:
    """Given producer constraint A(c_priv, D, B):
         c_priv >= private_floor_per_km_cents  AND  B >= c_priv * D + private_overhead_cents
    and consumer/Veron safety requirement B_goal(D, B, z):
         z <= B - safety_margin_Floor_per_km_cents * D  implies  z >= 0  (for D >= 0),
    when `private_floor_per_km_cents >= safety_margin_Floor_per_km_cents` and `private_overhead_cents >= 0`,
    compute the tightest shared-vocabulary Craig interpolant I(D, B) over `{D, B}`:
         I(D, B) := (D >= 0) and (B >= interpolant_rate_cents * D)
    eliminating private `c_priv` and `z` while proving `A => I` and `I => B_goal`.
    """
    if private_floor_per_km_cents < safety_margin_Floor_per_km_cents or private_overhead_cents < 0:
        raise ValueError("A and not B_goal is satisfiable; no valid Craig interpolant exists")
    interp_rate = private_floor_per_km_cents
    lines = [
        f"def {fn_name}(distance_km: int, bid_cents: int, veron_quorum_k: int) -> bool:",
        "    if isinstance(distance_km, bool) or isinstance(bid_cents, bool) or isinstance(veron_quorum_k, bool):",
        "        return False",
        "    if distance_km < 0 or veron_quorum_k < 3:",
        "        return False",
        f"    interpolant_floor = {interp_rate} * distance_km",
        "    return bid_cents >= interpolant_floor",
    ]
    src = "\n".join(lines)
    ast.parse(src)
    return src, interp_rate


# ----------------------------------------------------------------------------
# Operator 3: Tutte Polynomial Deletion-Contraction -> Reliability AST Pruner
# (Builds on BLG-81F11F44 call-DAG bridge/redundancy detection)
# ----------------------------------------------------------------------------

def tutte_polynomial_eval(
    num_vertices: int,
    edges: Sequence[Tuple[int, int]],
    x_val: Fraction,
    y_val: Fraction,
) -> Fraction:
    """Exact deletion-contraction evaluation of the Tutte polynomial T_G(x, y)
    for multigraph G = (V, E) with `0 <= u, v < num_vertices`.
    """
    norm_edges = [tuple(sorted((u, v))) for u, v in edges]

    def _is_bridge(edge_list: List[Tuple[int, int]], idx: int) -> bool:
        u0, v0 = edge_list[idx]
        if u0 == v0:
            return False
        adj: Dict[int, List[int]] = {}
        for j, (a, b) in enumerate(edge_list):
            if j == idx or a == b:
                continue
            adj.setdefault(a, []).append(b)
            adj.setdefault(b, []).append(a)
        seen = {u0}
        stack = [u0]
        while stack:
            cur = stack.pop()
            if cur == v0:
                return False
            for nb in adj.get(cur, ()):
                if nb not in seen:
                    seen.add(nb)
                    stack.append(nb)
        return True

    memo: Dict[Tuple[Tuple[int, int], ...], Fraction] = {}

    def _rec(elist: List[Tuple[int, int]]) -> Fraction:
        if not elist:
            return Fraction(1, 1)
        key = tuple(sorted(elist))
        if key in memo:
            return memo[key]
        u, v = key[0]
        rest = list(key[1:])
        if u == v:
            res = y_val * _rec(rest)
        elif _is_bridge(list(key), 0):
            contracted = [
                tuple(sorted((u if a == v else a, u if b == v else b)))
                for a, b in rest
            ]
            res = x_val * _rec(contracted)
        else:
            contracted = [
                tuple(sorted((u if a == v else a, u if b == v else b)))
                for a, b in rest
            ]
            res = _rec(rest) + _rec(contracted)
        memo[key] = res
        return res

    return _rec(norm_edges)


def tutte_bivariate_coeffs(
    num_vertices: int,
    edges: Sequence[Tuple[int, int]],
) -> Dict[Tuple[int, int], int]:
    """Compute exact symbolic bivariate Tutte polynomial T_G(x, y) = sum c_{i,j} x^i y^j
    in Z[x, y] via deletion-contraction with bridge/loop detection.
    """
    norm_edges = [tuple(sorted((u, v))) for u, v in edges]

    def _is_bridge(edge_list: List[Tuple[int, int]], idx: int) -> bool:
        u0, v0 = edge_list[idx]
        if u0 == v0:
            return False
        adj: Dict[int, List[int]] = {}
        for j, (a, b) in enumerate(edge_list):
            if j == idx or a == b:
                continue
            adj.setdefault(a, []).append(b)
            adj.setdefault(b, []).append(a)
        seen = {u0}
        stack = [u0]
        while stack:
            cur = stack.pop()
            if cur == v0:
                return False
            for nb in adj.get(cur, ()):
                if nb not in seen:
                    seen.add(nb)
                    stack.append(nb)
        return True

    memo: Dict[Tuple[Tuple[int, int], ...], Dict[Tuple[int, int], int]] = {}

    def _rec(elist: List[Tuple[int, int]]) -> Dict[Tuple[int, int], int]:
        if not elist:
            return {(0, 0): 1}
        key = tuple(sorted(elist))
        if key in memo:
            return memo[key]
        u, v = key[0]
        rest = list(key[1:])
        if u == v:
            sub = _rec(rest)
            res = {(i, j + 1): c for (i, j), c in sub.items()}
        elif _is_bridge(list(key), 0):
            contracted = [tuple(sorted((u if a == v else a, u if b == v else b))) for a, b in rest]
            sub = _rec(contracted)
            res = {(i + 1, j): c for (i, j), c in sub.items()}
        else:
            contracted = [tuple(sorted((u if a == v else a, u if b == v else b))) for a, b in rest]
            d_sub = _rec(rest)
            c_sub = _rec(contracted)
            res = dict(d_sub)
            for k_ij, c in c_sub.items():
                res[k_ij] = res.get(k_ij, 0) + c
            res = {k_ij: c for k_ij, c in res.items() if c != 0}
        memo[key] = res
        return res

    return _rec(norm_edges)


def synthesize_tutte_reliability_ast(
    num_vertices: int,
    edges: Sequence[Tuple[int, int]],
    fn_name: str = "eval_tutte_bivariate",
) -> Tuple[str, int, int]:
    """Synthesize a generator-comprehension bivariate polynomial AST for T_G(x, y),
    returning `(ast_source, T_G(1,1)_spanning_trees, T_G(2,0)_acyclic_orientations)`.
    """
    coeffs = tutte_bivariate_coeffs(num_vertices, edges)
    term_tuples = sorted((i, j, c) for (i, j), c in coeffs.items())
    t_11 = sum(c for _, _, c in term_tuples)
    t_20 = sum(c * (2 ** i) * (0 ** j) for i, j, c in term_tuples)
    lines = [
        f"def {fn_name}(x_val: int, y_val: int) -> int:",
        f"    monomials = {term_tuples!r}",
        "    return sum(c * (x_val ** i) * (y_val ** j) for i, j, c in monomials)",
    ]
    src = "\n".join(lines)
    ast.parse(src)
    return src, t_11, t_20


# ----------------------------------------------------------------------------
# Operator 4: Exact Rational Groebner Normal-Form AST Canonicalizer
# ----------------------------------------------------------------------------

PolyDict = Dict[Tuple[int, ...], Fraction]


def _poly_clean(p: PolyDict) -> PolyDict:
    return {m: c for m, c in p.items() if c != 0}


def _poly_lead(p: PolyDict) -> Tuple[Tuple[int, ...], Fraction]:
    lm = max(p.keys())
    return lm, p[lm]


def _monom_divides(a: Tuple[int, ...], b: Tuple[int, ...]) -> bool:
    return all(x <= y for x, y in zip(a, b))


def _monom_sub(b: Tuple[int, ...], a: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(y - x for x, y in zip(a, b))


def _monom_add(a: Tuple[int, ...], b: Tuple[int, ...]) -> Tuple[int, ...]:
    return tuple(x + y for x, y in zip(a, b))


def groebner_reduce_poly(poly: PolyDict, basis: Sequence[PolyDict]) -> PolyDict:
    """Exact rational lex-order multivariate division remainder modulo `basis`."""
    p = dict(_poly_clean(poly))
    rem: PolyDict = {}
    clean_basis = [_poly_clean(g) for g in basis if _poly_clean(g)]
    while p:
        lm_p, lc_p = _poly_lead(p)
        divided = False
        for g in clean_basis:
            lm_g, lc_g = _poly_lead(g)
            if _monom_divides(lm_g, lm_p):
                mult_m = _monom_sub(lm_p, lm_g)
                mult_c = lc_p / lc_g
                for m_g, c_g in g.items():
                    tgt = _monom_add(mult_m, m_g)
                    p[tgt] = p.get(tgt, Fraction(0)) - mult_c * c_g
                p = _poly_clean(p)
                divided = True
                break
        if not divided:
            rem[lm_p] = rem.get(lm_p, Fraction(0)) + lc_p
            del p[lm_p]
            p = _poly_clean(p)
    return _poly_clean(rem)


def synthesize_groebner_normal_form_ast(
    poly: PolyDict,
    basis: Sequence[PolyDict],
    var_names: Sequence[str],
    fn_name: str = "eval_groebner_reduced_poly",
) -> str:
    """Reduce `poly` modulo `basis` (e.g., boolean ideal `x_i^2 - x_i = 0` or rhythm
    periodicity ideal) and emit a canonical minimal Horner/monomial Python AST!
    """
    nf = groebner_reduce_poly(poly, basis)
    args_sig = ", ".join(f"{v}: int" for v in var_names)
    if not nf:
        src = f"def {fn_name}({args_sig}) -> int:\n    return 0"
        ast.parse(src)
        return src

    terms: List[str] = []
    for monom in sorted(nf.keys(), reverse=True):
        coeff = nf[monom]
        if coeff.denominator != 1:
            raise ValueError("Integer AST emission expects integral reduced coefficients")
        c_int = int(coeff.numerator)
        factors: List[str] = []
        for v_name, exp in zip(var_names, monom):
            if exp == 1:
                factors.append(v_name)
            elif exp > 1:
                factors.append(f"({v_name} ** {exp})")
        if not factors:
            terms.append(str(c_int))
        elif c_int == 1:
            terms.append(" * ".join(factors))
        elif c_int == -1:
            terms.append("-(" + " * ".join(factors) + ")")
        else:
            terms.append(f"{c_int} * " + " * ".join(factors))

    expr = " + ".join(terms)
    src = f"def {fn_name}({args_sig}) -> int:\n    acc = {expr}\n    return acc"
    ast.parse(src)
    return src


# ----------------------------------------------------------------------------
# Operator 5: Paige-Tarjan Partition Refinement Bisimulation Quotient AST
# (Builds on BLG-DC5842AF state/tuple parity & SemantEq behavioral equivalence)
# ----------------------------------------------------------------------------

def compute_bisimulation_quotient(
    states: Sequence[int],
    alphabet: Sequence[str],
    transitions: Mapping[Tuple[int, str], int],
    observation_labels: Mapping[int, str],
) -> Tuple[Dict[int, int], int]:
    """Compute exact coarsest strong bisimulation equivalence classes via deterministic
    partition refinement over `(states, alphabet, transitions, observation_labels)`.
    """
    label_map: Dict[str, int] = {}
    block_of: Dict[int, int] = {}
    for s in sorted(states):
        lbl = observation_labels[s]
        if lbl not in label_map:
            label_map[lbl] = len(label_map)
        block_of[s] = label_map[lbl]

    changed = True
    while changed:
        changed = False
        sig_to_new: Dict[Tuple[object, ...], int] = {}
        new_block_of: Dict[int, int] = {}
        for s in sorted(states):
            sig = (block_of[s],) + tuple(
                block_of.get(transitions[(s, a)], -1) if (s, a) in transitions else -1
                for a in alphabet
            )
            if sig not in sig_to_new:
                sig_to_new[sig] = len(sig_to_new)
            new_block_of[s] = sig_to_new[sig]
        if len(sig_to_new) != len(set(block_of.values())):
            changed = True
        block_of = new_block_of

    return block_of, len(set(block_of.values()))


def synthesize_bisimulation_quotient_ast(
    states: Sequence[int],
    alphabet: Sequence[str],
    transitions: Mapping[Tuple[int, str], int],
    observation_labels: Mapping[int, str],
    init_state: int,
    fn_name: str = "run_quotient_protocol_machine",
) -> Tuple[str, int]:
    """Minimize an inflated protocol/auction state machine via bisimulation quotienting
    and emit a minimal canonical state-dispatch AST!
    """
    block_of, n_blocks = compute_bisimulation_quotient(
        states, alphabet, transitions, observation_labels
    )
    rep_obs: Dict[int, str] = {}
    q_trans: Dict[Tuple[int, str], int] = {}
    for s in sorted(states):
        b = block_of[s]
        rep_obs[b] = observation_labels[s]
        for a in alphabet:
            if (s, a) in transitions:
                q_trans[(b, a)] = block_of[transitions[(s, a)]]

    q_init = block_of[init_state]
    lines = [
        f"def {fn_name}(events: list[str]) -> str:",
        f"    q_state = {q_init}",
        f"    obs = {rep_obs!r}",
        "    for ev in events:",
    ]
    first = True
    for (b, a), dst in sorted(q_trans.items()):
        kw = "if" if first else "elif"
        first = False
        lines.append(f"        {kw} q_state == {b} and ev == {a!r}:")
        lines.append(f"            q_state = {dst}")
    if first:
        lines.append("        pass")
    else:
        lines.append("        else:")
        lines.append("            return 'INVALID_TRANSITION'")
    lines.append("    return obs[q_state]")
    src = "\n".join(lines)
    ast.parse(src)
    return src, n_blocks


# ============================================================================
# WL-(1,2) AST Structural Feature Extractor & Portfolio Vendi Benchmark
# ============================================================================

_ENVELOPE_SKIP_TYPES = (
    ast.expr_context,
    ast.arguments,
    ast.arg,
    ast.operator,
    ast.unaryop,
    ast.boolop,
    ast.cmpop,
)


def wl12_ast_feature_counts(py_source: str) -> Counter[str]:
    """Extract envelope-pruned, alpha-invariant Weisfeiler-Lehman (WL-1 + WL-2) AST
    subtree features over executable function/module bodies (stripping `Module`,
    `FunctionDef` header, `arguments`, and `Load`/`Store` context boilerplate).
    """
    tree = ast.parse(py_source)
    body_roots: List[ast.AST] = []
    for top in tree.body:
        if isinstance(top, (ast.FunctionDef, ast.AsyncFunctionDef)):
            body_roots.extend(top.body)
        else:
            body_roots.append(top)
    if not body_roots:
        body_roots = list(tree.body)

    counts: Counter[str] = Counter()

    def _visit(node: ast.AST, depth: int) -> Optional[str]:
        if isinstance(node, _ENVELOPE_SKIP_TYPES):
            return None
        tname = type(node).__name__
        if isinstance(node, ast.BinOp):
            tname = f"BinOp:{type(node.op).__name__}"
        elif isinstance(node, ast.Compare):
            ops = ",".join(type(o).__name__ for o in node.ops)
            tname = f"Compare:{ops}"
        elif isinstance(node, ast.UnaryOp):
            tname = f"UnaryOp:{type(node.op).__name__}"
        elif isinstance(node, ast.BoolOp):
            tname = f"BoolOp:{type(node.op).__name__}"
        elif isinstance(node, ast.AugAssign):
            tname = f"AugAssign:{type(node.op).__name__}"

        child_hashes: List[str] = []
        for ch in ast.iter_child_nodes(node):
            h = _visit(ch, depth + 1)
            if h is not None:
                child_hashes.append(h)

        sig_str = tname + "(" + ",".join(child_hashes) + ")"
        wl2 = "WL2:" + hashlib.sha256(sig_str.encode("utf-8")).hexdigest()[:12]
        if not isinstance(node, (ast.Name, ast.Constant)):
            wl1 = f"{tname}@d{min(depth, 6)}[{len(child_hashes)}]"
            counts[wl1] += 1
            counts[wl2] += 1
        return wl2

    for rt in body_roots:
        _visit(rt, 0)
    return counts


def compute_ast_portfolio_vendi(sources: Sequence[str]) -> VendiAnomalyAuditResultV2:
    feats = [wl12_ast_feature_counts(src) for src in sources]
    vocab = sorted({k for c in feats for k in c.keys()})
    vecs = [[float(c.get(k, 0)) for k in vocab] for c in feats]
    kernel = psd_similarity_matrix_v2(vecs, mode="nonneg_schur")
    return vendi_vs1_vs2_and_loo_vas2_v2(kernel)


def build_six_diverse_konu4_ast_portfolio() -> Tuple[Tuple[str, ...], VendiAnomalyAuditResultV2]:
    """Synthesize a 6-operator KONU-4 AST portfolio (5 OpenAlex method-transfer AST
    synthesizers + 1 Hardened G77 pure-AST 6-ring gate) and compute its certified
    WL-(1,2) Schur-Hadamard Vendi diversity (`VS_1`, `VS_2`, `VAS_2`).
    """
    # 1. Brzozowski DFA AST for freight waybill code `(A|B)*C`
    pat = re_seq(re_star(re_alt(re_char("A"), re_char("B"))), re_char("C"))
    src1 = compile_brzozowski_dfa_ast(pat, ("A", "B", "C"))

    # 2. Craig interpolant tariff contract AST (`B >= 85 * D` and `k >= 3`)
    src2, _ = synthesize_craig_tariff_interpolant_ast(85, 120, 80)

    # 3. Tutte deletion-contraction reliability AST on Wheatstone diamond graph (4v, 5e)
    src3, _, _ = synthesize_tutte_reliability_ast(4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)])

    # 4. Groebner normal-form AST reducing `x^3 + 2*x^2*y - x*y^2` mod Boolean ideal `(x^2-x, y^2-y)`
    poly = {(3, 0): Fraction(1), (2, 1): Fraction(2), (1, 2): Fraction(-1), (0, 0): Fraction(5)}
    basis = [{(2, 0): Fraction(1), (1, 0): Fraction(-1)}, {(0, 2): Fraction(1), (0, 1): Fraction(-1)}]
    src4 = synthesize_groebner_normal_form_ast(poly, basis, ("x", "y"))

    # 5. Paige-Tarjan bisimulation quotient AST collapsing a 6-state redundant auction machine to 3 states
    states = (0, 1, 2, 3, 4, 5)
    trans = {
        (0, "bid"): 1, (0, "cancel"): 4,
        (1, "bid"): 2, (1, "cancel"): 4,
        (2, "bid"): 1, (2, "cancel"): 5,
        (3, "bid"): 2, (3, "cancel"): 5,
        (4, "bid"): 4, (4, "cancel"): 4,
        (5, "bid"): 5, (5, "cancel"): 5,
    }
    obs = {0: "OPEN", 3: "OPEN", 1: "ACTIVE", 2: "ACTIVE", 4: "CLOSED", 5: "CLOSED"}
    src5, _ = synthesize_bisimulation_quotient_ast(states, ("bid", "cancel"), trans, obs, 0)

    # 6. Pure-AST 6-ring supermodular gate skeleton
    src6 = (
        "def cert_gate_bps(a: int, b: int, c: int) -> int:\n"
        "    try:\n"
        "        while b != 0:\n"
        "            a, b = b, a % b\n"
        "    except ZeroDivisionError:\n"
        "        return -1\n"
        "    return (a << 2) ^ c"
    )

    portfolio = (src1, src2, src3, src4, src5, src6)
    audit = compute_ast_portfolio_vendi(portfolio)
    return portfolio, audit
