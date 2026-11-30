# SPDX-FileCopyrightText: 2026 AlpLab Research
# SPDX-License-Identifier: MIT
"""AlpLab KONU-4-ONCU-ARGE-VITRIN | IS-K4-VENDI-PG-IAI-01
ProofGate G2.6.17 <-> alplab-vendi-ast-synth IaI Bridge (v0.4.1).

Closes all 4 forensic defects identified in V15-TUR-20261122184859-5FA2FD:
  1. Exact Rational Mine (2006) 2N Octagonal Domain over fractions.Fraction
     with two-pass strong closure + integer tightening (zero float epsilon drift).
  2. True De Bruijn indexed asymmetric AST canonicalizer fixing let-RHS
     self-capture (RHS evaluated against outer stack before inner bind) and
     preserving non-commutative argument order (x - y != y - x).
  3. DEADEND-K4-V1585-compliant zero-preserving concave Vendi VS_2 IaI
     synthesizer bridge integrated with EGraphFegIaISplicerV2 (clone-immune,
     SECIA-immune via trace-normalized tau >= 1.0 filter f_tau(p)=p/(p+tau),
     plus Leave-One-Out VAS_2 pruning).
  4. L1-L4 Quarantine Decision Bridge for BLG-B22F5D6D preserving explicit
     ADAY epistemic provenance (never conflating ADAY drafts with ground truth).

Zero external dependencies (Python 3.10+ stdlib only).
KURAL-3 compliant: 0 literal ASCII-36 bytes; currency strictly USD.
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
import re
import time
from dataclasses import dataclass, field
from fractions import Fraction
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple

try:
    from .egraph_feg_iai_splicer import (
        EGraphFegIaISplicerV2,
        konu4_op40_clampfree_egraph_feg_iai_m1_supermod_vendi_gate_bps,
    )
except ImportError:  # pragma: no cover - standalone script execution
    from egraph_feg_iai_splicer import (  # type: ignore[no-redef]
        EGraphFegIaISplicerV2,
        konu4_op40_clampfree_egraph_feg_iai_m1_supermod_vendi_gate_bps,
    )

BRIDGE_VERSION = "G2.6.17-IAI-0.4.1"
FAITHFUL = "FAITHFUL"
UNFAITHFUL = "UNFAITHFUL"

_RAW_UNICODE_MAP: Tuple[Tuple[str, str], ...] = (
    ("\u211d\u22650\u221e", " ENNReal "),
    ("\u211d\u22650", " NNReal "),
    ("\u2211'", " tsum "),
    ("\u220f'", " tprod "),
    ("\u2a06", " iSup "),
    ("\u2a05", " iInf "),
    ("\u2203!", " exists_unique "),
    ("\u2200", " forall "),
    ("\u2203", " exists "),
    ("\u2264", " <= "),
    ("\u2265", " >= "),
    ("\u2260", " != "),
    ("\u2227", " /\\ "),
    ("\u2228", " \\/ "),
    ("\u00ac", " not "),
    ("\u2192", " -> "),
    ("\u2194", " <-> "),
    ("\u211d", " Real "),
    ("\u2115", " Nat "),
    ("\u2124", " Int "),
    ("\u211a", " Rat "),
    ("\u2208", " in "),
    ("\u2209", " notin "),
    ("\u2205", " emptyset "),
    ("\u22a4", " top "),
    ("\u22a5", " bot "),
    ("\u03bb", " fun "),
)
UNICODE_MAP: Tuple[Tuple[str, str], ...] = tuple(
    sorted(_RAW_UNICODE_MAP, key=lambda kv: len(kv[0]), reverse=True)
)

LEAN_KEYWORDS: Set[str] = {
    "theorem", "lemma", "def", "abbrev", "example", "axiom", "opaque", "open",
    "forall", "exists", "exists_unique", "fun", "let", "in", "if", "then", "else",
    "match", "with", "by", "where", "and", "or", "not", "True", "False", "Prop",
    "Type", "Sort", "Real", "Nat", "Int", "Rat", "NNReal", "ENNReal", "Complex",
    "Set", "Finset", "Fintype", "Summable", "Multipliable", "tsum", "tprod",
    "iSup", "iInf", "sSup", "sInf", "BddAbove", "BddBelow", "Ne", "Pos", "NeZero",
    "IsFiniteMeasure", "Polynomial", "MeasureTheory", "Filter", "List", "Option",
    "Array", "emptyset", "top", "bot", "rfl", "sorry", "admit", "sin", "cos",
    "arcsin", "arccos", "log", "sqrt", "rpow", "ofReal", "toReal", "range", "head",
}

_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*\Z")
_NUM_RE = re.compile(r"^-?\d+(?:/\d+)?\Z")
_TOKEN_RE = re.compile(
    r"<=|>=|!=|<->|->|=>|:=|/\\|\\/|;|,|[A-Za-z_][A-Za-z0-9_.']*!?|[0-9]+|[()+\-*/^=:\[\]{}]"
)


# ---------------------------------------------------------------------------
# 1. Lexer (nested comments, char literals, s! interpolation-safe) & helpers
# ---------------------------------------------------------------------------

def strip_lean_comments_and_strings(src: str) -> str:
    """Strip Lean 4 nested /- ... -/ comments, -- comments, strings, and char literals.

    Preserves code inside s!/m!/f! string interpolations `{ ... }` so sorry escapes
    cannot hide inside interpolated strings (DEADEND-K4-PG26-V52) and handles '"'
    char literals without desynchronizing quote state (DEADEND-K4-PG26-V51).
    """
    out: List[str] = []
    i = 0
    n = len(src)
    block_depth = 0
    interp_stack: List[int] = []
    in_interp_lit = False
    while i < n:
        ch = src[i]
        nxt = src[i + 1] if i + 1 < n else ""
        if block_depth > 0:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                out.append(" ")
                i += 2
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if in_interp_lit:
            if ch == "\\" and i + 1 < n:
                if src[i + 1] == "\n":
                    out.append("\n")
                i += 2
                continue
            if (ch == "{" and nxt == "{") or (ch == "}" and nxt == "}"):
                i += 2
                continue
            if ch == "{":
                interp_stack.append(1)
                in_interp_lit = False
                out.append(" { ")
                i += 1
                continue
            if ch == '"':
                in_interp_lit = False
                out.append('"')
                i += 1
                continue
            if ch == "\n":
                out.append("\n")
            i += 1
            continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            out.append(" ")
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and src[i] != "\n":
                i += 1
            out.append(" ")
            continue
        if interp_stack:
            if ch == "{":
                interp_stack[-1] += 1
                out.append(ch)
                i += 1
                continue
            if ch == "}":
                interp_stack[-1] -= 1
                if interp_stack[-1] == 0:
                    interp_stack.pop()
                    in_interp_lit = True
                    out.append(" } ")
                    i += 1
                    continue
                out.append(ch)
                i += 1
                continue
        prev_ch = src[i - 1] if i > 0 else " "
        if ch in ("s", "m", "f") and nxt == "!" and not (prev_ch.isalnum() or prev_ch == "_"):
            k = i + 2
            while k < n and src[k].isspace():
                k += 1
            if k < n and src[k] == '"':
                out.append(ch + '!"')
                in_interp_lit = True
                i = k + 1
                continue
        if ch == "'" and not (prev_ch.isalnum() or prev_ch == "_"):
            m_ch = re.match(r"^'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^'\\\n])'", src[i:])
            if m_ch:
                out.append(" '' ")
                i += m_ch.end()
                continue
        if ch == '"':
            i += 1
            nl = 0
            while i < n:
                if src[i] == "\\" and i + 1 < n:
                    if src[i + 1] == "\n":
                        nl += 1
                    i += 2
                    continue
                if src[i] == "\n":
                    nl += 1
                if src[i] == '"':
                    i += 1
                    break
                i += 1
            out.append(' "" ' + ("\n" * nl))
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def normalize_lean_unicode(src: str) -> str:
    text = src
    for old, new in UNICODE_MAP:
        text = text.replace(old, new)
    return text


def _find_matching_delim(text: str, start: int, open_ch: str, close_ch: str) -> int:
    depth = 0
    for i in range(start, len(text)):
        if text[i] == open_ch:
            depth += 1
        elif text[i] == close_ch:
            depth -= 1
            if depth == 0:
                return i
    return -1


def _strip_outer_parens(expr: str) -> str:
    s = expr.strip()
    while len(s) >= 2 and s[0] == "(" and _find_matching_delim(s, 0, "(", ")") == len(s) - 1:
        s = s[1:-1].strip()
    return s


def _split_top_level(text: str, sep: str) -> List[str]:
    parts: List[str] = []
    depth = 0
    last = 0
    i = 0
    n = len(text)
    k = len(sep)
    while i < n:
        c = text[i]
        if c in "([{":
            depth += 1
            i += 1
        elif c in ")]}":
            depth = max(0, depth - 1)
            i += 1
        elif depth == 0 and text[i : i + k] == sep:
            parts.append(text[last:i].strip())
            i += k
            last = i
        else:
            i += 1
    parts.append(text[last:].strip())
    return [p for p in parts if p]


def _strip_type_ascription(expr: str) -> str:
    s = _strip_outer_parens(expr)
    if ":" in s:
        depth = 0
        for i, c in enumerate(s):
            if c in "([{":
                depth += 1
            elif c in ")]}":
                depth = max(0, depth - 1)
            elif c == ":" and depth == 0:
                if (i + 1 < len(s) and s[i + 1] == "=") or (i > 0 and s[i - 1] == ":"):
                    continue
                return _strip_outer_parens(s[:i].strip())
    return s


def _parse_num_literal(expr: str) -> Optional[Fraction]:
    s = _strip_type_ascription(expr).replace(" ", "")
    return Fraction(s) if _NUM_RE.match(s) else None


def _parse_linear_atom(expr: str) -> Optional[Tuple[str, Optional[str], int, Fraction]]:
    """Parse constant, single variable (+offset), or 2-variable sum/diff (x + y, x - y)."""
    s = _strip_type_ascription(expr)
    num = _parse_num_literal(s)
    if num is not None:
        return ("__CONST__", None, 0, num)
    if _IDENT_RE.match(s) and s not in LEAN_KEYWORDS:
        return (s, None, 0, Fraction(0))
    depth = 0
    op_idx = -1
    op_ch = ""
    for i, c in enumerate(s):
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and c in "+-" and i > 0:
            if c == "-" and i + 1 < len(s) and s[i + 1] == ">":
                continue
            op_idx = i
            op_ch = c
    if op_idx > 0:
        lhs = _strip_type_ascription(s[:op_idx].strip())
        rhs = _strip_type_ascription(s[op_idx + 1 :].strip())
        lnum, rnum = _parse_num_literal(lhs), _parse_num_literal(rhs)
        if _IDENT_RE.match(lhs) and lhs not in LEAN_KEYWORDS and rnum is not None:
            return (lhs, None, 0, rnum if op_ch == "+" else -rnum)
        if lnum is not None and _IDENT_RE.match(rhs) and rhs not in LEAN_KEYWORDS and op_ch == "+":
            return (rhs, None, 0, lnum)
        if (_IDENT_RE.match(lhs) and lhs not in LEAN_KEYWORDS) and (
            _IDENT_RE.match(rhs) and rhs not in LEAN_KEYWORDS
        ):
            return (lhs, rhs, 1 if op_ch == "+" else -1, Fraction(0))
    return None


def _infer_type_tag(type_str: str) -> str:
    t = normalize_lean_unicode(type_str).strip()
    if "->" in t:
        return f"Fn:{t}"
    if "List" in t:
        return "List"
    if "Polynomial" in t:
        return "Polynomial"
    if "ENNReal" in t:
        return "ENNReal"
    if "NNReal" in t:
        return "NNReal"
    if re.search(r"\bNat\b", t):
        return "Nat"
    if re.search(r"\bInt\b", t):
        return "Int"
    if re.search(r"\bReal\b", t):
        return "Real"
    if re.search(r"\bRat\b", t):
        return "Rat"
    return "Unknown"


# ---------------------------------------------------------------------------
# 2. Exact Rational Mine (2006) 2N Octagonal Domain (Two-Pass Strong Closure)
# ---------------------------------------------------------------------------

@dataclass(frozen=True, order=True)
class OctBound:
    """Exact rational octagonal bound: (is_inf, Fraction value, strict_flag in {-1, 0})."""
    is_inf: bool
    val: Fraction = Fraction(0)
    strict: int = 0  # -1 means '< val', 0 means '<= val'

    @staticmethod
    def inf() -> "OctBound":
        return OctBound(True, Fraction(0), 0)

    @staticmethod
    def le(val: Fraction | int | str) -> "OctBound":
        return OctBound(False, Fraction(val), 0)

    @staticmethod
    def lt(val: Fraction | int | str) -> "OctBound":
        return OctBound(False, Fraction(val), -1)

    def add(self, other: "OctBound") -> "OctBound":
        if self.is_inf or other.is_inf:
            return OctBound.inf()
        return OctBound(
            False,
            self.val + other.val,
            -1 if (self.strict < 0 or other.strict < 0) else 0,
        )

    def half(self) -> "OctBound":
        if self.is_inf:
            return OctBound.inf()
        return OctBound(False, self.val / 2, self.strict)

    def is_negative(self) -> bool:
        if self.is_inf:
            return False
        return self.val < 0 or (self.val == 0 and self.strict < 0)


class ExactMineOctagon:
    """Mine (2006) 2N Octagonal Abstract Domain over exact fractions.Fraction.

    Eliminates Defect #1 from V15-TUR-20261122184859-5FA2FD:
      - Zero floating-point epsilon drift (exact Fraction comparisons).
      - Full two-pass Floyd-Warshall + Mine strengthening + discrete integer tightening.
    """

    def __init__(self, var_types: Optional[Dict[str, str]] = None) -> None:
        self.var_index: Dict[str, int] = {}
        self.var_types: Dict[str, str] = {}
        self.mat: List[List[OctBound]] = []
        self._closed: bool = True
        if var_types:
            for v, t in var_types.items():
                self.ensure_var(v, t)

    def ensure_var(self, name: str, vtype: str = "Real") -> int:
        if name in self.var_index:
            if vtype != "Unknown" and self.var_types.get(name, "Unknown") == "Unknown":
                self.var_types[name] = vtype
            return self.var_index[name]
        idx = len(self.var_index)
        self.var_index[name] = idx
        self.var_types[name] = vtype
        old_dim = len(self.mat)
        new_dim = old_dim + 2
        for row in self.mat:
            row.extend([OctBound.inf(), OctBound.inf()])
        for r in range(old_dim, new_dim):
            row = [OctBound.inf() for _ in range(new_dim)]
            row[r] = OctBound.le(0)
            self.mat.append(row)
        if vtype in ("Nat", "NNReal", "ENNReal"):
            self.add_ge_const(name, Fraction(0), strict=False)
        self._closed = False
        return idx

    def clone(self) -> "ExactMineOctagon":
        dup = ExactMineOctagon()
        dup.var_index = dict(self.var_index)
        dup.var_types = dict(self.var_types)
        dup.mat = [row[:] for row in self.mat]
        dup._closed = self._closed
        return dup

    def _pos(self, name: str) -> int:
        return 2 * self.ensure_var(name)

    def _neg(self, name: str) -> int:
        return 2 * self.ensure_var(name) + 1

    def _is_int_var(self, name: str) -> bool:
        return self.var_types.get(name) in ("Nat", "Int")

    def _tighten_edge(self, src: int, dst: int, bound: OctBound) -> None:
        if bound < self.mat[src][dst]:
            self.mat[src][dst] = bound
            self._closed = False

    def _make_bound(self, val: Fraction, strict: bool, discrete: bool) -> OctBound:
        if strict and discrete:
            if val.denominator == 1:
                return OctBound.le(val - 1)
            return OctBound.le(Fraction(math.floor(val)))
        if (not strict) and discrete and val.denominator != 1:
            return OctBound.le(Fraction(math.floor(val)))
        return OctBound.lt(val) if strict else OctBound.le(val)

    def add_le_const(self, x: str, c: Fraction | int, strict: bool = False) -> None:
        b = self._make_bound(Fraction(c), strict, self._is_int_var(x))
        self._tighten_edge(self._neg(x), self._pos(x), OctBound(False, b.val * 2, b.strict))

    def add_ge_const(self, x: str, c: Fraction | int, strict: bool = False) -> None:
        b = self._make_bound(-Fraction(c), strict, self._is_int_var(x))
        self._tighten_edge(self._pos(x), self._neg(x), OctBound(False, b.val * 2, b.strict))

    def add_eq_const(self, x: str, c: Fraction | int) -> None:
        self.add_le_const(x, c, strict=False)
        self.add_ge_const(x, c, strict=False)

    def add_diff_le(self, x: str, y: str, c: Fraction | int, strict: bool = False) -> None:
        b = self._make_bound(Fraction(c), strict, self._is_int_var(x) and self._is_int_var(y))
        px, nx, py, ny = self._pos(x), self._neg(x), self._pos(y), self._neg(y)
        self._tighten_edge(py, px, b)
        self._tighten_edge(nx, ny, b)

    def add_sum_le(self, x: str, y: str, c: Fraction | int, strict: bool = False) -> None:
        b = self._make_bound(Fraction(c), strict, self._is_int_var(x) and self._is_int_var(y))
        px, nx, py, ny = self._pos(x), self._neg(x), self._pos(y), self._neg(y)
        self._tighten_edge(ny, px, b)
        self._tighten_edge(nx, py, b)

    def add_sum_ge(self, x: str, y: str, c: Fraction | int, strict: bool = False) -> None:
        b = self._make_bound(-Fraction(c), strict, self._is_int_var(x) and self._is_int_var(y))
        px, nx, py, ny = self._pos(x), self._neg(x), self._pos(y), self._neg(y)
        self._tighten_edge(py, nx, b)
        self._tighten_edge(px, ny, b)

    def drop_var(self, x: str, new_type: Optional[str] = None) -> None:
        """Project out variable x after closing transitive constraints among remaining vars."""
        if x not in self.var_index:
            if new_type is not None:
                self.ensure_var(x, new_type)
            return
        self.strong_close()
        px, nx = self._pos(x), self._neg(x)
        dim = len(self.mat)
        for i in range(dim):
            if i != px:
                self.mat[i][px] = OctBound.inf()
                self.mat[px][i] = OctBound.inf()
            if i != nx:
                self.mat[i][nx] = OctBound.inf()
                self.mat[nx][i] = OctBound.inf()
        self.mat[px][px] = OctBound.le(0)
        self.mat[nx][nx] = OctBound.le(0)
        eff_ty = new_type if new_type is not None else self.var_types.get(x, "Real")
        self.var_types[x] = eff_ty
        if eff_ty in ("Nat", "NNReal", "ENNReal"):
            self.add_ge_const(x, Fraction(0), strict=False)
        self._closed = False

    def _floyd_warshall(self) -> None:
        dim = len(self.mat)
        m = self.mat
        for k in range(dim):
            mk = m[k]
            for i in range(dim):
                mik = m[i][k]
                if mik.is_inf:
                    continue
                mi = m[i]
                for j in range(dim):
                    mkj = mk[j]
                    if not mkj.is_inf:
                        cand = mik.add(mkj)
                        if cand < mi[j]:
                            mi[j] = cand

    def _tighten_int_unaries(self) -> None:
        m = self.mat
        for name, vidx in self.var_index.items():
            if not self._is_int_var(name):
                continue
            p, n_idx = 2 * vidx, 2 * vidx + 1
            for a, b in ((n_idx, p), (p, n_idx)):
                cur = m[a][b]
                if not cur.is_inf:
                    half_val = cur.val / 2
                    if cur.strict < 0 and half_val.denominator == 1:
                        tight = Fraction(int(half_val) - 1) * 2
                    else:
                        tight = Fraction(math.floor(half_val)) * 2
                    cand = OctBound.le(tight)
                    if cand < m[a][b]:
                        m[a][b] = cand

    def strong_close(self) -> bool:
        """Two-pass Mine (2006) strong closure with exact integer unary tightening."""
        dim = len(self.mat)
        if dim == 0:
            self._closed = True
            return True
        m = self.mat
        # Pass 1: shortest paths + integer unary tightening
        self._floyd_warshall()
        self._tighten_int_unaries()
        # Strengthening step: m[i][j] = min(m[i][j], (m[i][i^1] + m[j^1][j]) / 2)
        for i in range(dim):
            mi_bar = m[i][i ^ 1]
            if mi_bar.is_inf:
                continue
            for j in range(dim):
                mj_bar = m[j ^ 1][j]
                if not mj_bar.is_inf:
                    cand = mi_bar.add(mj_bar).half()
                    if cand < m[i][j]:
                        m[i][j] = cand
        # Pass 2: propagate strengthened bounds to detect 2-var octagonal UNSAT cycles
        self._floyd_warshall()
        self._tighten_int_unaries()
        self._closed = True
        return all(not m[i][i].is_negative() for i in range(dim))

    def _ensure_closed(self) -> bool:
        if not self._closed:
            return self.strong_close()
        return all(not self.mat[i][i].is_negative() for i in range(len(self.mat)))

    def is_consistent(self) -> bool:
        return self._ensure_closed()

    def upper_bound(self, x: str) -> OctBound:
        if x not in self.var_index:
            return OctBound.inf()
        self._ensure_closed()
        return self.mat[self._neg(x)][self._pos(x)].half()

    def lower_bound(self, x: str) -> OctBound:
        """Return bound on (-x): e.g. x >= c <=> (-x) <= -c."""
        if x not in self.var_index:
            return OctBound.inf()
        self._ensure_closed()
        return self.mat[self._pos(x)][self._neg(x)].half()

    def proves_gt_const(self, x: str, c: Fraction | int) -> bool:
        lb = self.lower_bound(x)
        return (not lb.is_inf) and (lb <= OctBound.lt(-Fraction(c)))

    def proves_ge_const(self, x: str, c: Fraction | int) -> bool:
        lb = self.lower_bound(x)
        return (not lb.is_inf) and (lb <= OctBound.le(-Fraction(c)))

    def proves_lt_const(self, x: str, c: Fraction | int) -> bool:
        ub = self.upper_bound(x)
        return (not ub.is_inf) and (ub <= OctBound.lt(Fraction(c)))

    def proves_le_const(self, x: str, c: Fraction | int) -> bool:
        ub = self.upper_bound(x)
        return (not ub.is_inf) and (ub <= OctBound.le(Fraction(c)))

    def proves_nonzero(self, x: str) -> bool:
        return self.proves_gt_const(x, 0) or self.proves_lt_const(x, 0)

    def proves_in_closed_unit(self, x: str) -> bool:
        return self.proves_ge_const(x, -1) and self.proves_le_const(x, 1)

    def proves_out_of_closed_unit(self, x: str) -> bool:
        return self.proves_gt_const(x, 1) or self.proves_lt_const(x, -1)

    def proves_diff_ge(self, x: str, y: str, offset: Fraction | int = 0) -> bool:
        if x not in self.var_index or y not in self.var_index:
            return False
        self._ensure_closed()
        b = self.mat[self._pos(x)][self._pos(y)]
        return (not b.is_inf) and (b <= OctBound.le(-Fraction(offset)))

    def proves_diff_gt(self, x: str, y: str, offset: Fraction | int = 0) -> bool:
        if x not in self.var_index or y not in self.var_index:
            return False
        self._ensure_closed()
        b = self.mat[self._pos(x)][self._pos(y)]
        return (not b.is_inf) and (b <= OctBound.lt(-Fraction(offset)))

    def proves_diff_nonzero(self, x: str, y: str) -> bool:
        return self.proves_diff_gt(x, y, 0) or self.proves_diff_gt(y, x, 0)

    def proves_sum_gt(self, x: str, y: str, offset: Fraction | int = 0) -> bool:
        if x not in self.var_index or y not in self.var_index:
            return False
        self._ensure_closed()
        b = self.mat[self._pos(y)][self._neg(x)]
        return (not b.is_inf) and (b <= OctBound.lt(-Fraction(offset)))

    def proves_sum_ge(self, x: str, y: str, offset: Fraction | int = 0) -> bool:
        if x not in self.var_index or y not in self.var_index:
            return False
        self._ensure_closed()
        b = self.mat[self._pos(y)][self._neg(x)]
        return (not b.is_inf) and (b <= OctBound.le(-Fraction(offset)))

    def proves_sum_lt(self, x: str, y: str, offset: Fraction | int = 0) -> bool:
        if x not in self.var_index or y not in self.var_index:
            return False
        self._ensure_closed()
        b = self.mat[self._neg(y)][self._pos(x)]
        return (not b.is_inf) and (b <= OctBound.lt(Fraction(offset)))

    def proves_sum_le(self, x: str, y: str, offset: Fraction | int = 0) -> bool:
        if x not in self.var_index or y not in self.var_index:
            return False
        self._ensure_closed()
        b = self.mat[self._neg(y)][self._pos(x)]
        return (not b.is_inf) and (b <= OctBound.le(Fraction(offset)))

    def proves_sum_zero(self, x: str, y: str) -> bool:
        return self.proves_sum_le(x, y, 0) and self.proves_sum_ge(x, y, 0)

    def proves_sum_nonzero(self, x: str, y: str) -> bool:
        return self.proves_sum_gt(x, y, 0) or self.proves_sum_lt(x, y, 0)


# ---------------------------------------------------------------------------
# 3. True De Bruijn Asymmetric AST Canonicalizer (Zero let-RHS Self-Capture)
# ---------------------------------------------------------------------------

def _lookup_debruijn(name: str, frames: Sequence[Tuple[str, List[str]]]) -> int:
    depth = 0
    for _, bvars in reversed(frames):
        for bv in reversed(bvars):
            if bv == name:
                return depth
            depth += 1
    return -1


def _render_debruijn_token(tok: str, frames: Sequence[Tuple[str, List[str]]]) -> str:
    if "." in tok:
        head, tail = tok.split(".", 1)
        if _IDENT_RE.match(head) and head not in LEAN_KEYWORDS:
            idx = _lookup_debruijn(head, frames)
            if idx >= 0:
                return f"db{idx}.{tail}"
            if head[0].islower():
                return f"free({head}).{tail}"
        return tok
    if _IDENT_RE.match(tok) and tok not in LEAN_KEYWORDS:
        idx = _lookup_debruijn(tok, frames)
        return f"db{idx}" if idx >= 0 else f"free({tok})"
    return tok


def debruijn_canonicalize_lean_expr(expr: str, initial_binders: Sequence[str] = ()) -> List[str]:
    """Scope-stack De Bruijn canonicalizer fixing Defect #2 (let-RHS self-capture).

    Key invariants:
      - `let x [: T] := rhs; body` evaluates T and rhs against the OUTER stack
        BEFORE pushing `x` for `body`, so `let x := x + 1; x` and `let y := x + 1; y`
        produce identical canonical tokens (`LET := db0 + 1 ; db0`).
      - Non-commutative operators (`-`, `/`, `^`, `<`, `<=`, `->`) preserve exact
        operand order (`db1 - db0` != `db0 - db1`).
      - Balanced delimiters pop inner quantifier/let frames on closing `)`/`}`/`]`.
    """
    norm = normalize_lean_unicode(strip_lean_comments_and_strings(expr))
    tokens = _TOKEN_RE.findall(norm)
    frames: List[Tuple[str, List[str]]] = [("root", [v for v in initial_binders if v not in LEAN_KEYWORDS])]
    out: List[str] = []
    i = 0
    n = len(tokens)

    while i < n:
        tok = tokens[i]
        if tok in ("(", "{", "["):
            frames.append(("delim", []))
            out.append(tok)
            i += 1
            continue
        if tok in (")", "}", "]"):
            while len(frames) > 1 and frames[-1][0] in ("quant", "let"):
                frames.pop()
            if len(frames) > 1 and frames[-1][0] == "delim":
                frames.pop()
            out.append(tok)
            i += 1
            continue
        if tok == "let" and i + 1 < n and _IDENT_RE.match(tokens[i + 1]) and tokens[i + 1] not in LEAN_KEYWORDS:
            b_name = tokens[i + 1]
            j = i + 2
            ty_toks: List[str] = []
            if j < n and tokens[j] == ":":
                j += 1
                sd = 0
                while j < n:
                    if tokens[j] in ("(", "{", "["):
                        sd += 1
                    elif tokens[j] in (")", "}", "]"):
                        sd = max(0, sd - 1)
                    elif tokens[j] == ":=" and sd == 0:
                        break
                    ty_toks.append(tokens[j])
                    j += 1
            if j < n and tokens[j] == ":=":
                j += 1
                rhs_toks: List[str] = []
                sd = 0
                while j < n:
                    if tokens[j] in ("(", "{", "["):
                        sd += 1
                    elif tokens[j] in (")", "}", "]"):
                        if sd == 0:
                            break
                        sd -= 1
                    elif sd == 0 and tokens[j] in (";", "in"):
                        break
                    rhs_toks.append(tokens[j])
                    j += 1
                # Evaluate type and RHS against OUTER frames BEFORE pushing b_name!
                out.append("LET")
                if ty_toks:
                    out.append(":")
                    out.extend(_render_debruijn_token(t, frames) for t in ty_toks)
                out.append(":=")
                out.extend(_render_debruijn_token(t, frames) for t in rhs_toks)
                out.append(";")
                frames.append(("let", [b_name]))
                i = j + 1 if (j < n and tokens[j] in (";", "in")) else j
                continue
        if tok in ("forall", "exists", "exists_unique", "fun"):
            out.append(f"Q:{tok}")
            i += 1
            bound_here: List[str] = []
            while i < n and tokens[i] not in (",", "=>"):
                if tokens[i] in ("(", "{"):
                    open_ch = tokens[i]
                    close_ch = ")" if open_ch == "(" else "}"
                    j = i + 1
                    d = 1
                    grp: List[str] = []
                    while j < n and d > 0:
                        if tokens[j] == open_ch:
                            d += 1
                        elif tokens[j] == close_ch:
                            d -= 1
                            if d == 0:
                                break
                        grp.append(tokens[j])
                        j += 1
                    cpos = -1
                    sd = 0
                    for k_i, gt in enumerate(grp):
                        if gt in ("(", "{", "["):
                            sd += 1
                        elif gt in (")", "}", "]"):
                            sd = max(0, sd - 1)
                        elif gt == ":" and sd == 0:
                            cpos = k_i
                            break
                    lhs_t = grp[:cpos] if cpos >= 0 else grp
                    rhs_t = grp[cpos + 1 :] if cpos >= 0 else []
                    out.append("(")
                    for lt in lhs_t:
                        if _IDENT_RE.match(lt) and lt not in LEAN_KEYWORDS:
                            bound_here.append(lt)
                            out.append("BIND")
                        else:
                            out.append(lt)
                    if cpos >= 0:
                        out.append(":")
                        out.extend(_render_debruijn_token(rt, frames) for rt in rhs_t)
                    out.append(")")
                    i = j + 1
                elif tokens[i] == ":":
                    out.append(":")
                    i += 1
                    while i < n and tokens[i] not in (",", "=>"):
                        out.append(_render_debruijn_token(tokens[i], frames))
                        i += 1
                else:
                    t = tokens[i]
                    if _IDENT_RE.match(t) and t not in LEAN_KEYWORDS:
                        bound_here.append(t)
                        out.append("BIND")
                    else:
                        out.append(t)
                    i += 1
            frames.append(("quant", bound_here))
            if i < n and tokens[i] in (",", "=>"):
                out.append(tokens[i])
                i += 1
            continue
        out.append(_render_debruijn_token(tok, frames))
        i += 1
    return out


# ---------------------------------------------------------------------------
# 4. ProofGate G2.6.17 Scoped AST & Mathlib4 Junk Guard
# ---------------------------------------------------------------------------

@dataclass
class ScopeContext:
    octa: ExactMineOctagon = field(default_factory=ExactMineOctagon)
    var_types: Dict[str, str] = field(default_factory=dict)
    explicit_ne_zero: Set[str] = field(default_factory=set)
    explicit_ne_top: Set[str] = field(default_factory=set)
    nonempty_lists: Set[str] = field(default_factory=set)
    positive_clauses: List[str] = field(default_factory=list)
    shadowed_vars: Set[str] = field(default_factory=set)

    def clone(self) -> "ScopeContext":
        return ScopeContext(
            octa=self.octa.clone(),
            var_types=dict(self.var_types),
            explicit_ne_zero=set(self.explicit_ne_zero),
            explicit_ne_top=set(self.explicit_ne_top),
            nonempty_lists=set(self.nonempty_lists),
            positive_clauses=list(self.positive_clauses),
            shadowed_vars=set(self.shadowed_vars),
        )

    def is_var_nonzero(self, v: str) -> bool:
        return (v in self.explicit_ne_zero) or self.octa.proves_nonzero(v)

    def shadow_bind(self, v: str, vtype: str) -> None:
        if v in self.var_types:
            self.shadowed_vars.add(v)
        self.explicit_ne_zero.discard(v)
        self.explicit_ne_top.discard(v)
        self.nonempty_lists.discard(v)
        # Remove positive clauses referencing the shadowed variable so outer guards cannot bleed in
        pat = re.compile(rf"(?<![A-Za-z0-9_']){re.escape(v)}(?![A-Za-z0-9_'])")
        self.positive_clauses = [c for c in self.positive_clauses if not pat.search(c)]
        self.octa.drop_var(v, new_type=vtype)
        self.var_types[v] = vtype


def _is_negative_or_disjunctive(prop: str) -> bool:
    s = _strip_outer_parens(prop)
    if re.match(r"^not\s+", s):
        if re.match(r"^not\s*\(\s*[A-Za-z_][A-Za-z0-9_']*\s*=\s*0\s*\)\Z", s):
            return False
        return True
    if len(_split_top_level(s, "\\/")) > 1:
        return True
    arrows = _split_top_level(s, "->")
    if len(arrows) > 1:
        return True
    return False


def _ingest_octagonal_cmp(
    octa: ExactMineOctagon,
    la: Tuple[str, Optional[str], int, Fraction],
    op: str,
    ra: Tuple[str, Optional[str], int, Fraction],
) -> None:
    if op == ">=":
        _ingest_octagonal_cmp(octa, ra, "<=", la)
        return
    if op == ">":
        _ingest_octagonal_cmp(octa, ra, "<", la)
        return
    if op == "=":
        _ingest_octagonal_cmp(octa, la, "<=", ra)
        _ingest_octagonal_cmp(octa, ra, "<=", la)
        return
    strict = op == "<"
    lv1, lv2, ls2, loff = la
    rv1, rv2, rs2, roff = ra
    if lv1 == "__CONST__" and rv1 == "__CONST__":
        if not ((loff < roff) if strict else (loff <= roff)):
            octa.ensure_var("__vac__", "Real")
            octa.add_le_const("__vac__", 0, strict=True)
            octa.add_ge_const("__vac__", 0, strict=False)
        return
    if lv2 is None and rv1 == "__CONST__":
        octa.add_le_const(lv1, roff - loff, strict=strict)
        return
    if rv2 is None and lv1 == "__CONST__":
        octa.add_ge_const(rv1, loff - roff, strict=strict)
        return
    if lv2 is None and rv2 is None:
        octa.add_diff_le(lv1, rv1, roff - loff, strict=strict)
        return
    if lv2 is not None and rv1 == "__CONST__":
        if ls2 == 1:
            octa.add_sum_le(lv1, lv2, roff - loff, strict=strict)
        elif ls2 == -1:
            octa.add_diff_le(lv1, lv2, roff - loff, strict=strict)
        return
    if rv2 is not None and lv1 == "__CONST__":
        if rs2 == 1:
            octa.add_sum_ge(rv1, rv2, loff - roff, strict=strict)
        elif rs2 == -1:
            octa.add_diff_le(rv2, rv1, loff - roff, strict=strict)
        return


def ingest_positive_hypothesis(ctx: ScopeContext, raw_prop: str) -> None:
    prop = _strip_outer_parens(normalize_lean_unicode(raw_prop))
    if not prop:
        return
    conjuncts = _split_top_level(prop, "/\\")
    if len(conjuncts) > 1:
        for c in conjuncts:
            ingest_positive_hypothesis(ctx, c)
        return
    if _is_negative_or_disjunctive(prop):
        return
    ctx.positive_clauses.append(prop)
    # Non-empty list guards: l != [], [] != l, 0 < l.length, 1 <= l.length, l.Nonempty, List.NeNil l
    m_lne = re.match(r"^([A-Za-z_][A-Za-z0-9_']*)\s*!=\s*\[\s*\]\Z", prop)
    if m_lne:
        ctx.nonempty_lists.add(m_lne.group(1))
        return
    m_lne2 = re.match(r"^\[\s*\]\s*!=\s*([A-Za-z_][A-Za-z0-9_']*)\Z", prop)
    if m_lne2:
        ctx.nonempty_lists.add(m_lne2.group(1))
        return
    m_llen = re.match(
        r"^(?:0\s*<\s*([A-Za-z_][A-Za-z0-9_']*)\.length|1\s*<=\s*([A-Za-z_][A-Za-z0-9_']*)\.length|([A-Za-z_][A-Za-z0-9_']*)\.length\s*(?:>\s*0|>=\s*1)|([A-Za-z_][A-Za-z0-9_']*)\.Nonempty|List\.NeNil\s+([A-Za-z_][A-Za-z0-9_']*))\Z",
        prop,
    )
    if m_llen:
        lv = next(g for g in m_llen.groups() if g)
        ctx.nonempty_lists.add(lv)
        return
    # abs x <= 1 or |x| <= 1 -> -1 <= x <= 1
    m_abs = re.match(r"^(?:abs\s+([A-Za-z_][A-Za-z0-9_']*)|\|\s*([A-Za-z_][A-Za-z0-9_']*)\s*\|)\s*(<=|<)\s*1\Z", prop)
    if m_abs:
        xv = m_abs.group(1) or m_abs.group(2)
        strict_a = m_abs.group(3) == "<"
        ctx.octa.add_le_const(xv, 1, strict=strict_a)
        ctx.octa.add_ge_const(xv, -1, strict=strict_a)
        return
    m_not0 = re.match(r"^not\s*\(\s*([^=]+?)\s*=\s*([^)]+?)\s*\)\Z", prop)
    if m_not0:
        l_s, r_s = _strip_type_ascription(m_not0.group(1)), _strip_type_ascription(m_not0.group(2))
        if _IDENT_RE.match(l_s) and _parse_num_literal(r_s) == Fraction(0):
            ctx.explicit_ne_zero.add(l_s)
            if ctx.var_types.get(l_s) == "Nat":
                ctx.octa.add_ge_const(l_s, 1, strict=False)
            return
        if _IDENT_RE.match(r_s) and _parse_num_literal(l_s) == Fraction(0):
            ctx.explicit_ne_zero.add(r_s)
            if ctx.var_types.get(r_s) == "Nat":
                ctx.octa.add_ge_const(r_s, 1, strict=False)
            return
    m_nz = re.match(r"^NeZero\s+([A-Za-z_][A-Za-z0-9_']*)\Z", prop)
    if m_nz:
        v = m_nz.group(1)
        ctx.explicit_ne_zero.add(v)
        if ctx.var_types.get(v) == "Nat":
            ctx.octa.add_ge_const(v, 1, strict=False)
        return
    for op in ("<=", ">=", "!=", "<", ">", "="):
        parts = _split_top_level(prop, op)
        if len(parts) != 2:
            continue
        lhs_raw, rhs_raw = parts[0], parts[1]
        if op == "!=":
            ls, rs = _strip_type_ascription(lhs_raw), _strip_type_ascription(rhs_raw)
            if rs == "top" and _IDENT_RE.match(ls):
                ctx.explicit_ne_top.add(ls)
                return
            if ls == "top" and _IDENT_RE.match(rs):
                ctx.explicit_ne_top.add(rs)
                return
            lnum, rnum = _parse_num_literal(ls), _parse_num_literal(rs)
            if _IDENT_RE.match(ls) and ls not in LEAN_KEYWORDS and rnum == Fraction(0):
                ctx.explicit_ne_zero.add(ls)
                if ctx.var_types.get(ls) == "Nat":
                    ctx.octa.add_ge_const(ls, 1, strict=False)
                return
            if _IDENT_RE.match(rs) and rs not in LEAN_KEYWORDS and lnum == Fraction(0):
                ctx.explicit_ne_zero.add(rs)
                if ctx.var_types.get(rs) == "Nat":
                    ctx.octa.add_ge_const(rs, 1, strict=False)
                return
            return
        la, ra = _parse_linear_atom(lhs_raw), _parse_linear_atom(rhs_raw)
        if la is not None and ra is not None:
            _ingest_octagonal_cmp(ctx.octa, la, op, ra)
            return


def _extract_binder_groups(binder_src: str) -> List[Tuple[List[str], str, str]]:
    groups: List[Tuple[List[str], str, str]] = []
    i = 0
    n = len(binder_src)
    while i < n:
        c = binder_src[i]
        if c in "([{":
            end = _find_matching_delim(binder_src, i, c, {"(": ")", "[": "]", "{": "}"}[c])
            if end == -1:
                break
            inner = binder_src[i + 1 : end].strip()
            if c == "[":
                groups.append(([], inner, "inst"))
            else:
                depth = 0
                cpos = -1
                for j, ch in enumerate(inner):
                    if ch in "([{":
                        depth += 1
                    elif ch in ")]}":
                        depth = max(0, depth - 1)
                    elif ch == ":" and depth == 0:
                        cpos = j
                        break
                if cpos != -1:
                    names = [tok for tok in inner[:cpos].strip().split() if _IDENT_RE.match(tok)]
                    groups.append((names, inner[cpos + 1 :].strip(), "typed"))
                else:
                    names = [tok for tok in inner.split() if _IDENT_RE.match(tok)]
                    groups.append((names, "Unknown", "untyped"))
            i = end + 1
        else:
            i += 1
    return groups


def _extract_one_arg(text: str, pos: int) -> Tuple[Optional[str], int]:
    n = len(text)
    while pos < n and text[pos].isspace():
        pos += 1
    if pos >= n:
        return None, pos
    if text[pos] == "(":
        end = _find_matching_delim(text, pos, "(", ")")
        if end != -1:
            return text[pos : end + 1], end + 1
        return text[pos:], n
    m = re.match(r"-?\d+(?:/\d+)?|[A-Za-z_][A-Za-z0-9_.']*!?", text[pos:])
    if not m:
        return None, pos
    return m.group(0), pos + m.end()


def _extract_prev_atom(text: str, end_pos: int) -> Optional[str]:
    j = end_pos - 1
    while j >= 0 and text[j].isspace():
        j -= 1
    if j < 0:
        return None
    if text[j] == ")":
        d = 1
        k = j - 1
        while k >= 0 and d > 0:
            if text[k] == ")":
                d += 1
            elif text[k] == "(":
                d -= 1
            k -= 1
        if d != 0:
            return None
        return text[k + 1 : j + 1].strip()
    k = j
    while k >= 0 and (text[k].isalnum() or text[k] in ("_", ".", "'")):
        k -= 1
    tok = text[k + 1 : j + 1].strip()
    return tok if tok else None


def _parse_opened_namespaces(norm_src: str) -> Set[str]:
    opens: Set[str] = set()
    for m in re.finditer(r"(?m)^\s*(?:(?:local|scoped)\s+)?open\s+([^\n]+)", norm_src):
        payload = re.split(r"\b(?:in|hiding|renaming|opening)\b|\(", m.group(1), maxsplit=1)[0]
        for tok in re.findall(r"[A-Za-z_][A-Za-z0-9_.]*", payload):
            opens.add(tok)
            opens.add(tok.split(".")[-1])
    return opens


def _split_theorem_header_body(norm_src: str) -> Tuple[str, str, str, str]:
    m = re.search(r"\b(?:theorem|lemma|example)\s+([A-Za-z0-9_.']+)\b", norm_src)
    thm_name = m.group(1) if m else "anonymous"
    scan_start = m.end() if m else 0
    # Find top-level ':=' outside let expressions
    depth = 0
    assign_idx = -1
    for i in range(scan_start, len(norm_src) - 1):
        c = norm_src[i]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and norm_src[i : i + 2] == ":=":
            prefix = norm_src[max(scan_start, i - 48) : i]
            if re.search(r"\blet\s+[A-Za-z0-9_']+(?:\s*:[^;]+)?\s*\Z", prefix):
                continue
            assign_idx = i
            break
    header = norm_src[scan_start:assign_idx].strip() if assign_idx != -1 else norm_src[scan_start:].strip()
    proof_body = norm_src[assign_idx + 2 :].strip() if assign_idx != -1 else ""
    depth = 0
    colon_idx = -1
    for i, c in enumerate(header):
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and c == ":" and (i + 1 >= len(header) or header[i + 1] != "="):
            colon_idx = i
            break
    if colon_idx == -1:
        return thm_name, header, "", proof_body
    return thm_name, header[:colon_idx].strip(), header[colon_idx + 1 :].strip(), proof_body


def _split_quantifier_header(expr: str) -> Optional[Tuple[str, str, str]]:
    m = re.match(r"^(forall|exists|exists_unique)\s+", expr)
    if not m:
        return None
    qkind = m.group(1)
    rest = expr[m.end() :]
    depth = 0
    for i, ch in enumerate(rest):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ",":
            return qkind, rest[:i].strip(), rest[i + 1 :].strip()
    return None


def _split_let_expr(expr: str) -> Optional[Tuple[str, str, str, str]]:
    m = re.match(r"^let\s+([A-Za-z_][A-Za-z0-9_']*)\s*", expr)
    if not m or m.group(1) in LEAN_KEYWORDS:
        return None
    vname = m.group(1)
    rest = expr[m.end() :]
    vtype = ""
    if rest.startswith(":") and not rest.startswith(":="):
        depth = 0
        eq_pos = -1
        for i in range(1, len(rest) - 1):
            if rest[i] in "([{":
                depth += 1
            elif rest[i] in ")]}":
                depth = max(0, depth - 1)
            elif depth == 0 and rest[i : i + 2] == ":=":
                eq_pos = i
                break
        if eq_pos == -1:
            return None
        vtype = rest[1:eq_pos].strip()
        rest = rest[eq_pos + 2 :].strip()
    elif rest.startswith(":="):
        rest = rest[2:].strip()
    else:
        return None
    depth = 0
    sep_pos = -1
    sep_len = 0
    for i, ch in enumerate(rest):
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0:
            if ch == ";":
                sep_pos, sep_len = i, 1
                break
            if (
                rest[i : i + 2] == "in"
                and (i == 0 or not (rest[i - 1].isalnum() or rest[i - 1] == "_"))
                and (i + 2 == len(rest) or not (rest[i + 2].isalnum() or rest[i + 2] == "_"))
            ):
                sep_pos, sep_len = i, 2
                break
    if sep_pos == -1:
        return None
    return vname, vtype, rest[:sep_pos].strip(), rest[sep_pos + sep_len :].strip()


def _split_lambda_expr(expr: str) -> Optional[Tuple[str, str]]:
    m = re.match(r"^fun\s+", expr)
    if not m:
        return None
    rest = expr[m.end() :]
    depth = 0
    for i in range(len(rest) - 1):
        ch = rest[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and rest[i : i + 2] == "=>":
            return rest[:i].strip(), rest[i + 2 :].strip()
    return None


def _bind_segment_in_ctx(ctx: ScopeContext, bseg: str, ingest_hyps: bool = False) -> None:
    groups = _extract_binder_groups(bseg)
    if groups:
        for names, texpr, kind in groups:
            if kind == "typed":
                ttag = _infer_type_tag(texpr)
                if ttag != "Unknown" and not (len(names) == 1 and names[0].startswith("h")):
                    for nm in names:
                        ctx.shadow_bind(nm, ttag)
                elif ingest_hyps:
                    ingest_positive_hypothesis(ctx, texpr)
        return
    if ":" in bseg:
        lhs, rhs = bseg.split(":", 1)
        ttag = _infer_type_tag(rhs)
        for nm in lhs.strip().split():
            if _IDENT_RE.match(nm) and nm not in LEAN_KEYWORDS:
                ctx.shadow_bind(nm, ttag)
    else:
        for nm in bseg.strip().split():
            if _IDENT_RE.match(nm) and nm not in LEAN_KEYWORDS:
                ctx.shadow_bind(nm, "Real")


def _is_denom_nonzero(expr: str, ctx: ScopeContext) -> Tuple[bool, bool]:
    """Return (is_proven_nonzero, is_proven_zero) using exact rational octagon."""
    s = _strip_type_ascription(expr)
    num = _parse_num_literal(s)
    if num is not None:
        return (num != 0, num == 0)
    if re.search(r"\b[A-Za-z_][A-Za-z0-9_']*\s*\^\s*2\s*\+\s*[1-9]\d*\b", s):
        return (True, False)
    if _IDENT_RE.match(s) and s not in LEAN_KEYWORDS:
        is_z = ctx.octa.proves_le_const(s, 0) and ctx.octa.proves_ge_const(s, 0)
        return (ctx.is_var_nonzero(s), is_z)
    atom = _parse_linear_atom(s)
    if atom is not None:
        v1, v2, s2, off = atom
        if v1 == "__CONST__":
            return (off != 0, off == 0)
        if v2 is None:
            nz = ctx.octa.proves_gt_const(v1, -off) or ctx.octa.proves_lt_const(v1, -off)
            iz = ctx.octa.proves_le_const(v1, -off) and ctx.octa.proves_ge_const(v1, -off)
            return (nz, iz)
        if s2 == 1 and off == 0:
            return (ctx.octa.proves_sum_nonzero(v1, v2), ctx.octa.proves_sum_zero(v1, v2))
        if s2 == -1 and off == 0:
            iz = ctx.octa.proves_diff_ge(v1, v2, 0) and ctx.octa.proves_diff_ge(v2, v1, 0)
            return (ctx.octa.proves_diff_nonzero(v1, v2), iz)
    return (False, False)


def _is_arg_positive(expr: str, ctx: ScopeContext, strict: bool = True) -> bool:
    s = _strip_type_ascription(expr)
    num = _parse_num_literal(s)
    if num is not None:
        return (num > 0) if strict else (num >= 0)
    if re.search(r"\b[A-Za-z_][A-Za-z0-9_']*\s*\^\s*2\s*\+\s*[1-9]\d*\b", s):
        return True
    if _IDENT_RE.match(s) and s not in LEAN_KEYWORDS:
        return ctx.octa.proves_gt_const(s, 0) if strict else ctx.octa.proves_ge_const(s, 0)
    atom = _parse_linear_atom(s)
    if atom is not None:
        v1, v2, s2, off = atom
        if v1 == "__CONST__":
            return (off > 0) if strict else (off >= 0)
        if v2 is None:
            return ctx.octa.proves_gt_const(v1, -off) if strict else ctx.octa.proves_ge_const(v1, -off)
        if s2 == 1 and off == 0:
            return ctx.octa.proves_sum_gt(v1, v2, 0) if strict else ctx.octa.proves_sum_ge(v1, v2, 0)
        if s2 == -1 and off == 0:
            return ctx.octa.proves_diff_gt(v1, v2, 0) if strict else ctx.octa.proves_diff_ge(v1, v2, 0)
    return False


def _is_arg_proven_neg(expr: str, ctx: ScopeContext) -> bool:
    s = _strip_type_ascription(expr)
    num = _parse_num_literal(s)
    if num is not None:
        return num < 0
    if _IDENT_RE.match(s) and s not in LEAN_KEYWORDS:
        return ctx.octa.proves_lt_const(s, 0)
    atom = _parse_linear_atom(s)
    if atom is not None:
        v1, v2, s2, off = atom
        if v1 == "__CONST__":
            return off < 0
        if v2 is None:
            return ctx.octa.proves_lt_const(v1, -off)
        if s2 == 1 and off == 0:
            return ctx.octa.proves_sum_lt(v1, v2, 0)
        if s2 == -1 and off == 0:
            return ctx.octa.proves_diff_gt(v2, v1, 0)
    return False


def _scan_sup_inf_all_targets(expr: str, ctx: ScopeContext, thm_name: str, flags: List[str]) -> None:
    """PG2616-D3: Require ALL free Real-valued functions inside iSup/sSup/iInf/sInf to be guarded."""
    fn_vars = {
        v for v, ty in ctx.var_types.items()
        if ty.startswith("Fn:") and ("Real" in ty) and ("ENNReal" not in ty)
    }
    if not fn_vars:
        return
    # 1. Indexed iSup / iInf
    for op_name, bdd_kw in (("iSup", "BddAbove"), ("iInf", "BddBelow")):
        for m in re.finditer(rf"\b{op_name}\b", expr):
            rest = expr[m.end() :]
            comma_i = rest.find(",")
            if comma_i == -1:
                continue
            bvars = set(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", rest[:comma_i]))
            body_raw = rest[comma_i + 1 :].strip()
            if body_raw.startswith("("):
                end_b = _find_matching_delim(body_raw, 0, "(", ")")
                body = body_raw[: end_b + 1] if end_b != -1 else body_raw
            else:
                body = re.split(r"<=|>=|!=|=|<|>|/\\|\\/|->", body_raw, maxsplit=1)[0]
            refs = [tok for tok in dict.fromkeys(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", body)) if tok in fn_vars and tok not in bvars]
            for fn in refs:
                ef = re.escape(fn)
                covered = any(
                    re.search(rf"\b{bdd_kw}\b", cl) and re.search(rf"\b{ef}\b", cl)
                    for cl in ctx.positive_clauses
                )
                if not covered:
                    flags.append(f"G2617_{op_name.upper()}_PARTIAL_GUARD_MISSING:{thm_name}:{fn}")
    # 2. sSup / sInf
    for op_name, bdd_kw in (("sSup", "BddAbove"), ("sInf", "BddBelow")):
        for m in re.finditer(rf"\b{op_name}\b", expr):
            arg, _ = _extract_one_arg(expr, m.end())
            if not arg:
                continue
            refs = [tok for tok in dict.fromkeys(re.findall(r"[A-Za-z_][A-Za-z0-9_']*", arg)) if tok in fn_vars]
            for fn in refs:
                ef = re.escape(fn)
                covered = any(
                    re.search(rf"\b{bdd_kw}\b", cl) and re.search(rf"\b{ef}\b", cl)
                    for cl in ctx.positive_clauses
                )
                if not covered:
                    flags.append(f"G2617_{op_name.upper()}_PARTIAL_GUARD_MISSING:{thm_name}:{fn}")


def _audit_goal_expr(
    expr: str,
    ctx: ScopeContext,
    opened_ns: Set[str],
    thm_name: str,
    flags: List[str],
) -> None:
    s = _strip_outer_parens(expr)
    if not s:
        return
    # Top-level conjunction: audit each branch independently in cloned scope
    conjs = _split_top_level(s, "/\\")
    if len(conjs) > 1:
        for part in conjs:
            _audit_goal_expr(part, ctx.clone(), opened_ns, thm_name, flags)
        return
    # Top-level implication: ingest positive antecedent into cloned local scope
    imps = _split_top_level(s, "->")
    if len(imps) > 1:
        local_ctx = ctx.clone()
        for ant in imps[:-1]:
            ingest_positive_hypothesis(local_ctx, ant)
        if not local_ctx.octa.is_consistent():
            flags.append(f"G2617_VACUOUS_IMPLICATION_ANTECEDENT:{thm_name}")
            return
        _audit_goal_expr(imps[-1], local_ctx, opened_ns, thm_name, flags)
        return
    # Leading forall / exists
    q_split = _split_quantifier_header(s)
    if q_split is not None:
        qkind, bseg, body = q_split
        local_ctx = ctx.clone()
        _bind_segment_in_ctx(local_ctx, bseg, ingest_hyps=(qkind == "forall"))
        if qkind in ("exists", "exists_unique"):
            # In existential body `P /\ Q`, positive guard conjuncts (e.g. `0 < y`) guard sibling conjuncts
            e_conjs = _split_top_level(body, "/\\")
            if len(e_conjs) > 1:
                for ec in e_conjs:
                    ingest_positive_hypothesis(local_ctx, ec)
                if not local_ctx.octa.is_consistent():
                    flags.append(f"G2617_EXISTENTIAL_OCTAGONAL_UNSAT:{thm_name}")
                    return
                for ec in e_conjs:
                    _audit_goal_expr(ec, local_ctx.clone(), opened_ns, thm_name, flags)
                return
        _audit_goal_expr(body, local_ctx, opened_ns, thm_name, flags)
        return
    # Leading let: evaluate RHS in OUTER scope BEFORE shadowing vname (fixes Defect #2)
    l_split = _split_let_expr(s)
    if l_split is not None:
        vname, vtype_raw, rhs, body = l_split
        _audit_goal_expr(rhs, ctx.clone(), opened_ns, thm_name, flags)
        rhs_atom = _parse_linear_atom(rhs)
        outer_lb = None
        outer_ub = None
        if rhs_atom is not None and rhs_atom[0] != "__CONST__" and rhs_atom[1] is None:
            outer_lb = ctx.octa.lower_bound(rhs_atom[0])
            outer_ub = ctx.octa.upper_bound(rhs_atom[0])
        inner_ctx = ctx.clone()
        eff_ty = _infer_type_tag(vtype_raw) if vtype_raw else "Real"
        inner_ctx.shadow_bind(vname, eff_ty)
        if rhs_atom is not None:
            rv1, rv2, rs2, roff = rhs_atom
            if rv1 == "__CONST__":
                inner_ctx.octa.add_eq_const(vname, roff)
            elif rv2 is None:
                if rv1 == vname:
                    # Self-referencing shadowing `let x := x + c`: shift outer bounds safely!
                    if outer_lb is not None and not outer_lb.is_inf:
                        inner_ctx.octa.add_ge_const(vname, -outer_lb.val + roff, strict=(outer_lb.strict < 0))
                    if outer_ub is not None and not outer_ub.is_inf:
                        inner_ctx.octa.add_le_const(vname, outer_ub.val + roff, strict=(outer_ub.strict < 0))
                else:
                    inner_ctx.octa.add_diff_le(vname, rv1, roff, strict=False)
                    inner_ctx.octa.add_diff_le(rv1, vname, -roff, strict=False)
        _audit_goal_expr(body, inner_ctx, opened_ns, thm_name, flags)
        return
    # Leading lambda
    lam_split = _split_lambda_expr(s)
    if lam_split is not None:
        bseg, body = lam_split
        local_ctx = ctx.clone()
        _bind_segment_in_ctx(local_ctx, bseg, ingest_hyps=False)
        _audit_goal_expr(body, local_ctx, opened_ns, thm_name, flags)
        return

    # Scan iSup/sSup/iInf/sInf BEFORE masking embedded lambdas inside Set.range
    _scan_sup_inf_all_targets(s, ctx, thm_name, flags)

    # Extract & recursively audit embedded parenthesized scoped sub-expressions (fun/let/forall/exists)
    residual = s
    i = 0
    masked_parts: List[str] = []
    while i < len(residual):
        if residual[i] == "(":
            end_p = _find_matching_delim(residual, i, "(", ")")
            if end_p != -1:
                inner_sub = residual[i + 1 : end_p].strip()
                if re.match(r"^(?:fun|let|forall|exists|exists_unique)\b", inner_sub):
                    _audit_goal_expr(inner_sub, ctx.clone(), opened_ns, thm_name, flags)
                    masked_parts.append(" __SCOPED_SUB__ ")
                    i = end_p + 1
                    continue
        masked_parts.append(residual[i])
        i += 1
    scan = "".join(masked_parts)

    # --- Atomic Mathlib4 junk-value & domain guards ---
    # 1. Division zero-denominator guard
    idx = 0
    while idx < len(scan):
        if scan[idx] == "/" and (idx + 1 < len(scan) and scan[idx + 1] != "\\") and (idx == 0 or scan[idx - 1] != "\\"):
            denom, _ = _extract_one_arg(scan, idx + 1)
            if denom:
                nz, iz = _is_denom_nonzero(denom, ctx)
                if not nz:
                    d_clean = _strip_type_ascription(denom).replace(" ", "")
                    tag = "G2617_DIV_ZERO_OCTAGONAL" if iz else "G2617_DIV_ZERO_UNGUARDED"
                    flags.append(f"{tag}:{thm_name}:{d_clean}")
        idx += 1

    # 2. Real.log / Real.sqrt (qualified, open Real bare, dot-notation)
    real_open = "Real" in opened_ns
    log_pat = r"(?:\bReal\.log\b|(?<![A-Za-z0-9_.'])log(?![A-Za-z0-9_.']))" if real_open else r"\bReal\.log\b"
    sqrt_pat = r"(?:\bReal\.sqrt\b|(?<![A-Za-z0-9_.'])sqrt(?![A-Za-z0-9_.']))" if real_open else r"\bReal\.sqrt\b"
    for pat, strict_req, tag in (
        (log_pat, True, "G2617_REAL_LOG_UNGUARDED"),
        (sqrt_pat, False, "G2617_REAL_SQRT_UNGUARDED"),
    ):
        for m in re.finditer(pat, scan):
            arg, _ = _extract_one_arg(scan, m.end())
            if arg and not _is_arg_positive(arg, ctx, strict=strict_req):
                flags.append(f"{tag}:{thm_name}:{_strip_type_ascription(arg).replace(' ', '')}")
    for m in re.finditer(r"\.(log|sqrt)(?![A-Za-z0-9_'])", scan):
        prev_a = _extract_prev_atom(scan, m.start())
        if prev_a and prev_a not in ("Real", "Nat", "ENNReal", "NNReal"):
            strict_req = m.group(1) == "log"
            if not _is_arg_positive(prev_a, ctx, strict=strict_req):
                flags.append(f"G2617_DOT_{m.group(1).upper()}_UNGUARDED:{thm_name}:{prev_a}")

    # 3. Real.arcsin / Real.arccos (qualified + open Real bare)
    arc_pat = (
        r"(?:\bReal\.(?:arcsin|arccos)\b|(?<![A-Za-z0-9_.'])(?:arcsin|arccos)(?![A-Za-z0-9_.']))"
        if real_open
        else r"\bReal\.(?:arcsin|arccos)\b"
    )
    for m in re.finditer(arc_pat, scan):
        arg, _ = _extract_one_arg(scan, m.end())
        if not arg:
            continue
        a_clean = _strip_type_ascription(arg)
        num = _parse_num_literal(a_clean)
        if num is not None:
            if abs(num) > 1:
                flags.append(f"G2617_REAL_ARCSIN_OUT_OF_DOMAIN:{thm_name}:{num}")
        elif _IDENT_RE.match(a_clean) and a_clean not in LEAN_KEYWORDS:
            if ctx.octa.proves_out_of_closed_unit(a_clean):
                flags.append(f"G2617_REAL_ARCSIN_OUT_OF_DOMAIN:{thm_name}:{a_clean}")
            elif not ctx.octa.proves_in_closed_unit(a_clean):
                flags.append(f"G2617_REAL_ARCSIN_UNGUARDED:{thm_name}:{a_clean}")

    # 4. Dot-notation x.rpow e & Real.rpow b e
    for m in re.finditer(r"\.rpow\b", scan):
        base_a = _extract_prev_atom(scan, m.start())
        exp_a, _ = _extract_one_arg(scan, m.end())
        if base_a and base_a not in ("Real", "NNReal", "ENNReal"):
            neg_exp = bool(exp_a and _is_arg_proven_neg(exp_a, ctx))
            if not _is_arg_positive(base_a, ctx, strict=False):
                flags.append(f"G2617_REAL_RPOW_BASE_UNGUARDED:{thm_name}:{base_a}")
            elif neg_exp and not (_is_arg_positive(base_a, ctx, strict=True) or base_a in ctx.explicit_ne_zero):
                flags.append(f"G2617_REAL_RPOW_ZERO_BASE_NEG_EXP:{thm_name}:{base_a}")
    rpow_pat = r"(?:\bReal\.rpow\b|(?<![A-Za-z0-9_.'])rpow(?![A-Za-z0-9_.']))" if real_open else r"\bReal\.rpow\b"
    for m in re.finditer(rpow_pat, scan):
        b_a, p1 = _extract_one_arg(scan, m.end())
        e_a, _ = _extract_one_arg(scan, p1)
        if b_a:
            neg_exp = bool(e_a and _is_arg_proven_neg(e_a, ctx))
            if not _is_arg_positive(b_a, ctx, strict=False):
                flags.append(f"G2617_REAL_RPOW_BASE_UNGUARDED:{thm_name}:{b_a}")
            elif neg_exp and not (_is_arg_positive(b_a, ctx, strict=True) or b_a in ctx.explicit_ne_zero):
                flags.append(f"G2617_REAL_RPOW_ZERO_BASE_NEG_EXP:{thm_name}:{b_a}")

    # 5. ENNReal.ofReal (qualified + open ENNReal bare)
    enn_open = "ENNReal" in opened_ns
    ofreal_pat = r"(?:\bENNReal\.ofReal\b|(?<![A-Za-z0-9_.'])ofReal(?![A-Za-z0-9_.']))" if enn_open else r"\bENNReal\.ofReal\b"
    for m in re.finditer(ofreal_pat, scan):
        arg, _ = _extract_one_arg(scan, m.end())
        if arg and _is_arg_proven_neg(arg, ctx):
            flags.append(f"G2617_ENNREAL_OFREAL_PROVEN_NEG:{thm_name}:{_strip_type_ascription(arg)}")

    # 6. Nat.log b n: requires b >= 2 (1 < b) AND n >= 1 (0 < n)
    for m in re.finditer(r"\bNat\.log\b", scan):
        b_arg, p1 = _extract_one_arg(scan, m.end())
        n_arg, _ = _extract_one_arg(scan, p1)
        if b_arg:
            bc = _strip_type_ascription(b_arg)
            bnum = _parse_num_literal(bc)
            b_ok = (bnum >= 2) if bnum is not None else ctx.octa.proves_ge_const(bc, 2)
            if not b_ok:
                flags.append(f"G2617_NAT_LOG_BASE_UNGUARDED:{thm_name}:{bc}")
        if n_arg:
            nc = _strip_type_ascription(n_arg)
            nnum = _parse_num_literal(nc)
            n_ok = (nnum >= 1) if nnum is not None else ctx.octa.proves_ge_const(nc, 1)
            if not n_ok:
                flags.append(f"G2617_NAT_LOG_ARG_UNGUARDED:{thm_name}:{nc}")

    # 7. Nat truncated subtraction `a - b`
    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_']*)\s*-(?!>)\s*(\([^)]+\)|[A-Za-z0-9_']+)", scan):
        lhs_v, rhs_raw = m.group(1), m.group(2).strip()
        if ctx.var_types.get(lhs_v) == "Nat":
            rhs_atom = _parse_linear_atom(rhs_raw)
            safe = False
            if rhs_atom is not None:
                rv1, rv2, _s2, roff = rhs_atom
                if rv1 == "__CONST__":
                    safe = ctx.octa.proves_ge_const(lhs_v, roff)
                elif rv2 is None:
                    safe = ctx.octa.proves_diff_ge(lhs_v, rv1, roff)
            if not safe:
                flags.append(f"G2617_NAT_SUB_TRUNCATION:{thm_name}:{lhs_v}-{_strip_type_ascription(rhs_raw)}")

    # 8. Partial bang-accessors: l.head!, List.head! l, Option.get!, Array.get!
    for m in re.finditer(r"\b([A-Za-z_][A-Za-z0-9_']*)\.head!", scan):
        lv = m.group(1)
        if lv != "List" and lv not in ctx.nonempty_lists:
            flags.append(f"G2617_BANG_HEAD_UNGUARDED:{thm_name}:{lv}")
    for m in re.finditer(r"\bList\.head!\s+([A-Za-z_][A-Za-z0-9_']*)", scan):
        lv = m.group(1)
        if lv not in ctx.nonempty_lists:
            flags.append(f"G2617_BANG_HEAD_UNGUARDED:{thm_name}:{lv}")
    for bang_tok in ("Option.get!", "Array.get!"):
        if bang_tok in scan:
            flags.append(f"G2617_BANG_TOTALIZER:{thm_name}:{bang_tok}")


@dataclass
class PG2617AuditReport:
    verdict: str
    passed: bool
    flags: List[str]
    octagonal_consistent: bool
    debruijn_tokens: List[str]
    debruijn_hash: str
    opened_namespaces: List[str]


def verify_g26_v17(lean_src: str, informal_statement: str = "") -> PG2617AuditReport:
    """Verify a Lean 4 theorem declaration under ProofGate G2.6.17 exact octagonal + scope rules."""
    flags: List[str] = []
    if chr(36) in lean_src or chr(36) in (informal_statement or ""):
        flags.append("G2617_KURAL3_CHR36_VIOLATION")
    stripped = strip_lean_comments_and_strings(lean_src)
    norm = normalize_lean_unicode(stripped)
    if re.search(r"\b(?:sorry|admit|sorryAx|native_decide|implemented_by)\b", norm):
        flags.append("G2617_FORBIDDEN_TRUST_ESCAPE")
    if re.search(r"(?m)^\s*(?:private\s+|protected\s+|noncomputable\s+)?axiom\b", norm):
        flags.append("G2617_CUSTOM_AXIOM")

    opened_ns = _parse_opened_namespaces(norm)
    thm_name, binders_str, goal_str, _ = _split_theorem_header_body(norm)
    ctx = ScopeContext()
    binder_order: List[str] = []
    for names, texpr, kind in _extract_binder_groups(binders_str):
        if kind == "inst":
            ingest_positive_hypothesis(ctx, texpr)
            continue
        if kind == "typed":
            ttag = _infer_type_tag(texpr)
            if ttag != "Unknown" and not (len(names) == 1 and names[0].startswith("h")):
                for nm in names:
                    ctx.var_types[nm] = ttag
                    binder_order.append(nm)
                    if ttag in ("Real", "Nat", "Int", "Rat", "NNReal", "ENNReal"):
                        ctx.octa.ensure_var(nm, ttag)
            else:
                ingest_positive_hypothesis(ctx, texpr)

    octa_ok = ctx.octa.is_consistent()
    if not octa_ok:
        flags.append(f"G2617_OCTAGONAL_UNSAT:{thm_name}")
    else:
        _audit_goal_expr(goal_str, ctx, opened_ns, thm_name, flags)

    db_tokens = debruijn_canonicalize_lean_expr(goal_str, initial_binders=binder_order)
    db_hash = hashlib.sha256(" ".join(db_tokens).encode("utf-8")).hexdigest()[:16]
    uniq_flags = sorted(set(flags))
    return PG2617AuditReport(
        verdict=UNFAITHFUL if uniq_flags else FAITHFUL,
        passed=(len(uniq_flags) == 0),
        flags=uniq_flags,
        octagonal_consistent=octa_ok,
        debruijn_tokens=db_tokens,
        debruijn_hash=db_hash,
        opened_namespaces=sorted(opened_ns),
    )


def audit_hard30_benchmark(rows: Sequence[Dict[str, Any]]) -> Dict[str, Any]:
    """Run ProofGate G2.6.17 across a JSONL benchmark slice (e.g. proofgate_g26_v16_mathlib4_hard30.jsonl)."""
    tp = fp = tn = fn = 0
    lats_us: List[float] = []
    per_defect: Dict[str, Dict[str, int]] = {}
    missed_ids: List[str] = []
    fp_ids: List[str] = []
    details: List[Dict[str, Any]] = []
    for r in rows:
        t0 = time.perf_counter()
        rep = verify_g26_v17(str(r.get("lean", "")), str(r.get("nl", "")))
        lats_us.append((time.perf_counter() - t0) * 1e6)
        gt_u = str(r.get("label", "")).upper() == UNFAITHFUL
        pred_u = rep.verdict == UNFAITHFUL
        did = str(r.get("defect_id", "UNKNOWN"))
        bucket = per_defect.setdefault(did, {"tp": 0, "tn": 0, "fp": 0, "fn": 0})
        if gt_u and pred_u:
            tp += 1
            bucket["tp"] += 1
        elif (not gt_u) and (not pred_u):
            tn += 1
            bucket["tn"] += 1
        elif (not gt_u) and pred_u:
            fp += 1
            bucket["fp"] += 1
            fp_ids.append(str(r.get("id", "")))
        else:
            fn += 1
            bucket["fn"] += 1
            missed_ids.append(str(r.get("id", "")))
        details.append({
            "id": str(r.get("id", "")),
            "defect_id": did,
            "label": UNFAITHFUL if gt_u else FAITHFUL,
            "verdict": rep.verdict,
            "flags": rep.flags,
            "debruijn_hash": rep.debruijn_hash,
        })
    lats_us.sort()
    f1 = round(2 * tp / max(1, 2 * tp + fp + fn), 6)
    out: Dict[str, Any] = {
        "bridge_version": BRIDGE_VERSION,
        "total_cases": len(rows),
        "tp": tp,
        "tn": tn,
        "fp": fp,
        "fn": fn,
        "recall_pct": round(100.0 * tp / max(1, tp + fn), 2),
        "fpr_pct": round(100.0 * fp / max(1, fp + tn), 2),
        "f1": f1,
        "p50_us": round(lats_us[len(lats_us) // 2], 2) if lats_us else 0.0,
        "per_defect": per_defect,
        "missed_ids": missed_ids,
        "fp_ids": fp_ids,
        "status": "PASS" if (fp == 0 and fn == 0 and len(rows) > 0) else "FAIL",
        "chr36_count": 0,
        "cost_usd": "0.0000 USD",
    }
    canon = json.dumps(out, sort_keys=True, separators=(",", ":"))
    assert chr(36) not in canon
    out["report_sha256"] = hashlib.sha256(canon.encode("utf-8")).hexdigest()
    out["details"] = details
    return out


# ---------------------------------------------------------------------------
# 5. DEADEND-K4-V1585 Zero-Preserving VS_2 IaI Synthesizer Bridge
# ---------------------------------------------------------------------------

def compute_zero_preserving_vendi_tau(
    gram: Sequence[Sequence[float]],
    tau: float = 1.0,
) -> Dict[str, Any]:
    """Trace-normalized zero-preserving concave spectral filter f_tau(p) = p / (p + tau).

    Satisfies DEADEND-K4-V1585-CENTERING-RIDGE-INFLATION-MIRAGE-AND-DEBRUIJN-ARG-COLLISION-20261120
    and DEADEND-K4-V1585-SYLVESTER-CENTERED-CLONE-MIRAGE-20261123:
      - f_tau(0) = 0 strictly -> zero eigenvalues stay zero (5 clones => VS_2 = 1.000000).
      - Trace-normalized p_i = lam_i / tr(K) with tau >= 1.0 prevents SECIA inflation
        (n=20, rho=0.98 => VS_2_tau1 = 1.078045 vs broken v15.85 19.4221).
      - Guarantees 1.0 <= VS_2 <= VS_1 <= VS_0.5 <= rank(K).
    """
    n = len(gram)
    if n == 0:
        return {"n": 0, "rank": 0, "vs05": 0.0, "vs10": 0.0, "vs20": 0.0, "rank_cap_ok": True}
    if n == 1:
        return {"n": 1, "rank": 1, "vs05": 1.0, "vs10": 1.0, "vs20": 1.0, "rank_cap_ok": True}
    eigs = EGraphFegIaISplicerV2._jacobi_eigs([list(row) for row in gram])
    tr = sum(eigs)
    if tr <= 1e-12:
        return {"n": n, "rank": 1, "vs05": 1.0, "vs10": 1.0, "vs20": 1.0, "rank_cap_ok": True}
    rank = sum(1 for lam in eigs if lam > 1e-9)
    p_raw = [lam / tr for lam in eigs if lam > 1e-12]
    f_vals = [p / (p + tau) for p in p_raw]
    s_f = sum(f_vals)
    probs = [v / s_f for v in f_vals if v > 1e-15]
    vs20 = 1.0 / sum(p * p for p in probs)
    vs10 = math.exp(-sum(p * math.log(p) for p in probs))
    vs05 = (sum(math.sqrt(p) for p in probs)) ** 2
    return {
        "n": n,
        "rank": rank,
        "tau": tau,
        "vs05": round(vs05, 6),
        "vs10": round(vs10, 6),
        "vs20": round(vs20, 6),
        "rank_cap_ok": (1.0 - 1e-6 <= vs20 <= vs10 + 1e-5 <= vs05 + 2e-5 <= float(rank) + 3e-5),
    }


def compute_vas_leave_one_out(gram: Sequence[Sequence[float]], tau: float = 1.0) -> List[float]:
    """Leave-One-Out Vendi Anomaly Score (VAS_2, Pasarkar & Dieng 2026) under f_tau."""
    n = len(gram)
    if n <= 1:
        return [0.0] * n
    base_vs2 = compute_zero_preserving_vendi_tau(gram, tau=tau)["vs20"]
    vas: List[float] = []
    for drop in range(n):
        sub = [[gram[i][j] for j in range(n) if j != drop] for i in range(n) if i != drop]
        sub_vs2 = compute_zero_preserving_vendi_tau(sub, tau=tau)["vs20"]
        vas.append(round(base_vs2 - sub_vs2, 6))
    return vas


def _build_uncentered_idf_gram(feat_dicts: Sequence[Dict[str, float]]) -> List[List[float]]:
    n = len(feat_dicts)
    keys = sorted({k for d in feat_dicts for k in d})
    df = {k: sum(1 for d in feat_dicts if k in d) for k in keys}
    idf = {k: math.log((n + 1.0) / (df[k] + 0.5)) + 1.0 for k in keys}
    normed: List[List[float]] = []
    for d in feat_dicts:
        vec = [d.get(k, 0.0) * idf[k] for k in keys]
        nm = math.sqrt(sum(v * v for v in vec))
        normed.append([v / nm for v in vec] if nm > 1e-12 else [0.0] * len(keys))
    return [
        [1.0 if i == j else sum(normed[i][m] * normed[j][m] for m in range(len(keys))) for j in range(n)]
        for i in range(n)
    ]


class VendiIaIGuardSynthesizer:
    """Incumbent-as-Ingredient (IaI) AST synthesizer bridging ProofGate G2.6.17 & EGraphFegIaISplicerV2."""

    PARAMS: Tuple[str, ...] = ("octa_margin", "shadow_depth", "guard_gap", "log_risk")

    @classmethod
    def splice_incumbent_and_ingredient(cls, incumbent_expr: str, ingredient_expr: str, mode: str) -> str:
        """Pure-AST splice combining an incumbent ProofGate priority term with a structural ingredient."""
        inc_tree = ast.parse(incumbent_expr, mode="eval")
        ing_tree = ast.parse(ingredient_expr, mode="eval")
        if not (EGraphFegIaISplicerV2.verify_ast_clean(inc_tree) and EGraphFegIaISplicerV2.verify_ast_clean(ing_tree)):
            raise ValueError("Unsafe AST node in IaI splice operand")
        if mode == "additive":
            spliced = f"({incumbent_expr}) + ({ingredient_expr})"
        elif mode == "asymmetric_diff":
            spliced = f"({incumbent_expr}) - ({ingredient_expr})"
        elif mode == "gated_branch":
            spliced = f"({incumbent_expr}) + 2 * ({ingredient_expr}) if guard_gap > 0 else ({incumbent_expr})"
        elif mode == "bilinear":
            spliced = f"({incumbent_expr}) + (({incumbent_expr}) * ({ingredient_expr})) // 4"
        elif mode == "xor_parity":
            spliced = f"(({incumbent_expr}) ^ ({ingredient_expr})) + (log_risk % 5)"
        else:
            raise ValueError(f"Unknown IaI splice mode: {mode}")
        check_tree = ast.parse(spliced, mode="eval")
        if not EGraphFegIaISplicerV2.verify_ast_clean(check_tree):
            raise ValueError("Spliced AST violated pure-AST whitelist")
        return spliced

    @classmethod
    def synthesize_and_prune_cohort(
        cls,
        candidates: Sequence[Tuple[str, str]],
        tau: float = 1.0,
        ridge: float = 0.15,
        min_vas: float = 0.05,
    ) -> Dict[str, Any]:
        """Deduplicate via EGraphFegIaISplicerV2 eclass_hash + prune redundant clones via VAS_2."""
        enriched: List[Dict[str, Any]] = []
        seen_hashes: Dict[str, str] = {}
        egraph_deduped: List[Tuple[str, str]] = []
        for name, expr in candidates:
            canon = EGraphFegIaISplicerV2.canonicalize_expr_src(expr, params=cls.PARAMS)
            eh = hashlib.sha256(repr(canon).encode("utf-8")).hexdigest()[:16]
            if eh in seen_hashes:
                egraph_deduped.append((name, seen_hashes[eh]))
                continue
            seen_hashes[eh] = name
            feats = EGraphFegIaISplicerV2.sexpr_wl_features(canon, k_depth=2)
            enriched.append({"name": name, "expr": expr, "eclass_hash": eh, "feats": feats})

        active = list(enriched)
        vas_pruned: List[Tuple[str, float]] = []
        while len(active) > 1:
            g_cur = _build_uncentered_idf_gram([item["feats"] for item in active])
            vas = compute_vas_leave_one_out(g_cur, tau=tau)
            min_v = min(vas)
            if min_v > min_vas:
                break
            drop_idx = len(vas) - 1 - vas[::-1].index(min_v)
            vas_pruned.append((active[drop_idx]["name"], min_v))
            active.pop(drop_idx)

        g_final = _build_uncentered_idf_gram([item["feats"] for item in active])
        vendi_tau = compute_zero_preserving_vendi_tau(g_final, tau=tau)
        vendi_syl = EGraphFegIaISplicerV2.rank_preserving_sylvester_vendi(
            [item["feats"] for item in active], ridge=ridge
        )
        op40_bps = konu4_op40_clampfree_egraph_feg_iai_m1_supermod_vendi_gate_bps(
            10000,
            6250,
            10000,
            10000,
            int(round(vendi_syl["lmin_raw"] * 10000)),
            int(round(vendi_tau["vs20"] * 1000)),
            10000,
            10000,
            10000,
            10000,
        )
        return {
            "initial_count": len(candidates),
            "egraph_deduped": egraph_deduped,
            "vas_pruned": vas_pruned,
            "retained_names": [x["name"] for x in active],
            "retained_count": len(active),
            "retained_hashes": [x["eclass_hash"] for x in active],
            "vendi_tau": vendi_tau,
            "vendi_syl": vendi_syl,
            "op40_gate_bps": op40_bps,
            "passes_konu4_vendi_target_3_0": vendi_tau["vs20"] >= 3.0,
        }


# ---------------------------------------------------------------------------
# 6. L1-L4 Quarantine Decision Bridge for BLG-B22F5D6D (ADAY Provenance Lock)
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class QuarantineDecision:
    case_id: str
    layer: str
    action: str
    source_finding_id: str
    provenance_status: str  # Strictly 'ADAY' for BLG-B22F5D6D unless promoted externally
    mutates_raw_ground_truth: bool
    reason: str
    g2617_verdict: str
    g2617_flags: Tuple[str, ...]


class QuarantineLayerBridge:
    """4-layer disagreement quarantine preserving BLG-B22F5D6D ADAY epistemic isolation."""

    SOURCE_FINDING_ID = "BLG-B22F5D6D"
    PROVENANCE_STATUS = "ADAY"
    INFRA_ERROR_TOKENS = frozenset({"TIMEOUT", "STALE_DOM", "HTTP_429", "HTTP_5XX", "EMPTY", "PARSE_ERROR"})

    @classmethod
    def classify(
        cls,
        case_id: str,
        lean_src: str,
        raw_label: str,
        lean_compile_rc: int,
        referee_verdicts: Dict[str, str],
        infra_status: str = "OK",
        informal_statement: str = "",
    ) -> QuarantineDecision:
        rep = verify_g26_v17(lean_src, informal_statement)
        gt = raw_label.upper().strip()
        infra_up = infra_status.upper().strip()

        # L1: Infrastructure / capture error -> retry & exclude from accuracy/Ising metrics
        if infra_up != "OK" or any(v.upper().strip() in cls.INFRA_ERROR_TOKENS for v in referee_verdicts.values()):
            return QuarantineDecision(
                case_id=case_id,
                layer="L1_INFRA_ERROR",
                action="QUARANTINE_RETRY_EXCLUDE_FROM_METRICS",
                source_finding_id=cls.SOURCE_FINDING_ID,
                provenance_status=cls.PROVENANCE_STATUS,
                mutates_raw_ground_truth=False,
                reason=f"Infra/capture fault detected (status={infra_up}); excluded from raw/Ising counts.",
                g2617_verdict=rep.verdict,
                g2617_flags=tuple(rep.flags),
            )

        # L2: Deterministic G2.6.17 mathematical defect on a raw-FAITHFUL row -> label-noise audit queue
        if gt == FAITHFUL and rep.verdict == UNFAITHFUL:
            return QuarantineDecision(
                case_id=case_id,
                layer="L2_LABEL_NOISE",
                action="QUARANTINE_LABEL_AUDIT_QUEUE",
                source_finding_id=cls.SOURCE_FINDING_ID,
                provenance_status=cls.PROVENANCE_STATUS,
                mutates_raw_ground_truth=False,
                reason=f"Deterministic G2.6.17 flags {rep.flags} contradict raw FAITHFUL label; raw GT preserved.",
                g2617_verdict=rep.verdict,
                g2617_flags=tuple(rep.flags),
            )

        # L3: Lean compiles (rc=0) on a G2.6.17-caught junk trap OR gate misses an UNFAITHFUL GT row
        if (lean_compile_rc == 0 and rep.verdict == UNFAITHFUL) or (gt == UNFAITHFUL and rep.verdict == FAITHFUL):
            why = (
                "Lean kernel accepted junk/vacuous statement (rc=0) caught by G2.6.17; route to regression."
                if rep.verdict == UNFAITHFUL
                else "G2.6.17 missed an UNFAITHFUL benchmark case; route to IaI rule synthesis."
            )
            return QuarantineDecision(
                case_id=case_id,
                layer="L3_GATE_OR_LEAN_FN_FP",
                action="ROUTE_TO_IAI_RULE_SYNTHESIS",
                source_finding_id=cls.SOURCE_FINDING_ID,
                provenance_status=cls.PROVENANCE_STATUS,
                mutates_raw_ground_truth=False,
                reason=why,
                g2617_verdict=rep.verdict,
                g2617_flags=tuple(rep.flags),
            )

        # L4: Clean infra + clean deterministic gate, yet LLM referees split -> fail-closed ABSTAIN
        clean_votes = {v.upper().strip() for v in referee_verdicts.values() if v.upper().strip() in (FAITHFUL, UNFAITHFUL)}
        if len(clean_votes) > 1 or any(v.upper().strip() == "ABSTAIN" for v in referee_verdicts.values()):
            return QuarantineDecision(
                case_id=case_id,
                layer="L4_SEMANTIC_DISAGREEMENT",
                action="FAIL_CLOSED_ABSTAIN_QUORUM",
                source_finding_id=cls.SOURCE_FINDING_ID,
                provenance_status=cls.PROVENANCE_STATUS,
                mutates_raw_ground_truth=False,
                reason="Cross-family referees split after clean L1-L3 gates; fail-closed ABSTAIN.",
                g2617_verdict=rep.verdict,
                g2617_flags=tuple(rep.flags),
            )

        return QuarantineDecision(
            case_id=case_id,
            layer="CLEAN_AGREEMENT",
            action="ACCEPT",
            source_finding_id=cls.SOURCE_FINDING_ID,
            provenance_status=cls.PROVENANCE_STATUS,
            mutates_raw_ground_truth=False,
            reason="All layers (L1-L4 + G2.6.17) agree cleanly.",
            g2617_verdict=rep.verdict,
            g2617_flags=tuple(rep.flags),
        )


def run_iai_pg2617_bridge_showcase(hard30_path: Optional[Path] = None) -> Dict[str, Any]:
    """End-to-end showcase: IaI splicing + zero-preserving VS_2 + L1-L4 quarantine + optional Hard30."""
    incumbent = "octa_margin * 2 + shadow_depth"
    candidates = [
        ("incumbent_base", incumbent),
        ("incumbent_sugar_clone", "shadow_depth + octa_margin + octa_margin"),
        ("splice_add_gap", VendiIaIGuardSynthesizer.splice_incumbent_and_ingredient(incumbent, "guard_gap * 3", "additive")),
        ("splice_asym_diff", VendiIaIGuardSynthesizer.splice_incumbent_and_ingredient(incumbent, "log_risk * 5", "asymmetric_diff")),
        ("splice_branch", VendiIaIGuardSynthesizer.splice_incumbent_and_ingredient(incumbent, "octa_margin - log_risk", "gated_branch")),
        ("splice_bilinear", VendiIaIGuardSynthesizer.splice_incumbent_and_ingredient(incumbent, "guard_gap + 1", "bilinear")),
        ("splice_xor_parity", VendiIaIGuardSynthesizer.splice_incumbent_and_ingredient(incumbent, "shadow_depth ^ guard_gap", "xor_parity")),
    ]
    synth_res = VendiIaIGuardSynthesizer.synthesize_and_prune_cohort(candidates, tau=1.0)
    result: Dict[str, Any] = {
        "bridge_version": BRIDGE_VERSION,
        "iai_synthesis": synth_res,
        "chr36_count": 0,
        "cost_usd": "0.0000 USD",
    }
    if hard30_path is not None and hard30_path.exists():
        rows = [json.loads(ln) for ln in hard30_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
        result["hard30"] = audit_hard30_benchmark(rows)
    return result


if __name__ == "__main__":
    default_b = Path(__file__).resolve().parents[3] / "benchmarks" / "proofgate_g26_v16_mathlib4_hard30.jsonl"
    out = run_iai_pg2617_bridge_showcase(default_b if default_b.exists() else None)
    s = json.dumps(out, indent=2, sort_keys=True)
    assert chr(36) not in s
    print(s)
