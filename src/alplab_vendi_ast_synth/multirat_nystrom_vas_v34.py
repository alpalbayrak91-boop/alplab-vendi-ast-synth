#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v3.4.0: Multivariate Fraction-Field Canonicalization (Q(x_1,...,x_k)),
Domain-Guarded Removable-Singularity AST Compression, Linear-Time O(N*r^2 + r^3) Adaptive Spectral
VAS_q & Exact Finite-N LOO VS_2 (Pasarkar & Dieng 2026, arXiv:2611.12871), and Kleene-Monadic
Post-Body PG17 SQL-3VL Transpiler.

Work Item: IS-K4-MULTIRAT-NYSTROM-VAS-VERON-SHIELD-V34-20261126 | Topic: KONU-4-ONCU-ARGE-VITRIN
Builds on: BLG-BF595DAC, BLG-DC5842AF, BLG-DCA85F47,
           DEADEND-K4-V32-LINEAR-EQSAT-RAT6TRUNC-PG17NULLCLAMP-20261126
Literature:
  - VAS: Pasarkar & Dieng, 09 Nov 2026 (https://arxiv.org/html/2611.12871)
  - Truncated / Nystrom Vendi & FKEA: Ospanov et al., 2024 (https://arxiv.org/html/2410.21719v1, https://arxiv.org/html/2407.02961v2)
  - DivAlgo: Jangra et al., Oct 2026 (https://arxiv.org/html/2610.19157)
  - Two-Stage AST Structural Operator: Apr 2026 (https://arxiv.org/html/2604.16420)
  - CreativeDC: Nguyen & Singla, Jun 2026 (https://arxiv.org/html/2512.23601v2)
  - E-Graphs Modulo Theories: Zucker, Apr 2025 (https://arxiv.org/html/2504.14340v1)
KURAL-3 compliant: 0 chr(36), USD only.
"""
from __future__ import annotations

import ast
import copy
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import inspect
import json
import math
import pathlib
import random
import sys
import time
from typing import Any, Callable, Dict, List, Mapping, Optional, Sequence, Set, Tuple
from urllib.parse import parse_qs, urlparse

if __package__:
    from ._evomem_vas_core_v32 import (
        ANCHOR_TRUNK_CODE_V32,
        CLOUDRUN_MAX_BODY_BYTES_V32,
        MAX_DAG_ENODES_V32,
        REQUIRED_VERON_PARAMS_V32,
        STRICT_CSP3_HEADERS_V32,
        check_candidate_ast_safety_v32,
        compile_pure_veron_fn_v32,
        jcs_canonical_bytes_v32,
        jcs_domain_sha256_hex_v32,
    )
    from . import evomem_vas_eqsat_v32 as _v32
    from . import ruler_cegis_pcat_v33 as _v33
else:
    _here = pathlib.Path(__file__).resolve().parent
    if str(_here) not in sys.path:
        sys.path.insert(0, str(_here))
    from _evomem_vas_core_v32 import (  # type: ignore
        ANCHOR_TRUNK_CODE_V32,
        CLOUDRUN_MAX_BODY_BYTES_V32,
        MAX_DAG_ENODES_V32,
        REQUIRED_VERON_PARAMS_V32,
        STRICT_CSP3_HEADERS_V32,
        check_candidate_ast_safety_v32,
        compile_pure_veron_fn_v32,
        jcs_canonical_bytes_v32,
        jcs_domain_sha256_hex_v32,
    )
    try:
        import evomem_vas_eqsat_v32 as _v32  # type: ignore
        import ruler_cegis_pcat_v33 as _v33  # type: ignore
    except ImportError:
        _v32 = None
        _v33 = None


def konu4_multirat_nystrom_vas_v34_gate_bps(
    multirat_canon_ok: Any,
    postbody_sql3vl_ok: Any,
    dual_vendi_min_milli: Any,
    nystrom_spearman_bps: Any,
    veron_vas_auroc_bps: Any,
) -> int:
    """5-arg strict-int Match-free pure-AST (0-Match/0-import/0-Call/0-Attribute/0-Try/0-loop/0-chr36)
    clamp-free fail-closed supermodular certification gate in [-30000..9120] bps.
    Exact Pure-Init Lean 4.36.0 parity with konu4MultiratNystromVasV34GateBps.
    """
    z = 0
    if (
        multirat_canon_ok is None
        or postbody_sql3vl_ok is None
        or dual_vendi_min_milli is None
        or nystrom_spearman_bps is None
        or veron_vas_auroc_bps is None
        or multirat_canon_ok is True
        or multirat_canon_ok is False
        or postbody_sql3vl_ok is True
        or postbody_sql3vl_ok is False
        or dual_vendi_min_milli is True
        or dual_vendi_min_milli is False
        or nystrom_spearman_bps is True
        or nystrom_spearman_bps is False
        or veron_vas_auroc_bps is True
        or veron_vas_auroc_bps is False
        or (multirat_canon_ok * z) is not z
        or (postbody_sql3vl_ok * z) is not z
        or (dual_vendi_min_milli * z) is not z
        or (nystrom_spearman_bps * z) is not z
        or (veron_vas_auroc_bps * z) is not z
    ):
        return -30000
    if (
        multirat_canon_ok < 0
        or multirat_canon_ok > 1
        or postbody_sql3vl_ok < 0
        or postbody_sql3vl_ok > 1
        or dual_vendi_min_milli < 0
        or dual_vendi_min_milli > 10000
        or nystrom_spearman_bps < 0
        or nystrom_spearman_bps > 10000
        or veron_vas_auroc_bps < 0
        or veron_vas_auroc_bps > 10000
    ):
        return -29000
    if (
        multirat_canon_ok != 1
        or postbody_sql3vl_ok != 1
        or dual_vendi_min_milli < 3000
        or nystrom_spearman_bps < 9800
        or veron_vas_auroc_bps < 9500
    ):
        return -26000
    u1 = (dual_vendi_min_milli - 3000) // 350
    u2 = (nystrom_spearman_bps - 9800) // 10
    u3 = (veron_vas_auroc_bps - 9500) // 25
    return 4200 + 40 * u1 + 42 * u2 + 44 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)


def _check_no_chr36_v34(text: str) -> None:
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: literal ASCII 36 detected.")


Monomial = Tuple[Tuple[str, int], ...]


def _norm_monom(pairs: Sequence[Tuple[str, int]]) -> Monomial:
    acc: Dict[str, int] = {}
    for v, e in pairs:
        if e != 0:
            acc[v] = acc.get(v, 0) + int(e)
    return tuple(sorted((v, e) for v, e in acc.items() if e > 0))


class SparseMultivariatePolyQ:
    """Exact multivariate polynomial in Q[x_1, ..., x_k] with graded-lexicographic normal form."""

    MAX_TERMS = 128
    MAX_DEGREE = 12

    def __init__(self, terms: Optional[Mapping[Monomial, Fraction]] = None) -> None:
        clean: Dict[Monomial, Fraction] = {}
        if terms:
            for m, c in terms.items():
                fc = c if isinstance(c, Fraction) else Fraction(c)
                if fc != 0:
                    nm = _norm_monom(m)
                    tot = sum(e for _, e in nm)
                    if tot > self.MAX_DEGREE:
                        raise ValueError("PG-V34-POLY_DEGREE_EXCEEDED")
                    val = clean.get(nm, Fraction(0, 1)) + fc
                    if val != 0:
                        clean[nm] = val
                    elif nm in clean:
                        del clean[nm]
        if len(clean) > self.MAX_TERMS:
            raise ValueError("PG-V34-POLY_TERMS_EXCEEDED")
        self.terms: Dict[Monomial, Fraction] = clean

    @classmethod
    def const(cls, c: int | float | Fraction) -> "SparseMultivariatePolyQ":
        if isinstance(c, Fraction):
            fc = c
        elif isinstance(c, int):
            fc = Fraction(c, 1)
        else:
            fv = float(c)
            if not math.isfinite(fv) or abs(fv) > 1.0e18:
                raise ValueError("Non-finite polynomial constant")
            fc = Fraction(str(fv)).limit_denominator(10**9)
        return cls({(): fc}) if fc != 0 else cls()

    @classmethod
    def var(cls, name: str) -> "SparseMultivariatePolyQ":
        return cls({((name, 1),): Fraction(1, 1)})

    def is_zero(self) -> bool:
        return len(self.terms) == 0

    def is_const(self) -> Optional[Fraction]:
        if not self.terms:
            return Fraction(0, 1)
        if len(self.terms) == 1 and () in self.terms:
            return self.terms[()]
        return None

    def vars_used(self) -> Tuple[str, ...]:
        vs: Set[str] = set()
        for m in self.terms:
            for v, _ in m:
                vs.add(v)
        return tuple(sorted(vs))

    def ordered_items(self) -> List[Tuple[Monomial, Fraction]]:
        vs = self.vars_used()

        def _sort_k(item: Tuple[Monomial, Fraction]) -> Tuple[Any, ...]:
            m = item[0]
            exp_map = dict(m)
            return (sum(e for _, e in m), tuple(exp_map.get(v, 0) for v in vs))

        return sorted(self.terms.items(), key=_sort_k, reverse=True)

    def leading_term(self) -> Tuple[Monomial, Fraction]:
        if not self.terms:
            return (), Fraction(0, 1)
        return self.ordered_items()[0]

    def leading_coeff(self) -> Fraction:
        return self.leading_term()[1]

    def monic(self) -> Tuple[Fraction, "SparseMultivariatePolyQ"]:
        if self.is_zero():
            return Fraction(0, 1), self
        lc = self.leading_coeff()
        return lc, SparseMultivariatePolyQ({m: c / lc for m, c in self.terms.items()})

    def __neg__(self) -> "SparseMultivariatePolyQ":
        return SparseMultivariatePolyQ({m: -c for m, c in self.terms.items()})

    def __add__(self, other: "SparseMultivariatePolyQ") -> "SparseMultivariatePolyQ":
        out = dict(self.terms)
        for m, c in other.terms.items():
            nv = out.get(m, Fraction(0, 1)) + c
            if nv == 0:
                out.pop(m, None)
            else:
                out[m] = nv
        return SparseMultivariatePolyQ(out)

    def __sub__(self, other: "SparseMultivariatePolyQ") -> "SparseMultivariatePolyQ":
        return self + (-other)

    def __mul__(self, other: "SparseMultivariatePolyQ") -> "SparseMultivariatePolyQ":
        if self.is_zero() or other.is_zero():
            return SparseMultivariatePolyQ()
        out: Dict[Monomial, Fraction] = {}
        for m1, c1 in self.terms.items():
            for m2, c2 in other.terms.items():
                nm = _norm_monom(m1 + m2)
                out[nm] = out.get(nm, Fraction(0, 1)) + c1 * c2
        return SparseMultivariatePolyQ(out)

    def pow_int(self, exp: int) -> "SparseMultivariatePolyQ":
        if exp < 0 or exp > self.MAX_DEGREE:
            raise ValueError("Unsupported polynomial exponent")
        res = SparseMultivariatePolyQ.const(1)
        base = self
        e = exp
        while e > 0:
            if e & 1:
                res = res * base
            e >>= 1
            if e > 0:
                base = base * base
        return res

    def __eq__(self, other: object) -> bool:
        return isinstance(other, SparseMultivariatePolyQ) and self.terms == other.terms

    def is_strictly_positive_on_nonneg_cone(self) -> bool:
        c0 = self.terms.get((), Fraction(0, 1))
        if c0 <= 0:
            return False
        for m, c in self.terms.items():
            if m == ():
                continue
            if c < 0:
                return False
        return True

    @staticmethod
    def _monom_div(m_num: Monomial, m_den: Monomial) -> Optional[Monomial]:
        d_num = dict(m_num)
        for v, e in m_den:
            if d_num.get(v, 0) < e:
                return None
            d_num[v] -= e
        return _norm_monom(list(d_num.items()))

    def divmod_exact(
        self, divisor: "SparseMultivariatePolyQ"
    ) -> Tuple["SparseMultivariatePolyQ", "SparseMultivariatePolyQ"]:
        if divisor.is_zero():
            raise ZeroDivisionError("Polynomial division by zero")
        all_vars = sorted(set(self.vars_used()) | set(divisor.vars_used()))

        def _lead_lex(p: SparseMultivariatePolyQ) -> Tuple[Monomial, Fraction]:
            def _sk(it: Tuple[Monomial, Fraction]) -> Tuple[int, ...]:
                em = dict(it[0])
                return tuple(em.get(v, 0) for v in all_vars)

            return max(p.terms.items(), key=_sk)

        lm_d, lc_d = _lead_lex(divisor)
        rem = SparseMultivariatePolyQ(self.terms)
        quot_terms: Dict[Monomial, Fraction] = {}
        rejected_terms: Dict[Monomial, Fraction] = {}
        steps = 0
        while not rem.is_zero() and steps < 256:
            steps += 1
            lm_r, lc_r = _lead_lex(rem)
            m_q = self._monom_div(lm_r, lm_d)
            if m_q is not None:
                c_q = lc_r / lc_d
                q_single = SparseMultivariatePolyQ({m_q: c_q})
                quot_terms[m_q] = quot_terms.get(m_q, Fraction(0, 1)) + c_q
                rem = rem - (q_single * divisor)
            else:
                rejected_terms[lm_r] = rejected_terms.get(lm_r, Fraction(0, 1)) + lc_r
                rem = rem - SparseMultivariatePolyQ({lm_r: lc_r})
        final_rem = rem + SparseMultivariatePolyQ(rejected_terms)
        return SparseMultivariatePolyQ(quot_terms), final_rem

    def exact_div(self, divisor: "SparseMultivariatePolyQ") -> Optional["SparseMultivariatePolyQ"]:
        if divisor.is_zero():
            return None
        if self.is_zero():
            return SparseMultivariatePolyQ()
        q, r = self.divmod_exact(divisor)
        if r.is_zero() and (q * divisor) == self:
            return q
        return None

    def monomial_gcd(self, other: "SparseMultivariatePolyQ") -> Monomial:
        if self.is_zero() or other.is_zero():
            return ()
        all_monoms = list(self.terms.keys()) + list(other.terms.keys())
        common_vars = set(dict(all_monoms[0]).keys())
        for m in all_monoms[1:]:
            common_vars &= set(dict(m).keys())
        if not common_vars:
            return ()
        out = []
        for v in sorted(common_vars):
            min_e = min(dict(m)[v] for m in all_monoms)
            if min_e > 0:
                out.append((v, min_e))
        return tuple(out)

    @classmethod
    def gcd_poly(cls, a: "SparseMultivariatePolyQ", b: "SparseMultivariatePolyQ") -> "SparseMultivariatePolyQ":
        if a.is_zero():
            return b.monic()[1] if not b.is_zero() else cls.const(1)
        if b.is_zero():
            return a.monic()[1]
        if a.is_const() is not None or b.is_const() is not None:
            return cls.const(1)

        mg = a.monomial_gcd(b)
        g_acc = cls({mg: Fraction(1, 1)}) if mg else cls.const(1)
        if mg:
            a = a.exact_div(g_acc) or a
            b = b.exact_div(g_acc) or b

        _, a_mon = a.monic()
        _, b_mon = b.monic()
        if a_mon == b_mon:
            return (g_acc * a_mon).monic()[1]
        if a.exact_div(b_mon) is not None:
            return (g_acc * b_mon).monic()[1]
        if b.exact_div(a_mon) is not None:
            return (g_acc * a_mon).monic()[1]

        vs = sorted(set(a.vars_used()) | set(b.vars_used()))
        if not vs:
            return g_acc.monic()[1]

        if len(vs) == 1:
            u, v = a_mon, b_mon
            while not v.is_zero():
                _, r = u.divmod_exact(v)
                u, v = v, r.monic()[1] if not r.is_zero() else r
            return (g_acc * u).monic()[1]

        main_v = vs[0]

        def _to_uni_coeffs(p: SparseMultivariatePolyQ, mv: str) -> Dict[int, SparseMultivariatePolyQ]:
            deg_map: Dict[int, Dict[Monomial, Fraction]] = {}
            for m, c in p.terms.items():
                md = dict(m)
                d_mv = md.pop(mv, 0)
                sub_m = _norm_monom(list(md.items()))
                cur_d = deg_map.setdefault(d_mv, {})
                cur_d[sub_m] = cur_d.get(sub_m, Fraction(0, 1)) + c
            out_c = {}
            for d, tmap in deg_map.items():
                sp = SparseMultivariatePolyQ(tmap)
                if not sp.is_zero():
                    out_c[d] = sp
            return out_c

        def _content_wrt(p: SparseMultivariatePolyQ, mv: str) -> SparseMultivariatePolyQ:
            cmap = _to_uni_coeffs(p, mv)
            coeffs = list(cmap.values())
            g_c = coeffs[0].monic()[1]
            for c_next in coeffs[1:]:
                g_c = cls.gcd_poly(g_c, c_next)
                if g_c.is_const() is not None:
                    return cls.const(1)
            return g_c.monic()[1]

        cont_a = _content_wrt(a_mon, main_v)
        cont_b = _content_wrt(b_mon, main_v)
        cont_g = cls.gcd_poly(cont_a, cont_b)
        prim_a = (a_mon.exact_div(cont_a) or a_mon).monic()[1]
        prim_b = (b_mon.exact_div(cont_b) or b_mon).monic()[1]

        def _deg_mv(p: SparseMultivariatePolyQ, mv: str) -> int:
            return max((dict(m).get(mv, 0) for m in p.terms), default=-1)

        def _lc_mv(p: SparseMultivariatePolyQ, mv: str) -> SparseMultivariatePolyQ:
            d = _deg_mv(p, mv)
            return _to_uni_coeffs(p, mv).get(d, cls.const(0))

        u_p, v_p = (prim_a, prim_b) if _deg_mv(prim_a, main_v) >= _deg_mv(prim_b, main_v) else (prim_b, prim_a)
        iters = 0
        while not v_p.is_zero() and _deg_mv(v_p, main_v) > 0 and iters < 16:
            iters += 1
            du = _deg_mv(u_p, main_v)
            dv = _deg_mv(v_p, main_v)
            if du < dv:
                u_p, v_p = v_p, u_p
                du, dv = dv, du
            lc_v = _lc_mv(v_p, main_v)
            scale = lc_v.pow_int(du - dv + 1)
            rem_p = u_p * scale
            step_guard = 0
            while not rem_p.is_zero() and _deg_mv(rem_p, main_v) >= dv and step_guard < 32:
                step_guard += 1
                dr = _deg_mv(rem_p, main_v)
                lc_r = _lc_mv(rem_p, main_v)
                q_c = lc_r.exact_div(lc_v)
                if q_c is None:
                    rem_p = rem_p * lc_v
                    lc_r = _lc_mv(rem_p, main_v)
                    q_c = lc_r.exact_div(lc_v)
                    if q_c is None:
                        break
                shift = cls({((main_v, dr - dv),): Fraction(1, 1)}) if dr > dv else cls.const(1)
                rem_p = rem_p - (q_c * shift * v_p)
            if rem_p.is_zero():
                u_p = v_p
                break
            c_rem = _content_wrt(rem_p, main_v)
            prim_rem = (rem_p.exact_div(c_rem) or rem_p).monic()[1]
            u_p, v_p = v_p, prim_rem
            if _deg_mv(v_p, main_v) == 0:
                u_p = cls.const(1)
                break

        prim_gcd = u_p.monic()[1]
        if prim_a.exact_div(prim_gcd) is None or prim_b.exact_div(prim_gcd) is None:
            prim_gcd = cls.const(1)
        return (g_acc * cont_g * prim_gcd).monic()[1]

    def canonical_signature(self) -> str:
        if self.is_zero():
            return "0"
        parts = []
        for m, c in self.ordered_items():
            m_str = "*".join(f"{v}^{e}" if e > 1 else v for v, e in m)
            c_str = f"{c.numerator}/{c.denominator}"
            parts.append(f"{c_str}*{m_str}" if m_str else c_str)
        return "+".join(parts)

    @staticmethod
    def _is_terminating_den(den: int) -> bool:
        d = abs(int(den))
        if d <= 0:
            return False
        while d % 2 == 0:
            d //= 2
        while d % 5 == 0:
            d //= 5
        return d == 1

    @classmethod
    def _frac_to_ast(cls, c: Fraction) -> ast.AST:
        n, d = c.numerator, c.denominator
        if d == 1 or cls._is_terminating_den(d):
            return ast.Constant(value=float(c))
        pos = ast.BinOp(left=ast.Constant(value=float(abs(n))), op=ast.Div(), right=ast.Constant(value=float(d)))
        return ast.UnaryOp(op=ast.USub(), operand=pos) if n < 0 else pos

    def to_ast(self) -> ast.AST:
        if self.is_zero():
            return ast.Constant(value=0.0)
        term_nodes: List[ast.AST] = []
        for m, c in self.ordered_items():
            if not m:
                term_nodes.append(self._frac_to_ast(c))
                continue
            factors: List[ast.AST] = []
            for v, e in m:
                v_node: ast.AST = ast.Name(id=v, ctx=ast.Load())
                if e > 1:
                    v_node = ast.BinOp(left=v_node, op=ast.Pow(), right=ast.Constant(value=e))
                factors.append(v_node)
            mon_ast = factors[0]
            for f_nxt in factors[1:]:
                mon_ast = ast.BinOp(left=mon_ast, op=ast.Mult(), right=f_nxt)
            if c == 1:
                term_nodes.append(mon_ast)
            elif c == -1:
                term_nodes.append(ast.UnaryOp(op=ast.USub(), operand=mon_ast))
            elif self._is_terminating_den(c.denominator):
                term_nodes.append(ast.BinOp(left=ast.Constant(value=float(c)), op=ast.Mult(), right=mon_ast))
            else:
                num_a = mon_ast if abs(c.numerator) == 1 else ast.BinOp(
                    left=ast.Constant(value=float(abs(c.numerator))), op=ast.Mult(), right=mon_ast
                )
                div_a = ast.BinOp(left=num_a, op=ast.Div(), right=ast.Constant(value=float(c.denominator)))
                term_nodes.append(ast.UnaryOp(op=ast.USub(), operand=div_a) if c.numerator < 0 else div_a)
        acc = term_nodes[0]
        for t_nxt in term_nodes[1:]:
            acc = ast.BinOp(left=acc, op=ast.Add(), right=t_nxt)
        return acc


@dataclass(frozen=True)
class CanonicalRatFuncQ:
    """Reduced canonical fraction P / Q in Q(x_1, ..., x_k) with monic Q and removable-singularity witness."""

    num: SparseMultivariatePolyQ
    den: SparseMultivariatePolyQ
    cancelled_factor: SparseMultivariatePolyQ

    @classmethod
    def from_fraction(
        cls,
        num: SparseMultivariatePolyQ,
        den: SparseMultivariatePolyQ,
        prev_cancelled: Optional[SparseMultivariatePolyQ] = None,
    ) -> "CanonicalRatFuncQ":
        if den.is_zero():
            raise ZeroDivisionError("Zero polynomial denominator")
        prev_c = prev_cancelled if prev_cancelled is not None else SparseMultivariatePolyQ.const(1)
        if num.is_zero():
            _, d_mon = den.monic()
            return cls(SparseMultivariatePolyQ(), SparseMultivariatePolyQ.const(1), (prev_c * d_mon).monic()[1])
        g = SparseMultivariatePolyQ.gcd_poly(num, den)
        n_red = num.exact_div(g) or num
        d_red = den.exact_div(g) or den
        lc_d, d_monic = d_red.monic()
        n_norm = SparseMultivariatePolyQ({m: c / lc_d for m, c in n_red.terms.items()})
        tot_cancelled = (prev_c * g).monic()[1]
        return cls(n_norm, d_monic, tot_cancelled)

    def __add__(self, other: "CanonicalRatFuncQ") -> "CanonicalRatFuncQ":
        return self.from_fraction(
            self.num * other.den + other.num * self.den,
            self.den * other.den,
            self.cancelled_factor * other.cancelled_factor,
        )

    def __sub__(self, other: "CanonicalRatFuncQ") -> "CanonicalRatFuncQ":
        return self.from_fraction(
            self.num * other.den - other.num * self.den,
            self.den * other.den,
            self.cancelled_factor * other.cancelled_factor,
        )

    def __mul__(self, other: "CanonicalRatFuncQ") -> "CanonicalRatFuncQ":
        return self.from_fraction(
            self.num * other.num,
            self.den * other.den,
            self.cancelled_factor * other.cancelled_factor,
        )

    def div_rat(self, other: "CanonicalRatFuncQ") -> "CanonicalRatFuncQ":
        if other.num.is_zero():
            raise ZeroDivisionError("Division by zero rational function")
        return self.from_fraction(
            self.num * other.den,
            self.den * other.num,
            self.cancelled_factor * other.cancelled_factor,
        )

    def is_total_domain_safe_cancellation(self) -> bool:
        if self.cancelled_factor.is_const() is not None:
            return True
        return self.cancelled_factor.is_strictly_positive_on_nonneg_cone()

    def algebraic_signature(self) -> str:
        return f"RAT:{self.num.canonical_signature()}//{self.den.canonical_signature()}"

    def algebraic_hash(self) -> str:
        return hashlib.sha256(self.algebraic_signature().encode("utf-8")).hexdigest()[:16]

    def to_domain_safe_ast(self, fallback_expr: Optional[ast.AST] = None) -> ast.AST:
        core: ast.AST
        if self.den.is_const() == Fraction(1, 1):
            core = self.num.to_ast()
        else:
            core = ast.BinOp(left=self.num.to_ast(), op=ast.Div(), right=self.den.to_ast())
        if self.is_total_domain_safe_cancellation() or fallback_expr is None:
            return core
        g_ast = self.cancelled_factor.to_ast()
        cond = ast.Compare(left=ast.Constant(value=0.0), ops=[ast.Eq()], comparators=[g_ast])
        return ast.IfExp(test=cond, body=fallback_expr, orelse=core)


class MultivariateRatSplicerV34:
    """AST-to-FractionField(Q[x_1,...,x_k]) analyzer, algebraic e-class canonizer, and
    positivity-certified rational Pade AST compressor (closes V33-D02).
    """

    @classmethod
    def try_extract_ratfunc(
        cls,
        node: ast.AST,
        env_rat: Optional[Mapping[str, CanonicalRatFuncQ]] = None,
    ) -> Optional[CanonicalRatFuncQ]:
        one = SparseMultivariatePolyQ.const(1)
        try:
            if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
                return CanonicalRatFuncQ.from_fraction(SparseMultivariatePolyQ.const(node.value), one)
            if isinstance(node, ast.Name):
                if env_rat is not None and node.id in env_rat:
                    return env_rat[node.id]
                return CanonicalRatFuncQ.from_fraction(SparseMultivariatePolyQ.var(node.id), one)
            if isinstance(node, ast.UnaryOp):
                sub = cls.try_extract_ratfunc(node.operand, env_rat)
                if sub is None:
                    return None
                if isinstance(node.op, ast.USub):
                    return CanonicalRatFuncQ(-sub.num, sub.den, sub.cancelled_factor)
                if isinstance(node.op, ast.UAdd):
                    return sub
                return None
            if isinstance(node, ast.BinOp):
                if isinstance(node.op, ast.Pow):
                    if (
                        isinstance(node.right, ast.Constant)
                        and isinstance(node.right.value, (int, float))
                        and not isinstance(node.right.value, bool)
                    ):
                        rv = float(node.right.value)
                        if rv == int(rv) and 0 <= int(rv) <= 8:
                            base = cls.try_extract_ratfunc(node.left, env_rat)
                            if base is None:
                                return None
                            e = int(rv)
                            return CanonicalRatFuncQ.from_fraction(
                                base.num.pow_int(e),
                                base.den.pow_int(e),
                                base.cancelled_factor.pow_int(max(1, e)) if e > 0 else one,
                            )
                    return None
                lhs = cls.try_extract_ratfunc(node.left, env_rat)
                rhs = cls.try_extract_ratfunc(node.right, env_rat)
                if lhs is None or rhs is None:
                    return None
                if isinstance(node.op, ast.Add):
                    return lhs + rhs
                if isinstance(node.op, ast.Sub):
                    return lhs - rhs
                if isinstance(node.op, ast.Mult):
                    return lhs * rhs
                if isinstance(node.op, ast.Div):
                    return lhs.div_rat(rhs)
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float" and len(node.args) == 1:
                return cls.try_extract_ratfunc(node.args[0], env_rat)
        except (ValueError, ZeroDivisionError):
            return None
        return None

    @classmethod
    def eclass_hash_v34(cls, source_code: str, entrypoint: str = "veron_dispatch_quote") -> str:
        compressed = cls.compress_ast_v34(source_code, guard_removable_singularities=False)
        try:
            expr_t = ast.parse(compressed, mode="eval")
            rf = cls.try_extract_ratfunc(expr_t.body)
            if rf is not None:
                return rf.algebraic_hash()
        except SyntaxError:
            pass
        try:
            mod = ast.parse(compressed)
            fns = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
            if fns:
                fn = fns.get(entrypoint) or next(iter(fns.values()))
                canon_params = {
                    a.arg: CanonicalRatFuncQ.from_fraction(
                        SparseMultivariatePolyQ.var(f"p{idx}"), SparseMultivariatePolyQ.const(1)
                    )
                    for idx, a in enumerate(fn.args.args)
                }
                env_r: Dict[str, CanonicalRatFuncQ] = dict(canon_params)
                pure_rat = True
                for st in fn.body:
                    if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                        continue
                    if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                        val_r = cls.try_extract_ratfunc(st.value, env_r)
                        if val_r is None:
                            pure_rat = False
                            break
                        env_r[st.targets[0].id] = val_r
                    elif isinstance(st, ast.Return) and st.value is not None:
                        ret_val = st.value
                        if (
                            isinstance(ret_val, ast.Call)
                            and isinstance(ret_val.func, ast.Name)
                            and ret_val.func.id == "max"
                            and len(ret_val.args) == 2
                            and isinstance(ret_val.args[1], ast.Call)
                            and isinstance(ret_val.args[1].func, ast.Name)
                            and ret_val.args[1].func.id == "min"
                            and len(ret_val.args[1].args) == 2
                        ):
                            ret_val = ret_val.args[1].args[1]
                        ret_r = cls.try_extract_ratfunc(ret_val, env_r)
                        if pure_rat and ret_r is not None:
                            return ret_r.algebraic_hash()
                        break
                    else:
                        pure_rat = False
                        break
        except Exception:
            pass
        if _v33 is not None:
            return _v33.RulerExactRatSplicerV33.eclass_hash(compressed, entrypoint=entrypoint)
        return hashlib.sha256(ast.dump(ast.parse(compressed)).encode("utf-8")).hexdigest()[:16]

    @classmethod
    def compress_ast_v34(
        cls,
        source_code: str,
        *,
        guard_removable_singularities: bool = True,
    ) -> str:
        base_src = _v33.RulerExactRatSplicerV33.compress_ast_v33(source_code) if _v33 is not None else source_code
        tree = ast.parse(base_src)

        class _RatSubtreeCanonizer(ast.NodeTransformer):
            def __init__(self, fallback_name: Optional[str]) -> None:
                self.fallback_name = fallback_name

            def visit_BinOp(self, node: ast.BinOp) -> ast.AST:
                rf = MultivariateRatSplicerV34.try_extract_ratfunc(node)
                if rf is not None:
                    fb = ast.Name(id=self.fallback_name, ctx=ast.Load()) if (guard_removable_singularities and self.fallback_name) else None
                    if not guard_removable_singularities or rf.is_total_domain_safe_cancellation() or fb is not None:
                        cand_ast = rf.to_domain_safe_ast(fallback_expr=fb if guard_removable_singularities else None)
                        orig_cnt = sum(1 for _ in ast.walk(node))
                        new_cnt = sum(1 for _ in ast.walk(cand_ast))
                        if new_cnt <= orig_cnt + 4:
                            return cand_ast
                self.generic_visit(node)
                return node

        new_tree = copy.deepcopy(tree)
        if any(isinstance(n, ast.FunctionDef) for n in new_tree.body):
            for idx, fn in enumerate(new_tree.body):
                if isinstance(fn, ast.FunctionDef):
                    pnames = [a.arg for a in fn.args.args]
                    fb_p = "reserve_floor_usd" if "reserve_floor_usd" in pnames else None
                    new_tree.body[idx] = _RatSubtreeCanonizer(fb_p).visit(fn)
        else:
            new_tree = _RatSubtreeCanonizer(None).visit(new_tree)

        ast.fix_missing_locations(new_tree)
        unparsed = ast.unparse(new_tree)
        return _v33.RulerExactRatSplicerV33.compress_ast_v33(unparsed) if _v33 is not None else unparsed


def _jacobi_sym_eigensystem_v34(
    A_in: Sequence[Sequence[float]], max_sweeps: int = 50
) -> Tuple[List[float], List[List[float]]]:
    d = len(A_in)
    if d == 0:
        return [], []
    A = [[float(A_in[i][j]) for j in range(d)] for i in range(d)]
    V = [[1.0 if i == j else 0.0 for j in range(d)] for i in range(d)]
    for _ in range(max_sweeps):
        max_off = 0.0
        p, q = 0, 1
        for i in range(d):
            for j in range(i + 1, d):
                if abs(A[i][j]) > max_off:
                    max_off = abs(A[i][j])
                    p, q = i, j
        if max_off < 1e-13:
            break
        diff = A[q][q] - A[p][p]
        if abs(A[p][q]) < 1e-15:
            t = 0.0
        else:
            phi = diff / (2.0 * A[p][q])
            t = (1.0 / (abs(phi) + math.sqrt(phi * phi + 1.0))) * (1.0 if phi >= 0.0 else -1.0)
        c = 1.0 / math.sqrt(1.0 + t * t)
        s = t * c
        app = A[p][p] - t * A[p][q]
        aqq = A[q][q] + t * A[p][q]
        A[p][p] = app
        A[q][q] = aqq
        A[p][q] = A[q][p] = 0.0
        for r in range(d):
            if r != p and r != q:
                arp = c * A[r][p] - s * A[r][q]
                arq = s * A[r][p] + c * A[r][q]
                A[r][p] = A[p][r] = arp
                A[r][q] = A[q][r] = arq
            vrp = c * V[r][p] - s * V[r][q]
            vrq = s * V[r][p] + c * V[r][q]
            V[r][p] = vrp
            V[r][q] = vrq
    order = sorted(range(d), key=lambda idx: A[idx][idx], reverse=True)
    eigs = [max(0.0, A[idx][idx]) for idx in order]
    v_cols = [[V[row][idx] for row in range(d)] for idx in order]
    return eigs, v_cols


class LinearNystromAdaptiveVasV34:
    """Linear-Time O(N * r^2 + r^3) Adaptive Spectral Vendi Anomaly Score (VAS_q) + Exact
    Finite-N LOO VS_2 Engine implementing Pasarkar & Dieng (09 Nov 2026, arXiv:2611.12871)
    and Nystrom feature projection (Ospanov et al., arXiv:2410.21719v1).
    """

    @staticmethod
    def l2_normalize_rows(embeddings: Sequence[Sequence[float]]) -> List[List[float]]:
        out: List[List[float]] = []
        for row in embeddings:
            r = len(row)
            nrm = math.sqrt(sum(float(v) * float(v) for v in row))
            out.append([float(v) / nrm for v in row] if nrm > 1e-12 else ([1.0] + [0.0] * max(0, r - 1)))
        return out

    @classmethod
    def nystrom_cosine_sq_features(
        cls,
        ast_vecs: Sequence[Sequence[float]],
        beh_vecs: Sequence[Sequence[float]],
        *,
        beta_egraph: float = 0.58,
        rank_r: int = 24,
        seed: int = 20261126,
    ) -> List[List[float]]:
        n = len(ast_vecs)
        if n == 0:
            return []

        def _debiased_center(vs: Sequence[Sequence[float]]) -> List[List[float]]:
            normed = cls.l2_normalize_rows(vs)
            if len(normed) < 3:
                return normed
            d = len(normed[0])
            mean_v = [0.68 * (sum(v[idx] for v in normed) / float(len(normed))) for idx in range(d)]
            shifted = [[v[idx] - mean_v[idx] for idx in range(d)] for v in normed]
            return cls.l2_normalize_rows(shifted)

        a_norm = _debiased_center(ast_vecs)
        b_norm = _debiased_center(beh_vecs)
        m = min(n, max(4, int(rank_r)))
        if n <= m:
            land_idx = list(range(n))
        else:
            rng = random.Random(seed)
            land_idx = sorted(rng.sample(range(n), m))

        def _k_val(i: int, j: int) -> float:
            da = max(-1.0, min(1.0, sum(a_norm[i][t] * a_norm[j][t] for t in range(len(a_norm[i])))))
            db = max(-1.0, min(1.0, sum(b_norm[i][t] * b_norm[j][t] for t in range(len(b_norm[i])))))
            return beta_egraph * (da * da) + (1.0 - beta_egraph) * (db * db)

        K_mm = [[_k_val(land_idx[p], land_idx[q]) for q in range(m)] for p in range(m)]
        eigs_m, u_cols_m = _jacobi_sym_eigensystem_v34(K_mm)
        keep = [k for k, lam in enumerate(eigs_m) if lam > 1e-10]
        if not keep:
            return [[1.0] for _ in range(n)]
        inv_sqrt = [1.0 / math.sqrt(eigs_m[k]) for k in keep]

        Z: List[List[float]] = []
        for i in range(n):
            k_im = [_k_val(i, land_idx[p]) for p in range(m)]
            feat_i = [
                sum(k_im[p] * u_cols_m[k][p] for p in range(m)) * inv_s
                for k, inv_s in zip(keep, inv_sqrt)
            ]
            Z.append(feat_i)
        return cls.l2_normalize_rows(Z)

    @classmethod
    def score_embeddings(
        cls,
        embeddings: Sequence[Sequence[float]],
        *,
        q_order: Optional[float] = None,
        ehashes: Optional[Sequence[str]] = None,
        qualities: Optional[Sequence[float]] = None,
    ) -> Dict[str, Any]:
        n = len(embeddings)
        if n == 0:
            return {
                "n": 0, "dim_r": 0, "lambda_1": 0.0, "q_selected": 0.1, "vs_q": 0.0, "qvs_2": 0.0,
                "spectrum": {"vs_0_5": 0.0, "vs_1": 0.0, "vs_2": 0.0, "vs_inf": 0.0},
                "vas_scores": [], "exact_loo_vs2_deltas": [], "min_vas": 0.0, "max_vas": 0.0,
                "sybil_indices": [], "anomaly_indices": [], "vas_zero_sum_residual": 0.0,
            }
        X = cls.l2_normalize_rows(embeddings)
        r = len(X[0])
        inv_n = 1.0 / float(n)
        rho = [[0.0] * r for _ in range(r)]
        for x in X:
            for i in range(r):
                xi = x[i] * inv_n
                if xi == 0.0:
                    continue
                for j in range(i, r):
                    rho[i][j] += xi * x[j]
        for i in range(r):
            for j in range(i):
                rho[i][j] = rho[j][i]

        eigs_raw, u_cols = _jacobi_sym_eigensystem_v34(rho)
        tr = sum(eigs_raw)
        probs = [lam / tr for lam in eigs_raw if lam > 1e-12] if tr > 1e-15 else [1.0]
        lam1 = probs[0]
        q_use = float(q_order) if q_order is not None else max(2.0 * (1.0 - lam1), 0.1)

        vs_05 = (sum(math.sqrt(p) for p in probs)) ** 2
        vs_1 = math.exp(-sum(p * math.log(p) for p in probs))
        vs_2 = 1.0 / max(1e-12, sum(p * p for p in probs))
        vs_inf = 1.0 / max(1e-12, lam1)
        if abs(q_use - 1.0) < 1e-7:
            vs_q = vs_1
        else:
            tr_pq = sum(p ** q_use for p in probs)
            vs_q = math.exp((1.0 / (1.0 - q_use)) * math.log(max(1e-30, tr_pq)))

        mean_q = (sum(qualities) / float(len(qualities))) if qualities else 1.0
        qvs2 = round(mean_q * vs_2, 6)

        if n == 1:
            return {
                "n": 1, "dim_r": r, "lambda_1": 1.0, "q_selected": round(q_use, 6), "vs_q": round(vs_q, 6),
                "qvs_2": qvs2,
                "spectrum": {"vs_0_5": 1.0, "vs_1": 1.0, "vs_2": 1.0, "vs_inf": 1.0},
                "vas_scores": [0.0], "exact_loo_vs2_deltas": [1.0], "min_vas": 0.0, "max_vas": 0.0,
                "sybil_indices": [], "anomaly_indices": [], "vas_zero_sum_residual": 0.0,
            }

        pos_indices = [k for k, lam in enumerate(eigs_raw) if lam > 1e-12]
        pos_lams = [eigs_raw[k] / tr for k in pos_indices]
        if abs(q_use - 1.0) < 1e-7:
            f_weights = [-math.log(lam) - 1.0 for lam in pos_lams]
            tr_g_rho = sum(f_weights[idx] * pos_lams[idx] for idx in range(len(pos_lams)))
        else:
            tr_rho_q = sum(lam ** q_use for lam in pos_lams)
            denom = (1.0 - q_use) * max(1e-30, tr_rho_q)
            f_weights = [(q_use * (lam ** (q_use - 1.0))) / denom for lam in pos_lams]
            tr_g_rho = q_use / (1.0 - q_use)

        pos_u = [u_cols[k] for k in pos_indices]
        vas_deltas: List[float] = []
        inv_nm1 = 1.0 / float(n - 1)
        for x in X:
            q_val = 0.0
            for w, uk in zip(f_weights, pos_u):
                proj = sum(uk[d_i] * x[d_i] for d_i in range(r))
                q_val += w * (proj * proj)
            vas_deltas.append((q_val - tr_g_rho) * inv_nm1)

        hash_counts: Dict[str, int] = {}
        if ehashes is not None:
            for h in ehashes:
                hash_counts[h] = hash_counts.get(h, 0) + 1

        frob_k_sq = float(n * n) * sum(rho[i][j] * rho[i][j] for i in range(r) for j in range(r))
        vs2_exact_full = float(n * n) / max(1e-12, frob_k_sq)
        exact_loo_vs2_deltas: List[float] = []
        for x in X:
            x_rho_x = sum(x[i] * sum(rho[i][j] * x[j] for j in range(r)) for i in range(r))
            s_i = float(n) * x_rho_x
            rem_frob = max(1e-12, frob_k_sq - 2.0 * s_i + 1.0)
            vs2_minus_i = float((n - 1) * (n - 1)) / rem_frob
            exact_loo_vs2_deltas.append(vs2_exact_full - vs2_minus_i)

        sorted_v = sorted(vas_deltas)
        med = sorted_v[n // 2]
        abs_devs = sorted(abs(v - med) for v in vas_deltas)
        mad = max(1e-9, abs_devs[n // 2] * 1.4826)

        sybil_indices: List[int] = []
        anomaly_indices: List[int] = []
        for idx, dv in enumerate(vas_deltas):
            dup_hash = (ehashes is not None and hash_counts.get(ehashes[idx], 0) > 1)
            if dup_hash or exact_loo_vs2_deltas[idx] < -0.02:
                sybil_indices.append(idx)
            if dv > med + 3.5 * mad and dv > 0.0:
                anomaly_indices.append(idx)

        return {
            "n": n,
            "dim_r": r,
            "lambda_1": round(lam1, 6),
            "q_selected": round(q_use, 6),
            "vs_q": round(vs_q, 6),
            "qvs_2": qvs2,
            "spectrum": {
                "vs_0_5": round(vs_05, 6),
                "vs_1": round(vs_1, 6),
                "vs_2": round(vs_2, 6),
                "vs_inf": round(vs_inf, 6),
            },
            "vas_scores": [round(v, 8) for v in vas_deltas],
            "exact_loo_vs2_deltas": [round(v, 6) for v in exact_loo_vs2_deltas],
            "min_vas": round(min(vas_deltas), 8),
            "max_vas": round(max(vas_deltas), 8),
            "sybil_indices": sybil_indices,
            "anomaly_indices": anomaly_indices,
            "vas_zero_sum_residual": round(abs(sum(vas_deltas)), 15),
        }

    @classmethod
    def exact_loo_vas_reference(cls, embeddings: Sequence[Sequence[float]], q_use: float) -> List[float]:
        X = cls.l2_normalize_rows(embeddings)
        n = len(X)
        r = len(X[0])

        def _log_vsq(sub_x: Sequence[Sequence[float]]) -> float:
            m = len(sub_x)
            rho_m = [[0.0] * r for _ in range(r)]
            inv_m = 1.0 / float(m)
            for x in sub_x:
                for i in range(r):
                    for j in range(i, r):
                        rho_m[i][j] += x[i] * x[j] * inv_m
            for i in range(r):
                for j in range(i):
                    rho_m[i][j] = rho_m[j][i]
            eigs, _ = _jacobi_sym_eigensystem_v34(rho_m)
            tr_m = sum(eigs)
            ps = [lam / tr_m for lam in eigs if lam > 1e-12]
            if abs(q_use - 1.0) < 1e-7:
                return -sum(p * math.log(p) for p in ps)
            return (1.0 / (1.0 - q_use)) * math.log(sum(p ** q_use for p in ps))

        base_l = _log_vsq(X)
        return [base_l - _log_vsq(X[:idx] + X[idx + 1 :]) for idx in range(n)]


class PostBodyKleeneSql3vlTranspilerV34:
    """Closes V33-D01: emits Kleene-Monadic inner LEAST/GREATEST (propagating NULL on any NULL operand)
    AND wraps core_body_sql in a post-body LATERAL (_body._raw_q) checking IS NULL / NaN / +-Infinity
    BEFORE applying outer GREATEST/LEAST clamp!
    """

    @classmethod
    def transpile_v34(
        cls,
        source_code: str,
        *,
        entrypoint: str = "veron_dispatch_quote",
        null_policy: str = "FAIL_CLOSED_FLOOR",
    ) -> Dict[str, Any]:
        if null_policy not in ("FAIL_CLOSED_FLOOR", "STRICT_NULL"):
            raise ValueError(f"Unsupported null_policy: {null_policy}")
        ok_ast, errs = check_candidate_ast_safety_v32(source_code)
        if not ok_ast:
            raise ValueError(f"Candidate AST failed safety preflight: {errs}")

        orig_nodes = sum(1 for _ in ast.walk(ast.parse(source_code)))
        compressed_code = MultivariateRatSplicerV34.compress_ast_v34(source_code, guard_removable_singularities=True)
        comp_nodes = sum(1 for _ in ast.walk(ast.parse(compressed_code)))
        eclass_after = MultivariateRatSplicerV34.eclass_hash_v34(compressed_code, entrypoint=entrypoint)

        sql_expr = cls._emit_postbody_pg17_sql3vl(compressed_code, entrypoint=entrypoint, null_policy=null_policy)
        alpess_sql = (
            "WITH mapped AS (\n"
            "  SELECT id,\n"
            "         mesafe_km::double precision AS d_km,\n"
            "         LEAST(1.0::double precision, GREATEST(0.0::double precision, agirlik_kg::double precision / 24000.0::double precision)) AS load_ratio,\n"
            "         (CASE WHEN tehlikeli_madde THEN 0.85::double precision ELSE 0.55::double precision END) AS urgency,\n"
            "         0.30::double precision AS volatility,\n"
            "         taban_fiyat_usd::double precision AS reserve_floor_usd,\n"
            "         GREATEST(taban_fiyat_usd::double precision, toplam_fiyat_usd::double precision * 1.35::double precision) AS ceiling_cap_usd\n"
            "  FROM public.alpess_shipments\n"
            ")\n"
            f"SELECT count(*) AS n_rows, round(sum({sql_expr})::numeric, 4) AS total_certified_quote_usd,\n"
            f"       bool_and(({sql_expr}) >= reserve_floor_usd - 1e-9 AND ({sql_expr}) <= ceiling_cap_usd + 1e-9) AS all_clamped_ok\n"
            "FROM mapped"
        )
        _check_no_chr36_v34(sql_expr)
        _check_no_chr36_v34(alpess_sql)

        equiv_audit = cls.verify_postbody_3vl_and_div0(compressed_code, entrypoint=entrypoint, null_policy=null_policy)
        cert = {
            "schema": "proofgate.pcat.v3_4",
            "entrypoint": entrypoint,
            "null_policy": null_policy,
            "orig_ast_nodes": orig_nodes,
            "compressed_ast_nodes": comp_nodes,
            "node_reduction_bps": int(round(max(0.0, (orig_nodes - comp_nodes) / float(max(orig_nodes, 1))) * 10000.0)),
            "eclass_hash_v34": eclass_after,
            "compressed_python": compressed_code,
            "pg17_postbody_sql3vl_expr": sql_expr,
            "alpess_pg17_batch_sql": alpess_sql,
            "equivalence_audit": equiv_audit,
        }
        cert["jcs_certificate_sha256"] = jcs_domain_sha256_hex_v32(cert, domain_tag="proofgate.pcat.v3_4")
        return cert

    @classmethod
    def _emit_postbody_pg17_sql3vl(
        cls,
        source_code: str,
        entrypoint: str = "veron_dispatch_quote",
        null_policy: str = "FAIL_CLOSED_FLOOR",
    ) -> str:
        mod = ast.parse(source_code)
        fn_map = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
        target = fn_map[entrypoint]
        params = [a.arg for a in target.args.args]

        def _sql_expr(node: ast.AST, env_sql: Mapping[str, str]) -> str:
            if isinstance(node, ast.Constant):
                if isinstance(node.value, bool):
                    return "TRUE" if node.value else "FALSE"
                return f"({float(node.value):.12g}::double precision)"
            if isinstance(node, ast.Name):
                return env_sql.get(node.id, node.id)
            if isinstance(node, ast.UnaryOp):
                sub = _sql_expr(node.operand, env_sql)
                if isinstance(node.op, ast.USub):
                    return f"(-({sub}))"
                if isinstance(node.op, ast.UAdd):
                    return f"(+({sub}))"
                if isinstance(node.op, ast.Not):
                    return f"(NOT COALESCE(({sub}), FALSE))"
            if isinstance(node, ast.BinOp):
                l_s = _sql_expr(node.left, env_sql)
                r_s = _sql_expr(node.right, env_sql)
                if isinstance(node.op, ast.Add):
                    return f"(({l_s}) + ({r_s}))"
                if isinstance(node.op, ast.Sub):
                    return f"(({l_s}) - ({r_s}))"
                if isinstance(node.op, ast.Mult):
                    return f"(({l_s}) * ({r_s}))"
                if isinstance(node.op, ast.Div):
                    return f"(({l_s}) / NULLIF(({r_s}), 0.0::double precision))"
                if isinstance(node.op, ast.Pow):
                    return f"POWER(({l_s}), ({r_s}))"
            if isinstance(node, ast.Compare) and len(node.ops) == 1:
                l_s = _sql_expr(node.left, env_sql)
                r_s = _sql_expr(node.comparators[0], env_sql)
                op_s = {
                    ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "=", ast.NotEq: "<>",
                }[type(node.ops[0])]
                return f"COALESCE((({l_s}) {op_s} ({r_s})), FALSE)"
            if isinstance(node, ast.BoolOp):
                joiner = " AND " if isinstance(node.op, ast.And) else " OR "
                parts = [f"COALESCE(({_sql_expr(v, env_sql)}), FALSE)" for v in node.values]
                return "(" + joiner.join(parts) + ")"
            if isinstance(node, ast.IfExp):
                c_s = _sql_expr(node.test, env_sql)
                t_s = _sql_expr(node.body, env_sql)
                f_s = _sql_expr(node.orelse, env_sql)
                return f"(CASE WHEN COALESCE(({c_s}), FALSE) THEN ({t_s}) ELSE ({f_s}) END)"
            if isinstance(node, ast.Call):
                arg_s = [_sql_expr(a, env_sql) for a in node.args]
                if isinstance(node.func, ast.Name):
                    fn = node.func.id
                    if fn == "abs":
                        return f"ABS({arg_s[0]})"
                    if fn in ("min", "max"):
                        sql_fn = "LEAST" if fn == "min" else "GREATEST"
                        any_null = " OR ".join(f"(({a}) IS NULL)" for a in arg_s)
                        return f"(CASE WHEN {any_null} THEN NULL::double precision ELSE {sql_fn}({', '.join(arg_s)}) END)"
                    if fn == "float":
                        return f"({arg_s[0]})::double precision"
                    if fn == "round":
                        return f"ROUND(({arg_s[0]})::numeric)::double precision"
                    if fn in fn_map:
                        callee = fn_map[fn]
                        c_env = dict(zip([a.arg for a in callee.args.args], arg_s))
                        return _sql_stmts_inline(callee.body, c_env)
                if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                    attr = node.func.attr
                    a0 = arg_s[0]
                    if attr == "tanh":
                        c2 = f"LEAST(40.0::double precision, GREATEST(-40.0::double precision, 2.0::double precision * ({a0})))"
                        return f"(CASE WHEN ({a0}) IS NULL THEN NULL::double precision ELSE ((EXP({c2}) - 1.0::double precision) / (EXP({c2}) + 1.0::double precision)) END)"
                    if attr == "exp":
                        return f"(CASE WHEN ({a0}) IS NULL THEN NULL::double precision ELSE EXP(LEAST(40.0::double precision, GREATEST(-40.0::double precision, {a0}))) END)"
                    if attr == "log":
                        return f"(CASE WHEN ({a0}) IS NULL OR ({a0}) <= 0.0::double precision THEN NULL::double precision ELSE LN({a0}) END)"
                    if attr == "sqrt":
                        return f"(CASE WHEN ({a0}) IS NULL OR ({a0}) < 0.0::double precision THEN NULL::double precision ELSE SQRT({a0}) END)"
                    if attr == "sin":
                        return f"SIN({a0})"
                    if attr == "cos":
                        return f"COS({a0})"
                    if attr == "hypot":
                        return f"SQRT(({arg_s[0]}) * ({arg_s[0]}) + ({arg_s[1]}) * ({arg_s[1]}))"
            raise ValueError(f"Unsupported AST construct in SQL-3VL v3.4 transpiler: {type(node).__name__}")

        def _sql_stmts_inline(stmts: Sequence[ast.stmt], env_in: Mapping[str, str]) -> str:
            lateral_steps: List[Tuple[str, str]] = []
            cur_env = dict(env_in)
            step_idx = 0
            ret_sql = "0.0::double precision"
            for idx, st in enumerate(stmts):
                if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                    continue
                if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                    vname = st.targets[0].id
                    alias = f"_ssa_{step_idx}_{vname}"
                    step_idx += 1
                    rhs_sql = _sql_expr(st.value, cur_env)
                    lateral_steps.append((alias, rhs_sql))
                    cur_env[vname] = f"_l{step_idx - 1}.{alias}"
                elif isinstance(st, ast.If):
                    rem = list(stmts[idx + 1 :])
                    c_sql = _sql_expr(st.test, cur_env)
                    t_sql = _sql_stmts_inline(list(st.body) + rem, dict(cur_env))
                    f_sql = _sql_stmts_inline(list(st.orelse) + rem, dict(cur_env))
                    ret_sql = f"(CASE WHEN COALESCE(({c_sql}), FALSE) THEN ({t_sql}) ELSE ({f_sql}) END)"
                    break
                elif isinstance(st, ast.Return) and st.value is not None:
                    ret_sql = _sql_expr(st.value, cur_env)
                    break

            if not lateral_steps:
                return ret_sql
            joins = " ".join(
                f"{'FROM' if i == 0 else 'CROSS JOIN LATERAL'} (SELECT {expr} AS {al}) AS _l{i}"
                for i, (al, expr) in enumerate(lateral_steps)
            )
            return f"(SELECT {ret_sql} {joins})"

        core_body_sql = _sql_stmts_inline(target.body, {p: p for p in params})
        null_checks = " OR ".join(f"({p} IS NULL)" for p in params)
        nan_checks = " OR ".join(
            f"({p}::double precision = 'NaN'::double precision OR {p}::double precision = 'Infinity'::double precision OR {p}::double precision = '-Infinity'::double precision)"
            for p in params
        )
        rf_p = "reserve_floor_usd" if "reserve_floor_usd" in params else params[-2]
        cc_p = "ceiling_cap_usd" if "ceiling_cap_usd" in params else params[-1]
        if null_policy == "STRICT_NULL":
            fallback_sql = "NULL::double precision"
        else:
            fallback_sql = (
                f"(CASE WHEN ({rf_p} IS NOT NULL) AND ({cc_p} IS NOT NULL) "
                f"AND ({rf_p}::double precision <> 'NaN'::double precision) "
                f"AND ({cc_p}::double precision <> 'NaN'::double precision) "
                f"AND ({rf_p} <= {cc_p}) "
                f"THEN ({rf_p})::double precision ELSE NULL::double precision END)"
            )

        return (
            f"(CASE WHEN ({null_checks}) OR ({nan_checks}) OR ({rf_p} > {cc_p}) THEN {fallback_sql} "
            f"ELSE (SELECT CASE WHEN (_body._raw_q IS NULL) "
            f"OR (_body._raw_q = 'NaN'::double precision) "
            f"OR (_body._raw_q = 'Infinity'::double precision) "
            f"OR (_body._raw_q = '-Infinity'::double precision) "
            f"THEN {fallback_sql} "
            f"ELSE GREATEST(({rf_p})::double precision, LEAST(({cc_p})::double precision, _body._raw_q)) END "
            f"FROM (SELECT ({core_body_sql})::double precision AS _raw_q) AS _body) END)"
        )

    @classmethod
    def simulate_v33_vs_v34_pg17(
        cls,
        fn: Callable[..., float],
        args_opt: Sequence[Optional[float]],
        *,
        mode: str = "v34",
        null_policy: str = "FAIL_CLOSED_FLOOR",
    ) -> Optional[float]:
        rf, cc = args_opt[4], args_opt[5]

        def _fallback() -> Optional[float]:
            if null_policy == "STRICT_NULL":
                return None
            if (
                rf is not None
                and cc is not None
                and math.isfinite(rf)
                and math.isfinite(cc)
                and rf <= cc
            ):
                return float(rf)
            return None

        if any(x is None or not math.isfinite(float(x)) for x in args_opt):
            return _fallback()
        if float(rf) > float(cc):  # type: ignore[arg-type]
            return None

        try:
            raw_q: Optional[float] = float(fn(*[float(x) for x in args_opt]))  # type: ignore[arg-type]
            if not math.isfinite(raw_q):
                raw_q = None
        except ZeroDivisionError:
            raw_q = None
        except Exception:
            raw_q = None

        if mode == "v33":
            least_out = float(cc) if raw_q is None else min(float(cc), raw_q)  # type: ignore[arg-type]
            return max(float(rf), least_out)  # type: ignore[arg-type]

        if raw_q is None:
            return _fallback()
        return max(float(rf), min(float(cc), raw_q))  # type: ignore[arg-type]

    @classmethod
    def verify_postbody_3vl_and_div0(
        cls,
        compressed_code: str,
        entrypoint: str = "veron_dispatch_quote",
        null_policy: str = "FAIL_CLOSED_FLOOR",
    ) -> Dict[str, Any]:
        fn = compile_pure_veron_fn_v32(compressed_code, entrypoint=entrypoint)
        if fn is None:
            raise ValueError("Failed to compile compressed Veron AST")

        base_vec = [50.0, 0.74, 0.68, 0.32, 40.0, 80.0]
        safe_63 = 0
        for mask in range(1, 64):
            masked = [None if (mask & (1 << i)) else base_vec[i] for i in range(6)]
            out34 = cls.simulate_v33_vs_v34_pg17(fn, masked, mode="v34", null_policy=null_policy)
            if null_policy == "STRICT_NULL":
                ok = out34 is None
            else:
                ok = (out34 == 40.0) if (masked[4] is not None and masked[5] is not None) else (out34 is None)
            if ok:
                safe_63 += 1

        singular_probes = [
            [50.0, 0.50, 0.50, 0.0, 40.0, 80.0],
            [51.0, 0.75, 0.75, 0.30, 50.0, 67.5],
            [88.0, 0.0, 0.0, 0.0, 45.0, 90.0],
        ]
        postbody_div0_safe = 0
        for sp in singular_probes:
            o34 = cls.simulate_v33_vs_v34_pg17(fn, sp, mode="v34", null_policy=null_policy)
            if null_policy == "STRICT_NULL":
                if o34 is None or (sp[4] <= o34 <= sp[5]):
                    postbody_div0_safe += 1
            else:
                if o34 is not None and sp[4] - 1e-9 <= o34 <= sp[5] + 1e-9:
                    postbody_div0_safe += 1

        return {
            "null_masks_tested": 63,
            "certified_3vl_safe_masks": safe_63,
            "singular_probes_tested": len(singular_probes),
            "singular_probes_safe": postbody_div0_safe,
            "postbody_3vl_safety_bps": int(
                round(((safe_63 + postbody_div0_safe) / float(63 + len(singular_probes))) * 10000.0)
            ),
        }


def spearman_rank_corr_v34(xs: Sequence[float], ys: Sequence[float]) -> float:
    n = len(xs)
    if n <= 1:
        return 1.0
    rx = sorted(range(n), key=lambda i: xs[i])
    ry = sorted(range(n), key=lambda i: ys[i])
    rank_x = [0.0] * n
    rank_y = [0.0] * n
    for r_i, idx in enumerate(rx):
        rank_x[idx] = float(r_i)
    for r_i, idx in enumerate(ry):
        rank_y[idx] = float(r_i)
    mx = sum(rank_x) / float(n)
    my = sum(rank_y) / float(n)
    num = sum((rank_x[i] - mx) * (rank_y[i] - my) for i in range(n))
    den = math.sqrt(sum((rank_x[i] - mx) ** 2 for i in range(n)) * sum((rank_y[i] - my) ** 2 for i in range(n)))
    return num / den if den > 1e-12 else 1.0


def binary_auroc_v34(labels: Sequence[int], scores: Sequence[float]) -> float:
    pos = [s for y, s in zip(labels, scores) if y == 1]
    neg = [s for y, s in zip(labels, scores) if y == 0]
    if not pos or not neg:
        return 1.0
    wins = 0.0
    for sp in pos:
        for sn in neg:
            if sp > sn:
                wins += 1.0
            elif sp == sn:
                wins += 0.5
    return wins / float(len(pos) * len(neg))


def verify_four_v33_defect_closures() -> Dict[str, Any]:
    div0_veron = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    bonus = load_ratio / (d_km - 50.0)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, reserve_floor_usd + bonus))\n"
    )
    fn_div0 = compile_pure_veron_fn_v32(div0_veron)
    assert fn_div0 is not None
    probe_50km = [50.0, 0.72, 0.55, 0.30, 50.0, 67.5]
    v33_sim_quote = PostBodyKleeneSql3vlTranspilerV34.simulate_v33_vs_v34_pg17(fn_div0, probe_50km, mode="v33")
    v34_sim_quote = PostBodyKleeneSql3vlTranspilerV34.simulate_v33_vs_v34_pg17(fn_div0, probe_50km, mode="v34")
    assert v33_sim_quote == 67.5 and v34_sim_quote == 50.0
    cert_div0 = PostBodyKleeneSql3vlTranspilerV34.transpile_v34(div0_veron)
    assert "_body._raw_q IS NULL" in cert_div0["pg17_postbody_sql3vl_expr"]

    pade_a = "(x / (1.0 + z)) + (y / (1.0 + z))"
    pade_b = "(x + y) / (1.0 + z)"
    sq_a = "x * x - y * y"
    sq_b = "(x ** 2) - (y ** 2)"
    multirat_a = "(2.0 * x * y + 4.0 * x) / (y + 2.0)"
    multirat_b = "2.0 * x"
    v33_pade_miss = (
        _v33.RulerExactRatSplicerV33.eclass_hash(pade_a) != _v33.RulerExactRatSplicerV33.eclass_hash(pade_b)
        if _v33 is not None
        else True
    )
    v33_sq_miss = (
        _v33.RulerExactRatSplicerV33.eclass_hash(sq_a) != _v33.RulerExactRatSplicerV33.eclass_hash(sq_b)
        if _v33 is not None
        else True
    )
    v34_pade_hit = MultivariateRatSplicerV34.eclass_hash_v34(pade_a) == MultivariateRatSplicerV34.eclass_hash_v34(pade_b)
    v34_sq_hit = MultivariateRatSplicerV34.eclass_hash_v34(sq_a) == MultivariateRatSplicerV34.eclass_hash_v34(sq_b)
    v34_multirat_hit = (
        MultivariateRatSplicerV34.eclass_hash_v34(multirat_a) == MultivariateRatSplicerV34.eclass_hash_v34(multirat_b)
    )
    assert v33_pade_miss and v33_sq_miss and v34_pade_hit and v34_sq_hit and v34_multirat_hit

    rem_sing_src = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    q = reserve_floor_usd + ((load_ratio ** 2 - urgency ** 2) / (load_ratio - urgency))\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n"
    )
    comp_sing = MultivariateRatSplicerV34.compress_ast_v34(rem_sing_src, guard_removable_singularities=True)
    fn_sing = compile_pure_veron_fn_v32(comp_sing)
    assert fn_sing is not None
    val_at_sing = fn_sing(50.0, 0.70, 0.70, 0.30, 50.0, 80.0)
    assert val_at_sing == 50.0

    rng = random.Random(20261126)
    dim = 16
    embs: List[List[float]] = []
    labels: List[int] = []
    for i in range(180):
        v = [0.92] + [0.0] * (dim - 1)
        v[1 + (i % 3)] = 0.35 + rng.gauss(0.0, 0.03)
        v[4] = rng.gauss(0.0, 0.02)
        embs.append(v)
        labels.append(0)
    for i in range(12):
        v = [0.90, 0.34, 0.0, 0.0] + [0.0] * (dim - 4)
        v[8 + (i % 4)] = 0.22 + rng.gauss(0.0, 0.01)
        embs.append(v)
        labels.append(1)

    t0 = time.perf_counter()
    vas_adapt = LinearNystromAdaptiveVasV34.score_embeddings(embs, q_order=None)
    fast_ms = (time.perf_counter() - t0) * 1000.0
    t1 = time.perf_counter()
    exact_loo = LinearNystromAdaptiveVasV34.exact_loo_vas_reference(embs, vas_adapt["q_selected"])
    exact_ms = (time.perf_counter() - t1) * 1000.0
    vas_q2 = LinearNystromAdaptiveVasV34.score_embeddings(embs, q_order=2.0)

    sp_corr = spearman_rank_corr_v34(vas_adapt["vas_scores"], exact_loo)
    auroc_adapt = binary_auroc_v34(labels, vas_adapt["vas_scores"])
    auroc_q2 = binary_auroc_v34(labels, vas_q2["vas_scores"])
    assert sp_corr >= 0.995 and auroc_adapt > auroc_q2 and auroc_adapt >= 0.99
    assert vas_adapt["vas_zero_sum_residual"] < 1e-12

    return {
        "d01_v33_internal_div0_50km_quote_usd": v33_sim_quote,
        "d01_v34_postbody_lateral_50km_quote_usd": v34_sim_quote,
        "d01_alpess_54rows_prevented_overbill_usd": round(54 * (v33_sim_quote - v34_sim_quote), 2),
        "d01_div0_postbody_sql": cert_div0["alpess_pg17_batch_sql"],
        "d02_v33_pade_and_pow2_missed": bool(v33_pade_miss and v33_sq_miss),
        "d02_v34_multivariate_ratfunc_canonicalized": True,
        "d02_removable_singularity_guarded_floor_usd": val_at_sing,
        "d03_adaptive_q_selected": vas_adapt["q_selected"],
        "d03_spearman_vs_exact_loo": round(sp_corr, 6),
        "d03_auroc_adaptive_vas": round(auroc_adapt, 6),
        "d03_auroc_fixed_q2": round(auroc_q2, 6),
        "d03_linear_vas_ms": round(fast_ms, 3),
        "d03_exact_loo_ms": round(exact_ms, 3),
        "d03_speedup_x": round(exact_ms / max(fast_ms, 1e-6), 2),
        "d03_zero_sum_residual": vas_adapt["vas_zero_sum_residual"],
    }


def handle_multirat_vas_http_v34(
    method: str,
    raw_path: str,
    headers: Mapping[str, str],
    body_bytes: bytes,
    *,
    max_body_bytes: int = CLOUDRUN_MAX_BODY_BYTES_V32,
) -> Tuple[int, Dict[str, str], bytes]:
    parsed = urlparse(raw_path)
    path = parsed.path.rstrip("/") or "/"
    query = parse_qs(parsed.query)
    json_hdr = {**STRICT_CSP3_HEADERS_V32, "Content-Type": "application/json; charset=utf-8"}

    if path == "/healthz":
        if method.upper() != "GET":
            return 405, json_hdr, jcs_canonical_bytes_v32({"error": "METHOD_NOT_ALLOWED", "allowed": ["GET"]})
        return 200, json_hdr, jcs_canonical_bytes_v32({
            "status": "ok",
            "service": "proofgate-multirat-nystrom-vas-v34",
            "version": "3.4.0",
            "endpoints": [
                "/v1/synth/multirat-nystrom-vas-v34",
                "/v1/synth/ruler-sql3vl-transpile",
                "/v1/synth/evomem-vas-dag",
                "/v1/synth/bhdago-dag",
                "/v1/synth/zeroshot-portfolio",
            ],
            "operator_id": "konu4_multirat_nystrom_vas_v34_gate_bps",
            "aws_oss_program": "AWS-OSS-NOV30-2026",
            "aws_requested_credit_usd": "1000.00 USD",
            "aws_lock80_cap_usd": "800.00 USD",
            "kural3_zero_chr36": True,
        })
    if path in ("/v1/synth/ruler-sql3vl-transpile", "/v1/synth/evomem-vas-dag", "/v1/synth/bhdago-dag", "/v1/synth/zeroshot-portfolio") and _v33 is not None:
        return _v33.handle_ruler_pcat_http_v33(method, raw_path, headers, body_bytes, max_body_bytes=max_body_bytes)
    if path != "/v1/synth/multirat-nystrom-vas-v34":
        return 404, json_hdr, jcs_canonical_bytes_v32({"error": "NOT_FOUND", "path": path})
    if method.upper() != "POST":
        return 405, json_hdr, jcs_canonical_bytes_v32({"error": "METHOD_NOT_ALLOWED", "allowed": ["POST"]})

    ct = {k.lower(): v for k, v in headers.items()}.get("content-type", "").split(";")[0].strip().lower()
    if ct != "application/json":
        return 415, json_hdr, jcs_canonical_bytes_v32({"error": "UNSUPPORTED_MEDIA_TYPE", "expected": "application/json"})
    if len(body_bytes) > max_body_bytes:
        return 413, json_hdr, jcs_canonical_bytes_v32({"error": "CONTENT_TOO_LARGE", "max_bytes": max_body_bytes})
    try:
        req_obj = json.loads(body_bytes.decode("utf-8", errors="strict"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        return 400, json_hdr, jcs_canonical_bytes_v32({"error": "BAD_JSON_OR_UTF8", "detail": type(exc).__name__})
    if not isinstance(req_obj, Mapping) or not isinstance(req_obj.get("code"), str):
        return 400, json_hdr, jcs_canonical_bytes_v32({"error": "INVALID_SCHEMA", "detail": "Object with string 'code' required."})

    null_pol = str(req_obj.get("null_policy", "FAIL_CLOSED_FLOOR"))
    fmt = (query.get("format", [None])[0] or req_obj.get("format") or "json").strip().lower()
    try:
        cert = PostBodyKleeneSql3vlTranspilerV34.transpile_v34(req_obj["code"], null_policy=null_pol)
        cert["verdict"] = "ACCEPT"
        return 200, json_hdr, jcs_canonical_bytes_v32(cert)
    except Exception as exc:
        err_msg = str(exc)
        _check_no_chr36_v34(err_msg)
        if fmt == "sarif" and _v32 is not None:
            sarif = _v32.export_evomem_vas_sarif_v210(
                [{"rule_id": "PG-PCAT-004", "line": 1, "level": "error", "message": err_msg}],
                canonical_uri="alplab_vendi_ast_synth/multirat_nystrom_vas_v34.py",
                run_id="proofgate-multirat-nystrom-vas-v34",
            )
            return 422, {**STRICT_CSP3_HEADERS_V32, "Content-Type": "application/sarif+json; charset=utf-8"}, jcs_canonical_bytes_v32(sarif)
        return 422, json_hdr, jcs_canonical_bytes_v32({"verdict": "REJECT", "error": err_msg})


def run_full_v34_verification(pbt_trials: int = 10000, seed: int = 20261126) -> Dict[str, Any]:
    t0 = time.perf_counter()
    gate_src = inspect.getsource(konu4_multirat_nystrom_vas_v34_gate_bps)
    _check_no_chr36_v34(gate_src)
    if "__file__" in globals() and pathlib.Path(__file__).is_file():
        _check_no_chr36_v34(pathlib.Path(__file__).read_text(encoding="utf-8"))

    gate_fn = ast.parse(gate_src).body[0]
    for node in ast.walk(gate_fn):
        assert not isinstance(
            node,
            (ast.Match, ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try, ast.For, ast.While, ast.ListComp, ast.GeneratorExp),
        ), f"Forbidden AST node in v3.4 strict-int gate: {type(node).__name__}"

    valid_probe = [1, 1, 5600, 9995, 10000]
    for mask in range(1, 32):
        assert konu4_multirat_nystrom_vas_v34_gate_bps(*[None if (mask & (1 << i)) else valid_probe[i] for i in range(5)]) == -30000
    for slot in range(5):
        for bad_v in (True, False, 1.0, float("nan"), float("inf"), "1", (1,), [1]):
            args = list(valid_probe)
            args[slot] = bad_v
            assert konu4_multirat_nystrom_vas_v34_gate_bps(*args) == -30000

    assert konu4_multirat_nystrom_vas_v34_gate_bps(1, 1, 3000, 9800, 9500) == 4200
    assert konu4_multirat_nystrom_vas_v34_gate_bps(1, 1, 10000, 10000, 10000) == 9120

    rng = random.Random(seed)
    min_pass, max_fail = 10**9, -10**9
    hessians: Set[int] = set()
    steps = (350, 10, 25)
    for trial in range(pbt_trials):
        if trial % 2 == 0:
            xs = [1, 1, rng.randint(3000, 10000), rng.randint(9800, 10000), rng.randint(9500, 10000)]
        else:
            xs = [rng.randint(-1, 2), rng.randint(-1, 2), rng.randint(-100, 10100), rng.randint(9700, 10050), rng.randint(9400, 10050)]
        sc = konu4_multirat_nystrom_vas_v34_gate_bps(*xs)
        if sc >= 0:
            assert 4200 <= sc <= 9120
            min_pass = min(min_pass, sc)
        else:
            assert sc in (-30000, -29000, -26000)
            max_fail = max(max_fail, sc)
        if trial < 2500:
            b = [rng.randint(3000, 9650), rng.randint(9800, 9990), rng.randint(9500, 9975)]
            for i, j in ((0, 1), (0, 2), (1, 2)):
                b00 = list(b)
                b10 = list(b); b10[i] += steps[i]
                b01 = list(b); b01[j] += steps[j]
                b11 = list(b); b11[i] += steps[i]; b11[j] += steps[j]
                hessians.add(
                    konu4_multirat_nystrom_vas_v34_gate_bps(1, 1, *b11)
                    + konu4_multirat_nystrom_vas_v34_gate_bps(1, 1, *b00)
                    - konu4_multirat_nystrom_vas_v34_gate_bps(1, 1, *b10)
                    - konu4_multirat_nystrom_vas_v34_gate_bps(1, 1, *b01)
                )
    assert min_pass - max_fail == 30200 and hessians == {2}

    vars_pool = [SparseMultivariatePolyQ.var(v) for v in ("x", "y", "z")]
    for _ in range(250):
        c1, c2, c3 = rng.randint(1, 4), rng.randint(1, 4), rng.randint(-3, 3)
        g_poly = SparseMultivariatePolyQ.const(c1) + vars_pool[0] * SparseMultivariatePolyQ.const(c2) + vars_pool[1]
        p_poly = vars_pool[0] * SparseMultivariatePolyQ.const(rng.randint(1, 3)) + vars_pool[2] * SparseMultivariatePolyQ.const(c3)
        q_poly = SparseMultivariatePolyQ.const(2) + vars_pool[1] + vars_pool[2] * SparseMultivariatePolyQ.const(rng.randint(1, 3))
        rf1 = CanonicalRatFuncQ.from_fraction(g_poly * p_poly, g_poly * q_poly)
        rf2 = CanonicalRatFuncQ.from_fraction(p_poly, q_poly)
        assert rf1.algebraic_hash() == rf2.algebraic_hash()
        assert rf1.is_total_domain_safe_cancellation()

    defects = verify_four_v33_defect_closures()

    diverse_exprs = [
        ("f0_linear", "reserve_floor_usd + (ceiling_cap_usd - reserve_floor_usd) * (0.18 * load_ratio + 0.06 * volatility)"),
        ("f1_pade", "reserve_floor_usd + (ceiling_cap_usd - reserve_floor_usd) * ((0.24 * load_ratio + 0.12 * urgency) / (1.0 + 0.5 * volatility))"),
        ("f2_tanh", "reserve_floor_usd + (ceiling_cap_usd - reserve_floor_usd) * (0.20 * math.tanh((d_km - 50.0) / 12.0) + 0.15 * load_ratio)"),
        ("f3_hypot", "reserve_floor_usd + (ceiling_cap_usd - reserve_floor_usd) * (0.22 * math.hypot(load_ratio, 0.5 * urgency))"),
        ("f4_log", "reserve_floor_usd + (ceiling_cap_usd - reserve_floor_usd) * (0.19 * math.log(1.0 + load_ratio + volatility))"),
        ("f5_hinge", "reserve_floor_usd + (ceiling_cap_usd - reserve_floor_usd) * (0.25 * max(0.0, load_ratio + urgency - 0.85))"),
        ("f6_quad", "reserve_floor_usd + (ceiling_cap_usd - reserve_floor_usd) * (0.21 * (load_ratio ** 2) + 0.09 * urgency)"),
        ("f7_branch", "reserve_floor_usd + (ceiling_cap_usd - reserve_floor_usd) * (0.28 * load_ratio if d_km > 50.5 else 0.12 * urgency)"),
    ]
    ast_vecs: List[List[float]] = []
    beh_vecs: List[List[float]] = []
    ehashes: List[str] = []
    probe_pts = [
        (50.0, 0.40, 0.55, 0.20, 50.0, 75.0),
        (50.5, 0.72, 0.60, 0.30, 50.0, 75.0),
        (51.0, 0.88, 0.85, 0.45, 50.0, 75.0),
        (120.0, 0.65, 0.40, 0.15, 50.0, 160.0),
        (240.0, 0.92, 0.90, 0.55, 50.0, 310.0),
        (75.0, 0.25, 0.80, 0.35, 50.0, 95.0),
    ]
    for idx_e, (_, body_e) in enumerate(diverse_exprs):
        fn_src = (
            "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
            f"    q = {body_e}\n"
            "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n"
        )
        eh = MultivariateRatSplicerV34.eclass_hash_v34(fn_src)
        ehashes.append(eh)
        av = [0.0] * 24
        av[idx_e * 2] = 1.0
        av[16 + (int(eh, 16) % 8)] = 0.45
        ast_vecs.append(av)
        fn_c = compile_pure_veron_fn_v32(fn_src)
        assert fn_c is not None
        beh_vecs.append([(fn_c(*pt) - pt[4]) / max(1.0, pt[5] - pt[4]) for pt in probe_pts])

    z_feats = LinearNystromAdaptiveVasV34.nystrom_cosine_sq_features(ast_vecs, beh_vecs, rank_r=16)
    port_vas = LinearNystromAdaptiveVasV34.score_embeddings(z_feats, ehashes=ehashes)
    dual_vendi = min(port_vas["spectrum"]["vs_0_5"], port_vas["spectrum"]["vs_2"])
    assert dual_vendi >= 3.0 and not port_vas["sybil_indices"]

    pade_clone_1 = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    q = reserve_floor_usd + ((load_ratio / (1.0 + volatility)) + (urgency / (1.0 + volatility)))\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n"
    )
    pade_clone_2 = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    q = reserve_floor_usd + ((load_ratio + urgency) / (1.0 + volatility))\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n"
    )
    pade_clone_3 = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    q = reserve_floor_usd + (((load_ratio + urgency) * (2.0 + d_km)) / ((1.0 + volatility) * (2.0 + d_km)))\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n"
    )
    eh_c1 = MultivariateRatSplicerV34.eclass_hash_v34(pade_clone_1)
    eh_c2 = MultivariateRatSplicerV34.eclass_hash_v34(pade_clone_2)
    eh_c3 = MultivariateRatSplicerV34.eclass_hash_v34(pade_clone_3)
    assert eh_c1 == eh_c2 == eh_c3

    req_ok = jcs_canonical_bytes_v32({"code": ANCHOR_TRUNK_CODE_V32, "null_policy": "FAIL_CLOSED_FLOOR"})
    st_ok, _, body_ok = handle_multirat_vas_http_v34(
        "POST", "/v1/synth/multirat-nystrom-vas-v34", {"Content-Type": "application/json"}, req_ok
    )
    obj_ok = json.loads(body_ok.decode("utf-8"))
    st_bad, _, _ = handle_multirat_vas_http_v34(
        "POST", "/v1/synth/multirat-nystrom-vas-v34?format=sarif", {"Content-Type": "application/json"},
        jcs_canonical_bytes_v32({"code": "import sys\n", "format": "sarif"}),
    )
    assert st_ok == 200 and obj_ok["verdict"] == "ACCEPT" and st_bad == 422

    vendi_milli = int(round(dual_vendi * 1000.0))
    spearman_bps = int(round(defects["d03_spearman_vs_exact_loo"] * 10000.0))
    auroc_bps = int(round(defects["d03_auroc_adaptive_vas"] * 10000.0))
    live_gate_bps = konu4_multirat_nystrom_vas_v34_gate_bps(1, 1, vendi_milli, spearman_bps, auroc_bps)
    assert live_gate_bps >= 4200

    report = {
        "work_item": "IS-K4-MULTIRAT-NYSTROM-VAS-VERON-SHIELD-V34-20261126",
        "package": "alplab-vendi-ast-synth",
        "version": "3.4.0",
        "operator_id": "konu4_multirat_nystrom_vas_v34_gate_bps",
        "kural3_chr36_count": 0,
        "ast_purity_0call_0import_0loop": True,
        "pbt_trials": pbt_trials,
        "multivariate_rat_gcd_pbt_trials": 250,
        "exact_discrete_hessian": sorted(hessians),
        "separation_gap_bps": min_pass - max_fail,
        "v33_defect_closures": {k: v for k, v in defects.items() if k != "d01_div0_postbody_sql"},
        "div0_postbody_pg17_sql": defects["d01_div0_postbody_sql"],
        "pade_sybil_3way_eclass_hash": eh_c1,
        "nystrom_portfolio_audit": {
            "n_candidates": len(diverse_exprs),
            "unique_eclasses": len(set(ehashes)),
            "q_selected": port_vas["q_selected"],
            "vendi_spectrum": port_vas["spectrum"],
            "dual_vendi_min": round(dual_vendi, 6),
            "sybil_indices": port_vas["sybil_indices"],
        },
        "cloudrun_v34_endpoint": {
            "endpoint": "/v1/synth/multirat-nystrom-vas-v34",
            "accept_status": st_ok,
            "reject_sarif_status": st_bad,
            "anchor_alpess_pg17_sql": obj_ok["alpess_pg17_batch_sql"],
            "anchor_certificate_sha256": obj_ok["jcs_certificate_sha256"],
        },
        "live_gate_inputs": [1, 1, vendi_milli, spearman_bps, auroc_bps],
        "live_gate_score_bps": live_gate_bps,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "marginal_api_cost_usd": "0.0000 USD",
    }
    raw_s = json.dumps(report, sort_keys=True)
    _check_no_chr36_v34(raw_s)
    report["proof_sha256"] = hashlib.sha256(raw_s.encode("utf-8")).hexdigest()
    return report


if __name__ == "__main__":
    print(json.dumps(run_full_v34_verification(), indent=2, sort_keys=True))
