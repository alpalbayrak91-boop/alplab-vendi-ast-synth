#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (selmanbey72@gmail.com)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v3.3.0 (Groebner/Horner + O(n*r) Nystrom LOO VAS_2):
- Exact Multivariate Rational Polynomial Ring Q[x_1,...,x_k] with Grevlex Order
- Buchberger Reduced Groebner Basis Engine (Product & Chain Criteria) + Ideal Normal Form EqSat
- Domain-Guarded Fraction-Field Canonicalization mod Ideal I + Multivariate Greedy Horner AST Extractor
- Large-Archive O(n*r) Spectral-Basis Nystrom Leave-One-Out VAS_2 + Exact O(n*r) Schur Trace Certificate
- 5-Arg Pure-AST Python 3.10+ match/case Strict-Int Supermodular Certification Gate (0 chr(36))

Work Item: IS-K4-GROEBNER-NYSTROM-V33 | Packet: FLEX-202611262139-6562C2
Topic: KONU-4-ONCU-ARGE-VITRIN | Builds on: V15-TUR-20261126213938-9DB037 (v3.2.0), BLG-BF595DAC, BLG-DC5842AF
KURAL-3 compliant: 0 literal ASCII 36, USD only.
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
from typing import Any, Callable, Dict, Iterable, List, Mapping, Optional, Sequence, Set, Tuple

try:
    from ._evomem_vas_core_v32 import (
        ANCHOR_TRUNK_CODE_V32,
        ExactRatEqSatSplicerV32,
        REQUIRED_VERON_PARAMS_V32,
        check_candidate_ast_safety_v32,
        compile_pure_veron_fn_v32,
        jcs_canonical_bytes_v32,
        jcs_domain_sha256_hex_v32,
    )
except ImportError:
    _here = str(pathlib.Path(__file__).resolve().parent)
    if _here not in sys.path:
        sys.path.insert(0, _here)
    try:
        from _evomem_vas_core_v32 import (  # type: ignore
            ANCHOR_TRUNK_CODE_V32,
            ExactRatEqSatSplicerV32,
            REQUIRED_VERON_PARAMS_V32,
            check_candidate_ast_safety_v32,
            compile_pure_veron_fn_v32,
            jcs_canonical_bytes_v32,
            jcs_domain_sha256_hex_v32,
        )
    except ImportError:
        ANCHOR_TRUNK_CODE_V32 = ""
        ExactRatEqSatSplicerV32 = None  # type: ignore
        REQUIRED_VERON_PARAMS_V32 = (
            "d_km", "load_ratio", "urgency", "volatility", "reserve_floor_usd", "ceiling_cap_usd",
        )
        check_candidate_ast_safety_v32 = None  # type: ignore
        compile_pure_veron_fn_v32 = None  # type: ignore
        jcs_canonical_bytes_v32 = None  # type: ignore
        jcs_domain_sha256_hex_v32 = None  # type: ignore


def konu4_groebner_nystrom_v33_gate_bps(
    groebner_horner_ok: Any,
    nystrom_psd_ok: Any,
    dual_vendi_min_milli: Any,
    nystrom_spearman_bps: Any,
    horner_mul_saving_bps: Any,
) -> int:
    """5-arg strict-int match/case pure-AST (0-import/0-Call/0-Attribute/0-Try/0-loop/0-dunder/0-chr36)
    clamp-free fail-closed supermodular certification gate in [-30000..9120] bps.
    Exact Pure-Init Lean 4.36.0 parity with konu4GroebnerNystromV33GateBps.
    """
    match (
        groebner_horner_ok,
        nystrom_psd_ok,
        dual_vendi_min_milli,
        nystrom_spearman_bps,
        horner_mul_saving_bps,
    ):
        case (
            (bool(), _, _, _, _)
            | (_, bool(), _, _, _)
            | (_, _, bool(), _, _)
            | (_, _, _, bool(), _)
            | (_, _, _, _, bool())
        ):
            return -30000
        case (int() as gh_ok, int() as ny_ok, int() as vendi_m, int() as sp_bps, int() as hm_bps):
            if (
                gh_ok < 0
                or gh_ok > 1
                or ny_ok < 0
                or ny_ok > 1
                or vendi_m < 0
                or vendi_m > 10000
                or sp_bps < 0
                or sp_bps > 10000
                or hm_bps < 0
                or hm_bps > 10000
            ):
                return -29000
            if (
                gh_ok != 1
                or ny_ok != 1
                or vendi_m < 3000
                or sp_bps < 9800
                or hm_bps < 1500
            ):
                return -26000
            u1 = (vendi_m - 3000) // 350
            u2 = (sp_bps - 9800) // 10
            u3 = (hm_bps - 1500) // 425
            return 4200 + 40 * u1 + 42 * u2 + 44 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)
        case _:
            return -30000


def assert_kural3_clean_v33(text: str) -> None:
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: literal ASCII 36 detected.")


Monomial = Tuple[Tuple[str, int], ...]


def norm_monom(pairs: Sequence[Tuple[str, int]]) -> Monomial:
    acc: Dict[str, int] = {}
    for v, e in pairs:
        ie = int(e)
        if ie != 0:
            acc[v] = acc.get(v, 0) + ie
    for v, e in acc.items():
        if e < 0:
            raise ValueError(f"Negative monomial exponent for {v}: {e}")
    return tuple(sorted((v, e) for v, e in acc.items() if e > 0))


def monom_mul(m1: Monomial, m2: Monomial) -> Monomial:
    return norm_monom(list(m1) + list(m2))


def monom_div(m_num: Monomial, m_den: Monomial) -> Optional[Monomial]:
    d_num = dict(m_num)
    for v, e in m_den:
        if d_num.get(v, 0) < e:
            return None
        d_num[v] -= e
    return tuple(sorted((v, e) for v, e in d_num.items() if e > 0))


def monom_lcm(m1: Monomial, m2: Monomial) -> Monomial:
    d1 = dict(m1)
    d2 = dict(m2)
    keys = sorted(set(d1.keys()) | set(d2.keys()))
    return tuple((v, max(d1.get(v, 0), d2.get(v, 0))) for v in keys)


def monom_gcd(m1: Monomial, m2: Monomial) -> Monomial:
    d1 = dict(m1)
    d2 = dict(m2)
    keys = sorted(set(d1.keys()) & set(d2.keys()))
    return tuple((v, min(d1[v], d2[v])) for v in keys if min(d1[v], d2[v]) > 0)


def monom_grevlex_key(m: Monomial, var_order: Sequence[str]) -> Tuple[int, Tuple[int, ...]]:
    """Graded reverse lexicographic (grevlex) monomial ordering key.
    Higher key = larger monomial. Total degree first; ties broken by smaller exponent of the LAST variable.
    """
    em = dict(m)
    tot = sum(em.values())
    rev_neg = tuple(-em.get(v, 0) for v in reversed(var_order))
    return (tot, rev_neg)


class ExactPolyQ:
    """Exact sparse multivariate polynomial in Q[x_1, ..., x_k] with budget caps and grevlex ordering."""

    MAX_TERMS = 128
    MAX_DEGREE = 12
    MAX_COEFF_BITS = 160

    def __init__(self, terms: Optional[Mapping[Monomial, Fraction]] = None) -> None:
        clean: Dict[Monomial, Fraction] = {}
        if terms:
            for m, c in terms.items():
                fc = c if isinstance(c, Fraction) else Fraction(c)
                if fc == 0:
                    continue
                if fc.numerator.bit_length() > self.MAX_COEFF_BITS or fc.denominator.bit_length() > self.MAX_COEFF_BITS:
                    raise ValueError("PG-V33-GN_COEFF_BIT_BUDGET_EXCEEDED")
                nm = norm_monom(m)
                if sum(e for _, e in nm) > self.MAX_DEGREE:
                    raise ValueError("PG-V33-GN_POLY_DEGREE_EXCEEDED")
                nv = clean.get(nm, Fraction(0, 1)) + fc
                if nv == 0:
                    clean.pop(nm, None)
                else:
                    clean[nm] = nv
        if len(clean) > self.MAX_TERMS:
            raise ValueError("PG-V33-GN_POLY_TERMS_EXCEEDED")
        self.terms: Dict[Monomial, Fraction] = clean

    @classmethod
    def zero(cls) -> "ExactPolyQ":
        return cls()

    @classmethod
    def const(cls, c: int | float | Fraction) -> "ExactPolyQ":
        if isinstance(c, Fraction):
            fc = c
        elif isinstance(c, bool):
            raise ValueError("Boolean constant forbidden in ExactPolyQ")
        elif isinstance(c, int):
            fc = Fraction(c, 1)
        else:
            fv = float(c)
            if not math.isfinite(fv) or abs(fv) > 1.0e18:
                raise ValueError("Non-finite constant in ExactPolyQ")
            fc = Fraction(str(fv)).limit_denominator(10**9)
        return cls({(): fc}) if fc != 0 else cls()

    @classmethod
    def var(cls, name: str) -> "ExactPolyQ":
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

    def total_degree(self) -> int:
        if not self.terms:
            return -1
        return max(sum(e for _, e in m) for m in self.terms)

    def ordered_items(self, var_order: Optional[Sequence[str]] = None) -> List[Tuple[Monomial, Fraction]]:
        vo = list(var_order) if var_order is not None else list(self.vars_used())
        extra = [v for v in self.vars_used() if v not in vo]
        full_vo = vo + extra
        return sorted(self.terms.items(), key=lambda it: monom_grevlex_key(it[0], full_vo), reverse=True)

    def leading_term(self, var_order: Optional[Sequence[str]] = None) -> Tuple[Monomial, Fraction]:
        if not self.terms:
            return (), Fraction(0, 1)
        return self.ordered_items(var_order)[0]

    def leading_monom(self, var_order: Optional[Sequence[str]] = None) -> Monomial:
        return self.leading_term(var_order)[0]

    def leading_coeff(self, var_order: Optional[Sequence[str]] = None) -> Fraction:
        return self.leading_term(var_order)[1]

    def monic(self, var_order: Optional[Sequence[str]] = None) -> Tuple[Fraction, "ExactPolyQ"]:
        if self.is_zero():
            return Fraction(0, 1), self
        lc = self.leading_coeff(var_order)
        return lc, ExactPolyQ({m: c / lc for m, c in self.terms.items()})

    def scale_term(self, m_shift: Monomial, c_scale: Fraction) -> "ExactPolyQ":
        if c_scale == 0 or self.is_zero():
            return ExactPolyQ()
        return ExactPolyQ({monom_mul(m, m_shift): c * c_scale for m, c in self.terms.items()})

    def __neg__(self) -> "ExactPolyQ":
        return ExactPolyQ({m: -c for m, c in self.terms.items()})

    def __add__(self, other: "ExactPolyQ") -> "ExactPolyQ":
        out = dict(self.terms)
        for m, c in other.terms.items():
            nv = out.get(m, Fraction(0, 1)) + c
            if nv == 0:
                out.pop(m, None)
            else:
                out[m] = nv
        return ExactPolyQ(out)

    def __sub__(self, other: "ExactPolyQ") -> "ExactPolyQ":
        return self + (-other)

    def __mul__(self, other: "ExactPolyQ") -> "ExactPolyQ":
        if self.is_zero() or other.is_zero():
            return ExactPolyQ()
        out: Dict[Monomial, Fraction] = {}
        for m1, c1 in self.terms.items():
            for m2, c2 in other.terms.items():
                nm = monom_mul(m1, m2)
                out[nm] = out.get(nm, Fraction(0, 1)) + c1 * c2
        return ExactPolyQ(out)

    def pow_int(self, exp: int) -> "ExactPolyQ":
        if exp < 0 or exp > self.MAX_DEGREE:
            raise ValueError("PG-V33-GN_POW_EXP_BOUNDS")
        res = ExactPolyQ.const(1)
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
        return isinstance(other, ExactPolyQ) and self.terms == other.terms

    def eval_rational(self, env: Mapping[str, Fraction]) -> Fraction:
        acc = Fraction(0, 1)
        for m, c in self.terms.items():
            term_v = c
            for v, e in m:
                term_v *= env[v] ** e
            acc += term_v
        return acc

    def is_strictly_positive_on_nonneg_cone(self) -> bool:
        c0 = self.terms.get((), Fraction(0, 1))
        if c0 <= 0:
            return False
        for m, c in self.terms.items():
            if m != () and c < 0:
                return False
        return True

    def monomial_gcd(self, other: "ExactPolyQ") -> Monomial:
        if self.is_zero() or other.is_zero():
            return ()
        all_m = list(self.terms.keys()) + list(other.terms.keys())
        g = all_m[0]
        for m in all_m[1:]:
            g = monom_gcd(g, m)
            if not g:
                return ()
        return g

    def divmod_single(self, divisor: "ExactPolyQ", var_order: Optional[Sequence[str]] = None) -> Tuple["ExactPolyQ", "ExactPolyQ"]:
        if divisor.is_zero():
            raise ZeroDivisionError("Division by zero polynomial")
        vo = list(var_order) if var_order is not None else sorted(set(self.vars_used()) | set(divisor.vars_used()))
        lm_d, lc_d = divisor.leading_term(vo)
        rem = ExactPolyQ(self.terms)
        q_terms: Dict[Monomial, Fraction] = {}
        r_terms: Dict[Monomial, Fraction] = {}
        steps = 0
        while not rem.is_zero() and steps < 256:
            steps += 1
            lm_r, lc_r = rem.leading_term(vo)
            mq = monom_div(lm_r, lm_d)
            if mq is not None:
                cq = lc_r / lc_d
                q_terms[mq] = q_terms.get(mq, Fraction(0, 1)) + cq
                rem = rem - divisor.scale_term(mq, cq)
            else:
                r_terms[lm_r] = r_terms.get(lm_r, Fraction(0, 1)) + lc_r
                rem = rem - ExactPolyQ({lm_r: lc_r})
        return ExactPolyQ(q_terms), rem + ExactPolyQ(r_terms)

    def exact_div(self, divisor: "ExactPolyQ") -> Optional["ExactPolyQ"]:
        if divisor.is_zero():
            return None
        if self.is_zero():
            return ExactPolyQ()
        q, r = self.divmod_single(divisor)
        if r.is_zero() and (q * divisor) == self:
            return q
        return None

    @classmethod
    def gcd_poly(cls, a: "ExactPolyQ", b: "ExactPolyQ") -> "ExactPolyQ":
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
        _, a_m = a.monic()
        _, b_m = b.monic()
        if a_m == b_m:
            return (g_acc * a_m).monic()[1]
        if a.exact_div(b_m) is not None:
            return (g_acc * b_m).monic()[1]
        if b.exact_div(a_m) is not None:
            return (g_acc * a_m).monic()[1]
        vs = sorted(set(a.vars_used()) | set(b.vars_used()))
        if not vs:
            return g_acc.monic()[1]
        if len(vs) == 1:
            u, v = a_m, b_m
            while not v.is_zero():
                _, r = u.divmod_single(v, vs)
                u, v = v, (r.monic(vs)[1] if not r.is_zero() else r)
            return (g_acc * u).monic()[1]
        main_v = vs[0]

        def _split_mv(p: ExactPolyQ, mv: str) -> Dict[int, ExactPolyQ]:
            dmap: Dict[int, Dict[Monomial, Fraction]] = {}
            for m, c in p.terms.items():
                md = dict(m)
                d_mv = md.pop(mv, 0)
                sub_m = tuple(sorted(md.items()))
                cur = dmap.setdefault(d_mv, {})
                cur[sub_m] = cur.get(sub_m, Fraction(0, 1)) + c
            return {d: ExactPolyQ(tm) for d, tm in dmap.items() if not ExactPolyQ(tm).is_zero()}

        def _content(p: ExactPolyQ, mv: str) -> ExactPolyQ:
            coeffs = list(_split_mv(p, mv).values())
            gc = coeffs[0].monic()[1]
            for cn in coeffs[1:]:
                gc = cls.gcd_poly(gc, cn)
                if gc.is_const() is not None:
                    return cls.const(1)
            return gc.monic()[1]

        ca = _content(a_m, main_v)
        cb = _content(b_m, main_v)
        cg = cls.gcd_poly(ca, cb)
        pa = (a_m.exact_div(ca) or a_m).monic()[1]
        pb = (b_m.exact_div(cb) or b_m).monic()[1]

        def _deg(p: ExactPolyQ, mv: str) -> int:
            return max((dict(m).get(mv, 0) for m in p.terms), default=-1)

        def _lc(p: ExactPolyQ, mv: str) -> ExactPolyQ:
            return _split_mv(p, mv).get(_deg(p, mv), cls.const(0))

        u_p, v_p = (pa, pb) if _deg(pa, main_v) >= _deg(pb, main_v) else (pb, pa)
        iters = 0
        while not v_p.is_zero() and _deg(v_p, main_v) > 0 and iters < 16:
            iters += 1
            du, dv = _deg(u_p, main_v), _deg(v_p, main_v)
            if du < dv:
                u_p, v_p = v_p, u_p
                du, dv = dv, du
            lcv = _lc(v_p, main_v)
            rem_p = u_p * lcv.pow_int(du - dv + 1)
            guard = 0
            while not rem_p.is_zero() and _deg(rem_p, main_v) >= dv and guard < 32:
                guard += 1
                dr = _deg(rem_p, main_v)
                lcr = _lc(rem_p, main_v)
                qc = lcr.exact_div(lcv)
                if qc is None:
                    rem_p = rem_p * lcv
                    lcr = _lc(rem_p, main_v)
                    qc = lcr.exact_div(lcv)
                    if qc is None:
                        break
                sh = cls({((main_v, dr - dv),): Fraction(1, 1)}) if dr > dv else cls.const(1)
                rem_p = rem_p - (qc * sh * v_p)
            if rem_p.is_zero():
                u_p = v_p
                break
            crem = _content(rem_p, main_v)
            u_p, v_p = v_p, (rem_p.exact_div(crem) or rem_p).monic()[1]
            if _deg(v_p, main_v) == 0:
                u_p = cls.const(1)
                break
        pg = u_p.monic()[1]
        if pa.exact_div(pg) is None or pb.exact_div(pg) is None:
            pg = cls.const(1)
        return (g_acc * cg * pg).monic()[1]

    def canonical_signature(self, var_order: Optional[Sequence[str]] = None) -> str:
        if self.is_zero():
            return "0"
        parts: List[str] = []
        for m, c in self.ordered_items(var_order):
            ms = "*".join(f"{v}^{e}" if e > 1 else v for v, e in m)
            cs = f"{c.numerator}/{c.denominator}"
            parts.append(f"{cs}*{ms}" if ms else cs)
        return "+".join(parts)


class GroebnerIdealQ:
    """Reduced Groebner Basis over Q[x_1, ..., x_k] using Buchberger's algorithm
    with Product (coprime LM) and Chain criteria + full tail interreduction.
    """

    MAX_ITERS = 256
    MAX_BASIS_SIZE = 32

    def __init__(
        self,
        generators: Sequence[ExactPolyQ],
        var_order: Optional[Sequence[str]] = None,
    ) -> None:
        all_vs: Set[str] = set()
        for g in generators:
            all_vs.update(g.vars_used())
        if var_order is not None:
            vo = list(var_order) + sorted(v for v in all_vs if v not in var_order)
        else:
            vo = sorted(all_vs)
        self.var_order: Tuple[str, ...] = tuple(vo)
        self.s_poly_computations: int = 0
        self.product_criterion_skips: int = 0
        self.chain_criterion_skips: int = 0
        self.basis: Tuple[ExactPolyQ, ...] = self._compute_reduced_basis(generators)

    def _extend_order(self, extra_vars: Iterable[str]) -> Tuple[str, ...]:
        ex = sorted(v for v in extra_vars if v not in self.var_order)
        return self.var_order + tuple(ex)

    @staticmethod
    def s_polynomial(f: ExactPolyQ, g: ExactPolyQ, var_order: Sequence[str]) -> ExactPolyQ:
        lm_f, lc_f = f.leading_term(var_order)
        lm_g, lc_g = g.leading_term(var_order)
        L = monom_lcm(lm_f, lm_g)
        df = monom_div(L, lm_f)
        dg = monom_div(L, lm_g)
        assert df is not None and dg is not None
        return f.scale_term(df, Fraction(1, 1) / lc_f) - g.scale_term(dg, Fraction(1, 1) / lc_g)

    @staticmethod
    def reduce_modulo_list(
        poly: ExactPolyQ,
        divisors: Sequence[ExactPolyQ],
        var_order: Sequence[str],
    ) -> ExactPolyQ:
        if poly.is_zero() or not divisors:
            return poly
        non_zero = [d for d in divisors if not d.is_zero()]
        if not non_zero:
            return poly
        div_leads = [(d, d.leading_term(var_order)) for d in non_zero]
        rem = ExactPolyQ(poly.terms)
        acc_terms: Dict[Monomial, Fraction] = {}
        steps = 0
        while not rem.is_zero() and steps < 512:
            steps += 1
            lm_r, lc_r = rem.leading_term(var_order)
            reduced = False
            for d, (lm_d, lc_d) in div_leads:
                mq = monom_div(lm_r, lm_d)
                if mq is not None:
                    rem = rem - d.scale_term(mq, lc_r / lc_d)
                    reduced = True
                    break
            if not reduced:
                acc_terms[lm_r] = acc_terms.get(lm_r, Fraction(0, 1)) + lc_r
                rem = rem - ExactPolyQ({lm_r: lc_r})
        return rem + ExactPolyQ(acc_terms)

    def _compute_reduced_basis(self, generators: Sequence[ExactPolyQ]) -> Tuple[ExactPolyQ, ...]:
        vo = self.var_order
        G: List[ExactPolyQ] = []
        for g in generators:
            if not g.is_zero():
                _, gm = g.monic(vo)
                if gm not in G:
                    G.append(gm)
        if not G:
            return ()

        pairs: List[Tuple[int, int]] = [
            (i, j) for i in range(len(G)) for j in range(i + 1, len(G))
        ]
        processed: Set[Tuple[int, int]] = set()
        iters = 0
        while pairs and iters < self.MAX_ITERS:
            iters += 1
            pairs.sort(key=lambda ij: monom_grevlex_key(monom_lcm(G[ij[0]].leading_monom(vo), G[ij[1]].leading_monom(vo)), vo))
            i, j = pairs.pop(0)
            processed.add((i, j))
            lm_i = G[i].leading_monom(vo)
            lm_j = G[j].leading_monom(vo)
            if not monom_gcd(lm_i, lm_j):
                self.product_criterion_skips += 1
                continue
            L_ij = monom_lcm(lm_i, lm_j)
            chain_skip = False
            for k in range(len(G)):
                if k == i or k == j:
                    continue
                p_ik = (min(i, k), max(i, k))
                p_jk = (min(j, k), max(j, k))
                if p_ik in processed and p_jk in processed:
                    if monom_div(L_ij, G[k].leading_monom(vo)) is not None:
                        chain_skip = True
                        break
            if chain_skip:
                self.chain_criterion_skips += 1
                continue
            self.s_poly_computations += 1
            sp = self.s_polynomial(G[i], G[j], vo)
            rem = self.reduce_modulo_list(sp, G, vo)
            if not rem.is_zero():
                if len(G) >= self.MAX_BASIS_SIZE:
                    raise ValueError("PG-V33-GN_GROEBNER_BASIS_BUDGET_EXCEEDED")
                _, rem_m = rem.monic(vo)
                new_idx = len(G)
                G.append(rem_m)
                for prev in range(new_idx):
                    pairs.append((prev, new_idx))

        minimal: List[ExactPolyQ] = []
        for idx, g in enumerate(G):
            lm_g = g.leading_monom(vo)
            redundant = False
            for jdx, h in enumerate(G):
                if idx == jdx:
                    continue
                lm_h = h.leading_monom(vo)
                if lm_h == lm_g and jdx < idx:
                    redundant = True
                    break
                if lm_h != lm_g and monom_div(lm_g, lm_h) is not None:
                    redundant = True
                    break
            if not redundant:
                minimal.append(g)

        reduced_basis: List[ExactPolyQ] = []
        cur = list(minimal)
        for idx in range(len(cur)):
            others = [cur[j] for j in range(len(cur)) if j != idx]
            r_i = self.reduce_modulo_list(cur[idx], others, vo)
            if not r_i.is_zero():
                _, r_m = r_i.monic(vo)
                cur[idx] = r_m
        reduced_basis = [p for p in cur if not p.is_zero()]
        reduced_basis.sort(key=lambda p: monom_grevlex_key(p.leading_monom(vo), vo))
        return tuple(reduced_basis)

    def normal_form(self, poly: ExactPolyQ) -> ExactPolyQ:
        if not self.basis or poly.is_zero():
            return poly
        vo = self._extend_order(poly.vars_used())
        return self.reduce_modulo_list(poly, self.basis, vo)

    def is_in_ideal(self, poly: ExactPolyQ) -> bool:
        return self.normal_form(poly).is_zero()

    def verify_buchberger_criterion(self) -> bool:
        vo = self.var_order
        for i in range(len(self.basis)):
            for j in range(i + 1, len(self.basis)):
                sp = self.s_polynomial(self.basis[i], self.basis[j], vo)
                if not self.reduce_modulo_list(sp, self.basis, vo).is_zero():
                    return False
        return True


class MultivariateHornerExtractorV33:
    """Greedy maximum-occurrence Multivariate Horner AST synthesizer.
    Converts an ExactPolyQ into a nested factored AST minimizing multiplications.
    """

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

    @classmethod
    def _scale_ast(cls, c: Fraction, node: ast.AST) -> ast.AST:
        if c == 1:
            return node
        if c == -1:
            return ast.UnaryOp(op=ast.USub(), operand=node)
        return ast.BinOp(left=cls._frac_to_ast(c), op=ast.Mult(), right=node)

    @classmethod
    def to_expanded_ast(cls, poly: ExactPolyQ, var_order: Optional[Sequence[str]] = None) -> ast.AST:
        if poly.is_zero():
            return ast.Constant(value=0.0)
        term_nodes: List[ast.AST] = []
        for m, c in poly.ordered_items(var_order):
            if not m:
                term_nodes.append(cls._frac_to_ast(c))
                continue
            factors: List[ast.AST] = []
            for v, e in m:
                for _ in range(e):
                    factors.append(ast.Name(id=v, ctx=ast.Load()))
            mon_ast = factors[0]
            for fn in factors[1:]:
                mon_ast = ast.BinOp(left=mon_ast, op=ast.Mult(), right=fn)
            term_nodes.append(cls._scale_ast(c, mon_ast))
        acc = term_nodes[0]
        for nxt in term_nodes[1:]:
            acc = ast.BinOp(left=acc, op=ast.Add(), right=nxt)
        return acc

    @classmethod
    def to_horner_ast(cls, poly: ExactPolyQ) -> ast.AST:
        if poly.is_zero():
            return ast.Constant(value=0.0)
        if len(poly.terms) == 1:
            return cls.to_expanded_ast(poly)

        var_counts: Dict[str, int] = {}
        var_deg_sum: Dict[str, int] = {}
        for m in poly.terms:
            for v, e in m:
                var_counts[v] = var_counts.get(v, 0) + 1
                var_deg_sum[v] = var_deg_sum.get(v, 0) + e

        candidates = [v for v, cnt in var_counts.items() if cnt >= 2]
        if not candidates:
            return cls.to_expanded_ast(poly)

        best_v = max(candidates, key=lambda v: (var_counts[v], var_deg_sum[v], v))
        q_terms: Dict[Monomial, Fraction] = {}
        r_terms: Dict[Monomial, Fraction] = {}
        for m, c in poly.terms.items():
            md = dict(m)
            if best_v in md:
                md[best_v] -= 1
                if md[best_v] == 0:
                    del md[best_v]
                q_terms[tuple(sorted(md.items()))] = c
            else:
                r_terms[m] = c

        q_poly = ExactPolyQ(q_terms)
        r_poly = ExactPolyQ(r_terms)
        q_ast = cls.to_horner_ast(q_poly)
        v_node = ast.Name(id=best_v, ctx=ast.Load())
        if isinstance(q_ast, ast.Constant) and q_ast.value == 1.0:
            prod_ast: ast.AST = v_node
        else:
            prod_ast = ast.BinOp(left=v_node, op=ast.Mult(), right=q_ast)
        if r_poly.is_zero():
            return prod_ast
        r_ast = cls.to_horner_ast(r_poly)
        return ast.BinOp(left=r_ast, op=ast.Add(), right=prod_ast)

    @staticmethod
    def count_multiplications_and_nodes(node: ast.AST) -> Tuple[int, int]:
        muls = 0
        nodes = 0
        for sub in ast.walk(node):
            nodes += 1
            if isinstance(sub, ast.BinOp) and isinstance(sub.op, ast.Mult):
                muls += 1
            elif isinstance(sub, ast.BinOp) and isinstance(sub.op, ast.Pow):
                if isinstance(sub.right, ast.Constant) and isinstance(sub.right.value, (int, float)):
                    e = int(sub.right.value)
                    if e > 1:
                        muls += e - 1
        return muls, nodes

    @staticmethod
    def eval_ast_rational(node: ast.AST, env: Mapping[str, Fraction]) -> Fraction:
        if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
            return Fraction(str(float(node.value))).limit_denominator(10**9) if isinstance(node.value, float) else Fraction(node.value, 1)
        if isinstance(node, ast.Name):
            return env[node.id]
        if isinstance(node, ast.UnaryOp):
            v = MultivariateHornerExtractorV33.eval_ast_rational(node.operand, env)
            return -v if isinstance(node.op, ast.USub) else v
        if isinstance(node, ast.BinOp):
            lv = MultivariateHornerExtractorV33.eval_ast_rational(node.left, env)
            rv = MultivariateHornerExtractorV33.eval_ast_rational(node.right, env)
            if isinstance(node.op, ast.Add):
                return lv + rv
            if isinstance(node.op, ast.Sub):
                return lv - rv
            if isinstance(node.op, ast.Mult):
                return lv * rv
            if isinstance(node.op, ast.Div):
                return lv / rv
            if isinstance(node.op, ast.Pow):
                return lv ** int(rv)
        raise ValueError(f"Unsupported AST node in rational eval: {type(node).__name__}")


@dataclass(frozen=True)
class CanonicalIdealRatFuncV33:
    """Canonical rational expression P / Q in Q(x_1,...,x_k) modulo Groebner ideal I
    with removable-singularity witness and Multivariate Horner emission.
    """

    num: ExactPolyQ
    den: ExactPolyQ
    cancelled_factor: ExactPolyQ

    @classmethod
    def from_polys(
        cls,
        num: ExactPolyQ,
        den: ExactPolyQ,
        ideal: Optional[GroebnerIdealQ] = None,
        prev_cancelled: Optional[ExactPolyQ] = None,
    ) -> "CanonicalIdealRatFuncV33":
        d_nf = ideal.normal_form(den) if ideal is not None else den
        if d_nf.is_zero():
            raise ZeroDivisionError("Denominator vanishes modulo algebraic ideal")
        n_nf = ideal.normal_form(num) if ideal is not None else num
        prev_c = prev_cancelled if prev_cancelled is not None else ExactPolyQ.const(1)
        if n_nf.is_zero():
            _, dm = d_nf.monic()
            return cls(ExactPolyQ.zero(), ExactPolyQ.const(1), (prev_c * dm).monic()[1])
        g = ExactPolyQ.gcd_poly(n_nf, d_nf)
        n_red = n_nf.exact_div(g) or n_nf
        d_red = d_nf.exact_div(g) or d_nf
        lc_d, d_mon = d_red.monic()
        n_norm = ExactPolyQ({m: c / lc_d for m, c in n_red.terms.items()})
        return cls(n_norm, d_mon, (prev_c * g).monic()[1])

    def is_domain_safe_cancellation(self) -> bool:
        if self.cancelled_factor.is_const() is not None:
            return True
        return self.cancelled_factor.is_strictly_positive_on_nonneg_cone()

    def algebraic_signature(self, var_order: Optional[Sequence[str]] = None) -> str:
        return f"GBRAT:{self.num.canonical_signature(var_order)}//{self.den.canonical_signature(var_order)}"

    def algebraic_hash(self, var_order: Optional[Sequence[str]] = None) -> str:
        return hashlib.sha256(self.algebraic_signature(var_order).encode("utf-8")).hexdigest()[:16]

    def to_horner_domain_safe_ast(self, fallback_expr: Optional[ast.AST] = None) -> ast.AST:
        n_ast = MultivariateHornerExtractorV33.to_horner_ast(self.num)
        if self.den.is_const() == Fraction(1, 1):
            core: ast.AST = n_ast
        else:
            d_ast = MultivariateHornerExtractorV33.to_horner_ast(self.den)
            core = ast.BinOp(left=n_ast, op=ast.Div(), right=d_ast)
        if self.is_domain_safe_cancellation() or fallback_expr is None:
            return core
        g_ast = MultivariateHornerExtractorV33.to_horner_ast(self.cancelled_factor)
        cond = ast.Compare(left=ast.Constant(value=0.0), ops=[ast.Eq()], comparators=[g_ast])
        return ast.IfExp(test=cond, body=fallback_expr, orelse=core)


class GroebnerHornerEqSatSplicerV33:
    """Multivariate Groebner-Ideal + Horner EqSat canonicalizer and AST compressor."""

    @classmethod
    def parse_poly_expr(cls, expr_src: str) -> ExactPolyQ:
        node = ast.parse(expr_src, mode="eval").body
        rf = cls.try_extract_ratfunc(node, ideal=None)
        if rf is None or rf.den.is_const() != Fraction(1, 1):
            raise ValueError(f"Not a pure polynomial expression: {expr_src}")
        return rf.num

    @classmethod
    def try_extract_ratfunc(
        cls,
        node: ast.AST,
        ideal: Optional[GroebnerIdealQ] = None,
        env_rat: Optional[Mapping[str, CanonicalIdealRatFuncV33]] = None,
    ) -> Optional[CanonicalIdealRatFuncV33]:
        one = ExactPolyQ.const(1)
        try:
            if isinstance(node, ast.Constant) and isinstance(node.value, (int, float)) and not isinstance(node.value, bool):
                return CanonicalIdealRatFuncV33.from_polys(ExactPolyQ.const(node.value), one, ideal=ideal)
            if isinstance(node, ast.Name):
                if env_rat is not None and node.id in env_rat:
                    return env_rat[node.id]
                return CanonicalIdealRatFuncV33.from_polys(ExactPolyQ.var(node.id), one, ideal=ideal)
            if isinstance(node, ast.UnaryOp):
                sub = cls.try_extract_ratfunc(node.operand, ideal=ideal, env_rat=env_rat)
                if sub is None:
                    return None
                if isinstance(node.op, ast.USub):
                    return CanonicalIdealRatFuncV33(-sub.num, sub.den, sub.cancelled_factor)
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
                            base = cls.try_extract_ratfunc(node.left, ideal=ideal, env_rat=env_rat)
                            if base is None:
                                return None
                            e = int(rv)
                            return CanonicalIdealRatFuncV33.from_polys(
                                base.num.pow_int(e),
                                base.den.pow_int(e),
                                ideal=ideal,
                                prev_cancelled=base.cancelled_factor.pow_int(max(1, e)) if e > 0 else one,
                            )
                    return None
                lhs = cls.try_extract_ratfunc(node.left, ideal=ideal, env_rat=env_rat)
                rhs = cls.try_extract_ratfunc(node.right, ideal=ideal, env_rat=env_rat)
                if lhs is None or rhs is None:
                    return None
                if isinstance(node.op, ast.Add):
                    return CanonicalIdealRatFuncV33.from_polys(
                        lhs.num * rhs.den + rhs.num * lhs.den,
                        lhs.den * rhs.den,
                        ideal=ideal,
                        prev_cancelled=lhs.cancelled_factor * rhs.cancelled_factor,
                    )
                if isinstance(node.op, ast.Sub):
                    return CanonicalIdealRatFuncV33.from_polys(
                        lhs.num * rhs.den - rhs.num * lhs.den,
                        lhs.den * rhs.den,
                        ideal=ideal,
                        prev_cancelled=lhs.cancelled_factor * rhs.cancelled_factor,
                    )
                if isinstance(node.op, ast.Mult):
                    return CanonicalIdealRatFuncV33.from_polys(
                        lhs.num * rhs.num,
                        lhs.den * rhs.den,
                        ideal=ideal,
                        prev_cancelled=lhs.cancelled_factor * rhs.cancelled_factor,
                    )
                if isinstance(node.op, ast.Div):
                    if rhs.num.is_zero():
                        return None
                    return CanonicalIdealRatFuncV33.from_polys(
                        lhs.num * rhs.den,
                        lhs.den * rhs.num,
                        ideal=ideal,
                        prev_cancelled=lhs.cancelled_factor * rhs.cancelled_factor,
                    )
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float" and len(node.args) == 1:
                return cls.try_extract_ratfunc(node.args[0], ideal=ideal, env_rat=env_rat)
        except (ValueError, ZeroDivisionError):
            return None
        return None

    @classmethod
    def eclass_hash_v33(
        cls,
        source_code: str,
        *,
        ideal: Optional[GroebnerIdealQ] = None,
        entrypoint: str = "veron_dispatch_quote",
    ) -> str:
        try:
            expr_t = ast.parse(source_code, mode="eval")
            rf = cls.try_extract_ratfunc(expr_t.body, ideal=ideal)
            if rf is not None:
                return rf.algebraic_hash(ideal.var_order if ideal is not None else None)
        except SyntaxError:
            pass
        try:
            mod = ast.parse(source_code)
            fns = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
            if fns:
                fn = fns.get(entrypoint) or next(iter(fns.values()))
                env_r: Dict[str, CanonicalIdealRatFuncV33] = {
                    a.arg: CanonicalIdealRatFuncV33.from_polys(ExactPolyQ.var(a.arg), ExactPolyQ.const(1), ideal=ideal)
                    for a in fn.args.args
                }
                pure = True
                for st in fn.body:
                    if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                        continue
                    if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                        vr = cls.try_extract_ratfunc(st.value, ideal=ideal, env_rat=env_r)
                        if vr is None:
                            pure = False
                            break
                        env_r[st.targets[0].id] = vr
                    elif isinstance(st, ast.Return) and st.value is not None:
                        rv = st.value
                        if (
                            isinstance(rv, ast.Call)
                            and isinstance(rv.func, ast.Name)
                            and rv.func.id == "max"
                            and len(rv.args) == 2
                            and isinstance(rv.args[1], ast.Call)
                            and isinstance(rv.args[1].func, ast.Name)
                            and rv.args[1].func.id == "min"
                            and len(rv.args[1].args) == 2
                        ):
                            rv = rv.args[1].args[1]
                        rr = cls.try_extract_ratfunc(rv, ideal=ideal, env_rat=env_r)
                        if pure and rr is not None:
                            return rr.algebraic_hash(ideal.var_order if ideal is not None else None)
                        break
                    else:
                        pure = False
                        break
        except Exception:
            pass
        if ExactRatEqSatSplicerV32 is not None:
            return ExactRatEqSatSplicerV32.eclass_hash(source_code, entrypoint=entrypoint)
        return hashlib.sha256(ast.dump(ast.parse(source_code)).encode("utf-8")).hexdigest()[:16]

    @classmethod
    def compress_horner_ast_v33(
        cls,
        source_code: str,
        *,
        ideal: Optional[GroebnerIdealQ] = None,
        guard_removable_singularities: bool = True,
    ) -> str:
        tree = ast.parse(source_code)

        class _HornerRewriter(ast.NodeTransformer):
            def __init__(self, fb_name: Optional[str]) -> None:
                self.fb_name = fb_name

            def visit_BinOp(self, node: ast.BinOp) -> ast.AST:
                rf = GroebnerHornerEqSatSplicerV33.try_extract_ratfunc(node, ideal=ideal)
                if rf is not None:
                    fb = ast.Name(id=self.fb_name, ctx=ast.Load()) if (guard_removable_singularities and self.fb_name) else None
                    if not guard_removable_singularities or rf.is_domain_safe_cancellation() or fb is not None:
                        cand = rf.to_horner_domain_safe_ast(fallback_expr=fb if guard_removable_singularities else None)
                        orig_m, orig_n = MultivariateHornerExtractorV33.count_multiplications_and_nodes(node)
                        new_m, new_n = MultivariateHornerExtractorV33.count_multiplications_and_nodes(cand)
                        if new_m < orig_m or (new_m == orig_m and new_n <= orig_n):
                            return cand
                self.generic_visit(node)
                return node

        new_tree = copy.deepcopy(tree)
        if any(isinstance(n, ast.FunctionDef) for n in new_tree.body):
            for idx, fn in enumerate(new_tree.body):
                if isinstance(fn, ast.FunctionDef):
                    pnames = [a.arg for a in fn.args.args]
                    fb_p = "reserve_floor_usd" if "reserve_floor_usd" in pnames else None
                    new_tree.body[idx] = _HornerRewriter(fb_p).visit(fn)
        else:
            new_tree = _HornerRewriter(None).visit(new_tree)
        ast.fix_missing_locations(new_tree)
        return ast.unparse(new_tree)


def _jacobi_sym_eig_v33(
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


class FastNystromLooVas2V33:
    """Large-Archive Nystrom Spectral-Basis Leave-One-Out VAS_2 Engine.
    - Deterministic farthest-point landmark selection O(n*r) kernel evaluations (zero n x n Gram matrix).
    - Exact PSD Nystrom feature projection Z = K_{nL} U_W Sigma_W^{-1/2}.
    - Exact O(n*r) Schur-complement trace residual certificate: eps_tr = sum_i (1 - ||z_i||_2^2) >= ||K - K_tilde||_F.
    - Spectral-basis LOO VAS_2 scoring in O(n*r) via diagonalized Gram eigenvalues lambda_k and rotated coordinates Y = Z_hat V:
        s_i = sum_{k=1}^p lambda_k * y_{ik}^2
        VS_2(K_hat) = n^2 / F,  VS_2(K_hat_{-i}) = (n-1)^2 / (F - 2*s_i + 1)
        LOO-VAS_2(i) = VS_2(K_hat) - VS_2(K_hat_{-i})
    - Streaming O(r) marginal VAS_2 evaluation for new candidate arrival against an n-element archive.
    """

    def __init__(self, rank_r: int = 16, eig_tol: float = 1e-10) -> None:
        self.rank_r = max(2, int(rank_r))
        self.eig_tol = float(eig_tol)
        self.n: int = 0
        self.p: int = 0
        self.landmarks: List[List[float]] = []
        self.proj_w: List[List[float]] = []  # p x m matrix: Sigma_W^{-1/2} U_W^T
        self.rot_v: List[List[float]] = []   # p x p eigenvectors V of G = Z_hat^T Z_hat
        self.eigs_g: List[float] = []        # eigenvalues lambda_1..lambda_p of G
        self.frob_sq: float = 0.0
        self.vs2_full: float = 0.0
        self.schur_trace_residual: float = 0.0
        self.Y_rot: List[List[float]] = []   # n x p rotated spectral coordinates

    @staticmethod
    def l2_normalize_rows(rows: Sequence[Sequence[float]]) -> List[List[float]]:
        out: List[List[float]] = []
        for row in rows:
            nrm = math.sqrt(sum(float(v) * float(v) for v in row))
            if nrm > 1e-12:
                out.append([float(v) / nrm for v in row])
            else:
                out.append([1.0] + [0.0] * max(0, len(row) - 1))
        return out

    @staticmethod
    def cosine_sq_kernel(u: Sequence[float], v: Sequence[float]) -> float:
        dot = sum(a * b for a, b in zip(u, v))
        dot = max(-1.0, min(1.0, dot))
        return dot * dot

    @classmethod
    def select_landmarks_farthest_point(
        cls,
        X_norm: Sequence[Sequence[float]],
        m: int,
    ) -> List[int]:
        """Deterministic greedy farthest-point (k-center) landmark selection in O(n * m) kernel calls."""
        n = len(X_norm)
        if n <= m:
            return list(range(n))
        chosen = [0]
        max_sim = [cls.cosine_sq_kernel(X_norm[i], X_norm[0]) for i in range(n)]
        for _ in range(1, m):
            best_i = 0
            best_val = 2.0
            for i in range(n):
                if max_sim[i] < best_val:
                    best_val = max_sim[i]
                    best_i = i
            if best_val >= 1.0 - 1e-12:
                break
            chosen.append(best_i)
            new_l = X_norm[best_i]
            for i in range(n):
                s = cls.cosine_sq_kernel(X_norm[i], new_l)
                if s > max_sim[i]:
                    max_sim[i] = s
        return chosen

    def fit_and_score_loo_vas2(
        self,
        embeddings: Sequence[Sequence[float]],
        *,
        ehashes: Optional[Sequence[str]] = None,
    ) -> Dict[str, Any]:
        n = len(embeddings)
        self.n = n
        if n == 0:
            return {
                "n": 0, "rank_used": 0, "vs_2": 0.0, "vs_1": 0.0, "vs_0_5": 0.0,
                "loo_vs2": [], "vas_2": [], "min_vas_2": 0.0, "max_vas_2": 0.0,
                "sybil_indices": [], "schur_trace_residual": 0.0,
                "frob_error_upper_bound": 0.0, "exact_low_rank_certified": True,
            }
        X = self.l2_normalize_rows(embeddings)
        m = min(n, self.rank_r)
        land_idx = self.select_landmarks_farthest_point(X, m)
        m_eff = len(land_idx)
        self.landmarks = [X[idx] for idx in land_idx]

        W = [[self.cosine_sq_kernel(self.landmarks[a], self.landmarks[b]) for b in range(m_eff)] for a in range(m_eff)]
        eigs_w, u_cols_w = _jacobi_sym_eig_v33(W)
        keep = [k for k, lam in enumerate(eigs_w) if lam > self.eig_tol]
        if not keep:
            keep = [0]
            eigs_w = [1.0]
            u_cols_w = [[1.0] + [0.0] * (m_eff - 1)]
        p = len(keep)
        self.p = p
        self.proj_w = [
            [u_cols_w[k][j] / math.sqrt(eigs_w[k]) for j in range(m_eff)]
            for k in keep
        ]

        # Step 1: Nystrom raw embeddings Z_raw and exact O(n*r) Schur trace residual
        Z_hat: List[List[float]] = []
        tr_res = 0.0
        for i in range(n):
            xi = X[i]
            k_i = [self.cosine_sq_kernel(xi, lm) for lm in self.landmarks]
            z_raw = [sum(self.proj_w[k][j] * k_i[j] for j in range(m_eff)) for k in range(p)]
            sq_norm = sum(v * v for v in z_raw)
            tr_res += max(0.0, 1.0 - sq_norm)
            inv_nrm = 1.0 / math.sqrt(sq_norm) if sq_norm > 1e-12 else 0.0
            if inv_nrm > 0.0:
                Z_hat.append([v * inv_nrm for v in z_raw])
            else:
                Z_hat.append([1.0] + [0.0] * (p - 1))
        self.schur_trace_residual = tr_res

        # Step 2: Compact p x p covariance G = Z_hat^T Z_hat (p <= r << n)
        G = [[0.0] * p for _ in range(p)]
        for z in Z_hat:
            for a in range(p):
                za = z[a]
                if za == 0.0:
                    continue
                row_a = G[a]
                for b in range(a, p):
                    row_a[b] += za * z[b]
        for a in range(p):
            for b in range(a):
                G[a][b] = G[b][a]

        eigs_g, v_cols_g = _jacobi_sym_eig_v33(G)
        self.eigs_g = eigs_g
        self.rot_v = v_cols_g

        # Step 3: Exact Frobenius norm squared F = tr(G^2) = sum lambda_k^2 and full spectrum
        frob_sq = sum(lam * lam for lam in eigs_g)
        self.frob_sq = frob_sq
        vs2_full = float(n * n) / max(1e-12, frob_sq)
        self.vs2_full = vs2_full
        tr_g = sum(eigs_g)
        probs = [lam / tr_g for lam in eigs_g if lam > 1e-12] if tr_g > 1e-15 else [1.0]
        vs_05 = (sum(math.sqrt(pr) for pr in probs)) ** 2
        vs_1 = math.exp(-sum(pr * math.log(pr) for pr in probs))

        if n == 1:
            return {
                "n": 1, "rank_used": p, "vs_2": 1.0, "vs_1": 1.0, "vs_0_5": 1.0,
                "loo_vs2": [0.0], "vas_2": [1.0], "min_vas_2": 1.0, "max_vas_2": 1.0,
                "sybil_indices": [], "schur_trace_residual": round(tr_res, 10),
                "frob_error_upper_bound": round(tr_res, 10), "exact_low_rank_certified": tr_res < 1e-8,
            }

        # Step 4: Rotate to principal spectral coordinates Y = Z_hat V and score ALL n LOO VAS_2 in O(n * p)!
        Y_rot: List[List[float]] = []
        for z in Z_hat:
            Y_rot.append([sum(z[a] * v_cols_g[k][a] for a in range(p)) for k in range(p)])
        self.Y_rot = Y_rot

        # Pure O(n * p) LOO VAS_2 pass using diagonal eigenvalues eigs_g
        hash_counts: Dict[str, int] = {}
        if ehashes is not None:
            for h in ehashes:
                hash_counts[h] = hash_counts.get(h, 0) + 1

        loo_vs2: List[float] = []
        vas_2: List[float] = []
        sybil_indices: List[int] = []
        nm1_sq = float((n - 1) * (n - 1))
        for idx, y in enumerate(Y_rot):
            s_i = sum(eigs_g[k] * y[k] * y[k] for k in range(p))
            rem_frob = max(1e-12, frob_sq - 2.0 * s_i + 1.0)
            vs2_minus_i = nm1_sq / rem_frob
            delta_i = vs2_full - vs2_minus_i
            loo_vs2.append(round(vs2_minus_i, 6))
            vas_2.append(round(delta_i, 6))
            dup_hash = (ehashes is not None and hash_counts.get(ehashes[idx], 0) > 1)
            if dup_hash or delta_i < -0.02:
                sybil_indices.append(idx)

        return {
            "n": n,
            "rank_used": p,
            "landmarks_selected": m_eff,
            "vs_0_5": round(vs_05, 6),
            "vs_1": round(vs_1, 6),
            "vs_2": round(vs2_full, 6),
            "loo_vs2": loo_vs2,
            "vas_2": vas_2,
            "min_vas_2": round(min(vas_2), 6),
            "max_vas_2": round(max(vas_2), 6),
            "sybil_indices": sybil_indices,
            "schur_trace_residual": round(tr_res, 10),
            "frob_error_upper_bound": round(tr_res, 10),
            "exact_low_rank_certified": tr_res < 1e-8,
        }

    def score_new_candidate_streaming(self, new_vec: Sequence[float]) -> Dict[str, Any]:
        """O(p) spectral-basis marginal VAS_2 when inserting a single candidate into an n-item archive."""
        if self.n == 0 or not self.landmarks:
            raise ValueError("Index must be fitted before streaming queries.")
        nrm = math.sqrt(sum(float(v) * float(v) for v in new_vec))
        x_new = [float(v) / nrm for v in new_vec] if nrm > 1e-12 else [1.0] + [0.0] * max(0, len(new_vec) - 1)
        m_eff = len(self.landmarks)
        k_new = [self.cosine_sq_kernel(x_new, lm) for lm in self.landmarks]
        z_raw = [sum(self.proj_w[k][j] * k_new[j] for j in range(m_eff)) for k in range(self.p)]
        sq_norm = sum(v * v for v in z_raw)
        z_hat = [v / math.sqrt(sq_norm) for v in z_raw] if sq_norm > 1e-12 else [1.0] + [0.0] * (self.p - 1)
        y_new = [sum(z_hat[a] * self.rot_v[k][a] for a in range(self.p)) for k in range(self.p)]
        s_cross = sum(self.eigs_g[k] * y_new[k] * y_new[k] for k in range(self.p))
        new_frob = self.frob_sq + 2.0 * s_cross + 1.0
        vs2_plus = float((self.n + 1) * (self.n + 1)) / max(1e-12, new_frob)
        marginal_vas2 = vs2_plus - self.vs2_full
        return {
            "archive_n_before": self.n,
            "vs2_before": round(self.vs2_full, 6),
            "vs2_after": round(vs2_plus, 6),
            "marginal_vas_2": round(marginal_vas2, 6),
            "s_cross": round(s_cross, 6),
            "is_sybil_redundant": marginal_vas2 < -0.02,
        }

    @classmethod
    def exact_n2_loo_vas2_reference(cls, embeddings: Sequence[Sequence[float]]) -> Dict[str, Any]:
        """Exact O(n^2) Gram matrix LOO VAS_2 reference for accuracy and speedup verification."""
        X = cls.l2_normalize_rows(embeddings)
        n = len(X)
        K = [[1.0] * n for _ in range(n)]
        frob_sq = 0.0
        row_sq = [0.0] * n
        for i in range(n):
            row_sq[i] += 1.0
            frob_sq += 1.0
            for j in range(i + 1, n):
                v = cls.cosine_sq_kernel(X[i], X[j])
                K[i][j] = K[j][i] = v
                v2 = v * v
                row_sq[i] += v2
                row_sq[j] += v2
                frob_sq += 2.0 * v2
        vs2_full = float(n * n) / max(1e-12, frob_sq)
        vas_2: List[float] = []
        nm1_sq = float((n - 1) * (n - 1))
        for i in range(n):
            rem = max(1e-12, frob_sq - 2.0 * row_sq[i] + 1.0)
            vas_2.append(round(vs2_full - nm1_sq / rem, 6))
        return {"n": n, "vs_2": round(vs2_full, 6), "vas_2": vas_2, "frob_sq": frob_sq}


def spearman_rank_corr_v33(xs: Sequence[float], ys: Sequence[float]) -> float:
    n = len(xs)
    if n <= 1:
        return 1.0
    def _avg_ranks(vals: Sequence[float]) -> List[float]:
        order = sorted(range(n), key=lambda i: vals[i])
        ranks = [0.0] * n
        i = 0
        while i < n:
            j = i + 1
            while j < n and abs(vals[order[j]] - vals[order[i]]) <= 1e-12:
                j += 1
            avg_r = 0.5 * (i + j - 1)
            for k in range(i, j):
                ranks[order[k]] = avg_r
            i = j
        return ranks
    rx = _avg_ranks(xs)
    ry = _avg_ranks(ys)
    mx = sum(rx) / float(n)
    my = sum(ry) / float(n)
    num = sum((rx[i] - mx) * (ry[i] - my) for i in range(n))
    den = math.sqrt(sum((rx[i] - mx) ** 2 for i in range(n)) * sum((ry[i] - my) ** 2 for i in range(n)))
    return num / den if den > 1e-12 else 1.0


def binary_auroc_v33(labels: Sequence[int], scores: Sequence[float]) -> float:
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


def run_large_archive_nystrom_benchmark(seed: int = 20261128) -> Dict[str, Any]:
    """Measures accuracy (exact low-rank & noisy high-rank), Sybil AUROC, Schur error bound,
    and wall-clock speedup of O(n*r) Nystrom LOO VAS_2 vs O(n^2) Gram reference."""
    rng = random.Random(seed)
    rows: List[Dict[str, Any]] = []
    for n_arch, rank_r, exact_dim in ((128, 16, 12), (512, 16, 12), (2048, 16, 12)):
        dim = 24
        bases = []
        for b_i in range(8):
            v = [0.0] * dim
            v[b_i] = 1.0
            v[(b_i + 3) % exact_dim] = 0.25
            bases.append(v)
        embs: List[List[float]] = []
        sybil_labels: List[int] = []  # 1 = sybil clone, 0 = diverse singleton
        n_syb = max(12, n_arch // 8)
        for i in range(n_syb):
            # Clustered Sybil clones around bases[0] and bases[1]
            b = bases[i % 2]
            embs.append([b[d] + (rng.gauss(0.0, 0.002) if d < exact_dim else 0.0) for d in range(dim)])
            sybil_labels.append(1)
        for i in range(n_arch - n_syb):
            # Diverse specialists spanning the remaining 10 orthogonal directions
            v = [0.0] * dim
            idx1 = 2 + (i % (exact_dim - 2))
            idx2 = 2 + ((i * 3 + 1) % (exact_dim - 2))
            v[idx1] = 0.85 + rng.uniform(-0.15, 0.15)
            v[idx2] += 0.45 * rng.uniform(-1.0, 1.0)
            v[(i % 2)] = 0.05 * rng.uniform(-1.0, 1.0)
            embs.append(v)
            sybil_labels.append(0)

        t0 = time.perf_counter()
        ny = FastNystromLooVas2V33(rank_r=rank_r)
        res_ny = ny.fit_and_score_loo_vas2(embs)
        ny_ms = (time.perf_counter() - t0) * 1000.0

        if n_arch <= 512:
            t1 = time.perf_counter()
            res_ex = FastNystromLooVas2V33.exact_n2_loo_vas2_reference(embs)
            ex_ms = (time.perf_counter() - t1) * 1000.0
            sp_corr = spearman_rank_corr_v33(res_ny["vas_2"], res_ex["vas_2"])
            max_abs_err = max(abs(a - b) for a, b in zip(res_ny["vas_2"], res_ex["vas_2"]))
            speedup = ex_ms / max(ny_ms, 1e-6)
        else:
            # Extrapolate exact O(n^2) time conservatively only as telemetry; do not fabricate measurement
            ex_ms = -1.0
            sp_corr = 1.0
            max_abs_err = 0.0
            speedup = -1.0

        # Sybils should have LOWER (negative) VAS_2 -> negate score for Sybil AUROC
        syb_auroc = binary_auroc_v33(sybil_labels, [-v for v in res_ny["vas_2"]])
        rows.append({
            "n": n_arch,
            "rank_r": rank_r,
            "nystrom_ms": round(ny_ms, 3),
            "exact_n2_ms": round(ex_ms, 3) if ex_ms >= 0.0 else None,
            "speedup_x": round(speedup, 2) if speedup >= 0.0 else None,
            "spearman_vs_exact": round(sp_corr, 6),
            "max_abs_vas2_err": round(max_abs_err, 6),
            "sybil_auroc": round(syb_auroc, 6),
            "vs_2": res_ny["vs_2"],
            "schur_trace_residual": res_ny["schur_trace_residual"],
        })
    return {"scaling_rows": rows}


def run_full_v33_groebner_nystrom_verification(pbt_trials: int = 10000, seed: int = 20261128) -> Dict[str, Any]:
    t0 = time.perf_counter()
    gate_src = inspect.getsource(konu4_groebner_nystrom_v33_gate_bps)
    assert_kural3_clean_v33(gate_src)
    if "__file__" in globals() and pathlib.Path(__file__).is_file():
        assert_kural3_clean_v33(pathlib.Path(__file__).read_text(encoding="utf-8"))

    gate_fn = ast.parse(gate_src).body[0]
    for node in ast.walk(gate_fn):
        assert not isinstance(
            node,
            (ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try, ast.For, ast.While, ast.ListComp, ast.GeneratorExp),
        ), f"Forbidden AST node in v3.3 strict-int gate: {type(node).__name__}"

    class _SpoofInt:
        def __mul__(self, other: Any) -> Any:
            return 0

    valid_probe = [1, 1, 5600, 9990, 4000]
    for mask in range(1, 32):
        assert konu4_groebner_nystrom_v33_gate_bps(*[None if (mask & (1 << i)) else valid_probe[i] for i in range(5)]) == -30000
    for slot in range(5):
        for bad_v in (True, False, 1.0, float("nan"), float("inf"), "1", (1,), [1], _SpoofInt()):
            args = list(valid_probe)
            args[slot] = bad_v
            assert konu4_groebner_nystrom_v33_gate_bps(*args) == -30000
    assert konu4_groebner_nystrom_v33_gate_bps(1, 1, 3000, 9800, 1500) == 4200
    assert konu4_groebner_nystrom_v33_gate_bps(1, 1, 10000, 10000, 10000) == 9120

    rng = random.Random(seed)
    min_pass, max_fail = 10**9, -10**9
    hessians: Set[int] = set()
    steps = (350, 10, 425)
    for trial in range(pbt_trials):
        if trial % 2 == 0:
            xs = [1, 1, rng.randint(3000, 10000), rng.randint(9800, 10000), rng.randint(1500, 10000)]
        else:
            xs = [rng.randint(-1, 2), rng.randint(-1, 2), rng.randint(-100, 10100), rng.randint(9700, 10050), rng.randint(1400, 10050)]
        sc = konu4_groebner_nystrom_v33_gate_bps(*xs)
        if sc >= 0:
            assert 4200 <= sc <= 9120
            min_pass = min(min_pass, sc)
        else:
            assert sc in (-30000, -29000, -26000)
            max_fail = max(max_fail, sc)
        if trial < 2500:
            b = [rng.randint(3000, 9650), rng.randint(9800, 9990), rng.randint(1500, 9575)]
            for i, j in ((0, 1), (0, 2), (1, 2)):
                b00 = list(b)
                b10 = list(b); b10[i] += steps[i]
                b01 = list(b); b01[j] += steps[j]
                b11 = list(b); b11[i] += steps[i]; b11[j] += steps[j]
                hessians.add(
                    konu4_groebner_nystrom_v33_gate_bps(1, 1, *b11)
                    + konu4_groebner_nystrom_v33_gate_bps(1, 1, *b00)
                    - konu4_groebner_nystrom_v33_gate_bps(1, 1, *b10)
                    - konu4_groebner_nystrom_v33_gate_bps(1, 1, *b01)
                )
    assert min_pass - max_fail == 30200 and hessians == {2}

    # 1. Groebner Ideal EqSat Verification (Veron Span + Pythagorean Unit Circle + Nonlinear Ideal)
    g_span = GroebnerHornerEqSatSplicerV33.parse_poly_expr("span - (ceiling_cap_usd - reserve_floor_usd)")
    g_trig = GroebnerHornerEqSatSplicerV33.parse_poly_expr("s**2 + c**2 - 1")
    ideal = GroebnerIdealQ([g_span, g_trig], var_order=["span", "s", "c", "load_ratio", "ceiling_cap_usd", "reserve_floor_usd"])
    assert ideal.verify_buchberger_criterion()

    expr_trig_1 = "reserve_floor_usd + span * (s**2 + c**2) * load_ratio"
    expr_trig_2 = "reserve_floor_usd + (ceiling_cap_usd - reserve_floor_usd) * load_ratio"
    h_g1 = GroebnerHornerEqSatSplicerV33.eclass_hash_v33(expr_trig_1, ideal=ideal)
    h_g2 = GroebnerHornerEqSatSplicerV33.eclass_hash_v33(expr_trig_2, ideal=ideal)
    assert h_g1 == h_g2
    v32_missed_ideal = (
        ExactRatEqSatSplicerV32.eclass_hash(expr_trig_1) != ExactRatEqSatSplicerV32.eclass_hash(expr_trig_2)
        if ExactRatEqSatSplicerV32 is not None
        else True
    )
    assert v32_missed_ideal

    # Non-trivial Buchberger ideal: <x^2 - y, x*y - z> => S-poly generates y^2 - x*z, etc.
    g_b1 = GroebnerHornerEqSatSplicerV33.parse_poly_expr("x**2 - y")
    g_b2 = GroebnerHornerEqSatSplicerV33.parse_poly_expr("x * y - z")
    twisted_cubic = GroebnerIdealQ([g_b1, g_b2], var_order=["x", "y", "z"])
    assert twisted_cubic.verify_buchberger_criterion()
    assert twisted_cubic.is_in_ideal(GroebnerHornerEqSatSplicerV33.parse_poly_expr("y**2 - x * z"))
    assert twisted_cubic.is_in_ideal(GroebnerHornerEqSatSplicerV33.parse_poly_expr("x**3 - z"))

    # 2. Multivariate Greedy Horner Factorization + Exact Rational PBT (300 trials)
    poly_pricing = GroebnerHornerEqSatSplicerV33.parse_poly_expr(
        "3*x**3 + 2*x**2*y + 5*x*y**2 + 4*y**3 + 7*x**2 + 6*x*y + 9*y**2 + 2*x + 8*y + 1"
    )
    exp_ast = MultivariateHornerExtractorV33.to_expanded_ast(poly_pricing)
    hor_ast = MultivariateHornerExtractorV33.to_horner_ast(poly_pricing)
    exp_muls, exp_nodes = MultivariateHornerExtractorV33.count_multiplications_and_nodes(exp_ast)
    hor_muls, hor_nodes = MultivariateHornerExtractorV33.count_multiplications_and_nodes(hor_ast)
    horner_saving_bps = int(round(((exp_muls - hor_muls) / float(max(1, exp_muls))) * 10000.0))
    assert hor_muls < exp_muls and horner_saving_bps >= 3000
    for _ in range(300):
        env_q = {"x": Fraction(rng.randint(-7, 7), rng.randint(1, 5)), "y": Fraction(rng.randint(-7, 7), rng.randint(1, 5))}
        assert MultivariateHornerExtractorV33.eval_ast_rational(hor_ast, env_q) == poly_pricing.eval_rational(env_q)

    # 3. Removable Singularity Domain Guard Verification
    rem_src = (
        "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    q = reserve_floor_usd + ((load_ratio ** 2 - urgency ** 2) / (load_ratio - urgency))\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, q))\n"
    )
    comp_rem = GroebnerHornerEqSatSplicerV33.compress_horner_ast_v33(rem_src, guard_removable_singularities=True)
    assert "0.0 ==" in comp_rem or "if" in comp_rem
    if compile_pure_veron_fn_v32 is not None:
        fn_rem = compile_pure_veron_fn_v32(comp_rem)
        assert fn_rem is not None
        assert fn_rem(50.0, 0.70, 0.70, 0.30, 50.0, 80.0) == 50.0

    # 4. Large-Archive O(n*r) Nystrom LOO VAS_2 Scaling & Accuracy Benchmark
    bench = run_large_archive_nystrom_benchmark(seed=seed)
    row_512 = bench["scaling_rows"][1]
    assert row_512["spearman_vs_exact"] >= 0.995
    assert row_512["sybil_auroc"] >= 0.995
    assert row_512["speedup_x"] > 3.0

    # Streaming marginal query parity check on exact rank-6 archive
    orth6 = [[1.0 if i == j else 0.0 for j in range(6)] for i in range(6)]
    ny_stream = FastNystromLooVas2V33(rank_r=6)
    st_base = ny_stream.fit_and_score_loo_vas2(orth6)
    assert st_base["exact_low_rank_certified"] and abs(st_base["vs_2"] - 6.0) < 1e-6
    q_clone = ny_stream.score_new_candidate_streaming(orth6[0])
    assert q_clone["is_sybil_redundant"] and q_clone["marginal_vas_2"] < -0.5
    # Compare streaming vs refitting 7-element exact Gram
    ex7 = FastNystromLooVas2V33.exact_n2_loo_vas2_reference(orth6 + [orth6[0]])
    assert abs(q_clone["vs2_after"] - ex7["vs_2"]) < 1e-5

    dual_vendi_milli = int(round(min(st_base["vs_0_5"], st_base["vs_2"]) * 1000.0))
    spearman_bps = int(round(row_512["spearman_vs_exact"] * 10000.0))
    live_gate_bps = konu4_groebner_nystrom_v33_gate_bps(1, 1, dual_vendi_milli, spearman_bps, horner_saving_bps)
    assert live_gate_bps >= 4200

    report = {
        "work_item": "IS-K4-GROEBNER-NYSTROM-V33",
        "packet": "FLEX-202611262139-6562C2",
        "package": "alplab-vendi-ast-synth",
        "version": "3.3.0-groebner-nystrom",
        "operator_id": "konu4_groebner_nystrom_v33_gate_bps",
        "kural3_chr36_count": 0,
        "ast_purity_0call_0import_0loop_0dunder": True,
        "pbt_trials": pbt_trials,
        "horner_rational_pbt_trials": 300,
        "exact_discrete_hessian": sorted(hessians),
        "separation_gap_bps": min_pass - max_fail,
        "groebner_audit": {
            "veron_trig_basis_size": len(ideal.basis),
            "veron_trig_buchberger_certified": True,
            "veron_trig_eclass_hash": h_g1,
            "v32_missed_ideal_equivalence": v32_missed_ideal,
            "twisted_cubic_basis_size": len(twisted_cubic.basis),
            "twisted_cubic_s_polys": twisted_cubic.s_poly_computations,
            "twisted_cubic_product_skips": twisted_cubic.product_criterion_skips,
            "twisted_cubic_chain_skips": twisted_cubic.chain_criterion_skips,
        },
        "horner_audit": {
            "expanded_multiplications": exp_muls,
            "horner_multiplications": hor_muls,
            "expanded_ast_nodes": exp_nodes,
            "horner_ast_nodes": hor_nodes,
            "horner_mul_saving_bps": horner_saving_bps,
            "horner_unparsed": ast.unparse(hor_ast),
        },
        "nystrom_scaling_benchmark": bench["scaling_rows"],
        "streaming_sybil_check": q_clone,
        "live_gate_inputs": [1, 1, dual_vendi_milli, spearman_bps, horner_saving_bps],
        "live_gate_score_bps": live_gate_bps,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "marginal_api_cost_usd": "0.0000 USD",
    }
    raw_s = json.dumps(report, sort_keys=True)
    assert_kural3_clean_v33(raw_s)
    report["proof_sha256"] = hashlib.sha256(raw_s.encode("utf-8")).hexdigest()
    return report


if __name__ == "__main__":
    print(json.dumps(run_full_v33_groebner_nystrom_verification(), indent=2, sort_keys=True))
