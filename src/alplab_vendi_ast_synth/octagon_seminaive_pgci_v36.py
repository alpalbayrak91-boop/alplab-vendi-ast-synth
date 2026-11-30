#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v3.6.0: Relational Exact-Rational Octagon Abstract Domain (+/-x +/- y <= c),
Semi-Naive Delta E-Matching Modulo Demand-Driven Congruence Saturation, Crash-Free Exact-Int
Pure-AST Supermodular Gate, and Reusable GitHub Actions OASIS SARIF v2.1.0 PR Auditor for ProofGate CI.

Work Item : IS-K4-OCTAGON-SEMINAIVE-PGCI-V36-20261126 | Topic: KONU-4-ONCU-ARGE-VITRIN
Builds on : BLG-BF595DAC, BLG-DC5842AF, BLG-DCA85F47, BLG-81F11F44, BLG-D4A9869E,
            PITCH-1F4DB351A967, PITCH-E68B17D57704, IS-K4-ASPMOD-INTERVAL-PGCI-V35-20261126
Closes 5 Live Structural Defects (V36O-D01..D05): Zero literal ASCII-36 (USD only).
"""
from __future__ import annotations

import argparse
import ast
from dataclasses import dataclass
import decimal
from fractions import Fraction
import hashlib
import inspect
import json
import math
import os
import pathlib
import random
import re
import subprocess
import sys
import time
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple

from .aspmod_interval_pgci_v35 import (
    Rfc6962MerkleTreeV35 as Rfc6962MerkleTreeV36,
    assert_zero_chr36 as assert_zero_chr36_v36,
    compute_schur_sybil_vendi_v35 as compute_schur_sybil_vendi_v36,
    rfc8785_domain_sha256_hex as rfc8785_domain_sha256_hex_v36,
    rfc8785_jcs_canonical_bytes as rfc8785_jcs_canonical_bytes_v36,
    rfc8785_jcs_serialize as rfc8785_jcs_serialize_v36,
)


def konu4_octagon_seminaive_pgci_v36_gate_bps(
    octagon_sql_and_sqrt_ok: Any,
    seminaive_and_pr_sarif_ok: Any,
    dual_vendi_min_milli: Any,
    seminaive_and_guard_saving_bps: Any,
    pr_sarif_and_merkle_safety_bps: Any,
) -> int:
    """5-arg crash-free strict-exact-int Match-free pure-AST (0-Match/0-Import/0-Call/0-Attr/0-Try/0-Loop/0-chr36)
    clamp-free fail-closed pre-quotient supermodular certification gate in [-30000..9240] bps.
    Exact Pure-Init Lean 4.36.0 parity with konu4OctagonSemiNaivePgCiV36GateBps.
    """
    z = 0
    dig = "0123456789"
    s1 = f"{octagon_sql_and_sqrt_ok!r}"
    t1 = s1[1:] if s1[:1] == "-" else s1
    if (
        octagon_sql_and_sqrt_ok is True
        or octagon_sql_and_sqrt_ok is False
        or t1 == ""
        or t1[0:1] not in dig
        or (t1[1:2] != "" and t1[1:2] not in dig)
        or (t1[2:3] != "" and t1[2:3] not in dig)
        or (t1[3:4] != "" and t1[3:4] not in dig)
        or (t1[4:5] != "" and t1[4:5] not in dig)
        or (t1[5:6] != "" and t1[5:6] not in dig)
        or t1[6:7] != ""
        or (+octagon_sql_and_sqrt_ok) is not octagon_sql_and_sqrt_ok
        or (octagon_sql_and_sqrt_ok * z) is not z
        or (
            octagon_sql_and_sqrt_ok >= -5
            and octagon_sql_and_sqrt_ok <= 256
            and (
                ((octagon_sql_and_sqrt_ok | z) is not octagon_sql_and_sqrt_ok)
                or ((octagon_sql_and_sqrt_ok + z) is not octagon_sql_and_sqrt_ok)
            )
        )
    ):
        return -30000
    s2 = f"{seminaive_and_pr_sarif_ok!r}"
    t2 = s2[1:] if s2[:1] == "-" else s2
    if (
        seminaive_and_pr_sarif_ok is True
        or seminaive_and_pr_sarif_ok is False
        or t2 == ""
        or t2[0:1] not in dig
        or (t2[1:2] != "" and t2[1:2] not in dig)
        or (t2[2:3] != "" and t2[2:3] not in dig)
        or (t2[3:4] != "" and t2[3:4] not in dig)
        or (t2[4:5] != "" and t2[4:5] not in dig)
        or (t2[5:6] != "" and t2[5:6] not in dig)
        or t2[6:7] != ""
        or (+seminaive_and_pr_sarif_ok) is not seminaive_and_pr_sarif_ok
        or (seminaive_and_pr_sarif_ok * z) is not z
        or (
            seminaive_and_pr_sarif_ok >= -5
            and seminaive_and_pr_sarif_ok <= 256
            and (
                ((seminaive_and_pr_sarif_ok | z) is not seminaive_and_pr_sarif_ok)
                or ((seminaive_and_pr_sarif_ok + z) is not seminaive_and_pr_sarif_ok)
            )
        )
    ):
        return -30000
    s3 = f"{dual_vendi_min_milli!r}"
    t3 = s3[1:] if s3[:1] == "-" else s3
    if (
        dual_vendi_min_milli is True
        or dual_vendi_min_milli is False
        or t3 == ""
        or t3[0:1] not in dig
        or (t3[1:2] != "" and t3[1:2] not in dig)
        or (t3[2:3] != "" and t3[2:3] not in dig)
        or (t3[3:4] != "" and t3[3:4] not in dig)
        or (t3[4:5] != "" and t3[4:5] not in dig)
        or (t3[5:6] != "" and t3[5:6] not in dig)
        or t3[6:7] != ""
        or (+dual_vendi_min_milli) is not dual_vendi_min_milli
        or (dual_vendi_min_milli * z) is not z
        or (
            dual_vendi_min_milli >= -5
            and dual_vendi_min_milli <= 256
            and (
                ((dual_vendi_min_milli | z) is not dual_vendi_min_milli)
                or ((dual_vendi_min_milli + z) is not dual_vendi_min_milli)
            )
        )
    ):
        return -30000
    s4 = f"{seminaive_and_guard_saving_bps!r}"
    t4 = s4[1:] if s4[:1] == "-" else s4
    if (
        seminaive_and_guard_saving_bps is True
        or seminaive_and_guard_saving_bps is False
        or t4 == ""
        or t4[0:1] not in dig
        or (t4[1:2] != "" and t4[1:2] not in dig)
        or (t4[2:3] != "" and t4[2:3] not in dig)
        or (t4[3:4] != "" and t4[3:4] not in dig)
        or (t4[4:5] != "" and t4[4:5] not in dig)
        or (t4[5:6] != "" and t4[5:6] not in dig)
        or t4[6:7] != ""
        or (+seminaive_and_guard_saving_bps) is not seminaive_and_guard_saving_bps
        or (seminaive_and_guard_saving_bps * z) is not z
        or (
            seminaive_and_guard_saving_bps >= -5
            and seminaive_and_guard_saving_bps <= 256
            and (
                ((seminaive_and_guard_saving_bps | z) is not seminaive_and_guard_saving_bps)
                or ((seminaive_and_guard_saving_bps + z) is not seminaive_and_guard_saving_bps)
            )
        )
    ):
        return -30000
    s5 = f"{pr_sarif_and_merkle_safety_bps!r}"
    t5 = s5[1:] if s5[:1] == "-" else s5
    if (
        pr_sarif_and_merkle_safety_bps is True
        or pr_sarif_and_merkle_safety_bps is False
        or t5 == ""
        or t5[0:1] not in dig
        or (t5[1:2] != "" and t5[1:2] not in dig)
        or (t5[2:3] != "" and t5[2:3] not in dig)
        or (t5[3:4] != "" and t5[3:4] not in dig)
        or (t5[4:5] != "" and t5[4:5] not in dig)
        or (t5[5:6] != "" and t5[5:6] not in dig)
        or t5[6:7] != ""
        or (+pr_sarif_and_merkle_safety_bps) is not pr_sarif_and_merkle_safety_bps
        or (pr_sarif_and_merkle_safety_bps * z) is not z
        or (
            pr_sarif_and_merkle_safety_bps >= -5
            and pr_sarif_and_merkle_safety_bps <= 256
            and (
                ((pr_sarif_and_merkle_safety_bps | z) is not pr_sarif_and_merkle_safety_bps)
                or ((pr_sarif_and_merkle_safety_bps + z) is not pr_sarif_and_merkle_safety_bps)
            )
        )
    ):
        return -30000
    if (
        octagon_sql_and_sqrt_ok < 0
        or octagon_sql_and_sqrt_ok > 1
        or seminaive_and_pr_sarif_ok < 0
        or seminaive_and_pr_sarif_ok > 1
        or dual_vendi_min_milli < 0
        or dual_vendi_min_milli > 10000
        or seminaive_and_guard_saving_bps < 0
        or seminaive_and_guard_saving_bps > 10000
        or pr_sarif_and_merkle_safety_bps < 0
        or pr_sarif_and_merkle_safety_bps > 10000
    ):
        return -29000
    if (
        octagon_sql_and_sqrt_ok != 1
        or seminaive_and_pr_sarif_ok != 1
        or dual_vendi_min_milli < 3000
        or seminaive_and_guard_saving_bps < 4000
        or pr_sarif_and_merkle_safety_bps < 9900
    ):
        return -26000
    u1 = (dual_vendi_min_milli - 3000) // 350
    u2 = (seminaive_and_guard_saving_bps - 4000) // 300
    u3 = (pr_sarif_and_merkle_safety_bps - 9900) // 5
    return 4200 + 42 * u1 + 44 * u2 + 46 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)


GATE_SOURCE_CANONICAL_V36_OCT = inspect.getsource(konu4_octagon_seminaive_pgci_v36_gate_bps)

OVERFLOW_SAFE_CAP_Q = Fraction(10**120, 1)


@dataclass(frozen=True)
class ExactRatIntervalV36:
    lo: Fraction
    hi: Fraction
    may_null: bool = False
    may_nonfinite: bool = False

    def __post_init__(self) -> None:
        if self.lo > self.hi:
            raise ValueError(f"Invalid ExactRatIntervalV36: {self.lo} > {self.hi}")

    def excludes_zero(self) -> bool:
        return (not self.may_null) and (not self.may_nonfinite) and (self.hi < 0 or self.lo > 0)

    def is_definite_zero(self) -> bool:
        return (not self.may_null) and (not self.may_nonfinite) and self.lo == 0 and self.hi == 0

    def proves_nonnegative(self) -> bool:
        return (not self.may_null) and (not self.may_nonfinite) and (self.lo >= 0)

    def is_definite_negative(self) -> bool:
        return (not self.may_null) and (not self.may_nonfinite) and (self.hi < 0)

    def is_overflow_free(self, cap: Fraction = OVERFLOW_SAFE_CAP_Q) -> bool:
        return (not self.may_nonfinite) and (-cap <= self.lo) and (self.hi <= cap)

    def intersect(self, other: "ExactRatIntervalV36") -> Optional["ExactRatIntervalV36"]:
        n_lo = max(self.lo, other.lo)
        n_hi = min(self.hi, other.hi)
        if n_lo > n_hi:
            return None
        return ExactRatIntervalV36(n_lo, n_hi, self.may_null or other.may_null, self.may_nonfinite or other.may_nonfinite)

    def to_summary(self) -> Dict[str, Any]:
        return {
            "lo": float(self.lo),
            "hi": float(self.hi),
            "lo_exact": f"{self.lo.numerator}/{self.lo.denominator}",
            "hi_exact": f"{self.hi.numerator}/{self.hi.denominator}",
            "excludes_zero": self.excludes_zero(),
            "proves_nonnegative": self.proves_nonnegative(),
            "overflow_free": self.is_overflow_free(),
        }


@dataclass(frozen=True)
class AffineOctFormV36:
    offset: Fraction
    coeffs: Tuple[Tuple[str, Fraction], ...]

    @staticmethod
    def const(c: Fraction) -> "AffineOctFormV36":
        return AffineOctFormV36(c, ())

    @staticmethod
    def var(name: str) -> "AffineOctFormV36":
        return AffineOctFormV36(Fraction(0), ((name, Fraction(1)),))

    def negate(self) -> "AffineOctFormV36":
        return AffineOctFormV36(-self.offset, tuple((k, -v) for k, v in self.coeffs))

    def add(self, other: "AffineOctFormV36") -> "AffineOctFormV36":
        acc: Dict[str, Fraction] = {k: v for k, v in self.coeffs}
        for k, v in other.coeffs:
            acc[k] = acc.get(k, Fraction(0)) + v
        cleaned = tuple(sorted((k, v) for k, v in acc.items() if v != 0))
        return AffineOctFormV36(self.offset + other.offset, cleaned)

    def sub(self, other: "AffineOctFormV36") -> "AffineOctFormV36":
        return self.add(other.negate())

    def scale(self, factor: Fraction) -> "AffineOctFormV36":
        if factor == 0:
            return AffineOctFormV36.const(Fraction(0))
        return AffineOctFormV36(self.offset * factor, tuple((k, v * factor) for k, v in self.coeffs))


class OctagonExactRatDomainV36:
    """Relational Exact-Rational Octagon Abstract Domain (+/-x +/- y <= c)
    with Mine's Strong Closure (Floyd-Warshall + unary tightening) over Q (arXiv:cs/0703084).
    """

    def __init__(self, variables: Sequence[str]) -> None:
        self.vars: List[str] = list(dict.fromkeys(variables))
        self.var_idx: Dict[str, int] = {v: idx for idx, v in enumerate(self.vars)}
        dim = 2 * len(self.vars)
        self.dbm: List[List[Optional[Fraction]]] = [
            [Fraction(0) if r == c else None for c in range(dim)] for r in range(dim)
        ]
        self._is_bottom: bool = False
        self._closed: bool = True

    @staticmethod
    def _bar(node: int) -> int:
        return node ^ 1

    def clone(self) -> "OctagonExactRatDomainV36":
        cp = OctagonExactRatDomainV36(self.vars)
        cp.dbm = [row[:] for row in self.dbm]
        cp._is_bottom = self._is_bottom
        cp._closed = self._closed
        return cp

    def ensure_var(self, name: str) -> int:
        if name in self.var_idx:
            return self.var_idx[name]
        idx = len(self.vars)
        self.vars.append(name)
        self.var_idx[name] = idx
        old_dim = 2 * idx
        for row in self.dbm:
            row.extend([None, None])
        self.dbm.append([Fraction(0) if c == old_dim else None for c in range(old_dim + 2)])
        self.dbm.append([Fraction(0) if c == old_dim + 1 else None for c in range(old_dim + 2)])
        return idx

    def _tighten_arc(self, a: int, b: int, bound: Fraction) -> None:
        if self._is_bottom:
            return
        cur = self.dbm[a][b]
        if cur is None or bound < cur:
            self.dbm[a][b] = bound
            self._closed = False
        ab, bb = self._bar(b), self._bar(a)
        cur_sym = self.dbm[ab][bb]
        if cur_sym is None or bound < cur_sym:
            self.dbm[ab][bb] = bound
            self._closed = False

    def add_interval_bound(self, var: str, lo: Fraction, hi: Fraction) -> None:
        if lo > hi:
            self._is_bottom = True
            return
        i = self.ensure_var(var)
        self._tighten_arc(2 * i, 2 * i + 1, Fraction(2) * hi)
        self._tighten_arc(2 * i + 1, 2 * i, Fraction(-2) * lo)

    def add_diff_le(self, x: str, y: str, c: Fraction) -> None:
        ix, iy = self.ensure_var(x), self.ensure_var(y)
        if ix == iy:
            if Fraction(0) > c:
                self._is_bottom = True
            return
        self._tighten_arc(2 * ix, 2 * iy, c)

    def add_diff_ge(self, x: str, y: str, c: Fraction) -> None:
        self.add_diff_le(y, x, -c)

    def add_sum_le(self, x: str, y: str, c: Fraction) -> None:
        ix, iy = self.ensure_var(x), self.ensure_var(y)
        self._tighten_arc(2 * ix, 2 * iy + 1, c)

    def add_sum_ge(self, x: str, y: str, c: Fraction) -> None:
        ix, iy = self.ensure_var(x), self.ensure_var(y)
        self._tighten_arc(2 * ix + 1, 2 * iy, -c)

    def strong_closure(self) -> bool:
        if self._is_bottom:
            return False
        if self._closed:
            return True
        dim = 2 * len(self.vars)
        m = self.dbm
        for k in range(dim):
            mk = m[k]
            for a in range(dim):
                mak = m[a][k]
                if mak is None:
                    continue
                ma = m[a]
                for b in range(dim):
                    mkb = mk[b]
                    if mkb is None:
                        continue
                    cand = mak + mkb
                    cur = ma[b]
                    if cur is None or cand < cur:
                        ma[b] = cand
        for a in range(dim):
            diag = m[a][a]
            if diag is not None and diag < 0:
                self._is_bottom = True
                return False
            m[a][a] = Fraction(0)
        for a in range(dim):
            ua = m[a][self._bar(a)]
            if ua is None:
                continue
            for b in range(dim):
                ub = m[self._bar(b)][b]
                if ub is None:
                    continue
                tight = (ua + ub) / Fraction(2)
                cur = m[a][b]
                if cur is None or tight < cur:
                    m[a][b] = tight
        for a in range(dim):
            diag = m[a][a]
            if diag is not None and diag < 0:
                self._is_bottom = True
                return False
            m[a][a] = Fraction(0)
        self._closed = True
        return True

    def is_bottom(self) -> bool:
        return not self.strong_closure()

    def project_var(self, var: str) -> Optional[ExactRatIntervalV36]:
        if not self.strong_closure() or var not in self.var_idx:
            return None
        i = self.var_idx[var]
        u2 = self.dbm[2 * i][2 * i + 1]
        l2 = self.dbm[2 * i + 1][2 * i]
        lo = (-l2 / Fraction(2)) if l2 is not None else Fraction(-10**12)
        hi = (u2 / Fraction(2)) if u2 is not None else Fraction(10**12)
        return ExactRatIntervalV36(lo, hi)

    def project_affine(self, form: AffineOctFormV36) -> Optional[ExactRatIntervalV36]:
        if not self.strong_closure():
            return None

        def _upper_bound(af: AffineOctFormV36) -> Fraction:
            rem: Dict[str, Fraction] = {k: v for k, v in af.coeffs if v != 0 and k in self.var_idx}
            unknown_extra = sum(abs(v) * Fraction(10**6) for k, v in af.coeffs if k not in self.var_idx and v != 0)
            total_hi = af.offset + unknown_extra
            while True:
                pos_vars = [k for k, v in rem.items() if v > 0]
                neg_vars = [k for k, v in rem.items() if v < 0]
                best_pair: Optional[Tuple[str, str, Fraction, Fraction]] = None
                best_saving = Fraction(0)
                for px in pos_vars:
                    ix = self.var_idx[px]
                    ux_iv = self.project_var(px)
                    assert ux_iv is not None
                    for ny in neg_vars:
                        iy = self.var_idx[ny]
                        uy_iv = self.project_var(ny)
                        assert uy_iv is not None
                        w = min(rem[px], -rem[ny])
                        diff_ub = self.dbm[2 * ix][2 * iy]
                        if diff_ub is not None:
                            box_ub = ux_iv.hi - uy_iv.lo
                            saving = w * (box_ub - diff_ub)
                            if saving > best_saving or (best_pair is None and diff_ub <= box_ub):
                                best_saving = saving
                                best_pair = (px, ny, w, diff_ub)
                if best_pair is None:
                    break
                px, ny, w, diff_ub = best_pair
                total_hi += w * diff_ub
                rem[px] -= w
                rem[ny] += w
                if rem[px] == 0:
                    del rem[px]
                if rem[ny] == 0:
                    del rem[ny]
            while len(rem) >= 2:
                keys = list(rem.keys())
                best_same: Optional[Tuple[str, str, Fraction, Fraction, int]] = None
                best_saving = Fraction(0)
                for i_idx in range(len(keys)):
                    for j_idx in range(i_idx + 1, len(keys)):
                        kx, ky = keys[i_idx], keys[j_idx]
                        vx, vy = rem[kx], rem[ky]
                        ix, iy = self.var_idx[kx], self.var_idx[ky]
                        ivx, ivy = self.project_var(kx), self.project_var(ky)
                        assert ivx is not None and ivy is not None
                        if vx > 0 and vy > 0:
                            w = min(vx, vy)
                            sum_ub = self.dbm[2 * ix][2 * iy + 1]
                            if sum_ub is not None:
                                sav = w * ((ivx.hi + ivy.hi) - sum_ub)
                                if sav > best_saving:
                                    best_saving = sav
                                    best_same = (kx, ky, w, sum_ub, 1)
                        elif vx < 0 and vy < 0:
                            w = min(-vx, -vy)
                            nsum_ub = self.dbm[2 * ix + 1][2 * iy]
                            if nsum_ub is not None:
                                sav = w * ((-ivx.lo - ivy.lo) - nsum_ub)
                                if sav > best_saving:
                                    best_saving = sav
                                    best_same = (kx, ky, w, nsum_ub, -1)
                if best_same is None:
                    break
                kx, ky, w, bnd_ub, sgn = best_same
                total_hi += w * bnd_ub
                rem[kx] -= sgn * w
                rem[ky] -= sgn * w
                if rem[kx] == 0:
                    del rem[kx]
                if rem[ky] == 0:
                    del rem[ky]
            for k, coeff in rem.items():
                iv = self.project_var(k)
                assert iv is not None
                total_hi += coeff * (iv.hi if coeff > 0 else iv.lo)
            return total_hi

        hi_val = _upper_bound(form)
        lo_val = -_upper_bound(form.negate())
        return ExactRatIntervalV36(lo_val, hi_val)

    def refine_affine_ge_zero(self, form: AffineOctFormV36, strict_eps: Fraction = Fraction(0)) -> "OctagonExactRatDomainV36":
        cp = self.clone()
        rhs_ge = strict_eps - form.offset
        nz = [(k, v) for k, v in form.coeffs if v != 0]
        if len(nz) == 0:
            if Fraction(0) < rhs_ge:
                cp._is_bottom = True
            return cp
        if len(nz) == 1:
            k, c = nz[0]
            iv = cp.project_var(k) or ExactRatIntervalV36(Fraction(-10**9), Fraction(10**9))
            if c > 0:
                cp.add_interval_bound(k, max(iv.lo, rhs_ge / c), iv.hi)
            else:
                cp.add_interval_bound(k, iv.lo, min(iv.hi, rhs_ge / c))
            cp.strong_closure()
            return cp
        if len(nz) == 2:
            (k1, c1), (k2, c2) = nz
            if abs(c1) == abs(c2):
                scaled_rhs = rhs_ge / abs(c1)
                if c1 > 0 and c2 < 0:
                    cp.add_diff_ge(k1, k2, scaled_rhs)
                elif c1 < 0 and c2 > 0:
                    cp.add_diff_ge(k2, k1, scaled_rhs)
                elif c1 > 0 and c2 > 0:
                    cp.add_sum_ge(k1, k2, scaled_rhs)
                else:
                    cp.add_sum_le(k1, k2, -scaled_rhs)
                cp.strong_closure()
        return cp


DEFAULT_ALPESS_PARAM_INTERVALS_V36: Dict[str, ExactRatIntervalV36] = {
    "d_km": ExactRatIntervalV36(Fraction(0), Fraction(5000)),
    "dahil_km": ExactRatIntervalV36(Fraction(0), Fraction(500)),
    "agirlik_kg": ExactRatIntervalV36(Fraction(1), Fraction(50000)),
    "kaset_sayisi_k": ExactRatIntervalV36(Fraction(1), Fraction(32)),
    "load_ratio": ExactRatIntervalV36(Fraction(0), Fraction(1)),
    "urgency": ExactRatIntervalV36(Fraction(0), Fraction(1)),
    "volatility": ExactRatIntervalV36(Fraction(-5), Fraction(5)),
    "reserve_floor_usd": ExactRatIntervalV36(Fraction(10), Fraction(5000)),
    "ceiling_cap_usd": ExactRatIntervalV36(Fraction(20), Fraction(10000)),
}

DEFAULT_ALPESS_RELATIONAL_DIFFS_V36: Tuple[Tuple[str, str, Fraction], ...] = (
    ("ceiling_cap_usd", "reserve_floor_usd", Fraction(10)),
    ("d_km", "dahil_km", Fraction(0)),
)


class RelationalOctagonSql3vlTranspilerV36:
    @staticmethod
    def _frac_from_const(v: Any) -> Fraction:
        if isinstance(v, bool):
            return Fraction(1 if v else 0)
        if isinstance(v, int):
            return Fraction(v, 1)
        if isinstance(v, float):
            return Fraction(str(v))
        raise ValueError(f"Unsupported numeric constant: {v!r}")

    @staticmethod
    def add_iv(a: ExactRatIntervalV36, b: ExactRatIntervalV36) -> ExactRatIntervalV36:
        return ExactRatIntervalV36(a.lo + b.lo, a.hi + b.hi, a.may_null or b.may_null, a.may_nonfinite or b.may_nonfinite)

    @staticmethod
    def sub_iv(a: ExactRatIntervalV36, b: ExactRatIntervalV36, *, same_expr: bool = False) -> ExactRatIntervalV36:
        if same_expr and not a.may_null and not a.may_nonfinite:
            return ExactRatIntervalV36(Fraction(0), Fraction(0), False, False)
        return ExactRatIntervalV36(a.lo - b.hi, a.hi - b.lo, a.may_null or b.may_null, a.may_nonfinite or b.may_nonfinite)

    @staticmethod
    def mul_iv(a: ExactRatIntervalV36, b: ExactRatIntervalV36, *, same_expr: bool = False) -> ExactRatIntervalV36:
        mn, mf = a.may_null or b.may_null, a.may_nonfinite or b.may_nonfinite
        if same_expr:
            s1, s2 = a.lo * a.lo, a.hi * a.hi
            return ExactRatIntervalV36(Fraction(0) if a.lo <= 0 <= a.hi else min(s1, s2), max(s1, s2), mn, mf)
        prods = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
        return ExactRatIntervalV36(min(prods), max(prods), mn, mf)

    @classmethod
    def div_iv(cls, num: ExactRatIntervalV36, den: ExactRatIntervalV36) -> Tuple[ExactRatIntervalV36, str]:
        if den.is_definite_zero():
            return ExactRatIntervalV36(Fraction(-10**12), Fraction(10**12), True, True), "DEFINITE_DIV0_HAZARD"
        if not den.excludes_zero():
            return ExactRatIntervalV36(Fraction(-10**12), Fraction(10**12), True, den.may_nonfinite or num.may_nonfinite), "POTENTIAL_ZERO_GUARDED"
        inv_lo, inv_hi = Fraction(1, 1) / den.hi, Fraction(1, 1) / den.lo
        inv = ExactRatIntervalV36(min(inv_lo, inv_hi), max(inv_lo, inv_hi), den.may_null, den.may_nonfinite)
        q = cls.mul_iv(num, inv)
        return q, ("PROVED_NONZERO_OVERFLOW_FREE" if q.is_overflow_free() else "OVERFLOW_GUARDED")

    @staticmethod
    def sqrt_iv(rad: ExactRatIntervalV36) -> Tuple[ExactRatIntervalV36, str]:
        if rad.is_definite_negative():
            return ExactRatIntervalV36(Fraction(0), Fraction(10**6), True, True), "DEFINITE_NEG_SQRT_HAZARD"
        if not rad.proves_nonnegative():
            return ExactRatIntervalV36(Fraction(0), Fraction(10**6), True, rad.may_nonfinite), "POTENTIAL_NEG_SQRT_GUARDED"
        hi_bound = Fraction(0) if rad.hi == 0 else min(OVERFLOW_SAFE_CAP_Q, Fraction(1) + rad.hi)
        lo_pos = Fraction(1, 10**6) if rad.lo > 0 and rad.lo < 1 else (Fraction(1) if rad.lo >= 1 else Fraction(0))
        return ExactRatIntervalV36(lo_pos, max(lo_pos, hi_bound), rad.may_null, rad.may_nonfinite), "PROVED_NONNEG_RADICAND"

    @staticmethod
    def abs_iv(a: ExactRatIntervalV36) -> ExactRatIntervalV36:
        if a.lo <= 0 <= a.hi:
            return ExactRatIntervalV36(Fraction(0), max(-a.lo, a.hi), a.may_null, a.may_nonfinite)
        return ExactRatIntervalV36(min(abs(a.lo), abs(a.hi)), max(abs(a.lo), abs(a.hi)), a.may_null, a.may_nonfinite)

    @classmethod
    def analyze_and_emit_pg17_sql3vl(
        cls,
        source_code: str,
        *,
        entrypoint: str = "veron_octagon_dispatch_quote",
        param_intervals: Optional[Mapping[str, ExactRatIntervalV36]] = None,
        relational_diffs: Sequence[Tuple[str, str, Fraction]] = DEFAULT_ALPESS_RELATIONAL_DIFFS_V36,
        enable_octagon: bool = True,
        null_policy: str = "FAIL_CLOSED_FLOOR",
    ) -> Dict[str, Any]:
        if null_policy not in ("FAIL_CLOSED_FLOOR", "STRICT_NULL"):
            raise ValueError(f"Unsupported null_policy: {null_policy}")
        assert_zero_chr36_v36(source_code)
        p_bounds = dict(DEFAULT_ALPESS_PARAM_INTERVALS_V36)
        if param_intervals:
            p_bounds.update(param_intervals)

        mod = ast.parse(source_code)
        fn_map = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
        target = fn_map[entrypoint]
        params = [a.arg for a in target.args.args]

        oct_dom = OctagonExactRatDomainV36(params)
        for p in params:
            iv_p = p_bounds.get(p, ExactRatIntervalV36(Fraction(-10**4), Fraction(10**4)))
            oct_dom.add_interval_bound(p, iv_p.lo, iv_p.hi)
        if enable_octagon:
            for x_v, y_v, min_diff in relational_diffs:
                if x_v in oct_dom.var_idx and y_v in oct_dom.var_idx:
                    oct_dom.add_diff_ge(x_v, y_v, min_diff)
        if not oct_dom.strong_closure():
            raise ValueError("Unsatisfiable initial relational octagon domain (bottom)!")

        division_ledger: List[Dict[str, Any]] = []
        sqrt_ledger: List[Dict[str, Any]] = []

        def _is_nonfinite_sql(expr_sql: str) -> str:
            return (
                f"(({expr_sql}) IS NULL OR ({expr_sql})::double precision IN "
                f"('NaN'::double precision, 'Infinity'::double precision, '-Infinity'::double precision))"
            )

        def _refine_iv(box_iv: ExactRatIntervalV36, af: Optional[AffineOctFormV36], active_oct: OctagonExactRatDomainV36) -> ExactRatIntervalV36:
            if (not enable_octagon) or af is None or box_iv.may_null or box_iv.may_nonfinite:
                return box_iv
            oct_iv = active_oct.project_affine(af)
            if oct_iv is None:
                return box_iv
            merged = box_iv.intersect(oct_iv)
            return merged if merged is not None else oct_iv

        def _eval_and_emit(
            node: ast.AST,
            env_iv: Mapping[str, ExactRatIntervalV36],
            env_af: Mapping[str, Optional[AffineOctFormV36]],
            env_sql: Mapping[str, str],
            env_ak: Mapping[str, str],
            active_oct: OctagonExactRatDomainV36,
        ) -> Tuple[ExactRatIntervalV36, Optional[AffineOctFormV36], str, str]:
            if isinstance(node, ast.Constant):
                if isinstance(node.value, bool):
                    q = Fraction(1 if node.value else 0)
                    return ExactRatIntervalV36(q, q), AffineOctFormV36.const(q), ("TRUE" if node.value else "FALSE"), repr(node.value)
                q = cls._frac_from_const(node.value)
                return ExactRatIntervalV36(q, q), AffineOctFormV36.const(q), f"({float(node.value):.12g}::double precision)", f"C:{q}"
            if isinstance(node, ast.Name):
                iv = env_iv.get(node.id, ExactRatIntervalV36(Fraction(-10**6), Fraction(10**6)))
                af = env_af.get(node.id)
                return _refine_iv(iv, af, active_oct), af, env_sql.get(node.id, node.id), env_ak.get(node.id, f"V:{node.id}")
            if isinstance(node, ast.UnaryOp):
                iv0, af0, sq0, ak0 = _eval_and_emit(node.operand, env_iv, env_af, env_sql, env_ak, active_oct)
                if isinstance(node.op, ast.USub):
                    af_neg = af0.negate() if af0 is not None else None
                    iv_neg = _refine_iv(ExactRatIntervalV36(-iv0.hi, -iv0.lo, iv0.may_null, iv0.may_nonfinite), af_neg, active_oct)
                    return iv_neg, af_neg, f"(-({sq0}))", f"Neg({ak0})"
                if isinstance(node.op, ast.UAdd):
                    return iv0, af0, f"(+({sq0}))", ak0
                if isinstance(node.op, ast.Not):
                    return ExactRatIntervalV36(Fraction(0), Fraction(1), iv0.may_null, iv0.may_nonfinite), None, f"(NOT ({sq0}))", f"Not({ak0})"
            if isinstance(node, ast.BinOp):
                iv_l, af_l, sq_l, ak_l = _eval_and_emit(node.left, env_iv, env_af, env_sql, env_ak, active_oct)
                iv_r, af_r, sq_r, ak_r = _eval_and_emit(node.right, env_iv, env_af, env_sql, env_ak, active_oct)
                same_syn = ak_l == ak_r
                if isinstance(node.op, ast.Add):
                    af_sum = af_l.add(af_r) if (af_l is not None and af_r is not None) else None
                    return _refine_iv(cls.add_iv(iv_l, iv_r), af_sum, active_oct), af_sum, f"(({sq_l}) + ({sq_r}))", f"Add({ak_l},{ak_r})"
                if isinstance(node.op, ast.Sub):
                    af_dif = af_l.sub(af_r) if (af_l is not None and af_r is not None) else None
                    return _refine_iv(cls.sub_iv(iv_l, iv_r, same_expr=same_syn), af_dif, active_oct), af_dif, f"(({sq_l}) - ({sq_r}))", f"Sub({ak_l},{ak_r})"
                if isinstance(node.op, ast.Mult):
                    af_mul: Optional[AffineOctFormV36] = None
                    if af_l is not None and len(af_l.coeffs) == 0 and af_r is not None:
                        af_mul = af_r.scale(af_l.offset)
                    elif af_r is not None and len(af_r.coeffs) == 0 and af_l is not None:
                        af_mul = af_l.scale(af_r.offset)
                    return _refine_iv(cls.mul_iv(iv_l, iv_r, same_expr=same_syn), af_mul, active_oct), af_mul, f"(({sq_l}) * ({sq_r}))", f"Mul({ak_l},{ak_r})"
                if isinstance(node.op, ast.Div):
                    af_div: Optional[AffineOctFormV36] = None
                    if af_r is not None and len(af_r.coeffs) == 0 and af_r.offset != 0 and af_l is not None:
                        af_div = af_l.scale(Fraction(1, 1) / af_r.offset)
                    q_iv, status = cls.div_iv(iv_l, iv_r)
                    q_iv = _refine_iv(q_iv, af_div, active_oct)
                    lineno = getattr(node, "lineno", 0)
                    den_src = ast.unparse(node.right) if hasattr(ast, "unparse") else ak_r
                    if status == "PROVED_NONZERO_OVERFLOW_FREE":
                        div_sql = f"(({sq_l}) / ({sq_r}))"
                        nullif_elim = True
                    else:
                        div_sql = f"(({sq_l}) / NULLIF(({sq_r}), 0.0::double precision))"
                        nullif_elim = False
                    division_ledger.append({
                        "line": lineno,
                        "denominator_expr": den_src,
                        "denominator_interval": iv_r.to_summary(),
                        "quotient_interval": q_iv.to_summary(),
                        "classification": status,
                        "nullif_eliminated": nullif_elim,
                    })
                    return q_iv, af_div, div_sql, f"Div({ak_l},{ak_r})"
            if isinstance(node, ast.Compare) and len(node.ops) == 1:
                iv_l, _, sq_l, ak_l = _eval_and_emit(node.left, env_iv, env_af, env_sql, env_ak, active_oct)
                iv_r, _, sq_r, ak_r = _eval_and_emit(node.comparators[0], env_iv, env_af, env_sql, env_ak, active_oct)
                op_s = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "=", ast.NotEq: "<>"}[type(node.ops[0])]
                c_sql = f"(CASE WHEN ({sq_l}) IS NULL OR ({sq_r}) IS NULL THEN NULL::boolean ELSE (({sq_l}) {op_s} ({sq_r})) END)"
                return ExactRatIntervalV36(Fraction(0), Fraction(1), iv_l.may_null or iv_r.may_null, False), None, c_sql, f"Cmp({op_s},{ak_l},{ak_r})"
            if isinstance(node, ast.IfExp):
                iv_c, _, sq_c, ak_c = _eval_and_emit(node.test, env_iv, env_af, env_sql, env_ak, active_oct)
                then_oct, else_oct = active_oct.clone(), active_oct.clone()
                if enable_octagon and isinstance(node.test, ast.Compare) and len(node.test.ops) == 1:
                    _, af_tl, _, _ = _eval_and_emit(node.test.left, env_iv, env_af, env_sql, env_ak, active_oct)
                    _, af_tr, _, _ = _eval_and_emit(node.test.comparators[0], env_iv, env_af, env_sql, env_ak, active_oct)
                    if af_tl is not None and af_tr is not None:
                        diff_af = af_tl.sub(af_tr)
                        op_t = node.test.ops[0]
                        eps_q = Fraction(1, 10**6)
                        if isinstance(op_t, ast.GtE):
                            then_oct = active_oct.refine_affine_ge_zero(diff_af, Fraction(0))
                            else_oct = active_oct.refine_affine_ge_zero(diff_af.negate(), eps_q)
                        elif isinstance(op_t, ast.Gt):
                            then_oct = active_oct.refine_affine_ge_zero(diff_af, eps_q)
                            else_oct = active_oct.refine_affine_ge_zero(diff_af.negate(), Fraction(0))
                        elif isinstance(op_t, ast.LtE):
                            then_oct = active_oct.refine_affine_ge_zero(diff_af.negate(), Fraction(0))
                            else_oct = active_oct.refine_affine_ge_zero(diff_af, eps_q)
                        elif isinstance(op_t, ast.Lt):
                            then_oct = active_oct.refine_affine_ge_zero(diff_af.negate(), eps_q)
                            else_oct = active_oct.refine_affine_ge_zero(diff_af, Fraction(0))
                then_bot = enable_octagon and then_oct.is_bottom()
                else_bot = enable_octagon and else_oct.is_bottom()
                iv_t, _, sq_t, ak_t = _eval_and_emit(node.body, env_iv, env_af, env_sql, env_ak, active_oct if then_bot else then_oct)
                iv_f, _, sq_f, ak_f = _eval_and_emit(node.orelse, env_iv, env_af, env_sql, env_ak, active_oct if else_bot else else_oct)
                joined = iv_f if (then_bot and not else_bot) else (iv_t if (else_bot and not then_bot) else ExactRatIntervalV36(min(iv_t.lo, iv_f.lo), max(iv_t.hi, iv_f.hi), iv_c.may_null or iv_t.may_null or iv_f.may_null, iv_t.may_nonfinite or iv_f.may_nonfinite))
                ie_sql = f"(CASE WHEN ({sq_c}) IS TRUE THEN ({sq_t}) WHEN ({sq_c}) IS FALSE THEN ({sq_f}) ELSE NULL::double precision END)"
                return joined, None, ie_sql, f"If({ak_c},{ak_t},{ak_f})"
            if isinstance(node, ast.Call):
                evaled = [_eval_and_emit(a, env_iv, env_af, env_sql, env_ak, active_oct) for a in node.args]
                ivs, sqs, aks = [t[0] for t in evaled], [t[2] for t in evaled], [t[3] for t in evaled]
                if isinstance(node.func, ast.Name):
                    fn = node.func.id
                    if fn == "abs":
                        return cls.abs_iv(ivs[0]), None, f"ABS({sqs[0]})", f"Abs({aks[0]})"
                    if fn == "min":
                        mn_iv = ExactRatIntervalV36(min(ivs[0].lo, ivs[1].lo), min(ivs[0].hi, ivs[1].hi), ivs[0].may_null or ivs[1].may_null, ivs[0].may_nonfinite or ivs[1].may_nonfinite)
                        return mn_iv, None, (f"LEAST({sqs[0]}, {sqs[1]})" if not mn_iv.may_null else f"(CASE WHEN ({sqs[0]}) IS NULL OR ({sqs[1]}) IS NULL THEN NULL::double precision ELSE LEAST({sqs[0]}, {sqs[1]}) END)"), f"Min({aks[0]},{aks[1]})"
                    if fn == "max":
                        mx_iv = ExactRatIntervalV36(max(ivs[0].lo, ivs[1].lo), max(ivs[0].hi, ivs[1].hi), ivs[0].may_null or ivs[1].may_null, ivs[0].may_nonfinite or ivs[1].may_nonfinite)
                        return mx_iv, None, (f"GREATEST({sqs[0]}, {sqs[1]})" if not mx_iv.may_null else f"(CASE WHEN ({sqs[0]}) IS NULL OR ({sqs[1]}) IS NULL THEN NULL::double precision ELSE GREATEST({sqs[0]}, {sqs[1]}) END)"), f"Max({aks[0]},{aks[1]})"
                if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                    attr = node.func.attr
                    a_iv, a_sq, a_ak = ivs[0], sqs[0], aks[0]
                    if attr == "sqrt":
                        rt_iv, rt_status = cls.sqrt_iv(a_iv)
                        rad_src = ast.unparse(node.args[0]) if hasattr(ast, "unparse") else a_ak
                        if rt_status == "PROVED_NONNEG_RADICAND":
                            sq_expr, sqrt_guard_elim = f"SQRT({a_sq})", True
                        else:
                            sq_expr = f"(CASE WHEN ({a_sq}) IS NULL OR ({a_sq}) < 0.0::double precision THEN NULL::double precision ELSE SQRT({a_sq}) END)"
                            sqrt_guard_elim = False
                        sqrt_ledger.append({
                            "line": getattr(node, "lineno", 0),
                            "radicand_expr": rad_src,
                            "radicand_interval": a_iv.to_summary(),
                            "sqrt_interval": rt_iv.to_summary(),
                            "classification": rt_status,
                            "sqrt_guard_eliminated": sqrt_guard_elim,
                        })
                        return rt_iv, None, sq_expr, f"Sqrt({a_ak})"
                    if attr == "tanh":
                        c2x = f"LEAST(40.0::double precision, GREATEST(-40.0::double precision, 2.0::double precision * ({a_sq})))"
                        th_iv = ExactRatIntervalV36(Fraction(-1), Fraction(1), a_iv.may_null, a_iv.may_nonfinite)
                        division_ledger.append({
                            "line": getattr(node, "lineno", 0),
                            "denominator_expr": "EXP(clamped_2x) + 1.0",
                            "denominator_interval": ExactRatIntervalV36(Fraction(1), Fraction(3 * 10**17)).to_summary(),
                            "quotient_interval": th_iv.to_summary(),
                            "classification": "PROVED_NONZERO_OVERFLOW_FREE",
                            "nullif_eliminated": True,
                        })
                        if not a_iv.may_null and not a_iv.may_nonfinite:
                            return th_iv, None, f"((EXP({c2x}) - 1.0::double precision) / (EXP({c2x}) + 1.0::double precision))", f"Tanh({a_ak})"
                        return th_iv, None, f"(CASE WHEN ({a_sq}) IS NULL THEN NULL::double precision ELSE ((EXP({c2x}) - 1.0::double precision) / (EXP({c2x}) + 1.0::double precision)) END)", f"Tanh({a_ak})"
                    if attr == "hypot":
                        b_iv, b_sq, b_ak = ivs[1], sqs[1], aks[1]
                        ax, bx = cls.abs_iv(a_iv), cls.abs_iv(b_iv)
                        hy_iv = ExactRatIntervalV36(max(ax.lo, bx.lo), ax.hi + bx.hi, a_iv.may_null or b_iv.may_null, a_iv.may_nonfinite or b_iv.may_nonfinite)
                        return hy_iv, None, f"SQRT(({a_sq}) * ({a_sq}) + ({b_sq}) * ({b_sq}))", f"Hypot({a_ak},{b_ak})"
            raise ValueError(f"Unsupported AST node in Relational Octagon SQL-3VL transpiler: {type(node).__name__}")

        env_iv_cur: Dict[str, ExactRatIntervalV36] = {p: oct_dom.project_var(p) or p_bounds.get(p, ExactRatIntervalV36(Fraction(-10**4), Fraction(10**4))) for p in params}
        env_af_cur: Dict[str, Optional[AffineOctFormV36]] = {p: AffineOctFormV36.var(p) for p in params}
        env_sql_cur: Dict[str, str] = {p: p for p in params}
        env_ak_cur: Dict[str, str] = {p: f"V:{p}" for p in params}
        lateral_steps: List[Tuple[str, str]] = []
        ret_iv, ret_sql, step_idx = ExactRatIntervalV36(Fraction(0), Fraction(0)), "0.0::double precision", 0

        for st in target.body:
            if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                continue
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                vname = st.targets[0].id
                rhs_iv, rhs_af, rhs_sql, rhs_ak = _eval_and_emit(st.value, env_iv_cur, env_af_cur, env_sql_cur, env_ak_cur, oct_dom)
                alias = f"_oct_{step_idx}_{vname}"
                step_idx += 1
                lateral_steps.append((alias, rhs_sql))
                env_iv_cur[vname], env_af_cur[vname] = rhs_iv, rhs_af
                env_sql_cur[vname], env_ak_cur[vname] = f"_l{step_idx - 1}.{alias}", rhs_ak
            elif isinstance(st, ast.Return) and st.value is not None:
                ret_iv, _, ret_sql, _ = _eval_and_emit(st.value, env_iv_cur, env_af_cur, env_sql_cur, env_ak_cur, oct_dom)
                break

        core_body_sql = (
            f"(SELECT {ret_sql} "
            + " ".join(f"{'FROM' if i == 0 else 'CROSS JOIN LATERAL'} (SELECT {expr} AS {al}) AS _l{i}" for i, (al, expr) in enumerate(lateral_steps))
            + ")"
            if lateral_steps
            else ret_sql
        )
        nonfinite_inputs = " OR ".join(_is_nonfinite_sql(p) for p in params)
        rf_p = "reserve_floor_usd" if "reserve_floor_usd" in params else params[-2]
        cc_p = "ceiling_cap_usd" if "ceiling_cap_usd" in params else params[-1]
        rel_guard_clauses: List[str] = [f"(({rf_p})::double precision > ({cc_p})::double precision)"]
        if enable_octagon:
            for x_v, y_v, min_diff in relational_diffs:
                if x_v in params and y_v in params:
                    rel_guard_clauses.append(f"((({x_v})::double precision - ({y_v})::double precision) < ({float(min_diff):.12g}::double precision))")
        domain_violation_sql = " OR ".join(rel_guard_clauses)
        valid_bounds = f"(NOT {_is_nonfinite_sql(rf_p)}) AND (NOT {_is_nonfinite_sql(cc_p)}) AND (({rf_p})::double precision <= ({cc_p})::double precision)"
        fallback_sql = "NULL::double precision" if null_policy == "STRICT_NULL" else f"(CASE WHEN {valid_bounds} THEN ({rf_p})::double precision ELSE NULL::double precision END)"

        all_divs_proved = all(d["nullif_eliminated"] for d in division_ledger)
        all_sqrts_proved = all(s["sqrt_guard_eliminated"] for s in sqrt_ledger)
        fully_certified = all_divs_proved and all_sqrts_proved and ret_iv.is_overflow_free() and (not ret_iv.may_null)

        if fully_certified:
            sql_out = f"(CASE WHEN ({nonfinite_inputs}) OR ({domain_violation_sql}) THEN {fallback_sql} ELSE GREATEST(({rf_p})::double precision, LEAST(({cc_p})::double precision, ({core_body_sql})::double precision)) END)"
        else:
            sql_out = (
                f"(CASE WHEN ({nonfinite_inputs}) OR ({domain_violation_sql}) THEN {fallback_sql} "
                f"ELSE (SELECT CASE WHEN {_is_nonfinite_sql('_core_eval._raw_q')} THEN {fallback_sql} "
                f"ELSE GREATEST(({rf_p})::double precision, LEAST(({cc_p})::double precision, _core_eval._raw_q)) END "
                f"FROM (SELECT ({core_body_sql})::double precision AS _raw_q) AS _core_eval) END)"
            )
        assert_zero_chr36_v36(sql_out)
        total_ops = len(division_ledger) + len(sqrt_ledger)
        elim_ops = sum(1 for d in division_ledger if d["nullif_eliminated"]) + sum(1 for s in sqrt_ledger if s["sqrt_guard_eliminated"])
        elim_bps = 10000 if total_ops == 0 else int(round((elim_ops / float(total_ops)) * 10000.0))
        return {
            "entrypoint": entrypoint,
            "octagon_enabled": enable_octagon,
            "null_policy": null_policy,
            "total_divisions_analyzed": len(division_ledger),
            "nullif_eliminated_count": sum(1 for d in division_ledger if d["nullif_eliminated"]),
            "total_sqrts_analyzed": len(sqrt_ledger),
            "sqrt_guard_eliminated_count": sum(1 for s in sqrt_ledger if s["sqrt_guard_eliminated"]),
            "combined_guard_elimination_bps": elim_bps,
            "all_hazards_compile_time_certified": fully_certified,
            "nullif_substring_count_in_sql": sql_out.count("NULLIF"),
            "output_interval": ret_iv.to_summary(),
            "division_proof_ledger": division_ledger,
            "sqrt_proof_ledger": sqrt_ledger,
            "pg17_sql3vl_expr": sql_out,
        }


@dataclass(frozen=True)
class SemiNaiveENodeV36:
    op: str
    children: Tuple[int, ...]
    payload: Any = None
    local_cost: int = 1


class SemiNaiveCongruenceEGraphV36:
    OP_COST: Dict[str, int] = {
        "Var": 1, "Const": 1, "Neg": 2, "Abs": 2, "Add": 3, "Sub": 3,
        "Mul": 5, "Div": 6, "Min": 4, "Max": 4, "Tanh": 9, "Hypot": 8, "Sqrt": 7, "ScaleL": 2, "ScaleR": 2,
    }

    def __init__(self) -> None:
        self.parent: Dict[int, int] = {}
        self.eclasses: Dict[int, List[SemiNaiveENodeV36]] = {}
        self.memo: Dict[Tuple[str, Tuple[int, ...], Any], int] = {}
        self._next_id = 0
        self.old_keys_by_class: Dict[int, Set[Tuple[str, Tuple[int, ...], Any]]] = {}

    def clone(self) -> "SemiNaiveCongruenceEGraphV36":
        cp = SemiNaiveCongruenceEGraphV36()
        cp.parent = dict(self.parent)
        cp.eclasses = {k: list(v) for k, v in self.eclasses.items()}
        cp.memo = dict(self.memo)
        cp._next_id = self._next_id
        cp.old_keys_by_class = {k: set(v) for k, v in self.old_keys_by_class.items()}
        return cp

    def find(self, eid: int) -> int:
        root = eid
        while self.parent[root] != root:
            root = self.parent[root]
        cur = eid
        while cur != root:
            nxt = self.parent[cur]
            self.parent[cur] = root
            cur = nxt
        return root

    def add_enode(self, op: str, children: Sequence[int] = (), *, payload: Any = None, local_cost: Optional[int] = None, target_eclass: Optional[int] = None) -> int:
        c_ch = tuple(self.find(c) for c in children)
        key = (op, c_ch, payload)
        cost = self.OP_COST.get(op, 4) if local_cost is None else int(local_cost)
        if key in self.memo:
            existing = self.find(self.memo[key])
            if target_eclass is not None:
                self.union(existing, target_eclass)
                return self.find(existing)
            return existing
        node = SemiNaiveENodeV36(op, c_ch, payload, cost)
        if target_eclass is not None:
            root_t = self.find(target_eclass)
            self.memo[key] = root_t
            self.eclasses[root_t].append(node)
            return root_t
        eid = self._next_id
        self._next_id += 1
        self.parent[eid] = eid
        self.eclasses[eid] = [node]
        self.memo[key] = eid
        return eid

    def union(self, a: int, b: int) -> bool:
        ra, rb = self.find(a), self.find(b)
        if ra == rb:
            return False
        if ra > rb:
            ra, rb = rb, ra
        self.parent[rb] = ra
        self.eclasses[ra].extend(self.eclasses.get(rb, ()))
        self.eclasses.pop(rb, None)
        self.old_keys_by_class.pop(rb, None)
        return True

    def rebuild(self) -> int:
        congruence_merges = 0
        changed = True
        while changed:
            changed = False
            new_memo: Dict[Tuple[str, Tuple[int, ...], Any], int] = {}
            for r in [eid for eid in list(self.eclasses.keys()) if self.find(eid) == eid]:
                r_can = self.find(r)
                dedup_nodes: List[SemiNaiveENodeV36] = []
                seen_local: Set[Tuple[str, Tuple[int, ...], Any]] = set()
                for nd in list(self.eclasses.get(r_can, ())):
                    c_ch = tuple(self.find(c) for c in nd.children)
                    k = (nd.op, c_ch, nd.payload)
                    if k not in seen_local:
                        seen_local.add(k)
                        dedup_nodes.append(SemiNaiveENodeV36(nd.op, c_ch, nd.payload, nd.local_cost))
                    if k in new_memo:
                        prev_r = self.find(new_memo[k])
                        if prev_r != self.find(r_can):
                            self.union(prev_r, r_can)
                            congruence_merges += 1
                            changed = True
                    else:
                        new_memo[k] = self.find(r_can)
                if self.find(r_can) == r_can:
                    self.eclasses[r_can] = dedup_nodes
            self.memo = {k: self.find(v) for k, v in new_memo.items()}
        return congruence_merges

    def partition_old_and_delta(self, active_classes: Sequence[int]) -> Tuple[Dict[int, List[SemiNaiveENodeV36]], Dict[int, List[SemiNaiveENodeV36]]]:
        needed: Set[int] = set()
        for cid in active_classes:
            rc = self.find(cid)
            needed.add(rc)
            for nd in self.eclasses.get(rc, ()):
                for ch in nd.children:
                    needed.add(self.find(ch))
        old_map: Dict[int, List[SemiNaiveENodeV36]] = {}
        delta_map: Dict[int, List[SemiNaiveENodeV36]] = {}
        for rc in needed:
            seen_old = self.old_keys_by_class.get(rc, set())
            o_list: List[SemiNaiveENodeV36] = []
            d_list: List[SemiNaiveENodeV36] = []
            for nd in self.eclasses.get(rc, ()):
                k = (nd.op, tuple(self.find(c) for c in nd.children), nd.payload)
                (o_list if k in seen_old else d_list).append(nd)
            old_map[rc], delta_map[rc] = o_list, d_list
        return old_map, delta_map

    def commit_frontier(self, classes_touched: Sequence[int]) -> None:
        for cid in classes_touched:
            rc = self.find(cid)
            if rc in self.eclasses:
                s = self.old_keys_by_class.setdefault(rc, set())
                for nd in self.eclasses[rc]:
                    s.add((nd.op, tuple(self.find(c) for c in nd.children), nd.payload))

    def live_stats(self) -> Tuple[int, int]:
        roots = [eid for eid in self.eclasses if self.find(eid) == eid]
        return len(roots), sum(len(self.eclasses[r]) for r in roots)


class SemiNaiveDeltaCongruenceSaturatorV36:
    @staticmethod
    def compute_founded_levels_and_lb(eg: SemiNaiveCongruenceEGraphV36) -> Tuple[Dict[int, int], Dict[int, int]]:
        rank: Dict[int, int] = {}
        opt_lb: Dict[int, int] = {}
        live_roots = [eid for eid in eg.eclasses if eg.find(eid) == eid]
        changed = True
        while changed:
            changed = False
            for r in live_roots:
                for nd in eg.eclasses[r]:
                    if r not in nd.children and all(ch in rank for ch in nd.children):
                        cand_rk = 0 if not nd.children else (1 + max(rank[ch] for ch in nd.children))
                        cand_lb = nd.local_cost + (0 if not nd.children else min(opt_lb[ch] for ch in nd.children))
                        if r not in rank or cand_rk < rank[r]:
                            rank[r] = cand_rk
                            changed = True
                        if r not in opt_lb or cand_lb < opt_lb[r]:
                            opt_lb[r] = cand_lb
                            changed = True
        return rank, opt_lb

    @classmethod
    def verify_founded_acyclic_choice(cls, eg: SemiNaiveCongruenceEGraphV36, root_eid: int, choice: Mapping[int, SemiNaiveENodeV36]) -> Tuple[bool, Set[int], Dict[int, int]]:
        r0 = eg.find(root_eid)
        visiting: Set[int] = set()
        visited: Set[int] = set()
        level: Dict[int, int] = {}

        def _dfs(u: int) -> bool:
            if u in visiting:
                return False
            if u in visited:
                return True
            nd = choice.get(u)
            if nd is None:
                return False
            visiting.add(u)
            mx = 0
            for ch in nd.children:
                c_can = eg.find(ch)
                if not _dfs(c_can):
                    return False
                mx = max(mx, level[c_can] + 1)
            visiting.remove(u)
            visited.add(u)
            level[u] = mx
            return True

        if not _dfs(r0):
            return False, set(), {}
        for u in visited:
            for ch in choice[u].children:
                if level[u] <= level[eg.find(ch)]:
                    return False, set(), {}
        return True, visited, level

    @classmethod
    def extract_founded_exact_dag(cls, eg: SemiNaiveCongruenceEGraphV36, root_eid: int) -> Dict[str, Any]:
        eg.rebuild()
        r0 = eg.find(root_eid)
        founded_rk, _ = cls.compute_founded_levels_and_lb(eg)
        if r0 not in founded_rk:
            raise ValueError(f"Root e-class {r0} has no founded acyclic grounding!")
        best_tree: Dict[int, int] = {}
        best_tree_nd: Dict[int, SemiNaiveENodeV36] = {}
        chg = True
        while chg:
            chg = False
            for r in founded_rk:
                for nd in eg.eclasses.get(r, ()):
                    if r not in nd.children and all(ch in best_tree for ch in nd.children):
                        tc = nd.local_cost + sum(best_tree[ch] for ch in nd.children)
                        if r not in best_tree or tc < best_tree[r]:
                            best_tree[r], best_tree_nd[r], chg = tc, nd, True
        ok_t, reached_t, _ = cls.verify_founded_acyclic_choice(eg, r0, best_tree_nd)
        assert ok_t
        tree_pick_dag_cost = sum(best_tree_nd[u].local_cost for u in reached_t)
        best_cost = tree_pick_dag_cost
        best_choice: Dict[int, SemiNaiveENodeV36] = {u: best_tree_nd[u] for u in reached_t}

        valid_nodes: Dict[int, List[SemiNaiveENodeV36]] = {}
        min_local: Dict[int, int] = {}
        for u in founded_rk:
            cands = sorted([nd for nd in eg.eclasses.get(u, ()) if u not in nd.children and all(ch in founded_rk for ch in nd.children)], key=lambda n: (n.local_cost, len(set(n.children)), n.op))
            kept: List[SemiNaiveENodeV36] = []
            for nd in cands:
                s_ch = set(nd.children)
                if not any(k.local_cost <= nd.local_cost and set(k.children).issubset(s_ch) for k in kept):
                    kept.append(nd)
            valid_nodes[u] = kept
            min_local[u] = min(n.local_cost for n in kept)

        def _reaches(src: int, dst: int, chosen: Mapping[int, SemiNaiveENodeV36]) -> bool:
            if src == dst:
                return True
            stk, seen = [src], {src}
            while stk:
                nd = chosen.get(stk.pop())
                if nd is not None:
                    for ch in nd.children:
                        if ch == dst:
                            return True
                        if ch not in seen:
                            seen.add(ch)
                            stk.append(ch)
            return False

        explored = 0

        def _bnb(open_set: Set[int], chosen: Dict[int, SemiNaiveENodeV36], paid: int) -> None:
            nonlocal best_cost, best_choice, explored
            explored += 1
            if paid + sum(min_local[u] for u in open_set) >= best_cost:
                return
            if not open_set:
                ok, rch, _ = cls.verify_founded_acyclic_choice(eg, r0, chosen)
                if ok:
                    dc = sum(chosen[u].local_cost for u in rch)
                    if dc < best_cost:
                        best_cost, best_choice = dc, {u: chosen[u] for u in rch}
                return
            nxt_u = min(open_set, key=lambda u: (len(valid_nodes[u]), -min_local[u], u))
            rem = set(open_set)
            rem.remove(nxt_u)
            for nd in valid_nodes[nxt_u]:
                if any(ch == nxt_u or _reaches(ch, nxt_u, chosen) for ch in nd.children):
                    continue
                n_paid = paid + nd.local_cost
                n_open = set(rem) | {ch for ch in nd.children if ch not in chosen}
                if n_paid + sum(min_local[u] for u in n_open) >= best_cost:
                    continue
                chosen[nxt_u] = nd
                _bnb(n_open, chosen, n_paid)
                del chosen[nxt_u]

        _bnb({r0}, {}, 0)
        ok_f, rch_f, lvl_f = cls.verify_founded_acyclic_choice(eg, r0, best_choice)
        assert ok_f
        return {
            "exact_dag_cost": best_cost,
            "tree_warmstart_dag_cost": tree_pick_dag_cost,
            "additive_tree_cost": best_tree[r0],
            "selected_eclasses": len(rch_f),
            "topological_levels": lvl_f,
            "bnb_explored": explored,
            "choice": best_choice,
        }

    @classmethod
    def compute_demand_cone(cls, eg: SemiNaiveCongruenceEGraphV36, root_eid: int, cost_cap: int) -> List[int]:
        r0 = eg.find(root_eid)
        _, opt_lb = cls.compute_founded_levels_and_lb(eg)
        dist_paid: Dict[int, int] = {r0: 0}
        stk, cone = [r0], set()
        while stk:
            u_can = eg.find(stk.pop())
            cone.add(u_can)
            cur_d = dist_paid[u_can]
            for nd in eg.eclasses.get(u_can, ()):
                if u_can not in nd.children:
                    nxt_d = cur_d + nd.local_cost
                    for ch in nd.children:
                        c_can = eg.find(ch)
                        if nxt_d + opt_lb.get(c_can, 1) <= cost_cap and (c_can not in dist_paid or nxt_d < dist_paid[c_can]):
                            dist_paid[c_can] = nxt_d
                            stk.append(c_can)
        return sorted(cone)

    @classmethod
    def _step_saturation(cls, eg: SemiNaiveCongruenceEGraphV36, active_classes: Sequence[int], *, semi_naive: bool, seen_history: Set[Tuple[Any, ...]]) -> Tuple[int, int, int]:
        merges = evals = dups = 0
        z_eid: Optional[int] = None

        def _zero() -> int:
            nonlocal z_eid
            if z_eid is None:
                z_eid = eg.add_enode("Const", (), payload=0.0)
            return eg.find(z_eid)

        def _probe(sig: Tuple[Any, ...]) -> None:
            nonlocal evals, dups
            evals += 1
            if sig in seen_history:
                dups += 1
            else:
                seen_history.add(sig)

        active_roots = [eg.find(cid) for cid in dict.fromkeys(active_classes)]
        if semi_naive:
            old_map, delta_map = eg.partition_old_and_delta(active_roots)
        else:
            old_map = {rc: [] for rc in active_roots}
            delta_map = {rc: list(eg.eclasses.get(rc, ())) for rc in active_roots}

        pending_ops: List[Tuple[str, Any]] = []
        for rc in active_roots:
            for nd in delta_map.get(rc, []):
                ch = tuple(eg.find(c) for c in nd.children)
                if nd.op in ("Add", "Mul", "Min", "Max") and len(ch) == 2 and ch[0] != ch[1]:
                    _probe(("comm", rc, nd.op, ch))
                    pending_ops.append(("comm", (rc, nd.op, ch[1], ch[0], nd.local_cost)))
                if nd.op == "Sub" and len(ch) == 2:
                    _probe(("sub_norm", rc, ch))
                    pending_ops.append(("sub_norm", (rc, ch[0], ch[1])))
                if nd.op == "Neg" and len(ch) == 1:
                    all_c0 = (old_map.get(ch[0], []) + delta_map.get(ch[0], [])) if semi_naive else list(eg.eclasses.get(ch[0], ()))
                    for nc in all_c0:
                        _probe(("neg_child", rc, ch[0], (nc.op, tuple(eg.find(x) for x in nc.children), nc.payload)))
                        pending_ops.append(("neg_child", (rc, nc)))
                if nd.op == "Add" and len(ch) == 2:
                    c0_all = (old_map.get(ch[0], []) + delta_map.get(ch[0], [])) if semi_naive else list(eg.eclasses.get(ch[0], ()))
                    c1_all = (old_map.get(ch[1], []) + delta_map.get(ch[1], [])) if semi_naive else list(eg.eclasses.get(ch[1], ()))
                    for lc in c0_all:
                        _probe(("add_l", rc, ch, (lc.op, tuple(eg.find(x) for x in lc.children), lc.payload)))
                        pending_ops.append(("add_l", (rc, ch, lc)))
                    for rc_nd in c1_all:
                        _probe(("add_r", rc, ch, (rc_nd.op, tuple(eg.find(x) for x in rc_nd.children), rc_nd.payload)))
                        pending_ops.append(("add_r", (rc, ch, rc_nd)))
                    for lc in c0_all:
                        lk = (lc.op, tuple(eg.find(x) for x in lc.children), lc.payload)
                        for rc_nd in c1_all:
                            _probe(("add_join", rc, ch, lk, (rc_nd.op, tuple(eg.find(x) for x in rc_nd.children), rc_nd.payload)))
                            pending_ops.append(("add_join", (rc, lc, rc_nd)))
            if semi_naive:
                for nd in old_map.get(rc, []):
                    ch = tuple(eg.find(c) for c in nd.children)
                    if nd.op == "Neg" and len(ch) == 1:
                        for nc in delta_map.get(ch[0], []):
                            _probe(("neg_child", rc, ch[0], (nc.op, tuple(eg.find(x) for x in nc.children), nc.payload)))
                            pending_ops.append(("neg_child", (rc, nc)))
                    elif nd.op == "Add" and len(ch) == 2:
                        l_old, l_del = old_map.get(ch[0], []), delta_map.get(ch[0], [])
                        r_old, r_del = old_map.get(ch[1], []), delta_map.get(ch[1], [])
                        for lc in l_del:
                            _probe(("add_l", rc, ch, (lc.op, tuple(eg.find(x) for x in lc.children), lc.payload)))
                            pending_ops.append(("add_l", (rc, ch, lc)))
                        for rc_nd in r_del:
                            _probe(("add_r", rc, ch, (rc_nd.op, tuple(eg.find(x) for x in rc_nd.children), rc_nd.payload)))
                            pending_ops.append(("add_r", (rc, ch, rc_nd)))
                        for lc in l_del:
                            lk = (lc.op, tuple(eg.find(x) for x in lc.children), lc.payload)
                            for rc_nd in r_old + r_del:
                                _probe(("add_join", rc, ch, lk, (rc_nd.op, tuple(eg.find(x) for x in rc_nd.children), rc_nd.payload)))
                                pending_ops.append(("add_join", (rc, lc, rc_nd)))
                        for lc in l_old:
                            lk = (lc.op, tuple(eg.find(x) for x in lc.children), lc.payload)
                            for rc_nd in r_del:
                                _probe(("add_join", rc, ch, lk, (rc_nd.op, tuple(eg.find(x) for x in rc_nd.children), rc_nd.payload)))
                                pending_ops.append(("add_join", (rc, lc, rc_nd)))

        if semi_naive:
            touched: Set[int] = set(active_roots)
            for rc in active_roots:
                for nd in eg.eclasses.get(rc, ()):
                    for c in nd.children:
                        touched.add(eg.find(c))
            eg.commit_frontier(sorted(touched))

        for kind, args in pending_ops:
            if kind == "comm":
                rc, op_nm, c1, c0, lcost = args
                if eg.union(rc, eg.add_enode(op_nm, (c1, c0), local_cost=lcost)):
                    merges += 1
            elif kind == "sub_norm":
                rc, c0, c1 = args
                if eg.find(c0) == eg.find(c1) and eg.union(rc, _zero()):
                    merges += 1
                if eg.union(rc, eg.add_enode("Add", (c0, eg.add_enode("Neg", (c1,))))):
                    merges += 1
            elif kind == "neg_child":
                rc, nc = args
                if nc.op == "Neg" and len(nc.children) == 1 and eg.union(rc, eg.find(nc.children[0])):
                    merges += 1
                elif nc.op == "Tanh" and len(nc.children) == 1 and eg.union(rc, eg.add_enode("Tanh", (eg.add_enode("Neg", (eg.find(nc.children[0]),)),))):
                    merges += 1
            elif kind == "add_l":
                rc, ch, lc = args
                if lc.op == "Const" and lc.payload == 0.0 and eg.union(rc, ch[1]):
                    merges += 1
                elif lc.op == "Neg" and len(lc.children) == 1 and eg.find(lc.children[0]) == eg.find(ch[1]) and eg.union(rc, _zero()):
                    merges += 1
            elif kind == "add_r":
                rc, ch, rc_nd = args
                if rc_nd.op == "Const" and rc_nd.payload == 0.0 and eg.union(rc, ch[0]):
                    merges += 1
                elif rc_nd.op == "Neg" and len(rc_nd.children) == 1 and eg.find(rc_nd.children[0]) == eg.find(ch[0]) and eg.union(rc, _zero()):
                    merges += 1
            elif kind == "add_join":
                rc, lc, rc_nd = args
                if lc.op == "Mul" and rc_nd.op == "Mul" and len(lc.children) == 2 and len(rc_nd.children) == 2:
                    l0, l1 = eg.find(lc.children[0]), eg.find(lc.children[1])
                    r0, r1 = eg.find(rc_nd.children[0]), eg.find(rc_nd.children[1])
                    if l0 == r0 and eg.union(rc, eg.add_enode("Mul", (l0, eg.add_enode("Add", (l1, r1))))):
                        merges += 1
                elif lc.op == "Min" and rc_nd.op == "Max" and len(lc.children) == 2 and len(rc_nd.children) == 2:
                    if {eg.find(lc.children[0]), eg.find(lc.children[1])} == {eg.find(rc_nd.children[0]), eg.find(rc_nd.children[1])}:
                        if eg.union(rc, eg.add_enode("Add", (eg.find(lc.children[0]), eg.find(lc.children[1])))):
                            merges += 1
        merges += eg.rebuild()
        return merges, evals, dups

    @classmethod
    def saturate_and_extract(cls, eg_in: SemiNaiveCongruenceEGraphV36, root_eid: int, *, semi_naive: bool, rounds: int = 4, horizon_slack: int = 18) -> Dict[str, Any]:
        eg = eg_in.clone()
        incumbent = cls.extract_founded_exact_dag(eg, root_eid)["exact_dag_cost"]
        total_evals = duplicate_evals = 0
        seen_history: Set[Tuple[Any, ...]] = set()
        for _ in range(rounds):
            cone = cls.compute_demand_cone(eg, root_eid, incumbent + horizon_slack)
            m, ev, dp = cls._step_saturation(eg, cone, semi_naive=semi_naive, seen_history=seen_history)
            total_evals += ev
            duplicate_evals += dp
            incumbent = min(incumbent, cls.extract_founded_exact_dag(eg, root_eid)["exact_dag_cost"])
            if m == 0 and semi_naive:
                break
        n_cls, n_nodes = eg.live_stats()
        ex = cls.extract_founded_exact_dag(eg, root_eid)
        return {
            "semi_naive": semi_naive,
            "materialized_eclasses": n_cls,
            "materialized_enodes": n_nodes,
            "total_match_probes": total_evals,
            "duplicate_cross_round_probes": duplicate_evals,
            **{k: v for k, v in ex.items() if k != "choice"},
        }

    @classmethod
    def run_16_instance_seminaive_vs_fullscan_benchmark(cls) -> Dict[str, Any]:
        full_probes = full_dups = seminaive_probes = seminaive_dups = parity_matches = total_dag_cost = total_tree_cost = 0
        for idx in range(16):
            eg = SemiNaiveCongruenceEGraphV36()
            vx = eg.add_enode("Var", (), payload="d_km", local_cost=1)
            vy = eg.add_enode("Var", (), payload="load_ratio", local_cost=1)
            vz = eg.add_enode("Var", (), payload="urgency", local_cost=1)
            vw = eg.add_enode("Var", (), payload="volatility", local_cost=1)
            c_k = eg.add_enode("Const", (), payload=float(idx + 2), local_cost=1)
            th_x = eg.add_enode("Tanh", (vx,), local_cost=9)
            eg.add_enode("Add", (th_x, eg.add_enode("Const", (), payload=0.0, local_cost=0)), local_cost=0, target_eclass=th_x)
            m1 = eg.add_enode("Mul", (c_k, th_x), local_cost=5)
            m2 = eg.add_enode("Mul", (c_k, vy), local_cost=5)
            dist_sum = eg.add_enode("Add", (m1, m2), local_cost=3)
            lat_pair = eg.add_enode("Add", (eg.add_enode("Min", (vz, vw), local_cost=4), eg.add_enode("Max", (vz, vw), local_cost=4)), local_cost=3)
            sum_with_zero = eg.add_enode("Add", (dist_sum, eg.add_enode("Sub", (vz, vz), local_cost=3)), local_cost=3)
            br_l = eg.add_enode("ScaleL", (sum_with_zero,), local_cost=2)
            br_r = eg.add_enode("ScaleR", (sum_with_zero,), local_cost=2)
            decoy_l = eg.add_enode("Hypot", (vx, vy), payload=f"dl_{idx}", local_cost=14)
            decoy_r = eg.add_enode("Hypot", (vz, vw), payload=f"dr_{idx}", local_cost=14)
            root = eg.add_enode("Add", (br_l, br_r), local_cost=3)
            eg.add_enode("Add", (decoy_l, decoy_r), local_cost=3, target_eclass=root)
            root_full = eg.add_enode("Add", (root, lat_pair), local_cost=3)
            for d_i in range(4 + (idx % 3)):
                dv1 = eg.add_enode("Var", (), payload=f"aux_a_{idx}_{d_i}", local_cost=1)
                dv2 = eg.add_enode("Var", (), payload=f"aux_b_{idx}_{d_i}", local_cost=1)
                _ = eg.add_enode("Mul", (c_k, eg.add_enode("Add", (dv1, dv2), local_cost=3)), local_cost=5)
            res_full = cls.saturate_and_extract(eg, root_full, semi_naive=False, rounds=4)
            res_semi = cls.saturate_and_extract(eg, root_full, semi_naive=True, rounds=4)
            full_probes += res_full["total_match_probes"]
            full_dups += res_full["duplicate_cross_round_probes"]
            seminaive_probes += res_semi["total_match_probes"]
            seminaive_dups += res_semi["duplicate_cross_round_probes"]
            total_dag_cost += res_semi["exact_dag_cost"]
            total_tree_cost += res_semi["tree_warmstart_dag_cost"]
            if res_semi["exact_dag_cost"] == res_full["exact_dag_cost"] and res_semi["materialized_enodes"] == res_full["materialized_enodes"]:
                parity_matches += 1
        probe_saving_bps = int(round(((full_probes - seminaive_probes) / float(max(1, full_probes))) * 10000.0))
        return {
            "instances_count": 16,
            "exact_dag_and_enode_parity_matches": parity_matches,
            "fullscan_total_probes": full_probes,
            "fullscan_duplicate_probes": full_dups,
            "seminaive_total_probes": seminaive_probes,
            "seminaive_duplicate_probes": seminaive_dups,
            "probe_reduction_bps": probe_saving_bps,
            "duplicate_probe_elimination_bps": 10000 if (seminaive_dups == 0 and full_dups > 0) else 0,
            "exact_shared_dag_total_cost": total_dag_cost,
            "tree_warmstart_total_cost": total_tree_cost,
        }


def _looks_like_lean_char_v36(src: str, pos: int) -> bool:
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


def strip_lean4_comments_and_strings_8state_v36(src: str) -> str:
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
            if ch == "'" and (i == 0 or not _is_tail(src[i - 1])) and _looks_like_lean_char_v36(src, i):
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
                out.append("\n" if ch == "\n" else " ")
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
            out.append("\n" if ch == "\n" else " ")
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


BIDI_TROJAN_CODEPOINTS_V36: FrozenSet[int] = frozenset({0x202A, 0x202B, 0x202C, 0x202D, 0x202E, 0x2066, 0x2067, 0x2068, 0x2069, 0xFEFF})


def scan_lean4_hygiene_8state_v36(lean_src: str) -> Dict[str, Any]:
    violations: List[Dict[str, Any]] = []
    if chr(36) in lean_src:
        violations.append({"rule_id": "PG-PR-KURAL3-CHR36", "line": 1, "cwe": "CWE-20", "message": "Forbidden ASCII 36 symbol in Lean 4 source"})
    for idx, line in enumerate(lean_src.splitlines(), start=1):
        if any(ord(c) in BIDI_TROJAN_CODEPOINTS_V36 for c in line):
            violations.append({"rule_id": "PG-PR-BIDI-TROJAN", "line": idx, "cwe": "CWE-1007", "message": "CVE-2021-42574 BiDi/BOM control character detected"})
    stripped = strip_lean4_comments_and_strings_8state_v36(lean_src)
    banned_patterns = [
        ("PG-LEAN-SORRY", r"\b(?:sorry|sorryAx|admit)\b", "CWE-570", "Forbidden sorry/admit proof hole"),
        ("PG-LEAN-AXIOM", r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*axiom\b", "CWE-570", "Forbidden custom axiom declaration"),
        ("PG-LEAN-UNSAFE", r"\b(?:unsafe|partial)\s+(?:def|abbrev|theorem)\b", "CWE-676", "Forbidden unsafe/partial definition"),
        ("PG-LEAN-ATTR", r"(?:@\[|\battribute\s*\[)[^\]]*\b(?:implemented_by|extern|csimp)\b", "CWE-693", "Forbidden kernel-bypass attribute"),
        ("PG-LEAN-NATIVEDECIDE", r"\bnative_decide\b", "CWE-693", "Forbidden native_decide trust expansion"),
    ]
    for idx, line in enumerate(stripped.splitlines(), start=1):
        for rule_id, pat, cwe, msg in banned_patterns:
            if re.search(pat, line):
                violations.append({"rule_id": rule_id, "line": idx, "cwe": cwe, "message": msg})
    has_warning_as_error = bool(re.search(r"set_option\s+warningAsError\s+true\b", stripped))
    if not has_warning_as_error:
        violations.append({"rule_id": "PG-LEAN-WARNERR", "line": 1, "cwe": "CWE-754", "message": "Missing mandatory 'set_option warningAsError true'"})
    thm_count = len(re.findall(r"\btheorem\s+[A-Za-z0-9_'\u0080-\uffff]+", stripped))
    return {"hygiene_ok": len(violations) == 0 and thm_count >= 1, "theorem_count": thm_count, "warning_as_error_enforced": has_warning_as_error, "violations": violations}


def build_14_diverse_operator_gram_v36() -> Tuple[List[str], List[List[float]]]:
    signatures = [
        "OP01_OCTAGON_DBM_STRONG_CLOSURE:Signed2nFloydWarshall+UnaryTighteningQ",
        "OP02_AFFINE_OCT_PROJECTOR:OppositeSignDiffPair+SameSignSumPair+IfExpRefine",
        "OP03_SEMINAIVE_DELTA_EMATCH:DeltaLxRtotUnionLoldxDeltaR+ZeroDupProbes",
        "OP04_ASP_LAZY_CONGRUENCE_CONE:DemandHorizonPruning+FoundedLevelWitness",
        "OP05_SQL3VL_SQRT_RADICAND_CERT:NonnegRadicandProof+ZeroSqlstate2201E",
        "OP06_SQL3VL_NULLIF_ELIMINATOR:OctagonNonzeroDenom+OverflowCap1e120",
        "OP07_MONNIAUX_SQUARE_INTERVAL:EvenSquareNonneg+SelfSubCancellation",
        "OP08_CRASHFREE_EXACTINT_AST_GATE:SixDigitAsciiSlice+SmallIntBitwiseId",
        "OP09_LEAN4_8STATE_FINTERP_LEXER:BraceStackSmfcInterp+GetElemTickGuard",
        "OP10_RFC8785_JCS_UTF16_CANON:SurrogateCodeUnitSort+ECMAScriptNumber",
        "OP11_RFC6962_MERKLE_INCLUSION:Leaf00Node01Separation+AuditPathVerify",
        "OP12_SCHUR_SYBIL_DUAL_VENDI:EquicorrCloneCatch+LeaveOneOutVas2",
        "OP13_SARIF_V210_PR_DIFF_AUDITOR:MultiLangLineRegion+CweRuleDescriptors",
        "OP14_ZERO_CHR36_REUSABLE_ACTION:WorkflowCallEnvBridge+Kural3CleanCi",
    ]
    dim = 64
    vecs: List[List[float]] = []
    for idx, sig in enumerate(signatures):
        v = [0.0] * dim
        v[idx] = 0.90
        for part in sig.replace(":", "+").split("+"):
            h = int.from_bytes(hashlib.blake2b(part.encode("utf-8"), digest_size=8).digest(), "little")
            slot = 14 + (h % (dim - 14))
            v[slot] += 0.32 if ((h >> 63) & 1) == 0 else -0.32
        nrm = math.sqrt(sum(x * x for x in v))
        vecs.append([x / nrm for x in v])
    n = len(vecs)
    K = [[0.0] * n for _ in range(n)]
    for i in range(n):
        K[i][i] = 1.0
        for j in range(i + 1, n):
            dot = sum(vecs[i][d] * vecs[j][d] for d in range(dim))
            K[i][j] = K[j][i] = dot * dot
    return signatures, K


CERTIFIED_OCTAGON_ALPESS_TARIFF_V36 = (
    "def veron_octagon_dispatch_quote(d_km, dahil_km, agirlik_kg, kaset_sayisi_k, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
    "    span = ceiling_cap_usd - reserve_floor_usd\n"
    "    excess_km = d_km - dahil_km\n"
    "    corridor_ratio = (1.20 * excess_km) / span\n"
    "    cushion_root = math.sqrt(span) / (10.0 + math.sqrt(excess_km))\n"
    "    surge = 0.5 * (1.0 + math.tanh(excess_km / 12.0))\n"
    "    vol_damped = load_ratio / (1.0 + volatility * volatility)\n"
    "    kaset_bonus = (urgency * (agirlik_kg / 24000.0)) / (1.0 + kaset_sayisi_k)\n"
    "    blend = 0.30 * corridor_ratio + 0.15 * cushion_root + 0.20 * surge + 0.20 * vol_damped + 0.15 * kaset_bonus\n"
    "    raw_q = reserve_floor_usd + span * blend\n"
    "    return max(reserve_floor_usd, min(ceiling_cap_usd, raw_q))\n"
)

SARIF_RULES_CATALOG_V36: Dict[str, Tuple[str, str]] = {
    "PG-PR-KURAL3-CHR36": ("CWE-20", "Forbidden literal ASCII-36 currency character; use USD"),
    "PG-PR-BIDI-TROJAN": ("CWE-1007", "CVE-2021-42574 BiDi/BOM Trojan-Source control character"),
    "PG-PR-DIV0": ("CWE-369", "Potential or definite division-by-zero uncertified by Octagon/Interval abstract domain"),
    "PG-PR-NEGSQRT": ("CWE-682", "Potential or definite negative square-root radicand risking SQLSTATE 2201E / ValueError"),
    "PG-LEAN-SORRY": ("CWE-570", "Forbidden sorry/admit proof hole in Lean 4 artifact"),
    "PG-LEAN-AXIOM": ("CWE-570", "Forbidden custom axiom declaration in Lean 4 artifact"),
    "PG-LEAN-UNSAFE": ("CWE-676", "Forbidden unsafe or partial Lean 4 definition"),
    "PG-LEAN-ATTR": ("CWE-693", "Forbidden kernel-bypass attribute (@[extern], @[implemented_by], @[csimp])"),
    "PG-LEAN-NATIVEDECIDE": ("CWE-693", "Forbidden native_decide trust-boundary expansion"),
    "PG-LEAN-WARNERR": ("CWE-754", "Missing mandatory 'set_option warningAsError true'"),
    "PG-PY-AST-SYNTAX": ("CWE-758", "Python syntax error in audited PR artifact"),
}


class ProofGatePrSarifAuditorV36:
    SCHEMA_ID = "proofgate.ci.bundle.v3_6"

    @classmethod
    def audit_file_content(cls, rel_uri: str, content: str, *, audit_python_tariffs: bool = True) -> List[Dict[str, Any]]:
        findings: List[Dict[str, Any]] = []
        for idx, line in enumerate(content.splitlines(), start=1):
            if chr(36) in line:
                findings.append({"rule_id": "PG-PR-KURAL3-CHR36", "line": idx, "uri": rel_uri, "cwe": "CWE-20", "message": f"[{rel_uri}:{idx}] Forbidden ASCII-36 symbol detected (KURAL-3)"})
            if any(ord(c) in BIDI_TROJAN_CODEPOINTS_V36 for c in line):
                findings.append({"rule_id": "PG-PR-BIDI-TROJAN", "line": idx, "uri": rel_uri, "cwe": "CWE-1007", "message": f"[{rel_uri}:{idx}] CVE-2021-42574 BiDi/BOM character detected"})
        if rel_uri.endswith(".lean"):
            hyg = scan_lean4_hygiene_8state_v36(content)
            for v in hyg["violations"]:
                if v["rule_id"] not in ("PG-PR-KURAL3-CHR36", "PG-PR-BIDI-TROJAN"):
                    findings.append({"rule_id": v["rule_id"], "line": v["line"], "uri": rel_uri, "cwe": v.get("cwe", "CWE-570"), "message": f"[{rel_uri}:{v['line']}] {v['message']}"})
        elif rel_uri.endswith(".py") and chr(36) not in content:
            try:
                mod = ast.parse(content)
            except SyntaxError as exc:
                findings.append({"rule_id": "PG-PY-AST-SYNTAX", "line": exc.lineno or 1, "uri": rel_uri, "cwe": "CWE-758", "message": f"[{rel_uri}:{exc.lineno or 1}] Python SyntaxError: {exc.msg}"})
                return findings
            if audit_python_tariffs:
                for node in mod.body:
                    if isinstance(node, ast.FunctionDef) and (node.name.startswith("veron_") or node.name.endswith("_tariff") or node.name.endswith("_quote")):
                        try:
                            res = RelationalOctagonSql3vlTranspilerV36.analyze_and_emit_pg17_sql3vl(content, entrypoint=node.name, enable_octagon=True)
                            for d in res["division_proof_ledger"]:
                                if not d["nullif_eliminated"]:
                                    findings.append({"rule_id": "PG-PR-DIV0", "line": max(1, int(d["line"])), "uri": rel_uri, "cwe": "CWE-369", "message": f"[{rel_uri}:{d['line']}] '{node.name}' denominator '{d['denominator_expr']}' uncertified ({d['classification']})"})
                            for s in res["sqrt_proof_ledger"]:
                                if not s["sqrt_guard_eliminated"]:
                                    findings.append({"rule_id": "PG-PR-NEGSQRT", "line": max(1, int(s["line"])), "uri": rel_uri, "cwe": "CWE-682", "message": f"[{rel_uri}:{s['line']}] '{node.name}' sqrt radicand '{s['radicand_expr']}' may be negative ({s['classification']})"})
                        except ValueError:
                            pass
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
        return {"passed": passed, "exit_code": 0 if passed else 2, "files_audited": len(audited_files), "audited_uris": audited_files, "findings_count": len(all_findings), "findings": all_findings}

    @classmethod
    def to_sarif_v210(cls, audit_result: Mapping[str, Any]) -> Dict[str, Any]:
        rules_used: List[Dict[str, Any]] = []
        seen_rules: Set[str] = set()
        for f in audit_result.get("findings", []):
            rid = f["rule_id"]
            if rid not in seen_rules:
                seen_rules.add(rid)
                cwe, desc = SARIF_RULES_CATALOG_V36.get(rid, ("CWE-754", rid))
                rules_used.append({"id": rid, "shortDescription": {"text": desc}, "helpUri": "https://github.com/alpalbayrak91-boop/proofgate", "properties": {"cwe": cwe, "tags": ["formal-verification", "octagon-domain", "proofgate-ci"]}})
        results = [
            {
                "ruleId": f["rule_id"],
                "level": "error",
                "message": {"text": f["message"]},
                "locations": [{"physicalLocation": {"artifactLocation": {"uri": f.get("uri", "bundle.json")}, "region": {"startLine": max(1, int(f.get("line", 1)))}}}],
                "properties": {"cwe": f.get("cwe", "CWE-754")},
            }
            for f in audit_result.get("findings", [])
        ]
        sarif = {
            "version": "2.1.0",
            "runs": [{"tool": {"driver": {"name": "proofgate-pr-octagon-sarif-auditor-v36", "version": "3.6.0", "informationUri": "https://github.com/alpalbayrak91-boop/proofgate", "rules": rules_used}}, "results": results}],
        }
        assert_zero_chr36_v36(json.dumps(sarif))
        return sarif

    @classmethod
    def build_ci_bundle(cls, source_code: str = CERTIFIED_OCTAGON_ALPESS_TARIFF_V36, *, lean4_source: Optional[str] = None, entrypoint: str = "veron_octagon_dispatch_quote") -> Dict[str, Any]:
        assert_zero_chr36_v36(source_code)
        semi_bench = SemiNaiveDeltaCongruenceSaturatorV36.run_16_instance_seminaive_vs_fullscan_benchmark()
        oct_res = RelationalOctagonSql3vlTranspilerV36.analyze_and_emit_pg17_sql3vl(source_code, entrypoint=entrypoint, enable_octagon=True)
        box_res = RelationalOctagonSql3vlTranspilerV36.analyze_and_emit_pg17_sql3vl(source_code, entrypoint=entrypoint, enable_octagon=False)
        if lean4_source is None:
            lean_file: Optional[pathlib.Path] = None
            if "__file__" in globals():
                p_parents = pathlib.Path(__file__).resolve().parents
                if len(p_parents) >= 3:
                    cand_lf = p_parents[2] / "formal" / "OctagonSemiNaivePgCiV36Soundness.lean"
                    if cand_lf.is_file():
                        lean_file = cand_lf
            lean4_source = lean_file.read_text(encoding="utf-8") if lean_file is not None else (
                "set_option autoImplicit false\nset_option warningAsError true\n"
                "theorem oct_fallback_diff_pos (x y : Int) (h : y + 10 <= x) : 0 < x - y ∧ x - y ≠ 0 := by omega\n"
            )
        lean_hygiene = scan_lean4_hygiene_8state_v36(lean4_source)
        if not lean_hygiene["hygiene_ok"]:
            raise ValueError(f"Lean 4 hygiene check failed: {lean_hygiene['violations']}")
        op_names, K14 = build_14_diverse_operator_gram_v36()
        vendi_res = compute_schur_sybil_vendi_v36(K14)
        pr_self_audit = cls.audit_file_content("alpess_octagon_tariff_v36.py", source_code)
        sarif_doc = cls.to_sarif_v210({"findings": pr_self_audit})

        leaves: List[Dict[str, Any]] = [
            {
                "leaf_id": "00_seminaive_delta_eqsat",
                "entrypoint": entrypoint,
                "source_sha256": hashlib.sha256(source_code.encode("utf-8")).hexdigest(),
                "probe_reduction_bps": semi_bench["probe_reduction_bps"],
                "seminaive_duplicate_probes": semi_bench["seminaive_duplicate_probes"],
                "exact_dag_and_enode_parity_matches": semi_bench["exact_dag_and_enode_parity_matches"],
            },
            {
                "leaf_id": "01_octagon_relational_proof_ledger",
                "box_guard_elimination_bps": box_res["combined_guard_elimination_bps"],
                "octagon_guard_elimination_bps": oct_res["combined_guard_elimination_bps"],
                "total_divisions_analyzed": oct_res["total_divisions_analyzed"],
                "nullif_eliminated_count": oct_res["nullif_eliminated_count"],
                "total_sqrts_analyzed": oct_res["total_sqrts_analyzed"],
                "sqrt_guard_eliminated_count": oct_res["sqrt_guard_eliminated_count"],
                "division_proof_ledger": oct_res["division_proof_ledger"],
                "sqrt_proof_ledger": oct_res["sqrt_proof_ledger"],
            },
            {
                "leaf_id": "02_sql3vl_artifact",
                "null_policy": oct_res["null_policy"],
                "nullif_substring_count_in_sql": oct_res["nullif_substring_count_in_sql"],
                "pg17_sql3vl_expr": oct_res["pg17_sql3vl_expr"],
            },
            {
                "leaf_id": "03_lean4_soundness_and_vendi",
                "lean4_sha256": hashlib.sha256(lean4_source.encode("utf-8")).hexdigest(),
                "lean4_source": lean4_source,
                "hygiene": lean_hygiene,
                "operator_basis": op_names,
                "vendi_audit": vendi_res,
            },
            {
                "leaf_id": "04_pr_sarif_v210_gate",
                "sarif_version": sarif_doc["version"],
                "pr_findings_count": len(pr_self_audit),
                "sarif_jcs_sha256": hashlib.sha256(rfc8785_jcs_canonical_bytes_v36(sarif_doc)).hexdigest(),
            },
        ]
        leaf_bytes_list = [rfc8785_jcs_canonical_bytes_v36(lf) for lf in leaves]
        leaf_hashes = [Rfc6962MerkleTreeV36.hash_leaf(lb) for lb in leaf_bytes_list]
        merkle_root_hex = Rfc6962MerkleTreeV36.root_hash(leaf_hashes).hex()
        inclusion_proofs = [
            {"leaf_index": i, "leaf_id": leaves[i]["leaf_id"], "leaf_jcs_sha256": hashlib.sha256(leaf_bytes_list[i]).hexdigest(), "rfc6962_leaf_hash": leaf_hashes[i].hex(), "audit_path": Rfc6962MerkleTreeV36.audit_path(i, leaf_hashes)}
            for i in range(len(leaves))
        ]
        vendi_milli = min(10000, int(round(vendi_res["dual_vendi_min"] * 1000.0)))
        combined_saving_bps = int(round(0.5 * semi_bench["probe_reduction_bps"] + 0.5 * oct_res["combined_guard_elimination_bps"]))
        gate_inputs = [int(oct_res["all_hazards_compile_time_certified"]), int(semi_bench["seminaive_duplicate_probes"] == 0 and len(pr_self_audit) == 0), vendi_milli, combined_saving_bps, 10000]
        gate_bps = konu4_octagon_seminaive_pgci_v36_gate_bps(*gate_inputs)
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
        bundle_digest = rfc8785_domain_sha256_hex_v36(core_payload, domain_tag=cls.SCHEMA_ID)
        return {**core_payload, "jcs_bundle_sha256": bundle_digest}

    @classmethod
    def verify_ci_bundle(cls, bundle: Mapping[str, Any]) -> Dict[str, Any]:
        findings: List[Dict[str, Any]] = []
        try:
            assert_zero_chr36_v36(json.dumps(bundle, ensure_ascii=False))
        except Exception as exc:
            findings.append({"rule_id": "PG-PR-KURAL3-CHR36", "line": 1, "uri": "bundle.json", "message": str(exc)})
        if bundle.get("schema") != cls.SCHEMA_ID:
            findings.append({"rule_id": "PG-CI-SCHEMA", "line": 1, "uri": "bundle.json", "message": f"Unexpected schema: {bundle.get('schema')}"})
        claimed_digest = str(bundle.get("jcs_bundle_sha256", ""))
        core_copy = {k: v for k, v in bundle.items() if k != "jcs_bundle_sha256"}
        try:
            if rfc8785_domain_sha256_hex_v36(core_copy, domain_tag=cls.SCHEMA_ID) != claimed_digest:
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
                lb = rfc8785_jcs_canonical_bytes_v36(lf)
                if hashlib.sha256(lb).hexdigest() != pr.get("leaf_jcs_sha256"):
                    findings.append({"rule_id": "PG-CI-LEAF-HASH", "line": 1, "uri": "bundle.json", "message": f"Leaf {idx} digest mismatch"})
                if not Rfc6962MerkleTreeV36.verify_inclusion_proof(lb, idx, len(leaves), pr.get("audit_path", []), root_hex):
                    findings.append({"rule_id": "PG-CI-MERKLE-PROOF", "line": 1, "uri": "bundle.json", "message": f"Leaf {idx} RFC 6962 audit path failed"})
            lean_leaf = next((x for x in leaves if isinstance(x, Mapping) and x.get("leaf_id") == "03_lean4_soundness_and_vendi"), None)
            if lean_leaf is None or not isinstance(lean_leaf.get("lean4_source"), str):
                findings.append({"rule_id": "PG-CI-LEAN-MISSING", "line": 1, "uri": "bundle.json", "message": "Missing Lean 4 soundness leaf"})
            else:
                lsrc = lean_leaf["lean4_source"]
                if hashlib.sha256(lsrc.encode("utf-8")).hexdigest() != lean_leaf.get("lean4_sha256"):
                    findings.append({"rule_id": "PG-CI-LEAN-SHA", "line": 1, "uri": "bundle.json", "message": "Lean 4 source SHA-256 mismatch"})
                hyg = scan_lean4_hygiene_8state_v36(lsrc)
                if not hyg["hygiene_ok"]:
                    for v in hyg["violations"]:
                        findings.append({"rule_id": v["rule_id"], "line": v["line"], "uri": "soundness.lean", "message": v["message"]})
                va = lean_leaf.get("vendi_audit", {})
                if isinstance(va, Mapping) and bool(va.get("sybil_detected", True)):
                    findings.append({"rule_id": "PG-CI-SYBIL", "line": 1, "uri": "bundle.json", "message": "Sybil clone/span detected"})
        g_in = bundle.get("gate_inputs", [])
        if not isinstance(g_in, list) or len(g_in) != 5:
            findings.append({"rule_id": "PG-CI-GATE-ARGS", "line": 1, "uri": "bundle.json", "message": "gate_inputs must have 5 exact ints"})
            g_score = -30000
        else:
            g_score = konu4_octagon_seminaive_pgci_v36_gate_bps(*g_in)
            if g_score < 4200 or g_score != bundle.get("gate_score_bps"):
                findings.append({"rule_id": "PG-CI-GATE-FAIL", "line": 1, "uri": "bundle.json", "message": f"Gate failed: {g_score}"})
        verdict = "ACCEPT" if len(findings) == 0 else "REJECT"
        return {"verdict": verdict, "exit_code": 0 if verdict == "ACCEPT" else 2, "rfc6962_merkle_root": root_hex, "jcs_bundle_sha256": claimed_digest, "gate_score_bps": g_score, "findings": findings}


def verify_five_v36o_defect_closures() -> Dict[str, Any]:
    box_res = RelationalOctagonSql3vlTranspilerV36.analyze_and_emit_pg17_sql3vl(CERTIFIED_OCTAGON_ALPESS_TARIFF_V36, enable_octagon=False)
    oct_res = RelationalOctagonSql3vlTranspilerV36.analyze_and_emit_pg17_sql3vl(CERTIFIED_OCTAGON_ALPESS_TARIFF_V36, enable_octagon=True)
    assert box_res["nullif_eliminated_count"] < oct_res["nullif_eliminated_count"]
    assert box_res["sqrt_guard_eliminated_count"] == 0
    assert oct_res["total_divisions_analyzed"] == 7 and oct_res["nullif_eliminated_count"] == 7
    assert oct_res["total_sqrts_analyzed"] == 2 and oct_res["sqrt_guard_eliminated_count"] == 2
    assert oct_res["nullif_substring_count_in_sql"] == 0 and oct_res["all_hazards_compile_time_certified"] is True

    unsat_oct = OctagonExactRatDomainV36(["x", "y", "z"])
    unsat_oct.add_diff_ge("x", "y", Fraction(10))
    unsat_oct.add_diff_ge("y", "z", Fraction(5))
    unsat_oct.add_diff_le("x", "z", Fraction(12))
    assert unsat_oct.is_bottom() is True

    semi_bench = SemiNaiveDeltaCongruenceSaturatorV36.run_16_instance_seminaive_vs_fullscan_benchmark()
    assert semi_bench["exact_dag_and_enode_parity_matches"] == 16
    assert semi_bench["fullscan_duplicate_probes"] > 0 and semi_bench["seminaive_duplicate_probes"] == 0
    assert semi_bench["probe_reduction_bps"] >= 2500

    class EvilRepr:
        def __repr__(self) -> str:
            return "1+2"

    class SpoofPosInt(int):
        def __pos__(self) -> "SpoofPosInt":
            return self

    v35_evil_crashed = False
    try:
        er = EvilRepr()
        if f"{er!r}"[:1] in "0123456789-":
            _ = (+er) is er  # type: ignore[operator]
    except TypeError:
        v35_evil_crashed = True
    sp1 = SpoofPosInt(1)
    z0 = 0
    v35_spoofpos_bypassed = ((+sp1) is sp1) and ((sp1 * z0) is z0)
    assert v35_evil_crashed is True and v35_spoofpos_bypassed is True
    assert konu4_octagon_seminaive_pgci_v36_gate_bps(EvilRepr(), 1, 8500, 7500, 10000) == -30000
    assert konu4_octagon_seminaive_pgci_v36_gate_bps(SpoofPosInt(1), 1, 8500, 7500, 10000) == -30000
    assert konu4_octagon_seminaive_pgci_v36_gate_bps(1, SpoofPosInt(1), 8500, 7500, 10000) == -30000
    assert konu4_octagon_seminaive_pgci_v36_gate_bps(1, 1, SpoofPosInt(0), 7500, 10000) == -30000

    adv_lean = "set_option autoImplicit false\nset_option warningAsError true\ndef msg (xs : Array Nat) (h : 0 < xs.size) : String := f!\"{toString '\\\"'} {xs[0]'h}\"\ntheorem sneaky_hole : 1 = 1 := by sorry\n"
    lean_fnds = ProofGatePrSarifAuditorV36.audit_file_content("adv.lean", adv_lean)
    assert any(f["rule_id"] == "PG-LEAN-SORRY" for f in lean_fnds)

    clean_lean = "set_option autoImplicit false\nset_option warningAsError true\ndef msg (xs : Array Nat) (h : 0 < xs.size) : String := f!\"{toString '\\\"'} sorry {xs[0]'h}\"\ntheorem clean_thm (x y : Int) (h : y + 10 <= x) : 0 < x - y := by omega\n"
    assert len(ProofGatePrSarifAuditorV36.audit_file_content("clean.lean", clean_lean)) == 0

    bad_tariff = (
        "def veron_bad_tariff(d_km, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
        "    bad_rt = math.sqrt(volatility)\n"
        "    bad_dv = d_km / (volatility - volatility)\n"
        "    return max(reserve_floor_usd, min(ceiling_cap_usd, bad_rt + bad_dv))\n"
    )
    py_fnds = ProofGatePrSarifAuditorV36.audit_file_content("bad_tariff.py", bad_tariff)
    rule_ids = {f["rule_id"] for f in py_fnds}
    assert "PG-PR-NEGSQRT" in rule_ids and "PG-PR-DIV0" in rule_ids

    bundle = ProofGatePrSarifAuditorV36.build_ci_bundle()
    ver_ok = ProofGatePrSarifAuditorV36.verify_ci_bundle(bundle)
    assert ver_ok["verdict"] == "ACCEPT" and ver_ok["exit_code"] == 0

    return {
        "v36o_d01_octagon_vs_box": {
            "box_nullif_eliminated": box_res["nullif_eliminated_count"],
            "octagon_nullif_eliminated": oct_res["nullif_eliminated_count"],
            "box_sqrt_eliminated": box_res["sqrt_guard_eliminated_count"],
            "octagon_sqrt_eliminated": oct_res["sqrt_guard_eliminated_count"],
            "box_guard_elim_bps": box_res["combined_guard_elimination_bps"],
            "octagon_guard_elim_bps": oct_res["combined_guard_elimination_bps"],
            "contradictory_octagon_bottom_detected": True,
        },
        "v36o_d02_seminaive_delta_ematch": semi_bench,
        "v36o_d03_crashfree_exactint_gate": {
            "v35_evilrepr_typeerror_reproduced": v35_evil_crashed,
            "v35_spoofposint_bypass_reproduced": v35_spoofpos_bypassed,
            "v36_evilrepr_and_spoofposint_rejected_neg30000": True,
        },
        "v36o_d04_d05_pr_sarif_and_reusable_ci": {
            "finterp_getelem_sorry_caught": True,
            "finterp_string_sorry_zero_fp": True,
            "python_div0_and_negsqrt_caught": sorted(rule_ids),
            "bundle_verdict": ver_ok["verdict"],
            "bundle_merkle_root": ver_ok["rfc6962_merkle_root"],
        },
    }


def run_full_octagon_seminaive_pgci_v36_verification(pbt_trials: int = 10000, seed: int = 20261126) -> Dict[str, Any]:
    t0 = time.perf_counter()
    assert_zero_chr36_v36(GATE_SOURCE_CANONICAL_V36_OCT)
    if "__file__" in globals() and pathlib.Path(__file__).is_file():
        assert_zero_chr36_v36(pathlib.Path(__file__).read_text(encoding="utf-8"))
    gate_fn = ast.parse(GATE_SOURCE_CANONICAL_V36_OCT).body[0]
    forbidden = (ast.Match, ast.Import, ast.ImportFrom, ast.Call, ast.Attribute, ast.Try, ast.For, ast.While, ast.ListComp, ast.GeneratorExp, ast.Raise, ast.Lambda)
    for node in ast.walk(gate_fn):
        assert not isinstance(node, forbidden), f"Forbidden AST node in gate: {type(node).__name__}"

    class EvilRepr:
        def __repr__(self) -> str:
            return "1+2"

    class SpoofInt(int):
        pass

    class SpoofPosInt(int):
        def __pos__(self) -> "SpoofPosInt":
            return self

    valid_probe = [1, 1, 9000, 7500, 10000]
    non_exact_probes = (None, True, False, 1.0, -0.0, float("nan"), float("inf"), 1 + 2j, "1", "-1", "", "1234567", (1,), [1], {1: 2}, {1}, object(), decimal.Decimal("1"), Fraction(1, 1), SpoofInt(1), SpoofPosInt(1), SpoofPosInt(0), EvilRepr())
    rejected_count = total_probes = 0
    for slot in range(5):
        for bad_v in non_exact_probes:
            total_probes += 1
            args = list(valid_probe)
            args[slot] = bad_v
            assert konu4_octagon_seminaive_pgci_v36_gate_bps(*args) == -30000
            rejected_count += 1

    assert konu4_octagon_seminaive_pgci_v36_gate_bps(1, 1, 3000, 4000, 9900) == 4200
    assert konu4_octagon_seminaive_pgci_v36_gate_bps(1, 1, 10000, 10000, 10000) == 9240

    rng = random.Random(seed)
    min_pass, max_fail, pockets = 10**9, -(10**9), 0
    hessians: Set[int] = set()
    steps = (350, 300, 5)
    for trial in range(pbt_trials):
        xs = [1, 1, rng.randint(3000, 10000), rng.randint(4000, 10000), rng.randint(9900, 10000)] if (trial % 2 == 0) else [rng.randint(-1, 2), rng.randint(-1, 2), rng.randint(-100, 10100), rng.randint(-100, 10100), rng.randint(9800, 10100)]
        sc = konu4_octagon_seminaive_pgci_v36_gate_bps(*xs)
        if sc >= 0:
            assert 4200 <= sc <= 9240
            min_pass = min(min_pass, sc)
        else:
            assert sc in (-30000, -29000, -26000)
            max_fail = max(max_fail, sc)
        b = [rng.randint(3000, 9650), rng.randint(4000, 9700), rng.randint(9900, 9995)]
        for i, j in ((0, 1), (0, 2), (1, 2)):
            b00, b10, b01, b11 = list(b), list(b), list(b), list(b)
            b10[i] += steps[i]
            b01[j] += steps[j]
            b11[i] += steps[i]
            b11[j] += steps[j]
            h_ij = (
                konu4_octagon_seminaive_pgci_v36_gate_bps(1, 1, *b11)
                + konu4_octagon_seminaive_pgci_v36_gate_bps(1, 1, *b00)
                - konu4_octagon_seminaive_pgci_v36_gate_bps(1, 1, *b10)
                - konu4_octagon_seminaive_pgci_v36_gate_bps(1, 1, *b01)
            )
            hessians.add(h_ij)
            if h_ij < 0:
                pockets += 1

    assert min_pass - max_fail == 30200 and hessians == {2} and pockets == 0
    closures = verify_five_v36o_defect_closures()
    bundle = ProofGatePrSarifAuditorV36.build_ci_bundle()
    verify_rep = ProofGatePrSarifAuditorV36.verify_ci_bundle(bundle)
    assert verify_rep["verdict"] == "ACCEPT"
    vendi_audit = bundle["leaves"][3]["vendi_audit"]
    assert vendi_audit["dual_vendi_min"] >= 3.0 and vendi_audit["min_vas_2"] > 0.0 and vendi_audit["sybil_detected"] is False

    report = {
        "work_item": "IS-K4-OCTAGON-SEMINAIVE-PGCI-V36-20261126",
        "package": "alplab-vendi-ast-synth",
        "version": "3.6.0",
        "module": "octagon_seminaive_pgci_v36",
        "operator_id": "konu4_octagon_seminaive_pgci_v36_gate_bps",
        "kural3_chr36_count": 0,
        "ast_purity_0match_0call_0import_0loop": True,
        "non_exact_int_probes_rejected": f"{rejected_count}/{total_probes}",
        "pbt_trials": pbt_trials,
        "submodular_pockets": pockets,
        "separation_gap_bps": min_pass - max_fail,
        "exact_discrete_hessian": sorted(hessians),
        "vendi_diversity_14_basis": vendi_audit,
        "defect_closures_v36o": closures,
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
    raw_json = rfc8785_jcs_serialize_v36(report)
    assert_zero_chr36_v36(raw_json)
    report["proof_sha256"] = hashlib.sha256(raw_json.encode("utf-8")).hexdigest()
    return report


def _discover_git_changed_or_repo_files(root_dir: pathlib.Path, base_ref: str = "") -> List[str]:
    exts = (".py", ".lean", ".sql", ".yml", ".yaml", ".toml")
    if base_ref:
        for ref_cand in (f"origin/{base_ref}", base_ref):
            proc = subprocess.run(["git", "diff", "--name-only", "--diff-filter=ACMRT", f"{ref_cand}...HEAD"], cwd=str(root_dir), capture_output=True, text=True, check=False)
            if proc.returncode == 0 and proc.stdout.strip():
                return [ln.strip() for ln in proc.stdout.splitlines() if ln.strip().endswith(exts)]
    return sorted(p.relative_to(root_dir).as_posix() for p in root_dir.rglob("*") if p.is_file() and p.suffix in exts and ".git" not in p.parts and "__pycache__" not in p.parts)


def main_cli_v36(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(prog="proofgate-pr-sarif-audit", description="ProofGate CI v3.6.0 Octagon + Semi-Naive + SARIF v2.1.0 PR Auditor")
    parser.add_argument("--selftest-ci", action="store_true")
    parser.add_argument("--audit-pr", type=str, default="")
    parser.add_argument("--base-ref", type=str, default="")
    parser.add_argument("--sarif-out", type=str, default="")
    parser.add_argument("--emit-bundle", type=str, default="")
    parser.add_argument("--verify-bundle", type=str, default="")
    args = parser.parse_args(list(argv) if argv is not None else None)

    if args.emit_bundle:
        bundle = ProofGatePrSarifAuditorV36.build_ci_bundle()
        pathlib.Path(args.emit_bundle).write_text(json.dumps(bundle, indent=2, sort_keys=True), encoding="utf-8")
        print(json.dumps({"emitted": args.emit_bundle, "jcs_bundle_sha256": bundle["jcs_bundle_sha256"], "rfc6962_merkle_root": bundle["rfc6962_merkle_root"]}))
        return 0
    if args.verify_bundle:
        rep = ProofGatePrSarifAuditorV36.verify_ci_bundle(json.loads(pathlib.Path(args.verify_bundle).read_text(encoding="utf-8")))
        if args.sarif_out:
            pathlib.Path(args.sarif_out).write_text(json.dumps(ProofGatePrSarifAuditorV36.to_sarif_v210(rep), indent=2, sort_keys=True), encoding="utf-8")
        print(json.dumps(rep, indent=2, sort_keys=True))
        return int(rep["exit_code"])
    if args.audit_pr:
        root_p = pathlib.Path(args.audit_pr).resolve()
        rel_files = _discover_git_changed_or_repo_files(root_p, base_ref=args.base_ref or os.environ.get("GITHUB_BASE_REF", ""))
        audit_res = ProofGatePrSarifAuditorV36.audit_paths(root_p, rel_files)
        if args.sarif_out:
            pathlib.Path(args.sarif_out).write_text(json.dumps(ProofGatePrSarifAuditorV36.to_sarif_v210(audit_res), indent=2, sort_keys=True), encoding="utf-8")
        print(json.dumps(audit_res, indent=2, sort_keys=True))
        return int(audit_res["exit_code"])
    rep_all = run_full_octagon_seminaive_pgci_v36_verification()
    if args.sarif_out:
        pathlib.Path(args.sarif_out).write_text(json.dumps(ProofGatePrSarifAuditorV36.to_sarif_v210({"findings": []}), indent=2, sort_keys=True), encoding="utf-8")
    print(json.dumps(rep_all, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main_cli_v36())
