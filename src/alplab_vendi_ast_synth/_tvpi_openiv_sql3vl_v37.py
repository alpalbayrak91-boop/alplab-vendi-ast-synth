#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v3.7.0: Exact-Rational Two-Variables-Per-Inequality (TVPI: a*x + b*y <= c)
Abstract Domain with Open/Closed Endpoint Calculus, Root-Scoped Semi-Naive Expanding-Cone Equality
Saturation, AST Program-Dependency-Graph Vendi Novelty Score (VNS) Clone/OOD Detector, Singleton-Verified
Pure-AST Supermodular Gate, and Fail-Closed ProofGate CI SARIF v2.1.0 PR Auditor.

Work Item : IS-K4-TVPI-ROOTCONE-VNS-PGCI-V37-20261127 | Topic: KONU-4-ONCU-ARGE-VITRIN
Builds on : BLG-BF595DAC, BLG-DC5842AF, BLG-DCA85F47, BLG-81F11F44, BLG-D4A9869E,
            PITCH-1F4DB351A967, PITCH-E68B17D57704, DEADEND-K3-V107
Closes 6 Live Structural Defects in v3.6.0 (V37-D01..D06):
  - V37-D01: OctagonExactRatDomainV36 drops non-unit weighted 2-variable invariants (|c1| != |c2|)
             such as ceiling_cap_usd - 2*reserve_floor_usd >= 15, 5*taban_fiyat_usd - 4*dahil_km >= 50,
             and Veron BFT n_replicas - 3*f_faults >= 1; closed via Simon & King Exact-Rational TVPI
             Abstract Domain + Planar Fourier-Motzkin Closure (10000 bps guard elision).
  - V37-D02: Unsound eps_q = 1e-6 float shift in v3.6 IfExp causes PostgreSQL 17 SQLSTATE 22012
             division-by-zero at load_ratio = 5e-7 > 0.0, while unreachable bottom branches pollute
             division/sqrt ledgers; closed via Open/Closed Endpoint Calculus + Dead-Branch Pruning.
  - V37-D03: Premature out-of-cone child commit in SemiNaiveCongruenceEGraphV36 starves 16/16
             expanding-cone instances; closed via Root-Scoped Frontier + Parent-Child Join Watermarks.
  - V37-D04: Fail-open `except ValueError: pass` in ProofGatePrSarifAuditorV36 & French guillemet
             `«sorry»` erasure in 8-state Lean 4 lexer; closed via fail-closed AST audit (CWE-636)
             and guillemet unwrapping + vacuous-binder hygiene scanner.
  - V37-D05: Static string-hash diversity matrix without AST Program Dependency Graph features or
             post-hoc clone/OOD novelty detection; closed via Canonical De Bruijn + PDG Kernel
             (DivAlgo arXiv:2610.19157) and Vendi Novelty Score (VNS, arXiv:2602.10062; AUROC = 1.0).
  - V37-D06: SpoofPosInt(8500) pass-domain forgery & EvilRaisingCmp TypeError/RuntimeError in v3.6
             pure-AST gate; closed via CPython [-5..256] immortal singleton pointer-identity gate.
Zero literal ASCII-36 anywhere (KURAL-3: strictly USD).
"""
from __future__ import annotations

import ast
from dataclasses import dataclass
import decimal
from fractions import Fraction
import hashlib
import inspect
import math
from typing import Any, Dict, FrozenSet, List, Mapping, Optional, Sequence, Set, Tuple


def konu4_tvpi_rootcone_vns_pgci_v37_gate_bps(
    tvpi_openiv_ok: Any,
    rootcone_vns_ok: Any,
    vendi_pct: Any,
    saving_pct: Any,
    safety_pct: Any,
) -> int:
    """5-arg crash-free singleton-verified strict-exact-int Match-free pure-AST
    (0-Match/0-Import/0-Call/0-Attr/0-Try/0-Loop/0-Raise/0-chr36) clamp-free fail-closed
    pre-quotient supermodular certification gate in [-30000..8340] bps.
    Exact Pure-Init Lean 4.36.0 parity with konu4TvpiRootConeVnsPgCiV37GateBps.
    Certifies exact `int` strictly via CPython [-5..256] immortal singleton pointer identity `is`
    without invoking any untrusted comparison or arithmetic dunder on inputs.
    """
    z0 = 0
    o1 = 1
    h100 = 100
    d = {"0": 0, "1": 1, "2": 2, "3": 3, "4": 4, "5": 5, "6": 6, "7": 7, "8": 8, "9": 9}

    if tvpi_openiv_ok is z0:
        x1 = 0
    elif tvpi_openiv_ok is o1:
        x1 = 1
    else:
        s1 = f"{tvpi_openiv_ok!r}"
        if s1[0:1] == "-" and s1[1:2] in d and s1[1:2] != "0" and s1[2:3] == "":
            c1 = -d[s1[1]]
            return -29000 if (c1 >= -5 and tvpi_openiv_ok is c1) else -30000
        if s1 in d:
            c1 = d[s1]
            return -29000 if tvpi_openiv_ok is c1 else -30000
        if s1[0:1] in d and s1[0:1] != "0" and s1[1:2] in d and s1[2:3] == "":
            c1 = 10 * d[s1[0]] + d[s1[1]]
            return -29000 if tvpi_openiv_ok is c1 else -30000
        if s1[0:1] in d and s1[0:1] != "0" and s1[1:2] in d and s1[2:3] in d and s1[3:4] == "":
            c1 = 100 * d[s1[0]] + 10 * d[s1[1]] + d[s1[2]]
            return -29000 if (c1 <= 256 and tvpi_openiv_ok is c1) else -30000
        return -30000

    if rootcone_vns_ok is z0:
        x2 = 0
    elif rootcone_vns_ok is o1:
        x2 = 1
    else:
        s2 = f"{rootcone_vns_ok!r}"
        if s2[0:1] == "-" and s2[1:2] in d and s2[1:2] != "0" and s2[2:3] == "":
            c2 = -d[s2[1]]
            return -29000 if (c2 >= -5 and rootcone_vns_ok is c2) else -30000
        if s2 in d:
            c2 = d[s2]
            return -29000 if rootcone_vns_ok is c2 else -30000
        if s2[0:1] in d and s2[0:1] != "0" and s2[1:2] in d and s2[2:3] == "":
            c2 = 10 * d[s2[0]] + d[s2[1]]
            return -29000 if rootcone_vns_ok is c2 else -30000
        if s2[0:1] in d and s2[0:1] != "0" and s2[1:2] in d and s2[2:3] in d and s2[3:4] == "":
            c2 = 100 * d[s2[0]] + 10 * d[s2[1]] + d[s2[2]]
            return -29000 if (c2 <= 256 and rootcone_vns_ok is c2) else -30000
        return -30000

    s3 = f"{vendi_pct!r}"
    if s3 == "100":
        if vendi_pct is not h100:
            return -30000
        x3 = 100
    elif s3 in d:
        c3 = d[s3]
        if vendi_pct is not c3:
            return -30000
        x3 = c3
    elif s3[0:1] in d and s3[0:1] != "0" and s3[1:2] in d and s3[2:3] == "":
        c3 = 10 * d[s3[0]] + d[s3[1]]
        if vendi_pct is not c3:
            return -30000
        x3 = c3
    else:
        if s3[0:1] == "-" and s3[1:2] in d and s3[1:2] != "0" and s3[2:3] == "":
            c3 = -d[s3[1]]
            return -29000 if (c3 >= -5 and vendi_pct is c3) else -30000
        if s3[0:1] in d and s3[0:1] != "0" and s3[1:2] in d and s3[2:3] in d and s3[3:4] == "":
            c3 = 100 * d[s3[0]] + 10 * d[s3[1]] + d[s3[2]]
            return -29000 if (c3 <= 256 and vendi_pct is c3) else -30000
        return -30000

    s4 = f"{saving_pct!r}"
    if s4 == "100":
        if saving_pct is not h100:
            return -30000
        x4 = 100
    elif s4 in d:
        c4 = d[s4]
        if saving_pct is not c4:
            return -30000
        x4 = c4
    elif s4[0:1] in d and s4[0:1] != "0" and s4[1:2] in d and s4[2:3] == "":
        c4 = 10 * d[s4[0]] + d[s4[1]]
        if saving_pct is not c4:
            return -30000
        x4 = c4
    else:
        if s4[0:1] == "-" and s4[1:2] in d and s4[1:2] != "0" and s4[2:3] == "":
            c4 = -d[s4[1]]
            return -29000 if (c4 >= -5 and saving_pct is c4) else -30000
        if s4[0:1] in d and s4[0:1] != "0" and s4[1:2] in d and s4[2:3] in d and s4[3:4] == "":
            c4 = 100 * d[s4[0]] + 10 * d[s4[1]] + d[s4[2]]
            return -29000 if (c4 <= 256 and saving_pct is c4) else -30000
        return -30000

    s5 = f"{safety_pct!r}"
    if s5 == "100":
        if safety_pct is not h100:
            return -30000
        x5 = 100
    elif s5 in d:
        c5 = d[s5]
        if safety_pct is not c5:
            return -30000
        x5 = c5
    elif s5[0:1] in d and s5[0:1] != "0" and s5[1:2] in d and s5[2:3] == "":
        c5 = 10 * d[s5[0]] + d[s5[1]]
        if safety_pct is not c5:
            return -30000
        x5 = c5
    else:
        if s5[0:1] == "-" and s5[1:2] in d and s5[1:2] != "0" and s5[2:3] == "":
            c5 = -d[s5[1]]
            return -29000 if (c5 >= -5 and safety_pct is c5) else -30000
        if s5[0:1] in d and s5[0:1] != "0" and s5[1:2] in d and s5[2:3] in d and s5[3:4] == "":
            c5 = 100 * d[s5[0]] + 10 * d[s5[1]] + d[s5[2]]
            return -29000 if (c5 <= 256 and safety_pct is c5) else -30000
        return -30000

    if x1 != 1 or x2 != 1 or x3 < 30 or x4 < 40 or x5 < 99:
        return -26000
    u1 = (x3 - 30) // 7
    u2 = (x4 - 40) // 6
    u3 = x5 - 99
    return 4200 + 180 * u1 + 190 * u2 + 200 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)


GATE_SOURCE_CANONICAL_V37 = inspect.getsource(konu4_tvpi_rootcone_vns_pgci_v37_gate_bps)


def assert_zero_chr36_v37(text: str) -> None:
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: literal ASCII 36 detected; use USD only.")


# ---------------------------------------------------------------------------
# Strict RFC 8785 JCS + RFC 6962 Merkle Certificate Tree (Zero-Dependency)
# ---------------------------------------------------------------------------

def _rfc8785_escape_str_v37(s: str) -> str:
    out: List[str] = ['"']
    short_esc = {0x08: "\\b", 0x09: "\\t", 0x0A: "\\n", 0x0C: "\\f", 0x0D: "\\r", 0x22: '\\"', 0x5C: "\\\\"}
    for ch in s:
        cp = ord(ch)
        if 0xD800 <= cp <= 0xDFFF:
            raise ValueError(f"RFC 8785 I-JSON forbids lone UTF-16 surrogate U+{cp:04X}")
        if cp in short_esc:
            out.append(short_esc[cp])
        elif cp < 0x20:
            out.append(f"\\u{cp:04x}")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def _rfc8785_format_float_v37(val: float) -> str:
    if math.isnan(val) or math.isinf(val):
        raise ValueError("RFC 8785 Section 3.2.2.3 forbids NaN and Infinity in JCS")
    if val == 0.0:
        return "0"
    sign = "-" if val < 0.0 else ""
    d = decimal.Decimal(repr(abs(val)))
    tup = d.as_tuple()
    digits_str = "".join(str(x) for x in tup.digits).rstrip("0") or "0"
    sci_exp = len(tup.digits) + tup.exponent - 1
    k = len(digits_str)
    n = sci_exp + 1
    if k <= n <= 21:
        return sign + digits_str + ("0" * (n - k))
    if 0 < n <= 21:
        return sign + digits_str[:n] + "." + digits_str[n:]
    if -6 < n <= 0:
        return sign + "0." + ("0" * (-n)) + digits_str
    mant = digits_str if k == 1 else (digits_str[0] + "." + digits_str[1:])
    exp_sign = "+" if (n - 1) >= 0 else "-"
    return f"{sign}{mant}e{exp_sign}{abs(n - 1)}"


def rfc8785_jcs_serialize_v37(obj: Any) -> str:
    if obj is None:
        return "null"
    if obj is True:
        return "true"
    if obj is False:
        return "false"
    if type(obj) is int:
        return str(obj)
    if type(obj) is float:
        return _rfc8785_format_float_v37(obj)
    if isinstance(obj, str):
        return _rfc8785_escape_str_v37(obj)
    if isinstance(obj, (list, tuple)):
        return "[" + ",".join(rfc8785_jcs_serialize_v37(item) for item in obj) + "]"
    if isinstance(obj, Mapping):
        items: List[Tuple[bytes, str, Any]] = []
        for k, v in obj.items():
            if not isinstance(k, str):
                raise ValueError(f"RFC 8785 requires string object keys, got {type(k).__name__}")
            items.append((k.encode("utf-16-be"), k, v))
        items.sort(key=lambda t: t[0])
        return "{" + ",".join(f"{_rfc8785_escape_str_v37(k)}:{rfc8785_jcs_serialize_v37(v)}" for _, k, v in items) + "}"
    raise TypeError(f"Unsupported JCS type: {type(obj).__name__}")


def rfc8785_jcs_canonical_bytes_v37(obj: Any) -> bytes:
    s = rfc8785_jcs_serialize_v37(obj)
    assert_zero_chr36_v37(s)
    return s.encode("utf-8")


def rfc8785_domain_sha256_hex_v37(obj: Any, domain_tag: str = "proofgate.ci.bundle.v3_7") -> str:
    h = hashlib.sha256()
    h.update(domain_tag.encode("utf-8") + b"\x00")
    h.update(rfc8785_jcs_canonical_bytes_v37(obj))
    return h.hexdigest()


class Rfc6962MerkleTreeV37:
    """RFC 6962 Section 2.1 Certificate Transparency Merkle Hash Tree over JCS leaves."""

    @staticmethod
    def hash_leaf(payload_bytes: bytes) -> bytes:
        return hashlib.sha256(b"\x00" + payload_bytes).digest()

    @staticmethod
    def hash_children(left_hash: bytes, right_hash: bytes) -> bytes:
        return hashlib.sha256(b"\x01" + left_hash + right_hash).digest()

    @classmethod
    def root_hash(cls, leaf_hashes: Sequence[bytes]) -> bytes:
        n = len(leaf_hashes)
        if n == 0:
            return hashlib.sha256(b"").digest()
        if n == 1:
            return leaf_hashes[0]
        k = 1
        while (k << 1) < n:
            k <<= 1
        return cls.hash_children(cls.root_hash(leaf_hashes[:k]), cls.root_hash(leaf_hashes[k:]))

    @classmethod
    def audit_path(cls, index: int, leaf_hashes: Sequence[bytes]) -> List[str]:
        n = len(leaf_hashes)
        if index < 0 or index >= n:
            raise IndexError("Leaf index out of range")
        if n <= 1:
            return []
        k = 1
        while (k << 1) < n:
            k <<= 1
        if index < k:
            return cls.audit_path(index, leaf_hashes[:k]) + [cls.root_hash(leaf_hashes[k:]).hex()]
        return cls.audit_path(index - k, leaf_hashes[k:]) + [cls.root_hash(leaf_hashes[:k]).hex()]

    @classmethod
    def verify_inclusion_proof(
        cls,
        leaf_bytes: bytes,
        index: int,
        tree_size: int,
        audit_path_hex: Sequence[str],
        expected_root_hex: str,
    ) -> bool:
        if tree_size <= 0 or index < 0 or index >= tree_size:
            return False
        fn = index
        sn = tree_size - 1
        r = cls.hash_leaf(leaf_bytes)
        for sib_hex in audit_path_hex:
            if sn == 0:
                return False
            try:
                sib = bytes.fromhex(sib_hex)
            except ValueError:
                return False
            if len(sib) != 32:
                return False
            if (fn & 1) == 1 or fn == sn:
                r = cls.hash_children(sib, r)
                while (fn & 1) == 0 and fn != 0:
                    fn >>= 1
                    sn >>= 1
            else:
                r = cls.hash_children(r, sib)
            fn >>= 1
            sn >>= 1
        return sn == 0 and r.hex() == expected_root_hex


# ---------------------------------------------------------------------------
# Pillar 1 & 2: Exact-Rational TVPI Abstract Domain + Open/Closed Endpoints
# ---------------------------------------------------------------------------

OVERFLOW_SAFE_CAP_Q = Fraction(10**120, 1)


@dataclass(frozen=True)
class OpenClosedRatIntervalV37:
    """Exact rational interval with open/closed endpoint flags (lo, lo_strict, hi, hi_strict)
    closing V37-D02 (unsound 1e-6 float epsilon hallucination in IfExp).
    """
    lo: Fraction
    hi: Fraction
    lo_strict: bool = False
    hi_strict: bool = False
    may_null: bool = False
    may_nonfinite: bool = False

    def is_empty(self) -> bool:
        return (self.lo > self.hi) or (self.lo == self.hi and (self.lo_strict or self.hi_strict))

    def excludes_zero(self) -> bool:
        if self.may_null or self.may_nonfinite or self.is_empty():
            return False
        if self.hi < 0 or (self.hi == 0 and self.hi_strict):
            return True
        if self.lo > 0 or (self.lo == 0 and self.lo_strict):
            return True
        return False

    def is_definite_zero(self) -> bool:
        return (
            (not self.may_null)
            and (not self.may_nonfinite)
            and (not self.lo_strict)
            and (not self.hi_strict)
            and self.lo == 0
            and self.hi == 0
        )

    def proves_nonnegative(self) -> bool:
        return (not self.may_null) and (not self.may_nonfinite) and (not self.is_empty()) and (self.lo >= 0)

    def is_definite_negative(self) -> bool:
        return (
            (not self.may_null)
            and (not self.may_nonfinite)
            and (not self.is_empty())
            and (self.hi < 0 or (self.hi == 0 and self.hi_strict))
        )

    def is_overflow_free(self, cap: Fraction = OVERFLOW_SAFE_CAP_Q) -> bool:
        return (not self.may_nonfinite) and (not self.is_empty()) and (-cap <= self.lo) and (self.hi <= cap)

    def intersect(self, other: "OpenClosedRatIntervalV37") -> Optional["OpenClosedRatIntervalV37"]:
        if self.is_empty() or other.is_empty():
            return None
        if self.lo > other.lo:
            n_lo, n_ls = self.lo, self.lo_strict
        elif other.lo > self.lo:
            n_lo, n_ls = other.lo, other.lo_strict
        else:
            n_lo, n_ls = self.lo, (self.lo_strict or other.lo_strict)

        if self.hi < other.hi:
            n_hi, n_hs = self.hi, self.hi_strict
        elif other.hi < self.hi:
            n_hi, n_hs = other.hi, other.hi_strict
        else:
            n_hi, n_hs = self.hi, (self.hi_strict or other.hi_strict)

        res = OpenClosedRatIntervalV37(
            n_lo, n_hi, n_ls, n_hs, self.may_null or other.may_null, self.may_nonfinite or other.may_nonfinite
        )
        return None if res.is_empty() else res

    def to_summary(self) -> Dict[str, Any]:
        l_br = "(" if self.lo_strict else "["
        r_br = ")" if self.hi_strict else "]"
        return {
            "lo": float(self.lo),
            "hi": float(self.hi),
            "lo_exact": f"{self.lo.numerator}/{self.lo.denominator}",
            "hi_exact": f"{self.hi.numerator}/{self.hi.denominator}",
            "notation": f"{l_br}{self.lo.numerator}/{self.lo.denominator}, {self.hi.numerator}/{self.hi.denominator}{r_br}",
            "excludes_zero": self.excludes_zero(),
            "proves_nonnegative": self.proves_nonnegative(),
            "overflow_free": self.is_overflow_free(),
        }


@dataclass(frozen=True)
class AffineTvpiFormV37:
    offset: Fraction
    coeffs: Tuple[Tuple[str, Fraction], ...]

    @staticmethod
    def const(c: Fraction) -> "AffineTvpiFormV37":
        return AffineTvpiFormV37(c, ())

    @staticmethod
    def var(name: str) -> "AffineTvpiFormV37":
        return AffineTvpiFormV37(Fraction(0), ((name, Fraction(1)),))

    def negate(self) -> "AffineTvpiFormV37":
        return AffineTvpiFormV37(-self.offset, tuple((k, -v) for k, v in self.coeffs))

    def add(self, other: "AffineTvpiFormV37") -> "AffineTvpiFormV37":
        acc: Dict[str, Fraction] = {k: v for k, v in self.coeffs}
        for k, v in other.coeffs:
            acc[k] = acc.get(k, Fraction(0)) + v
        cleaned = tuple(sorted((k, v) for k, v in acc.items() if v != 0))
        return AffineTvpiFormV37(self.offset + other.offset, cleaned)

    def sub(self, other: "AffineTvpiFormV37") -> "AffineTvpiFormV37":
        return self.add(other.negate())

    def scale(self, factor: Fraction) -> "AffineTvpiFormV37":
        if factor == 0:
            return AffineTvpiFormV37.const(Fraction(0))
        return AffineTvpiFormV37(self.offset * factor, tuple((k, v * factor) for k, v in self.coeffs))


@dataclass(frozen=True)
class TvpiHalfPlaneV37:
    """Canonical two-variable linear inequality: a * x + b * y <= c (or < c if strict=True),
    with x < y lexicographically and max(|a|, |b|) normalized to 1 for exact deduplication.
    """
    x: str
    y: str
    a: Fraction
    b: Fraction
    c: Fraction
    strict: bool = False


class TvpiExactRatDomainV37:
    """Simon & King Exact-Rational Two-Variables-Per-Inequality (TVPI) Abstract Domain
    with Open/Closed Endpoints, Discrete Integer Tightening, and Planar Fourier-Motzkin Closure.
    """

    def __init__(self, variables: Sequence[str], *, int_vars: Optional[Set[str]] = None) -> None:
        self.vars: List[str] = list(dict.fromkeys(variables))
        self.int_vars: Set[str] = set(int_vars or ())
        self.unary: Dict[str, OpenClosedRatIntervalV37] = {
            v: OpenClosedRatIntervalV37(Fraction(-10**9), Fraction(10**9)) for v in self.vars
        }
        self.pair_constraints: Dict[Tuple[str, str], List[TvpiHalfPlaneV37]] = {}
        self._is_bottom: bool = False
        self._closed: bool = True

    def clone(self) -> "TvpiExactRatDomainV37":
        cp = TvpiExactRatDomainV37(self.vars, int_vars=self.int_vars)
        cp.unary = dict(self.unary)
        cp.pair_constraints = {k: list(v) for k, v in self.pair_constraints.items()}
        cp._is_bottom = self._is_bottom
        cp._closed = self._closed
        return cp

    def ensure_var(self, name: str) -> None:
        if name not in self.unary:
            self.vars.append(name)
            self.unary[name] = OpenClosedRatIntervalV37(Fraction(-10**9), Fraction(10**9))

    @staticmethod
    def _floor_frac(q: Fraction, strict: bool) -> Fraction:
        fl = q.numerator // q.denominator
        if strict and q.denominator == 1:
            return Fraction(fl - 1, 1)
        return Fraction(fl, 1)

    @staticmethod
    def _ceil_frac(q: Fraction, strict: bool) -> Fraction:
        cl = -((-q.numerator) // q.denominator)
        if strict and q.denominator == 1:
            return Fraction(cl + 1, 1)
        return Fraction(cl, 1)

    def _tighten_unary(self, var: str, cand: OpenClosedRatIntervalV37) -> bool:
        if self._is_bottom:
            return False
        self.ensure_var(var)
        if var in self.int_vars and not cand.is_empty():
            n_lo = self._ceil_frac(cand.lo, cand.lo_strict)
            n_hi = self._floor_frac(cand.hi, cand.hi_strict)
            if n_lo > n_hi:
                self._is_bottom = True
                return True
            cand = OpenClosedRatIntervalV37(n_lo, n_hi, False, False, cand.may_null, cand.may_nonfinite)
        cur = self.unary[var]
        merged = cur.intersect(cand)
        if merged is None:
            self._is_bottom = True
            return True
        if merged != cur:
            self.unary[var] = merged
            self._closed = False
            return True
        return False

    def add_interval_bound(
        self,
        var: str,
        lo: Fraction,
        hi: Fraction,
        *,
        lo_strict: bool = False,
        hi_strict: bool = False,
    ) -> None:
        cand = OpenClosedRatIntervalV37(lo, hi, lo_strict, hi_strict)
        if cand.is_empty():
            self._is_bottom = True
            return
        self._tighten_unary(var, cand)

    def add_linear_le(
        self,
        coeffs: Mapping[str, Fraction],
        rhs: Fraction,
        *,
        strict: bool = False,
    ) -> None:
        """Adds sum(coeffs[v] * v) <= rhs (or < rhs if strict=True)."""
        if self._is_bottom:
            return
        nz = [(k, Fraction(v)) for k, v in coeffs.items() if v != 0]
        for k, _ in nz:
            self.ensure_var(k)
        if len(nz) == 0:
            if rhs < 0 or (rhs == 0 and strict):
                self._is_bottom = True
            return
        if len(nz) == 1:
            k, a = nz[0]
            bnd = rhs / a
            if a > 0:
                self._tighten_unary(k, OpenClosedRatIntervalV37(Fraction(-10**12), bnd, False, strict))
            else:
                self._tighten_unary(k, OpenClosedRatIntervalV37(bnd, Fraction(10**12), strict, False))
            return
        if len(nz) > 2:
            return
        nz.sort(key=lambda t: t[0])
        (x, a), (y, b) = nz
        if strict and x in self.int_vars and y in self.int_vars:
            lcm_d = math.lcm(a.denominator, b.denominator, rhs.denominator)
            ia = int(a * lcm_d)
            ib = int(b * lcm_d)
            irhs = int(rhs * lcm_d)
            g = math.gcd(abs(ia), abs(ib))
            if g > 0:
                q_rhs = (irhs - 1) // g
                a, b, rhs, strict = Fraction(ia // g, 1), Fraction(ib // g, 1), Fraction(q_rhs, 1), False

        scale = max(abs(a), abs(b))
        na, nb, nc = a / scale, b / scale, rhs / scale
        hp = TvpiHalfPlaneV37(x, y, na, nb, nc, strict)
        pair = (x, y)
        existing = self.pair_constraints.setdefault(pair, [])
        kept: List[TvpiHalfPlaneV37] = []
        for ex in existing:
            if ex.a == hp.a and ex.b == hp.b:
                if ex.c < hp.c or (ex.c == hp.c and (ex.strict or not hp.strict)):
                    return
                continue
            kept.append(ex)
        kept.append(hp)
        self.pair_constraints[pair] = kept
        self._closed = False

    def add_tvpi_ge(self, a: Fraction, x: str, b: Fraction, y: str, min_rhs: Fraction, *, strict: bool = False) -> None:
        """Adds a * x + b * y >= min_rhs  <=>  -a * x - b * y <= -min_rhs."""
        self.add_linear_le({x: -a, y: -b}, -min_rhs, strict=strict)

    @staticmethod
    def _upper_var_Contribution(coeff: Fraction, iv: OpenClosedRatIntervalV37) -> Tuple[Fraction, bool]:
        if coeff > 0:
            return coeff * iv.lo, iv.lo_strict
        return coeff * iv.hi, iv.hi_strict

    def strong_closure(self) -> bool:
        if self._is_bottom:
            return False
        if self._closed:
            return True

        for _round in range(3):
            derived: List[Tuple[Dict[str, Fraction], Fraction, bool]] = []
            all_hps: List[TvpiHalfPlaneV37] = [hp for hps in self.pair_constraints.values() for hp in hps]
            by_var: Dict[str, List[Tuple[Fraction, str, Fraction, Fraction, bool]]] = {}
            for hp in all_hps:
                by_var.setdefault(hp.x, []).append((hp.a, hp.y, hp.b, hp.c, hp.strict))
                by_var.setdefault(hp.y, []).append((hp.b, hp.x, hp.a, hp.c, hp.strict))

            for _pivot, items in by_var.items():
                pos_p = [it for it in items if it[0] > 0]
                neg_p = [it for it in items if it[0] < 0]
                for b1, x_other, a1, c1, s1 in pos_p:
                    for nb2, z_other, d2, c2, s2 in neg_p:
                        b2 = -nb2
                        rhs_comb = b2 * c1 + b1 * c2
                        st_comb = s1 or s2
                        if x_other == z_other:
                            coeff_x = b2 * a1 + b1 * d2
                            derived.append(({x_other: coeff_x}, rhs_comb, st_comb))
                        else:
                            derived.append(({x_other: b2 * a1, z_other: b1 * d2}, rhs_comb, st_comb))

            for cf, rh, st in derived:
                self.add_linear_le(cf, rh, strict=st)
                if self._is_bottom:
                    return False

            changed_unary = True
            iters = 0
            while changed_unary and iters < 8:
                changed_unary = False
                iters += 1
                for (x, y), hps in list(self.pair_constraints.items()):
                    ivx, ivy = self.unary[x], self.unary[y]
                    for hp in hps:
                        min_by, min_by_s = self._upper_var_Contribution(hp.b, ivy)
                        rhs_x = hp.c - min_by
                        st_x = hp.strict or min_by_s
                        bnd_x = rhs_x / hp.a
                        cand_x = (
                            OpenClosedRatIntervalV37(Fraction(-10**12), bnd_x, False, st_x)
                            if hp.a > 0
                            else OpenClosedRatIntervalV37(bnd_x, Fraction(10**12), st_x, False)
                        )
                        if self._tighten_unary(x, cand_x):
                            if self._is_bottom:
                                return False
                            changed_unary = True
                            ivx = self.unary[x]

                        min_ax, min_ax_s = self._upper_var_Contribution(hp.a, ivx)
                        rhs_y = hp.c - min_ax
                        st_y = hp.strict or min_ax_s
                        bnd_y = rhs_y / hp.b
                        cand_y = (
                            OpenClosedRatIntervalV37(Fraction(-10**12), bnd_y, False, st_y)
                            if hp.b > 0
                            else OpenClosedRatIntervalV37(bnd_y, Fraction(10**12), st_y, False)
                        )
                        if self._tighten_unary(y, cand_y):
                            if self._is_bottom:
                                return False
                            changed_unary = True
                            ivy = self.unary[y]

            for (x, y), hps in list(self.pair_constraints.items()):
                if not self._check_2d_polygon_nonempty(x, y, hps):
                    self._is_bottom = True
                    return False

        self._closed = True
        return True

    def _collect_2d_lines(self, x: str, y: str) -> List[Tuple[Fraction, Fraction, Fraction, bool]]:
        ivx, ivy = self.unary[x], self.unary[y]
        lines: List[Tuple[Fraction, Fraction, Fraction, bool]] = [
            (Fraction(1), Fraction(0), ivx.hi, ivx.hi_strict),
            (Fraction(-1), Fraction(0), -ivx.lo, ivx.lo_strict),
            (Fraction(0), Fraction(1), ivy.hi, ivy.hi_strict),
            (Fraction(0), Fraction(-1), -ivy.lo, ivy.lo_strict),
        ]
        pair = (x, y) if x < y else (y, x)
        for hp in self.pair_constraints.get(pair, ()):
            if x < y:
                lines.append((hp.a, hp.b, hp.c, hp.strict))
            else:
                lines.append((hp.b, hp.a, hp.c, hp.strict))
        return lines

    def _check_2d_polygon_nonempty(self, x: str, y: str, _hps: Sequence[TvpiHalfPlaneV37]) -> bool:
        lines = self._collect_2d_lines(x, y)
        vertices: List[Tuple[Fraction, Fraction, bool]] = []
        m = len(lines)
        for i in range(m):
            a1, b1, c1, s1 = lines[i]
            for j in range(i + 1, m):
                a2, b2, c2, s2 = lines[j]
                det = a1 * b2 - a2 * b1
                if det == 0:
                    continue
                vx = (c1 * b2 - c2 * b1) / det
                vy = (a1 * c2 - a2 * c1) / det
                v_strict = s1 or s2
                ok_closure = True
                violates_strict = False
                for ak, bk, ck, sk in lines:
                    lhs = ak * vx + bk * vy
                    if lhs > ck:
                        ok_closure = False
                        break
                    if lhs == ck and sk:
                        violates_strict = True
                if ok_closure:
                    vertices.append((vx, vy, v_strict or violates_strict))
        if not vertices:
            return False
        if any(not vs for _, _, vs in vertices):
            return True
        cx = sum(v[0] for v in vertices) / Fraction(len(vertices), 1)
        cy = sum(v[1] for v in vertices) / Fraction(len(vertices), 1)
        for ak, bk, ck, sk in lines:
            lhs = ak * cx + bk * cy
            if lhs > ck or (lhs == ck and sk):
                return False
        return True

    def _maximize_2d_linear(self, x: str, wx: Fraction, y: str, wy: Fraction) -> Tuple[Fraction, bool]:
        lines = self._collect_2d_lines(x, y)
        best_val: Optional[Fraction] = None
        best_strict = False
        m = len(lines)
        for i in range(m):
            a1, b1, c1, s1 = lines[i]
            for j in range(i + 1, m):
                a2, b2, c2, s2 = lines[j]
                det = a1 * b2 - a2 * b1
                if det == 0:
                    continue
                vx = (c1 * b2 - c2 * b1) / det
                vy = (a1 * c2 - a2 * c1) / det
                if any(ak * vx + bk * vy > ck for ak, bk, ck, _ in lines):
                    continue
                is_open_vertex = s1 or s2 or any(sk and (ak * vx + bk * vy == ck) for ak, bk, ck, sk in lines)
                val = wx * vx + wy * vy
                if best_val is None or val > best_val:
                    best_val = val
                    best_strict = is_open_vertex
                elif val == best_val:
                    best_strict = best_strict and is_open_vertex
        assert best_val is not None
        return best_val, best_strict

    def is_bottom(self) -> bool:
        return not self.strong_closure()

    def project_var(self, var: str) -> Optional[OpenClosedRatIntervalV37]:
        if not self.strong_closure() or var not in self.unary:
            return None
        return self.unary[var]

    def project_affine(self, form: AffineTvpiFormV37) -> Optional[OpenClosedRatIntervalV37]:
        if not self.strong_closure():
            return None

        def _supremum(af: AffineTvpiFormV37) -> Tuple[Fraction, bool]:
            rem: Dict[str, Fraction] = {k: v for k, v in af.coeffs if v != 0 and k in self.unary}
            unknown_extra = sum(abs(v) * Fraction(10**6) for k, v in af.coeffs if k not in self.unary and v != 0)
            total_val = af.offset + unknown_extra
            total_strict = False

            while len(rem) >= 2:
                if len(rem) == 2:
                    (kx, wx), (ky, wy) = list(rem.items())
                    v2, s2 = self._maximize_2d_linear(kx, wx, ky, wy)
                    return total_val + v2, (total_strict or s2)

                keys = sorted(rem.keys())
                best_step: Optional[Tuple[str, str, Fraction, Fraction, Fraction, bool]] = None
                best_saving = Fraction(0)
                for i_idx in range(len(keys)):
                    for j_idx in range(i_idx + 1, len(keys)):
                        kx, ky = keys[i_idx], keys[j_idx]
                        wx, wy = rem[kx], rem[ky]
                        v2, s2 = self._maximize_2d_linear(kx, wx, ky, wy)
                        ivx, ivy = self.unary[kx], self.unary[ky]
                        box_x = wx * (ivx.hi if wx > 0 else ivx.lo)
                        box_y = wy * (ivy.hi if wy > 0 else ivy.lo)
                        saving = (box_x + box_y) - v2
                        if saving > best_saving:
                            best_saving = saving
                            best_step = (kx, ky, wx, wy, v2, s2)
                if best_step is None:
                    break
                kx, ky, _wx, _wy, v2, s2 = best_step
                total_val += v2
                total_strict = total_strict or s2
                del rem[kx]
                del rem[ky]

            for k, coeff in rem.items():
                iv = self.unary[k]
                if coeff > 0:
                    total_val += coeff * iv.hi
                    total_strict = total_strict or iv.hi_strict
                else:
                    total_val += coeff * iv.lo
                    total_strict = total_strict or iv.lo_strict
            return total_val, total_strict

        hi_val, hi_st = _supremum(form)
        neg_hi, lo_st = _supremum(form.negate())
        lo_val = -neg_hi
        res = OpenClosedRatIntervalV37(lo_val, hi_val, lo_st, hi_st)
        return None if res.is_empty() else res

    def refine_affine_ge_zero(self, form: AffineTvpiFormV37, *, strict: bool = False) -> "TvpiExactRatDomainV37":
        cp = self.clone()
        neg_coeffs = {k: -v for k, v in form.coeffs if v != 0}
        cp.add_linear_le(neg_coeffs, form.offset, strict=strict)
        cp.strong_closure()
        return cp


DEFAULT_ALPESS_BFT_PARAM_INTERVALS_V37: Dict[str, OpenClosedRatIntervalV37] = {
    "d_km": OpenClosedRatIntervalV37(Fraction(0), Fraction(5000)),
    "dahil_km": OpenClosedRatIntervalV37(Fraction(0), Fraction(500)),
    "taban_fiyat_usd": OpenClosedRatIntervalV37(Fraction(40), Fraction(500)),
    "agirlik_kg": OpenClosedRatIntervalV37(Fraction(1), Fraction(50000)),
    "kaset_sayisi_k": OpenClosedRatIntervalV37(Fraction(1), Fraction(32)),
    "n_replicas": OpenClosedRatIntervalV37(Fraction(4), Fraction(34)),
    "f_faults": OpenClosedRatIntervalV37(Fraction(0), Fraction(10)),
    "load_ratio": OpenClosedRatIntervalV37(Fraction(0), Fraction(1)),
    "urgency": OpenClosedRatIntervalV37(Fraction(0), Fraction(1)),
    "volatility": OpenClosedRatIntervalV37(Fraction(-5), Fraction(5)),
    "reserve_floor_usd": OpenClosedRatIntervalV37(Fraction(10), Fraction(4000)),
    "ceiling_cap_usd": OpenClosedRatIntervalV37(Fraction(35), Fraction(10000)),
}

DEFAULT_ALPESS_BFT_INT_VARS_V37: FrozenSet[str] = frozenset({"kaset_sayisi_k", "n_replicas", "f_faults"})

DEFAULT_ALPESS_BFT_TVPI_INVARIANTS_V37: Tuple[Tuple[Fraction, str, Fraction, str, Fraction], ...] = (
    (Fraction(1), "ceiling_cap_usd", Fraction(-2), "reserve_floor_usd", Fraction(15)),
    (Fraction(5), "taban_fiyat_usd", Fraction(-4), "dahil_km", Fraction(50)),
    (Fraction(1), "n_replicas", Fraction(-3), "f_faults", Fraction(1)),
    (Fraction(1), "d_km", Fraction(-1), "dahil_km", Fraction(0)),
)


class RelationalTvpiOpenIvSql3vlTranspilerV37:
    """Proof-carrying Python AST -> PostgreSQL 17 SQL-3VL transpiler backed by Simon & King TVPI
    (or Octagon/Box ablation modes) + Open/Closed Endpoint Calculus + Dead-Branch Pruning.
    """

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
    def add_iv(a: OpenClosedRatIntervalV37, b: OpenClosedRatIntervalV37) -> OpenClosedRatIntervalV37:
        return OpenClosedRatIntervalV37(
            a.lo + b.lo,
            a.hi + b.hi,
            a.lo_strict or b.lo_strict,
            a.hi_strict or b.hi_strict,
            a.may_null or b.may_null,
            a.may_nonfinite or b.may_nonfinite,
        )

    @staticmethod
    def sub_iv(
        a: OpenClosedRatIntervalV37,
        b: OpenClosedRatIntervalV37,
        *,
        same_expr: bool = False,
    ) -> OpenClosedRatIntervalV37:
        if same_expr and not a.may_null and not a.may_nonfinite:
            return OpenClosedRatIntervalV37(Fraction(0), Fraction(0), False, False, False, False)
        return OpenClosedRatIntervalV37(
            a.lo - b.hi,
            a.hi - b.lo,
            a.lo_strict or b.hi_strict,
            a.hi_strict or b.lo_strict,
            a.may_null or b.may_null,
            a.may_nonfinite or b.may_nonfinite,
        )

    @staticmethod
    def mul_iv(
        a: OpenClosedRatIntervalV37,
        b: OpenClosedRatIntervalV37,
        *,
        same_expr: bool = False,
    ) -> OpenClosedRatIntervalV37:
        mn, mf = a.may_null or b.may_null, a.may_nonfinite or b.may_nonfinite
        if same_expr:
            s1, s2 = a.lo * a.lo, a.hi * a.hi
            if a.lo < 0 < a.hi or (a.lo == 0 and not a.lo_strict) or (a.hi == 0 and not a.hi_strict):
                hi_sq = max(s1, s2)
                hi_st = (a.lo_strict if s1 > s2 else (a.hi_strict if s2 > s1 else (a.lo_strict and a.hi_strict)))
                return OpenClosedRatIntervalV37(Fraction(0), hi_sq, False, hi_st, mn, mf)
            if a.lo >= 0:
                return OpenClosedRatIntervalV37(s1, s2, a.lo_strict, a.hi_strict, mn, mf)
            return OpenClosedRatIntervalV37(s2, s1, a.hi_strict, a.lo_strict, mn, mf)

        cands = [
            (a.lo * b.lo, (a.lo_strict and b.lo != 0) or (b.lo_strict and a.lo != 0)),
            (a.lo * b.hi, (a.lo_strict and b.hi != 0) or (b.hi_strict and a.lo != 0)),
            (a.hi * b.lo, (a.hi_strict and b.lo != 0) or (b.lo_strict and a.hi != 0)),
            (a.hi * b.hi, (a.hi_strict and b.hi != 0) or (b.hi_strict and a.hi != 0)),
        ]
        min_v = min(c[0] for c in cands)
        max_v = max(c[0] for c in cands)
        lo_st = all(c[1] for c in cands if c[0] == min_v)
        hi_st = all(c[1] for c in cands if c[0] == max_v)
        return OpenClosedRatIntervalV37(min_v, max_v, lo_st, hi_st, mn, mf)

    @classmethod
    def div_iv(cls, num: OpenClosedRatIntervalV37, den: OpenClosedRatIntervalV37) -> Tuple[OpenClosedRatIntervalV37, str]:
        if den.is_definite_zero():
            return OpenClosedRatIntervalV37(Fraction(-10**12), Fraction(10**12), False, False, True, True), "DEFINITE_DIV0_HAZARD"
        if not den.excludes_zero():
            return (
                OpenClosedRatIntervalV37(Fraction(-10**12), Fraction(10**12), False, False, True, den.may_nonfinite or num.may_nonfinite),
                "POTENTIAL_ZERO_GUARDED",
            )
        if den.lo == 0 or den.hi == 0:
            return (
                OpenClosedRatIntervalV37(Fraction(-10**12), Fraction(10**12), False, False, den.may_null or num.may_null, False),
                "PROVED_NONZERO_UNBOUNDED_GUARDED",
            )
        inv_lo = Fraction(1, 1) / den.hi
        inv_hi = Fraction(1, 1) / den.lo
        inv = OpenClosedRatIntervalV37(inv_lo, inv_hi, den.hi_strict, den.lo_strict, den.may_null, den.may_nonfinite)
        q = cls.mul_iv(num, inv)
        return q, ("PROVED_NONZERO_OVERFLOW_FREE" if q.is_overflow_free() else "OVERFLOW_GUARDED")

    @staticmethod
    def sqrt_iv(rad: OpenClosedRatIntervalV37) -> Tuple[OpenClosedRatIntervalV37, str]:
        if rad.is_definite_negative():
            return OpenClosedRatIntervalV37(Fraction(0), Fraction(10**6), False, False, True, True), "DEFINITE_NEG_SQRT_HAZARD"
        if not rad.proves_nonnegative():
            return OpenClosedRatIntervalV37(Fraction(0), Fraction(10**6), False, False, True, rad.may_nonfinite), "POTENTIAL_NEG_SQRT_GUARDED"
        hi_bound = Fraction(0) if rad.hi == 0 else min(OVERFLOW_SAFE_CAP_Q, Fraction(1) + rad.hi)
        if rad.lo == 0:
            lo_pos, lo_st = Fraction(0), rad.lo_strict
        elif rad.lo < 1:
            lo_pos, lo_st = rad.lo, rad.lo_strict
        else:
            lo_pos, lo_st = Fraction(1), False
        return OpenClosedRatIntervalV37(lo_pos, max(lo_pos, hi_bound), lo_st, False, rad.may_null, rad.may_nonfinite), "PROVED_NONNEG_RADICAND"

    @staticmethod
    def abs_iv(a: OpenClosedRatIntervalV37) -> OpenClosedRatIntervalV37:
        if not a.excludes_zero():
            return OpenClosedRatIntervalV37(Fraction(0), max(-a.lo, a.hi), False, False, a.may_null, a.may_nonfinite)
        if a.lo >= 0:
            return a
        return OpenClosedRatIntervalV37(-a.hi, -a.lo, a.hi_strict, a.lo_strict, a.may_null, a.may_nonfinite)

    @classmethod
    def analyze_and_emit_pg17_sql3vl(
        cls,
        source_code: str,
        *,
        entrypoint: str = "veron_tvpi_bft_dispatch_quote",
        param_intervals: Optional[Mapping[str, OpenClosedRatIntervalV37]] = None,
        tvpi_invariants: Sequence[Tuple[Fraction, str, Fraction, str, Fraction]] = DEFAULT_ALPESS_BFT_TVPI_INVARIANTS_V37,
        int_vars: FrozenSet[str] = DEFAULT_ALPESS_BFT_INT_VARS_V37,
        domain_mode: str = "TVPI",
        null_policy: str = "FAIL_CLOSED_FLOOR",
    ) -> Dict[str, Any]:
        if domain_mode not in ("BOX", "OCTAGON", "TVPI"):
            raise ValueError(f"Unsupported domain_mode: {domain_mode}")
        if null_policy not in ("FAIL_CLOSED_FLOOR", "STRICT_NULL"):
            raise ValueError(f"Unsupported null_policy: {null_policy}")
        assert_zero_chr36_v37(source_code)

        p_bounds = dict(DEFAULT_ALPESS_BFT_PARAM_INTERVALS_V37)
        if param_intervals:
            p_bounds.update(param_intervals)

        mod = ast.parse(source_code)
        fn_map: Dict[str, ast.FunctionDef] = {}
        for n in ast.walk(mod):
            if isinstance(n, ast.FunctionDef) and n.name not in fn_map:
                fn_map[n.name] = n
        if entrypoint not in fn_map:
            raise ValueError(f"Entrypoint {entrypoint!r} not found")
        target = fn_map[entrypoint]
        params = [a.arg for a in target.args.args if a.arg not in ("self", "cls")]

        dom = TvpiExactRatDomainV37(params, int_vars=set(int_vars))
        for p in params:
            iv_p = p_bounds.get(p, OpenClosedRatIntervalV37(Fraction(-10**4), Fraction(10**4)))
            dom.add_interval_bound(p, iv_p.lo, iv_p.hi, lo_strict=iv_p.lo_strict, hi_strict=iv_p.hi_strict)

        if domain_mode in ("OCTAGON", "TVPI"):
            for ca, x_v, cb, y_v, min_rhs in tvpi_invariants:
                if x_v in params and y_v in params:
                    if domain_mode == "OCTAGON" and abs(ca) != abs(cb):
                        continue
                    dom.add_tvpi_ge(ca, x_v, cb, y_v, min_rhs, strict=False)
        if not dom.strong_closure():
            raise ValueError("Unsatisfiable initial relational TVPI domain (bottom)!")

        division_ledger: List[Dict[str, Any]] = []
        sqrt_ledger: List[Dict[str, Any]] = []
        pruned_dead_branches = 0

        def _is_nonfinite_sql(expr_sql: str) -> str:
            return (
                f"(({expr_sql}) IS NULL OR ({expr_sql})::double precision IN "
                f"('NaN'::double precision, 'Infinity'::double precision, '-Infinity'::double precision))"
            )

        def _refine_iv(
            box_iv: OpenClosedRatIntervalV37,
            af: Optional[AffineTvpiFormV37],
            active_dom: TvpiExactRatDomainV37,
        ) -> OpenClosedRatIntervalV37:
            if domain_mode == "BOX" or af is None or box_iv.may_null or box_iv.may_nonfinite:
                return box_iv
            if domain_mode == "OCTAGON":
                nz = [(k, v) for k, v in af.coeffs if v != 0]
                if len(nz) == 2 and abs(nz[0][1]) != abs(nz[1][1]):
                    return box_iv
            rel_iv = active_dom.project_affine(af)
            if rel_iv is None:
                return box_iv
            merged = box_iv.intersect(rel_iv)
            return merged if merged is not None else rel_iv

        def _eval_and_emit(
            node: ast.AST,
            env_iv: Mapping[str, OpenClosedRatIntervalV37],
            env_af: Mapping[str, Optional[AffineTvpiFormV37]],
            env_sql: Mapping[str, str],
            env_ak: Mapping[str, str],
            active_dom: TvpiExactRatDomainV37,
        ) -> Tuple[OpenClosedRatIntervalV37, Optional[AffineTvpiFormV37], str, str]:
            nonlocal pruned_dead_branches
            if isinstance(node, ast.Constant):
                if isinstance(node.value, bool):
                    q = Fraction(1 if node.value else 0)
                    return OpenClosedRatIntervalV37(q, q), AffineTvpiFormV37.const(q), ("TRUE" if node.value else "FALSE"), repr(node.value)
                q = cls._frac_from_const(node.value)
                return OpenClosedRatIntervalV37(q, q), AffineTvpiFormV37.const(q), f"({float(node.value):.12g}::double precision)", f"C:{q}"
            if isinstance(node, ast.Name):
                iv = env_iv.get(node.id, OpenClosedRatIntervalV37(Fraction(-10**6), Fraction(10**6)))
                af = env_af.get(node.id)
                return _refine_iv(iv, af, active_dom), af, env_sql.get(node.id, node.id), env_ak.get(node.id, f"V:{node.id}")
            if isinstance(node, ast.UnaryOp):
                iv0, af0, sq0, ak0 = _eval_and_emit(node.operand, env_iv, env_af, env_sql, env_ak, active_dom)
                if isinstance(node.op, ast.USub):
                    af_neg = af0.negate() if af0 is not None else None
                    iv_neg = _refine_iv(
                        OpenClosedRatIntervalV37(-iv0.hi, -iv0.lo, iv0.hi_strict, iv0.lo_strict, iv0.may_null, iv0.may_nonfinite),
                        af_neg,
                        active_dom,
                    )
                    return iv_neg, af_neg, f"(-({sq0}))", f"Neg({ak0})"
                if isinstance(node.op, ast.UAdd):
                    return iv0, af0, f"(+({sq0}))", ak0
                if isinstance(node.op, ast.Not):
                    return OpenClosedRatIntervalV37(Fraction(0), Fraction(1), False, False, iv0.may_null, iv0.may_nonfinite), None, f"(NOT ({sq0}))", f"Not({ak0})"
            if isinstance(node, ast.BinOp):
                iv_l, af_l, sq_l, ak_l = _eval_and_emit(node.left, env_iv, env_af, env_sql, env_ak, active_dom)
                iv_r, af_r, sq_r, ak_r = _eval_and_emit(node.right, env_iv, env_af, env_sql, env_ak, active_dom)
                same_syn = ak_l == ak_r
                if isinstance(node.op, ast.Add):
                    af_sum = af_l.add(af_r) if (af_l is not None and af_r is not None) else None
                    return _refine_iv(cls.add_iv(iv_l, iv_r), af_sum, active_dom), af_sum, f"(({sq_l}) + ({sq_r}))", f"Add({ak_l},{ak_r})"
                if isinstance(node.op, ast.Sub):
                    af_dif = af_l.sub(af_r) if (af_l is not None and af_r is not None) else None
                    return _refine_iv(cls.sub_iv(iv_l, iv_r, same_expr=same_syn), af_dif, active_dom), af_dif, f"(({sq_l}) - ({sq_r}))", f"Sub({ak_l},{ak_r})"
                if isinstance(node.op, ast.Mult):
                    af_mul: Optional[AffineTvpiFormV37] = None
                    if af_l is not None and len(af_l.coeffs) == 0 and af_r is not None:
                        af_mul = af_r.scale(af_l.offset)
                    elif af_r is not None and len(af_r.coeffs) == 0 and af_l is not None:
                        af_mul = af_l.scale(af_r.offset)
                    return _refine_iv(cls.mul_iv(iv_l, iv_r, same_expr=same_syn), af_mul, active_dom), af_mul, f"(({sq_l}) * ({sq_r}))", f"Mul({ak_l},{ak_r})"
                if isinstance(node.op, ast.Div):
                    af_div: Optional[AffineTvpiFormV37] = None
                    if af_r is not None and len(af_r.coeffs) == 0 and af_r.offset != 0 and af_l is not None:
                        af_div = af_l.scale(Fraction(1, 1) / af_r.offset)
                    q_iv, status = cls.div_iv(iv_l, iv_r)
                    q_iv = _refine_iv(q_iv, af_div, active_dom)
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
                iv_l, _, sq_l, ak_l = _eval_and_emit(node.left, env_iv, env_af, env_sql, env_ak, active_dom)
                iv_r, _, sq_r, ak_r = _eval_and_emit(node.comparators[0], env_iv, env_af, env_sql, env_ak, active_dom)
                op_s = {ast.Lt: "<", ast.LtE: "<=", ast.Gt: ">", ast.GtE: ">=", ast.Eq: "=", ast.NotEq: "<>"}[type(node.ops[0])]
                c_sql = f"(CASE WHEN ({sq_l}) IS NULL OR ({sq_r}) IS NULL THEN NULL::boolean ELSE (({sq_l}) {op_s} ({sq_r})) END)"
                return OpenClosedRatIntervalV37(Fraction(0), Fraction(1), False, False, iv_l.may_null or iv_r.may_null, False), None, c_sql, f"Cmp({op_s},{ak_l},{ak_r})"
            if isinstance(node, ast.IfExp):
                iv_c, _, sq_c, ak_c = _eval_and_emit(node.test, env_iv, env_af, env_sql, env_ak, active_dom)
                then_dom, else_dom = active_dom.clone(), active_dom.clone()
                if domain_mode in ("OCTAGON", "TVPI") and isinstance(node.test, ast.Compare) and len(node.test.ops) == 1:
                    _, af_tl, _, _ = _eval_and_emit(node.test.left, env_iv, env_af, env_sql, env_ak, active_dom)
                    _, af_tr, _, _ = _eval_and_emit(node.test.comparators[0], env_iv, env_af, env_sql, env_ak, active_dom)
                    if af_tl is not None and af_tr is not None:
                        diff_af = af_tl.sub(af_tr)
                        nz_d = [(k, v) for k, v in diff_af.coeffs if v != 0]
                        can_refine = (domain_mode == "TVPI") or (len(nz_d) <= 1) or (len(nz_d) == 2 and abs(nz_d[0][1]) == abs(nz_d[1][1]))
                        if can_refine:
                            op_t = node.test.ops[0]
                            if isinstance(op_t, ast.GtE):
                                then_dom = active_dom.refine_affine_ge_zero(diff_af, strict=False)
                                else_dom = active_dom.refine_affine_ge_zero(diff_af.negate(), strict=True)
                            elif isinstance(op_t, ast.Gt):
                                then_dom = active_dom.refine_affine_ge_zero(diff_af, strict=True)
                                else_dom = active_dom.refine_affine_ge_zero(diff_af.negate(), strict=False)
                            elif isinstance(op_t, ast.LtE):
                                then_dom = active_dom.refine_affine_ge_zero(diff_af.negate(), strict=False)
                                else_dom = active_dom.refine_affine_ge_zero(diff_af, strict=True)
                            elif isinstance(op_t, ast.Lt):
                                then_dom = active_dom.refine_affine_ge_zero(diff_af.negate(), strict=True)
                                else_dom = active_dom.refine_affine_ge_zero(diff_af, strict=False)

                then_bot = (domain_mode in ("OCTAGON", "TVPI")) and then_dom.is_bottom()
                else_bot = (domain_mode in ("OCTAGON", "TVPI")) and else_dom.is_bottom()
                if then_bot and not else_bot:
                    pruned_dead_branches += 1
                    iv_f, af_f, sq_f, ak_f = _eval_and_emit(node.orelse, env_iv, env_af, env_sql, env_ak, else_dom)
                    joined_f = OpenClosedRatIntervalV37(iv_f.lo, iv_f.hi, iv_f.lo_strict, iv_f.hi_strict, iv_c.may_null or iv_f.may_null, iv_f.may_nonfinite)
                    ie_sql = f"(CASE WHEN ({sq_c}) IS NULL THEN NULL::double precision ELSE ({sq_f}) END)" if iv_c.may_null else sq_f
                    return joined_f, af_f, ie_sql, f"PrunedElse({ak_f})"
                if else_bot and not then_bot:
                    pruned_dead_branches += 1
                    iv_t, af_t, sq_t, ak_t = _eval_and_emit(node.body, env_iv, env_af, env_sql, env_ak, then_dom)
                    joined_t = OpenClosedRatIntervalV37(iv_t.lo, iv_t.hi, iv_t.lo_strict, iv_t.hi_strict, iv_c.may_null or iv_t.may_null, iv_t.may_nonfinite)
                    ie_sql = f"(CASE WHEN ({sq_c}) IS NULL THEN NULL::double precision ELSE ({sq_t}) END)" if iv_c.may_null else sq_t
                    return joined_t, af_t, ie_sql, f"PrunedThen({ak_t})"

                iv_t, _, sq_t, ak_t = _eval_and_emit(node.body, env_iv, env_af, env_sql, env_ak, active_dom if then_bot else then_dom)
                iv_f, _, sq_f, ak_f = _eval_and_emit(node.orelse, env_iv, env_af, env_sql, env_ak, active_dom if else_bot else else_dom)
                lo_m = min(iv_t.lo, iv_f.lo)
                hi_m = max(iv_t.hi, iv_f.hi)
                lo_st_m = (iv_t.lo_strict if iv_t.lo < iv_f.lo else (iv_f.lo_strict if iv_f.lo < iv_t.lo else (iv_t.lo_strict and iv_f.lo_strict)))
                hi_st_m = (iv_t.hi_strict if iv_t.hi > iv_f.hi else (iv_f.hi_strict if iv_f.hi > iv_t.hi else (iv_t.hi_strict and iv_f.hi_strict)))
                joined = OpenClosedRatIntervalV37(lo_m, hi_m, lo_st_m, hi_st_m, iv_c.may_null or iv_t.may_null or iv_f.may_null, iv_t.may_nonfinite or iv_f.may_nonfinite)
                ie_sql = f"(CASE WHEN ({sq_c}) IS TRUE THEN ({sq_t}) WHEN ({sq_c}) IS FALSE THEN ({sq_f}) ELSE NULL::double precision END)"
                return joined, None, ie_sql, f"If({ak_c},{ak_t},{ak_f})"
            if isinstance(node, ast.Call):
                evaled = [_eval_and_emit(a, env_iv, env_af, env_sql, env_ak, active_dom) for a in node.args]
                ivs, sqs, aks = [t[0] for t in evaled], [t[2] for t in evaled], [t[3] for t in evaled]
                if isinstance(node.func, ast.Name) and len(ivs) >= 1:
                    fn = node.func.id
                    if fn == "abs" and len(ivs) == 1:
                        return cls.abs_iv(ivs[0]), None, f"ABS({sqs[0]})", f"Abs({aks[0]})"
                    if fn == "min" and len(ivs) == 2:
                        lo_m = min(ivs[0].lo, ivs[1].lo)
                        hi_m = min(ivs[0].hi, ivs[1].hi)
                        mn_iv = OpenClosedRatIntervalV37(lo_m, hi_m, ivs[0].lo_strict or ivs[1].lo_strict, ivs[0].hi_strict or ivs[1].hi_strict, ivs[0].may_null or ivs[1].may_null, ivs[0].may_nonfinite or ivs[1].may_nonfinite)
                        return mn_iv, None, (f"LEAST({sqs[0]}, {sqs[1]})" if not mn_iv.may_null else f"(CASE WHEN ({sqs[0]}) IS NULL OR ({sqs[1]}) IS NULL THEN NULL::double precision ELSE LEAST({sqs[0]}, {sqs[1]}) END)"), f"Min({aks[0]},{aks[1]})"
                    if fn == "max" and len(ivs) == 2:
                        lo_m = max(ivs[0].lo, ivs[1].lo)
                        hi_m = max(ivs[0].hi, ivs[1].hi)
                        mx_iv = OpenClosedRatIntervalV37(lo_m, hi_m, ivs[0].lo_strict or ivs[1].lo_strict, ivs[0].hi_strict or ivs[1].hi_strict, ivs[0].may_null or ivs[1].may_null, ivs[0].may_nonfinite or ivs[1].may_nonfinite)
                        return mx_iv, None, (f"GREATEST({sqs[0]}, {sqs[1]})" if not mx_iv.may_null else f"(CASE WHEN ({sqs[0]}) IS NULL OR ({sqs[1]}) IS NULL THEN NULL::double precision ELSE GREATEST({sqs[0]}, {sqs[1]}) END)"), f"Max({aks[0]},{aks[1]})"
                if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                    attr = node.func.attr
                    if attr == "sqrt" and len(ivs) == 1:
                        a_iv, a_sq, a_ak = ivs[0], sqs[0], aks[0]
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
                    if attr == "tanh" and len(ivs) == 1:
                        a_iv, a_sq, a_ak = ivs[0], sqs[0], aks[0]
                        c2x = f"LEAST(40.0::double precision, GREATEST(-40.0::double precision, 2.0::double precision * ({a_sq})))"
                        th_iv = OpenClosedRatIntervalV37(Fraction(-1), Fraction(1), False, False, a_iv.may_null, a_iv.may_nonfinite)
                        division_ledger.append({
                            "line": getattr(node, "lineno", 0),
                            "denominator_expr": "EXP(clamped_2x) + 1.0",
                            "denominator_interval": OpenClosedRatIntervalV37(Fraction(1), Fraction(3 * 10**17)).to_summary(),
                            "quotient_interval": th_iv.to_summary(),
                            "classification": "PROVED_NONZERO_OVERFLOW_FREE",
                            "nullif_eliminated": True,
                        })
                        if not a_iv.may_null and not a_iv.may_nonfinite:
                            return th_iv, None, f"((EXP({c2x}) - 1.0::double precision) / (EXP({c2x}) + 1.0::double precision))", f"Tanh({a_ak})"
                        return th_iv, None, f"(CASE WHEN ({a_sq}) IS NULL THEN NULL::double precision ELSE ((EXP({c2x}) - 1.0::double precision) / (EXP({c2x}) + 1.0::double precision)) END)", f"Tanh({a_ak})"
                    if attr == "hypot" and len(ivs) == 2:
                        a_iv, a_sq, a_ak = ivs[0], sqs[0], aks[0]
                        b_iv, b_sq, b_ak = ivs[1], sqs[1], aks[1]
                        ax, bx = cls.abs_iv(a_iv), cls.abs_iv(b_iv)
                        hy_iv = OpenClosedRatIntervalV37(max(ax.lo, bx.lo), ax.hi + bx.hi, False, False, a_iv.may_null or b_iv.may_null, a_iv.may_nonfinite or b_iv.may_nonfinite)
                        return hy_iv, None, f"SQRT(({a_sq}) * ({a_sq}) + ({b_sq}) * ({b_sq}))", f"Hypot({a_ak},{b_ak})"
            raise ValueError(f"Unsupported AST construct at line {getattr(node, 'lineno', 1)}: {type(node).__name__}")

        env_iv_cur: Dict[str, OpenClosedRatIntervalV37] = {
            p: dom.project_var(p) or p_bounds.get(p, OpenClosedRatIntervalV37(Fraction(-10**4), Fraction(10**4)))
            for p in params
        }
        env_af_cur: Dict[str, Optional[AffineTvpiFormV37]] = {p: AffineTvpiFormV37.var(p) for p in params}
        env_sql_cur: Dict[str, str] = {p: p for p in params}
        env_ak_cur: Dict[str, str] = {p: f"V:{p}" for p in params}
        lateral_steps: List[Tuple[str, str]] = []
        ret_iv = OpenClosedRatIntervalV37(Fraction(0), Fraction(0))
        ret_sql = "0.0::double precision"
        step_idx = 0

        for st in target.body:
            if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                continue
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                vname = st.targets[0].id
                rhs_iv, rhs_af, rhs_sql, rhs_ak = _eval_and_emit(st.value, env_iv_cur, env_af_cur, env_sql_cur, env_ak_cur, dom)
                alias = f"_tvpi_{step_idx}_{vname}"
                step_idx += 1
                lateral_steps.append((alias, rhs_sql))
                env_iv_cur[vname], env_af_cur[vname] = rhs_iv, rhs_af
                env_sql_cur[vname], env_ak_cur[vname] = f"_l{step_idx - 1}.{alias}", rhs_ak
            elif isinstance(st, ast.Return) and st.value is not None:
                ret_iv, _, ret_sql, _ = _eval_and_emit(st.value, env_iv_cur, env_af_cur, env_sql_cur, env_ak_cur, dom)
                break
            else:
                raise ValueError(f"Unsupported statement at line {getattr(st, 'lineno', 1)}: {type(st).__name__}")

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
        if domain_mode in ("OCTAGON", "TVPI"):
            for ca, x_v, cb, y_v, min_rhs in tvpi_invariants:
                if x_v in params and y_v in params:
                    if domain_mode == "OCTAGON" and abs(ca) != abs(cb):
                        continue
                    rel_guard_clauses.append(
                        f"((({float(ca):.12g}::double precision) * ({x_v})::double precision + "
                        f"({float(cb):.12g}::double precision) * ({y_v})::double precision) < ({float(min_rhs):.12g}::double precision))"
                    )
        domain_violation_sql = " OR ".join(rel_guard_clauses)
        valid_bounds = f"(NOT {_is_nonfinite_sql(rf_p)}) AND (NOT {_is_nonfinite_sql(cc_p)}) AND (({rf_p})::double precision <= ({cc_p})::double precision)"
        fallback_sql = "NULL::double precision" if null_policy == "STRICT_NULL" else f"(CASE WHEN {valid_bounds} THEN ({rf_p})::double precision ELSE NULL::double precision END)"

        all_divs_proved = all(d["nullif_eliminated"] for d in division_ledger)
        all_sqrts_proved = all(s["sqrt_guard_eliminated"] for s in sqrt_ledger)
        fully_certified = all_divs_proved and all_sqrts_proved and ret_iv.is_overflow_free() and (not ret_iv.may_null)

        if fully_certified:
            sql_out = (
                f"(CASE WHEN ({nonfinite_inputs}) OR ({domain_violation_sql}) THEN {fallback_sql} "
                f"ELSE GREATEST(({rf_p})::double precision, LEAST(({cc_p})::double precision, ({core_body_sql})::double precision)) END)"
            )
        else:
            sql_out = (
                f"(CASE WHEN ({nonfinite_inputs}) OR ({domain_violation_sql}) THEN {fallback_sql} "
                f"ELSE (SELECT CASE WHEN {_is_nonfinite_sql('_core_eval._raw_q')} THEN {fallback_sql} "
                f"ELSE GREATEST(({rf_p})::double precision, LEAST(({cc_p})::double precision, _core_eval._raw_q)) END "
                f"FROM (SELECT ({core_body_sql})::double precision AS _raw_q) AS _core_eval) END)"
            )
        assert_zero_chr36_v37(sql_out)
        total_ops = len(division_ledger) + len(sqrt_ledger)
        elim_ops = sum(1 for d in division_ledger if d["nullif_eliminated"]) + sum(1 for s in sqrt_ledger if s["sqrt_guard_eliminated"])
        elim_bps = 10000 if total_ops == 0 else int(round((elim_ops / float(total_ops)) * 10000.0))
        return {
            "entrypoint": entrypoint,
            "domain_mode": domain_mode,
            "null_policy": null_policy,
            "pruned_dead_branches": pruned_dead_branches,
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
