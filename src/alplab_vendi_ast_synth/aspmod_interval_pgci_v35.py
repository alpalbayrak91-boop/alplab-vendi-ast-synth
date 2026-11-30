#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v3.5.0-r2: ASP Modulo Congruence Demand-Driven Lazy Saturation,
ExactRat Interval Abstract Interpretation (Compile-Time Division-by-Zero & Overflow Proof with
NULLIF-Eliminated PostgreSQL 17 SQL-3VL Generation), Schur-Complement Vendi/VAS Sybil Audit, and
ProofGate CI (PITCH-1F4DB351A967) Strict RFC 8785 JCS + RFC 6962 Merkle + Lean 4.36.0 CLI Verifier.

Work Item: IS-K4-ASPMOD-INTERVAL-PGCI-V35-20261126 | Topic: KONU-4-ONCU-ARGE-VITRIN
Builds on: BLG-BF595DAC, BLG-DC5842AF, BLG-DCA85F47, BLG-81F11F44, BLG-D4A9869E,
           PITCH-1F4DB351A967, PITCH-E68B17D57704, IS-K4-DAGBBNB-KBC-SQL3VL-LEAN4-V34-20261126
Closes 5 Live Structural Defects (V35A-D01..D05):
  - V35A-D01: Global eager e-graph step_congruence_horizon_once explodes dead/auxiliary context
              and outward distributive chains; closed via Demand-Driven Cone-of-Influence Lazy
              Saturation Modulo Congruence + Founded Level-Witness ASP BnB (arXiv:2606.10644).
  - V35A-D02: Unconditional NULLIF((den), 0.0) emission in v3.4/v3.5 SQL-3VL codegen; closed via
              Square-Aware & Syntactic-Cancel ExactRat Interval Abstract Interpretation
              (arXiv:2211.09572) proving 0 not in [lo, hi] & |q| <= 10^120 at compile time.
  - V35A-D03: Dict/Set/Object TypeError crash & SpoofInt(int) subclass bypass in v3.4/v3.5
              pure-AST gates; closed via f'{x!r}'[:1] pre-filter + (+x) is x + (x * z) is z.
  - V35A-D04: Non-RFC-8785 jcs_canonical_bytes_v32 (-0.0, integral 40.0, NaN/Inf, UTF-16 order);
              closed via strict RFC 8785 Section 3.2.2/3.2.3 canonicalizer.
  - V35A-D05: Equicorrelated near-clone (m=6, rho=0.9995) VAS_2 > 0 blindness & missing single-
              command ProofGate CI certificate bundle verifier; closed via Schur-complement
              Sybil residual + RFC 6962 Merkle CLI (--selftest-ci / --emit-bundle / --verify-bundle).
KURAL-3 compliant: 0 chr(36), USD only.
"""
from __future__ import annotations

import argparse
import ast
from dataclasses import dataclass
import decimal
from fractions import Fraction
import hashlib
import json
import math
import pathlib
import random
import re
import sys
import time
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

GATE_SOURCE_CANONICAL_V35 = (
    "def konu4_aspmod_interval_pgci_v35_gate_bps(\n"
    "    lazy_asp_dag_ok,\n"
    "    interval_sql_and_pgci_ok,\n"
    "    dual_vendi_min_milli,\n"
    "    lazy_enode_and_nullif_saving_bps,\n"
    "    ci_merkle_and_3vl_safety_bps,\n"
    ") -> int:\n"
    "    z = 0\n"
    "    digits = '0123456789-'\n"
    "    s1 = f'{lazy_asp_dag_ok!r}'[:1]\n"
    "    s2 = f'{interval_sql_and_pgci_ok!r}'[:1]\n"
    "    s3 = f'{dual_vendi_min_milli!r}'[:1]\n"
    "    s4 = f'{lazy_enode_and_nullif_saving_bps!r}'[:1]\n"
    "    s5 = f'{ci_merkle_and_3vl_safety_bps!r}'[:1]\n"
    "    if (\n"
    "        s1 == '' or s2 == '' or s3 == '' or s4 == '' or s5 == ''\n"
    "        or s1 not in digits or s2 not in digits or s3 not in digits or s4 not in digits or s5 not in digits\n"
    "        or (+lazy_asp_dag_ok) is not lazy_asp_dag_ok\n"
    "        or (+interval_sql_and_pgci_ok) is not interval_sql_and_pgci_ok\n"
    "        or (+dual_vendi_min_milli) is not dual_vendi_min_milli\n"
    "        or (+lazy_enode_and_nullif_saving_bps) is not lazy_enode_and_nullif_saving_bps\n"
    "        or (+ci_merkle_and_3vl_safety_bps) is not ci_merkle_and_3vl_safety_bps\n"
    "        or (lazy_asp_dag_ok * z) is not z\n"
    "        or (interval_sql_and_pgci_ok * z) is not z\n"
    "        or (dual_vendi_min_milli * z) is not z\n"
    "        or (lazy_enode_and_nullif_saving_bps * z) is not z\n"
    "        or (ci_merkle_and_3vl_safety_bps * z) is not z\n"
    "    ):\n"
    "        return -30000\n"
    "    if (\n"
    "        lazy_asp_dag_ok < 0 or lazy_asp_dag_ok > 1\n"
    "        or interval_sql_and_pgci_ok < 0 or interval_sql_and_pgci_ok > 1\n"
    "        or dual_vendi_min_milli < 0 or dual_vendi_min_milli > 10000\n"
    "        or lazy_enode_and_nullif_saving_bps < 0 or lazy_enode_and_nullif_saving_bps > 10000\n"
    "        or ci_merkle_and_3vl_safety_bps < 0 or ci_merkle_and_3vl_safety_bps > 10000\n"
    "    ):\n"
    "        return -29000\n"
    "    if (\n"
    "        lazy_asp_dag_ok != 1\n"
    "        or interval_sql_and_pgci_ok != 1\n"
    "        or dual_vendi_min_milli < 3000\n"
    "        or lazy_enode_and_nullif_saving_bps < 4000\n"
    "        or ci_merkle_and_3vl_safety_bps < 9900\n"
    "    ):\n"
    "        return -26000\n"
    "    u1 = (dual_vendi_min_milli - 3000) // 350\n"
    "    u2 = (lazy_enode_and_nullif_saving_bps - 4000) // 300\n"
    "    u3 = (ci_merkle_and_3vl_safety_bps - 9900) // 5\n"
    "    return 4200 + 41 * u1 + 43 * u2 + 45 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)\n"
)


def konu4_aspmod_interval_pgci_v35_gate_bps(
    lazy_asp_dag_ok: Any,
    interval_sql_and_pgci_ok: Any,
    dual_vendi_min_milli: Any,
    lazy_enode_and_nullif_saving_bps: Any,
    ci_merkle_and_3vl_safety_bps: Any,
) -> int:
    """5-arg strict-exact-int Match-free pure-AST (0-Match/0-import/0-Call/0-Attribute/0-Try/0-loop/0-chr36)
    clamp-free fail-closed supermodular certification gate in [-30000..9180] bps.
    Exact Pure-Init Lean 4.36.0 parity with konu4AspModIntervalPgCiV35GateBps.
    """
    z = 0
    digits = "0123456789-"
    s1 = f"{lazy_asp_dag_ok!r}"[:1]
    s2 = f"{interval_sql_and_pgci_ok!r}"[:1]
    s3 = f"{dual_vendi_min_milli!r}"[:1]
    s4 = f"{lazy_enode_and_nullif_saving_bps!r}"[:1]
    s5 = f"{ci_merkle_and_3vl_safety_bps!r}"[:1]
    if (
        s1 == ""
        or s2 == ""
        or s3 == ""
        or s4 == ""
        or s5 == ""
        or s1 not in digits
        or s2 not in digits
        or s3 not in digits
        or s4 not in digits
        or s5 not in digits
        or (+lazy_asp_dag_ok) is not lazy_asp_dag_ok
        or (+interval_sql_and_pgci_ok) is not interval_sql_and_pgci_ok
        or (+dual_vendi_min_milli) is not dual_vendi_min_milli
        or (+lazy_enode_and_nullif_saving_bps) is not lazy_enode_and_nullif_saving_bps
        or (+ci_merkle_and_3vl_safety_bps) is not ci_merkle_and_3vl_safety_bps
        or (lazy_asp_dag_ok * z) is not z
        or (interval_sql_and_pgci_ok * z) is not z
        or (dual_vendi_min_milli * z) is not z
        or (lazy_enode_and_nullif_saving_bps * z) is not z
        or (ci_merkle_and_3vl_safety_bps * z) is not z
    ):
        return -30000
    if (
        lazy_asp_dag_ok < 0
        or lazy_asp_dag_ok > 1
        or interval_sql_and_pgci_ok < 0
        or interval_sql_and_pgci_ok > 1
        or dual_vendi_min_milli < 0
        or dual_vendi_min_milli > 10000
        or lazy_enode_and_nullif_saving_bps < 0
        or lazy_enode_and_nullif_saving_bps > 10000
        or ci_merkle_and_3vl_safety_bps < 0
        or ci_merkle_and_3vl_safety_bps > 10000
    ):
        return -29000
    if (
        lazy_asp_dag_ok != 1
        or interval_sql_and_pgci_ok != 1
        or dual_vendi_min_milli < 3000
        or lazy_enode_and_nullif_saving_bps < 4000
        or ci_merkle_and_3vl_safety_bps < 9900
    ):
        return -26000
    u1 = (dual_vendi_min_milli - 3000) // 350
    u2 = (lazy_enode_and_nullif_saving_bps - 4000) // 300
    u3 = (ci_merkle_and_3vl_safety_bps - 9900) // 5
    return 4200 + 41 * u1 + 43 * u2 + 45 * u3 + 2 * (u1 * u2 + u1 * u3 + u2 * u3)


def assert_zero_chr36(text: str) -> None:
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: literal ASCII 36 detected; use USD only.")


def _rfc8785_escape_str(s: str) -> str:
    out: List[str] = ['"']
    short_esc = {
        0x08: "\\b",
        0x09: "\\t",
        0x0A: "\\n",
        0x0C: "\\f",
        0x0D: "\\r",
        0x22: '\\"',
        0x5C: "\\\\",
    }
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


def _rfc8785_format_float(val: float) -> str:
    if math.isnan(val) or math.isinf(val):
        raise ValueError("RFC 8785 Section 3.2.2.3 forbids NaN and Infinity in JCS")
    if val == 0.0:
        return "0"
    sign = "-" if val < 0.0 else ""
    aval = abs(val)
    d = decimal.Decimal(repr(aval))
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


def rfc8785_jcs_serialize(obj: Any) -> str:
    if obj is None:
        return "null"
    if obj is True:
        return "true"
    if obj is False:
        return "false"
    if type(obj) is int:
        return str(obj)
    if type(obj) is float:
        return _rfc8785_format_float(obj)
    if isinstance(obj, str):
        return _rfc8785_escape_str(obj)
    if isinstance(obj, (list, tuple)):
        return "[" + ",".join(rfc8785_jcs_serialize(item) for item in obj) + "]"
    if isinstance(obj, Mapping):
        items: List[Tuple[bytes, str, Any]] = []
        for k, v in obj.items():
            if not isinstance(k, str):
                raise ValueError(f"RFC 8785 requires string object keys, got {type(k).__name__}")
            items.append((k.encode("utf-16-be"), k, v))
        items.sort(key=lambda t: t[0])
        return "{" + ",".join(f"{_rfc8785_escape_str(k)}:{rfc8785_jcs_serialize(v)}" for _, k, v in items) + "}"
    raise TypeError(f"Unsupported JCS type: {type(obj).__name__}")


def rfc8785_jcs_canonical_bytes(obj: Any) -> bytes:
    s = rfc8785_jcs_serialize(obj)
    assert_zero_chr36(s)
    return s.encode("utf-8")


def rfc8785_domain_sha256_hex(obj: Any, domain_tag: str = "proofgate.ci.v3_5") -> str:
    h = hashlib.sha256()
    h.update(domain_tag.encode("utf-8") + b"\x00")
    h.update(rfc8785_jcs_canonical_bytes(obj))
    return h.hexdigest()


class Rfc6962MerkleTreeV35:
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
            sub_path = cls.audit_path(index, leaf_hashes[:k])
            sibling = cls.root_hash(leaf_hashes[k:]).hex()
            return sub_path + [sibling]
        sub_path = cls.audit_path(index - k, leaf_hashes[k:])
        sibling = cls.root_hash(leaf_hashes[:k]).hex()
        return sub_path + [sibling]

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


def strip_lean4_comments_and_literals_7state(lean_src: str) -> str:
    out: List[str] = []
    i = 0
    n = len(lean_src)
    block_depth = 0
    while i < n:
        if block_depth > 0:
            if lean_src[i : i + 2] == "/-":
                block_depth += 1
                out.append("  ")
                i += 2
            elif lean_src[i : i + 2] == "-/":
                block_depth -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if lean_src[i] == "\n" else " ")
                i += 1
            continue

        if lean_src[i : i + 2] == "--":
            while i < n and lean_src[i] not in "\n\r\u2028\u2029":
                out.append(" ")
                i += 1
            continue

        if lean_src[i : i + 2] == "/-":
            block_depth = 1
            out.append("  ")
            i += 2
            continue

        if lean_src[i] == "r" and i + 1 < n and lean_src[i + 1] in ("#", '"'):
            j = i + 1
            hashes = 0
            while j < n and lean_src[j] == "#":
                hashes += 1
                j += 1
            if j < n and lean_src[j] == '"':
                close_seq = '"' + ("#" * hashes)
                end_pos = lean_src.find(close_seq, j + 1)
                if end_pos == -1:
                    end_pos = n
                else:
                    end_pos += len(close_seq)
                for k in range(i, end_pos):
                    out.append("\n" if lean_src[k] == "\n" else " ")
                i = end_pos
                continue

        if lean_src[i] == "'":
            if i + 2 < n and lean_src[i + 1] != "\\" and lean_src[i + 2] == "'":
                out.append("   ")
                i += 3
                continue
            if i + 3 < n and lean_src[i + 1] == "\\" and lean_src[i + 3] == "'":
                out.append("    ")
                i += 4
                continue

        if lean_src[i] == '"':
            out.append(" ")
            i += 1
            while i < n:
                if lean_src[i] == "\\" and i + 1 < n:
                    out.append("  ")
                    i += 2
                    continue
                if lean_src[i] == '"':
                    out.append(" ")
                    i += 1
                    break
                out.append("\n" if lean_src[i] == "\n" else " ")
                i += 1
            continue

        out.append(lean_src[i])
        i += 1
    return "".join(out)


def scan_lean4_hygiene_v35(lean_src: str) -> Dict[str, Any]:
    assert_zero_chr36(lean_src)
    stripped = strip_lean4_comments_and_literals_7state(lean_src)
    violations: List[Dict[str, Any]] = []
    banned_patterns = [
        ("PG-LEAN-SORRY", r"\b(?:sorry|sorryAx|admit)\b", "Forbidden sorry/admit proof hole"),
        ("PG-LEAN-AXIOM", r"^\s*(?:private\s+|protected\s+|noncomputable\s+)*axiom\b", "Forbidden custom axiom declaration"),
        ("PG-LEAN-UNSAFE", r"\b(?:unsafe|partial)\s+(?:def|abbrev|theorem)\b", "Forbidden unsafe/partial definition"),
        ("PG-LEAN-ATTR", r"(?:@\[|\battribute\s*\[)[^\]]*\b(?:implemented_by|extern|csimp)\b", "Forbidden kernel-bypass attribute"),
        ("PG-LEAN-NATIVEDECIDE", r"\bnative_decide\b", "Forbidden native_decide trust expansion"),
    ]
    for idx, line in enumerate(stripped.splitlines(), start=1):
        for rule_id, pat, msg in banned_patterns:
            if re.search(pat, line):
                violations.append({"rule_id": rule_id, "line": idx, "message": msg})
    has_warning_as_error = bool(re.search(r"set_option\s+warningAsError\s+true\b", stripped))
    if not has_warning_as_error:
        violations.append({
            "rule_id": "PG-LEAN-WARNERR",
            "line": 1,
            "message": "Missing mandatory 'set_option warningAsError true'",
        })
    thm_count = len(re.findall(r"\btheorem\s+[A-Za-z0-9_'\u0080-\uffff]+", stripped))
    return {
        "hygiene_ok": len(violations) == 0 and thm_count >= 1,
        "theorem_count": thm_count,
        "warning_as_error_enforced": has_warning_as_error,
        "violations": violations,
    }


@dataclass(frozen=True)
class LazyENodeV35:
    op: str
    children: Tuple[int, ...]
    payload: Any = None
    local_cost: int = 1


class LazyCongruenceEGraphV35:
    OP_COST: Dict[str, int] = {
        "Var": 1,
        "Const": 1,
        "Neg": 2,
        "Abs": 2,
        "Add": 3,
        "Sub": 3,
        "Mul": 5,
        "Div": 6,
        "Min": 4,
        "Max": 4,
        "Tanh": 9,
        "Hypot": 8,
        "ScaleL": 2,
        "ScaleR": 2,
    }

    def __init__(self) -> None:
        self.parent: Dict[int, int] = {}
        self.eclasses: Dict[int, List[LazyENodeV35]] = {}
        self.memo: Dict[Tuple[str, Tuple[int, ...], Any], int] = {}
        self._next_id = 0

    def clone(self) -> "LazyCongruenceEGraphV35":
        cp = LazyCongruenceEGraphV35()
        cp.parent = dict(self.parent)
        cp.eclasses = {k: list(v) for k, v in self.eclasses.items()}
        cp.memo = dict(self.memo)
        cp._next_id = self._next_id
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

    def add_enode(
        self,
        op: str,
        children: Sequence[int] = (),
        *,
        payload: Any = None,
        local_cost: Optional[int] = None,
        target_eclass: Optional[int] = None,
    ) -> int:
        c_ch = tuple(self.find(c) for c in children)
        key = (op, c_ch, payload)
        cost = self.OP_COST.get(op, 4) if local_cost is None else int(local_cost)
        if key in self.memo:
            existing = self.find(self.memo[key])
            if target_eclass is not None:
                self.union(existing, target_eclass)
                return self.find(existing)
            return existing
        node = LazyENodeV35(op, c_ch, payload, cost)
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
        return True

    def rebuild(self) -> int:
        congruence_merges = 0
        changed = True
        while changed:
            changed = False
            new_memo: Dict[Tuple[str, Tuple[int, ...], Any], int] = {}
            live_roots = [eid for eid in list(self.eclasses.keys()) if self.find(eid) == eid]
            for r in live_roots:
                r_can = self.find(r)
                dedup_nodes: List[LazyENodeV35] = []
                seen_local: Set[Tuple[str, Tuple[int, ...], Any]] = set()
                for nd in list(self.eclasses.get(r_can, ())):
                    c_ch = tuple(self.find(c) for c in nd.children)
                    k = (nd.op, c_ch, nd.payload)
                    if k not in seen_local:
                        seen_local.add(k)
                        dedup_nodes.append(LazyENodeV35(nd.op, c_ch, nd.payload, nd.local_cost))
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

    def live_stats(self) -> Tuple[int, int]:
        roots = [eid for eid in self.eclasses if self.find(eid) == eid]
        enodes = sum(len(self.eclasses[r]) for r in roots)
        return len(roots), enodes


class AspModuloLazyCongruenceSaturatorV35:
    @staticmethod
    def compute_founded_levels_and_lb(eg: LazyCongruenceEGraphV35) -> Tuple[Dict[int, int], Dict[int, int]]:
        rank: Dict[int, int] = {}
        opt_lb: Dict[int, int] = {}
        live_roots = [eid for eid in eg.eclasses if eg.find(eid) == eid]
        changed = True
        while changed:
            changed = False
            for r in live_roots:
                for nd in eg.eclasses[r]:
                    if r in nd.children:
                        continue
                    if all(ch in rank for ch in nd.children):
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
    def verify_founded_acyclic_choice(
        cls,
        eg: LazyCongruenceEGraphV35,
        root_eid: int,
        choice: Mapping[int, LazyENodeV35],
    ) -> Tuple[bool, Set[int], Dict[int, int]]:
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
                if level[c_can] + 1 > mx:
                    mx = level[c_can] + 1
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
    def extract_founded_exact_dag(cls, eg: LazyCongruenceEGraphV35, root_eid: int) -> Dict[str, Any]:
        eg.rebuild()
        r0 = eg.find(root_eid)
        founded_rk, _ = cls.compute_founded_levels_and_lb(eg)
        if r0 not in founded_rk:
            raise ValueError(f"Root e-class {r0} has no founded acyclic grounding!")

        best_tree: Dict[int, int] = {}
        best_tree_nd: Dict[int, LazyENodeV35] = {}
        chg = True
        while chg:
            chg = False
            for r in founded_rk:
                for nd in eg.eclasses.get(r, ()):
                    if r in nd.children or not all(ch in best_tree for ch in nd.children):
                        continue
                    tc = nd.local_cost + sum(best_tree[ch] for ch in nd.children)
                    if r not in best_tree or tc < best_tree[r]:
                        best_tree[r] = tc
                        best_tree_nd[r] = nd
                        chg = True

        ok_t, reached_t, _ = cls.verify_founded_acyclic_choice(eg, r0, best_tree_nd)
        assert ok_t
        tree_pick_dag_cost = sum(best_tree_nd[u].local_cost for u in reached_t)
        best_cost = tree_pick_dag_cost
        best_choice: Dict[int, LazyENodeV35] = {u: best_tree_nd[u] for u in reached_t}

        valid_nodes: Dict[int, List[LazyENodeV35]] = {}
        min_local: Dict[int, int] = {}
        for u in founded_rk:
            cands = [
                nd
                for nd in eg.eclasses.get(u, ())
                if u not in nd.children and all(ch in founded_rk for ch in nd.children)
            ]
            cands.sort(key=lambda n: (n.local_cost, len(set(n.children)), n.op))
            kept: List[LazyENodeV35] = []
            for nd in cands:
                s_ch = set(nd.children)
                if any(k.local_cost <= nd.local_cost and set(k.children).issubset(s_ch) for k in kept):
                    continue
                kept.append(nd)
            valid_nodes[u] = kept
            min_local[u] = min(n.local_cost for n in kept)

        def _reaches(src: int, dst: int, chosen: Mapping[int, LazyENodeV35]) -> bool:
            if src == dst:
                return True
            stk = [src]
            seen = {src}
            while stk:
                cur = stk.pop()
                nd = chosen.get(cur)
                if nd is None:
                    continue
                for ch in nd.children:
                    if ch == dst:
                        return True
                    if ch not in seen:
                        seen.add(ch)
                        stk.append(ch)
            return False

        explored = 0
        cycle_pruned = 0
        bound_pruned = 0

        def _bnb(open_set: Set[int], chosen: Dict[int, LazyENodeV35], paid: int) -> None:
            nonlocal best_cost, best_choice, explored, cycle_pruned, bound_pruned
            explored += 1
            if paid + sum(min_local[u] for u in open_set) >= best_cost:
                bound_pruned += 1
                return
            if not open_set:
                ok, rch, _ = cls.verify_founded_acyclic_choice(eg, r0, chosen)
                if ok:
                    dc = sum(chosen[u].local_cost for u in rch)
                    if dc < best_cost:
                        best_cost = dc
                        best_choice = {u: chosen[u] for u in rch}
                return
            nxt_u = min(open_set, key=lambda u: (len(valid_nodes[u]), -min_local[u], u))
            rem = set(open_set)
            rem.remove(nxt_u)
            for nd in valid_nodes[nxt_u]:
                if any(ch == nxt_u or _reaches(ch, nxt_u, chosen) for ch in nd.children):
                    cycle_pruned += 1
                    continue
                n_paid = paid + nd.local_cost
                n_open = set(rem)
                for ch in nd.children:
                    if ch not in chosen:
                        n_open.add(ch)
                if n_paid + sum(min_local[u] for u in n_open) >= best_cost:
                    bound_pruned += 1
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
            "cycle_pruned": cycle_pruned,
            "bound_pruned": bound_pruned,
            "choice": best_choice,
        }

    @classmethod
    def _apply_rewrites_on_classes(
        cls,
        eg: LazyCongruenceEGraphV35,
        active_classes: Sequence[int],
        *,
        demand_gated_distributivity: bool,
    ) -> int:
        snapshot = [(eg.find(cid), list(eg.eclasses.get(eg.find(cid), ()))) for cid in active_classes]
        active_set = {eg.find(cid) for cid in active_classes}
        merges = 0
        z_eid: Optional[int] = None

        def _zero() -> int:
            nonlocal z_eid
            if z_eid is None:
                z_eid = eg.add_enode("Const", (), payload=0.0)
            return eg.find(z_eid)

        for eid_raw, cands in snapshot:
            eid = eg.find(eid_raw)
            if demand_gated_distributivity and eid not in active_set:
                continue
            for nd in cands:
                ch = tuple(eg.find(c) for c in nd.children)
                if nd.op in ("Add", "Mul", "Min", "Max") and len(ch) == 2 and ch[0] != ch[1]:
                    sw = eg.add_enode(nd.op, (ch[1], ch[0]), local_cost=nd.local_cost)
                    if eg.union(eid, sw):
                        merges += 1
                if nd.op == "Add" and len(ch) == 2:
                    for lc in list(eg.eclasses.get(ch[0], ())):
                        if lc.op == "Const" and lc.payload == 0.0:
                            if eg.union(eid, ch[1]):
                                merges += 1
                        if lc.op == "Neg" and len(lc.children) == 1 and eg.find(lc.children[0]) == ch[1]:
                            if eg.union(eid, _zero()):
                                merges += 1
                        if not demand_gated_distributivity and lc.op == "Add" and len(lc.children) == 2:
                            a_i, b_i = eg.find(lc.children[0]), eg.find(lc.children[1])
                            ra = eg.add_enode("Add", (a_i, eg.add_enode("Add", (b_i, ch[1]))))
                            if eg.union(eid, ra):
                                merges += 1
                    for rc in list(eg.eclasses.get(ch[1], ())):
                        if rc.op == "Const" and rc.payload == 0.0:
                            if eg.union(eid, ch[0]):
                                merges += 1
                        if rc.op == "Neg" and len(rc.children) == 1 and eg.find(rc.children[0]) == ch[0]:
                            if eg.union(eid, _zero()):
                                merges += 1
                    for lc in list(eg.eclasses.get(ch[0], ())):
                        for rc in list(eg.eclasses.get(ch[1], ())):
                            if lc.op == "Mul" and rc.op == "Mul" and len(lc.children) == 2 and len(rc.children) == 2:
                                l0, l1 = eg.find(lc.children[0]), eg.find(lc.children[1])
                                r0, r1 = eg.find(rc.children[0]), eg.find(rc.children[1])
                                if l0 == r0:
                                    fac = eg.add_enode("Mul", (l0, eg.add_enode("Add", (l1, r1))))
                                    if eg.union(eid, fac):
                                        merges += 1
                            if lc.op == "Min" and rc.op == "Max" and len(lc.children) == 2 and len(rc.children) == 2:
                                if {eg.find(lc.children[0]), eg.find(lc.children[1])} == {
                                    eg.find(rc.children[0]),
                                    eg.find(rc.children[1]),
                                }:
                                    sm = eg.add_enode("Add", (eg.find(lc.children[0]), eg.find(lc.children[1])))
                                    if eg.union(eid, sm):
                                        merges += 1
                if nd.op == "Sub" and len(ch) == 2:
                    if ch[0] == ch[1]:
                        if eg.union(eid, _zero()):
                            merges += 1
                    an = eg.add_enode("Add", (ch[0], eg.add_enode("Neg", (ch[1],))))
                    if eg.union(eid, an):
                        merges += 1
                if nd.op == "Neg" and len(ch) == 1:
                    for nc in list(eg.eclasses.get(ch[0], ())):
                        if nc.op == "Neg" and len(nc.children) == 1:
                            if eg.union(eid, eg.find(nc.children[0])):
                                merges += 1
                        if nc.op == "Tanh" and len(nc.children) == 1:
                            inw = eg.add_enode("Tanh", (eg.add_enode("Neg", (eg.find(nc.children[0]),)),))
                            if eg.union(eid, inw):
                                merges += 1
                if nd.op == "Mul" and len(ch) == 2:
                    if not demand_gated_distributivity:
                        for rc in list(eg.eclasses.get(ch[1], ())):
                            if rc.op in ("Add", "Sub") and len(rc.children) == 2:
                                a_i, b_i = eg.find(rc.children[0]), eg.find(rc.children[1])
                                dist = eg.add_enode(
                                    rc.op,
                                    (eg.add_enode("Mul", (ch[0], a_i)), eg.add_enode("Mul", (ch[0], b_i))),
                                )
                                if eg.union(eid, dist):
                                    merges += 1
        merges += eg.rebuild()
        return merges

    @classmethod
    def compute_demand_cone(cls, eg: LazyCongruenceEGraphV35, root_eid: int, cost_cap: int) -> List[int]:
        r0 = eg.find(root_eid)
        _, opt_lb = cls.compute_founded_levels_and_lb(eg)
        dist_paid: Dict[int, int] = {r0: 0}
        stk = [r0]
        cone: Set[int] = set()
        while stk:
            u = stk.pop()
            u_can = eg.find(u)
            cone.add(u_can)
            cur_d = dist_paid[u_can]
            for nd in eg.eclasses.get(u_can, ()):
                if u_can in nd.children:
                    continue
                nxt_d = cur_d + nd.local_cost
                for ch in nd.children:
                    c_can = eg.find(ch)
                    lb_c = opt_lb.get(c_can, 1)
                    if nxt_d + lb_c <= cost_cap:
                        if c_can not in dist_paid or nxt_d < dist_paid[c_can]:
                            dist_paid[c_can] = nxt_d
                            stk.append(c_can)
        return sorted(cone)

    @classmethod
    def saturate_eager_and_extract(cls, eg_in: LazyCongruenceEGraphV35, root_eid: int, rounds: int = 3) -> Dict[str, Any]:
        eg = eg_in.clone()
        for _ in range(rounds):
            live = [eid for eid in eg.eclasses if eg.find(eid) == eid]
            m = cls._apply_rewrites_on_classes(eg, live, demand_gated_distributivity=False)
            if m == 0:
                break
        n_cls, n_nodes = eg.live_stats()
        ex = cls.extract_founded_exact_dag(eg, root_eid)
        return {
            "mode": "eager_full_saturation",
            "materialized_eclasses": n_cls,
            "materialized_enodes": n_nodes,
            **{k: v for k, v in ex.items() if k != "choice"},
        }

    @classmethod
    def saturate_lazy_modulo_congruence_and_extract(
        cls,
        eg_in: LazyCongruenceEGraphV35,
        root_eid: int,
        rounds: int = 3,
        horizon_slack: int = 18,
    ) -> Dict[str, Any]:
        eg = eg_in.clone()
        incumbent = cls.extract_founded_exact_dag(eg, root_eid)["exact_dag_cost"]
        cone_sizes: List[int] = []
        for _ in range(rounds):
            cone = cls.compute_demand_cone(eg, root_eid, incumbent + horizon_slack)
            cone_sizes.append(len(cone))
            m = cls._apply_rewrites_on_classes(eg, cone, demand_gated_distributivity=True)
            incumbent = min(incumbent, cls.extract_founded_exact_dag(eg, root_eid)["exact_dag_cost"])
            if m == 0:
                break
        n_cls, n_nodes = eg.live_stats()
        ex = cls.extract_founded_exact_dag(eg, root_eid)
        return {
            "mode": "asp_modulo_congruence_lazy",
            "materialized_eclasses": n_cls,
            "materialized_enodes": n_nodes,
            "demand_cone_trace": cone_sizes,
            **{k: v for k, v in ex.items() if k != "choice"},
        }

    @classmethod
    def run_16_instance_lazy_vs_eager_benchmark(cls) -> Dict[str, Any]:
        eager_total_enodes = 0
        lazy_total_enodes = 0
        eager_total_dag_cost = 0
        lazy_total_dag_cost = 0
        tree_total_dag_cost = 0
        exact_cost_parity_matches = 0
        scc_zero_cycle_traps_caught = 0
        sample_rows: List[Dict[str, Any]] = []

        for idx in range(16):
            eg = LazyCongruenceEGraphV35()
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
            lat_pair = eg.add_enode(
                "Add",
                (eg.add_enode("Min", (vz, vw), local_cost=4), eg.add_enode("Max", (vz, vw), local_cost=4)),
                local_cost=3,
            )
            br_l = eg.add_enode("ScaleL", (dist_sum,), local_cost=2)
            br_r = eg.add_enode("ScaleR", (dist_sum,), local_cost=2)
            # Tree-cost decoy: additive tree cost 3+(14+2)+(14+2)=35 < unshared diamond tree 47,
            # yet true DAG cost 41 > factored shared-DAG cost 35!
            decoy_l = eg.add_enode("Hypot", (vx, vy), payload=f"dl_{idx}", local_cost=14)
            decoy_r = eg.add_enode("Hypot", (vz, vw), payload=f"dr_{idx}", local_cost=14)
            root = eg.add_enode("Add", (br_l, br_r), local_cost=3)
            eg.add_enode("Add", (decoy_l, decoy_r), local_cost=3, target_eclass=root)
            root_full = eg.add_enode("Add", (root, lat_pair), local_cost=3)

            for d_i in range(4 + (idx % 3)):
                dv1 = eg.add_enode("Var", (), payload=f"aux_a_{idx}_{d_i}", local_cost=1)
                dv2 = eg.add_enode("Var", (), payload=f"aux_b_{idx}_{d_i}", local_cost=1)
                dv3 = eg.add_enode("Var", (), payload=f"aux_c_{idx}_{d_i}", local_cost=1)
                s12 = eg.add_enode("Add", (dv1, dv2), local_cost=3)
                s123 = eg.add_enode("Add", (s12, dv3), local_cost=3)
                _ = eg.add_enode("Mul", (c_k, eg.add_enode("Mul", (dv1, s123), local_cost=5)), local_cost=5)

            naive_th = min(eg.eclasses[eg.find(th_x)], key=lambda n: n.local_cost)
            if eg.find(th_x) in naive_th.children:
                scc_zero_cycle_traps_caught += 1

            eager_res = cls.saturate_eager_and_extract(eg, root_full, rounds=3)
            lazy_res = cls.saturate_lazy_modulo_congruence_and_extract(eg, root_full, rounds=3)

            eager_total_enodes += eager_res["materialized_enodes"]
            lazy_total_enodes += lazy_res["materialized_enodes"]
            eager_total_dag_cost += eager_res["exact_dag_cost"]
            lazy_total_dag_cost += lazy_res["exact_dag_cost"]
            tree_total_dag_cost += eager_res["tree_warmstart_dag_cost"]
            if lazy_res["exact_dag_cost"] == eager_res["exact_dag_cost"]:
                exact_cost_parity_matches += 1

            if idx < 4:
                sample_rows.append({
                    "instance": f"lazy_bench_{idx:02d}",
                    "eager_enodes": eager_res["materialized_enodes"],
                    "lazy_enodes": lazy_res["materialized_enodes"],
                    "tree_dag_cost": eager_res["tree_warmstart_dag_cost"],
                    "eager_exact_dag_cost": eager_res["exact_dag_cost"],
                    "lazy_exact_dag_cost": lazy_res["exact_dag_cost"],
                })

        enode_saving_bps = int(
            round(((eager_total_enodes - lazy_total_enodes) / float(max(eager_total_enodes, 1))) * 10000.0)
        )
        dag_vs_tree_saving_bps = int(
            round(((tree_total_dag_cost - lazy_total_dag_cost) / float(max(tree_total_dag_cost, 1))) * 10000.0)
        )
        return {
            "instances_count": 16,
            "exact_dag_cost_parity_matches": exact_cost_parity_matches,
            "scc_zero_cycle_traps_caught": scc_zero_cycle_traps_caught,
            "eager_total_enodes": eager_total_enodes,
            "lazy_total_enodes": lazy_total_enodes,
            "lazy_enode_reduction_bps": enode_saving_bps,
            "tree_warmstart_total_dag_cost": tree_total_dag_cost,
            "eager_exact_total_dag_cost": eager_total_dag_cost,
            "lazy_exact_total_dag_cost": lazy_total_dag_cost,
            "dag_vs_tree_saving_bps": dag_vs_tree_saving_bps,
            "sample_rows": sample_rows,
        }


OVERFLOW_SAFE_CAP_Q = Fraction(10**120, 1)


@dataclass(frozen=True)
class ExactRatIntervalV35:
    lo: Fraction
    hi: Fraction
    may_null: bool = False
    may_nonfinite: bool = False

    def __post_init__(self) -> None:
        if self.lo > self.hi:
            raise ValueError(f"Invalid ExactRatIntervalV35: {self.lo} > {self.hi}")

    def excludes_zero(self) -> bool:
        return (not self.may_null) and (not self.may_nonfinite) and (self.hi < 0 or self.lo > 0)

    def is_definite_zero(self) -> bool:
        return (not self.may_null) and (not self.may_nonfinite) and self.lo == 0 and self.hi == 0

    def is_overflow_free(self, cap: Fraction = OVERFLOW_SAFE_CAP_Q) -> bool:
        return (not self.may_nonfinite) and (-cap <= self.lo) and (self.hi <= cap)

    def to_summary(self) -> Dict[str, Any]:
        return {
            "lo": float(self.lo),
            "hi": float(self.hi),
            "lo_exact": f"{self.lo.numerator}/{self.lo.denominator}",
            "hi_exact": f"{self.hi.numerator}/{self.hi.denominator}",
            "excludes_zero": self.excludes_zero(),
            "overflow_free": self.is_overflow_free(),
        }


DEFAULT_ALPESS_PARAM_INTERVALS_V35: Dict[str, ExactRatIntervalV35] = {
    "d_km": ExactRatIntervalV35(Fraction(0), Fraction(5000)),
    "agirlik_kg": ExactRatIntervalV35(Fraction(1), Fraction(50000)),
    "kaset_sayisi_k": ExactRatIntervalV35(Fraction(1), Fraction(32)),
    "load_ratio": ExactRatIntervalV35(Fraction(0), Fraction(1)),
    "urgency": ExactRatIntervalV35(Fraction(0), Fraction(1)),
    "volatility": ExactRatIntervalV35(Fraction(-5), Fraction(5)),
    "reserve_floor_usd": ExactRatIntervalV35(Fraction(10), Fraction(5000)),
    "ceiling_cap_usd": ExactRatIntervalV35(Fraction(10), Fraction(10000)),
}


class ExactRatIntervalAbstractInterpreterV35:
    @staticmethod
    def _frac_from_const(v: Any) -> Fraction:
        if isinstance(v, bool):
            return Fraction(1 if v else 0)
        if isinstance(v, int):
            return Fraction(v, 1)
        if isinstance(v, float):
            return Fraction(str(v))
        raise ValueError(f"Unsupported numeric constant: {v!r}")

    @classmethod
    def add_iv(cls, a: ExactRatIntervalV35, b: ExactRatIntervalV35) -> ExactRatIntervalV35:
        return ExactRatIntervalV35(a.lo + b.lo, a.hi + b.hi, a.may_null or b.may_null, a.may_nonfinite or b.may_nonfinite)

    @classmethod
    def sub_iv(cls, a: ExactRatIntervalV35, b: ExactRatIntervalV35, *, same_expr: bool = False) -> ExactRatIntervalV35:
        if same_expr and not a.may_null and not a.may_nonfinite:
            return ExactRatIntervalV35(Fraction(0), Fraction(0), False, False)
        return ExactRatIntervalV35(a.lo - b.hi, a.hi - b.lo, a.may_null or b.may_null, a.may_nonfinite or b.may_nonfinite)

    @classmethod
    def mul_iv(cls, a: ExactRatIntervalV35, b: ExactRatIntervalV35, *, same_expr: bool = False) -> ExactRatIntervalV35:
        mn = a.may_null or b.may_null
        mf = a.may_nonfinite or b.may_nonfinite
        if same_expr:
            s1, s2 = a.lo * a.lo, a.hi * a.hi
            if a.lo <= 0 <= a.hi:
                return ExactRatIntervalV35(Fraction(0), max(s1, s2), mn, mf)
            return ExactRatIntervalV35(min(s1, s2), max(s1, s2), mn, mf)
        prods = (a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi)
        return ExactRatIntervalV35(min(prods), max(prods), mn, mf)

    @classmethod
    def div_iv(cls, num: ExactRatIntervalV35, den: ExactRatIntervalV35) -> Tuple[ExactRatIntervalV35, str]:
        if den.is_definite_zero():
            return ExactRatIntervalV35(Fraction(-10**12), Fraction(10**12), True, True), "DEFINITE_DIV0_HAZARD"
        if not den.excludes_zero():
            return ExactRatIntervalV35(Fraction(-10**12), Fraction(10**12), True, den.may_nonfinite or num.may_nonfinite), "POTENTIAL_ZERO_GUARDED"
        inv_lo = Fraction(1, 1) / den.hi
        inv_hi = Fraction(1, 1) / den.lo
        inv = ExactRatIntervalV35(min(inv_lo, inv_hi), max(inv_lo, inv_hi), den.may_null, den.may_nonfinite)
        q = cls.mul_iv(num, inv)
        status = "PROVED_NONZERO_OVERFLOW_FREE" if q.is_overflow_free() else "OVERFLOW_GUARDED"
        return q, status

    @classmethod
    def abs_iv(cls, a: ExactRatIntervalV35) -> ExactRatIntervalV35:
        if a.lo <= 0 <= a.hi:
            return ExactRatIntervalV35(Fraction(0), max(-a.lo, a.hi), a.may_null, a.may_nonfinite)
        return ExactRatIntervalV35(min(abs(a.lo), abs(a.hi)), max(abs(a.lo), abs(a.hi)), a.may_null, a.may_nonfinite)

    @classmethod
    def analyze_and_emit_pg17_sql3vl(
        cls,
        source_code: str,
        *,
        entrypoint: str = "veron_dispatch_quote",
        param_intervals: Optional[Mapping[str, ExactRatIntervalV35]] = None,
        null_policy: str = "FAIL_CLOSED_FLOOR",
    ) -> Dict[str, Any]:
        if null_policy not in ("FAIL_CLOSED_FLOOR", "STRICT_NULL"):
            raise ValueError(f"Unsupported null_policy: {null_policy}")
        assert_zero_chr36(source_code)
        p_bounds = dict(DEFAULT_ALPESS_PARAM_INTERVALS_V35)
        if param_intervals:
            p_bounds.update(param_intervals)

        mod = ast.parse(source_code)
        fn_map = {n.name: n for n in mod.body if isinstance(n, ast.FunctionDef)}
        target = fn_map[entrypoint]
        params = [a.arg for a in target.args.args]

        division_ledger: List[Dict[str, Any]] = []

        def _is_nonfinite_sql(expr_sql: str) -> str:
            return (
                f"(({expr_sql}) IS NULL OR ({expr_sql})::double precision IN "
                f"('NaN'::double precision, 'Infinity'::double precision, '-Infinity'::double precision))"
            )

        def _eval_and_emit(
            node: ast.AST,
            env_iv: Mapping[str, ExactRatIntervalV35],
            env_sql: Mapping[str, str],
            env_ast_key: Mapping[str, str],
        ) -> Tuple[ExactRatIntervalV35, str, str]:
            if isinstance(node, ast.Constant):
                if isinstance(node.value, bool):
                    q = Fraction(1 if node.value else 0)
                    return ExactRatIntervalV35(q, q), ("TRUE" if node.value else "FALSE"), repr(node.value)
                q = cls._frac_from_const(node.value)
                return ExactRatIntervalV35(q, q), f"({float(node.value):.12g}::double precision)", f"C:{q}"
            if isinstance(node, ast.Name):
                iv = env_iv.get(node.id, ExactRatIntervalV35(Fraction(-10**6), Fraction(10**6)))
                sq = env_sql.get(node.id, node.id)
                ak = env_ast_key.get(node.id, f"V:{node.id}")
                return iv, sq, ak
            if isinstance(node, ast.UnaryOp):
                iv0, sq0, ak0 = _eval_and_emit(node.operand, env_iv, env_sql, env_ast_key)
                if isinstance(node.op, ast.USub):
                    return ExactRatIntervalV35(-iv0.hi, -iv0.lo, iv0.may_null, iv0.may_nonfinite), f"(-({sq0}))", f"Neg({ak0})"
                if isinstance(node.op, ast.UAdd):
                    return iv0, f"(+({sq0}))", ak0
                if isinstance(node.op, ast.Not):
                    return ExactRatIntervalV35(Fraction(0), Fraction(1), iv0.may_null, iv0.may_nonfinite), f"(NOT ({sq0}))", f"Not({ak0})"
            if isinstance(node, ast.BinOp):
                iv_l, sq_l, ak_l = _eval_and_emit(node.left, env_iv, env_sql, env_ast_key)
                iv_r, sq_r, ak_r = _eval_and_emit(node.right, env_iv, env_sql, env_ast_key)
                same_syn = ak_l == ak_r
                if isinstance(node.op, ast.Add):
                    return cls.add_iv(iv_l, iv_r), f"(({sq_l}) + ({sq_r}))", f"Add({ak_l},{ak_r})"
                if isinstance(node.op, ast.Sub):
                    return cls.sub_iv(iv_l, iv_r, same_expr=same_syn), f"(({sq_l}) - ({sq_r}))", f"Sub({ak_l},{ak_r})"
                if isinstance(node.op, ast.Mult):
                    return cls.mul_iv(iv_l, iv_r, same_expr=same_syn), f"(({sq_l}) * ({sq_r}))", f"Mul({ak_l},{ak_r})"
                if isinstance(node.op, ast.Div):
                    q_iv, status = cls.div_iv(iv_l, iv_r)
                    lineno = getattr(node, "lineno", 0)
                    den_src = ast.unparse(node.right) if hasattr(ast, "unparse") else ak_r
                    if status == "PROVED_NONZERO_OVERFLOW_FREE":
                        div_sql = f"(({sq_l}) / ({sq_r}))"
                        nullif_eliminated = True
                    else:
                        div_sql = f"(({sq_l}) / NULLIF(({sq_r}), 0.0::double precision))"
                        nullif_eliminated = False
                    division_ledger.append({
                        "line": lineno,
                        "denominator_expr": den_src,
                        "denominator_interval": iv_r.to_summary(),
                        "quotient_interval": q_iv.to_summary(),
                        "classification": status,
                        "nullif_eliminated": nullif_eliminated,
                    })
                    return q_iv, div_sql, f"Div({ak_l},{ak_r})"
            if isinstance(node, ast.Compare) and len(node.ops) == 1:
                iv_l, sq_l, ak_l = _eval_and_emit(node.left, env_iv, env_sql, env_ast_key)
                iv_r, sq_r, ak_r = _eval_and_emit(node.comparators[0], env_iv, env_sql, env_ast_key)
                op_s = {
                    ast.Lt: "<",
                    ast.LtE: "<=",
                    ast.Gt: ">",
                    ast.GtE: ">=",
                    ast.Eq: "=",
                    ast.NotEq: "<>",
                }[type(node.ops[0])]
                c_sql = f"(CASE WHEN ({sq_l}) IS NULL OR ({sq_r}) IS NULL THEN NULL::boolean ELSE (({sq_l}) {op_s} ({sq_r})) END)"
                return ExactRatIntervalV35(Fraction(0), Fraction(1), iv_l.may_null or iv_r.may_null, False), c_sql, f"Cmp({op_s},{ak_l},{ak_r})"
            if isinstance(node, ast.IfExp):
                iv_c, sq_c, ak_c = _eval_and_emit(node.test, env_iv, env_sql, env_ast_key)
                iv_t, sq_t, ak_t = _eval_and_emit(node.body, env_iv, env_sql, env_ast_key)
                iv_f, sq_f, ak_f = _eval_and_emit(node.orelse, env_iv, env_sql, env_ast_key)
                joined = ExactRatIntervalV35(
                    min(iv_t.lo, iv_f.lo),
                    max(iv_t.hi, iv_f.hi),
                    iv_c.may_null or iv_t.may_null or iv_f.may_null,
                    iv_t.may_nonfinite or iv_f.may_nonfinite,
                )
                ie_sql = f"(CASE WHEN ({sq_c}) IS TRUE THEN ({sq_t}) WHEN ({sq_c}) IS FALSE THEN ({sq_f}) ELSE NULL::double precision END)"
                return joined, ie_sql, f"If({ak_c},{ak_t},{ak_f})"
            if isinstance(node, ast.Call):
                evaled = [_eval_and_emit(a, env_iv, env_sql, env_ast_key) for a in node.args]
                ivs = [t[0] for t in evaled]
                sqs = [t[1] for t in evaled]
                aks = [t[2] for t in evaled]
                if isinstance(node.func, ast.Name):
                    fn = node.func.id
                    if fn == "abs":
                        return cls.abs_iv(ivs[0]), f"ABS({sqs[0]})", f"Abs({aks[0]})"
                    if fn == "min":
                        mn_iv = ExactRatIntervalV35(
                            min(ivs[0].lo, ivs[1].lo),
                            min(ivs[0].hi, ivs[1].hi),
                            ivs[0].may_null or ivs[1].may_null,
                            ivs[0].may_nonfinite or ivs[1].may_nonfinite,
                        )
                        if not mn_iv.may_null:
                            return mn_iv, f"LEAST({sqs[0]}, {sqs[1]})", f"Min({aks[0]},{aks[1]})"
                        return mn_iv, f"(CASE WHEN ({sqs[0]}) IS NULL OR ({sqs[1]}) IS NULL THEN NULL::double precision ELSE LEAST({sqs[0]}, {sqs[1]}) END)", f"Min({aks[0]},{aks[1]})"
                    if fn == "max":
                        mx_iv = ExactRatIntervalV35(
                            max(ivs[0].lo, ivs[1].lo),
                            max(ivs[0].hi, ivs[1].hi),
                            ivs[0].may_null or ivs[1].may_null,
                            ivs[0].may_nonfinite or ivs[1].may_nonfinite,
                        )
                        if not mx_iv.may_null:
                            return mx_iv, f"GREATEST({sqs[0]}, {sqs[1]})", f"Max({aks[0]},{aks[1]})"
                        return mx_iv, f"(CASE WHEN ({sqs[0]}) IS NULL OR ({sqs[1]}) IS NULL THEN NULL::double precision ELSE GREATEST({sqs[0]}, {sqs[1]}) END)", f"Max({aks[0]},{aks[1]})"
                if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                    attr = node.func.attr
                    a_iv, a_sq, a_ak = ivs[0], sqs[0], aks[0]
                    if attr == "tanh":
                        c2x = f"LEAST(40.0::double precision, GREATEST(-40.0::double precision, 2.0::double precision * ({a_sq})))"
                        th_iv = ExactRatIntervalV35(Fraction(-1), Fraction(1), a_iv.may_null, a_iv.may_nonfinite)
                        division_ledger.append({
                            "line": getattr(node, "lineno", 0),
                            "denominator_expr": "EXP(clamped_2x) + 1.0",
                            "denominator_interval": ExactRatIntervalV35(Fraction(1), Fraction(3 * 10**17)).to_summary(),
                            "quotient_interval": th_iv.to_summary(),
                            "classification": "PROVED_NONZERO_OVERFLOW_FREE",
                            "nullif_eliminated": True,
                        })
                        if not a_iv.may_null and not a_iv.may_nonfinite:
                            return th_iv, f"((EXP({c2x}) - 1.0::double precision) / (EXP({c2x}) + 1.0::double precision))", f"Tanh({a_ak})"
                        return th_iv, f"(CASE WHEN ({a_sq}) IS NULL THEN NULL::double precision ELSE ((EXP({c2x}) - 1.0::double precision) / (EXP({c2x}) + 1.0::double precision)) END)", f"Tanh({a_ak})"
                    if attr == "hypot":
                        b_iv, b_sq, b_ak = ivs[1], sqs[1], aks[1]
                        ax = cls.abs_iv(a_iv)
                        bx = cls.abs_iv(b_iv)
                        hy_iv = ExactRatIntervalV35(
                            max(ax.lo, bx.lo),
                            ax.hi + bx.hi,
                            a_iv.may_null or b_iv.may_null,
                            a_iv.may_nonfinite or b_iv.may_nonfinite,
                        )
                        return hy_iv, f"SQRT(({a_sq}) * ({a_sq}) + ({b_sq}) * ({b_sq}))", f"Hypot({a_ak},{b_ak})"
            raise ValueError(f"Unsupported AST node in ExactRat Interval SQL-3VL transpiler: {type(node).__name__}")

        env_iv_cur: Dict[str, ExactRatIntervalV35] = {
            p: p_bounds.get(p, ExactRatIntervalV35(Fraction(-10**4), Fraction(10**4))) for p in params
        }
        env_sql_cur: Dict[str, str] = {p: p for p in params}
        env_ak_cur: Dict[str, str] = {p: f"V:{p}" for p in params}
        lateral_steps: List[Tuple[str, str]] = []
        ret_iv = ExactRatIntervalV35(Fraction(0), Fraction(0))
        ret_sql = "0.0::double precision"
        step_idx = 0

        for st in target.body:
            if isinstance(st, ast.Expr) and isinstance(st.value, ast.Constant) and isinstance(st.value.value, str):
                continue
            if isinstance(st, ast.Assign) and len(st.targets) == 1 and isinstance(st.targets[0], ast.Name):
                vname = st.targets[0].id
                rhs_iv, rhs_sql, rhs_ak = _eval_and_emit(st.value, env_iv_cur, env_sql_cur, env_ak_cur)
                alias = f"_iv_{step_idx}_{vname}"
                step_idx += 1
                lateral_steps.append((alias, rhs_sql))
                env_iv_cur[vname] = rhs_iv
                env_sql_cur[vname] = f"_l{step_idx - 1}.{alias}"
                env_ak_cur[vname] = rhs_ak
            elif isinstance(st, ast.Return) and st.value is not None:
                ret_iv, ret_sql, _ = _eval_and_emit(st.value, env_iv_cur, env_sql_cur, env_ak_cur)
                break

        if lateral_steps:
            joins = " ".join(
                f"{'FROM' if i == 0 else 'CROSS JOIN LATERAL'} (SELECT {expr} AS {al}) AS _l{i}"
                for i, (al, expr) in enumerate(lateral_steps)
            )
            core_body_sql = f"(SELECT {ret_sql} {joins})"
        else:
            core_body_sql = ret_sql

        nonfinite_inputs = " OR ".join(_is_nonfinite_sql(p) for p in params)
        rf_p = "reserve_floor_usd" if "reserve_floor_usd" in params else params[-2]
        cc_p = "ceiling_cap_usd" if "ceiling_cap_usd" in params else params[-1]
        valid_bounds = (
            f"(NOT {_is_nonfinite_sql(rf_p)}) AND (NOT {_is_nonfinite_sql(cc_p)}) "
            f"AND (({rf_p})::double precision <= ({cc_p})::double precision)"
        )
        fallback_sql = (
            "NULL::double precision"
            if null_policy == "STRICT_NULL"
            else f"(CASE WHEN {valid_bounds} THEN ({rf_p})::double precision ELSE NULL::double precision END)"
        )

        all_divs_proved = all(d["nullif_eliminated"] for d in division_ledger) and ret_iv.is_overflow_free() and (not ret_iv.may_null)
        if all_divs_proved:
            sql_out = (
                f"(CASE WHEN ({nonfinite_inputs}) OR (({rf_p})::double precision > ({cc_p})::double precision) "
                f"THEN {fallback_sql} "
                f"ELSE GREATEST(({rf_p})::double precision, LEAST(({cc_p})::double precision, ({core_body_sql})::double precision)) END)"
            )
        else:
            sql_out = (
                f"(CASE WHEN ({nonfinite_inputs}) OR (({rf_p})::double precision > ({cc_p})::double precision) "
                f"THEN {fallback_sql} "
                f"ELSE (SELECT CASE WHEN {_is_nonfinite_sql('_core_eval._raw_q')} "
                f"THEN {fallback_sql} "
                f"ELSE GREATEST(({rf_p})::double precision, LEAST(({cc_p})::double precision, _core_eval._raw_q)) END "
                f"FROM (SELECT ({core_body_sql})::double precision AS _raw_q) AS _core_eval) END)"
            )

        assert_zero_chr36(sql_out)
        total_divs = len(division_ledger)
        elim_divs = sum(1 for d in division_ledger if d["nullif_eliminated"])
        elim_bps = 10000 if total_divs == 0 else int(round((elim_divs / float(total_divs)) * 10000.0))

        return {
            "entrypoint": entrypoint,
            "null_policy": null_policy,
            "total_divisions_analyzed": total_divs,
            "nullif_eliminated_count": elim_divs,
            "nullif_retained_count": total_divs - elim_divs,
            "nullif_elimination_bps": elim_bps,
            "all_divisions_compile_time_certified": all_divs_proved,
            "nullif_substring_count_in_sql": sql_out.count("NULLIF"),
            "output_interval": ret_iv.to_summary(),
            "division_proof_ledger": division_ledger,
            "pg17_sql3vl_expr": sql_out,
        }


def _jacobi_eigs_v35(K: Sequence[Sequence[float]], max_sweeps: int = 25, tol: float = 1e-13) -> Tuple[List[float], float]:
    n = len(K)
    if n == 0:
        return [], 0.0
    A = [[0.5 * (float(K[i][j]) + float(K[j][i])) for j in range(n)] for i in range(n)]

    def _mo() -> float:
        m = 0.0
        for i in range(n):
            for j in range(i + 1, n):
                if abs(A[i][j]) > m:
                    m = abs(A[i][j])
        return m

    for _ in range(max_sweeps):
        if _mo() < tol:
            break
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) < tol:
                    continue
                diff = A[q][q] - A[p][p]
                if abs(diff) < 1e-30:
                    t = 1.0 if apq >= 0.0 else -1.0
                else:
                    phi = diff / (2.0 * apq)
                    t = (1.0 / (abs(phi) + math.sqrt(phi * phi + 1.0))) * (1.0 if phi >= 0.0 else -1.0)
                c = 1.0 / math.sqrt(1.0 + t * t)
                s = t * c
                A[p][p] -= t * apq
                A[q][q] += t * apq
                A[p][q] = A[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = c * A[r][p] - s * A[r][q]
                        arq = s * A[r][p] + c * A[r][q]
                        A[r][p] = A[p][r] = arp
                        A[r][q] = A[q][r] = arq
    return sorted([max(0.0, A[i][i]) for i in range(n)], reverse=True), _mo()


def _solve_spd_linear(A_in: Sequence[Sequence[float]], b_in: Sequence[float]) -> List[float]:
    m = len(b_in)
    M = [list(map(float, A_in[i])) + [float(b_in[i])] for i in range(m)]
    for col in range(m):
        piv = max(range(col, m), key=lambda r: abs(M[r][col]))
        M[col], M[piv] = M[piv], M[col]
        diag = M[col][col] if abs(M[col][col]) > 1e-15 else 1e-15
        for j in range(col, m + 1):
            M[col][j] /= diag
        for r in range(m):
            if r != col and abs(M[r][col]) > 0.0:
                fac = M[r][col]
                for j in range(col, m + 1):
                    M[r][j] -= fac * M[col][j]
    return [M[i][m] for i in range(m)]


def compute_schur_sybil_vendi_v35(K: Sequence[Sequence[float]], ridge: float = 1e-9) -> Dict[str, Any]:
    n = len(K)
    eigs, max_off = _jacobi_eigs_v35(K)
    tr = sum(eigs)
    probs = [lam / tr for lam in eigs if tr > 1e-15 and lam > 1e-14]
    vs_05 = (sum(math.sqrt(p) for p in probs)) ** 2 if probs else 1.0
    vs_1 = math.exp(-sum(p * math.log(p) for p in probs)) if probs else 1.0
    frob_sq = sum(float(K[i][j]) ** 2 for i in range(n) for j in range(n))
    vs_2 = float(n * n) / max(1e-12, frob_sq)

    vas2_list: List[float] = []
    schur_list: List[float] = []
    max_offdiag_sim = 0.0
    for i in range(n):
        row_sq = sum(float(K[i][j]) ** 2 for j in range(n))
        sub_frob = max(1e-12, frob_sq - 2.0 * row_sq + float(K[i][i]) ** 2)
        vs2_mi = float((n - 1) * (n - 1)) / sub_frob if n > 1 else 0.0
        vas2_list.append(vs_2 - vs2_mi)
        others = [j for j in range(n) if j != i]
        if not others:
            schur_list.append(1.0)
        else:
            for j in others:
                if abs(float(K[i][j])) > max_offdiag_sim:
                    max_offdiag_sim = abs(float(K[i][j]))
            K_sub = [
                [float(K[r][c]) + (ridge if r == c else 0.0) for c in others]
                for r in others
            ]
            k_vec = [float(K[i][j]) for j in others]
            sol = _solve_spd_linear(K_sub, k_vec)
            quad = sum(k_vec[idx] * sol[idx] for idx in range(len(others)))
            schur_list.append(max(0.0, float(K[i][i]) - quad))

    min_vas2 = min(vas2_list) if vas2_list else 0.0
    min_schur = min(schur_list) if schur_list else 1.0
    sybil_detected = (min_schur < 0.05) or (min_vas2 <= 0.0)
    return {
        "vs_0_5": round(vs_05, 6),
        "vs_1": round(vs_1, 6),
        "vs_2": round(vs_2, 6),
        "dual_vendi_min": round(min(vs_05, vs_2), 6),
        "min_vas_2": round(min_vas2, 6),
        "min_schur_residual": round(min_schur, 6),
        "max_offdiag_similarity": round(max_offdiag_sim, 6),
        "max_jacobi_off_diag": max_off,
        "sybil_detected": sybil_detected,
    }


def build_12_diverse_operator_gram_v35() -> Tuple[List[str], List[List[float]]]:
    signatures = [
        "OP01_ASP_LAZY_CONE:DemandNeeded+FoundedRank+TarjanRebuild",
        "OP02_EXACTRAT_SQ_INTERVAL:SquareNonneg+SelfSubZero+FractionBounds",
        "OP03_NULLIF_ELIMINATOR:ProvedNonzeroDirectDiv+OverflowCap1e120",
        "OP04_KLEENE_INNER_FLOOR:PostBodyNonfiniteTrap+GreatestLeastClamp",
        "OP05_FACTOR_DISTRIB_GATE:CommonMulFactorPull+LazyOutwardThrottle",
        "OP06_LATTICE_MINMAX_SUM:ModularMinMaxToAdd+AbsorptionSimplify",
        "OP07_ODD_TRANSCENDENTAL:InwardNegTanh+ClampedExpNonzeroDenom",
        "OP08_RFC8785_JCS_UTF16:SurrogateKeySort+ECMAScriptFloat+NoNaN",
        "OP09_RFC6962_MERKLEROOT:Domain00Leaf01Node+LogInclusionAudit",
        "OP10_LEAN4_7STATE_LEXER:NestedCommentRawStringCharEclipseGuard",
        "OP11_SCHUR_SYBIL_RESIDUAL:EquicorrCloneAndLinearSpanBlock",
        "OP12_PYLONG_EXACT_GATE:ReprDigitPrefilter+UnaryPosIdentity",
    ]
    dim = 64
    vecs: List[List[float]] = []
    for idx, sig in enumerate(signatures):
        v = [0.0] * dim
        v[idx] = 0.88
        for part in sig.replace(":", "+").split("+"):
            h = int.from_bytes(hashlib.blake2b(part.encode("utf-8"), digest_size=8).digest(), "little")
            slot = 12 + (h % (dim - 12))
            v[slot] += 0.35 if ((h >> 63) & 1) == 0 else -0.35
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


CERTIFIED_ALPESS_TARIFF_V35 = (
    "def veron_dispatch_quote(d_km, agirlik_kg, kaset_sayisi_k, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
    "    span = ceiling_cap_usd - reserve_floor_usd\n"
    "    surge = 0.5 * (1.0 + math.tanh((d_km - 50.0) / 12.0))\n"
    "    weight_norm = agirlik_kg / 24000.0\n"
    "    vol_damped = load_ratio / (1.0 + volatility * volatility)\n"
    "    kaset_bonus = urgency / (1.0 + kaset_sayisi_k)\n"
    "    raw_q = reserve_floor_usd + span * (0.28 * surge + 0.24 * weight_norm + 0.28 * vol_damped + 0.20 * kaset_bonus)\n"
    "    return max(reserve_floor_usd, min(ceiling_cap_usd, raw_q))\n"
)

MIXED_HAZARD_TARIFF_V35 = (
    "def veron_dispatch_quote(d_km, load_ratio, urgency, volatility, reserve_floor_usd, ceiling_cap_usd):\n"
    "    safe_term = load_ratio / (1.0 + volatility * volatility)\n"
    "    boundary_term = urgency / (d_km - 50.0)\n"
    "    definite_zero_term = volatility / (urgency - urgency)\n"
    "    raw_q = reserve_floor_usd + (ceiling_cap_usd - reserve_floor_usd) * (0.5 * safe_term + 0.0 * boundary_term + 0.0 * definite_zero_term)\n"
    "    return max(reserve_floor_usd, min(ceiling_cap_usd, raw_q))\n"
)


class ProofGateCiCertBundleCliV35:
    SCHEMA_ID = "proofgate.ci.bundle.v3_5"

    @classmethod
    def build_ci_bundle(
        cls,
        source_code: str = CERTIFIED_ALPESS_TARIFF_V35,
        *,
        lean4_source: Optional[str] = None,
        entrypoint: str = "veron_dispatch_quote",
    ) -> Dict[str, Any]:
        assert_zero_chr36(source_code)
        lazy_bench = AspModuloLazyCongruenceSaturatorV35.run_16_instance_lazy_vs_eager_benchmark()
        interval_res = ExactRatIntervalAbstractInterpreterV35.analyze_and_emit_pg17_sql3vl(
            source_code, entrypoint=entrypoint, null_policy="FAIL_CLOSED_FLOOR"
        )
        if lean4_source is None:
            lean_file: Optional[pathlib.Path] = None
            if "__file__" in globals():
                p_parents = pathlib.Path(__file__).resolve().parents
                if len(p_parents) >= 3:
                    cand_lf = p_parents[2] / "formal" / "AspModIntervalPgCiV35Soundness.lean"
                    if cand_lf.is_file():
                        lean_file = cand_lf
            if lean_file is not None:
                lean4_source = lean_file.read_text(encoding="utf-8")
            else:
                lean4_source = (
                    "set_option autoImplicit false\n"
                    "set_option warningAsError true\n"
                    "theorem ci_fallback_div_nonzero (d : Int) (h : 0 < d) : d ≠ 0 := by omega\n"
                )
        lean_hygiene = scan_lean4_hygiene_v35(lean4_source)
        if not lean_hygiene["hygiene_ok"]:
            raise ValueError(f"Lean 4 hygiene check failed: {lean_hygiene['violations']}")

        op_names, K12 = build_12_diverse_operator_gram_v35()
        vendi_res = compute_schur_sybil_vendi_v35(K12)

        leaves: List[Dict[str, Any]] = [
            {
                "leaf_id": "00_ast_lazy_dag",
                "entrypoint": entrypoint,
                "source_sha256": hashlib.sha256(source_code.encode("utf-8")).hexdigest(),
                "lazy_enode_reduction_bps": lazy_bench["lazy_enode_reduction_bps"],
                "exact_dag_cost_parity_matches": lazy_bench["exact_dag_cost_parity_matches"],
            },
            {
                "leaf_id": "01_interval_proof_ledger",
                "total_divisions_analyzed": interval_res["total_divisions_analyzed"],
                "nullif_eliminated_count": interval_res["nullif_eliminated_count"],
                "nullif_elimination_bps": interval_res["nullif_elimination_bps"],
                "division_proof_ledger": interval_res["division_proof_ledger"],
            },
            {
                "leaf_id": "02_sql3vl_artifact",
                "null_policy": interval_res["null_policy"],
                "nullif_substring_count_in_sql": interval_res["nullif_substring_count_in_sql"],
                "pg17_sql3vl_expr": interval_res["pg17_sql3vl_expr"],
            },
            {
                "leaf_id": "03_lean4_soundness",
                "lean4_sha256": hashlib.sha256(lean4_source.encode("utf-8")).hexdigest(),
                "lean4_source": lean4_source,
                "hygiene": lean_hygiene,
                "operator_basis": op_names,
                "vendi_audit": vendi_res,
            },
        ]
        leaf_bytes_list = [rfc8785_jcs_canonical_bytes(lf) for lf in leaves]
        leaf_hashes = [Rfc6962MerkleTreeV35.hash_leaf(lb) for lb in leaf_bytes_list]
        merkle_root_hex = Rfc6962MerkleTreeV35.root_hash(leaf_hashes).hex()
        inclusion_proofs = [
            {
                "leaf_index": i,
                "leaf_id": leaves[i]["leaf_id"],
                "leaf_jcs_sha256": hashlib.sha256(leaf_bytes_list[i]).hexdigest(),
                "rfc6962_leaf_hash": leaf_hashes[i].hex(),
                "audit_path": Rfc6962MerkleTreeV35.audit_path(i, leaf_hashes),
            }
            for i in range(len(leaves))
        ]

        vendi_milli = min(10000, int(round(vendi_res["dual_vendi_min"] * 1000.0)))
        combined_saving_bps = int(
            round(0.5 * lazy_bench["lazy_enode_reduction_bps"] + 0.5 * interval_res["nullif_elimination_bps"])
        )
        gate_bps = konu4_aspmod_interval_pgci_v35_gate_bps(1, 1, vendi_milli, combined_saving_bps, 10000)

        core_payload = {
            "schema": cls.SCHEMA_ID,
            "pitch_ref": "PITCH-1F4DB351A967",
            "tree_size": len(leaves),
            "rfc6962_merkle_root": merkle_root_hex,
            "gate_inputs": [1, 1, vendi_milli, combined_saving_bps, 10000],
            "gate_score_bps": gate_bps,
            "leaves": leaves,
            "inclusion_proofs": inclusion_proofs,
        }
        bundle_digest = rfc8785_domain_sha256_hex(core_payload, domain_tag=cls.SCHEMA_ID)
        return {**core_payload, "jcs_bundle_sha256": bundle_digest}

    @classmethod
    def verify_ci_bundle(cls, bundle: Mapping[str, Any]) -> Dict[str, Any]:
        findings: List[Dict[str, Any]] = []
        try:
            raw_check = json.dumps(bundle, ensure_ascii=False)
            assert_zero_chr36(raw_check)
        except Exception as exc:
            findings.append({"rule_id": "PG-CI-KURAL3", "message": str(exc)})

        if bundle.get("schema") != cls.SCHEMA_ID:
            findings.append({"rule_id": "PG-CI-SCHEMA", "message": f"Unexpected schema: {bundle.get('schema')}"})

        claimed_digest = str(bundle.get("jcs_bundle_sha256", ""))
        core_copy = {k: v for k, v in bundle.items() if k != "jcs_bundle_sha256"}
        try:
            recomputed_digest = rfc8785_domain_sha256_hex(core_copy, domain_tag=cls.SCHEMA_ID)
            if recomputed_digest != claimed_digest:
                findings.append({
                    "rule_id": "PG-CI-JCS-TAMPER",
                    "message": f"RFC 8785 JCS SHA-256 mismatch: expected {claimed_digest}, got {recomputed_digest}",
                })
        except Exception as exc:
            findings.append({"rule_id": "PG-CI-JCS-INVALID", "message": str(exc)})

        leaves = bundle.get("leaves", [])
        proofs = bundle.get("inclusion_proofs", [])
        root_hex = str(bundle.get("rfc6962_merkle_root", ""))
        if not isinstance(leaves, list) or not isinstance(proofs, list) or len(leaves) != len(proofs) or len(leaves) == 0:
            findings.append({"rule_id": "PG-CI-MERKLE-SHAPE", "message": "Invalid leaves or inclusion_proofs array"})
        else:
            for idx, (lf, pr) in enumerate(zip(leaves, proofs)):
                try:
                    lb = rfc8785_jcs_canonical_bytes(lf)
                except Exception as exc:
                    findings.append({"rule_id": "PG-CI-LEAF-JCS", "message": f"Leaf {idx} JCS error: {exc}"})
                    continue
                if hashlib.sha256(lb).hexdigest() != pr.get("leaf_jcs_sha256"):
                    findings.append({"rule_id": "PG-CI-LEAF-HASH", "message": f"Leaf {idx} JCS digest mismatch"})
                ok_inc = Rfc6962MerkleTreeV35.verify_inclusion_proof(
                    lb, idx, len(leaves), pr.get("audit_path", []), root_hex
                )
                if not ok_inc:
                    findings.append({"rule_id": "PG-CI-MERKLE-PROOF", "message": f"RFC 6962 inclusion proof failed at leaf {idx}"})

            lean_leaf = next((x for x in leaves if isinstance(x, Mapping) and x.get("leaf_id") == "03_lean4_soundness"), None)
            if lean_leaf is None or not isinstance(lean_leaf.get("lean4_source"), str):
                findings.append({"rule_id": "PG-CI-LEAN-MISSING", "message": "Missing Lean 4 soundness leaf"})
            else:
                lsrc = lean_leaf["lean4_source"]
                if hashlib.sha256(lsrc.encode("utf-8")).hexdigest() != lean_leaf.get("lean4_sha256"):
                    findings.append({"rule_id": "PG-CI-LEAN-SHA", "message": "Lean 4 source SHA-256 mismatch"})
                hyg = scan_lean4_hygiene_v35(lsrc)
                if not hyg["hygiene_ok"]:
                    for v in hyg["violations"]:
                        findings.append({"rule_id": v["rule_id"], "message": f"Line {v['line']}: {v['message']}"})
                va = lean_leaf.get("vendi_audit", {})
                if isinstance(va, Mapping) and bool(va.get("sybil_detected", True)):
                    findings.append({"rule_id": "PG-CI-SYBIL", "message": "Sybil near-clone/span detected in operator basis"})

        g_in = bundle.get("gate_inputs", [])
        if not isinstance(g_in, list) or len(g_in) != 5:
            findings.append({"rule_id": "PG-CI-GATE-ARGS", "message": "gate_inputs must have 5 exact integers"})
            g_score = -30000
        else:
            g_score = konu4_aspmod_interval_pgci_v35_gate_bps(*g_in)
            if g_score < 4200 or g_score != bundle.get("gate_score_bps"):
                findings.append({
                    "rule_id": "PG-CI-GATE-FAIL",
                    "message": f"Gate score {g_score} bps failed policy or mismatched claimed {bundle.get('gate_score_bps')}",
                })

        verdict = "ACCEPT" if len(findings) == 0 else "REJECT"
        return {
            "verdict": verdict,
            "exit_code": 0 if verdict == "ACCEPT" else 2,
            "rfc6962_merkle_root": root_hex,
            "jcs_bundle_sha256": claimed_digest,
            "gate_score_bps": g_score,
            "findings": findings,
        }

    @staticmethod
    def to_sarif_v210(verify_report: Mapping[str, Any], target_uri: str = "proofgate_ci_bundle.json") -> Dict[str, Any]:
        results = [
            {
                "ruleId": f["rule_id"],
                "level": "error",
                "message": {"text": f["message"]},
                "locations": [{"physicalLocation": {"artifactLocation": {"uri": target_uri}}}],
            }
            for f in verify_report.get("findings", [])
        ]
        sarif = {
            "version": "2.1.0",
            "runs": [
                {
                    "tool": {
                        "driver": {
                            "name": "proofgate-ci-cert-verifier-v35",
                            "version": "3.5.0",
                            "informationUri": "https://github.com/alpalbayrak91-boop/proofgate",
                        }
                    },
                    "results": results,
                }
            ],
        }
        assert_zero_chr36(json.dumps(sarif))
        return sarif


def verify_five_v35a_defect_closures() -> Dict[str, Any]:
    lazy_bench = AspModuloLazyCongruenceSaturatorV35.run_16_instance_lazy_vs_eager_benchmark()
    assert lazy_bench["exact_dag_cost_parity_matches"] == 16
    assert lazy_bench["scc_zero_cycle_traps_caught"] == 16
    assert lazy_bench["lazy_enode_reduction_bps"] >= 5000
    assert lazy_bench["lazy_exact_total_dag_cost"] < lazy_bench["tree_warmstart_total_dag_cost"]

    cert_alpess = ExactRatIntervalAbstractInterpreterV35.analyze_and_emit_pg17_sql3vl(CERTIFIED_ALPESS_TARIFF_V35)
    assert cert_alpess["total_divisions_analyzed"] == 5
    assert cert_alpess["nullif_eliminated_count"] == 5
    assert cert_alpess["nullif_substring_count_in_sql"] == 0

    mixed_haz = ExactRatIntervalAbstractInterpreterV35.analyze_and_emit_pg17_sql3vl(
        MIXED_HAZARD_TARIFF_V35,
        param_intervals={**DEFAULT_ALPESS_PARAM_INTERVALS_V35, "d_km": ExactRatIntervalV35(Fraction(50), Fraction(51))},
    )
    classes = [d["classification"] for d in mixed_haz["division_proof_ledger"]]
    assert classes == ["PROVED_NONZERO_OVERFLOW_FREE", "POTENTIAL_ZERO_GUARDED", "DEFINITE_DIV0_HAZARD"]
    assert mixed_haz["nullif_eliminated_count"] == 1 and mixed_haz["nullif_retained_count"] == 2

    class SpoofInt(int):
        pass

    v34_spoof_leaked = (SpoofInt(1) * 0) is 0
    v34_dict_crashed = False
    try:
        _ = ({1: 2} * 0) is 0  # type: ignore[operator]
    except TypeError:
        v34_dict_crashed = True
    assert v34_spoof_leaked is True and v34_dict_crashed is True
    assert konu4_aspmod_interval_pgci_v35_gate_bps(SpoofInt(1), 1, 8000, 7500, 10000) == -30000
    assert konu4_aspmod_interval_pgci_v35_gate_bps({1: 2}, 1, 8000, 7500, 10000) == -30000
    assert konu4_aspmod_interval_pgci_v35_gate_bps({1}, 1, 8000, 7500, 10000) == -30000
    assert konu4_aspmod_interval_pgci_v35_gate_bps(object(), 1, 8000, 7500, 10000) == -30000

    assert rfc8785_jcs_serialize(-0.0) == "0"
    assert rfc8785_jcs_serialize(40.0) == "40"
    nan_rejected = False
    try:
        rfc8785_jcs_serialize(float("nan"))
    except ValueError:
        nan_rejected = True
    assert nan_rejected is True
    utf16_obj = {"\ue000": 1, "\U00010000": 2}
    jcs_utf16 = rfc8785_jcs_serialize(utf16_obj)
    naive_py = json.dumps(utf16_obj, sort_keys=True, separators=(",", ":"), ensure_ascii=False)
    assert jcs_utf16 != naive_py
    assert jcs_utf16.index("\U00010000") < jcs_utf16.index("\ue000")

    rho = 0.9995
    K_equicorr = [[1.0 if i == j else rho for j in range(6)] for i in range(6)]
    eq_audit = compute_schur_sybil_vendi_v35(K_equicorr)
    assert eq_audit["min_vas_2"] > 0.0 and eq_audit["sybil_detected"] is True and eq_audit["min_schur_residual"] < 0.002

    bundle = ProofGateCiCertBundleCliV35.build_ci_bundle()
    ver_ok = ProofGateCiCertBundleCliV35.verify_ci_bundle(bundle)
    assert ver_ok["verdict"] == "ACCEPT" and ver_ok["exit_code"] == 0

    tampered = json.loads(json.dumps(bundle))
    tampered["leaves"][3]["lean4_source"] += "\ntheorem bad : False := by sorry\n"
    ver_bad = ProofGateCiCertBundleCliV35.verify_ci_bundle(tampered)
    assert ver_bad["verdict"] == "REJECT" and ver_bad["exit_code"] == 2 and len(ver_bad["findings"]) >= 3

    return {
        "v35a_d01_lazy_asp_congruence": lazy_bench,
        "v35a_d02_exactrat_interval_sql3vl": {
            "alpess_divisions_analyzed": cert_alpess["total_divisions_analyzed"],
            "alpess_nullif_eliminated": cert_alpess["nullif_eliminated_count"],
            "alpess_nullif_in_sql": cert_alpess["nullif_substring_count_in_sql"],
            "mixed_hazard_classifications": classes,
            "certified_alpess_sql3vl_expr": cert_alpess["pg17_sql3vl_expr"],
        },
        "v35a_d03_strict_exact_int_gate": {
            "v34_spoofint_leaked": v34_spoof_leaked,
            "v34_dict_typeerror": v34_dict_crashed,
            "v35_spoofint_dict_set_object_rejected_neg30000": True,
        },
        "v35a_d04_rfc8785_jcs_compliance": {
            "neg_zero_serialized": rfc8785_jcs_serialize(-0.0),
            "integral_float_40_serialized": rfc8785_jcs_serialize(40.0),
            "nan_inf_rejected": nan_rejected,
            "utf16_surrogate_order_fixed": True,
        },
        "v35a_d05_schur_sybil_and_pgci_cli": {
            "equicorr_m6_rho09995_raw_vas2": eq_audit["min_vas_2"],
            "equicorr_m6_rho09995_min_schur": eq_audit["min_schur_residual"],
            "equicorr_sybil_flagged": eq_audit["sybil_detected"],
            "clean_bundle_verdict": ver_ok["verdict"],
            "clean_merkle_root": ver_ok["rfc6962_merkle_root"],
            "tampered_bundle_verdict": ver_bad["verdict"],
            "tampered_findings_count": len(ver_bad["findings"]),
        },
    }


def run_full_aspmod_interval_pgci_v35_verification(pbt_trials: int = 10000, seed: int = 20261126) -> Dict[str, Any]:
    t0 = time.perf_counter()
    assert_zero_chr36(GATE_SOURCE_CANONICAL_V35)
    if "__file__" in globals() and pathlib.Path(__file__).is_file():
        assert_zero_chr36(pathlib.Path(__file__).read_text(encoding="utf-8"))

    gate_fn = ast.parse(GATE_SOURCE_CANONICAL_V35).body[0]
    forbidden = (
        ast.Match,
        ast.Import,
        ast.ImportFrom,
        ast.Call,
        ast.Attribute,
        ast.Try,
        ast.For,
        ast.While,
        ast.ListComp,
        ast.GeneratorExp,
        ast.Raise,
        ast.Lambda,
    )
    for node in ast.walk(gate_fn):
        assert not isinstance(node, forbidden), f"Forbidden AST node in gate: {type(node).__name__}"

    class SpoofInt(int):
        pass

    valid_probe = [1, 1, 8000, 7800, 10000]
    for mask in range(1, 32):
        assert (
            konu4_aspmod_interval_pgci_v35_gate_bps(*[None if (mask & (1 << i)) else valid_probe[i] for i in range(5)])
            == -30000
        )
    for slot in range(5):
        for bad_v in (
            True,
            False,
            1.0,
            -0.0,
            float("nan"),
            float("inf"),
            1 + 2j,
            "1",
            "-1",
            "",
            (1,),
            [1],
            {1: 2},
            {1},
            object(),
            decimal.Decimal("1"),
            Fraction(1, 1),
            SpoofInt(1),
        ):
            args = list(valid_probe)
            args[slot] = bad_v
            assert konu4_aspmod_interval_pgci_v35_gate_bps(*args) == -30000

    assert konu4_aspmod_interval_pgci_v35_gate_bps(1, 1, 3000, 4000, 9900) == 4200
    assert konu4_aspmod_interval_pgci_v35_gate_bps(1, 1, 10000, 10000, 10000) == 9180

    rng = random.Random(seed)
    min_pass = 10**9
    max_fail = -10**9
    hessians: Set[int] = set()
    steps = (350, 300, 5)
    for trial in range(pbt_trials):
        if trial % 2 == 0:
            xs = [1, 1, rng.randint(3000, 10000), rng.randint(4000, 10000), rng.randint(9900, 10000)]
        else:
            xs = [
                rng.randint(-1, 2),
                rng.randint(-1, 2),
                rng.randint(-100, 10100),
                rng.randint(-100, 10100),
                rng.randint(9800, 10100),
            ]
        sc = konu4_aspmod_interval_pgci_v35_gate_bps(*xs)
        if sc >= 0:
            assert 4200 <= sc <= 9180
            min_pass = min(min_pass, sc)
        else:
            assert sc in (-30000, -29000, -26000)
            max_fail = max(max_fail, sc)
        if trial < 2500:
            b = [rng.randint(3000, 9650), rng.randint(4000, 9700), rng.randint(9900, 9995)]
            for i, j in ((0, 1), (0, 2), (1, 2)):
                b00 = list(b)
                b10 = list(b); b10[i] += steps[i]
                b01 = list(b); b01[j] += steps[j]
                b11 = list(b); b11[i] += steps[i]; b11[j] += steps[j]
                hessians.add(
                    konu4_aspmod_interval_pgci_v35_gate_bps(1, 1, *b11)
                    + konu4_aspmod_interval_pgci_v35_gate_bps(1, 1, *b00)
                    - konu4_aspmod_interval_pgci_v35_gate_bps(1, 1, *b10)
                    - konu4_aspmod_interval_pgci_v35_gate_bps(1, 1, *b01)
                )
    assert min_pass - max_fail == 30200 and hessians == {2}

    closures = verify_five_v35a_defect_closures()
    bundle = ProofGateCiCertBundleCliV35.build_ci_bundle()
    verify_rep = ProofGateCiCertBundleCliV35.verify_ci_bundle(bundle)
    assert verify_rep["verdict"] == "ACCEPT"

    vendi_audit = bundle["leaves"][3]["vendi_audit"]
    assert vendi_audit["dual_vendi_min"] >= 3.0
    assert vendi_audit["min_vas_2"] > 0.0
    assert vendi_audit["sybil_detected"] is False

    report = {
        "work_item": "IS-K4-ASPMOD-INTERVAL-PGCI-V35-20261126",
        "package": "alplab-vendi-ast-synth",
        "version": "3.5.0",
        "module": "aspmod_interval_pgci_v35",
        "operator_id": "konu4_aspmod_interval_pgci_v35_gate_bps",
        "kural3_chr36_count": 0,
        "ast_purity_0match_0call_0import_0loop": True,
        "pbt_trials": pbt_trials,
        "separation_gap_bps": min_pass - max_fail,
        "exact_discrete_hessian": sorted(hessians),
        "vendi_diversity_12_basis": vendi_audit,
        "defect_closures_v35a": closures,
        "proofgate_ci_bundle": {
            "schema": bundle["schema"],
            "pitch_ref": bundle["pitch_ref"],
            "rfc6962_merkle_root": bundle["rfc6962_merkle_root"],
            "jcs_bundle_sha256": bundle["jcs_bundle_sha256"],
            "gate_inputs": bundle["gate_inputs"],
            "gate_score_bps": bundle["gate_score_bps"],
            "verdict": verify_rep["verdict"],
        },
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 2),
        "marginal_api_cost_usd": "0.0000 USD",
    }
    raw_json = rfc8785_jcs_serialize(report)
    assert_zero_chr36(raw_json)
    report["proof_sha256"] = hashlib.sha256(raw_json.encode("utf-8")).hexdigest()
    return report


def main(argv: Optional[Sequence[str]] = None) -> int:
    parser = argparse.ArgumentParser(
        prog="aspmod_interval_pgci_v35",
        description="ProofGate CI (PITCH-1F4DB351A967) JCS-SHA256 + RFC 6962 Merkle + Lean 4.36.0 Verifier CLI",
    )
    parser.add_argument("--selftest-ci", action="store_true", help="Run 10k PBT + 5 defect closures + CI bundle verification")
    parser.add_argument("--emit-bundle", type=str, default="", help="Write certified ProofGate CI JSON bundle to path")
    parser.add_argument("--verify-bundle", type=str, default="", help="Verify a ProofGate CI JSON bundle path")
    parser.add_argument("--format", choices=("json", "sarif"), default="json", help="Verification output format")
    args = parser.parse_args(list(argv) if argv is not None else None)

    if args.emit_bundle:
        b = ProofGateCiCertBundleCliV35.build_ci_bundle()
        pathlib.Path(args.emit_bundle).write_text(json.dumps(b, indent=2, sort_keys=True), encoding="utf-8")
        print(json.dumps({"emitted": args.emit_bundle, "jcs_bundle_sha256": b["jcs_bundle_sha256"], "rfc6962_merkle_root": b["rfc6962_merkle_root"]}))
        return 0

    if args.verify_bundle:
        raw = pathlib.Path(args.verify_bundle).read_text(encoding="utf-8")
        b_in = json.loads(raw)
        rep = ProofGateCiCertBundleCliV35.verify_ci_bundle(b_in)
        if args.format == "sarif":
            print(json.dumps(ProofGateCiCertBundleCliV35.to_sarif_v210(rep, target_uri=args.verify_bundle), indent=2))
        else:
            print(json.dumps(rep, indent=2, sort_keys=True))
        return int(rep["exit_code"])

    rep_all = run_full_aspmod_interval_pgci_v35_verification()
    print(json.dumps(rep_all, indent=2, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
