#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""alplab-vendi-ast-synth v3.5.0 Core: RFC 8785 JCS, RFC 6962 Merkle, Schur-Complement Quality-Weighted
Vendi Spectrum, ASP Modulo Congruence Demand-Driven Lazy Extractor, and Exact-Rational Interval Domain.
Work Item: IS-K4-LAZYASP-EXACTRAT-PGCI-V35-20261126 | KURAL-3 compliant: 0 chr(36), USD only.
"""
from __future__ import annotations

import ast
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import math
import pathlib
import sys
from typing import Any, Dict, List, Mapping, Optional, Sequence, Set, Tuple

try:
    if __package__:
        from . import dagbb_kbc_pcat_v34 as _v34
    else:
        _here = pathlib.Path(__file__).resolve().parent
        if str(_here) not in sys.path:
            sys.path.insert(0, str(_here))
        import dagbb_kbc_pcat_v34 as _v34  # type: ignore
except Exception:
    _v34 = None


def _check_no_chr36(text: str) -> None:
    if chr(36) in text:
        raise ValueError("KURAL-3 violation: literal ASCII 36 detected.")


def _rfc8785_format_float(val: float) -> str:
    """Strict RFC 8785 Section 3.2.2.3 (ECMAScript Number::toString) serializer."""
    if not math.isfinite(val):
        raise ValueError("RFC 8785 violation: NaN and Infinity are forbidden in I-JSON / JCS.")
    if val == 0.0:
        return "0"
    sign = "-" if val < 0.0 else ""
    av = abs(val)
    s_repr = repr(av)
    if "e" in s_repr or "E" in s_repr:
        mant_s, exp_s = s_repr.lower().split("e")
        digits = mant_s.replace(".", "")
        exp10 = int(exp_s)
    else:
        if "." in s_repr:
            int_p, frac_p = s_repr.split(".")
            frac_p = frac_p.rstrip("0")
            if int_p == "0":
                nz = len(frac_p) - len(frac_p.lstrip("0"))
                digits = frac_p.lstrip("0")
                exp10 = -(nz + 1)
            else:
                digits = (int_p + frac_p).rstrip("0") or "0"
                exp10 = len(int_p) - 1
        else:
            digits = s_repr.rstrip("0") or "0"
            exp10 = len(s_repr) - 1

    k = len(digits)
    n = exp10 + 1
    if k <= n <= 21:
        return sign + digits + ("0" * (n - k))
    if 0 < n <= 21:
        return sign + digits[:n] + "." + digits[n:]
    if -6 < n <= 0:
        return sign + "0." + ("0" * (-n)) + digits
    exp_sign = "+" if (n - 1) >= 0 else "-"
    exp_abs = str(abs(n - 1))
    if k == 1:
        return f"{sign}{digits}e{exp_sign}{exp_abs}"
    return f"{sign}{digits[0]}.{digits[1:]}e{exp_sign}{exp_abs}"


def _rfc8785_utf16_sort_key(s: str) -> bytes:
    """RFC 8785 Section 3.2.3: sort object member names by UTF-16 code unit order."""
    return s.encode("utf-16-be")


def _rfc8785_encode_str(s: str) -> str:
    out: List[str] = ['"']
    for ch in s:
        cp = ord(ch)
        if cp == 0x08:
            out.append("\\b")
        elif cp == 0x09:
            out.append("\\t")
        elif cp == 0x0A:
            out.append("\\n")
        elif cp == 0x0C:
            out.append("\\f")
        elif cp == 0x0D:
            out.append("\\r")
        elif cp == 0x22:
            out.append('\\"')
        elif cp == 0x5C:
            out.append("\\\\")
        elif cp < 0x20:
            out.append(f"\\u{cp:04x}")
        else:
            out.append(ch)
    out.append('"')
    return "".join(out)


def rfc8785_jcs_canonical_str_v35(obj: Any) -> str:
    """Strict zero-dependency RFC 8785 JSON Canonicalization Scheme (JCS) serializer."""
    if obj is None:
        return "null"
    if obj is True:
        return "true"
    if obj is False:
        return "false"
    if isinstance(obj, int) and not isinstance(obj, bool):
        return str(obj)
    if isinstance(obj, float):
        return _rfc8785_format_float(obj)
    if isinstance(obj, str):
        return _rfc8785_encode_str(obj)
    if isinstance(obj, (list, tuple)):
        return "[" + ",".join(rfc8785_jcs_canonical_str_v35(x) for x in obj) + "]"
    if isinstance(obj, Mapping):
        items: List[Tuple[str, Any]] = []
        for k, v in obj.items():
            if not isinstance(k, str):
                raise TypeError("RFC 8785 requires string object keys.")
            items.append((k, v))
        items.sort(key=lambda kv: _rfc8785_utf16_sort_key(kv[0]))
        return "{" + ",".join(f"{_rfc8785_encode_str(k)}:{rfc8785_jcs_canonical_str_v35(v)}" for k, v in items) + "}"
    raise TypeError(f"Unsupported type for RFC 8785 JCS: {type(obj).__name__}")


def rfc8785_jcs_canonical_bytes_v35(obj: Any) -> bytes:
    s = rfc8785_jcs_canonical_str_v35(obj)
    _check_no_chr36(s)
    return s.encode("utf-8")


def rfc8785_domain_sha256_v35(obj: Any, domain_tag: str = "proofgate.pcat.v3_5") -> str:
    h = hashlib.sha256()
    h.update(domain_tag.encode("utf-8") + b"\x00")
    h.update(rfc8785_jcs_canonical_bytes_v35(obj))
    return h.hexdigest()


class Rfc6962CertBundleTreeV35:
    """RFC 6962 Section 2.1 Merkle Hash Tree with 0x00 leaf and 0x01 interior domain separation."""

    @staticmethod
    def leaf_hash(leaf_bytes: bytes) -> bytes:
        return hashlib.sha256(b"\x00" + leaf_bytes).digest()

    @staticmethod
    def node_hash(left: bytes, right: bytes) -> bytes:
        return hashlib.sha256(b"\x01" + left + right).digest()

    @classmethod
    def root_hash(cls, leaves: Sequence[bytes]) -> bytes:
        if not leaves:
            return hashlib.sha256(b"").digest()
        n = len(leaves)
        if n == 1:
            return cls.leaf_hash(leaves[0])
        k = 1
        while (k << 1) < n:
            k <<= 1
        return cls.node_hash(cls.root_hash(leaves[:k]), cls.root_hash(leaves[k:]))

    @classmethod
    def audit_path(cls, index: int, leaves: Sequence[bytes]) -> List[Dict[str, str]]:
        n = len(leaves)
        if not (0 <= index < n):
            raise IndexError("Leaf index out of range")
        if n <= 1:
            return []
        k = 1
        while (k << 1) < n:
            k <<= 1
        if index < k:
            sub = cls.audit_path(index, leaves[:k])
            sub.append({"side": "R", "hash": cls.root_hash(leaves[k:]).hex()})
            return sub
        sub = cls.audit_path(index - k, leaves[k:])
        sub.append({"side": "L", "hash": cls.root_hash(leaves[:k]).hex()})
        return sub

    @classmethod
    def verify_inclusion(
        cls,
        leaf_bytes: bytes,
        proof: Sequence[Mapping[str, str]],
        expected_root_hex: str,
    ) -> bool:
        cur = cls.leaf_hash(leaf_bytes)
        for step in proof:
            sib = bytes.fromhex(step["hash"])
            if step["side"] == "R":
                cur = cls.node_hash(cur, sib)
            elif step["side"] == "L":
                cur = cls.node_hash(sib, cur)
            else:
                return False
        return cur.hex() == expected_root_hex


def _solve_linear_spd(A: Sequence[Sequence[float]], b: Sequence[float]) -> List[float]:
    m = len(b)
    if m == 0:
        return []
    M = [[float(A[i][j]) for j in range(m)] + [float(b[i])] for i in range(m)]
    for col in range(m):
        piv = max(range(col, m), key=lambda r: abs(M[r][col]))
        if abs(M[piv][col]) < 1e-15:
            M[piv][col] = 1e-12
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        diag = M[col][col]
        for r in range(col + 1, m):
            factor = M[r][col] / diag
            for c in range(col, m + 1):
                M[r][c] -= factor * M[col][c]
    x = [0.0] * m
    for r in range(m - 1, -1, -1):
        s = M[r][m] - sum(M[r][c] * x[c] for c in range(r + 1, m))
        x[r] = s / M[r][r]
    return x


def jacobi_full_sweep_sym_eigs_v35(
    K: Sequence[Sequence[float]],
    max_sweeps: int = 25,
    tol: float = 1e-13,
) -> Tuple[List[float], Dict[str, Any]]:
    n = len(K)
    if n == 0:
        return [], {"rotations": 0, "sweeps": 0, "max_off_diag": 0.0}
    if n == 1:
        return [max(0.0, float(K[0][0]))], {"rotations": 0, "sweeps": 0, "max_off_diag": 0.0}
    A = [[0.5 * (float(K[i][j]) + float(K[j][i])) for j in range(n)] for i in range(n)]
    rotations = 0
    sweeps_done = 0

    def _max_off() -> float:
        m = 0.0
        for r_i in range(n):
            for c_i in range(r_i + 1, n):
                if abs(A[r_i][c_i]) > m:
                    m = abs(A[r_i][c_i])
        return m

    for sw in range(max_sweeps):
        if _max_off() < tol:
            break
        sweeps_done = sw + 1
        for p in range(n - 1):
            for q in range(p + 1, n):
                apq = A[p][q]
                if abs(apq) < tol:
                    continue
                rotations += 1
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

    final_off = _max_off()
    eigs = sorted([max(0.0, A[i][i]) for i in range(n)], reverse=True)
    return eigs, {"rotations": rotations, "sweeps": sweeps_done, "max_off_diag": final_off}


def compute_schur_vendi_spectrum_v35(
    K: Sequence[Sequence[float]],
    quality_scores: Optional[Sequence[float]] = None,
    schur_ridge: float = 1e-6,
    schur_sybil_floor: float = 0.02,
) -> Dict[str, Any]:
    """Closes V34-D04 & DEADEND-K4-G48: combines Vendi orders (0.5, 1, 2, inf), Quality-Weighted
    qVS_2 (arXiv:2405.02449, fail-closed on NaN/Inf/out-of-[0,1]), Schur-complement conditional
    residual (catching linear-span Sybils), and equicorrelation-safe eff_min_vas_2.
    """
    n = len(K)
    if n == 0:
        return {
            "valid": False,
            "vs_0_5": 0.0,
            "vs_1": 0.0,
            "vs_2": 0.0,
            "vs_inf": 0.0,
            "qvs_2": 0.0,
            "raw_min_vas_2": 0.0,
            "min_schur_residual": 0.0,
            "eff_min_vas_2": -1.0,
            "sybil_indices": [],
        }
    for i in range(n):
        if len(K[i]) != n:
            raise ValueError("Gram matrix must be square.")
        for j in range(n):
            if not math.isfinite(float(K[i][j])):
                return {"valid": False, "error": "Non-finite Gram entry", "eff_min_vas_2": -1.0, "sybil_indices": list(range(n))}

    if quality_scores is None:
        q_vec = [1.0] * n
    else:
        if len(quality_scores) != n:
            return {"valid": False, "error": "Quality vector length mismatch", "eff_min_vas_2": -1.0, "sybil_indices": list(range(n))}
        q_vec = []
        for qv in quality_scores:
            fq = float(qv)
            if not math.isfinite(fq) or fq < 0.0 or fq > 1.0:
                return {"valid": False, "error": "Invalid quality score", "qvs_2": 0.0, "eff_min_vas_2": -1.0, "sybil_indices": list(range(n))}
            q_vec.append(fq)

    eigs, meta = jacobi_full_sweep_sym_eigs_v35(K)
    tr = sum(eigs)
    if tr <= 1e-15:
        return {"valid": False, "vs_0_5": 1.0, "vs_1": 1.0, "vs_2": 1.0, "vs_inf": 1.0, "qvs_2": 0.0, "eff_min_vas_2": -1.0, "sybil_indices": list(range(n))}

    probs = [lam / tr for lam in eigs if lam > 1e-14]
    vs_05 = (sum(math.sqrt(p) for p in probs)) ** 2
    vs_1 = math.exp(-sum(p * math.log(p) for p in probs))
    frob_sq = sum(float(K[i][j]) * float(K[i][j]) for i in range(n) for j in range(n))
    tr_k = sum(float(K[i][i]) for i in range(n))
    vs_2 = (tr_k * tr_k) / max(1e-12, frob_sq)
    vs_inf = 1.0 / max(probs[0], 1e-12)
    mean_q = sum(q_vec) / float(n)
    qvs_2 = mean_q * vs_2

    if n == 1:
        return {
            "valid": True,
            "vs_0_5": 1.0,
            "vs_1": 1.0,
            "vs_2": 1.0,
            "vs_inf": 1.0,
            "qvs_2": round(qvs_2, 6),
            "raw_min_vas_2": 1.0,
            "min_schur_residual": 1.0,
            "eff_min_vas_2": 1.0,
            "sybil_indices": [],
            "max_off_diag": meta["max_off_diag"],
        }

    raw_vas2: List[float] = []
    schur_res: List[float] = []
    eff_vas2: List[float] = []
    sybil_indices: List[int] = []

    for idx in range(n):
        row_sq = sum(float(K[idx][j]) * float(K[idx][j]) for j in range(n))
        diag_val = float(K[idx][idx])
        sub_tr = tr_k - diag_val
        sub_frob = max(1e-12, frob_sq - 2.0 * row_sq + diag_val * diag_val)
        vs2_minus_i = (sub_tr * sub_tr) / sub_frob
        r_vas = vs_2 - vs2_minus_i
        raw_vas2.append(r_vas)

        others = [j for j in range(n) if j != idx]
        K_sub = [
            [float(K[r_i][c_i]) + (schur_ridge if r_i == c_i else 0.0) for c_i in others]
            for r_i in others
        ]
        k_vec = [float(K[idx][j]) for j in others]
        alpha = _solve_linear_spd(K_sub, k_vec)
        proj = sum(k_vec[m] * alpha[m] for m in range(len(others)))
        s_res = max(0.0, diag_val - proj)
        schur_res.append(s_res)

        max_off = max(abs(float(K[idx][j])) for j in others)
        if s_res < schur_sybil_floor or max_off >= 0.995:
            sybil_indices.append(idx)
            eff_vas2.append(-max(max_off, 1.0 - s_res))
        else:
            eff_vas2.append(min(r_vas, s_res))

    return {
        "valid": True,
        "vs_0_5": round(vs_05, 6),
        "vs_1": round(vs_1, 6),
        "vs_2": round(vs_2, 6),
        "vs_inf": round(vs_inf, 6),
        "qvs_2": round(qvs_2, 6),
        "raw_min_vas_2": round(min(raw_vas2), 6),
        "min_schur_residual": round(min(schur_res), 6),
        "eff_min_vas_2": round(min(eff_vas2), 6),
        "sybil_indices": sybil_indices,
        "max_off_diag": meta["max_off_diag"],
    }


def build_confluent_rule_showcase_v35(target_k: int = 12) -> Dict[str, Any]:
    """Runs KBC completion using real KBOTerm ASTs and selects target_k rules maximizing
    Dual-qVendi + Schur-complement Sybil margin.
    """
    assert _v34 is not None
    kbc = _v34.KnuthBendixConfluenceCompleterV34
    rules = list(kbc.build_initial_nonconfluent_ruler_axioms())
    for _ in range(24):
        open_cps = kbc.enumerate_open_critical_pairs(rules)
        if not open_cps:
            break
        progressed = False
        for s, t, r1_id, r2_id in open_cps:
            if kbc.kbo_gt(s, t):
                lhs, rhs = s, t
            elif kbc.kbo_gt(t, s):
                lhs, rhs = t, s
            else:
                continue
            fam = lhs.family() if lhs.family() != "EXACTRAT_RING" else rhs.family()
            rules.append(_v34.KBORewriteRule(f"KBC-{len(rules)+1:02d}", fam, lhs, rhs, f"KBC({r1_id},{r2_id})"))
            progressed = True
            break
        if not progressed:
            break

    interreduced: List[Any] = []
    for idx, r in enumerate(rules):
        others = interreduced + rules[idx + 1 :]
        if kbc.normalize(r.lhs, others) == kbc.normalize(r.rhs, others):
            continue
        new_rhs = kbc.normalize(r.rhs, others)
        interreduced.append(_v34.KBORewriteRule(r.rule_id, r.family, r.lhs, new_rhs, r.origin))

    pool = list(interreduced)
    chosen: List[Any] = []
    seen_fams: Set[str] = set()
    for r in pool:
        if r.family not in seen_fams:
            chosen.append(r)
            seen_fams.add(r.family)
    for r in chosen:
        pool.remove(r)
    while len(chosen) < target_k and pool:
        best_c = pool[0]
        best_sc = -1e9
        for cand in pool:
            trial = chosen + [cand]
            K_t = kbc._build_kbo_rule_gram(trial)
            sp = compute_schur_vendi_spectrum_v35(K_t)
            sc = min(sp["vs_0_5"], sp["qvs_2"]) + (3.0 * sp["eff_min_vas_2"] if sp["eff_min_vas_2"] < 0 else 0.6 * sp["eff_min_vas_2"])
            if sc > best_sc:
                best_sc = sc
                best_c = cand
        chosen.append(best_c)
        pool.remove(best_c)

    q_scores = [
        min(1.0, max(0.88, 0.88 + 0.03 * max(0, r.lhs.kbo_weight() - r.rhs.kbo_weight())))
        for r in chosen
    ]
    K_show = kbc._build_kbo_rule_gram(chosen)
    spec = compute_schur_vendi_spectrum_v35(K_show, quality_scores=q_scores)
    return {
        "interreduced_count": len(interreduced),
        "selected_count": len(chosen),
        "families_covered": sorted({r.family for r in chosen}),
        "schur_vendi_spectrum": spec,
    }


@dataclass(frozen=True)
class LazyExpr:
    op: str
    args: Tuple[Any, ...] = ()
    local_cost: int = 1


class CongruenceEGraphV35:
    """Demand-driven e-graph with Union-Find congruence closure (Willsey et al. 2021)
    and cost-guided lazy rule expansion (Gebser et al. 2016; Koehler et al. 2024).
    """

    OP_COSTS: Dict[str, int] = {
        "Var": 1,
        "Const": 1,
        "Neg": 1,
        "Add": 2,
        "Sub": 2,
        "Mul": 3,
        "Scale": 2,
        "Tanh": 11,
        "Hypot": 9,
        "Min": 2,
        "Max": 2,
    }

    def __init__(self) -> None:
        self.parent: Dict[int, int] = {}
        self.eclasses: Dict[int, Set[Tuple[str, Tuple[int, ...], int]]] = {}
        self.hashcons: Dict[Tuple[str, Tuple[int, ...]], int] = {}
        self._next_id = 0

    def find(self, cid: int) -> int:
        cur = cid
        while self.parent[cur] != cur:
            cur = self.parent[cur]
        walk = cid
        while self.parent[walk] != cur:
            nxt = self.parent[walk]
            self.parent[walk] = cur
            walk = nxt
        return cur

    def add_enode(self, op: str, children: Tuple[int, ...], local_cost: Optional[int] = None) -> int:
        canon_ch = tuple(self.find(c) for c in children)
        key = (op, canon_ch)
        if key in self.hashcons:
            return self.find(self.hashcons[key])
        cid = self._next_id
        self._next_id += 1
        self.parent[cid] = cid
        c_val = self.OP_COSTS.get(op, 2) if local_cost is None else int(local_cost)
        self.eclasses[cid] = {(op, canon_ch, c_val)}
        self.hashcons[key] = cid
        return cid

    def add_expr(self, expr: LazyExpr) -> int:
        if not expr.args:
            return self.add_enode(expr.op, (), expr.local_cost)
        ch_ids: List[int] = []
        for a in expr.args:
            if isinstance(a, LazyExpr):
                ch_ids.append(self.add_expr(a))
            else:
                ch_ids.append(self.add_enode(f"Lit:{a}", (), 1))
        return self.add_enode(expr.op, tuple(ch_ids), expr.local_cost)

    def merge(self, c1: int, c2: int) -> int:
        r1, r2 = self.find(c1), self.find(c2)
        if r1 == r2:
            return r1
        if r2 < r1:
            r1, r2 = r2, r1
        self.parent[r2] = r1
        self.eclasses[r1] |= self.eclasses.pop(r2, set())
        return r1

    def rebuild(self) -> None:
        changed = True
        while changed:
            changed = False
            new_hc: Dict[Tuple[str, Tuple[int, ...]], int] = {}
            new_ec: Dict[int, Set[Tuple[str, Tuple[int, ...], int]]] = {}
            for cid, nodes in list(self.eclasses.items()):
                rc = self.find(cid)
                bucket = new_ec.setdefault(rc, set())
                for op, ch, cost in nodes:
                    c_ch = tuple(self.find(x) for x in ch)
                    bucket.add((op, c_ch, cost))
                    key = (op, c_ch)
                    if key in new_hc:
                        prev = self.find(new_hc[key])
                        if prev != rc:
                            self.merge(prev, rc)
                            changed = True
                    else:
                        new_hc[key] = rc
            if not changed:
                self.eclasses = new_ec
                self.hashcons = {k: self.find(v) for k, v in new_hc.items()}

    def total_enodes(self) -> int:
        return sum(len(ns) for ns in self.eclasses.values())

    def to_dag_instance(self, instance_id: str, root_cid: int) -> Any:
        self.rebuild()
        rc_root = self.find(root_cid)
        ec_map: Dict[str, List[Any]] = {}
        assert _v34 is not None
        for cid in sorted(self.eclasses.keys()):
            cname = f"c_{cid}"
            nlist = []
            for idx, (op, ch, cost) in enumerate(sorted(self.eclasses[cid])):
                ch_names = tuple(f"c_{self.find(x)}" for x in ch)
                nid = f"n_{cid}_{idx}_{op}"
                nlist.append(_v34.ENodeSpec(nid, cname, op, ch_names, cost, ""))
            ec_map[cname] = nlist
        return _v34.EGraphDagInstance(instance_id, f"c_{rc_root}", ec_map)


class AspModuloCongruenceLazyExtractorV35:
    """Closes V34-D01 via Well-Founded Non-SCC Lower Bounds + Demand-Driven Lazy Congruence Saturation."""

    @staticmethod
    def compute_wf_min_local(instance: Any) -> Dict[str, int]:
        grounded_classes: Set[str] = set()
        changed = True
        while changed:
            changed = False
            for cid, nodes in instance.eclasses.items():
                if cid in grounded_classes:
                    continue
                if any(all(ch in grounded_classes for ch in en.children) for en in nodes):
                    grounded_classes.add(cid)
                    changed = True

        wf_min: Dict[str, int] = {}
        for cid, nodes in instance.eclasses.items():
            valid_costs = [
                en.local_cost
                for en in nodes
                if cid not in en.children and all(ch in grounded_classes for ch in en.children)
            ]
            wf_min[cid] = min(valid_costs) if valid_costs else 0
        return wf_min

    @classmethod
    def extract_exact_wf_asp_bnb_v35(cls, instance: Any) -> Dict[str, Any]:
        assert _v34 is not None
        base_ext = _v34.AspBnbExactDagExtractorV34
        tree_res = base_ext.extract_bottom_up_tree_cost(instance)
        greedy_res = base_ext.extract_greedy_dag(instance)

        enode_by_id = {en.node_id: en for en in instance.all_enodes()}
        if greedy_res["true_dag_cost"] <= tree_res["true_dag_cost"]:
            best_cost = int(greedy_res["true_dag_cost"])
            best_map = {cid: enode_by_id[nid] for cid, nid in greedy_res["selected_nodes"].items()}
        else:
            best_cost = int(tree_res["true_dag_cost"])
            best_map = {cid: enode_by_id[nid] for cid, nid in tree_res["selected_nodes"].items()}

        wf_min = cls.compute_wf_min_local(instance)
        v34_naive_min = {cid: min(en.local_cost for en in nodes) for cid, nodes in instance.eclasses.items()}
        ordered_nodes = {
            cid: sorted(
                [en for en in nodes if cid not in en.children],
                key=lambda n: (n.local_cost, len(set(n.children)), n.node_id),
            )
            for cid, nodes in instance.eclasses.items()
        }

        def _admissible_open_lb(open_set: Set[str], chosen_map: Mapping[str, Any]) -> int:
            base_sum = sum(wf_min[c] for c in open_set)
            extra = 0
            visited_zero: Set[str] = set()
            for c in sorted(open_set):
                if wf_min[c] > 0 or c in visited_zero:
                    continue
                comp: Set[str] = {c}
                q = [c]
                escaped = False
                exit_costs: List[int] = []
                while q:
                    u = q.pop()
                    for en in ordered_nodes[u]:
                        if en.local_cost == 0:
                            for ch in en.children:
                                if ch in chosen_map or (wf_min.get(ch, 0) > 0 and ch in open_set):
                                    escaped = True
                                elif ch not in comp:
                                    comp.add(ch)
                                    q.append(ch)
                        else:
                            exit_costs.append(en.local_cost)
                visited_zero |= comp
                if not escaped and exit_costs:
                    extra += min(exit_costs)
            return base_sum + extra

        search_nodes = 0
        pruned_bound = 0
        pruned_cycle = 0

        def _can_reach(src: str, target: str, chosen: Mapping[str, Any]) -> bool:
            if src == target:
                return True
            stack = [src]
            seen = {src}
            while stack:
                cur = stack.pop()
                en = chosen.get(cur)
                if en is None:
                    continue
                for ch in en.children:
                    if ch == target:
                        return True
                    if ch not in seen:
                        seen.add(ch)
                        stack.append(ch)
            return False

        def _bnb(open_classes: Set[str], chosen: Dict[str, Any], paid_cost: int) -> None:
            nonlocal best_cost, best_map, search_nodes, pruned_bound, pruned_cycle
            search_nodes += 1
            if paid_cost + _admissible_open_lb(open_classes, chosen) >= best_cost:
                pruned_bound += 1
                return
            if not open_classes:
                ok, reached, _ = base_ext.verify_acyclic_witness(instance, chosen)
                if ok:
                    true_c = sum(chosen[r].local_cost for r in reached)
                    if true_c < best_cost:
                        best_cost = true_c
                        best_map = {r: chosen[r] for r in reached}
                return

            next_cid = min(open_classes, key=lambda c: (len(ordered_nodes[c]), -wf_min[c], c))
            rem_open = set(open_classes)
            rem_open.remove(next_cid)

            for en in ordered_nodes[next_cid]:
                if any(_can_reach(ch, next_cid, chosen) for ch in en.children):
                    pruned_cycle += 1
                    continue
                new_cost = paid_cost + en.local_cost
                new_open = set(rem_open)
                for ch in en.children:
                    if ch not in chosen and ch != next_cid:
                        new_open.add(ch)
                chosen[next_cid] = en
                if new_cost + _admissible_open_lb(new_open, chosen) >= best_cost:
                    pruned_bound += 1
                    del chosen[next_cid]
                    continue
                _bnb(new_open, chosen, new_cost)
                del chosen[next_cid]

        _bnb({instance.root_eclass}, {}, 0)
        ok_final, reached_final, _ = base_ext.verify_acyclic_witness(instance, best_map)
        assert ok_final
        dag_c, tree_c, refs = base_ext.compute_true_dag_and_tree_cost(instance, best_map)
        zero_scc_gains = sum(
            1
            for c in instance.eclasses
            if v34_naive_min[c] == 0 and (wf_min[c] > 0 or any(en.local_cost > 0 for en in ordered_nodes[c]))
        )
        return {
            "true_dag_cost": dag_c,
            "tree_cost": tree_c,
            "v34_zero_lb_classes": sum(1 for v in v34_naive_min.values() if v == 0),
            "v35_positive_wf_lb_gains": zero_scc_gains,
            "search_nodes_explored": search_nodes,
            "pruned_by_bound": pruned_bound,
            "pruned_by_cycle_propagator": pruned_cycle,
            "shared_eclasses": sorted([cid for cid, rc in refs.items() if rc >= 2]),
        }

    @classmethod
    def run_eager_vs_lazy_acd_suite(cls) -> Dict[str, Any]:
        assert _v34 is not None
        base_ext = _v34.AspBnbExactDagExtractorV34

        gym12 = base_ext.build_extraction_gym_12_suite()
        v34_nodes_explored = 0
        v35_nodes_explored = 0
        v34_total_dag = 0
        v35_total_dag = 0
        lb_gains_total = 0
        for inst in gym12:
            r34 = base_ext.extract_exact_asp_bnb(inst)
            r35 = cls.extract_exact_wf_asp_bnb_v35(inst)
            assert r35["true_dag_cost"] == r34["true_dag_cost"]
            v34_nodes_explored += r34["search_nodes_explored"]
            v35_nodes_explored += r35["search_nodes_explored"]
            v34_total_dag += r34["true_dag_cost"]
            v35_total_dag += r35["true_dag_cost"]
            lb_gains_total += r35["v35_positive_wf_lb_gains"]

        eager_enodes_total = 0
        lazy_enodes_total = 0
        eager_dag_cost_total = 0
        lazy_dag_cost_total = 0

        for idx in range(8):
            x = LazyExpr("Var", ("d_km",), 1)
            y = LazyExpr("Var", ("load_ratio",), 1)
            u = LazyExpr("Var", ("urgency",), 1)
            v = LazyExpr("Var", ("volatility",), 1)
            sh = LazyExpr("Tanh", (LazyExpr("Sub", (x, LazyExpr("Const", (50 + idx,), 1)), 2),), 11)
            p1 = LazyExpr("Mul", (sh, y), 3)
            p2 = LazyExpr("Mul", (sh, u), 3)
            dist_core = LazyExpr("Add", (p1, p2), 2)
            clutter_terms = [x, y, u, v, LazyExpr("Const", (idx + 1,), 1)]
            clutter_sum = clutter_terms[0]
            for ct in clutter_terms[1:]:
                clutter_sum = LazyExpr("Add", (clutter_sum, ct), 2)
            dead_heavy = LazyExpr("Mul", (LazyExpr("Const", (0,), 1), LazyExpr("Hypot", (clutter_sum, sh), 9)), 3)
            root_expr = LazyExpr("Add", (dist_core, dead_heavy), 2)

            eg_eager = CongruenceEGraphV35()
            r_e = eg_eager.add_expr(root_expr)
            for _step in range(3):
                snapshot = [(cid, list(ns)) for cid, ns in eg_eager.eclasses.items()]
                for cid, ns in snapshot:
                    for op, ch, _c in ns:
                        if op == "Add" and len(ch) == 2:
                            a, b = ch
                            eg_eager.merge(cid, eg_eager.add_enode("Add", (b, a), 2))
                            for op_a, ch_a, _ in list(eg_eager.eclasses.get(eg_eager.find(a), ())):
                                if op_a == "Add" and len(ch_a) == 2:
                                    a1, a2 = ch_a
                                    rhs_bc = eg_eager.add_enode("Add", (a2, b), 2)
                                    eg_eager.merge(cid, eg_eager.add_enode("Add", (a1, rhs_bc), 2))
                            for op_b, ch_b, _ in list(eg_eager.eclasses.get(eg_eager.find(b), ())):
                                if op_b == "Lit:0" or (op_b == "Const" and len(ch_b) == 1 and any(o == "Lit:0" for o, _, _ in eg_eager.eclasses.get(eg_eager.find(ch_b[0]), ()))) :
                                    eg_eager.merge(cid, a)
                            for op_a, ch_a, _ in list(eg_eager.eclasses.get(eg_eager.find(a), ())):
                                if op_a == "Mul" and len(ch_a) == 2:
                                    for op_b, ch_b, _ in list(eg_eager.eclasses.get(eg_eager.find(b), ())):
                                        if op_b == "Mul" and len(ch_b) == 2 and eg_eager.find(ch_a[0]) == eg_eager.find(ch_b[0]):
                                            pq = eg_eager.add_enode("Add", (ch_a[1], ch_b[1]), 2)
                                            eg_eager.merge(cid, eg_eager.add_enode("Mul", (ch_a[0], pq), 3))
                        elif op == "Mul" and len(ch) == 2:
                            a, b = ch
                            eg_eager.merge(cid, eg_eager.add_enode("Mul", (b, a), 3))
                            for op_a, ch_a, _ in list(eg_eager.eclasses.get(eg_eager.find(a), ())):
                                if op_a == "Const" and len(ch_a) == 1:
                                    if any(o == "Lit:0" for o, _, _ in eg_eager.eclasses.get(eg_eager.find(ch_a[0]), ())):
                                        eg_eager.merge(cid, a)
                eg_eager.rebuild()

            eg_lazy = CongruenceEGraphV35()
            r_l = eg_lazy.add_expr(root_expr)

            def _is_zero_class(eg: CongruenceEGraphV35, cid: int) -> bool:
                rc = eg.find(cid)
                for op_n, ch_n, _ in eg.eclasses.get(rc, ()):
                    if op_n == "Lit:0":
                        return True
                    if op_n == "Const" and len(ch_n) == 1:
                        if any(o == "Lit:0" for o, _, _ in eg.eclasses.get(eg.find(ch_n[0]), ())):
                            return True
                return False

            expanded: Set[int] = set()
            frontier: List[int] = [eg_lazy.find(r_l)]
            while frontier:
                cur = eg_lazy.find(frontier.pop())
                if cur in expanded:
                    continue
                expanded.add(cur)
                if _is_zero_class(eg_lazy, cur):
                    continue
                nodes_now = list(eg_lazy.eclasses.get(cur, ()))
                collapsed = False
                for op, ch, _c in nodes_now:
                    if op == "Mul" and len(ch) == 2:
                        a, b = eg_lazy.find(ch[0]), eg_lazy.find(ch[1])
                        if _is_zero_class(eg_lazy, a):
                            eg_lazy.merge(cur, a)
                            eg_lazy.rebuild()
                            collapsed = True
                            break
                        if _is_zero_class(eg_lazy, b):
                            eg_lazy.merge(cur, b)
                            eg_lazy.rebuild()
                            collapsed = True
                            break
                    elif op == "Add" and len(ch) == 2:
                        a, b = eg_lazy.find(ch[0]), eg_lazy.find(ch[1])
                        for sub_c in (a, b):
                            for sop, sch, _ in list(eg_lazy.eclasses.get(sub_c, ())):
                                if sop == "Mul" and len(sch) == 2:
                                    sa, sb = eg_lazy.find(sch[0]), eg_lazy.find(sch[1])
                                    if _is_zero_class(eg_lazy, sa):
                                        eg_lazy.merge(sub_c, sa)
                                        eg_lazy.rebuild()
                                    elif _is_zero_class(eg_lazy, sb):
                                        eg_lazy.merge(sub_c, sb)
                                        eg_lazy.rebuild()
                        a, b = eg_lazy.find(ch[0]), eg_lazy.find(ch[1])
                        if _is_zero_class(eg_lazy, b) and eg_lazy.find(cur) != eg_lazy.find(a):
                            eg_lazy.merge(cur, a)
                            eg_lazy.rebuild()
                            expanded.discard(eg_lazy.find(a))
                            frontier.append(eg_lazy.find(a))
                            collapsed = True
                            break
                        if _is_zero_class(eg_lazy, a) and eg_lazy.find(cur) != eg_lazy.find(b):
                            eg_lazy.merge(cur, b)
                            eg_lazy.rebuild()
                            expanded.discard(eg_lazy.find(b))
                            frontier.append(eg_lazy.find(b))
                            collapsed = True
                            break
                        for op_a, ch_a, _ in list(eg_lazy.eclasses.get(a, ())):
                            if op_a == "Mul" and len(ch_a) == 2:
                                for op_b, ch_b, _ in list(eg_eager.eclasses.get(b, ()) if False else eg_lazy.eclasses.get(b, ())):
                                    if op_b == "Mul" and len(ch_b) == 2 and eg_lazy.find(ch_a[0]) == eg_lazy.find(ch_b[0]):
                                        pq = eg_lazy.add_enode("Add", (ch_a[1], ch_b[1]), 2)
                                        eg_lazy.merge(cur, eg_lazy.add_enode("Mul", (ch_a[0], pq), 3))
                                        eg_lazy.rebuild()
                if not collapsed:
                    for _, ch, _ in list(eg_lazy.eclasses.get(eg_lazy.find(cur), ())):
                        for c_id in ch:
                            rc_id = eg_lazy.find(c_id)
                            if rc_id not in expanded:
                                frontier.append(rc_id)

            inst_eager = eg_eager.to_dag_instance(f"acd_eager_{idx}", r_e)
            inst_lazy = eg_lazy.to_dag_instance(f"acd_lazy_{idx}", r_l)
            ext_eager = cls.extract_exact_wf_asp_bnb_v35(inst_eager)
            ext_lazy = cls.extract_exact_wf_asp_bnb_v35(inst_lazy)
            assert ext_lazy["true_dag_cost"] == ext_eager["true_dag_cost"], (
                f"Lazy DAG cost {ext_lazy['true_dag_cost']} != Eager {ext_eager['true_dag_cost']}"
            )
            eager_enodes_total += eg_eager.total_enodes()
            lazy_enodes_total += eg_lazy.total_enodes()
            eager_dag_cost_total += ext_eager["true_dag_cost"]
            lazy_dag_cost_total += ext_lazy["true_dag_cost"]

        enode_saving_bps = int(
            round(((eager_enodes_total - lazy_enodes_total) / float(max(eager_enodes_total, 1))) * 10000.0)
        )
        search_reduction_bps = int(
            round(((v34_nodes_explored - v35_nodes_explored) / float(max(v34_nodes_explored, 1))) * 10000.0)
        )
        return {
            "gym12_exact_dag_cost": v35_total_dag,
            "gym12_exact_parity_with_v34": (v35_total_dag == v34_total_dag),
            "gym12_v34_search_nodes": v34_nodes_explored,
            "gym12_v35_search_nodes": v35_nodes_explored,
            "gym12_search_reduction_bps": search_reduction_bps,
            "gym12_wf_lb_strictly_tighter_classes": lb_gains_total,
            "acd8_eager_enodes_total": eager_enodes_total,
            "acd8_lazy_enodes_total": lazy_enodes_total,
            "acd8_enode_reduction_bps": enode_saving_bps,
            "acd8_optimal_dag_cost_parity": (lazy_dag_cost_total == eager_dag_cost_total),
            "acd8_total_optimal_dag_cost": lazy_dag_cost_total,
        }


@dataclass(frozen=True)
class ExactRatInterval:
    lo: Optional[Fraction]
    hi: Optional[Fraction]
    may_undef: bool = False

    @classmethod
    def top(cls) -> "ExactRatInterval":
        return cls(None, None, True)

    @classmethod
    def exact(cls, val: Fraction) -> "ExactRatInterval":
        return cls(val, val, False)

    @classmethod
    def bounded(cls, lo: Fraction, hi: Fraction, may_undef: bool = False) -> "ExactRatInterval":
        if lo > hi:
            lo, hi = hi, lo
        return cls(lo, hi, may_undef)

    def is_finite_guaranteed(self, max_abs: Fraction = Fraction(10**120, 1)) -> bool:
        return (
            not self.may_undef
            and self.lo is not None
            and self.hi is not None
            and abs(self.lo) <= max_abs
            and abs(self.hi) <= max_abs
        )

    def excludes_zero(self, min_sep: Fraction = Fraction(1, 10**9)) -> bool:
        if not self.is_finite_guaranteed():
            return False
        assert self.lo is not None and self.hi is not None
        return self.lo >= min_sep or self.hi <= -min_sep

    def is_non_negative(self) -> bool:
        return self.is_finite_guaranteed() and self.lo is not None and self.lo >= 0

    def is_strictly_positive(self, min_pos: Fraction = Fraction(1, 10**9)) -> bool:
        return self.is_finite_guaranteed() and self.lo is not None and self.lo >= min_pos

    def join(self, other: "ExactRatInterval") -> "ExactRatInterval":
        if self.lo is None or self.hi is None or other.lo is None or other.hi is None:
            return ExactRatInterval.top()
        return ExactRatInterval(min(self.lo, other.lo), max(self.hi, other.hi), self.may_undef or other.may_undef)


DEFAULT_VERON_PARAM_INTERVALS_V35: Dict[str, ExactRatInterval] = {
    "d_km": ExactRatInterval.bounded(Fraction(0), Fraction(5000)),
    "load_ratio": ExactRatInterval.bounded(Fraction(0), Fraction(1)),
    "urgency": ExactRatInterval.bounded(Fraction(0), Fraction(1)),
    "volatility": ExactRatInterval.bounded(Fraction(0), Fraction(2)),
    "reserve_floor_usd": ExactRatInterval.bounded(Fraction(1), Fraction(100000)),
    "ceiling_cap_usd": ExactRatInterval.bounded(Fraction(1), Fraction(200000)),
}


class ExactRatIntervalDomainV35:
    """Sound Exact-Rational Interval Abstract Interpreter (Cousot et al., ESOP 2005)
    with syntactic square-nonnegativity (e * e >= 0) and rational outer enclosures.
    """

    @staticmethod
    def _cap_denom(q: Fraction, limit_denom: int = 10**9, direction: str = "nearest") -> Fraction:
        if q.denominator <= limit_denom:
            return q
        scaled_num = q.numerator * limit_denom
        if direction == "down":
            return Fraction(scaled_num // q.denominator, limit_denom)
        if direction == "up":
            return Fraction(-((-scaled_num) // q.denominator), limit_denom)
        return q.limit_denominator(limit_denom)

    @classmethod
    def _outward_float_enclosure(cls, f_lo: float, f_hi: float, may_undef: bool = False) -> ExactRatInterval:
        if not (math.isfinite(f_lo) and math.isfinite(f_hi)):
            return ExactRatInterval.top()
        if f_lo > f_hi:
            f_lo, f_hi = f_hi, f_lo
        pad = Fraction(1, 10**9)
        r_lo = cls._cap_denom(Fraction.from_float(f_lo), direction="down") - pad
        r_hi = cls._cap_denom(Fraction.from_float(f_hi), direction="up") + pad
        return ExactRatInterval.bounded(r_lo, r_hi, may_undef=may_undef)

    @classmethod
    def eval_expr_interval(
        cls,
        node: ast.AST,
        env: Mapping[str, ExactRatInterval],
    ) -> ExactRatInterval:
        if isinstance(node, ast.Constant):
            if isinstance(node.value, bool) or not isinstance(node.value, (int, float)):
                return ExactRatInterval.top()
            if isinstance(node.value, float) and not math.isfinite(node.value):
                return ExactRatInterval.top()
            q = cls._cap_denom(Fraction(str(node.value))) if isinstance(node.value, float) else Fraction(node.value)
            return ExactRatInterval.exact(q)

        if isinstance(node, ast.Name):
            return env.get(node.id, ExactRatInterval.top())

        if isinstance(node, ast.UnaryOp):
            sub = cls.eval_expr_interval(node.operand, env)
            if sub.lo is None or sub.hi is None:
                return ExactRatInterval.top()
            if isinstance(node.op, ast.USub):
                return ExactRatInterval.bounded(-sub.hi, -sub.lo, sub.may_undef)
            if isinstance(node.op, ast.UAdd):
                return sub
            return ExactRatInterval.top()

        if isinstance(node, ast.BinOp):
            li = cls.eval_expr_interval(node.left, env)
            ri = cls.eval_expr_interval(node.right, env)
            if li.lo is None or li.hi is None or ri.lo is None or ri.hi is None:
                return ExactRatInterval.top()
            undef = li.may_undef or ri.may_undef

            if isinstance(node.op, ast.Add):
                return ExactRatInterval.bounded(
                    cls._cap_denom(li.lo + ri.lo, direction="down"),
                    cls._cap_denom(li.hi + ri.hi, direction="up"),
                    undef,
                )
            if isinstance(node.op, ast.Sub):
                if ast.dump(node.left) == ast.dump(node.right) and not undef:
                    return ExactRatInterval.exact(Fraction(0))
                return ExactRatInterval.bounded(
                    cls._cap_denom(li.lo - ri.hi, direction="down"),
                    cls._cap_denom(li.hi - ri.lo, direction="up"),
                    undef,
                )
            if isinstance(node.op, ast.Mult):
                if ast.dump(node.left) == ast.dump(node.right):
                    sq_a = li.lo * li.lo
                    sq_b = li.hi * li.hi
                    lo_sq = Fraction(0) if (li.lo <= 0 <= li.hi) else min(sq_a, sq_b)
                    hi_sq = max(sq_a, sq_b)
                    return ExactRatInterval.bounded(
                        cls._cap_denom(lo_sq, direction="down"),
                        cls._cap_denom(hi_sq, direction="up"),
                        undef,
                    )
                prods = [li.lo * ri.lo, li.lo * ri.hi, li.hi * ri.lo, li.hi * ri.hi]
                return ExactRatInterval.bounded(
                    cls._cap_denom(min(prods), direction="down"),
                    cls._cap_denom(max(prods), direction="up"),
                    undef,
                )
            if isinstance(node.op, ast.Div):
                if ri.lo <= 0 <= ri.hi:
                    return ExactRatInterval.top()
                quots = [li.lo / ri.lo, li.lo / ri.hi, li.hi / ri.lo, li.hi / ri.hi]
                return ExactRatInterval.bounded(
                    cls._cap_denom(min(quots), direction="down"),
                    cls._cap_denom(max(quots), direction="up"),
                    undef,
                )
            if isinstance(node.op, ast.Pow):
                if ri.lo == ri.hi and ri.lo.denominator == 1:
                    k_exp = int(ri.lo.numerator)
                    if 0 <= k_exp <= 12:
                        if k_exp == 0:
                            return ExactRatInterval.exact(Fraction(1)) if not undef else ExactRatInterval(Fraction(1), Fraction(1), True)
                        if k_exp % 2 == 0:
                            pa = li.lo ** k_exp
                            pb = li.hi ** k_exp
                            lo_p = Fraction(0) if (li.lo <= 0 <= li.hi) else min(pa, pb)
                            hi_p = max(pa, pb)
                            return ExactRatInterval.bounded(
                                cls._cap_denom(lo_p, direction="down"),
                                cls._cap_denom(hi_p, direction="up"),
                                undef,
                            )
                        return ExactRatInterval.bounded(
                            cls._cap_denom(li.lo ** k_exp, direction="down"),
                            cls._cap_denom(li.hi ** k_exp, direction="up"),
                            undef,
                        )
                if li.lo > 0 and abs(float(ri.lo)) <= 50.0 and abs(float(ri.hi)) <= 50.0:
                    corners = [
                        float(li.lo) ** float(ri.lo),
                        float(li.lo) ** float(ri.hi),
                        float(li.hi) ** float(ri.lo),
                        float(li.hi) ** float(ri.hi),
                    ]
                    return cls._outward_float_enclosure(min(corners), max(corners), may_undef=undef)
                return ExactRatInterval.top()

        if isinstance(node, ast.IfExp):
            bi = cls.eval_expr_interval(node.body, env)
            oi = cls.eval_expr_interval(node.orelse, env)
            ti = bi.join(oi)
            return ExactRatInterval(ti.lo, ti.hi, True) if ti.lo is None else ti

        if isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name):
                fn = node.func.id
                if fn == "abs" and len(node.args) == 1:
                    ai = cls.eval_expr_interval(node.args[0], env)
                    if ai.lo is None or ai.hi is None:
                        return ExactRatInterval.top()
                    lo_a = Fraction(0) if (ai.lo <= 0 <= ai.hi) else min(abs(ai.lo), abs(ai.hi))
                    hi_a = max(abs(ai.lo), abs(ai.hi))
                    return ExactRatInterval.bounded(lo_a, hi_a, ai.may_undef)
                if fn in ("min", "max") and len(node.args) >= 2:
                    ivs = [cls.eval_expr_interval(a, env) for a in node.args]
                    if any(iv.lo is None or iv.hi is None for iv in ivs):
                        return ExactRatInterval.top()
                    undef = any(iv.may_undef for iv in ivs)
                    if fn == "min":
                        return ExactRatInterval.bounded(
                            min(iv.lo for iv in ivs if iv.lo is not None),
                            min(iv.hi for iv in ivs if iv.hi is not None),
                            undef,
                        )
                    return ExactRatInterval.bounded(
                        max(iv.lo for iv in ivs if iv.lo is not None),
                        max(iv.hi for iv in ivs if iv.hi is not None),
                        undef,
                    )
                if fn == "float" and len(node.args) == 1:
                    return cls.eval_expr_interval(node.args[0], env)
            if isinstance(node.func, ast.Attribute) and isinstance(node.func.value, ast.Name) and node.func.value.id == "math":
                attr = node.func.attr
                if attr == "tanh" and len(node.args) == 1:
                    ai = cls.eval_expr_interval(node.args[0], env)
                    if ai.lo is None or ai.hi is None:
                        return ExactRatInterval.bounded(Fraction(-1), Fraction(1), True)
                    if abs(float(ai.lo)) <= 30.0 and abs(float(ai.hi)) <= 30.0:
                        iv = cls._outward_float_enclosure(math.tanh(float(ai.lo)), math.tanh(float(ai.hi)), ai.may_undef)
                        return ExactRatInterval.bounded(max(Fraction(-1), iv.lo), min(Fraction(1), iv.hi), ai.may_undef)  # type: ignore[arg-type]
                    return ExactRatInterval.bounded(Fraction(-1), Fraction(1), ai.may_undef)
                if attr in ("sin", "cos") and len(node.args) == 1:
                    ai = cls.eval_expr_interval(node.args[0], env)
                    return ExactRatInterval.bounded(Fraction(-1), Fraction(1), ai.may_undef or ai.lo is None)
                if attr == "exp" and len(node.args) == 1:
                    ai = cls.eval_expr_interval(node.args[0], env)
                    if ai.lo is None or ai.hi is None or float(ai.hi) > 40.0:
                        return ExactRatInterval.top()
                    lo_e = math.exp(max(-40.0, float(ai.lo)))
                    hi_e = math.exp(min(40.0, float(ai.hi)))
                    iv = cls._outward_float_enclosure(lo_e, hi_e, ai.may_undef)
                    return ExactRatInterval.bounded(max(Fraction(0), iv.lo), iv.hi, ai.may_undef)  # type: ignore[arg-type]
                if attr == "sqrt" and len(node.args) == 1:
                    ai = cls.eval_expr_interval(node.args[0], env)
                    if not ai.is_non_negative():
                        return ExactRatInterval.top()
                    assert ai.lo is not None and ai.hi is not None
                    iv = cls._outward_float_enclosure(math.sqrt(float(ai.lo)), math.sqrt(float(ai.hi)), ai.may_undef)
                    return ExactRatInterval.bounded(max(Fraction(0), iv.lo), iv.hi, ai.may_undef)  # type: ignore[arg-type]
                if attr == "log" and len(node.args) == 1:
                    ai = cls.eval_expr_interval(node.args[0], env)
                    if not ai.is_strictly_positive():
                        return ExactRatInterval.top()
                    assert ai.lo is not None and ai.hi is not None
                    return cls._outward_float_enclosure(math.log(float(ai.lo)), math.log(float(ai.hi)), ai.may_undef)
                if attr == "hypot" and len(node.args) == 2:
                    a0 = cls.eval_expr_interval(node.args[0], env)
                    a1 = cls.eval_expr_interval(node.args[1], env)
                    if a0.lo is None or a0.hi is None or a1.lo is None or a1.hi is None:
                        return ExactRatInterval.top()
                    a0_lo = Fraction(0) if (a0.lo <= 0 <= a0.hi) else min(abs(a0.lo), abs(a0.hi))
                    a1_lo = Fraction(0) if (a1.lo <= 0 <= a1.hi) else min(abs(a1.lo), abs(a1.hi))
                    lo_h = max(a0_lo, a1_lo)
                    hi_h = max(abs(a0.lo), abs(a0.hi)) + max(abs(a1.lo), abs(a1.hi))
                    return ExactRatInterval.bounded(lo_h, hi_h, a0.may_undef or a1.may_undef)
        return ExactRatInterval.top()
