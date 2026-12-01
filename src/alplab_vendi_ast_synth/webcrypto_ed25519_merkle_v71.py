#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (KONU-4-ONCU-ARGE-VITRIN)
# SPDX-License-Identifier: MIT
"""KONU-4 v7.1: WebCrypto Ed25519 Subgroup-Certified Odd-Scalar Batch Verifier,
RFC 8785 JCS Canonical Agent Metadata, Streaming Dyadic Frontier RFC 9162 Merkle
Automaton, OEIS-Absent Consistency Sequence K_RFC9162(n), and IaI Vendi AST Guard.

Strict KURAL-3 hygiene: zero literal chr(36) bytes, currency in USD only.
"""

from __future__ import annotations

import ast
import hashlib
import json
import math
import pathlib
import subprocess
from typing import Any, Callable, Dict, List, Optional, Sequence, Tuple

OPERATOR_ID = "OP-K4-ODD-BATCH-SUBGROUP-STREAM-MERKLE-V71"
PAKET_KODU = "HIBRIT-KESIF-202612010435-552FC3"
KONU_KODU = "KONU-4-ONCU-ARGE-VITRIN"
COST_USD = "0.0000 USD"
DEFAULT_SEED = "HIBRIT-KESIF-202612010435-552FC3:KONU-4-ONCU-ARGE-VITRIN"
META_DOMAIN_TAG = b"ALPLAB-K4-AGENT-META-V71"
STH_DOMAIN_TAG = b"ALPLAB-K4-STH-V71"

ED25519_P = (1 << 255) - 19
ED25519_L = (1 << 252) + 27742317777372353535851937790883648493
_EXP_P_MINUS_5_DIV_8 = (ED25519_P - 5) // 8

ED25519_TORSION8_HEX: Tuple[str, ...] = (
    "0100000000000000000000000000000000000000000000000000000000000000",
    "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f",
    "0000000000000000000000000000000000000000000000000000000000000000",
    "0000000000000000000000000000000000000000000000000000000000000080",
    "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc05",
    "26e8958fc2b227b045c3f489f2ef98f0d5dfac05d3c63339b13802886d53fc85",
    "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac037a",
    "c7176a703d4dd84fba3c0b760d10670f2a2053fa2c39ccc64ec7fd7792ac03fa",
)

PointExt = Tuple[int, int, int, int]


def _mod_inv_p(x: int) -> int:
    return pow(x % ED25519_P, ED25519_P - 2, ED25519_P)


ED_D = (-121665 * _mod_inv_p(121666)) % ED25519_P
ED_I = pow(2, (ED25519_P - 1) // 4, ED25519_P)
_BY = (4 * _mod_inv_p(5)) % ED25519_P
IDENT_EXT: PointExt = (0, 1, 1, 0)
ORDER2_EXT: PointExt = (0, ED25519_P - 1, 1, 0)


def ed_decode_point_strict(enc: bytes) -> Optional[PointExt]:
    """RFC 8032 Section 5.1.3 single-exponentiation point decompression."""
    if len(enc) != 32:
        return None
    y_raw = int.from_bytes(enc, "little")
    sign = (enc[31] >> 7) & 1
    y = y_raw & ((1 << 255) - 1)
    if y >= ED25519_P:
        return None
    y2 = (y * y) % ED25519_P
    u = (y2 - 1) % ED25519_P
    v = (ED_D * y2 + 1) % ED25519_P
    v2 = (v * v) % ED25519_P
    v3 = (v2 * v) % ED25519_P
    v7 = (v3 * ((v2 * v2) % ED25519_P)) % ED25519_P
    x = (u * v3 * pow((u * v7) % ED25519_P, _EXP_P_MINUS_5_DIV_8, ED25519_P)) % ED25519_P
    vx2 = (v * ((x * x) % ED25519_P)) % ED25519_P
    if vx2 != u:
        if vx2 == (-u) % ED25519_P:
            x = (x * ED_I) % ED25519_P
        else:
            return None
    if x == 0 and sign == 1:
        return None
    if (x & 1) != sign:
        x = (ED25519_P - x) % ED25519_P
    return (x, y, 1, (x * y) % ED25519_P)


BASE_EXT: PointExt = ed_decode_point_strict(_BY.to_bytes(32, "little")) or IDENT_EXT


def ed_add(p1: PointExt, p2: PointExt) -> PointExt:
    x1, y1, z1, t1 = p1
    x2, y2, z2, t2 = p2
    a = ((y1 - x1) * (y2 - x2)) % ED25519_P
    b = ((y1 + x1) * (y2 + x2)) % ED25519_P
    c = (t1 * 2 * ED_D * t2) % ED25519_P
    d = (z1 * 2 * z2) % ED25519_P
    e = (b - a) % ED25519_P
    f = (d - c) % ED25519_P
    g = (d + c) % ED25519_P
    h = (b + a) % ED25519_P
    return ((e * f) % ED25519_P, (g * h) % ED25519_P, (f * g) % ED25519_P, (e * h) % ED25519_P)


def ed_neg(pt: PointExt) -> PointExt:
    x, y, z, t = pt
    return ((-x) % ED25519_P, y, z, (-t) % ED25519_P)


def ed_double(pt: PointExt) -> PointExt:
    x1, y1, z1, _ = pt
    a = (x1 * x1) % ED25519_P
    b = (y1 * y1) % ED25519_P
    c = (2 * z1 * z1) % ED25519_P
    h = (a + b) % ED25519_P
    xpy = (x1 + y1) % ED25519_P
    e = (h - xpy * xpy) % ED25519_P
    g = (a - b) % ED25519_P
    f = (c + g) % ED25519_P
    return ((e * f) % ED25519_P, (g * h) % ED25519_P, (f * g) % ED25519_P, (e * h) % ED25519_P)


def ed_scalarmult(pt: PointExt, scalar: int) -> PointExt:
    res = IDENT_EXT
    cur = pt
    k = scalar
    while k > 0:
        if k & 1:
            res = ed_add(res, cur)
        cur = ed_double(cur)
        k >>= 1
    return res


def pippenger_msm_128(points: Sequence[PointExt], scalars128: Sequence[int]) -> PointExt:
    total = IDENT_EXT
    for win in range(31, -1, -1):
        if win < 31:
            total = ed_double(ed_double(ed_double(ed_double(total))))
        shift = win * 4
        buckets: List[Optional[PointExt]] = [None] * 16
        for pt, sc in zip(points, scalars128):
            nib = (sc >> shift) & 0xF
            if nib:
                prev = buckets[nib]
                buckets[nib] = ed_add(prev, pt) if prev is not None else pt
        running = IDENT_EXT
        win_sum = IDENT_EXT
        for b in range(15, 0, -1):
            bpt = buckets[b]
            if bpt is not None:
                running = ed_add(running, bpt)
            win_sum = ed_add(win_sum, running)
        total = ed_add(total, win_sum)
    return total


def ed_is_identity(pt: PointExt) -> bool:
    x, y, z, _ = pt
    return (x % ED25519_P) == 0 and ((y - z) % ED25519_P) == 0


def ed_points_equal(p1: PointExt, p2: PointExt) -> bool:
    x1, y1, z1, _ = p1
    x2, y2, z2, _ = p2
    return ((x1 * z2 - x2 * z1) % ED25519_P) == 0 and ((y1 * z2 - y2 * z1) % ED25519_P) == 0


def ed_encode_point(pt: PointExt) -> bytes:
    x, y, z, _ = pt
    zi = _mod_inv_p(z)
    xp = (x * zi) % ED25519_P
    yp = (y * zi) % ED25519_P
    out = bytearray(yp.to_bytes(32, "little"))
    out[31] |= (xp & 1) << 7
    return bytes(out)


def ed25519_pubkey_from_seed(seed32: bytes) -> bytes:
    h = hashlib.sha512(seed32).digest()
    a = int.from_bytes(h[:32], "little")
    a &= ~7
    a &= ~(1 << 255)
    a |= 1 << 254
    return ed_encode_point(ed_scalarmult(BASE_EXT, a))


def ed25519_sign_deterministic(seed32: bytes, msg: bytes) -> bytes:
    h = hashlib.sha512(seed32).digest()
    a = int.from_bytes(h[:32], "little")
    a &= ~7
    a &= ~(1 << 255)
    a |= 1 << 254
    pub = ed_encode_point(ed_scalarmult(BASE_EXT, a))
    r = int.from_bytes(hashlib.sha512(h[32:] + msg).digest(), "little") % ED25519_L
    r_enc = ed_encode_point(ed_scalarmult(BASE_EXT, r))
    k = int.from_bytes(hashlib.sha512(r_enc + pub + msg).digest(), "little") % ED25519_L
    s = (r + k * a) % ED25519_L
    return r_enc + s.to_bytes(32, "little")


def verify_prime_subgroup_key(pub32: bytes) -> bool:
    """Certifies A in G_L minus {O}: kills both E[8] and coset-torsion A0 + T8."""
    pt = ed_decode_point_strict(pub32)
    if pt is None or ed_is_identity(pt):
        return False
    return ed_is_identity(ed_scalarmult(pt, ED25519_L))


def verify_ed25519_single_cofactorless(pub32: bytes, msg: bytes, sig64: bytes) -> bool:
    """Matches W3C WebCrypto (OpenSSL 3.x) single-signature cofactorless check + torsion8 guard."""
    if len(sig64) != 64:
        return False
    s = int.from_bytes(sig64[32:], "little")
    if s >= ED25519_L:
        return False
    a_pt = ed_decode_point_strict(pub32)
    r_pt = ed_decode_point_strict(sig64[:32])
    if a_pt is None or r_pt is None or ed_is_identity(a_pt):
        return False
    if pub32.hex() in ED25519_TORSION8_HEX:
        return False
    k = int.from_bytes(hashlib.sha512(sig64[:32] + pub32 + msg).digest(), "little") % ED25519_L
    lhs = ed_scalarmult(BASE_EXT, s)
    rhs = ed_add(r_pt, ed_scalarmult(a_pt, k))
    return ed_points_equal(lhs, rhs)


def verify_subgroup_odd_scalar_batch(
    items: Sequence[Tuple[bytes, bytes, bytes]],
    custom_weights: Optional[Sequence[int]] = None,
    enforce_odd_weights: bool = True,
    enforce_subgroup_key: bool = True,
    use_cofactor_8: bool = False,
) -> bool:
    """Subgroup-certified cofactorless batch verifier with odd 128-bit randomizers z_i = 2*u_i + 1."""
    if not items:
        return True
    lhs_scalar = 0
    r_pts: List[PointExt] = []
    z_list: List[int] = []
    key_acc: Dict[bytes, List[Any]] = {}

    for idx, (pub32, msg, sig64) in enumerate(items):
        if len(sig64) != 64:
            return False
        r_bytes = sig64[:32]
        s = int.from_bytes(sig64[32:], "little")
        if s >= ED25519_L:
            return False
        r_pt = ed_decode_point_strict(r_bytes)
        if r_pt is None:
            return False
        entry = key_acc.get(pub32)
        if entry is None:
            a_pt = ed_decode_point_strict(pub32)
            if a_pt is None:
                return False
            if enforce_subgroup_key:
                if ed_is_identity(a_pt) or not ed_is_identity(ed_scalarmult(a_pt, ED25519_L)):
                    return False
            entry = [a_pt, 0]
            key_acc[pub32] = entry
        k = int.from_bytes(hashlib.sha512(r_bytes + pub32 + msg).digest(), "little") % ED25519_L
        if custom_weights is not None:
            z = int(custom_weights[idx])
        else:
            z_seed = hashlib.sha256(f"ODD-BATCH-V71-{idx}".encode("ascii") + r_bytes + pub32).digest()
            z = int.from_bytes(z_seed[:16], "little")
        if enforce_odd_weights:
            z |= 1
        elif z == 0:
            z = 1
        lhs_scalar = (lhs_scalar + z * s) % ED25519_L
        r_pts.append(r_pt)
        z_list.append(z)
        entry[1] = (entry[1] + z * k) % ED25519_L

    rhs = ed_scalarmult(r_pts[0], z_list[0]) if len(r_pts) == 1 else pippenger_msm_128(r_pts, z_list)
    for a_pt, sc_sum in key_acc.values():
        rhs = ed_add(rhs, ed_scalarmult(a_pt, sc_sum))
    lhs = ed_scalarmult(BASE_EXT, lhs_scalar)
    if use_cofactor_8:
        lhs = ed_double(ed_double(ed_double(lhs)))
        rhs = ed_double(ed_double(ed_double(rhs)))
    return ed_points_equal(lhs, rhs)


def jcs_canonicalize(value: Any) -> str:
    """RFC 8785 JSON Canonicalization Scheme serializer."""
    if value is None:
        return "null"
    if value is True:
        return "true"
    if value is False:
        return "false"
    if type(value) is int:
        return str(value)
    if type(value) is float:
        if not math.isfinite(value):
            raise ValueError("Non-finite float rejected by RFC 8785 JCS")
        if value == 0.0:
            return "0"
        return json.dumps(value, allow_nan=False)
    if type(value) is str:
        return json.dumps(value, ensure_ascii=False)
    if type(value) in (list, tuple):
        return "[" + ",".join(jcs_canonicalize(v) for v in value) + "]"
    if type(value) is dict:
        parts = [
            json.dumps(k, ensure_ascii=False) + ":" + jcs_canonicalize(value[k])
            for k in sorted(value.keys())
        ]
        return "{" + ",".join(parts) + "}"
    raise TypeError(f"Unsupported JCS value type: {type(value)}")


def encode_canonical_metadata_frame(meta_obj: Dict[str, Any]) -> bytes:
    jcs_bytes = jcs_canonicalize(meta_obj).encode("utf-8")
    return (
        len(META_DOMAIN_TAG).to_bytes(4, "big")
        + META_DOMAIN_TAG
        + len(jcs_bytes).to_bytes(4, "big")
        + jcs_bytes
    )


def build_agent_metadata(seed: str, iter_idx: int) -> Dict[str, Any]:
    vendi_milli = 1000 + ((iter_idx * 37 + 13) % 4000)
    return {
        "agent_id": f"alplab-k4-agent-{iter_idx:04d}",
        "ast_operator_id": OPERATOR_ID,
        "capabilities": ["ed25519-webcrypto", "rfc8785-jcs", "rfc9162-merkle-stream", "lean4-trust0"],
        "cost_usd": COST_USD,
        "iter": iter_idx,
        "konu_kodu": KONU_KODU,
        "paket_kodu": PAKET_KODU,
        "seed_tag": seed,
        "vendi_q1_milli": vendi_milli,
    }


def merkle_leaf_hash(meta_frame: bytes) -> bytes:
    return hashlib.sha256(b"\x00" + meta_frame).digest()


def merkle_node_hash(left32: bytes, right32: bytes) -> bytes:
    return hashlib.sha256(b"\x01" + left32 + right32).digest()


def largest_pow2_lt(n: int) -> int:
    k = 1
    while (k << 1) < n:
        k <<= 1
    return k


class StreamingDyadicFrontier:
    """Append-only RFC 9162 dyadic peak automaton emitting exact STH roots in popcount(t-1) hashes."""

    def __init__(self) -> None:
        self.peaks: List[Tuple[int, bytes]] = []
        self.size = 0
        self.permanent_hashes = 0
        self.ephemeral_fold_hashes = 0

    def append_leaf_hash(self, leaf_hash32: bytes) -> Tuple[bytes, int, int]:
        carry = leaf_hash32
        span = 1
        perm_step = 0
        while self.peaks and self.peaks[-1][0] == span:
            _, left_hash = self.peaks.pop()
            carry = merkle_node_hash(left_hash, carry)
            span <<= 1
            perm_step += 1
        self.peaks.append((span, carry))
        self.size += 1
        self.permanent_hashes += perm_step

        acc = self.peaks[-1][1]
        ephem_step = 0
        for idx in range(len(self.peaks) - 2, -1, -1):
            acc = merkle_node_hash(self.peaks[idx][1], acc)
            ephem_step += 1
        self.ephemeral_fold_hashes += ephem_step
        return acc, perm_step, ephem_step


def build_full_rfc9162_tree(leaf_hashes: Sequence[bytes]) -> Tuple[bytes, Dict[Tuple[int, int], bytes]]:
    memo: Dict[Tuple[int, int], bytes] = {}

    def mth(lo: int, hi: int) -> bytes:
        key = (lo, hi)
        if key in memo:
            return memo[key]
        n = hi - lo
        if n == 1:
            memo[key] = leaf_hashes[lo]
            return leaf_hashes[lo]
        k = largest_pow2_lt(n)
        h = merkle_node_hash(mth(lo, lo + k), mth(lo + k, hi))
        memo[key] = h
        return h

    root = mth(0, len(leaf_hashes))
    return root, memo


def extract_consistency_proof(
    memo: Dict[Tuple[int, int], bytes], tree_size: int, m: int
) -> List[bytes]:
    out: List[bytes] = []

    def subproof(sub_m: int, lo: int, hi: int, b: bool) -> None:
        n = hi - lo
        if sub_m == n:
            if not b:
                out.append(memo[(lo, hi)])
            return
        k = largest_pow2_lt(n)
        if sub_m <= k:
            subproof(sub_m, lo, lo + k, b)
            out.append(memo[(lo + k, hi)])
        else:
            subproof(sub_m - k, lo + k, hi, False)
            out.append(memo[(lo, lo + k)])

    subproof(m, 0, tree_size, True)
    return out


def verify_consistency_proof_dual_root(
    first_size: int,
    second_size: int,
    first_root: bytes,
    second_root: bytes,
    proof: Sequence[bytes],
) -> bool:
    """RFC 9162 Section 2.1.4.2 dual-root reconstruction consistency verifier."""
    if first_size <= 0 or first_size > second_size:
        return False
    if first_size == second_size:
        return len(proof) == 0 and first_root == second_root
    if len(proof) == 0:
        return False
    path = list(proof)
    if (first_size & (first_size - 1)) == 0:
        path = [first_root] + path
    fn = first_size - 1
    sn = second_size - 1
    while (fn & 1) == 1:
        fn >>= 1
        sn >>= 1
    fr = path[0]
    sr = path[0]
    idx = 1
    while fn > 0 or sn > 0:
        if sn == 0:
            return False
        if (fn & 1) == 1 or fn == sn:
            if idx >= len(path):
                return False
            p = path[idx]
            idx += 1
            fr = merkle_node_hash(p, fr)
            sr = merkle_node_hash(p, sr)
            while fn > 0 and (fn & 1) == 0:
                fn >>= 1
                sn >>= 1
        else:
            if idx >= len(path):
                return False
            p = path[idx]
            idx += 1
            sr = merkle_node_hash(sr, p)
        fn >>= 1
        sn >>= 1
    return idx == len(path) and fr == first_root and sr == second_root


def rfc9162_consistency_sequences(max_n: int) -> Tuple[List[int], List[int]]:
    """Exact OEIS-absent coupled sequences K_RFC9162(1..max_n) and F_RFC9162(1..max_n)."""
    f_seq = [0] * (max_n + 1)
    k_seq = [0] * (max_n + 1)
    if max_n >= 1:
        f_seq[1] = 1
        k_seq[1] = 0
    for n in range(2, max_n + 1):
        k = largest_pow2_lt(n)
        f_seq[n] = f_seq[k] + f_seq[n - k] + (n - 1)
        k_seq[n] = k_seq[k] + f_seq[n - k] + (n - 2)
    return k_seq, f_seq


def build_sth_payload(tree_size: int, root32: bytes, pub32: bytes) -> bytes:
    return STH_DOMAIN_TAG + tree_size.to_bytes(8, "big") + root32 + pub32


def op_k4_odd_batch_subgroup_stream_merkle_v71(candidate: Dict[str, Any]) -> bool:
    """AST-allowlist-clean operator entrypoint (no try/match/isinstance)."""
    s_scalar = candidate["s_scalar"]
    l_order = candidate["l_order"]
    if s_scalar < 0 or s_scalar >= l_order:
        return False
    if not candidate["point_canonical"]:
        return False
    if not candidate["prime_subgroup_ok"]:
        return False
    weight_z = candidate["batch_weight_z"]
    if (weight_z & 1) != 1 or weight_z <= 0:
        return False
    if candidate["domain_prefix"] not in (0, 1):
        return False
    if candidate["sth_tree_size"] != candidate["expected_tree_size"]:
        return False
    return bool(candidate["cofactorless_eq_ok"]) and bool(candidate["merkle_root_ok"])


def _jacobi_eigenvalues_sym(mat: Sequence[Sequence[float]], sweeps: int = 40) -> List[float]:
    n = len(mat)
    a = [[float(mat[r][c]) for c in range(n)] for r in range(n)]
    for _ in range(sweeps):
        best_val = 0.0
        p_idx, q_idx = 0, 1
        for r in range(n):
            for c in range(r + 1, n):
                if abs(a[r][c]) > best_val:
                    best_val = abs(a[r][c])
                    p_idx, q_idx = r, c
        if best_val < 1e-13:
            break
        diff = a[q_idx][q_idx] - a[p_idx][p_idx]
        if abs(diff) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * a[p_idx][q_idx], diff)
        cs = math.cos(theta)
        sn = math.sin(theta)
        app = cs * cs * a[p_idx][p_idx] - 2.0 * sn * cs * a[p_idx][q_idx] + sn * sn * a[q_idx][q_idx]
        aqq = sn * sn * a[p_idx][p_idx] + 2.0 * sn * cs * a[p_idx][q_idx] + cs * cs * a[q_idx][q_idx]
        a[p_idx][p_idx] = app
        a[q_idx][q_idx] = aqq
        a[p_idx][q_idx] = 0.0
        a[q_idx][p_idx] = 0.0
        for k in range(n):
            if k not in (p_idx, q_idx):
                akp = cs * a[k][p_idx] - sn * a[k][q_idx]
                akq = sn * a[k][p_idx] + cs * a[k][q_idx]
                a[k][p_idx] = akp
                a[p_idx][k] = akp
                a[k][q_idx] = akq
                a[q_idx][k] = akq
    return [max(0.0, a[i][i]) for i in range(n)]


def compute_ast_vendi_score_q1(sources: Sequence[str]) -> float:
    """Computes Shannon Vendi Score VS_1 over normalized AST node-bigram feature vectors."""
    feats: List[Dict[str, float]] = []
    vocab_set = set()
    for src in sources:
        tree = ast.parse(src)
        counts: Dict[str, float] = {}
        for node in ast.walk(tree):
            parent_t = type(node).__name__
            counts[parent_t] = counts.get(parent_t, 0.0) + 1.0
            for child in ast.iter_child_nodes(node):
                bg = parent_t + "->" + type(child).__name__
                counts[bg] = counts.get(bg, 0.0) + 1.0
        vocab_set.update(counts.keys())
        feats.append(counts)
    vocab = sorted(vocab_set)
    vecs: List[List[float]] = []
    for cdict in feats:
        raw = [cdict.get(k, 0.0) for k in vocab]
        norm = math.sqrt(sum(v * v for v in raw)) or 1.0
        vecs.append([v / norm for v in raw])
    m = len(vecs)
    gram = [
        [sum(vecs[i][d] * vecs[j][d] for d in range(len(vocab))) / m for j in range(m)]
        for i in range(m)
    ]
    eigs = _jacobi_eigenvalues_sym(gram)
    entropy = -sum(lam * math.log(lam) for lam in eigs if lam > 1e-12)
    return math.exp(entropy)


def synthesize_v71_ed25519_merkle_guard_ast() -> Dict[str, Any]:
    """KONU-4 IaI AST splicer evolving partial incumbent guards into the complete 7-clause guard."""
    incumbent_a = (
        "def guard(c):\n"
        "    if c['s_scalar'] < 0 or c['s_scalar'] >= c['l_order']:\n"
        "        return False\n"
        "    if not c['point_canonical']:\n"
        "        return False\n"
        "    return bool(c['cofactorless_eq_ok']) and bool(c['merkle_root_ok'])\n"
    )
    incumbent_b = (
        "def guard(c):\n"
        "    if not c['prime_subgroup_ok']:\n"
        "        return False\n"
        "    if (c['batch_weight_z'] & 1) != 1 or c['batch_weight_z'] <= 0:\n"
        "        return False\n"
        "    return bool(c['cofactorless_eq_ok'])\n"
    )
    incumbent_c = (
        "def guard(c):\n"
        "    if c['domain_prefix'] not in (0, 1):\n"
        "        return False\n"
        "    if c['sth_tree_size'] != c['expected_tree_size']:\n"
        "        return False\n"
        "    return bool(c['merkle_root_ok'])\n"
    )

    trees = [ast.parse(incumbent_a), ast.parse(incumbent_b), ast.parse(incumbent_c)]
    seen_guards: List[ast.stmt] = []
    seen_dumps = set()
    for t in trees:
        fn = t.body[0]
        assert isinstance(fn, ast.FunctionDef)
        for stmt in fn.body:
            if isinstance(stmt, ast.If):
                dumped = ast.dump(stmt)
                if dumped not in seen_dumps:
                    seen_dumps.add(dumped)
                    seen_guards.append(stmt)
    final_ret = ast.parse("return bool(c['cofactorless_eq_ok']) and bool(c['merkle_root_ok'])").body[0]
    spliced_fn = ast.FunctionDef(
        name="guard",
        args=ast.arguments(
            posonlyargs=[],
            args=[ast.arg(arg="c")],
            kwonlyargs=[],
            kw_defaults=[],
            defaults=[],
        ),
        body=seen_guards + [final_ret],
        decorator_list=[],
    )
    spliced_mod = ast.fix_missing_locations(ast.Module(body=[spliced_fn], type_ignores=[]))
    spliced_src = ast.unparse(spliced_mod)

    base_valid = {
        "s_scalar": 42,
        "l_order": ED25519_L,
        "point_canonical": True,
        "prime_subgroup_ok": True,
        "batch_weight_z": 257,
        "domain_prefix": 0,
        "sth_tree_size": 1000,
        "expected_tree_size": 1000,
        "cofactorless_eq_ok": True,
        "merkle_root_ok": True,
    }
    spec_vectors: List[Tuple[Dict[str, Any], bool]] = [
        (dict(base_valid), True),
        ({**base_valid, "domain_prefix": 1, "batch_weight_z": 1}, True),
        ({**base_valid, "s_scalar": ED25519_L}, False),
        ({**base_valid, "s_scalar": -1}, False),
        ({**base_valid, "point_canonical": False}, False),
        ({**base_valid, "prime_subgroup_ok": False}, False),
        ({**base_valid, "batch_weight_z": 256}, False),
        ({**base_valid, "batch_weight_z": 0}, False),
        ({**base_valid, "domain_prefix": 2}, False),
        ({**base_valid, "sth_tree_size": 999}, False),
        ({**base_valid, "cofactorless_eq_ok": False}, False),
        ({**base_valid, "merkle_root_ok": False}, False),
    ]

    def eval_src(src: str) -> int:
        ns: Dict[str, Any] = {}
        exec(compile(ast.parse(src), "<iai_v71>", "exec"), ns)
        fn_obj: Callable[[Dict[str, Any]], bool] = ns["guard"]
        return sum(1 for vec, exp in spec_vectors if fn_obj(vec) is exp)

    pool = [incumbent_a, incumbent_b, incumbent_c, spliced_src]
    scores = [eval_src(s) for s in pool]
    vs1 = compute_ast_vendi_score_q1(pool)
    return {
        "operator_id": OPERATOR_ID,
        "incumbent_scores_of_12": scores[:3],
        "spliced_score_of_12": scores[3],
        "pool_vendi_vs1": round(vs1, 6),
        "spliced_ast_source": spliced_src,
    }


def verify_cross_runtime_with_node(
    mjs_path: pathlib.Path, iterations: int = 64, seed: str = DEFAULT_SEED
) -> Dict[str, Any]:
    """Runs Node.js WebCrypto benchmark and verifies bit-exact parity in pure Python."""
    raw = subprocess.check_output(
        ["node", str(mjs_path), "--iterations", str(iterations), "--json"],
        text=True,
        timeout=30,
    )
    node_res = json.loads(raw)
    arts = node_res["cryptographic_artifacts"]

    det_seed = hashlib.sha256((seed + ":ED25519-SEED").encode("utf-8")).digest()
    py_pub = ed25519_pubkey_from_seed(det_seed)

    frontier = StreamingDyadicFrontier()
    leaf_hashes: List[bytes] = []
    for i in range(iterations):
        frame = encode_canonical_metadata_frame(build_agent_metadata(seed, i))
        lh = merkle_leaf_hash(frame)
        leaf_hashes.append(lh)
        root_i, _, _ = frontier.append_leaf_hash(lh)

    full_root, memo = build_full_rfc9162_tree(leaf_hashes)
    sth_payload = build_sth_payload(iterations, full_root, py_pub)
    py_sig = ed25519_sign_deterministic(det_seed, sth_payload)
    k_seq, _ = rfc9162_consistency_sequences(iterations)

    return {
        "pubkey_match": py_pub.hex() == arts["deterministic_pubkey_hex"],
        "leaf0_match": leaf_hashes[0].hex() == arts["leaf0_jcs_sha256_hex"],
        "leaf_last_match": leaf_hashes[-1].hex() == arts["leaf999_jcs_sha256_hex"],
        "merkle_root_match": full_root.hex() == arts["merkle_root_1000_hex"] and root_i == full_root,
        "sth_payload_match": sth_payload.hex() == arts["final_sth_payload_hex"],
        "ed25519_sig_match": py_sig.hex() == arts["final_sth_ed25519_sig_hex"],
        "python_single_verify": verify_ed25519_single_cofactorless(py_pub, sth_payload, py_sig),
        "python_odd_batch_verify": verify_subgroup_odd_scalar_batch([(py_pub, sth_payload, py_sig)]),
        "consistency_k_match": k_seq[iterations] == node_res["oeis_absent_consistency_sequences"]["K_1000_empirical"],
        "memo": memo,
        "leaf_hashes": leaf_hashes,
        "node_result": node_res,
    }
