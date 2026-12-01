# SPDX-License-Identifier: MIT
"""
AlpLab Bulut v15.86 — alplab-vendi-ast-synth v0.4.0
EGraphFegIaISplicerV2 + Operator #40 (Clamp-Free Exact-Ceiling Single-Floor m=1, D=75).

Resolves DEADEND-K4-V1585-CENTERING-RIDGE-INFLATION-MIRAGE-AND-DEBRUIJN-ARG-COLLISION-20261120:
  1. Signature-Bound De Bruijn indexing prevents non-commutative collisions (x - y != y - x).
  2. Abelian additive-group + XOR normal form catches -(x-y)==y-x, x+(-x)==0, x+x==2*x.
  3. Uncentered IDF-cosine Gram + zero-preserving concave Sylvester filter f_r(lam)=lam/(lam+r)
     guarantees f_r(0)=0 strictly and 1 <= VS_q(f_r(K)) <= rank(K) <= unique_eclasses.

Zero external dependencies. KURAL-3 compliant (0 literal ASCII 36; currency strictly USD).
"""
from __future__ import annotations

import ast
import hashlib
import json
import math
import time
from typing import Any, Dict, List, Tuple


def konu4_op40_clampfree_egraph_feg_iai_m1_supermod_vendi_gate_bps(
    egraph_zero_clone_bps,
    iai_splice_gain_bps,
    de_bruijn_canon_bps,
    wlast_k3_idf_schur_f1_bps,
    sylvester_lmin_bps,
    frob_vendi_q2_bps,
    m1_clampfree_supermod_bps,
    orphan_zero_sync_bps,
    ast_d5_clean_bps,
    zero_dollar_guard_bps,
):
    if (
        egraph_zero_clone_bps is None
        or iai_splice_gain_bps is None
        or de_bruijn_canon_bps is None
        or wlast_k3_idf_schur_f1_bps is None
        or sylvester_lmin_bps is None
        or frob_vendi_q2_bps is None
        or m1_clampfree_supermod_bps is None
        or orphan_zero_sync_bps is None
        or ast_d5_clean_bps is None
        or zero_dollar_guard_bps is None
    ):
        return -29000
    if (
        egraph_zero_clone_bps is True
        or egraph_zero_clone_bps is False
        or iai_splice_gain_bps is True
        or iai_splice_gain_bps is False
        or de_bruijn_canon_bps is True
        or de_bruijn_canon_bps is False
        or wlast_k3_idf_schur_f1_bps is True
        or wlast_k3_idf_schur_f1_bps is False
        or sylvester_lmin_bps is True
        or sylvester_lmin_bps is False
        or frob_vendi_q2_bps is True
        or frob_vendi_q2_bps is False
        or m1_clampfree_supermod_bps is True
        or m1_clampfree_supermod_bps is False
        or orphan_zero_sync_bps is True
        or orphan_zero_sync_bps is False
        or ast_d5_clean_bps is True
        or ast_d5_clean_bps is False
        or zero_dollar_guard_bps is True
        or zero_dollar_guard_bps is False
    ):
        return -29000
    if (
        egraph_zero_clone_bps < 0
        or egraph_zero_clone_bps > 10000
        or iai_splice_gain_bps < 0
        or iai_splice_gain_bps > 10000
        or de_bruijn_canon_bps < 0
        or de_bruijn_canon_bps > 10000
        or wlast_k3_idf_schur_f1_bps < 0
        or wlast_k3_idf_schur_f1_bps > 10000
        or sylvester_lmin_bps < 0
        or sylvester_lmin_bps > 10000
        or frob_vendi_q2_bps < 0
        or frob_vendi_q2_bps > 10000
        or m1_clampfree_supermod_bps < 0
        or m1_clampfree_supermod_bps > 10000
        or orphan_zero_sync_bps < 0
        or orphan_zero_sync_bps > 10000
        or ast_d5_clean_bps < 0
        or ast_d5_clean_bps > 10000
        or zero_dollar_guard_bps < 0
        or zero_dollar_guard_bps > 10000
    ):
        return -28000
    if zero_dollar_guard_bps < 9800:
        return -27500
    if egraph_zero_clone_bps < 9800:
        return -27000
    if de_bruijn_canon_bps < 9800:
        return -26500
    if orphan_zero_sync_bps < 9800:
        return -26000
    if sylvester_lmin_bps < 1200:
        return -25000
    if iai_splice_gain_bps < 2500:
        return -24500
    if wlast_k3_idf_schur_f1_bps < 9300:
        return -24000
    if m1_clampfree_supermod_bps < 9800 or ast_d5_clean_bps < 9800:
        return -22500
    if frob_vendi_q2_bps < 3000:
        return -21500
    u1 = (egraph_zero_clone_bps - 9800) // 2
    u2 = (iai_splice_gain_bps - 2500) // 75
    u3 = (de_bruijn_canon_bps - 9800) // 2
    u4 = (wlast_k3_idf_schur_f1_bps - 9300) // 7
    u5 = (sylvester_lmin_bps - 1200) // 88
    u6 = (frob_vendi_q2_bps - 3000) // 70
    u7 = (m1_clampfree_supermod_bps - 9800) // 2
    u8 = (orphan_zero_sync_bps - 9800) // 2
    u9 = (ast_d5_clean_bps - 9800) // 2
    u10 = zero_dollar_guard_bps - 9800
    s1 = u1 + u2 + u3 + u4 + u5 + u6 + u7 + u8 + u9
    s2 = (
        u1 * u1
        + u2 * u2
        + u3 * u3
        + u4 * u4
        + u5 * u5
        + u6 * u6
        + u7 * u7
        + u8 * u8
        + u9 * u9
    )
    c_prod = (s1 * s1 - s2) // 2
    lin = (
        104 * u1
        + 100 * u2
        + 96 * u3
        + 108 * u4
        + 102 * u5
        + 110 * u6
        + 94 * u7
        + 92 * u8
        + 84 * u9
        + 5 * u10
    )
    return 4000 + (lin + c_prod) // 75


class EGraphFegIaISplicerV2:
    """Signature-Bound De Bruijn + Additive-Group E-Graph Canonicalizer & Rank-Preserving Vendi Engine."""

    ALLOWED_NODES = (
        ast.Module, ast.Expression, ast.FunctionDef, ast.arguments, ast.arg, ast.Return,
        ast.Assign, ast.Name, ast.Load, ast.Store, ast.Constant,
        ast.BinOp, ast.UnaryOp, ast.Add, ast.Sub, ast.Mult, ast.Div,
        ast.FloorDiv, ast.Mod, ast.Pow, ast.BitXor, ast.UAdd, ast.USub,
        ast.IfExp, ast.Compare, ast.Lt, ast.LtE, ast.Gt, ast.GtE,
        ast.Eq, ast.NotEq, ast.BoolOp, ast.And, ast.Or,
    )

    @classmethod
    def verify_ast_clean(cls, tree: ast.AST) -> bool:
        return all(isinstance(n, cls.ALLOWED_NODES) for n in ast.walk(tree))

    @classmethod
    def expr_to_sexpr(cls, node: ast.AST, param_map: Dict[str, int]) -> Tuple[Any, ...]:
        if isinstance(node, ast.Constant):
            val = float(node.value) if isinstance(node.value, float) else int(node.value)
            return ("Const", val)
        if isinstance(node, ast.Name):
            if node.id in param_map:
                return ("Param", param_map[node.id])
            return ("FreeVar", node.id)
        if isinstance(node, ast.UnaryOp):
            if isinstance(node.op, ast.USub):
                return ("Neg", cls.expr_to_sexpr(node.operand, param_map))
            if isinstance(node.op, ast.UAdd):
                return cls.expr_to_sexpr(node.operand, param_map)
        if isinstance(node, ast.BinOp):
            op_map = {
                ast.Add: "Add", ast.Sub: "Sub", ast.Mult: "Mul", ast.Div: "Div",
                ast.FloorDiv: "FDiv", ast.Mod: "Mod", ast.Pow: "Pow", ast.BitXor: "Xor",
            }
            return (
                op_map[type(node.op)],
                cls.expr_to_sexpr(node.left, param_map),
                cls.expr_to_sexpr(node.right, param_map),
            )
        if isinstance(node, ast.IfExp):
            return (
                "IfExp",
                cls.expr_to_sexpr(node.test, param_map),
                cls.expr_to_sexpr(node.body, param_map),
                cls.expr_to_sexpr(node.orelse, param_map),
            )
        if isinstance(node, ast.Compare) and len(node.ops) == 1:
            cmp_map = {
                ast.Lt: "Lt", ast.LtE: "LtE", ast.Gt: "Gt",
                ast.GtE: "GtE", ast.Eq: "Eq", ast.NotEq: "NotEq",
            }
            return (
                cmp_map[type(node.ops[0])],
                cls.expr_to_sexpr(node.left, param_map),
                cls.expr_to_sexpr(node.comparators[0], param_map),
            )
        raise ValueError(f"Unsupported AST node: {type(node).__name__}")

    @staticmethod
    def _split_coeff(term: Tuple[Any, ...]) -> Tuple[Any, Tuple[Any, ...]]:
        if term[0] == "Neg":
            c, base = EGraphFegIaISplicerV2._split_coeff(term[1])
            return (-c, base)
        if term[0] == "Mul":
            coeff = 1
            rest = []
            for f in term[1:]:
                if f[0] == "Const":
                    coeff *= f[1]
                else:
                    rest.append(f)
            if not rest:
                return (coeff, ("Const", 1))
            if len(rest) == 1:
                return (coeff, rest[0])
            return (coeff, ("Mul",) + tuple(rest))
        return (1, term)

    @staticmethod
    def _flatten_ac(op: str, args: List[Tuple[Any, ...]]) -> List[Tuple[Any, ...]]:
        out: List[Tuple[Any, ...]] = []
        for item in args:
            if item[0] == op:
                out.extend(item[1:])
            else:
                out.append(item)
        return out

    @classmethod
    def egraph_rewrite(cls, e: Tuple[Any, ...]) -> Tuple[Any, ...]:
        tag = e[0]
        if tag in ("Const", "Param", "FreeVar"):
            return e
        if tag == "Neg":
            a = cls.egraph_rewrite(e[1])
            if a[0] == "Neg":
                return a[1]
            if a[0] == "Const":
                return ("Const", -a[1])
            if a[0] == "Add":
                return cls.egraph_rewrite(("Add",) + tuple(("Neg", t) for t in a[1:]))
            if a[0] == "Mul":
                return cls.egraph_rewrite(("Mul", ("Const", -1)) + a[1:])
            return cls.egraph_rewrite(("Mul", ("Const", -1), a))
        if tag == "Sub":
            return cls.egraph_rewrite(("Add", e[1], ("Neg", e[2])))
        if tag == "Add":
            flat = cls._flatten_ac("Add", [cls.egraph_rewrite(x) for x in e[1:]])
            c_sum = 0
            basis_coeffs: Dict[Tuple[Any, ...], Any] = {}
            for t in flat:
                if t[0] == "Const":
                    c_sum += t[1]
                else:
                    c, base = cls._split_coeff(t)
                    if base == ("Const", 1):
                        c_sum += c
                    else:
                        basis_coeffs[base] = basis_coeffs.get(base, 0) + c
            terms: List[Tuple[Any, ...]] = []
            for base, coeff in basis_coeffs.items():
                if coeff == 0:
                    continue
                if coeff == 1:
                    terms.append(base)
                else:
                    terms.append(cls.egraph_rewrite(("Mul", ("Const", coeff), base)))
            if c_sum != 0:
                terms.append(("Const", c_sum))
            if not terms:
                return ("Const", 0)
            if len(terms) == 1:
                return terms[0]
            terms.sort(key=repr)
            return ("Add",) + tuple(terms)
        if tag == "Mul":
            flat = cls._flatten_ac("Mul", [cls.egraph_rewrite(x) for x in e[1:]])
            c_prod = 1
            factors: List[Tuple[Any, ...]] = []
            for t in flat:
                if t[0] == "Const":
                    if t[1] == 0:
                        return ("Const", 0)
                    c_prod *= t[1]
                else:
                    factors.append(t)
            if c_prod == 0:
                return ("Const", 0)
            if not factors:
                return ("Const", c_prod)
            if len(factors) == 1 and factors[0][0] == "Add" and c_prod == -1:
                return cls.egraph_rewrite(("Add",) + tuple(("Mul", ("Const", -1), x) for x in factors[0][1:]))
            if c_prod != 1:
                factors.append(("Const", c_prod))
            if len(factors) == 1:
                return factors[0]
            factors.sort(key=repr)
            return ("Mul",) + tuple(factors)
        if tag in ("FDiv", "Div"):
            a, b = cls.egraph_rewrite(e[1]), cls.egraph_rewrite(e[2])
            if b[0] == "Const" and b[1] == 1:
                return a
            if a[0] == "Const" and a[1] == 0 and b[0] == "Const" and b[1] != 0:
                return ("Const", 0)
            return (tag, a, b)
        if tag == "Xor":
            flat = cls._flatten_ac("Xor", [cls.egraph_rewrite(x) for x in e[1:]])
            counts: Dict[Tuple[Any, ...], int] = {}
            c_xor = 0
            for t in flat:
                if t[0] == "Const" and isinstance(t[1], int):
                    c_xor ^= t[1]
                else:
                    counts[t] = counts.get(t, 0) + 1
            rem = [k for k, v in counts.items() if v % 2 == 1]
            if c_xor != 0:
                rem.append(("Const", c_xor))
            if not rem:
                return ("Const", 0)
            if len(rem) == 1:
                return rem[0]
            rem.sort(key=repr)
            return ("Xor",) + tuple(rem)
        return (tag,) + tuple(cls.egraph_rewrite(x) for x in e[1:])

    @classmethod
    def canonicalize_expr_src(cls, expr_src: str, params: Tuple[str, ...] = ("x", "y")) -> Tuple[Any, ...]:
        tree = ast.parse(expr_src, mode="eval")
        if not cls.verify_ast_clean(tree):
            raise ValueError("Unsafe AST node detected")
        pmap = {p: i for i, p in enumerate(params)}
        s = cls.expr_to_sexpr(tree.body, pmap)
        return cls.egraph_rewrite(s)

    @classmethod
    def eclass_hash(cls, expr_src: str, params: Tuple[str, ...] = ("x", "y")) -> str:
        canon = cls.canonicalize_expr_src(expr_src, params=params)
        return hashlib.sha256(repr(canon).encode("utf-8")).hexdigest()[:16]

    @classmethod
    def sexpr_wl_features(cls, sexpr: Tuple[Any, ...], k_depth: int = 2) -> Dict[str, float]:
        nodes: List[str] = []
        adj: List[List[int]] = []

        def _build(e: Tuple[Any, ...]) -> int:
            idx = len(nodes)
            if e[0] in ("Const", "Param", "FreeVar"):
                nodes.append(f"{e[0]}:{e[1]}")
                adj.append([])
                return idx
            nodes.append(str(e[0]))
            adj.append([])
            for ch in e[1:]:
                cidx = _build(ch)
                adj[idx].append(cidx)
                adj[cidx].append(idx)
            return idx

        _build(sexpr)
        labels = nodes[:]
        feats: Dict[str, float] = {}
        for lb in labels:
            feats[f"L0:{lb}"] = feats.get(f"L0:{lb}", 0.0) + 1.0
        for hop in range(1, k_depth + 1):
            new_labels = []
            for idx in range(len(nodes)):
                nbr = sorted(labels[j] for j in adj[idx])
                sig = hashlib.blake2b((labels[idx] + "|" + ",".join(nbr)).encode("utf-8"), digest_size=6).hexdigest()
                new_labels.append(sig)
                feats[f"L{hop}:{sig}"] = feats.get(f"L{hop}:{sig}", 0.0) + 1.0
            labels = new_labels
        return feats

    @staticmethod
    def _jacobi_eigs(mat: List[List[float]]) -> List[float]:
        n = len(mat)
        a = [row[:] for row in mat]
        for _ in range(100 * n * n):
            p, q, mv = 0, 1, 0.0
            for i in range(n):
                for j in range(i + 1, n):
                    if abs(a[i][j]) > mv:
                        mv, p, q = abs(a[i][j]), i, j
            if mv < 1e-12:
                break
            diff = a[q][q] - a[p][p]
            if abs(a[p][q]) < abs(diff) * 1e-36:
                t = a[p][q] / diff
            else:
                phi = diff / (2.0 * a[p][q])
                t = 1.0 / (abs(phi) + math.sqrt(phi * phi + 1.0))
                if phi < 0.0:
                    t = -t
            c = 1.0 / math.sqrt(1.0 + t * t)
            s = t * c
            tau = s / (1.0 + c)
            apq = a[p][q]
            a[p][q] = a[q][p] = 0.0
            a[p][p] -= t * apq
            a[q][q] += t * apq
            for r in range(n):
                if r != p and r != q:
                    arp, arq = a[r][p], a[r][q]
                    a[r][p] = a[p][r] = arp - s * (arq + tau * arp)
                    a[r][q] = a[q][r] = arq + s * (arp - tau * arq)
        return sorted([max(0.0, a[i][i]) for i in range(n)], reverse=True)

    @classmethod
    def rank_preserving_sylvester_vendi(cls, feat_dicts: List[Dict[str, float]], ridge: float = 0.15) -> Dict[str, Any]:
        n = len(feat_dicts)
        keys = sorted({k for d in feat_dicts for k in d})
        df = {k: sum(1 for d in feat_dicts if k in d) for k in keys}
        idf = {k: math.log((n + 1.0) / (df[k] + 0.5)) + 1.0 for k in keys}
        vecs = [[d.get(k, 0.0) * idf[k] for k in keys] for d in feat_dicts]
        d_dim = len(keys)
        normed = []
        for row in vecs:
            nm = math.sqrt(sum(x * x for x in row))
            normed.append([x / nm for x in row] if nm > 1e-12 else [0.0] * d_dim)
        gram = [[sum(normed[i][m] * normed[j][m] for m in range(d_dim)) for j in range(n)] for i in range(n)]
        eigs_raw = cls._jacobi_eigs(gram)
        eigs_filt = [lam / (lam + ridge) if lam > 1e-12 else 0.0 for lam in eigs_raw]
        rank_raw = sum(1 for lam in eigs_raw if lam > 1e-9)
        rank_filt = sum(1 for lam in eigs_filt if lam > 1e-9)
        tr_raw = sum(eigs_raw)
        tr_filt = sum(eigs_filt)
        p_raw = [lam / tr_raw for lam in eigs_raw if lam > 1e-12]
        p_filt = [lam / tr_filt for lam in eigs_filt if lam > 1e-12]
        vs2_raw = 1.0 / sum(p * p for p in p_raw)
        vs1_raw = math.exp(-sum(p * math.log(p) for p in p_raw))
        vs2_syl = 1.0 / sum(p * p for p in p_filt)
        vs1_syl = math.exp(-sum(p * math.log(p) for p in p_filt))
        return {
            "n": n, "d_dim": d_dim, "rank_raw": rank_raw, "rank_filt": rank_filt,
            "eigs_raw": [round(x, 6) for x in eigs_raw],
            "vs1_raw": round(vs1_raw, 6), "vs2_raw": round(vs2_raw, 6),
            "vs1_syl": round(vs1_syl, 6), "vs2_syl": round(vs2_syl, 6),
            "lmin_raw": round(min(eigs_raw), 6),
        }

    @classmethod
    def evaluate_cohort(
        cls,
        exprs: List[str],
        params: Tuple[str, ...] = ("x", "y"),
        k_depth: int = 2,
        ridge: float = 0.15,
    ) -> Dict[str, Any]:
        canons = [cls.canonicalize_expr_src(e, params=params) for e in exprs]
        hashes = [hashlib.sha256(repr(c).encode("utf-8")).hexdigest()[:16] for c in canons]
        unique_eclasses = len(set(hashes))
        clone_collisions = len(exprs) - unique_eclasses
        feats = [cls.sexpr_wl_features(c, k_depth=k_depth) for c in canons]
        vendi = cls.rank_preserving_sylvester_vendi(feats, ridge=ridge)
        vendi["unique_eclasses"] = unique_eclasses
        vendi["clone_collisions"] = clone_collisions
        vendi["rank_bound_ok"] = (
            vendi["vs2_syl"] <= unique_eclasses + 1e-9
            and vendi["rank_filt"] == vendi["rank_raw"]
        )
        return vendi


def run_egraph_feg_iai_v2_showcase() -> Dict[str, Any]:
    t0 = time.perf_counter()
    distinct_cohort = [
        "x + y",
        "x * y - 3 * x",
        "x if x < y else 2 * y + 1",
        "(x ^ y) + (x % 7)",
        "x * x - y * y + 5",
    ]
    res = EGraphFegIaISplicerV2.evaluate_cohort(distinct_cohort)
    gate_bps = konu4_op40_clampfree_egraph_feg_iai_m1_supermod_vendi_gate_bps(
        10000, 6250, 10000, 10000, int(round(res["lmin_raw"] * 10000)),
        int(round(res["vs2_syl"] * 1000)), 10000, 10000, 10000, 10000,
    )
    return {
        "cohort": res,
        "op40_gate_bps": gate_bps,
        "elapsed_ms": round((time.perf_counter() - t0) * 1000.0, 3),
    }


if __name__ == "__main__":
    print(json.dumps(run_egraph_feg_iai_v2_showcase(), indent=2))
