#!/usr/bin/env python3
# SPDX-FileCopyrightText: 2026 AlpLab Research (fsporkulubu9@gmail.com)
# SPDX-License-Identifier: MIT
"""Lexicographic Cone-Distortion Provenance-Semiring Colored E-Graph Engine (v3.9.0)."""
from __future__ import annotations

import dataclasses
from fractions import Fraction
from typing import Any, Dict, List, Optional, Sequence, Set, Tuple


@dataclasses.dataclass(frozen=True)
class ConeSemiringWeightV39:
    """Element of S_cone = (Q>=0 x N) U {inf}, ordered lexicographically by:
      1) Exact rational weighted L2 PAV cone distortion d_cone in Q>=0
      2) Derivation rewrite step count steps in N.
    """
    is_inf: bool
    distortion_q: Fraction = Fraction(0, 1)
    steps: int = 0

    @staticmethod
    def inf() -> "ConeSemiringWeightV39":
        return ConeSemiringWeightV39(True, Fraction(0, 1), 0)

    @staticmethod
    def one() -> "ConeSemiringWeightV39":
        return ConeSemiringWeightV39(False, Fraction(0, 1), 0)

    @staticmethod
    def fin(distortion_q: Fraction, steps: int) -> "ConeSemiringWeightV39":
        if distortion_q < 0 or steps < 0:
            raise ValueError("ConeSemiringWeightV39 requires non-negative distortion and steps")
        return ConeSemiringWeightV39(False, Fraction(distortion_q), int(steps))

    def lex_key(self) -> Tuple[int, Fraction, int]:
        if self.is_inf:
            return (1, Fraction(0, 1), 0)
        return (0, self.distortion_q, self.steps)

    def add(self, other: "ConeSemiringWeightV39") -> "ConeSemiringWeightV39":
        if self.is_inf:
            return other
        if other.is_inf:
            return self
        return self if self.lex_key() <= other.lex_key() else other

    def mul(self, other: "ConeSemiringWeightV39") -> "ConeSemiringWeightV39":
        if self.is_inf or other.is_inf:
            return ConeSemiringWeightV39.inf()
        return ConeSemiringWeightV39(False, self.distortion_q + other.distortion_q, self.steps + other.steps)

    def strictly_better_than(self, other: "ConeSemiringWeightV39") -> bool:
        if self.is_inf:
            return False
        if other.is_inf:
            return True
        return self.lex_key() < other.lex_key()


TOP_CTX = "topCtx"
VERON_GE3 = "veronGe3"
VERON_LT3 = "veronLt3"
DIST_LE_INC = "distLeInc"
DIST_GT_INC = "distGtInc"
ALL_CONTEXTS_V39 = (TOP_CTX, VERON_GE3, VERON_LT3, DIST_LE_INC, DIST_GT_INC)
COMPLEMENT_GUARD_V39: Dict[str, Optional[str]] = {
    TOP_CTX: None,
    VERON_GE3: VERON_LT3,
    VERON_LT3: VERON_GE3,
    DIST_LE_INC: DIST_GT_INC,
    DIST_GT_INC: DIST_LE_INC,
}


@dataclasses.dataclass(frozen=True)
class PricingEnvV39:
    d_km: int
    cap_d_km: int
    kaset_k: int


@dataclasses.dataclass(frozen=True)
class ConeTermV39:
    op: str
    args: Tuple[Any, ...] = ()

    @staticmethod
    def lit(c: int) -> "ConeTermV39":
        return ConeTermV39("lit", (int(c),))

    @staticmethod
    def var_d() -> "ConeTermV39":
        return ConeTermV39("varD", ())

    @staticmethod
    def var_cap_d() -> "ConeTermV39":
        return ConeTermV39("varCapD", ())

    @staticmethod
    def veron_disc_bps() -> "ConeTermV39":
        return ConeTermV39("veronDiscBps", ())

    @staticmethod
    def add(a: "ConeTermV39", b: "ConeTermV39") -> "ConeTermV39":
        return ConeTermV39("add", (a, b))

    @staticmethod
    def sub(a: "ConeTermV39", b: "ConeTermV39") -> "ConeTermV39":
        return ConeTermV39("sub", (a, b))

    @staticmethod
    def mul(a: "ConeTermV39", b: "ConeTermV39") -> "ConeTermV39":
        return ConeTermV39("mul", (a, b))

    @staticmethod
    def max2(a: "ConeTermV39", b: "ConeTermV39") -> "ConeTermV39":
        return ConeTermV39("max2", (a, b))

    @staticmethod
    def ite_guard(g: str, t: "ConeTermV39", e: "ConeTermV39") -> "ConeTermV39":
        return ConeTermV39("iteGuard", (g, t, e))

    @staticmethod
    def hinge_cone(d1_km: int, slopes_cents_per_km: Tuple[int, ...], weights: Tuple[int, ...] = (1, 1)) -> "ConeTermV39":
        return ConeTermV39("hingeCone", (int(d1_km), tuple(int(x) for x in slopes_cents_per_km), tuple(int(w) for w in weights)))

    def node_count(self) -> int:
        if self.op in ("lit", "varD", "varCapD", "veronDiscBps", "hingeCone"):
            return 1
        if self.op == "iteGuard":
            return 1 + self.args[1].node_count() + self.args[2].node_count()
        return 1 + sum(ch.node_count() for ch in self.args)

    def violates_antitonic_cone(self) -> bool:
        if self.op == "hingeCone":
            slopes = self.args[1]
            if any(s < 0 for s in slopes):
                return True
            return any(slopes[i] < slopes[i + 1] for i in range(len(slopes) - 1))
        if self.op == "iteGuard":
            return self.args[1].violates_antitonic_cone() or self.args[2].violates_antitonic_cone()
        if self.op in ("add", "sub", "mul", "max2"):
            return any(ch.violates_antitonic_cone() for ch in self.args)
        return False


def eval_cone_term_cents_v39(env: PricingEnvV39, term: ConeTermV39) -> int:
    op = term.op
    if op == "lit":
        return int(term.args[0])
    if op == "varD":
        return env.d_km
    if op == "varCapD":
        return env.cap_d_km
    if op == "veronDiscBps":
        return 1500 if env.kaset_k >= 3 else 0
    if op == "add":
        return eval_cone_term_cents_v39(env, term.args[0]) + eval_cone_term_cents_v39(env, term.args[1])
    if op == "sub":
        return eval_cone_term_cents_v39(env, term.args[0]) - eval_cone_term_cents_v39(env, term.args[1])
    if op == "mul":
        return eval_cone_term_cents_v39(env, term.args[0]) * eval_cone_term_cents_v39(env, term.args[1])
    if op == "max2":
        return max(eval_cone_term_cents_v39(env, term.args[0]), eval_cone_term_cents_v39(env, term.args[1]))
    if op == "iteGuard":
        g, t_br, e_br = term.args
        cond = (
            True if g == TOP_CTX else
            (env.kaset_k >= 3 if g == VERON_GE3 else
             (env.kaset_k < 3 if g == VERON_LT3 else
              (env.d_km <= env.cap_d_km if g == DIST_LE_INC else env.d_km > env.cap_d_km)))
        )
        return eval_cone_term_cents_v39(env, t_br if cond else e_br)
    if op == "hingeCone":
        d1_km, slopes, _ws = term.args
        if env.d_km <= 0:
            return 0
        total = slopes[0] * d1_km
        step = d1_km
        for j in range(1, len(slopes)):
            left_k = j * step
            right_k = (j + 1) * step if j + 1 < len(slopes) else None
            if env.d_km <= left_k:
                break
            seg_end = env.d_km if (right_k is None or env.d_km < right_k) else right_k
            total += slopes[j] * (seg_end - left_k)
        return total
    raise ValueError(f"Unknown ConeTermV39 op: {op}")


def project_antitonic_cone_exact_v39(
    raw_slopes: Sequence[int],
    weights: Sequence[int],
) -> Tuple[Tuple[int, ...], Fraction, Tuple[Fraction, ...]]:
    stack: List[List[Any]] = []
    for idx, (y, w) in enumerate(zip(raw_slopes, weights)):
        fq_y, fq_w = Fraction(int(y), 1), Fraction(int(w), 1)
        stack.append([idx, idx, fq_w, fq_w * fq_y])
        while len(stack) >= 2:
            pw, pwy = stack[-2][2], stack[-2][3]
            tw, twy = stack[-1][2], stack[-1][3]
            if pwy * tw < twy * pw:
                popped = stack.pop()
                stack[-1][1] = popped[1]
                stack[-1][2] = pw + tw
                stack[-1][3] = pwy + twy
            else:
                break

    proj_q: List[Fraction] = [Fraction(0, 1)] * len(raw_slopes)
    for s_i, e_i, bw, bwy in stack:
        val = max(Fraction(0, 1), bwy / bw)
        for k in range(s_i, e_i + 1):
            proj_q[k] = val

    l2_dist = sum(
        Fraction(int(w), 1) * (Fraction(int(y), 1) - pq) * (Fraction(int(y), 1) - pq)
        for y, w, pq in zip(raw_slopes, weights, proj_q)
    )
    proj_int = tuple(int((2 * pq.numerator + pq.denominator) // (2 * pq.denominator)) for pq in proj_q)
    return proj_int, l2_dist, tuple(proj_q)


def verify_antitonic_kkt_dual_prefix_v39(
    raw_slopes: Sequence[int],
    weights: Sequence[int],
    proj_q: Sequence[Fraction],
) -> bool:
    m = len(proj_q)
    if m == 0 or len(raw_slopes) != m or len(weights) != m:
        return False
    if any(p < 0 for p in proj_q):
        return False
    for i in range(m - 1):
        if proj_q[i] < proj_q[i + 1]:
            return False
    prefix = Fraction(0, 1)
    for k in range(m):
        prefix += Fraction(int(weights[k]), 1) * (Fraction(int(raw_slopes[k]), 1) - proj_q[k])
        if prefix > 0:
            return False
        if k < m - 1 and proj_q[k] > proj_q[k + 1] and prefix != 0:
            return False
    if proj_q[-1] > 0 and prefix != 0:
        return False
    return True


@dataclasses.dataclass(frozen=True)
class ConeProofCertV39:
    tag: str
    fields: Tuple[Any, ...]

    def weight(self) -> ConeSemiringWeightV39:
        t = self.tag
        if t == "refl":
            return ConeSemiringWeightV39.one()
        if t == "algStep":
            return ConeSemiringWeightV39.fin(Fraction(0, 1), 1)
        if t == "pavConeStep":
            return ConeSemiringWeightV39.fin(self.fields[5], 1)
        if t in ("symm", "weakenCtx"):
            return self.fields[-1].weight()
        if t in ("trans", "congrAdd", "congrSub", "congrMul", "congrMax"):
            return self.fields[0].weight().mul(self.fields[1].weight())
        if t == "congrIteCtx":
            return self.fields[1].weight().mul(self.fields[2].weight())
        if t == "branchCaseMeet":
            return self.fields[2].weight().mul(self.fields[3].weight()).mul(ConeSemiringWeightV39.fin(Fraction(0, 1), 1))
        raise ValueError(f"Unknown ConeProofCertV39 tag: {t}")


def verify_alg_rule_v39(ctx: str, kind: str, params: Tuple[Any, ...]) -> Optional[Tuple[ConeTermV39, ConeTermV39]]:
    if kind == "addZeroRight":
        x = params[0]
        return (ConeTermV39.add(x, ConeTermV39.lit(0)), x)
    if kind == "addZeroLeft":
        x = params[0]
        return (ConeTermV39.add(ConeTermV39.lit(0), x), x)
    if kind == "subSelfZero":
        x = params[0]
        return (ConeTermV39.sub(x, x), ConeTermV39.lit(0))
    if kind == "mulZeroRight":
        x = params[0]
        return (ConeTermV39.mul(x, ConeTermV39.lit(0)), ConeTermV39.lit(0))
    if kind == "mulZeroLeft":
        x = params[0]
        return (ConeTermV39.mul(ConeTermV39.lit(0), x), ConeTermV39.lit(0))
    if kind == "distFactor":
        a, b, c = params
        return (ConeTermV39.add(ConeTermV39.mul(a, b), ConeTermV39.mul(a, c)), ConeTermV39.mul(a, ConeTermV39.add(b, c)))
    if kind == "ctxVeronGe3":
        return (ConeTermV39.veron_disc_bps(), ConeTermV39.lit(1500)) if ctx == VERON_GE3 else None
    if kind == "ctxVeronLt3":
        return (ConeTermV39.veron_disc_bps(), ConeTermV39.lit(0)) if ctx == VERON_LT3 else None
    if kind == "ctxHingeLeInc":
        hinge = ConeTermV39.max2(ConeTermV39.lit(0), ConeTermV39.sub(ConeTermV39.var_d(), ConeTermV39.var_cap_d()))
        return (hinge, ConeTermV39.lit(0)) if ctx == DIST_LE_INC else None
    if kind == "ctxHingeGtInc":
        diff = ConeTermV39.sub(ConeTermV39.var_d(), ConeTermV39.var_cap_d())
        return (ConeTermV39.max2(ConeTermV39.lit(0), diff), diff) if ctx == DIST_GT_INC else None
    if kind == "iteTrueBranch":
        g, t_br, e_br = params
        return (ConeTermV39.ite_guard(g, t_br, e_br), t_br) if ctx == g else None
    if kind == "iteFalseBranch":
        g, t_br, e_br = params
        return (ConeTermV39.ite_guard(g, t_br, e_br), e_br) if COMPLEMENT_GUARD_V39.get(g) == ctx else None
    return None


def verify_cone_proof_cert_v39(ctx: str, cert: ConeProofCertV39) -> Optional[Tuple[ConeTermV39, ConeTermV39]]:
    t = cert.tag
    f = cert.fields
    if t == "refl":
        return (f[0], f[0])
    if t == "symm":
        r = verify_cone_proof_cert_v39(ctx, f[0])
        return (r[1], r[0]) if r is not None else None
    if t == "trans":
        r1 = verify_cone_proof_cert_v39(ctx, f[0])
        r2 = verify_cone_proof_cert_v39(ctx, f[1])
        if r1 is not None and r2 is not None and r1[1] == r2[0]:
            return (r1[0], r2[1])
        return None
    if t in ("congrAdd", "congrSub", "congrMul", "congrMax"):
        r1 = verify_cone_proof_cert_v39(ctx, f[0])
        r2 = verify_cone_proof_cert_v39(ctx, f[1])
        if r1 is None or r2 is None:
            return None
        ctor = {"congrAdd": ConeTermV39.add, "congrSub": ConeTermV39.sub, "congrMul": ConeTermV39.mul, "congrMax": ConeTermV39.max2}[t]
        return (ctor(r1[0], r2[0]), ctor(r1[1], r2[1]))
    if t == "congrIteCtx":
        g, ct, ce = f
        gc = COMPLEMENT_GUARD_V39.get(g)
        if gc is None:
            return None
        rt = verify_cone_proof_cert_v39(g, ct)
        re_ = verify_cone_proof_cert_v39(gc, ce)
        if rt is None or re_ is None:
            return None
        return (ConeTermV39.ite_guard(g, rt[0], re_[0]), ConeTermV39.ite_guard(g, rt[1], re_[1]))
    if t == "weakenCtx":
        base_c, sub_c = f
        if base_c == TOP_CTX or base_c == ctx:
            return verify_cone_proof_cert_v39(base_c, sub_c)
        return None
    if t == "algStep":
        return verify_alg_rule_v39(ctx, f[0], f[1])
    if t == "pavConeStep":
        d1_km, raw_slopes, weights, proj_int, proj_q, l2_dist = f
        if not verify_antitonic_kkt_dual_prefix_v39(raw_slopes, weights, proj_q):
            return None
        exp_dist = sum(
            Fraction(int(w), 1) * (Fraction(int(y), 1) - pq) * (Fraction(int(y), 1) - pq)
            for y, w, pq in zip(raw_slopes, weights, proj_q)
        )
        if exp_dist != l2_dist:
            return None
        lhs = ConeTermV39.hinge_cone(d1_km, raw_slopes, weights)
        rhs = ConeTermV39.hinge_cone(d1_km, proj_int, weights)
        if rhs.violates_antitonic_cone():
            return None
        return (lhs, rhs)
    if t == "branchCaseMeet":
        g, gc, cg, cgc = f
        if COMPLEMENT_GUARD_V39.get(g) != gc:
            return None
        rg = verify_cone_proof_cert_v39(g, cg)
        rgc = verify_cone_proof_cert_v39(gc, cgc)
        if rg is not None and rgc is not None and rg == rgc:
            return rg
        return None
    return None


class ConeSemiringEGraphV39:
    def __init__(self) -> None:
        self.terms: List[ConeTermV39] = []
        self.term_to_id: Dict[ConeTermV39, int] = {}
        self.rel_tables: Dict[str, List[Tuple[int, Tuple[Any, ...]]]] = {}
        self.best_cert: Dict[str, Dict[Tuple[int, int], ConeProofCertV39]] = {
            c: {} for c in ALL_CONTEXTS_V39
        }

    def intern(self, term: ConeTermV39) -> int:
        if term in self.term_to_id:
            return self.term_to_id[term]
        if term.op in ("add", "sub", "mul", "max2"):
            sig: Tuple[Any, ...] = (self.intern(term.args[0]), self.intern(term.args[1]))
        elif term.op == "iteGuard":
            sig = (term.args[0], self.intern(term.args[1]), self.intern(term.args[2]))
        else:
            sig = term.args
        tid = len(self.terms)
        self.terms.append(term)
        self.term_to_id[term] = tid
        self.rel_tables.setdefault(term.op, []).append((tid, sig))
        rc = ConeProofCertV39("refl", (term,))
        for c in ALL_CONTEXTS_V39:
            self.best_cert[c][(tid, tid)] = rc
        return tid

    def _record_edge(self, ctx: str, u: int, v: int, cert: ConeProofCertV39) -> bool:
        pair = (u, v)
        cur = self.best_cert[ctx].get(pair)
        if cur is None or cert.weight().strictly_better_than(cur.weight()):
            chk = verify_cone_proof_cert_v39(ctx, cert)
            if chk != (self.terms[u], self.terms[v]):
                raise AssertionError(f"Invalid ConeProofCertV39 in {ctx}: {chk}")
            self.best_cert[ctx][pair] = cert
            if ctx == TOP_CTX:
                for sub_c in ALL_CONTEXTS_V39:
                    if sub_c != TOP_CTX:
                        self._record_edge(sub_c, u, v, ConeProofCertV39("weakenCtx", (TOP_CTX, cert)))
            return True
        return False

    def saturate(self, max_rounds: int = 5) -> Dict[str, int]:
        merges = 0
        rounds = 0
        for _ in range(max_rounds):
            rounds += 1
            changed = False
            for term in list(self.terms):
                u = self.term_to_id[term]
                if term.op == "hingeCone" and term.violates_antitonic_cone():
                    d1_km, raw_s, ws = term.args
                    proj_int, l2_d, proj_q = project_antitonic_cone_exact_v39(raw_s, ws)
                    v = self.intern(ConeTermV39.hinge_cone(d1_km, proj_int, ws))
                    pcert = ConeProofCertV39("pavConeStep", (d1_km, raw_s, ws, proj_int, proj_q, l2_d))
                    if self._record_edge(TOP_CTX, u, v, pcert):
                        changed = True
                        merges += 1
                for kind, params in self._alg_candidates(term):
                    for ctx in ALL_CONTEXTS_V39:
                        res = verify_alg_rule_v39(ctx, kind, params)
                        if res is not None and res[0] == term:
                            v = self.intern(res[1])
                            if self._record_edge(ctx, u, v, ConeProofCertV39("algStep", (kind, params))):
                                changed = True
                                merges += 1

            for ctx in ALL_CONTEXTS_V39:
                edges = list(self.best_cert[ctx].items())
                by_src: Dict[int, List[Tuple[int, ConeProofCertV39]]] = {}
                for (a, b), cab in edges:
                    if a != b:
                        by_src.setdefault(a, []).append((b, cab))
                for (a, m), cam in edges:
                    if a == m:
                        continue
                    for b, cmb in by_src.get(m, ()):
                        if self._record_edge(ctx, a, b, ConeProofCertV39("trans", (cam, cmb))):
                            changed = True
                            merges += 1

            congr_map = {"add": "congrAdd", "sub": "congrSub", "mul": "congrMul", "max2": "congrMax"}
            for op_name, ctag in congr_map.items():
                for tid, (c0, c1) in list(self.rel_tables.get(op_name, ())):
                    for ctx in ALL_CONTEXTS_V39:
                        b0 = self._best_cone_target(ctx, c0)
                        b1 = self._best_cone_target(ctx, c1)
                        if b0[0] != c0 or b1[0] != c1:
                            nid = self.intern(ConeTermV39(op_name, (self.terms[b0[0]], self.terms[b1[0]])))
                            if self._record_edge(ctx, tid, nid, ConeProofCertV39(ctag, (b0[1], b1[1]))):
                                changed = True
                                merges += 1

            for tid, (g, ct, ce) in list(self.rel_tables.get("iteGuard", ())):
                gc = COMPLEMENT_GUARD_V39.get(g)
                if gc is not None:
                    bt = self._best_cone_target(g, ct)
                    be = self._best_cone_target(gc, ce)
                    if bt[0] != ct or be[0] != ce:
                        nid = self.intern(ConeTermV39.ite_guard(g, self.terms[bt[0]], self.terms[be[0]]))
                        if self._record_edge(TOP_CTX, tid, nid, ConeProofCertV39("congrIteCtx", (g, bt[1], be[1]))):
                            changed = True
                            merges += 1

            for g, gc in ((VERON_GE3, VERON_LT3), (DIST_LE_INC, DIST_GT_INC)):
                common = set(self.best_cert[g].keys()) & set(self.best_cert[gc].keys())
                for u, v in common:
                    if u != v:
                        mc = ConeProofCertV39("branchCaseMeet", (g, gc, self.best_cert[g][(u, v)], self.best_cert[gc][(u, v)]))
                        if self._record_edge(TOP_CTX, u, v, mc):
                            changed = True
                            merges += 1
            if not changed:
                break
        return {"rounds": rounds, "enodes": len(self.terms), "merges": merges}

    def _alg_candidates(self, term: ConeTermV39) -> List[Tuple[str, Tuple[Any, ...]]]:
        out: List[Tuple[str, Tuple[Any, ...]]] = []
        if term.op == "add":
            a, b = term.args
            if b == ConeTermV39.lit(0):
                out.append(("addZeroRight", (a,)))
            if a == ConeTermV39.lit(0):
                out.append(("addZeroLeft", (b,)))
            if a.op == "mul" and b.op == "mul" and a.args[0] == b.args[0]:
                out.append(("distFactor", (a.args[0], a.args[1], b.args[1])))
        elif term.op == "sub" and term.args[0] == term.args[1]:
            out.append(("subSelfZero", (term.args[0],)))
        elif term.op == "mul":
            a, b = term.args
            if b == ConeTermV39.lit(0):
                out.append(("mulZeroRight", (a,)))
            if a == ConeTermV39.lit(0):
                out.append(("mulZeroLeft", (b,)))
        elif term.op == "veronDiscBps":
            out.extend([("ctxVeronGe3", ()), ("ctxVeronLt3", ())])
        elif term.op == "max2":
            diff = ConeTermV39.sub(ConeTermV39.var_d(), ConeTermV39.var_cap_d())
            if term == ConeTermV39.max2(ConeTermV39.lit(0), diff):
                out.extend([("ctxHingeLeInc", ()), ("ctxHingeGtInc", ())])
        elif term.op == "iteGuard":
            g, t_br, e_br = term.args
            out.extend([("iteTrueBranch", (g, t_br, e_br)), ("iteFalseBranch", (g, t_br, e_br))])
        return out

    def _best_cone_target(self, ctx: str, uid: int) -> Tuple[int, ConeProofCertV39]:
        best_id = uid
        best_cert = self.best_cert[ctx][(uid, uid)]

        def _cand_rank(dst: int, cert: ConeProofCertV39) -> Tuple[int, Fraction, int, int, int]:
            viol = 1 if self.terms[dst].violates_antitonic_cone() else 0
            w = cert.weight()
            return (viol or (1 if w.is_inf else 0), w.distortion_q, self.terms[dst].node_count(), w.steps, dst)

        best_rk = _cand_rank(best_id, best_cert)
        for (src, dst), cert in self.best_cert[ctx].items():
            if src == uid:
                rk = _cand_rank(dst, cert)
                if rk < best_rk:
                    best_rk = rk
                    best_id = dst
                    best_cert = cert
        return best_id, best_cert

    def extract_cone_certified(self, root_id: int, ctx: str = TOP_CTX) -> Tuple[ConeTermV39, ConeProofCertV39]:
        dst_id, cert = self._best_cone_target(ctx, root_id)
        chk = verify_cone_proof_cert_v39(ctx, cert)
        if chk != (self.terms[root_id], self.terms[dst_id]):
            raise AssertionError("ConeProofCertV39 verification failed upon extraction")
        if self.terms[dst_id].violates_antitonic_cone():
            raise AssertionError("Extracted term violates antitonic subadditive cone C_subadd")
        return self.terms[dst_id], cert
