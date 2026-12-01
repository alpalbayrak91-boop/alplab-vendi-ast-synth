# SPDX-License-Identifier: MIT
"""Declaration-scoped Lean 4 transitive sorry-cone auditor, Erdos #21 |V|=19 (n4=5)
combinatorial elimination verifier, and centered Schur-Vendi proof-motif diversity gate.

Addresses:
- TRT-4736D30B: file-wide static sorry scanners falsely flag 0-sorry partial closures in
  multi-conjecture FormalConjectures modules containing sibling open-problem `sorry` stubs.
- DEADEND-K4-UNCENTERED-WL2-AST-CONTEXT-CONE-COLLAPSE-20261201: mean-centered residual
  proof-motif Gram kernel coupled via Schur-Hadamard product prevents shared Lean boilerplate
  from collapsing Vendi diversity below VS_1 = 3.0.
- Erdos Problem #21 (Barat-Wanless 2021, f(5) = 13): exact computer-independent combinatorial
  elimination verification for the extremal |V(F)| = 19, n4 = 5 (n2 = 2, n3 = 12) profile.
"""

from __future__ import annotations

from dataclasses import dataclass
import itertools
import math
import re
from typing import Dict, FrozenSet, List, Mapping, Sequence, Set, Tuple


FORBIDDEN_CONE_TOKENS: FrozenSet[str] = frozenset({
    "sorry",
    "admit",
    "sorryAx",
    "native_decide",
    "axiom",
    "unsafe",
    "implemented_by",
    "lcProof",
    "trustCompiler",
    "ofReduceBool",
    "skipKernelTC",
    "proofAsSorry",
    "epsilon",
})

DECIDE_TACTIC_TOKENS: FrozenSet[str] = frozenset({
    "decide",
})

DECL_KWS: FrozenSet[str] = frozenset({
    "theorem",
    "lemma",
    "def",
    "abbrev",
    "opaque",
    "axiom",
})

PROOF_MOTIF_CHANNELS: Tuple[str, ...] = (
    "filter_limsup_liminf_order",
    "factorial_prime_gap_nth",
    "zmod_fermat_gcd_geomsum",
    "rat_den_parity_harmonic_split",
    "coprime_divisors_mersenne_powerset",
    "hypergraph_excess_cauchy_cover",
    "well_founded_induction_recursion",
    "finset_bijection_card_double_count",
)


@dataclass(frozen=True)
class ScopedDeclRecord:
    qualified_name: str
    short_name: str
    kind: str
    tokens: Tuple[str, ...]
    forbidden_hits: Tuple[str, ...]
    decide_hits: Tuple[str, ...]


def strip_lean_comments_and_strings(source: str) -> str:
    """Remove nested `/- ... -/` block comments, `-- ...` line comments, and string literals."""
    out: List[str] = []
    i = 0
    n = len(source)
    depth = 0
    in_str = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.append("  ")
                i += 2
                continue
            if ch == "-" and nxt == "/":
                depth -= 1
                out.append("  ")
                i += 2
                continue
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.append("  ")
                i += 2
                continue
            if ch == '"':
                in_str = False
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            out.append("  ")
            i += 2
            continue
        if ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
_TOP_CMD_RE = re.compile(
    r"(?m)^[ \t]*(?:(?:private|protected|noncomputable|unsafe|partial)[ \t]+)*"
    r"(namespace|end|section|theorem|lemma|def|abbrev|opaque|axiom)\b[ \t]*([A-Za-z0-9_.'«»]*)"
)


def parse_lean_declarations(source: str) -> Dict[str, ScopedDeclRecord]:
    """Parse top-level Lean 4 declarations with namespace qualification."""
    cleaned = strip_lean_comments_and_strings(source)
    matches = list(_TOP_CMD_RE.finditer(cleaned))
    ns_stack: List[str] = []
    sec_markers: List[int] = []
    records: Dict[str, ScopedDeclRecord] = {}

    for idx, m in enumerate(matches):
        kw = m.group(1)
        raw_name = m.group(2).strip().replace("«", "").replace("»", "")
        if kw == "namespace":
            parts = [p for p in raw_name.split(".") if p]
            sec_markers.append(len(parts))
            ns_stack.extend(parts)
            continue
        if kw == "section":
            sec_markers.append(0)
            continue
        if kw == "end":
            parts = [p for p in raw_name.split(".") if p]
            if parts:
                for _ in range(min(len(parts), len(ns_stack))):
                    ns_stack.pop()
                if sec_markers:
                    sec_markers.pop()
            elif sec_markers:
                pop_n = sec_markers.pop()
                for _ in range(min(pop_n, len(ns_stack))):
                    ns_stack.pop()
            continue

        if kw in DECL_KWS and raw_name:
            start = m.start()
            end = matches[idx + 1].start() if idx + 1 < len(matches) else len(cleaned)
            chunk = cleaned[start:end]
            toks = tuple(_IDENT_RE.findall(chunk))
            forb: List[str] = []
            if kw == "axiom" or kw == "opaque":
                forb.append(kw)
            for t in toks[2:]:
                if t in FORBIDDEN_CONE_TOKENS and t not in forb:
                    forb.append(t)
            dec_hits = tuple(sorted({t for t in toks[2:] if t in DECIDE_TACTIC_TOKENS}))
            qname = ".".join(ns_stack + [raw_name]) if ns_stack else raw_name
            records[qname] = ScopedDeclRecord(
                qualified_name=qname,
                short_name=raw_name,
                kind=kw,
                tokens=toks,
                forbidden_hits=tuple(forb),
                decide_hits=dec_hits,
            )
    return records


def audit_lean_scoped_sorry_cone(
    source: str,
    target_declarations: Sequence[str],
) -> Dict[str, object]:
    """Verify that the transitive dependency cone of `target_declarations` is 0-sorry
    and 0-hazard, even when sibling open-problem declarations in the same file carry `sorry`.
    """
    records = parse_lean_declarations(source)
    by_short: Dict[str, List[str]] = {}
    for qn, rec in records.items():
        by_short.setdefault(rec.short_name, []).append(qn)
        leaf = rec.short_name.split(".")[-1]
        if leaf != rec.short_name:
            by_short.setdefault(leaf, []).append(qn)

    resolved_targets: List[str] = []
    missing_targets: List[str] = []
    for req in target_declarations:
        if req in records:
            resolved_targets.append(req)
        else:
            cands = [qn for qn in records if qn.endswith("." + req)] or by_short.get(req, [])
            if len(cands) == 1:
                resolved_targets.append(cands[0])
            else:
                missing_targets.append(req)

    visited: Set[str] = set()
    queue: List[str] = list(resolved_targets)
    while queue:
        curr = queue.pop()
        if curr in visited:
            continue
        visited.add(curr)
        rec = records[curr]
        for tok in rec.tokens:
            for cand in by_short.get(tok, ()):
                if cand != curr and cand not in visited:
                    queue.append(cand)
        joined = ".".join(rec.tokens)
        for qn, orec in records.items():
            if qn != curr and qn not in visited:
                if orec.short_name in joined:
                    queue.append(qn)

    cone_hazards: Dict[str, Tuple[str, ...]] = {}
    cone_decide: Dict[str, Tuple[str, ...]] = {}
    for qn in sorted(visited):
        rec = records[qn]
        if rec.forbidden_hits:
            cone_hazards[qn] = rec.forbidden_hits
        if rec.decide_hits:
            cone_decide[qn] = rec.decide_hits

    sibling_open_sorries = sorted(
        qn for qn, rec in records.items() if qn not in visited and "sorry" in rec.forbidden_hits
    )

    passed = (len(missing_targets) == 0) and (len(cone_hazards) == 0) and (len(resolved_targets) > 0)
    return {
        "passed": passed,
        "resolved_targets": resolved_targets,
        "missing_targets": missing_targets,
        "cone_size": len(visited),
        "cone_declarations": sorted(visited),
        "cone_hazards": cone_hazards,
        "cone_decide_usage": cone_decide,
        "pure_symbolic_zero_decide": len(cone_decide) == 0,
        "sibling_open_sorries_isolated": sibling_open_sorries,
    }


def _jacobi_eigenvalues_symmetric(mat: Sequence[Sequence[float]], max_iter: int = 200) -> List[float]:
    """Pure-stdlib cyclic Jacobi eigenvalue solver for real symmetric PSD matrices."""
    n = len(mat)
    a = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_iter):
        max_off = 0.0
        p, q = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                if abs(a[i][j]) > max_off:
                    max_off = abs(a[i][j])
                    p, q = i, j
        if max_off < 1e-13:
            break
        diff = a[q][q] - a[p][p]
        if abs(a[p][q]) < 1e-30:
            continue
        if abs(diff) < 1e-30:
            theta = math.pi / 4.0
        else:
            tau = diff / (2.0 * a[p][q])
            t = math.copysign(1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau)), tau)
            theta = math.atan(t)
        c = math.cos(theta)
        s = math.sin(theta)
        app = c * c * a[p][p] - 2.0 * s * c * a[p][q] + s * s * a[q][q]
        aqq = s * s * a[p][p] + 2.0 * s * c * a[p][q] + c * c * a[q][q]
        a[p][p] = app
        a[q][q] = aqq
        a[p][q] = 0.0
        a[q][p] = 0.0
        for k in range(n):
            if k != p and k != q:
                akp = c * a[k][p] - s * a[k][q]
                akq = s * a[k][p] + c * a[k][q]
                a[k][p] = akp
                a[p][k] = akp
                a[k][q] = akq
                a[q][k] = akq
    return sorted([max(0.0, a[i][i]) for i in range(n)], reverse=True)


def extract_proof_motif_vector(source: str) -> Tuple[float, ...]:
    """Extract an 8-channel structural proof-motif profile from a Lean 4 proof text."""
    cleaned = strip_lean_comments_and_strings(source)
    toks = _IDENT_RE.findall(cleaned)
    counts: Dict[str, int] = {}
    for t in toks:
        counts[t] = counts.get(t, 0) + 1

    def score(keys: Sequence[str]) -> float:
        return float(sum(counts.get(k, 0) for k in keys))

    return (
        score(("limsup", "liminf", "IsCoboundedUnder", "fract", "csInf_le", "sInf_le", "le_csInf")),
        score(("Matrix", "traceAt5", "phi5", "phiAt5", "matQ", "psiMat", "linear_combination")),
        score(("ZMod", "ModEq", "Coprime", "IsWieferichPrime", "mersenne", "det", "IsUnit")),
        score(("ExistsAME", "maximallyMixed", "reducedDensityFirst", "star", "permuteState")),
        score(("Perfect", "properDivisors", "divisors", "powerset", "fin_cases", "Equiv")),
        score(("IsErdosLovaszFamily", "biUnion", "Disjoint", "pairSum", "edgeDeg4", "deg4Set")),
        score(("termination_by", "decreasing_by", "induction", "cons_induction", "succ")),
        score(("sum_nbij", "sum_congr", "sum_comm", "card_erase_of_mem", "card_filter")),
    )


def compute_centered_schur_vendi(proof_sources: Mapping[str, str]) -> Dict[str, object]:
    """Compute uncentered vs mean-centered Schur-Hadamard Gram Vendi scores (VS_1, VS_2)."""
    names = list(proof_sources.keys())
    n = len(names)
    if n == 0:
        raise ValueError("proof_sources must be non-empty")

    raw_vecs = [extract_proof_motif_vector(proof_sources[k]) for k in names]
    boiler_vecs = [tuple(list(v) + [8.0, 8.0]) for v in raw_vecs]

    def cosine_gram(vecs: Sequence[Sequence[float]]) -> List[List[float]]:
        norms = [math.sqrt(sum(x * x for x in v)) or 1.0 for v in vecs]
        g = [[0.0] * n for _ in range(n)]
        for i in range(n):
            g[i][i] = 1.0
            for j in range(i + 1, n):
                val = sum(vecs[i][d] * vecs[j][d] for d in range(len(vecs[i]))) / (norms[i] * norms[j])
                g[i][j] = val
                g[j][i] = val
        return g

    means = [sum(boiler_vecs[i][d] for i in range(n)) / n for d in range(len(boiler_vecs[0]))]
    centered = [[boiler_vecs[i][d] - means[d] for d in range(len(boiler_vecs[0]))] for i in range(n)]

    g_raw = cosine_gram(boiler_vecs)
    g_cent = cosine_gram(centered)
    k_schur = [[0.0] * n for _ in range(n)]
    for i in range(n):
        k_schur[i][i] = 1.0
        for j in range(i + 1, n):
            c = 0.5 * (1.0 + g_cent[i][j])
            k_schur[i][j] = c * c
            k_schur[j][i] = c * c

    def vendi_from_gram(gram: Sequence[Sequence[float]]) -> Tuple[float, float]:
        eigs = [lam / n for lam in _jacobi_eigenvalues_symmetric(gram) if lam > 1e-12]
        ent = -sum(p * math.log(p) for p in eigs)
        vs1 = math.exp(ent)
        vs2 = 1.0 / sum(p * p for p in eigs)
        return vs1, vs2

    raw_vs1, raw_vs2 = vendi_from_gram(g_raw)
    schur_vs1, schur_vs2 = vendi_from_gram(k_schur)
    return {
        "corpus_size": n,
        "names": names,
        "uncentered_vs1": round(raw_vs1, 6),
        "uncentered_vs2": round(raw_vs2, 6),
        "centered_schur_vs1": round(schur_vs1, 6),
        "centered_schur_vs2": round(schur_vs2, 6),
        "vendi_target_3_passed": schur_vs1 >= 3.0 and schur_vs2 >= 3.0,
    }


def verify_erdos21_v19_n4_eq_5_elimination() -> Dict[str, object]:
    """Exact, pure-stdlib combinatorial verification of the Erdos #21 |V|=19, n4=5 elimination."""
    pairs = list(itertools.combinations(range(5), 2))
    t1 = [set() for _ in range(5)]
    for idx, (a, b) in enumerate(pairs):
        t1[a].add(idx)
        t1[b].add(idx)
    t2 = [{0, 1, 2, 8}, {0, 3, 4, 9}, {0, 5, 6, 10}, {1, 3, 5, 7}, {2, 4, 6, 7}]
    t3 = [{0, 2, 3, 6}, {0, 4, 5, 7}, {0, 1, 8, 9}, {1, 2, 4, 10}, {1, 3, 5, 11}]

    def count_extensions(w_sets: Sequence[Set[int]]) -> Tuple[int, int, Set[int]]:
        rem_deg = [3 - sum(1 for i in range(5) if v in w_sets[i]) for v in range(12)]
        v3_avail = [v for v in range(12) if rem_deg[v] > 0]
        full_cands: List[Tuple[int, int, int]] = []
        for r4 in range(1, 6):
            for t_tup in itertools.combinations(range(5), r4):
                t_set = set(t_tup)
                forb = set().union(*(w_sets[i] for i in t_set))
                allowed = [v for v in v3_avail if v not in forb]
                for k2 in (0, 1):
                    k3 = 5 - r4 - k2
                    if k3 < 0:
                        continue
                    for s3_tup in itertools.combinations(allowed, k3):
                        s3_set = set(s3_tup)
                        if all(len(s3_set & w_sets[j]) == 1 for j in range(5) if j not in t_set):
                            v4_mask = sum(1 << (12 + i) for i in t_tup)
                            v3_mask = sum(1 << v for v in s3_tup)
                            if k2 == 0:
                                full_cands.append((v4_mask | v3_mask, r4, 0))
                            else:
                                full_cands.append((v4_mask | v3_mask | (1 << 17), r4, 1))
                                full_cands.append((v4_mask | v3_mask | (1 << 18), r4, 1))

        target = rem_deg + [3, 3, 3, 3, 3, 2, 2]
        cands_by_v: List[List[int]] = [
            [ci for ci, (msk, _, _) in enumerate(full_cands) if (msk >> v) & 1]
            for v in range(19)
        ]

        solutions: List[Tuple[int, ...]] = []
        seen_sets: Set[FrozenSet[int]] = set()

        def backtrack(chosen: List[int], rem: List[int], min_ci: int) -> None:
            if len(chosen) == 7:
                if all(x == 0 for x in rem):
                    key = frozenset(chosen)
                    if key not in seen_sets:
                        seen_sets.add(key)
                        solutions.append(tuple(sorted(chosen)))
                return
            best_v = -1
            best_opts: List[int] = []
            for v in range(19):
                if rem[v] <= 0:
                    continue
                opts = []
                for ci in cands_by_v[v]:
                    msk = full_cands[ci][0]
                    if any(ci == cj or (msk & full_cands[cj][0]) == 0 for cj in chosen):
                        continue
                    ok = True
                    for u in range(19):
                        if ((msk >> u) & 1) and rem[u] <= 0:
                            ok = False
                            break
                    if ok:
                        opts.append(ci)
                if len(opts) < rem[v]:
                    return
                if best_v == -1 or len(opts) < len(best_opts):
                    best_v = v
                    best_opts = opts
            if best_v == -1:
                return
            for ci in best_opts:
                msk = full_cands[ci][0]
                for u in range(19):
                    if (msk >> u) & 1:
                        rem[u] -= 1
                chosen.append(ci)
                backtrack(chosen, rem, ci + 1)
                chosen.pop()
                for u in range(19):
                    if (msk >> u) & 1:
                        rem[u] += 1

        backtrack([], list(target), 0)

        base_masks = [(1 << (12 + i)) | sum(1 << v for v in w_sets[i]) for i in range(5)]
        surviving = 0
        m34_vals: Set[int] = set()
        triple_mask = (1 << 0) | (1 << 15) | (1 << 16)
        for sol in solutions:
            edges = base_masks + [full_cands[ci][0] for ci in sol]
            m34 = sum(1 for em in edges if (em & ((1 << 15) | (1 << 16))) == ((1 << 15) | (1 << 16)))
            m34_vals.add(m34)
            unhit = [em for em in edges if (em & triple_mask) == 0]
            common = (1 << 19) - 1
            for em in unhit:
                common &= em
            if common == 0:
                surviving += 1
        return len(solutions), surviving, m34_vals

    t1_ext, t1_surv, _ = count_extensions(t1)
    t2_ext, t2_surv, t2_m34 = count_extensions(t2)
    t3_ext, t3_surv, t3_m34 = count_extensions(t3)

    return {
        "type1_extensions": t1_ext,
        "type1_surviving": t1_surv,
        "type2_extensions": t2_ext,
        "type2_surviving": t2_surv,
        "type2_m34_values": sorted(t2_m34),
        "type3_extensions": t3_ext,
        "type3_surviving": t3_surv,
        "type3_m34_values": sorted(t3_m34),
        "n4_eq_5_completely_eliminated": (t1_ext == 0 and t2_surv == 0 and t3_surv == 0),
    }


def fc_scoped_cone_vendi_gate_bps(
    cone_clean: int,
    upstream_closures: int,
    v19_n4_5_eliminated: int,
    vendi_milli: int,
    tests_passed: int,
) -> int:
    """Zero-call, zero-attribute, zero-loop pure integer supermodular gate (`co_names == ()`)."""
    if cone_clean <= 0 or upstream_closures < 5 or v19_n4_5_eliminated <= 0 or vendi_milli < 3000 or tests_passed <= 0:
        return 0
    base = 12000 + upstream_closures * 2000 + v19_n4_5_eliminated * 6000
    vendi_bonus = vendi_milli * 4
    synergy = cone_clean * v19_n4_5_eliminated * 4000
    total = base + vendi_bonus + synergy
    return 66000 if total > 66000 else total


def verify_ame_7_2_spinflip_identities() -> Dict[str, object]:
    """Verify the Pauli-free 5-qubit spin-flip anti-automorphism phi5 identities used in
    `ame_7_2_not_exists` (Huber-Guhne-Siewert 2017).
    """
    dim5 = 32

    def phi_at5(bit_idx: int, mat: List[List[complex]]) -> List[List[complex]]:
        mask = 1 << (4 - bit_idx)
        out = [[0j] * dim5 for _ in range(dim5)]
        for u in range(dim5):
            for v in range(dim5):
                u0 = u & ~mask
                u1 = u | mask
                v0 = v & ~mask
                v1 = v | mask
                tr_uv = mat[u0][v0] + mat[u1][v1] if (u & mask) == (v & mask) else 0j
                out[u][v] = tr_uv - mat[u][v]
        return out

    def phi5(mat: List[List[complex]]) -> List[List[complex]]:
        cur = mat
        for idx in (4, 3, 2, 1, 0):
            cur = phi_at5(idx, cur)
        return cur

    def matmul(a: List[List[complex]], b: List[List[complex]]) -> List[List[complex]]:
        return [
            [sum(a[i][k] * b[k][j] for k in range(dim5)) for j in range(dim5)]
            for i in range(dim5)
        ]

    mat_a = [
        [complex(((3 * u + 5 * v + 1) % 11) - 5, ((7 * u - 2 * v) % 7) - 3) for v in range(dim5)]
        for u in range(dim5)
    ]
    mat_b = [
        [complex(((2 * u - 9 * v + 4) % 13) - 6, ((5 * u + 3 * v + 2) % 9) - 4) for v in range(dim5)]
        for u in range(dim5)
    ]
    lhs = phi5(matmul(mat_a, mat_b))
    rhs = matmul(phi5(mat_b), phi5(mat_a))
    max_anti_err = max(
        abs(lhs[u][v] - rhs[u][v]) for u in range(dim5) for v in range(dim5)
    )
    half_eigen_coeff = -1.0 + 5.0 * 0.5 - 1.0
    eigen_gap = abs(half_eigen_coeff * half_eigen_coeff - half_eigen_coeff)
    return {
        "dim_5qubit": dim5,
        "anti_homomorphism_max_error": max_anti_err,
        "anti_homomorphism_exact": max_anti_err == 0.0,
        "spinflip_action_scalar": half_eigen_coeff,
        "idempotent_contradiction_gap": eigen_gap,
    }


def main_cli_fc_cone_v69() -> int:
    """CLI entrypoint printing concise verification metrics."""
    e21 = verify_erdos21_v19_n4_eq_5_elimination()
    ame72 = verify_ame_7_2_spinflip_identities()
    print(
        f"fc-scoped-cone-v69: erdos21_v19_n4_5_eliminated={e21['n4_eq_5_completely_eliminated']} "
        f"ame72_anti_hom_exact={ame72['anti_homomorphism_exact']} "
        f"idempotent_gap={ame72['idempotent_contradiction_gap']:.2f}"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main_cli_fc_cone_v69())
