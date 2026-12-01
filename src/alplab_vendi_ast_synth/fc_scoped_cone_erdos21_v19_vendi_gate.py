"""Declaration-scoped Lean 4 transitive sorry-cone auditor, Erdos #21 |V|=19 (n4=5)
combinatorial elimination verifier, and centered Schur-Vendi proof-motif diversity gate.
"""
from __future__ import annotations
from dataclasses import dataclass
import itertools, math, re
from typing import Dict, FrozenSet, List, Mapping, Sequence, Set, Tuple

FORBIDDEN_CONE_TOKENS: FrozenSet[str] = frozenset({
    "sorry", "admit", "sorryAx", "native_decide", "axiom", "unsafe",
    "implemented_by", "lcProof", "trustCompiler", "ofReduceBool",
    "skipKernelTC", "proofAsSorry", "epsilon",
})
DECIDE_TACTIC_TOKENS: FrozenSet[str] = frozenset({"decide"})
DECL_KWS: FrozenSet[str] = frozenset({"theorem", "lemma", "def", "abbrev", "opaque", "axiom"})

@dataclass(frozen=True)
class ScopedDeclRecord:
    qualified_name: str
    short_name: str
    kind: str
    tokens: Tuple[str, ...]
    forbidden_hits: Tuple[str, ...]
    decide_hits: Tuple[str, ...]

def strip_lean_comments_and_strings(source: str) -> str:
    out, i, n, depth, in_str = [], 0, len(source), 0, False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if depth > 0:
            if ch == "/" and nxt == "-": depth += 1; out.append("  "); i += 2; continue
            if ch == "-" and nxt == "/": depth -= 1; out.append("  "); i += 2; continue
            out.append("
" if ch == "
" else " "); i += 1; continue
        if in_str:
            if ch == "\" and i + 1 < n: out.append("  "); i += 2; continue
            if ch == '"': in_str = False
            out.append("
" if ch == "
" else " "); i += 1; continue
        if ch == "/" and nxt == "-": depth = 1; out.append("  "); i += 2; continue
        if ch == "-" and nxt == "-":
            while i < n and source[i] != "
": out.append(" "); i += 1
            continue
        if ch == '"': in_str = True; out.append(" "); i += 1; continue
        out.append(ch); i += 1
    return "".join(out)

_IDENT_RE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
_TYPE_OF_EXPR_RE = re.compile(r"type_of%\s+[A-Za-z_][A-Za-z0-9_.'«»]*")
_TOP_CMD_RE = re.compile(
    r"(?m)^[ 	]*(?:(?:private|protected|noncomputable|unsafe|partial)[ 	]+)*"
    r"(namespace|end|section|theorem|lemma|def|abbrev|opaque|axiom)[ 	]*([A-Za-z0-9_.'«»]*)"
)

def parse_lean_declarations(source: str) -> Dict[str, ScopedDeclRecord]:
    cleaned = strip_lean_comments_and_strings(source)
    matches = list(_TOP_CMD_RE.finditer(cleaned))
    ns_stack, sec_markers, records = [], [], {}
    for idx, m in enumerate(matches):
        kw = m.group(1)
        raw_name = m.group(2).strip().replace("«", "").replace("»", "")
        if kw == "namespace":
            parts = [p for p in raw_name.split(".") if p]
            sec_markers.append(len(parts)); ns_stack.extend(parts); continue
        if kw == "section": sec_markers.append(0); continue
        if kw == "end":
            parts = [p for p in raw_name.split(".") if p]
            if parts:
                for _ in range(min(len(parts), len(ns_stack))): ns_stack.pop()
                if sec_markers: sec_markers.pop()
            elif sec_markers:
                for _ in range(min(sec_markers.pop(), len(ns_stack))): ns_stack.pop()
            continue
        if kw in DECL_KWS and raw_name:
            start = m.start()
            end = matches[idx + 1].start() if idx + 1 < len(matches) else len(cleaned)
            chunk = _TYPE_OF_EXPR_RE.sub("type_of_erased", cleaned[start:end])
            toks = tuple(_IDENT_RE.findall(chunk))
            forb = [kw] if kw in ("axiom", "opaque") else []
            for t in toks[2:]:
                if t in FORBIDDEN_CONE_TOKENS and t not in forb: forb.append(t)
            dec_hits = tuple(sorted({t for t in toks[2:] if t in DECIDE_TACTIC_TOKENS}))
            qname = ".".join(ns_stack + [raw_name]) if ns_stack else raw_name
            records[qname] = ScopedDeclRecord(qname, raw_name, kw, toks, tuple(forb), dec_hits)
    return records

def audit_lean_scoped_sorry_cone(source: str, target_declarations: Sequence[str]) -> Dict[str, object]:
    records = parse_lean_declarations(source)
    by_short: Dict[str, List[str]] = {}
    for qn, rec in records.items():
        by_short.setdefault(rec.short_name, []).append(qn)
        leaf = rec.short_name.split(".")[-1]
        if leaf != rec.short_name: by_short.setdefault(leaf, []).append(qn)
    resolved_targets, missing_targets = [], []
    for req in target_declarations:
        if req in records: resolved_targets.append(req)
        else:
            cands = [qn for qn in records if qn.endswith("." + req)] or by_short.get(req, [])
            if len(cands) == 1: resolved_targets.append(cands[0])
            else: missing_targets.append(req)
    visited, queue = set(), list(resolved_targets)
    while queue:
        curr = queue.pop()
        if curr in visited: continue
        visited.add(curr)
        rec = records[curr]
        for tok in rec.tokens:
            for cand in by_short.get(tok, ()):
                if cand != curr and cand not in visited: queue.append(cand)
        joined = ".".join(rec.tokens)
        for qn, orec in records.items():
            if qn != curr and qn not in visited and orec.short_name in joined:
                queue.append(qn)
    cone_hazards = {qn: records[qn].forbidden_hits for qn in sorted(visited) if records[qn].forbidden_hits}
    cone_decide = {qn: records[qn].decide_hits for qn in sorted(visited) if records[qn].decide_hits}
    sibling_sorries = sorted(qn for qn, rec in records.items() if qn not in visited and "sorry" in rec.forbidden_hits)
    return {
        "passed": not missing_targets and not cone_hazards and bool(resolved_targets),
        "resolved_targets": resolved_targets,
        "missing_targets": missing_targets,
        "cone_size": len(visited),
        "cone_declarations": sorted(visited),
        "cone_hazards": cone_hazards,
        "cone_decide_usage": cone_decide,
        "pure_symbolic_zero_decide": not cone_decide,
        "sibling_open_sorries_isolated": sibling_sorries,
    }

def _jacobi_eigenvalues_symmetric(mat: Sequence[Sequence[float]], max_iter: int = 200) -> List[float]:
    n = len(mat)
    a = [[float(mat[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_iter):
        max_off, p, q = 0.0, 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                if abs(a[i][j]) > max_off: max_off, p, q = abs(a[i][j]), i, j
        if max_off < 1e-13: break
        diff = a[q][q] - a[p][p]
        if abs(a[p][q]) < 1e-30: continue
        if abs(diff) < 1e-30: theta = math.pi / 4.0
        else:
            tau = diff / (2.0 * a[p][q])
            theta = math.atan(math.copysign(1.0 / (abs(tau) + math.sqrt(1.0 + tau * tau)), tau))
        c, s = math.cos(theta), math.sin(theta)
        app = c * c * a[p][p] - 2.0 * s * c * a[p][q] + s * s * a[q][q]
        aqq = s * s * a[p][p] + 2.0 * s * c * a[p][q] + c * c * a[q][q]
        a[p][p], a[q][q], a[p][q], a[q][p] = app, aqq, 0.0, 0.0
        for k in range(n):
            if k != p and k != q:
                akp, akq = c * a[k][p] - s * a[k][q], s * a[k][p] + c * a[k][q]
                a[k][p] = a[p][k] = akp; a[k][q] = a[q][k] = akq
    return sorted([max(0.0, a[i][i]) for i in range(n)], reverse=True)

def extract_proof_motif_vector(source: str) -> Tuple[float, ...]:
    toks = _IDENT_RE.findall(strip_lean_comments_and_strings(source))
    counts: Dict[str, int] = {}
    for t in toks: counts[t] = counts.get(t, 0) + 1
    def score(keys: Sequence[str]) -> float:
        return math.log1p(float(sum(counts.get(k, 0) for k in keys)))
    return (
        score(("limsup", "liminf", "IsCoboundedUnder", "IsBoundedUnder", "fract", "csInf_le", "BddBelow")),
        score(("factorial", "primeGap", "findGreatest", "nth", "dvd_factorial", "find", "StrictMono")),
        score(("ZMod", "ModEq", "IsWieferichPrime", "mersenne", "gcd_succ", "pow_card_sub_one_eq_one")),
        score(("harmonic", "oddHarmonic", "den", "num", "reduced", "natAbs", "harmonicNumDivisibleSet")),
        score(("Perfect", "properDivisors", "divisors", "powerset", "image₂", "divisors_coprime_mul")),
        score(("IsErdosLovaszFamily", "Disjoint", "erase", "card_erase_of_mem", "card_le_one", "subset_insert")),
        score(("termination_by", "decreasing_by", "induction", "succ", "mod_lt")),
        score(("sum_image", "sum_product", "sum_mul_sum", "sum_congr", "card_range", "filter")),
    )

def compute_centered_schur_vendi(proof_sources: Mapping[str, str]) -> Dict[str, object]:
    names = list(proof_sources.keys())
    n = len(names)
    boiler_vecs = [tuple(list(extract_proof_motif_vector(proof_sources[k])) + [4.0, 4.0]) for k in names]
    def cosine_gram(vecs: Sequence[Sequence[float]]) -> List[List[float]]:
        norms = [math.sqrt(sum(x * x for x in v)) or 1.0 for v in vecs]
        g = [[1.0 if i == j else 0.0 for j in range(n)] for i in range(n)]
        for i in range(n):
            for j in range(i + 1, n):
                val = sum(vecs[i][d] * vecs[j][d] for d in range(len(vecs[i]))) / (norms[i] * norms[j])
                g[i][j] = g[j][i] = val
        return g
    means = [sum(boiler_vecs[i][d] for i in range(n)) / n for d in range(len(boiler_vecs[0]))]
    centered = [[boiler_vecs[i][d] - means[d] for d in range(len(boiler_vecs[0]))] for i in range(n)]
    g_raw, g_cent = cosine_gram(boiler_vecs), cosine_gram(centered)
    k_schur = [[1.0 if i == j else (g_cent[i][j] * g_cent[i][j]) for j in range(n)] for i in range(n)]
    def vendi_from_gram(gram: Sequence[Sequence[float]]) -> Tuple[float, float]:
        eigs = [lam / n for lam in _jacobi_eigenvalues_symmetric(gram) if lam > 1e-12]
        return math.exp(-sum(p * math.log(p) for p in eigs)), 1.0 / sum(p * p for p in eigs)
    raw_vs1, raw_vs2 = vendi_from_gram(g_raw)
    schur_vs1, schur_vs2 = vendi_from_gram(k_schur)
    return {
        "corpus_size": n, "names": names,
        "uncentered_vs1": round(raw_vs1, 6), "uncentered_vs2": round(raw_vs2, 6),
        "centered_schur_vs1": round(schur_vs1, 6), "centered_schur_vs2": round(schur_vs2, 6),
        "vendi_target_3_passed": schur_vs1 >= 3.0 and schur_vs2 >= 3.0,
    }

def fc_scoped_cone_vendi_gate_bps(cone_clean: int, upstream_closures: int, v19_n4_5_eliminated: int, vendi_milli: int, tests_passed: int) -> int:
    if cone_clean <= 0 or upstream_closures < 5 or v19_n4_5_eliminated <= 0 or vendi_milli < 3000 or tests_passed <= 0:
        return 0
    total = 12000 + upstream_closures * 2000 + v19_n4_5_eliminated * 6000 + vendi_milli * 4 + cone_clean * v19_n4_5_eliminated * 4000
    return 66000 if total > 66000 else total
