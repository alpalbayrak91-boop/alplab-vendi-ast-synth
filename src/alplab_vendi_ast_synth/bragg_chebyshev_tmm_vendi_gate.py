# SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak
# SPDX-License-Identifier: MIT
"""Constructive Integer Polynomial Ring (PolyZ), Unimodular Acoustic Bragg TMM
Algebra, and KONU-4 Bragg-Chebyshev Vendi AST Spectral Diversity Gate.

Mirrors `formal/AcousticBraggTmmUnimodularProof.lean` (56 theorems, Pure-Init
Lean 4.36.0, `--trust=0 -DwarningAsError=true`, 0 Classical.choice, 0 Quot.sound,
0 sorryAx, 0 decide) using Python 3.10+ standard library only.
"""

from __future__ import annotations

import ast
from dataclasses import dataclass
import math
import os
import pathlib
import re
import shutil
import subprocess
import tempfile
from typing import Any, Dict, List, Mapping, Optional, Sequence, Tuple


def _trim_coeffs(coeffs: Sequence[int]) -> Tuple[int, ...]:
    out = [int(c) for c in coeffs]
    while out and out[-1] == 0:
        out.pop()
    return tuple(out)


@dataclass(frozen=True)
class PolyZ:
    """Constructive univariate polynomial over Z in little-endian basis."""

    coeffs: Tuple[int, ...]

    def __post_init__(self) -> None:
        object.__setattr__(self, "coeffs", _trim_coeffs(self.coeffs))

    @classmethod
    def zero(cls) -> "PolyZ":
        return cls(())

    @classmethod
    def const(cls, c: int) -> "PolyZ":
        return cls((int(c),))

    @classmethod
    def monomial_x(cls) -> "PolyZ":
        return cls((0, 1))

    @property
    def degree(self) -> int:
        return len(self.coeffs) - 1

    def eval(self, x: int) -> int:
        """Horner evaluation matching `evalPoly` in Lean 4."""
        xi = int(x)
        acc = 0
        for c in reversed(self.coeffs):
            acc = c + xi * acc
        return acc

    def scale(self, k: int) -> "PolyZ":
        ki = int(k)
        if ki == 0 or not self.coeffs:
            return PolyZ.zero()
        return PolyZ(tuple(ki * c for c in self.coeffs))

    def neg(self) -> "PolyZ":
        return PolyZ(tuple(-c for c in self.coeffs))

    def add(self, other: "PolyZ") -> "PolyZ":
        n = max(len(self.coeffs), len(other.coeffs))
        out = [
            (self.coeffs[i] if i < len(self.coeffs) else 0)
            + (other.coeffs[i] if i < len(other.coeffs) else 0)
            for i in range(n)
        ]
        return PolyZ(out)

    def sub(self, other: "PolyZ") -> "PolyZ":
        return self.add(other.neg())

    def shift(self) -> "PolyZ":
        if not self.coeffs:
            return PolyZ.zero()
        return PolyZ((0,) + self.coeffs)

    def mul(self, other: "PolyZ") -> "PolyZ":
        if not self.coeffs or not other.coeffs:
            return PolyZ.zero()
        out = [0] * (len(self.coeffs) + len(other.coeffs) - 1)
        for i, a in enumerate(self.coeffs):
            for j, b in enumerate(other.coeffs):
                out[i + j] += a * b
        return PolyZ(out)


def cheb_poly_s_pair(n: int) -> Tuple[PolyZ, PolyZ]:
    """Linear-time structural recursion `(S_n(X), S_{n+1}(X))` in `PolyZ`."""
    if n < 0:
        raise ValueError("n must be non-negative")
    p0 = PolyZ.zero()
    p1 = PolyZ.const(1)
    for _ in range(n):
        p0, p1 = p1, p1.shift().sub(p0)
    return p0, p1


def cheb_poly_s(n: int) -> PolyZ:
    """Chebyshev polynomial `S_n(X) = U_{n-1}(X / 2)` over `Z[X]`."""
    return cheb_poly_s_pair(n)[0]


def cassini_poly(n: int) -> PolyZ:
    """Cassini polynomial `S_n(X)^2 + S_{n+1}(X)^2 - X * S_n(X) * S_{n+1}(X)`."""
    sn, sn1 = cheb_poly_s_pair(n)
    return sn.mul(sn).add(sn1.mul(sn1)).sub(sn.mul(sn1).shift())


def cheb_s_int(t: int, n: int) -> int:
    """Direct integer recurrence `chebS t n`."""
    if n < 0:
        raise ValueError("n must be non-negative")
    if n == 0:
        return 0
    s0, s1 = 0, 1
    ti = int(t)
    for _ in range(n - 1):
        s0, s1 = s1, ti * s1 - s0
    return s1


@dataclass(frozen=True)
class LosslessTMM:
    """Lossless 2x2 acoustic transfer matrix `[[a, i*b], [i*c, d]]` over `Int`."""

    a: int
    b: int
    c: int
    d: int

    @classmethod
    def id_mat(cls) -> "LosslessTMM":
        return cls(1, 0, 0, 1)

    @classmethod
    def half_wave_layer(cls) -> "LosslessTMM":
        return cls(-1, 0, 0, -1)

    @classmethod
    def from_unimodular_trace(cls, trace_val: int, d_asym: int = 0) -> "LosslessTMM":
        """Exact 2-parameter unimodular family with `det == 1` and `tr == trace_val`."""
        d_i = int(d_asym)
        a_i = int(trace_val) - d_i
        b_i = 1 - a_i * d_i
        return cls(a=a_i, b=b_i, c=1, d=d_i)

    @property
    def det(self) -> int:
        return self.a * self.d + self.b * self.c

    @property
    def tr(self) -> int:
        return self.a + self.d

    def rev(self) -> "LosslessTMM":
        return LosslessTMM(self.d, self.b, self.c, self.a)

    def scale(self, k: int) -> "LosslessTMM":
        ki = int(k)
        return LosslessTMM(ki * self.a, ki * self.b, ki * self.c, ki * self.d)

    def add(self, other: "LosslessTMM") -> "LosslessTMM":
        return LosslessTMM(
            self.a + other.a,
            self.b + other.b,
            self.c + other.c,
            self.d + other.d,
        )

    def mul(self, other: "LosslessTMM") -> "LosslessTMM":
        return LosslessTMM(
            self.a * other.a - self.b * other.c,
            self.a * other.b + self.b * other.d,
            self.c * other.a + self.d * other.c,
            self.d * other.d - self.c * other.b,
        )

    def pow(self, n: int) -> "LosslessTMM":
        if n < 0:
            raise ValueError("n must be non-negative")
        acc = LosslessTMM.id_mat()
        base = self
        exp = n
        while exp > 0:
            if exp & 1:
                acc = acc.mul(base)
            base = base.mul(base)
            exp >>= 1
        return acc

    def denom_sq_scaled(self, z0: int, zs: int) -> int:
        u = self.a * zs + z0 * self.d
        v = self.b + z0 * zs * self.c
        return u * u + v * v

    def num_sq_scaled(self, z0: int, zs: int) -> int:
        u = self.a * zs - z0 * self.d
        v = self.b - z0 * zs * self.c
        return u * u + v * v


def layer_scaled(z: int, cos_num: int, sin_num: int) -> LosslessTMM:
    return LosslessTMM(z * cos_num, z * z * sin_num, sin_num, z * cos_num)


def bilayer_quarter_scaled(z1: int, z2: int) -> LosslessTMM:
    return LosslessTMM(-(z1 * z1), 0, 0, -(z2 * z2))


def mirror_bilayer_quarter_scaled(z1: int, z2: int) -> LosslessTMM:
    return LosslessTMM(-(z2 * z2), 0, 0, -(z1 * z1))


def defect_cavity_general_scaled(z1: int, z2: int, zd: int, m: int, k: int) -> LosslessTMM:
    left = bilayer_quarter_scaled(z1, z2).pow(m)
    defect = layer_scaled(zd, (-1) ** k, 0)
    right = mirror_bilayer_quarter_scaled(z1, z2).pow(m)
    return left.mul(defect).mul(right)


@dataclass(frozen=True)
class AstBraggSignature:
    """Exact structural signature and unimodular Bragg TMM descriptor of a Python AST."""

    candidate_id: str
    max_depth: int
    branch_nodes: int
    loop_nodes: int
    arith_nodes: int
    compare_nodes: int
    call_nodes: int
    return_nodes: int
    unimodular_mat: LosslessTMM
    stopband_margin_n3: int
    feature_unit_vec: Tuple[float, ...]


def extract_ast_bragg_signature(candidate_id: str, source_code: str, z0: int = 2) -> AstBraggSignature:
    """Parse a Python candidate into an exact unimodular TMM and normalized spectral feature."""
    tree = ast.parse(source_code)
    branch_nodes = 0
    loop_nodes = 0
    arith_nodes = 0
    compare_nodes = 0
    call_nodes = 0
    return_nodes = 0
    binop_tags = [0, 0, 0, 0]

    def _walk(node: ast.AST, depth: int) -> int:
        nonlocal branch_nodes, loop_nodes, arith_nodes, compare_nodes, call_nodes, return_nodes
        best = depth
        if isinstance(node, (ast.If, ast.IfExp, ast.Match)):
            branch_nodes += 1
        elif isinstance(
            node,
            (
                ast.For,
                ast.While,
                ast.AsyncFor,
                ast.ListComp,
                ast.GeneratorExp,
                ast.DictComp,
                ast.SetComp,
            ),
        ):
            loop_nodes += 1
        elif isinstance(node, ast.BinOp):
            arith_nodes += 1
            if isinstance(node.op, (ast.Add, ast.Sub)):
                binop_tags[0] += 1
            elif isinstance(node.op, (ast.Mult, ast.FloorDiv, ast.Div, ast.Mod, ast.Pow)):
                binop_tags[1] += 1
            else:
                binop_tags[2] += 1
        elif isinstance(node, ast.BoolOp):
            binop_tags[3] += 1
        elif isinstance(node, ast.Compare):
            compare_nodes += 1
        elif isinstance(node, ast.Call):
            call_nodes += 1
        elif isinstance(node, ast.Return):
            return_nodes += 1
        for child in ast.iter_child_nodes(node):
            c_depth = _walk(child, depth + 1)
            if c_depth > best:
                best = c_depth
        return best

    max_depth = _walk(tree, 0)
    trace_val = 2 + branch_nodes + 2 * loop_nodes + (arith_nodes % 5)
    d_asym = 1 + compare_nodes + call_nodes - return_nodes
    mat = LosslessTMM.from_unimodular_trace(trace_val=trace_val, d_asym=d_asym)
    s3 = cheb_poly_s(3).eval(mat.tr)
    margin_n3 = (s3 * s3) * mat.num_sq_scaled(z0, z0)

    raw_vec = [
        float(max_depth),
        float(branch_nodes * 2),
        float(loop_nodes * 3),
        float(compare_nodes * 2),
        float(call_nodes),
        float(binop_tags[0]),
        float(binop_tags[1] * 2),
        float(binop_tags[2] * 3),
        float(binop_tags[3] * 2),
        math.log1p(float(margin_n3)),
    ]
    norm = math.sqrt(sum(v * v for v in raw_vec))
    unit_vec = tuple(v / norm for v in raw_vec) if norm > 0.0 else tuple([1.0] + [0.0] * (len(raw_vec) - 1))
    return AstBraggSignature(
        candidate_id=candidate_id,
        max_depth=max_depth,
        branch_nodes=branch_nodes,
        loop_nodes=loop_nodes,
        arith_nodes=arith_nodes,
        compare_nodes=compare_nodes,
        call_nodes=call_nodes,
        return_nodes=return_nodes,
        unimodular_mat=mat,
        stopband_margin_n3=margin_n3,
        feature_unit_vec=unit_vec,
    )


def _jacobi_eigenvalues_sym(matrix: Sequence[Sequence[float]], max_sweeps: int = 64) -> List[float]:
    """Deterministic cyclic Jacobi eigensolver for small symmetric PSD Gram matrices."""
    n = len(matrix)
    if n == 0:
        return []
    if n == 1:
        return [float(matrix[0][0])]
    a = [[float(matrix[i][j]) for j in range(n)] for i in range(n)]
    for _ in range(max_sweeps):
        max_off = 0.0
        for p in range(n):
            for q in range(p + 1, n):
                apq = a[p][q]
                if abs(apq) > max_off:
                    max_off = abs(apq)
                if abs(apq) <= 1e-14:
                    continue
                tau = (a[q][q] - a[p][p]) / (2.0 * apq)
                t = (1.0 / (tau + math.hypot(1.0, tau))) if tau >= 0.0 else (-1.0 / (-tau + math.hypot(1.0, tau)))
                c = 1.0 / math.hypot(1.0, t)
                s = t * c
                app = a[p][p]
                aqq = a[q][q]
                a[p][p] = app - t * apq
                a[q][q] = aqq + t * apq
                a[p][q] = 0.0
                a[q][p] = 0.0
                for r in range(n):
                    if r != p and r != q:
                        arp = a[r][p]
                        arq = a[r][q]
                        a[r][p] = c * arp - s * arq
                        a[p][r] = a[r][p]
                        a[r][q] = s * arp + c * arq
                        a[q][r] = a[r][q]
        if max_off <= 1e-13:
            break
    return [max(0.0, a[i][i]) for i in range(n)]


def compute_vendi_scores(signatures: Sequence[AstBraggSignature]) -> Tuple[float, float]:
    """Return `(vendi_vs1, vendi_vs2)` over cosine similarity Gram matrix `K / N`."""
    n = len(signatures)
    if n == 0:
        return (0.0, 0.0)
    if n == 1:
        return (1.0, 1.0)
    gram = [[0.0] * n for _ in range(n)]
    frob_sq = 0.0
    for i in range(n):
        vi = signatures[i].feature_unit_vec
        for j in range(n):
            dot = sum(a * b for a, b in zip(vi, signatures[j].feature_unit_vec))
            dot_clamped = max(-1.0, min(1.0, dot))
            kij = 0.5 * (1.0 + dot_clamped)
            gram[i][j] = kij / float(n)
            frob_sq += (kij / float(n)) ** 2
    eigs = _jacobi_eigenvalues_sym(gram)
    entropy = 0.0
    for lam in eigs:
        if lam > 1e-15:
            entropy -= lam * math.log(lam)
    vs1 = math.exp(entropy)
    vs2 = (1.0 / frob_sq) if frob_sq > 0.0 else 1.0
    return (vs1, vs2)


def select_diverse_bragg_vendi_candidates(
    candidates: Mapping[str, str],
    k: int,
    *,
    incumbent_id: Optional[str] = None,
    min_stopband_margin_n3: int = 1,
    clone_cosine_cap: float = 0.995,
    z0: int = 2,
) -> Dict[str, Any]:
    """Greedy Incumbent-as-Ingredient + Bragg-Chebyshev Vendi AST diversity selector."""
    if k <= 0:
        raise ValueError("k must be positive")
    sigs: Dict[str, AstBraggSignature] = {}
    admissible: List[AstBraggSignature] = []
    rejected_stopband: List[str] = []

    for cid in sorted(candidates.keys()):
        sig = extract_ast_bragg_signature(cid, candidates[cid], z0=z0)
        sigs[cid] = sig
        m = sig.unimodular_mat
        if m.det != 1 or m.num_sq_scaled(z0, z0) + 4 * z0 * z0 != m.denom_sq_scaled(z0, z0):
            rejected_stopband.append(cid)
            continue
        if sig.stopband_margin_n3 < min_stopband_margin_n3:
            rejected_stopband.append(cid)
            continue
        admissible.append(sig)

    selected: List[AstBraggSignature] = []
    rejected_clones: List[str] = []

    if incumbent_id is not None and incumbent_id in sigs and sigs[incumbent_id] in admissible:
        selected.append(sigs[incumbent_id])

    while len(selected) < min(k, len(admissible)):
        best_sig: Optional[AstBraggSignature] = None
        best_vs1 = -1.0
        for cand in admissible:
            if any(s.candidate_id == cand.candidate_id for s in selected):
                continue
            if selected:
                max_cos = max(
                    sum(a * b for a, b in zip(cand.feature_unit_vec, s.feature_unit_vec))
                    for s in selected
                )
                if max_cos >= clone_cosine_cap and cand.unimodular_mat.tr == selected[0].unimodular_mat.tr:
                    if cand.candidate_id not in rejected_clones:
                        rejected_clones.append(cand.candidate_id)
                    continue
            trial_vs1, _ = compute_vendi_scores(selected + [cand])
            if trial_vs1 > best_vs1:
                best_vs1 = trial_vs1
                best_sig = cand
        if best_sig is None:
            break
        selected.append(best_sig)

    vs1, vs2 = compute_vendi_scores(selected)
    naive_slice = admissible[: len(selected)]
    naive_vs1, naive_vs2 = compute_vendi_scores(naive_slice)
    return {
        "selected_ids": [s.candidate_id for s in selected],
        "rejected_stopband_ids": rejected_stopband,
        "rejected_clone_ids": sorted(rejected_clones),
        "vendi_vs1": vs1,
        "vendi_vs2": vs2,
        "naive_vendi_vs1": naive_vs1,
        "naive_vendi_vs2": naive_vs2,
        "traces": {s.candidate_id: s.unimodular_mat.tr for s in selected},
        "stopband_margins_n3": {s.candidate_id: s.stopband_margin_n3 for s in selected},
    }


_THEOREM_DECL_RE = re.compile(r"^theorem\s+([A-Za-z0-9_']+)\b", re.MULTILINE)
_DECIDE_TACTIC_RE = re.compile(r"\bby\s+decide\b")
_SORRY_TOKEN_RE = re.compile(r"\bsorry\b")
_CUSTOM_AXIOM_RE = re.compile(r"^\s*axiom\s+", re.MULTILINE)


def _strip_lean_comments(src: str) -> str:
    no_block = re.sub(r"/-[\s\S]*?-/", "", src)
    return "\n".join(line.split("--", 1)[0] for line in no_block.splitlines())


def audit_acoustic_bragg_lean_certificate(
    repo_root: pathlib.Path,
    *,
    run_compiler: bool = False,
    timeout_sec: int = 60,
) -> Dict[str, Any]:
    """Audit `formal/AcousticBraggTmmUnimodularProof.lean` for 0 Classical.choice and 0 decide."""
    lean_path = repo_root / "formal" / "AcousticBraggTmmUnimodularProof.lean"
    if not lean_path.is_file():
        raise FileNotFoundError(f"Missing Lean proof file: {lean_path}")
    raw = lean_path.read_text(encoding="utf-8")
    code_only = _strip_lean_comments(raw)
    public_theorems = _THEOREM_DECL_RE.findall(code_only)
    printed_theorems = [
        ln.strip().split()[2]
        for ln in code_only.splitlines()
        if ln.strip().startswith("#print axioms ") and len(ln.strip().split()) == 3
    ]
    decide_hits = _DECIDE_TACTIC_RE.findall(code_only) + [
        ln for ln in code_only.splitlines() if ln.strip() == "decide"
    ]
    sorry_hits = _SORRY_TOKEN_RE.findall(code_only)
    custom_axiom_hits = _CUSTOM_AXIOM_RE.findall(code_only)

    report: Dict[str, Any] = {
        "file": lean_path.relative_to(repo_root).as_posix(),
        "spdx_mit": "SPDX-License-Identifier: MIT" in "\n".join(raw.splitlines()[:15]),
        "chr36_count": raw.encode("utf-8").count(36),
        "public_theorem_count": len(public_theorems),
        "print_axioms_count": len(printed_theorems),
        "public_equals_printed": public_theorems == printed_theorems,
        "decide_tactic_count": len(decide_hits),
        "sorry_token_count": len(sorry_hits),
        "custom_axiom_decl_count": len(custom_axiom_hits),
        "compiler_checked": False,
        "compiler_mode": None,
        "classical_choice_count": 0,
        "quot_sound_count": 0,
        "sorry_ax_count": 0,
        "of_reduce_bool_count": 0,
        "axiom_lines_parsed": 0,
    }

    if not run_compiler:
        return report

    elan_bin = pathlib.Path.home() / ".elan" / "bin"
    lake_bin = shutil.which("lake") or (str(elan_bin / "lake") if (elan_bin / "lake").is_file() else None)
    lean_bin = shutil.which("lean") or (str(elan_bin / "lean") if (elan_bin / "lean").is_file() else None)
    if not lake_bin and not lean_bin:
        return report

    with tempfile.TemporaryDirectory(prefix="bragg_lean_cert_") as tmp:
        tmp_dir = pathlib.Path(tmp)
        (tmp_dir / "formal").mkdir(parents=True, exist_ok=True)
        shutil.copy2(lean_path, tmp_dir / "formal" / "AcousticBraggTmmUnimodularProof.lean")
        for cfg_name in ("lean-toolchain", "lakefile.toml"):
            src_cfg = repo_root / cfg_name
            if src_cfg.is_file():
                shutil.copy2(src_cfg, tmp_dir / cfg_name)
        env = dict(os.environ)
        if elan_bin.is_dir():
            env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
        if lake_bin and (tmp_dir / "lakefile.toml").is_file():
            cmd = [
                lake_bin,
                "env",
                "lean",
                "--trust=0",
                "-DwarningAsError=true",
                "formal/AcousticBraggTmmUnimodularProof.lean",
            ]
            mode = "lake_env_lean_trust0"
        else:
            assert lean_bin is not None
            cmd = [
                lean_bin,
                "--trust=0",
                "-DwarningAsError=true",
                "formal/AcousticBraggTmmUnimodularProof.lean",
            ]
            mode = "lean_trust0"
        proc = subprocess.run(
            cmd,
            cwd=str(tmp_dir),
            env=env,
            capture_output=True,
            text=True,
            timeout=timeout_sec,
            check=False,
        )
        if proc.returncode != 0:
            raise RuntimeError(f"Lean verification failed (rc={proc.returncode}): {proc.stdout}\n{proc.stderr}")
        axiom_lines = [
            ln.strip()
            for ln in proc.stdout.splitlines()
            if "depends on axioms:" in ln or "does not depend on any axioms" in ln
        ]
        report["compiler_checked"] = True
        report["compiler_mode"] = mode
        report["axiom_lines_parsed"] = len(axiom_lines)
        report["classical_choice_count"] = sum(1 for ln in axiom_lines if "Classical.choice" in ln)
        report["quot_sound_count"] = sum(1 for ln in axiom_lines if "Quot.sound" in ln)
        report["sorry_ax_count"] = sum(1 for ln in axiom_lines if "sorryAx" in ln)
        report["of_reduce_bool_count"] = sum(1 for ln in axiom_lines if "ofReduceBool" in ln or "trustCompiler" in ln)
    return report
