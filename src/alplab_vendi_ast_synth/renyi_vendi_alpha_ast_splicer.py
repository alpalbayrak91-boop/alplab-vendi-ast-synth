# SPDX-License-Identifier: MIT
"""Zero-dependency Alpha-Normalized Dead-Code-Pruned WL-AST Renyi-Vendi & IaI Splicer.

KONU-4-ONCU-ARGE-VITRIN research module using only Python stdlib (ast, math, hashlib).
Implements:
  1. DeadCodePruner: algebraic identity folding (x+0, x*1, x-0, etc.) & unreachable pruning.
  2. AlphaNormalizer: lexical-scope variable and function alpha-canonicalization.
  3. Weisfeiler-Lehman (WL) subtree kernel on canonical ASTs.
  4. Schur-Hadamard PSD Gram matrix construction and Jacobi spectral PSD verifier.
  5. Multi-order Renyi-Vendi Scores (VS_1, VS_2, VS_inf, qVS_1).
  6. CreativeDC Pareto frontier selector.
  7. Incumbent-as-Ingredient (IaI) deterministic AST splicer.
"""

import ast
import hashlib
import math

_BUILTIN_SAFE_NAMES = frozenset({
    "abs", "all", "any", "bool", "dict", "enumerate", "filter", "float",
    "int", "len", "list", "map", "max", "min", "pow", "range", "round",
    "set", "sorted", "str", "sum", "tuple", "zip", "True", "False", "None",
})


def _is_num(node, target):
    return (
        isinstance(node, ast.Constant)
        and isinstance(node.value, (int, float))
        and not isinstance(node.value, bool)
        and node.value == target
    )


def _is_pure_expr(node):
    if isinstance(node, (ast.Constant, ast.Name)):
        return True
    if isinstance(node, ast.UnaryOp):
        return _is_pure_expr(node.operand)
    if isinstance(node, ast.BinOp):
        return _is_pure_expr(node.left) and _is_pure_expr(node.right)
    if isinstance(node, (ast.Tuple, ast.List)):
        return all(_is_pure_expr(e) for e in node.elts)
    return False


def _fold_const_binop(left_val, right_val, op):
    if isinstance(left_val, bool) or isinstance(right_val, bool):
        return None
    if isinstance(op, ast.Add):
        return left_val + right_val
    if isinstance(op, ast.Sub):
        return left_val - right_val
    if isinstance(op, ast.Mult):
        return left_val * right_val
    if isinstance(op, ast.BitOr) and isinstance(left_val, int) and isinstance(right_val, int):
        return left_val | right_val
    if isinstance(op, ast.BitXor) and isinstance(left_val, int) and isinstance(right_val, int):
        return left_val ^ right_val
    if isinstance(op, ast.BitAnd) and isinstance(left_val, int) and isinstance(right_val, int):
        return left_val & right_val
    return None


class DeadCodePruner(ast.NodeTransformer):
    """Prunes algebraic no-ops, dead branches, unreachable code, and unused pure locals."""

    def visit_BinOp(self, node):
        node = self.generic_visit(node)
        left, right, op = node.left, node.right, node.op

        if (
            isinstance(left, ast.Constant)
            and isinstance(right, ast.Constant)
            and isinstance(left.value, (int, float))
            and isinstance(right.value, (int, float))
            and not isinstance(left.value, bool)
            and not isinstance(right.value, bool)
        ):
            folded = _fold_const_binop(left.value, right.value, op)
            if folded is not None:
                return ast.copy_location(ast.Constant(value=folded), node)

        if isinstance(op, ast.Add):
            if _is_num(right, 0):
                return left
            if _is_num(left, 0):
                return right
        elif isinstance(op, ast.Sub):
            if _is_num(right, 0):
                return left
        elif isinstance(op, ast.Mult):
            if _is_num(right, 1):
                return left
            if _is_num(left, 1):
                return right
            if _is_num(right, 0) and _is_pure_expr(left):
                return ast.copy_location(ast.Constant(value=0), node)
            if _is_num(left, 0) and _is_pure_expr(right):
                return ast.copy_location(ast.Constant(value=0), node)
        elif isinstance(op, (ast.Div, ast.FloorDiv)):
            if _is_num(right, 1):
                return left
        elif isinstance(op, ast.Pow):
            if _is_num(right, 1):
                return left
        elif isinstance(op, (ast.BitOr, ast.BitXor)):
            if _is_num(right, 0):
                return left
            if _is_num(left, 0):
                return right
        elif isinstance(op, (ast.LShift, ast.RShift)):
            if _is_num(right, 0):
                return left
        return node

    def visit_UnaryOp(self, node):
        node = self.generic_visit(node)
        if isinstance(node.op, ast.UAdd):
            return node.operand
        if isinstance(node.op, ast.USub) and isinstance(node.operand, ast.UnaryOp):
            if isinstance(node.operand.op, ast.USub):
                return node.operand.operand
        return node

    def _prune_stmt_list(self, stmts):
        cleaned = []
        for stmt in stmts:
            visited = self.visit(stmt)
            if visited is None:
                continue
            items = visited if isinstance(visited, list) else [visited]
            for item in items:
                if isinstance(item, ast.Pass):
                    continue
                if isinstance(item, ast.Expr) and _is_pure_expr(item.value):
                    continue
                if (
                    isinstance(item, ast.Assign)
                    and len(item.targets) == 1
                    and isinstance(item.targets[0], ast.Name)
                    and isinstance(item.value, ast.Name)
                    and item.targets[0].id == item.value.id
                ):
                    continue
                cleaned.append(item)
                if isinstance(item, (ast.Return, ast.Raise, ast.Break, ast.Continue)):
                    return cleaned
        return cleaned

    def visit_If(self, node):
        node.test = self.visit(node.test)
        node.body = self._prune_stmt_list(node.body)
        node.orelse = self._prune_stmt_list(node.orelse)
        if isinstance(node.test, ast.Constant):
            if bool(node.test.value):
                return node.body if node.body else None
            return node.orelse if node.orelse else None
        if not node.body and not node.orelse:
            return None
        if not node.body:
            node.body = [ast.Pass()]
        return node

    def visit_While(self, node):
        node.test = self.visit(node.test)
        node.body = self._prune_stmt_list(node.body)
        node.orelse = self._prune_stmt_list(node.orelse)
        if isinstance(node.test, ast.Constant) and not bool(node.test.value):
            return node.orelse if node.orelse else None
        if not node.body:
            node.body = [ast.Pass()]
        return node

    def visit_For(self, node):
        node.target = self.visit(node.target)
        node.iter = self.visit(node.iter)
        node.body = self._prune_stmt_list(node.body)
        node.orelse = self._prune_stmt_list(node.orelse)
        if not node.body:
            node.body = [ast.Pass()]
        return node

    def _prune_unused_pure_locals(self, fn_node):
        loaded = set()
        for sub in ast.walk(fn_node):
            if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
                loaded.add(sub.id)
        new_body = []
        for stmt in fn_node.body:
            if (
                isinstance(stmt, ast.Assign)
                and len(stmt.targets) == 1
                and isinstance(stmt.targets[0], ast.Name)
                and stmt.targets[0].id not in loaded
                and _is_pure_expr(stmt.value)
            ):
                continue
            new_body.append(stmt)
        fn_node.body = new_body if new_body else [ast.Pass()]
        return fn_node

    def visit_FunctionDef(self, node):
        node.body = self._prune_stmt_list(node.body)
        if not node.body:
            node.body = [ast.Pass()]
        return self._prune_unused_pure_locals(node)

    def visit_Module(self, node):
        node.body = self._prune_stmt_list(node.body)
        return node


def prune_dead_code(tree, max_passes=8):
    """Apply DeadCodePruner iteratively until fixpoint."""
    pruner = DeadCodePruner()
    prev_dump = None
    for _ in range(max_passes):
        tree = pruner.visit(tree)
        ast.fix_missing_locations(tree)
        cur_dump = ast.dump(tree, include_attributes=False)
        if cur_dump == prev_dump:
            break
        prev_dump = cur_dump
    return tree


class AlphaNormalizer(ast.NodeTransformer):
    """Lexical alpha-normalizer making ASTs invariant to variable & function renaming."""

    def __init__(self, normalize_func_names=True, strip_annotations=True):
        super().__init__()
        self.normalize_func_names = normalize_func_names
        self.strip_annotations = strip_annotations
        self._scopes = [{}]
        self._free_map = {}
        self._fn_map = {}
        self._var_counter = 0
        self._free_counter = 0
        self._fn_counter = 0

    def _bind(self, name):
        if name in _BUILTIN_SAFE_NAMES:
            return name
        scope = self._scopes[-1]
        if name not in scope:
            scope[name] = "v" + str(self._var_counter)
            self._var_counter += 1
        return scope[name]

    def _resolve(self, name):
        if name in _BUILTIN_SAFE_NAMES:
            return name
        for scope in reversed(self._scopes):
            if name in scope:
                return scope[name]
        if name in self._fn_map:
            return self._fn_map[name]
        if name not in self._free_map:
            self._free_map[name] = "free" + str(self._free_counter)
            self._free_counter += 1
        return self._free_map[name]

    def _bind_fn(self, name):
        if not self.normalize_func_names:
            return name
        if name not in self._fn_map:
            self._fn_map[name] = "fn" + str(self._fn_counter)
            self._fn_counter += 1
        return self._fn_map[name]

    def _bind_target(self, target):
        if isinstance(target, ast.Name):
            target.id = self._bind(target.id)
        elif isinstance(target, (ast.Tuple, ast.List)):
            for elt in target.elts:
                self._bind_target(elt)
        elif isinstance(target, ast.Starred):
            self._bind_target(target.value)

    def visit_FunctionDef(self, node):
        node.name = self._bind_fn(node.name)
        if self.strip_annotations:
            node.returns = None
        self._scopes.append({})
        args = node.args
        all_args = list(args.posonlyargs) + list(args.args) + list(args.kwonlyargs)
        if args.vararg is not None:
            all_args.append(args.vararg)
        if args.kwarg is not None:
            all_args.append(args.kwarg)
        for a in all_args:
            a.arg = self._bind(a.arg)
            if self.strip_annotations:
                a.annotation = None
        args.defaults = [self.visit(d) for d in args.defaults]
        args.kw_defaults = [self.visit(d) if d is not None else None for d in args.kw_defaults]
        node.decorator_list = [self.visit(d) for d in node.decorator_list]
        node.body = [self.visit(s) for s in node.body]
        self._scopes.pop()
        return node

    def visit_Lambda(self, node):
        self._scopes.append({})
        args = node.args
        all_args = list(args.posonlyargs) + list(args.args) + list(args.kwonlyargs)
        if args.vararg is not None:
            all_args.append(args.vararg)
        if args.kwarg is not None:
            all_args.append(args.kwarg)
        for a in all_args:
            a.arg = self._bind(a.arg)
        node.body = self.visit(node.body)
        self._scopes.pop()
        return node

    def visit_Assign(self, node):
        node.value = self.visit(node.value)
        for t in node.targets:
            self._bind_target(t)
            self.visit(t)
        return node

    def visit_AugAssign(self, node):
        node.value = self.visit(node.value)
        if isinstance(node.target, ast.Name):
            node.target.id = self._resolve(node.target.id)
        else:
            node.target = self.visit(node.target)
        return node

    def visit_For(self, node):
        node.iter = self.visit(node.iter)
        self._bind_target(node.target)
        node.target = self.visit(node.target)
        node.body = [self.visit(s) for s in node.body]
        node.orelse = [self.visit(s) for s in node.orelse]
        return node

    def visit_ListComp(self, node):
        self._scopes.append({})
        for gen in node.generators:
            gen.iter = self.visit(gen.iter)
            self._bind_target(gen.target)
            gen.target = self.visit(gen.target)
            gen.ifs = [self.visit(c) for c in gen.ifs]
        node.elt = self.visit(node.elt)
        self._scopes.pop()
        return node

    def visit_Name(self, node):
        if isinstance(node.ctx, ast.Store):
            node.id = self._bind(node.id)
        else:
            node.id = self._resolve(node.id)
        return node


def canonicalize_source(source, prune=True, alpha_normalize=True):
    """Parse, prune dead code, and alpha-normalize Python source into a canonical AST."""
    tree = ast.parse(source)
    if prune:
        tree = prune_dead_code(tree)
    if alpha_normalize:
        tree = AlphaNormalizer().visit(tree)
        ast.fix_missing_locations(tree)
    return tree


def canonical_ast_hash(source, prune=True, alpha_normalize=True):
    """Return deterministic SHA-256 hex digest of canonicalized AST."""
    tree = canonicalize_source(source, prune=prune, alpha_normalize=alpha_normalize)
    dumped = ast.dump(tree, include_attributes=False).encode("utf-8")
    return hashlib.sha256(dumped).hexdigest()


def _node_base_label(node):
    kind = type(node).__name__
    if isinstance(node, ast.Name):
        return "Name:" + node.id
    if isinstance(node, ast.Constant):
        return "Const:" + type(node.value).__name__ + ":" + repr(node.value)
    if isinstance(node, ast.FunctionDef):
        return "Fn:" + node.name + ":" + str(len(node.args.args))
    if isinstance(node, ast.arg):
        return "Arg:" + node.arg
    if isinstance(node, ast.BinOp):
        return "BinOp:" + type(node.op).__name__
    if isinstance(node, ast.UnaryOp):
        return "UnaryOp:" + type(node.op).__name__
    if isinstance(node, ast.BoolOp):
        return "BoolOp:" + type(node.op).__name__
    if isinstance(node, ast.Compare):
        ops = ",".join(type(o).__name__ for o in node.ops)
        return "Cmp:" + ops
    if isinstance(node, ast.Attribute):
        return "Attr:" + node.attr
    return kind


def _build_ast_tree_arrays(root):
    nodes = []
    children = []

    def dfs(u):
        idx = len(nodes)
        nodes.append(_node_base_label(u))
        children.append([])
        for ch in ast.iter_child_nodes(u):
            if isinstance(ch, (ast.Load, ast.Store, ast.Del, ast.operator, ast.unaryop, ast.cmpop, ast.boolop)):
                continue
            c_idx = dfs(ch)
            children[idx].append(c_idx)
        return idx

    dfs(root)
    return nodes, children


def wl_subtree_histogram(source, depth=3, decay=0.85, prune=True, alpha_normalize=True):
    """Compute weighted Weisfeiler-Lehman subtree multiset feature dict for canonical AST."""
    tree = canonicalize_source(source, prune=prune, alpha_normalize=alpha_normalize)
    labels, children = _build_ast_tree_arrays(tree)
    hist = {}
    for h in range(depth + 1):
        weight = math.sqrt(decay ** h)
        for lbl in labels:
            key = str(h) + ":" + lbl
            hist[key] = hist.get(key, 0.0) + weight
        if h == depth:
            break
        next_labels = []
        for idx, lbl in enumerate(labels):
            ch_str = ",".join(labels[c] for c in children[idx])
            raw = (str(h + 1) + "|" + lbl + "|(" + ch_str + ")").encode("utf-8")
            next_labels.append(hashlib.sha256(raw).hexdigest()[:16])
        labels = next_labels
    return hist


def _cosine_kernel_from_histograms(histograms):
    n = len(histograms)
    norms = []
    for h in histograms:
        sq = sum(v * v for v in h.values())
        norms.append(math.sqrt(sq) if sq > 0.0 else 1.0)
    gram = [[0.0] * n for _ in range(n)]
    for i in range(n):
        gram[i][i] = 1.0
        hi = histograms[i]
        for j in range(i + 1, n):
            hj = histograms[j]
            if len(hi) <= len(hj):
                dot = sum(val * hj.get(k, 0.0) for k, val in hi.items())
            else:
                dot = sum(val * hi.get(k, 0.0) for k, val in hj.items())
            sim = dot / (norms[i] * norms[j])
            if sim > 1.0:
                sim = 1.0
            elif sim < 0.0:
                sim = 0.0
            gram[i][j] = sim
            gram[j][i] = sim
    return gram


def structural_profile_vector(source, prune=True, alpha_normalize=True):
    """Extract structural depth/size/control-flow feature vector for secondary PSD kernel."""
    tree = canonicalize_source(source, prune=prune, alpha_normalize=alpha_normalize)
    node_count = 0
    max_depth = 0
    branch_count = 0
    loop_count = 0
    call_count = 0
    binop_count = 0

    def walk(u, d):
        nonlocal node_count, max_depth, branch_count, loop_count, call_count, binop_count
        node_count += 1
        if d > max_depth:
            max_depth = d
        if isinstance(u, (ast.If, ast.IfExp)):
            branch_count += 1
        elif isinstance(u, (ast.For, ast.While, ast.ListComp)):
            loop_count += 1
        elif isinstance(u, ast.Call):
            call_count += 1
        elif isinstance(u, ast.BinOp):
            binop_count += 1
        for ch in ast.iter_child_nodes(u):
            walk(ch, d + 1)

    walk(tree, 0)
    return (
        math.log1p(node_count),
        float(max_depth),
        float(branch_count),
        float(loop_count),
        float(call_count),
        float(binop_count),
    )


def rbf_gram_matrix(vectors, sigma=3.0):
    """Gaussian RBF PSD Gram matrix (guaranteed PSD by Bochner theorem)."""
    n = len(vectors)
    denom = 2.0 * sigma * sigma
    gram = [[0.0] * n for _ in range(n)]
    for i in range(n):
        gram[i][i] = 1.0
        vi = vectors[i]
        for j in range(i + 1, n):
            vj = vectors[j]
            dist_sq = sum((a - b) * (a - b) for a, b in zip(vi, vj))
            val = math.exp(-dist_sq / denom)
            gram[i][j] = val
            gram[j][i] = val
    return gram


def schur_hadamard_product(matrices):
    """Elementwise Schur-Hadamard product of PSD matrices (PSD by Schur product theorem)."""
    if not matrices:
        raise ValueError("matrices must be non-empty")
    n = len(matrices[0])
    out = [[1.0] * n for _ in range(n)]
    for mat in matrices:
        if len(mat) != n:
            raise ValueError("all matrices must have identical dimensions")
        for i in range(n):
            for j in range(n):
                out[i][j] *= mat[i][j]
    return out


def build_schur_hadamard_ast_gram(sources, depth=3, decay=0.85, sigma=3.0, prune=True, alpha_normalize=True):
    """Build PSD Gram matrix K = K_WL (Schur-Hadamard) K_RBF_struct."""
    hists = [
        wl_subtree_histogram(s, depth=depth, decay=decay, prune=prune, alpha_normalize=alpha_normalize)
        for s in sources
    ]
    k_wl = _cosine_kernel_from_histograms(hists)
    vecs = [
        structural_profile_vector(s, prune=prune, alpha_normalize=alpha_normalize)
        for s in sources
    ]
    k_rbf = rbf_gram_matrix(vecs, sigma=sigma)
    k_schur = schur_hadamard_product([k_wl, k_rbf])
    return {
        "K_wl": k_wl,
        "K_struct": k_rbf,
        "K_schur": k_schur,
    }


def jacobi_eigenvalues(matrix, tol=1e-12, max_sweeps=100):
    """Compute eigenvalues of a real symmetric matrix via cyclic Jacobi rotations."""
    n = len(matrix)
    if n == 0:
        return []
    if n == 1:
        return [float(matrix[0][0])]
    a = [list(map(float, row)) for row in matrix]
    for _ in range(max_sweeps):
        max_off = 0.0
        p_idx, q_idx = 0, 1
        for i in range(n):
            for j in range(i + 1, n):
                v = abs(a[i][j])
                if v > max_off:
                    max_off = v
                    p_idx, q_idx = i, j
        if max_off < tol:
            break
        app = a[p_idx][p_idx]
        aqq = a[q_idx][q_idx]
        apq = a[p_idx][q_idx]
        if abs(app - aqq) < 1e-15:
            theta = math.pi / 4.0
        else:
            theta = 0.5 * math.atan2(2.0 * apq, aqq - app)
        c = math.cos(theta)
        s = math.sin(theta)
        for i in range(n):
            if i != p_idx and i != q_idx:
                aip = a[i][p_idx]
                aiq = a[i][q_idx]
                a[i][p_idx] = c * aip - s * aiq
                a[p_idx][i] = a[i][p_idx]
                a[i][q_idx] = s * aip + c * aiq
                a[q_idx][i] = a[i][q_idx]
        new_pp = c * c * app - 2.0 * s * c * apq + s * s * aqq
        new_qq = s * s * app + 2.0 * s * c * apq + c * c * aqq
        a[p_idx][p_idx] = new_pp
        a[q_idx][q_idx] = new_qq
        a[p_idx][q_idx] = 0.0
        a[q_idx][p_idx] = 0.0
    eigs = sorted((a[i][i] for i in range(n)), reverse=True)
    return eigs


def verify_psd(matrix, tol=1e-9):
    """Verify matrix is symmetric and positive semi-definite within tol."""
    n = len(matrix)
    for i in range(n):
        if len(matrix[i]) != n:
            return False, float("-inf")
        for j in range(i + 1, n):
            if abs(matrix[i][j] - matrix[j][i]) > tol:
                return False, float("-inf")
    eigs = jacobi_eigenvalues(matrix)
    min_eig = min(eigs) if eigs else 0.0
    return (min_eig >= -tol), min_eig


def renyi_vendi_scores(gram_matrix, qualities=None):
    """Compute multi-order Renyi-Vendi scores: VS_1, VS_2, VS_inf, and quality-weighted qVS_1."""
    n = len(gram_matrix)
    if n == 0:
        return {"VS_1": 0.0, "VS_2": 0.0, "VS_inf": 0.0, "qVS_1": 0.0, "eigenvalues": []}
    eigs = jacobi_eigenvalues(gram_matrix)
    clamped = [e if e > 1e-12 else 0.0 for e in eigs]
    total = sum(clamped)
    if total <= 0.0:
        return {"VS_1": 1.0, "VS_2": 1.0, "VS_inf": 1.0, "qVS_1": 0.0, "eigenvalues": eigs}
    probs = [e / total for e in clamped if e > 0.0]

    shannon = -sum(p * math.log(p) for p in probs)
    vs_1 = math.exp(shannon)
    vs_2 = 1.0 / sum(p * p for p in probs)
    vs_inf = 1.0 / max(probs)

    if qualities is not None:
        if len(qualities) != n:
            raise ValueError("qualities length must match gram_matrix dimension")
        mean_q = sum(float(q) for q in qualities) / float(n)
        qvs_1 = mean_q * vs_1
    else:
        qvs_1 = vs_1

    return {
        "VS_1": vs_1,
        "VS_2": vs_2,
        "VS_inf": vs_inf,
        "qVS_1": qvs_1,
        "eigenvalues": eigs,
    }


def _submatrix(gram, indices):
    return [[gram[i][j] for j in indices] for i in indices]


def pareto_frontier_2d(points):
    """Return indices of non-dominated points maximizing (quality, diversity)."""
    n = len(points)
    frontier = []
    for i in range(n):
        qi, di = points[i]
        dominated = False
        for j in range(n):
            if i == j:
                continue
            qj, dj = points[j]
            if qj >= qi and dj >= di and (qj > qi or dj > di):
                dominated = True
                break
        if not dominated:
            frontier.append(i)
    return frontier


def creative_dc_pareto_select(candidates, budget, depth=3, decay=0.85, sigma=3.0):
    """CreativeDC Pareto selector balancing quality and marginal Schur-Hadamard diversity.

    candidates: list of dicts with keys 'id', 'source', 'quality'.
    Returns selection summary with Pareto frontier, selected IDs, and before/after Vendi metrics.
    """
    n = len(candidates)
    if n == 0 or budget <= 0:
        return {
            "selected_ids": [],
            "pareto_frontier_ids": [],
            "pool_scores": renyi_vendi_scores([]),
            "selected_scores": renyi_vendi_scores([]),
        }
    budget = min(budget, n)
    sources = [c["source"] for c in candidates]
    qualities = [float(c["quality"]) for c in candidates]
    hashes = [canonical_ast_hash(s) for s in sources]
    grams = build_schur_hadamard_ast_gram(sources, depth=depth, decay=decay, sigma=sigma)
    k_mat = grams["K_schur"]
    pool_scores = renyi_vendi_scores(k_mat, qualities=qualities)

    # Compute pool-level structural novelty for 2D Pareto frontier
    novelties = []
    for i in range(n):
        if n == 1:
            novelties.append(1.0)
        else:
            mean_sim = (sum(k_mat[i][j] for j in range(n) if j != i)) / float(n - 1)
            novelties.append(1.0 - mean_sim)

    points = [(qualities[i], novelties[i]) for i in range(n)]
    frontier_idx = pareto_frontier_2d(points)
    frontier_ids = [candidates[i]["id"] for i in frontier_idx]

    # Iterative CreativeDC selection: pick from active Pareto front maximizing marginal qVS_1
    remaining = list(range(n))
    selected = []
    while len(selected) < budget and remaining:
        if not selected:
            # Seed with highest-quality candidate on the Pareto front (deterministic tie-break)
            active_front = [remaining[k] for k in pareto_frontier_2d([points[i] for i in remaining])]
            best_idx = min(
                active_front,
                key=lambda i: (-qualities[i], -novelties[i], hashes[i], candidates[i]["id"]),
            )
        else:
            # Recompute marginal novelty relative to currently selected set
            rem_points = []
            for i in remaining:
                max_sim = max(k_mat[i][s] for s in selected)
                rem_points.append((qualities[i], 1.0 - max_sim))
            local_front = pareto_frontier_2d(rem_points)
            front_candidates = [remaining[k] for k in local_front]
            best_idx = None
            best_key = None
            for idx in front_candidates:
                trial = selected + [idx]
                sub_k = _submatrix(k_mat, trial)
                sub_q = [qualities[t] for t in trial]
                trial_qvs = renyi_vendi_scores(sub_k, qualities=sub_q)["qVS_1"]
                key = (-round(trial_qvs, 12), -qualities[idx], hashes[idx], candidates[idx]["id"])
                if best_key is None or key < best_key:
                    best_key = key
                    best_idx = idx
        selected.append(best_idx)
        remaining.remove(best_idx)

    sel_k = _submatrix(k_mat, selected)
    sel_q = [qualities[i] for i in selected]
    selected_scores = renyi_vendi_scores(sel_k, qualities=sel_q)
    return {
        "selected_ids": [candidates[i]["id"] for i in selected],
        "selected_indices": selected,
        "pareto_frontier_ids": frontier_ids,
        "novelties": {candidates[i]["id"]: novelties[i] for i in range(n)},
        "pool_scores": pool_scores,
        "selected_scores": selected_scores,
        "K_schur": k_mat,
    }


class _ParamRemapper(ast.NodeTransformer):
    def __init__(self, mapping):
        super().__init__()
        self.mapping = mapping

    def visit_Name(self, node):
        if node.id in self.mapping:
            node.id = self.mapping[node.id]
        return node


def _extract_first_function(tree):
    for stmt in tree.body:
        if isinstance(stmt, ast.FunctionDef):
            return stmt
    raise ValueError("Source must define at least one top-level function")


def iai_ast_splice(incumbent_source, ingredient_source, output_name="synthesized_iai", mode="helper_inline"):
    """Incumbent-as-Ingredient (IaI) deterministic AST splicer.

    Combines an incumbent function with a Pareto-selected ingredient function into a
    syntactically valid, executable, deterministic Python function AST.

    Modes:
      - 'helper_inline': embeds pruned incumbent as inner helper _incumbent_fn and
        splices ingredient's computation as _ingredient_fn with deterministic composition.
      - 'guard_blend': extracts pruned return expressions of both functions (remapped to
        incumbent parameters) and splices a deterministic weighted/guarded expression.
    """
    inc_tree = prune_dead_code(ast.parse(incumbent_source))
    ing_tree = prune_dead_code(ast.parse(ingredient_source))
    inc_fn = _extract_first_function(inc_tree)
    ing_fn = _extract_first_function(ing_tree)

    inc_params = [a.arg for a in inc_fn.args.args]
    ing_params = [a.arg for a in ing_fn.args.args]
    if len(inc_params) != len(ing_params):
        raise ValueError("Incumbent and ingredient functions must have equal arity")

    param_map = {ing_p: inc_p for ing_p, inc_p in zip(ing_params, inc_params)}
    inc_hash = canonical_ast_hash(incumbent_source)
    ing_hash = canonical_ast_hash(ingredient_source)

    if mode == "helper_inline":
        inc_inner = ast.FunctionDef(
            name="_incumbent_fn",
            args=inc_fn.args,
            body=inc_fn.body,
            decorator_list=[],
        )
        ing_remapped_body = [_ParamRemapper(param_map).visit(s) for s in ing_fn.body]
        ing_inner = ast.FunctionDef(
            name="_ingredient_fn",
            args=ast.arguments(
                posonlyargs=[],
                args=[ast.arg(arg=p) for p in inc_params],
                kwonlyargs=[],
                kw_defaults=[],
                defaults=[],
            ),
            body=ing_remapped_body,
            decorator_list=[],
        )
        call_args = [ast.Name(id=p, ctx=ast.Load()) for p in inc_params]
        assign_inc = ast.Assign(
            targets=[ast.Name(id="_inc_val", ctx=ast.Store())],
            value=ast.Call(func=ast.Name(id="_incumbent_fn", ctx=ast.Load()), args=call_args, keywords=[]),
        )
        assign_ing = ast.Assign(
            targets=[ast.Name(id="_ing_val", ctx=ast.Store())],
            value=ast.Call(func=ast.Name(id="_ingredient_fn", ctx=ast.Load()), args=call_args, keywords=[]),
        )
        # Deterministic incumbent-anchored numeric/value composition
        ret_expr = ast.BinOp(
            left=ast.BinOp(
                left=ast.Constant(value=0.75),
                op=ast.Mult(),
                right=ast.Name(id="_inc_val", ctx=ast.Load()),
            ),
            op=ast.Add(),
            right=ast.BinOp(
                left=ast.Constant(value=0.25),
                op=ast.Mult(),
                right=ast.Name(id="_ing_val", ctx=ast.Load()),
            ),
        )
        outer_fn = ast.FunctionDef(
            name=output_name,
            args=ast.arguments(
                posonlyargs=[],
                args=[ast.arg(arg=p) for p in inc_params],
                kwonlyargs=[],
                kw_defaults=[],
                defaults=[],
            ),
            body=[inc_inner, ing_inner, assign_inc, assign_ing, ast.Return(value=ret_expr)],
            decorator_list=[],
        )
        mod = ast.Module(body=[outer_fn], type_ignores=[])
    elif mode == "guard_blend":
        inc_ret = None
        for s in reversed(inc_fn.body):
            if isinstance(s, ast.Return) and s.value is not None:
                inc_ret = s.value
                break
        ing_ret = None
        for s in reversed(ing_fn.body):
            if isinstance(s, ast.Return) and s.value is not None:
                ing_ret = _ParamRemapper(param_map).visit(s.value)
                break
        if inc_ret is None or ing_ret is None:
            raise ValueError("guard_blend mode requires return expressions in both functions")
        assign_a = ast.Assign(
            targets=[ast.Name(id="_inc_val", ctx=ast.Store())],
            value=inc_ret,
        )
        assign_b = ast.Assign(
            targets=[ast.Name(id="_ing_val", ctx=ast.Store())],
            value=ing_ret,
        )
        guard_if = ast.If(
            test=ast.Compare(
                left=ast.Name(id="_inc_val", ctx=ast.Load()),
                ops=[ast.GtE()],
                comparators=[ast.Name(id="_ing_val", ctx=ast.Load())],
            ),
            body=[ast.Return(value=ast.Name(id="_inc_val", ctx=ast.Load()))],
            orelse=[ast.Return(value=ast.BinOp(
                left=ast.BinOp(
                    left=ast.Name(id="_inc_val", ctx=ast.Load()),
                    op=ast.Add(),
                    right=ast.Name(id="_ing_val", ctx=ast.Load()),
                ),
                op=ast.Div(),
                right=ast.Constant(value=2.0),
            ))],
        )
        outer_fn = ast.FunctionDef(
            name=output_name,
            args=ast.arguments(
                posonlyargs=[],
                args=[ast.arg(arg=p) for p in inc_params],
                kwonlyargs=[],
                kw_defaults=[],
                defaults=[],
            ),
            body=[assign_a, assign_b, guard_if],
            decorator_list=[],
        )
        mod = ast.Module(body=[outer_fn], type_ignores=[])
    else:
        raise ValueError("Unsupported IaI splice mode: " + str(mode))

    ast.fix_missing_locations(mod)
    spliced_source = ast.unparse(mod)
    # Verify round-trip parse
    ast.parse(spliced_source)
    spliced_hash = canonical_ast_hash(spliced_source)
    return {
        "mode": mode,
        "output_name": output_name,
        "spliced_source": spliced_source,
        "canonical_hash": spliced_hash,
        "incumbent_hash": inc_hash,
        "ingredient_hash": ing_hash,
        "is_valid_syntax": True,
    }
