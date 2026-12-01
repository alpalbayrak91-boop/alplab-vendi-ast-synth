// SPDX-License-Identifier: MIT
use std::cmp::Ordering;
use std::collections::BinaryHeap;

use rustc_hash::{FxHashMap, FxHashSet};

use super::faster_bottom_up::FasterBottomUpExtractor;
use super::faster_greedy_dag::FasterGreedyDagExtractor;
use super::global_greedy_dag::GlobalGreedyDagExtractor;
use super::*;

const MAX_SEED_CANDIDATES: usize = 32;
const MAX_SOS_BUSES: usize = 12;
const MAX_HITTING_FRONTIER: usize = 128;
const MAX_BNB_STATES: usize = 120_000;
const MAX_GGD_NODES: usize = 12_000;
const MAX_COUPLED_HUBS: usize = 64;

#[derive(Clone)]
struct FlatNode {
    nid: NodeId,
    eclass: usize,
    cost: f64,
    children: Vec<usize>,
}

struct FlatCone {
    class_ids: Vec<ClassId>,
    class_nodes: Vec<Vec<usize>>,
    nodes: Vec<FlatNode>,
    parents_of_class: Vec<Vec<usize>>,
    eval_roots: Vec<usize>,
}

#[derive(Copy, Clone, PartialEq)]
struct MinState {
    cost: f64,
    cid: usize,
}

impl Eq for MinState {}

impl Ord for MinState {
    fn cmp(&self, other: &Self) -> Ordering {
        other
            .cost
            .partial_cmp(&self.cost)
            .unwrap_or(Ordering::Equal)
            .then_with(|| other.cid.cmp(&self.cid))
    }
}

impl PartialOrd for MinState {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl FlatCone {
    fn build(egraph: &EGraph, roots: &[ClassId]) -> Self {
        let mut reachable: FxHashSet<ClassId> = FxHashSet::default();
        let mut stack: Vec<ClassId> = Vec::new();
        let mut raw_roots: Vec<ClassId> = Vec::new();
        for r in roots.iter().chain(egraph.root_eclasses.iter()) {
            if !raw_roots.contains(r) {
                raw_roots.push(r.clone());
            }
            if reachable.insert(r.clone()) {
                stack.push(r.clone());
            }
        }
        while let Some(cid) = stack.pop() {
            if let Some(ec) = egraph.classes().get(&cid) {
                for nid in &ec.nodes {
                    let node = &egraph[nid];
                    for ch in &node.children {
                        let ch_cid = egraph.nid_to_cid(ch);
                        if reachable.insert(ch_cid.clone()) {
                            stack.push(ch_cid.clone());
                        }
                    }
                }
            }
        }

        let mut class_ids: Vec<ClassId> = reachable.into_iter().collect();
        class_ids.sort();
        let mut cid_to_idx: FxHashMap<ClassId, usize> =
            FxHashMap::with_capacity_and_hasher(class_ids.len(), Default::default());
        for (i, cid) in class_ids.iter().enumerate() {
            cid_to_idx.insert(cid.clone(), i);
        }

        let n_classes = class_ids.len();
        let mut class_nodes: Vec<Vec<usize>> = vec![Vec::new(); n_classes];
        let mut nodes: Vec<FlatNode> = Vec::new();
        let mut parents_of_class: Vec<Vec<usize>> = vec![Vec::new(); n_classes];

        for (c_idx, cid) in class_ids.iter().enumerate() {
            if let Some(ec) = egraph.classes().get(cid) {
                for nid in &ec.nodes {
                    let node = &egraph[nid];
                    let mut ch_vec: Vec<usize> = Vec::with_capacity(node.children.len());
                    let mut self_loop = false;
                    for ch in &node.children {
                        let ch_cid = egraph.nid_to_cid(ch);
                        if let Some(&ch_idx) = cid_to_idx.get(ch_cid) {
                            if ch_idx == c_idx {
                                self_loop = true;
                                break;
                            }
                            if !ch_vec.contains(&ch_idx) {
                                ch_vec.push(ch_idx);
                            }
                        }
                    }
                    if self_loop {
                        continue;
                    }
                    let f_idx = nodes.len();
                    for &ch_idx in &ch_vec {
                        parents_of_class[ch_idx].push(f_idx);
                    }
                    nodes.push(FlatNode {
                        nid: nid.clone(),
                        eclass: c_idx,
                        cost: node.cost.into_inner(),
                        children: ch_vec,
                    });
                    class_nodes[c_idx].push(f_idx);
                }
            }
        }

        let eval_roots: Vec<usize> = raw_roots
            .iter()
            .filter_map(|r| cid_to_idx.get(r).copied())
            .collect();

        Self {
            class_ids,
            class_nodes,
            nodes,
            parents_of_class,
            eval_roots,
        }
    }

    fn evaluate_dag(&self, choice: &[usize]) -> Option<(f64, Vec<bool>)> {
        let n = self.class_ids.len();
        let mut state: Vec<u8> = vec![0; n];
        let mut active: Vec<bool> = vec![false; n];
        let mut stack: Vec<(usize, usize)> = Vec::new();

        for &r in &self.eval_roots {
            if state[r] == 2 {
                continue;
            }
            if choice[r] == usize::MAX {
                return None;
            }
            state[r] = 1;
            active[r] = true;
            stack.push((r, 0));

            while let Some((u, idx)) = stack.last_mut() {
                let u_cur = *u;
                let f_nid = choice[u_cur];
                if f_nid == usize::MAX {
                    return None;
                }
                let chs = &self.nodes[f_nid].children;
                if *idx < chs.len() {
                    let v = chs[*idx];
                    *idx += 1;
                    if state[v] == 1 {
                        return None;
                    }
                    if state[v] == 0 {
                        if choice[v] == usize::MAX {
                            return None;
                        }
                        state[v] = 1;
                        active[v] = true;
                        stack.push((v, 0));
                    }
                } else {
                    state[u_cur] = 2;
                    stack.pop();
                }
            }
        }

        let mut total = 0.0;
        for (c, &is_act) in active.iter().enumerate() {
            if is_act {
                total += self.nodes[choice[c]].cost;
            }
        }
        Some((total, active))
    }

    fn collect_subcone(&self, root_c: usize, choice: &[usize], out: &mut Vec<bool>) -> bool {
        let mut stack: Vec<(usize, usize)> = Vec::new();
        let mut state: FxHashMap<usize, u8> = FxHashMap::default();
        if choice[root_c] == usize::MAX {
            return false;
        }
        state.insert(root_c, 1);
        stack.push((root_c, 0));
        while let Some((u, idx)) = stack.last_mut() {
            let u_cur = *u;
            let f_nid = choice[u_cur];
            if f_nid == usize::MAX {
                return false;
            }
            let chs = &self.nodes[f_nid].children;
            if *idx < chs.len() {
                let v = chs[*idx];
                *idx += 1;
                match state.get(&v).copied().unwrap_or(0) {
                    1 => return false,
                    0 => {
                        state.insert(v, 1);
                        stack.push((v, 0));
                    }
                    _ => {}
                }
            } else {
                state.insert(u_cur, 2);
                out[u_cur] = true;
                stack.pop();
            }
        }
        true
    }

    fn from_extraction_result(&self, res: &ExtractionResult) -> Vec<usize> {
        let mut nid_map: FxHashMap<&NodeId, usize> =
            FxHashMap::with_capacity_and_hasher(self.nodes.len(), Default::default());
        for (i, fn_node) in self.nodes.iter().enumerate() {
            nid_map.insert(&fn_node.nid, i);
        }
        let mut choice = vec![usize::MAX; self.class_ids.len()];
        for (c_idx, cid) in self.class_ids.iter().enumerate() {
            if let Some(nid) = res.choices.get(cid) {
                if let Some(&f_idx) = nid_map.get(nid) {
                    choice[c_idx] = f_idx;
                }
            }
        }
        choice
    }

    fn to_extraction_result(&self, choice: &[usize]) -> ExtractionResult {
        let mut res = ExtractionResult::default();
        for (c_idx, &f_idx) in choice.iter().enumerate() {
            if f_idx != usize::MAX {
                res.choose(self.class_ids[c_idx].clone(), self.nodes[f_idx].nid.clone());
            }
        }
        res
    }

    fn seeded_dijkstra_extract(&self, zero_seeds: &FxHashSet<usize>) -> (Vec<usize>, Vec<f64>) {
        let n = self.class_ids.len();
        let mut dist = vec![f64::INFINITY; n];
        let mut choice = vec![usize::MAX; n];
        let mut rem_deps: Vec<usize> = self.nodes.iter().map(|nd| nd.children.len()).collect();
        let mut heap = BinaryHeap::new();

        for (f_idx, nd) in self.nodes.iter().enumerate() {
            if nd.children.is_empty() {
                let eff_cost = if zero_seeds.contains(&nd.eclass) {
                    0.0
                } else {
                    nd.cost.max(0.0)
                };
                if eff_cost < dist[nd.eclass] {
                    dist[nd.eclass] = eff_cost;
                    choice[nd.eclass] = f_idx;
                    heap.push(MinState {
                        cost: eff_cost,
                        cid: nd.eclass,
                    });
                }
            }
        }

        let mut settled = vec![false; n];
        while let Some(MinState { cost, cid }) = heap.pop() {
            if settled[cid] || cost > dist[cid] {
                continue;
            }
            settled[cid] = true;
            for &p_fidx in &self.parents_of_class[cid] {
                if rem_deps[p_fidx] > 0 {
                    rem_deps[p_fidx] -= 1;
                    if rem_deps[p_fidx] == 0 {
                        let p_nd = &self.nodes[p_fidx];
                        let p_cid = p_nd.eclass;
                        if settled[p_cid] {
                            continue;
                        }
                        let eff_cost = if zero_seeds.contains(&p_cid) {
                            0.0
                        } else {
                            let ch_sum: f64 = p_nd.children.iter().map(|&c| dist[c]).sum();
                            p_nd.cost.max(0.0) + ch_sum
                        };
                        if eff_cost < dist[p_cid] {
                            dist[p_cid] = eff_cost;
                            choice[p_cid] = p_fidx;
                            heap.push(MinState {
                                cost: eff_cost,
                                cid: p_cid,
                            });
                        }
                    }
                }
            }
        }
        (choice, dist)
    }

    fn try_zero_cost_spine_hitting_set(
        &self,
        base_choice: &[usize],
        best_cost: f64,
    ) -> Option<(Vec<usize>, f64)> {
        let mut leaf_node_of_class: FxHashMap<usize, (usize, f64)> = FxHashMap::default();
        for c in 0..self.class_ids.len() {
            let mut best_leaf: Option<(usize, f64)> = None;
            for &f_idx in &self.class_nodes[c] {
                let nd = &self.nodes[f_idx];
                if nd.children.is_empty() && nd.cost >= 0.0 {
                    if best_leaf.map_or(true, |(_, bc)| nd.cost < bc) {
                        best_leaf = Some((f_idx, nd.cost));
                    }
                }
            }
            if let Some(bl) = best_leaf {
                leaf_node_of_class.insert(c, bl);
            }
        }

        let mut spine_choices: Vec<(usize, usize)> = Vec::new();
        let mut frontier: Vec<usize> = Vec::new();
        let mut visited_spine: FxHashSet<usize> = FxHashSet::default();
        let mut queue: Vec<usize> = self.eval_roots.clone();

        while let Some(c) = queue.pop() {
            if !visited_spine.insert(c) {
                continue;
            }
            let c_nodes = &self.class_nodes[c];
            let is_pure_spine = c_nodes.len() == 1
                && self.nodes[c_nodes[0]].cost == 0.0
                && !self.nodes[c_nodes[0]].children.is_empty()
                && self.nodes[c_nodes[0]]
                    .children
                    .iter()
                    .all(|&ch| match leaf_node_of_class.get(&ch) {
                        Some(&(_, lc)) => lc == 0.0,
                        None => true,
                    });
            if is_pure_spine {
                spine_choices.push((c, c_nodes[0]));
                for &ch in &self.nodes[c_nodes[0]].children {
                    if !visited_spine.contains(&ch) {
                        queue.push(ch);
                    }
                }
            } else {
                frontier.push(c);
            }
        }

        let m = frontier.len();
        if !(2..=MAX_HITTING_FRONTIER).contains(&m) {
            return None;
        }

        let mut hub_cov: FxHashMap<usize, (u128, f64, usize)> = FxHashMap::default();
        let mut bridge_map: FxHashMap<(usize, usize), usize> = FxHashMap::default();

        for (req_i, &f_cid) in frontier.iter().enumerate() {
            let bit = 1u128 << req_i;
            let mut req_covered = false;
            if let Some(&(leaf_fidx, lcost)) = leaf_node_of_class.get(&f_cid) {
                if lcost == 0.0 {
                    bridge_map.insert((req_i, f_cid), leaf_fidx);
                    let entry = hub_cov.entry(f_cid).or_insert((0u128, 0.0, leaf_fidx));
                    entry.0 |= bit;
                    req_covered = true;
                }
            }
            for &f_idx in &self.class_nodes[f_cid] {
                let nd = &self.nodes[f_idx];
                if nd.cost == 0.0 && nd.children.len() == 1 {
                    let h_cid = nd.children[0];
                    if !visited_spine.contains(&h_cid)
                        || !frontier.contains(&h_cid)
                        || h_cid != f_cid
                    {
                        if let Some(&(leaf_fidx, h_cost)) = leaf_node_of_class.get(&h_cid) {
                            let entry = hub_cov.entry(h_cid).or_insert((0u128, h_cost, leaf_fidx));
                            entry.0 |= bit;
                            bridge_map.entry((req_i, h_cid)).or_insert(f_idx);
                            req_covered = true;
                        }
                    }
                }
            }
            if !req_covered {
                return None;
            }
        }

        let full_mask: u128 = if m == 128 {
            u128::MAX
        } else {
            (1u128 << m) - 1
        };

        let mut cols: Vec<(usize, u128, f64, usize)> = hub_cov
            .into_iter()
            .filter(|(_, (mask, _, _))| *mask != 0)
            .map(|(h_cid, (mask, cost, lf))| (h_cid, mask, cost, lf))
            .collect();

        let mut union_all = 0u128;
        for &(_, mask, _, _) in &cols {
            union_all |= mask;
        }
        if (union_all & full_mask) != full_mask {
            return None;
        }

        cols.sort_by(|a, b| {
            a.2.partial_cmp(&b.2)
                .unwrap_or(Ordering::Equal)
                .then_with(|| b.1.count_ones().cmp(&a.1.count_ones()))
        });
        let mut undom: Vec<(usize, u128, f64, usize)> = Vec::new();
        for col in cols {
            let dominated = undom
                .iter()
                .any(|u| u.2 <= col.2 + 1e-12 && (col.1 & !u.1) == 0);
            if !dominated {
                undom.push(col);
            }
        }

        // Chvatal weighted greedy cover + backward redundancy pruning on undom
        let mut unc = full_mask;
        let mut g_indices: Vec<usize> = Vec::new();
        let mut g_c = 0.0;
        while unc != 0 {
            let mut bj = 0;
            let mut br = f64::INFINITY;
            let mut bg = 0u32;
            for (j, &(_, mask, cost, _)) in undom.iter().enumerate() {
                let g = (mask & unc).count_ones();
                if g == 0 {
                    continue;
                }
                let r = cost / (g as f64);
                if r < br - 1e-12 || ((r - br).abs() <= 1e-12 && g > bg) {
                    br = r;
                    bg = g;
                    bj = j;
                }
            }
            unc &= !undom[bj].1;
            g_c += undom[bj].2;
            g_indices.push(bj);
        }
        let mut k_idx = 0;
        while k_idx < g_indices.len() {
            let mut om = 0u128;
            for (p, &j) in g_indices.iter().enumerate() {
                if p != k_idx {
                    om |= undom[j].1;
                }
            }
            if (om & full_mask) == full_mask {
                g_c -= undom[g_indices[k_idx]].2;
                g_indices.remove(k_idx);
            } else {
                k_idx += 1;
            }
        }

        let mut best_sol_cost = best_cost;
        let mut best_sol_hubs: Option<Vec<(usize, u128, f64, usize)>> = None;
        if g_c + 1e-9 < best_sol_cost {
            best_sol_cost = g_c;
            best_sol_hubs = Some(g_indices.iter().map(|&j| undom[j]).collect());
        }

        let mut req_cols: Vec<Vec<usize>> = vec![Vec::new(); m];
        for (j, &(_, mask, _, _)) in undom.iter().enumerate() {
            let mut mm = mask;
            while mm != 0 {
                let r = mm.trailing_zeros() as usize;
                if r < m {
                    req_cols[r].push(j);
                }
                mm &= mm - 1;
            }
        }

        let min_pos_cost = undom
            .iter()
            .filter(|c| c.2 > 0.0)
            .map(|c| c.2)
            .fold(f64::INFINITY, f64::min);
        let max_pop = undom.iter().map(|c| c.1.count_ones()).max().unwrap_or(1) as f64;

        struct BnbCtx<'a> {
            undom: &'a [(usize, u128, f64, usize)],
            req_cols: &'a [Vec<usize>],
            m: usize,
            min_pos_cost: f64,
            max_pop: f64,
            states: usize,
            best_cost: f64,
            best_pick: Option<Vec<usize>>,
            cur_pick: Vec<usize>,
            excluded: Vec<bool>,
        }

        fn dfs_bnb(ctx: &mut BnbCtx<'_>, mut uncovered: u128, mut cur_cost: f64) {
            // Unit propagation for requirements covered by a single undominated column
            let pushed_start = ctx.cur_pick.len();
            loop {
                let mut forced_col: Option<usize> = None;
                let mut mm = uncovered;
                while mm != 0 {
                    let r = mm.trailing_zeros() as usize;
                    if r < ctx.m {
                        let mut cnt = 0usize;
                        let mut last_j = 0usize;
                        for &j in &ctx.req_cols[r] {
                            if !ctx.excluded[j] { cnt += 1; last_j = j; if cnt > 1 { break; } }
                        }
                        if cnt == 0 { ctx.cur_pick.truncate(pushed_start); return; }
                        if cnt == 1 { forced_col = Some(last_j); break; }
                    }
                    mm &= mm - 1;
                }
                if let Some(fj) = forced_col {
                    cur_cost += ctx.undom[fj].2;
                    if cur_cost >= ctx.best_cost - 1e-9 {
                        ctx.cur_pick.truncate(pushed_start);
                        return;
                    }
                    uncovered &= !ctx.undom[fj].1;
                    ctx.cur_pick.push(fj);
                } else {
                    break;
                }
            }

            if uncovered == 0 {
                if cur_cost + 1e-9 < ctx.best_cost {
                    ctx.best_cost = cur_cost;
                    ctx.best_pick = Some(ctx.cur_pick.clone());
                }
                ctx.cur_pick.truncate(pushed_start);
                return;
            }
            if ctx.states >= MAX_BNB_STATES {
                ctx.cur_pick.truncate(pushed_start);
                return;
            }
            ctx.states += 1;

            if ctx.min_pos_cost.is_finite() && ctx.min_pos_cost > 0.0 {
                let rem_bits = uncovered.count_ones() as f64;
                let min_sets_needed = (rem_bits / ctx.max_pop).ceil();
                if cur_cost + min_sets_needed * ctx.min_pos_cost >= ctx.best_cost - 1e-9 {
                    ctx.cur_pick.truncate(pushed_start);
                    return;
                }
            }

            let mut pivot_r = 0usize;
            let mut best_deg = usize::MAX;
            let mut mm = uncovered;
            while mm != 0 {
                let r = mm.trailing_zeros() as usize;
                if r < ctx.m {
                    let deg = ctx.req_cols[r].iter().filter(|&&j| !ctx.excluded[j]).count();
                    if deg < best_deg {
                        best_deg = deg;
                        pivot_r = r;
                        if deg <= 2 {
                            break;
                        }
                    }
                }
                mm &= mm - 1;
            }
            if best_deg == 0 {
                ctx.cur_pick.truncate(pushed_start);
                return;
            }

            let mut cands: Vec<(usize, u32, f64)> = ctx.req_cols[pivot_r]
                .iter()
                .filter(|&&j| !ctx.excluded[j])
                .map(|&j| {
                    let (_, mask, cost, _) = ctx.undom[j];
                    (j, (mask & uncovered).count_ones(), cost)
                })
                .filter(|&(_, _, cost)| cur_cost + cost < ctx.best_cost - 1e-9)
                .collect();
            cands.sort_by(|a, b| {
                (a.2 / (a.1 as f64))
                    .partial_cmp(&(b.2 / (b.1 as f64)))
                    .unwrap_or(Ordering::Equal)
                    .then_with(|| b.1.cmp(&a.1))
            });

            let mut newly_excl: Vec<usize> = Vec::with_capacity(cands.len());
            for (j, _, cost) in cands {
                if cur_cost + cost < ctx.best_cost - 1e-9 {
                    ctx.cur_pick.push(j);
                    dfs_bnb(ctx, uncovered & !ctx.undom[j].1, cur_cost + cost);
                    ctx.cur_pick.pop();
                }
                ctx.excluded[j] = true;
                newly_excl.push(j);
                if ctx.states >= MAX_BNB_STATES {
                    break;
                }
            }
            for j in newly_excl { ctx.excluded[j] = false; }
            ctx.cur_pick.truncate(pushed_start);
        }

        let mut ctx = BnbCtx {
            undom: &undom,
            req_cols: &req_cols,
            m,
            min_pos_cost,
            max_pop,
            states: 0,
            best_cost: best_sol_cost,
            best_pick: None,
            cur_pick: Vec::new(),
            excluded: vec![false; undom.len()],
        };
        dfs_bnb(&mut ctx, full_mask, 0.0);

        if let Some(picks) = ctx.best_pick {
            best_sol_hubs = Some(picks.into_iter().map(|j| undom[j]).collect());
        }

        let chosen_hubs = best_sol_hubs?;
        let mut new_choice = base_choice.to_vec();
        for &(sc, sf) in &spine_choices {
            new_choice[sc] = sf;
        }
        for &(h_cid, _, _, leaf_fidx) in &chosen_hubs {
            new_choice[h_cid] = leaf_fidx;
        }
        for (req_i, &f_cid) in frontier.iter().enumerate() {
            let bit = 1u128 << req_i;
            for &(h_cid, mask, _, _) in &chosen_hubs {
                if (mask & bit) != 0 {
                    if let Some(&bridge_fidx) = bridge_map.get(&(req_i, h_cid)) {
                        new_choice[f_cid] = bridge_fidx;
                        break;
                    }
                }
            }
        }

        let (verified_cost, _) = self.evaluate_dag(&new_choice)?;
        if verified_cost + 1e-9 < best_cost {
            Some((new_choice, verified_cost))
        } else {
            None
        }
    }

    fn postpass_coupled_and_sos_evict(
        &self,
        start_choice: Vec<usize>,
        start_cost: f64,
    ) -> (Vec<usize>, f64) {
        let mut best_choice = start_choice;
        let mut best_cost = start_cost;
        let n = self.class_ids.len();

        for _round in 0..6 {
            let mut improved = false;

            // Pass 1: Zero-marginal-cost consumer re-pointing onto already-active DAG classes
            if let Some((_, active)) = self.evaluate_dag(&best_choice) {
                for c in 0..n {
                    if !active[c] {
                        continue;
                    }
                    let cur_f = best_choice[c];
                    let cur_nd_cost = self.nodes[cur_f].cost;
                    for &alt_f in &self.class_nodes[c] {
                        if alt_f == cur_f {
                            continue;
                        }
                        let alt_nd = &self.nodes[alt_f];
                        if alt_nd.cost + 1e-9 < cur_nd_cost
                            && alt_nd.children.iter().all(|&ch| active[ch])
                        {
                            best_choice[c] = alt_f;
                            if let Some((nc, _)) = self.evaluate_dag(&best_choice) {
                                if nc + 1e-9 < best_cost {
                                    best_cost = nc;
                                    improved = true;
                                    break;
                                }
                            }
                            best_choice[c] = cur_f;
                        }
                    }
                }
            }

            // Pass 1.5: Coupled non-leaf/leaf shared-hub cone activation
            if let Some((_, active)) = self.evaluate_dag(&best_choice) {
                let mut cand_hubs: Vec<(usize, usize)> = (0..n)
                    .filter(|&h| !active[h] && best_choice[h] != usize::MAX)
                    .map(|h| {
                        let act_parents = self.parents_of_class[h]
                            .iter()
                            .filter(|&&pf| active[self.nodes[pf].eclass])
                            .count();
                        (h, act_parents)
                    })
                    .filter(|&(_, ap)| ap >= 2)
                    .collect();
                cand_hubs.sort_by(|a, b| b.1.cmp(&a.1));
                cand_hubs.truncate(MAX_COUPLED_HUBS);

                for (h, _) in cand_hubs {
                    let mut allowed = active.clone();
                    if !self.collect_subcone(h, &best_choice, &mut allowed) {
                        continue;
                    }
                    let mut trial = best_choice.clone();
                    let mut changed = false;
                    for &pf in &self.parents_of_class[h] {
                        let u = self.nodes[pf].eclass;
                        if !active[u] {
                            continue;
                        }
                        let p_nd = &self.nodes[pf];
                        if p_nd.children.iter().all(|&ch| allowed[ch]) {
                            let cur_f = trial[u];
                            if p_nd.cost <= self.nodes[cur_f].cost + 1e-9 || cur_f != pf {
                                trial[u] = pf;
                                changed = true;
                            }
                        }
                    }
                    if changed {
                        if let Some((nc, _)) = self.evaluate_dag(&trial) {
                            if nc + 1e-9 < best_cost {
                                best_cost = nc;
                                best_choice = trial;
                                improved = true;
                                break;
                            }
                        }
                    }
                }
            }

            // Pass 2: SOS k-bus eviction on active positive-cost leaf hubs
            if let Some((_, active)) = self.evaluate_dag(&best_choice) {
                let mut ref_consumers: Vec<Vec<usize>> = vec![Vec::new(); n];
                for u in 0..n {
                    if active[u] {
                        for &ch in &self.nodes[best_choice[u]].children {
                            ref_consumers[ch].push(u);
                        }
                    }
                }

                let root_set: FxHashSet<usize> = self.eval_roots.iter().copied().collect();
                let mut act_buses: Vec<usize> = (0..n)
                    .filter(|&c| {
                        active[c]
                            && !root_set.contains(&c)
                            && self.nodes[best_choice[c]].cost > 0.0
                            && self.nodes[best_choice[c]].children.is_empty()
                            && !ref_consumers[c].is_empty()
                    })
                    .collect();
                act_buses.sort_by(|&a, &b| {
                    let ra = (ref_consumers[a].len() as f64) / self.nodes[best_choice[a]].cost;
                    let rb = (ref_consumers[b].len() as f64) / self.nodes[best_choice[b]].cost;
                    ra.partial_cmp(&rb).unwrap_or(Ordering::Equal)
                });
                act_buses.truncate(MAX_SOS_BUSES);

                if act_buses.len() >= 2 {
                    let k_eff = act_buses.len();
                    let mut bus_pos: FxHashMap<usize, usize> = FxHashMap::default();
                    for (i, &b) in act_buses.iter().enumerate() {
                        bus_pos.insert(b, i);
                    }

                    let mut affected_consumers: Vec<usize> = Vec::new();
                    let mut consumer_idx: FxHashMap<usize, usize> = FxHashMap::default();
                    for &b in &act_buses {
                        for &u in &ref_consumers[b] {
                            if !consumer_idx.contains_key(&u) && affected_consumers.len() < 64 {
                                consumer_idx.insert(u, affected_consumers.len());
                                affected_consumers.push(u);
                            }
                        }
                    }

                    if !affected_consumers.is_empty() {
                        let states = 1usize << k_eff;
                        let mut elem_by_bus_bit: Vec<u64> = vec![0u64; k_eff];
                        let mut valid_single = true;
                        for (ui, &u) in affected_consumers.iter().enumerate() {
                            let mut b_count = 0usize;
                            let mut b_last = 0usize;
                            for &ch in &self.nodes[best_choice[u]].children {
                                if let Some(&bp) = bus_pos.get(&ch) {
                                    b_count += 1;
                                    b_last = bp;
                                }
                            }
                            if b_count == 1 {
                                elem_by_bus_bit[b_last] |= 1u64 << ui;
                            } else if b_count > 1 {
                                valid_single = false;
                            }
                        }

                        if valid_single {
                            let mut orphan_mask: Vec<u64> = vec![0u64; states];
                            let mut evict_cost: Vec<f64> = vec![0.0; states];
                            for mask in 1..states {
                                let lsb = mask.trailing_zeros() as usize;
                                let prev = mask & (mask - 1);
                                orphan_mask[mask] = orphan_mask[prev] | elem_by_bus_bit[lsb];
                                evict_cost[mask] =
                                    evict_cost[prev] + self.nodes[best_choice[act_buses[lsb]]].cost;
                            }

                            'swap_search: for h in 0..n {
                                if best_choice[h] == usize::MAX {
                                    continue;
                                }
                                let h_nd = &self.nodes[best_choice[h]];
                                if !h_nd.children.is_empty() {
                                    continue;
                                }
                                let h_add_cost = if active[h] { 0.0 } else { h_nd.cost };
                                let mut cov_u: u64 = 0;
                                let mut bridge_for_u: Vec<(usize, usize)> = Vec::new();
                                for (ui, &u) in affected_consumers.iter().enumerate() {
                                    for &alt_f in &self.class_nodes[u] {
                                        let alt_nd = &self.nodes[alt_f];
                                        if alt_nd.cost
                                            <= self.nodes[best_choice[u]].cost + 1e-12
                                            && alt_nd.children.len() == 1
                                            && alt_nd.children[0] == h
                                        {
                                            cov_u |= 1u64 << ui;
                                            bridge_for_u.push((ui, alt_f));
                                            break;
                                        }
                                    }
                                }
                                if cov_u == 0 {
                                    continue;
                                }
                                for mask in 1..states {
                                    if let Some(&hp) = bus_pos.get(&h) {
                                        if (mask & (1 << hp)) != 0 {
                                            continue;
                                        }
                                    }
                                    let req = orphan_mask[mask];
                                    if req != 0
                                        && (req & !cov_u) == 0
                                        && h_add_cost + 1e-9 < evict_cost[mask]
                                    {
                                        let mut cand = best_choice.clone();
                                        for &(ui, alt_f) in &bridge_for_u {
                                            if (req & (1u64 << ui)) != 0 {
                                                cand[affected_consumers[ui]] = alt_f;
                                            }
                                        }
                                        if let Some((nc, _)) = self.evaluate_dag(&cand) {
                                            if nc + 1e-9 < best_cost {
                                                best_cost = nc;
                                                best_choice = cand;
                                                improved = true;
                                                break 'swap_search;
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }

            if !improved {
                break;
            }
        }

        (best_choice, best_cost)
    }
}

pub struct RootConeK4SharedBusDagExtractor;

impl Extractor for RootConeK4SharedBusDagExtractor {
    fn extract(&self, egraph: &EGraph, roots: &[ClassId]) -> ExtractionResult {
        let cone = FlatCone::build(egraph, roots);
        if cone.eval_roots.is_empty() {
            return FasterBottomUpExtractor.extract(egraph, roots);
        }

        let fbu_res = FasterBottomUpExtractor.extract(egraph, roots);
        let mut best_choice = cone.from_extraction_result(&fbu_res);
        let mut best_cost = cone
            .evaluate_dag(&best_choice)
            .map(|(c, _)| c)
            .unwrap_or(f64::INFINITY);

        let fgd_res = FasterGreedyDagExtractor.extract(egraph, roots);
        let fgd_choice = cone.from_extraction_result(&fgd_res);
        if let Some((fgd_cost, _)) = cone.evaluate_dag(&fgd_choice) {
            if fgd_cost + 1e-9 < best_cost {
                best_cost = fgd_cost;
                best_choice = fgd_choice;
            }
        }

        if cone.nodes.len() <= MAX_GGD_NODES {
            let ggd_res = GlobalGreedyDagExtractor.extract(egraph, roots);
            let ggd_choice = cone.from_extraction_result(&ggd_res);
            if let Some((ggd_cost, _)) = cone.evaluate_dag(&ggd_choice) {
                if ggd_cost + 1e-9 < best_cost {
                    best_cost = ggd_cost;
                    best_choice = ggd_choice;
                }
            }
        }

        let empty_seeds: FxHashSet<usize> = FxHashSet::default();
        let (_, base_dist) = cone.seeded_dijkstra_extract(&empty_seeds);
        let n_classes = cone.class_ids.len();
        let mut hub_candidates: Vec<(usize, f64)> = Vec::new();
        for h in 0..n_classes {
            if !base_dist[h].is_finite() || base_dist[h] <= 0.0 {
                continue;
            }
            let mut parent_classes: FxHashSet<usize> = FxHashSet::default();
            let mut gross_saving = 0.0;
            for &p_fidx in &cone.parents_of_class[h] {
                let p_nd = &cone.nodes[p_fidx];
                let p_cid = p_nd.eclass;
                if parent_classes.insert(p_cid) && base_dist[p_cid].is_finite() {
                    let alt_without_h: f64 = p_nd.cost
                        + p_nd
                            .children
                            .iter()
                            .filter(|&&ch| ch != h)
                            .map(|&ch| base_dist[ch])
                            .sum::<f64>();
                    if alt_without_h < base_dist[p_cid] {
                        gross_saving += base_dist[p_cid] - alt_without_h;
                    }
                }
            }
            if parent_classes.len() >= 2 && gross_saving > base_dist[h] * 0.4 {
                let score = gross_saving / base_dist[h];
                hub_candidates.push((h, score));
            }
        }
        hub_candidates.sort_by(|a, b| b.1.partial_cmp(&a.1).unwrap_or(Ordering::Equal));
        hub_candidates.truncate(MAX_SEED_CANDIDATES);

        let mut acc_seeds: FxHashSet<usize> = FxHashSet::default();
        for &(h, _) in &hub_candidates {
            let mut single = FxHashSet::default();
            single.insert(h);
            let (s_choice, _) = cone.seeded_dijkstra_extract(&single);
            if let Some((s_cost, _)) = cone.evaluate_dag(&s_choice) {
                if s_cost + 1e-9 < best_cost {
                    best_cost = s_cost;
                    best_choice = s_choice;
                    acc_seeds.insert(h);
                }
            }

            let mut trial_acc = acc_seeds.clone();
            trial_acc.insert(h);
            if trial_acc.len() >= 2 {
                let (m_choice, _) = cone.seeded_dijkstra_extract(&trial_acc);
                if let Some((m_cost, _)) = cone.evaluate_dag(&m_choice) {
                    if m_cost + 1e-9 < best_cost {
                        best_cost = m_cost;
                        best_choice = m_choice;
                        acc_seeds = trial_acc;
                    }
                }
            }
        }

        if let Some((hs_choice, hs_cost)) =
            cone.try_zero_cost_spine_hitting_set(&best_choice, best_cost)
        {
            best_choice = hs_choice;
            best_cost = hs_cost;
        }

        let (final_choice, _) = cone.postpass_coupled_and_sos_evict(best_choice, best_cost);

        let out = cone.to_extraction_result(&final_choice);
        let mut check_roots: Vec<ClassId> = roots.to_vec();
        for r in &egraph.root_eclasses {
            if !check_roots.contains(r) {
                check_roots.push(r.clone());
            }
        }
        if check_roots.iter().all(|r| out.choices.contains_key(r))
            && out.find_cycles(egraph, &check_roots).is_empty()
        { 
            out
        } else {
            fbu_res
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_g_trap_k4_cold_start_broken() {
        let mut egraph = EGraph::default();
        egraph.add_node(
            "b_hub",
            Node {
                op: "shared_bus_k4".to_string(),
                children: vec![],
                eclass: "B_hub".into(),
                cost: Cost::new(7.0).unwrap(),
            },
        );
        for i in 1..=4 {
            let rc = format!("R_{}", i);
            egraph.add_node(
                format!("ind_{}", i),
                Node {
                    op: format!("local_cone_{}", i),
                    children: vec![],
                    eclass: rc.clone().into(),
                    cost: Cost::new(3.0).unwrap(),
                },
            );
            egraph.add_node(
                format!("use_{}", i),
                Node {
                    op: format!("bus_tap_{}", i),
                    children: vec!["b_hub".into()],
                    eclass: rc.clone().into(),
                    cost: Cost::new(1.0).unwrap(),
                },
            );
            egraph.root_eclasses.push(rc.into());
        }

        let fgd = FasterGreedyDagExtractor.extract(&egraph, &egraph.root_eclasses);
        fgd.check(&egraph);
        assert!(
            (fgd.dag_cost(&egraph, &egraph.root_eclasses).into_inner() - 12.0).abs()
                < EPSILON_ALLOWANCE
        );

        let k4 = RootConeK4SharedBusDagExtractor.extract(&egraph, &egraph.root_eclasses);
        k4.check(&egraph);
        assert!(
            (k4.dag_cost(&egraph, &egraph.root_eclasses).into_inner() - 11.0).abs()
                < EPSILON_ALLOWANCE
        );
    }

    #[test]
    fn test_set_covering_3for2_hitting_swap() {
        let mut egraph = EGraph::default();
        for sid in ["G0", "G1", "G2", "O0", "O1"] {
            egraph.add_node(
                format!("{}.0", sid),
                Node {
                    op: sid.to_string(),
                    children: vec![],
                    eclass: sid.into(),
                    cost: Cost::new(1.0).unwrap(),
                },
            );
        }
        let mut root_children = Vec::new();
        let cover_map: Vec<Vec<&str>> = vec![
            vec!["G0", "O0"],
            vec!["G0", "O1"],
            vec!["G1", "O0"],
            vec!["G1", "O1"],
            vec!["G2", "O0"],
            vec!["G2", "O1"],
        ];
        for (ei, sets) in cover_map.iter().enumerate() {
            let ec = format!("E{}", ei);
            let mut first_nid = String::new();
            for (si, s) in sets.iter().enumerate() {
                let nid = format!("E{}.{}", ei, si);
                if si == 0 {
                    first_nid = nid.clone();
                }
                egraph.add_node(
                    nid,
                    Node {
                        op: "cov".to_string(),
                        children: vec![format!("{}.0", s).into()],
                        eclass: ec.clone().into(),
                        cost: Cost::new(0.0).unwrap(),
                    },
                );
            }
            root_children.push(first_nid.into());
        }
        egraph.add_node(
            "R.0",
            Node {
                op: "root".to_string(),
                children: root_children,
                eclass: "R".into(),
                cost: Cost::new(0.0).unwrap(),
            },
        );
        egraph.root_eclasses.push("R".into());

        let k4 = RootConeK4SharedBusDagExtractor.extract(&egraph, &egraph.root_eclasses);
        k4.check(&egraph);
        assert!(
            (k4.dag_cost(&egraph, &egraph.root_eclasses).into_inner() - 2.0).abs()
                < EPSILON_ALLOWANCE
        );
    }
}
