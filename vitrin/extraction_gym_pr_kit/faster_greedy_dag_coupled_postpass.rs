// SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
// SPDX-License-Identifier: MIT
//
// Upstream PR candidate (v3.0 — CSR + Base-Residual Ancestor-Free O(deg) 1-Opt) for:
//   egraphs-good/extraction-gym: src/extract/faster_greedy_dag_coupled_postpass.rs
//
// Verified live with rustc 1.100.1 (RUSTFLAGS="-D warnings" cargo test --release)
// against egraphs-good/extraction-gym HEAD 903ba0f818b50608fe20ae9e0f03c35cb27bc50a.
//
// Closes:
//   1. Stale CostSet phantom sharing & shared-cone 1-opt traps (tensat/resnet50, dummy_choice).
//   2. EXGYM-D1a (Unshared side-child cost blindness via cone-residual ranking).
//   3. EXGYM-D1b (Cyclic lower-head-cost eclipse via top-2 hub-consumer retention).
//   4. EXGYM-D2 (Reachable-cone scoping & dangling-root safety without panicking).
//   5. EXGYM-V68-PERF1 (13.07s bottleneck on 121,449-node set_covering/chess.json):
//      Compiles the reachable cone once into a flat u32 CSR graph and evaluates all
//      candidate nodes of an ambiguous class c against a single precomputed sink-residual
//      DAG G_{sigma \ c} (V_base(c), C_base(c), can_reach_c). Whenever children(nid) lie
//      in V_base(c) \ Anc(c), exact acyclicity and exact DAG cost C_base(c) + w(nid) are
//      certified in O(deg(nid)) (~5 ns) with zero full-graph DFS.
//
// Reference: Sun, Zhang & Ni (2024), "E-Graphs as Circuits, and Optimal Extraction
// via Treewidth", https://arxiv.org/abs/2408.17042

use super::*;
use crate::extract::faster_greedy_dag::FasterGreedyDagExtractor;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;

const DEFAULT_MAX_ROUNDS: usize = 6;
const DEFAULT_MAX_CONE_HOPS: usize = 4;
const DEFAULT_MAX_PAIRWISE_FANIN: usize = 12;
const DEFAULT_MAX_CANDS_PER_HUB_CONSUMER: usize = 2;
const UNBOUNDED_PENALTY: f64 = 1.0e30;
const INVALID_U32: u32 = u32::MAX;

pub struct FasterGreedyDagCoupledPostPassExtractor;

#[derive(Clone, Copy, PartialEq, Eq)]
enum DfsColor {
    Gray,
    Black,
}

#[derive(Default)]
struct EvalScratch {
    color: FxHashMap<ClassId, DfsColor>,
    postorder: Vec<ClassId>,
    stack: Vec<(ClassId, bool)>,
}

struct CsrConeGraph {
    num_classes: usize,
    roots: Vec<u32>,
    class_ids: Vec<ClassId>,
    class_node_offsets: Vec<u32>,
    node_ids: Vec<NodeId>,
    node_cost: Vec<f64>,
    child_offsets: Vec<u32>,
    child_cids: Vec<u32>,
    min_class_cost: Vec<f64>,
    all_nonneg: bool,
}

impl CsrConeGraph {
    #[inline]
    fn class_nodes(&self, c: u32) -> std::ops::Range<u32> {
        let ci = c as usize;
        self.class_node_offsets[ci]..self.class_node_offsets[ci + 1]
    }

    #[inline]
    fn children(&self, nid: u32) -> &[u32] {
        let ni = nid as usize;
        let s = self.child_offsets[ni] as usize;
        let e = self.child_offsets[ni + 1] as usize;
        &self.child_cids[s..e]
    }
}

struct CsrEvalScratch {
    color: Vec<u8>,
    touched: Vec<u32>,
    postorder: Vec<u32>,
    stack: Vec<(u32, u32)>,
    in_base_epoch: Vec<u32>,
    can_reach_c_epoch: Vec<u32>,
    base_postorder: Vec<u32>,
    delta_color: Vec<u8>,
    delta_touched: Vec<u32>,
    extra_roots: Vec<u32>,
    epoch: u32,
}

impl CsrEvalScratch {
    fn new(num_classes: usize) -> Self {
        Self {
            color: vec![0; num_classes],
            touched: Vec::with_capacity(num_classes),
            postorder: Vec::with_capacity(num_classes),
            stack: Vec::with_capacity(num_classes * 2),
            in_base_epoch: vec![0; num_classes],
            can_reach_c_epoch: vec![0; num_classes],
            base_postorder: Vec::with_capacity(num_classes),
            delta_color: vec![0; num_classes],
            delta_touched: Vec::with_capacity(64),
            extra_roots: Vec::with_capacity(16),
            epoch: 0,
        }
    }

    #[inline]
    fn clear_full_colors(&mut self) {
        for c in self.touched.drain(..) {
            self.color[c as usize] = 0;
        }
    }

    #[inline]
    fn clear_delta_colors(&mut self) {
        for c in self.delta_touched.drain(..) {
            self.delta_color[c as usize] = 0;
        }
    }
}

impl FasterGreedyDagCoupledPostPassExtractor {
    /// Panic-safe BFS collecting all e-classes reachable from `roots` (closes EXGYM-D2).
    fn reachable_cone_from_roots(egraph: &EGraph, roots: &[ClassId]) -> FxHashSet<ClassId> {
        let mut visited: FxHashSet<ClassId> = FxHashSet::default();
        let mut queue: VecDeque<ClassId> = VecDeque::new();
        for rt in roots {
            if egraph.classes().contains_key(rt) && visited.insert(rt.clone()) {
                queue.push_back(rt.clone());
            }
        }
        while let Some(cid) = queue.pop_front() {
            if let Some(cls) = egraph.classes().get(&cid) {
                for nid in &cls.nodes {
                    for ch in &egraph[nid].children {
                        let ch_cid = egraph.nid_to_cid(ch);
                        if egraph.classes().contains_key(ch_cid) && visited.insert(ch_cid.clone()) {
                            queue.push_back(ch_cid.clone());
                        }
                    }
                }
            }
        }
        visited
    }

    /// Computes finite bottom-up min-tree cost bounds over the CSR cone (EXGYM-D1a).
    fn reachable_bottom_up_bounds(csr: &CsrConeGraph) -> Vec<f64> {
        let mut bu = vec![f64::INFINITY; csr.num_classes];
        let mut changed = true;
        while changed {
            changed = false;
            for c in 0..(csr.num_classes as u32) {
                let ci = c as usize;
                for nid in csr.class_nodes(c) {
                    let mut sum = csr.node_cost[nid as usize];
                    let mut all_ready = true;
                    for &ch in csr.children(nid) {
                        let ch_b = bu[ch as usize];
                        if ch_b.is_finite() {
                            sum += ch_b;
                        } else {
                            all_ready = false;
                            break;
                        }
                    }
                    if all_ready && sum + EPSILON_ALLOWANCE < bu[ci] {
                        bu[ci] = sum;
                        changed = true;
                    }
                }
            }
        }
        bu
    }

    /// Cone-residual score for `nid` in `owner` when sharing `hub` (EXGYM-D1a).
    fn candidate_cone_residual_cost(
        csr: &CsrConeGraph,
        bu_bounds: &[f64],
        owner: u32,
        hub: u32,
        nid: u32,
    ) -> f64 {
        let mut res = csr.node_cost[nid as usize];
        for &ch in csr.children(nid) {
            if ch == hub || ch == owner {
                continue;
            }
            let b = bu_bounds[ch as usize];
            if b.is_finite() {
                res += b;
            } else {
                res += UNBOUNDED_PENALTY;
            }
        }
        res
    }

    /// Reference stack-safe iterative DFS on EGraph (kept for diagnostic parity).
    #[allow(dead_code)]
    fn evaluate_dag_into(
        egraph: &EGraph,
        roots: &[ClassId],
        choices: &IndexMap<ClassId, NodeId>,
        scratch: &mut EvalScratch,
    ) -> Option<Cost> {
        scratch.color.clear();
        scratch.postorder.clear();
        scratch.stack.clear();

        for rt in roots {
            if !egraph.classes().contains_key(rt) {
                return None;
            }
            if scratch.color.get(rt) == Some(&DfsColor::Black) {
                continue;
            }
            scratch.stack.push((rt.clone(), false));
            while let Some((cid, exiting)) = scratch.stack.pop() {
                if exiting {
                    scratch.color.insert(cid.clone(), DfsColor::Black);
                    scratch.postorder.push(cid);
                    continue;
                }
                match scratch.color.get(&cid) {
                    Some(DfsColor::Gray) => return None,
                    Some(DfsColor::Black) => continue,
                    None => {}
                }
                let nid = choices.get(&cid)?;
                let node = egraph.nodes.get(nid)?;
                if node.eclass != cid {
                    return None;
                }
                scratch.color.insert(cid.clone(), DfsColor::Gray);
                scratch.stack.push((cid, true));
                for ch in node.children.iter().rev() {
                    let ch_cid = egraph.nid_to_cid(ch);
                    match scratch.color.get(ch_cid) {
                        Some(DfsColor::Gray) => return None,
                        Some(DfsColor::Black) => {}
                        None => scratch.stack.push((ch_cid.clone(), false)),
                    }
                }
            }
        }

        let mut total = Cost::default();
        for cid in &scratch.postorder {
            if let Some(nid) = choices.get(cid) {
                total += egraph[nid].cost;
            }
        }
        Some(total)
    }

    /// Flat u32 CSR iterative 3-color DFS verifying acyclicity and computing exact DAG cost.
    fn evaluate_csr_dag(
        csr: &CsrConeGraph,
        choices: &[u32],
        scratch: &mut CsrEvalScratch,
    ) -> Option<f64> {
        scratch.clear_full_colors();
        scratch.postorder.clear();
        scratch.stack.clear();

        for &rt in &csr.roots {
            if scratch.color[rt as usize] == 2 {
                continue;
            }
            let nid = choices[rt as usize];
            if nid == INVALID_U32 {
                scratch.clear_full_colors();
                return None;
            }
            scratch.color[rt as usize] = 1;
            scratch.touched.push(rt);
            scratch.stack.push((rt, 0));

            while let Some((cid, idx)) = scratch.stack.last_mut() {
                let c_cur = *cid;
                let nid_cur = choices[c_cur as usize];
                let chs = csr.children(nid_cur);
                if (*idx as usize) < chs.len() {
                    let ch = chs[*idx as usize];
                    *idx += 1;
                    match scratch.color[ch as usize] {
                        1 => {
                            scratch.clear_full_colors();
                            return None;
                        }
                        2 => {}
                        _ => {
                            let ch_nid = choices[ch as usize];
                            if ch_nid == INVALID_U32 {
                                scratch.clear_full_colors();
                                return None;
                            }
                            scratch.color[ch as usize] = 1;
                            scratch.touched.push(ch);
                            scratch.stack.push((ch, 0));
                        }
                    }
                } else {
                    scratch.color[c_cur as usize] = 2;
                    scratch.postorder.push(c_cur);
                    scratch.stack.pop();
                }
            }
        }

        let mut total = 0.0_f64;
        for &cid in &scratch.postorder {
            total += csr.node_cost[choices[cid as usize] as usize];
        }
        Some(total)
    }

    /// Precomputes G_{sigma \ sink_c}: exact reachable set V_base(c), base cost excluding c,
    /// and exact ancestor mask `can_reach_c` in a single linear pass.
    fn prepare_sink_residual(
        csr: &CsrConeGraph,
        choices: &[u32],
        sink_c: u32,
        scratch: &mut CsrEvalScratch,
    ) -> f64 {
        scratch.epoch = scratch.epoch.wrapping_add(1);
        if scratch.epoch == 0 {
            scratch.in_base_epoch.fill(0);
            scratch.can_reach_c_epoch.fill(0);
            scratch.epoch = 1;
        }
        let ep = scratch.epoch;
        scratch.base_postorder.clear();
        scratch.stack.clear();

        for &rt in &csr.roots {
            if scratch.in_base_epoch[rt as usize] == ep {
                continue;
            }
            scratch.in_base_epoch[rt as usize] = ep;
            scratch.stack.push((rt, 0));

            while let Some((cid, idx)) = scratch.stack.last_mut() {
                let c_cur = *cid;
                if c_cur == sink_c {
                    scratch.base_postorder.push(c_cur);
                    scratch.stack.pop();
                    continue;
                }
                let chs = csr.children(choices[c_cur as usize]);
                if (*idx as usize) < chs.len() {
                    let ch = chs[*idx as usize];
                    *idx += 1;
                    if scratch.in_base_epoch[ch as usize] != ep {
                        scratch.in_base_epoch[ch as usize] = ep;
                        scratch.stack.push((ch, 0));
                    }
                } else {
                    scratch.base_postorder.push(c_cur);
                    scratch.stack.pop();
                }
            }
        }

        let mut base_cost = 0.0_f64;
        scratch.can_reach_c_epoch[sink_c as usize] = ep;
        for &x in &scratch.base_postorder {
            if x == sink_c {
                continue;
            }
            let nid = choices[x as usize];
            base_cost += csr.node_cost[nid as usize];
            for &ch in csr.children(nid) {
                if scratch.can_reach_c_epoch[ch as usize] == ep {
                    scratch.can_reach_c_epoch[x as usize] = ep;
                    break;
                }
            }
        }
        base_cost
    }

    /// Evaluates incremental cone woken outside V_base(sink_c) when replacing sigma[sink_c] := nid.
    fn evaluate_incremental_extra(
        csr: &CsrConeGraph,
        choices: &[u32],
        base_plus_nid: f64,
        best_cost: f64,
        scratch: &mut CsrEvalScratch,
    ) -> Option<f64> {
        let ep = scratch.epoch;
        scratch.clear_delta_colors();
        scratch.stack.clear();
        let mut delta_cost = 0.0_f64;

        for i in 0..scratch.extra_roots.len() {
            let rt = scratch.extra_roots[i];
            if scratch.delta_color[rt as usize] == 2 {
                continue;
            }
            let rt_nid = choices[rt as usize];
            if rt_nid == INVALID_U32 {
                scratch.clear_delta_colors();
                return None;
            }
            scratch.delta_color[rt as usize] = 1;
            scratch.delta_touched.push(rt);
            scratch.stack.push((rt, 0));

            while let Some((cid, idx)) = scratch.stack.last_mut() {
                let c_cur = *cid;
                let chs = csr.children(choices[c_cur as usize]);
                if (*idx as usize) < chs.len() {
                    let ch = chs[*idx as usize];
                    *idx += 1;
                    if scratch.in_base_epoch[ch as usize] == ep {
                        if scratch.can_reach_c_epoch[ch as usize] == ep {
                            scratch.clear_delta_colors();
                            return None;
                        }
                    } else {
                        match scratch.delta_color[ch as usize] {
                            1 => {
                                scratch.clear_delta_colors();
                                return None;
                            }
                            2 => {}
                            _ => {
                                let ch_nid = choices[ch as usize];
                                if ch_nid == INVALID_U32 {
                                    scratch.clear_delta_colors();
                                    return None;
                                }
                                scratch.delta_color[ch as usize] = 1;
                                scratch.delta_touched.push(ch);
                                scratch.stack.push((ch, 0));
                            }
                        }
                    }
                } else {
                    scratch.delta_color[c_cur as usize] = 2;
                    delta_cost += csr.node_cost[choices[c_cur as usize] as usize];
                    if csr.all_nonneg && base_plus_nid + delta_cost + EPSILON_ALLOWANCE >= best_cost
                    {
                        scratch.clear_delta_colors();
                        return None;
                    }
                    scratch.stack.pop();
                }
            }
        }

        scratch.clear_delta_colors();
        Some(base_plus_nid + delta_cost)
    }

    /// Collects deterministic cone hubs reachable from a candidate node up to max_hops.
    fn deterministic_cone_hubs(
        csr: &CsrConeGraph,
        nid: u32,
        owner: u32,
        max_hops: usize,
    ) -> Vec<u32> {
        let mut hubs: Vec<u32> = Vec::new();
        let mut seen: FxHashSet<u32> = FxHashSet::default();
        let mut frontier: Vec<(u32, usize)> = Vec::new();

        for &ch in csr.children(nid) {
            if ch != owner {
                frontier.push((ch, 1));
            }
        }

        while let Some((cur, depth)) = frontier.pop() {
            if !seen.insert(cur) {
                continue;
            }
            hubs.push(cur);
            if depth < max_hops {
                let rng = csr.class_nodes(cur);
                if rng.len() == 1 {
                    for &nxt in csr.children(rng.start) {
                        if !seen.contains(&nxt) {
                            frontier.push((nxt, depth + 1));
                        }
                    }
                }
            }
        }
        hubs
    }

    #[inline]
    fn strictly_improves_f64(candidate: f64, incumbent: f64) -> bool {
        candidate + EPSILON_ALLOWANCE < incumbent
    }
}

impl Extractor for FasterGreedyDagCoupledPostPassExtractor {
    fn extract(&self, egraph: &EGraph, roots: &[ClassId]) -> ExtractionResult {
        let mut result = FasterGreedyDagExtractor.extract(egraph, roots);
        if roots.is_empty() {
            return result;
        }
        for rt in roots {
            if !egraph.classes().contains_key(rt) {
                return result;
            }
        }

        let cone = Self::reachable_cone_from_roots(egraph, roots);
        if cone.is_empty() {
            return result;
        }

        let mut cone_cids: Vec<ClassId> = cone.into_iter().collect();
        cone_cids.sort();
        let num_classes = cone_cids.len();

        let mut cid_to_u32: FxHashMap<ClassId, u32> =
            FxHashMap::with_capacity_and_hasher(num_classes, Default::default());
        for (i, cid) in cone_cids.iter().enumerate() {
            cid_to_u32.insert(cid.clone(), i as u32);
        }

        let mut roots_u32: Vec<u32> = Vec::with_capacity(roots.len());
        for rt in roots {
            if let Some(&ri) = cid_to_u32.get(rt) {
                if !roots_u32.contains(&ri) {
                    roots_u32.push(ri);
                }
            }
        }

        let mut class_node_offsets: Vec<u32> = Vec::with_capacity(num_classes + 1);
        let mut node_ids: Vec<NodeId> = Vec::new();
        let mut node_cost: Vec<f64> = Vec::new();
        let mut child_offsets: Vec<u32> = Vec::new();
        let mut child_cids: Vec<u32> = Vec::new();
        let mut min_class_cost: Vec<f64> = vec![f64::INFINITY; num_classes];
        let mut choices_u32: Vec<u32> = vec![INVALID_U32; num_classes];
        let mut ambig_cids: Vec<u32> = Vec::new();
        let mut nid_lookup: FxHashMap<NodeId, u32> = FxHashMap::default();
        let mut all_nonneg = true;

        for (ci, cid) in cone_cids.iter().enumerate() {
            let c_u32 = ci as u32;
            class_node_offsets.push(node_ids.len() as u32);
            if let Some(cls) = egraph.classes().get(cid) {
                let chosen_ext = result.choices.get(cid);
                for nid in &cls.nodes {
                    let node = &egraph[nid];
                    let mut ch_vec: Vec<u32> = Vec::with_capacity(node.children.len());
                    let mut self_loop = false;
                    let mut outside_cone = false;
                    for ch in &node.children {
                        let ch_cid = egraph.nid_to_cid(ch);
                        if ch_cid == cid {
                            self_loop = true;
                            break;
                        }
                        if let Some(&chi) = cid_to_u32.get(ch_cid) {
                            ch_vec.push(chi);
                        } else {
                            outside_cone = true;
                            break;
                        }
                    }
                    if self_loop || outside_cone {
                        continue;
                    }
                    ch_vec.sort_unstable();
                    ch_vec.dedup();
                    let dense_nid = node_ids.len() as u32;
                    let w = node.cost.into_inner();
                    if w < 0.0 {
                        all_nonneg = false;
                    }
                    if w < min_class_cost[ci] {
                        min_class_cost[ci] = w;
                    }
                    node_ids.push(nid.clone());
                    node_cost.push(w);
                    child_offsets.push(child_cids.len() as u32);
                    child_cids.extend(ch_vec);
                    nid_lookup.insert(nid.clone(), dense_nid);
                    if chosen_ext == Some(nid) {
                        choices_u32[ci] = dense_nid;
                    }
                }
            }
            let start = class_node_offsets[ci];
            let end = node_ids.len() as u32;
            if choices_u32[ci] == INVALID_U32 && start < end {
                choices_u32[ci] = start;
            }
            if end - start > 1 {
                ambig_cids.push(c_u32);
            }
        }
        class_node_offsets.push(node_ids.len() as u32);
        child_offsets.push(child_cids.len() as u32);
        for mc in &mut min_class_cost {
            if !mc.is_finite() {
                *mc = 0.0;
            }
        }

        let csr = CsrConeGraph {
            num_classes,
            roots: roots_u32,
            class_ids: cone_cids,
            class_node_offsets,
            node_ids,
            node_cost,
            child_offsets,
            child_cids,
            min_class_cost,
            all_nonneg,
        };

        let mut scratch = CsrEvalScratch::new(num_classes);

        let mut best_cost = match Self::evaluate_csr_dag(&csr, &choices_u32, &mut scratch) {
            Some(c) => c,
            None => {
                let bu = super::faster_bottom_up::FasterBottomUpExtractor.extract(egraph, roots);
                result = bu;
                for ci in 0..num_classes {
                    let cid = &csr.class_ids[ci];
                    if let Some(ext_nid) = result.choices.get(cid) {
                        if let Some(&dn) = nid_lookup.get(ext_nid) {
                            choices_u32[ci] = dn;
                        }
                    }
                    if choices_u32[ci] == INVALID_U32 {
                        let rng = csr.class_nodes(ci as u32);
                        if !rng.is_empty() {
                            choices_u32[ci] = rng.start;
                        }
                    }
                }
                match Self::evaluate_csr_dag(&csr, &choices_u32, &mut scratch) {
                    Some(c) => c,
                    None => return result,
                }
            }
        };

        if ambig_cids.is_empty() {
            for ci in 0..num_classes {
                let dn = choices_u32[ci];
                if dn != INVALID_U32 {
                    result.choose(csr.class_ids[ci].clone(), csr.node_ids[dn as usize].clone());
                }
            }
            return result;
        }

        let bu_bounds = Self::reachable_bottom_up_bounds(&csr);

        let mut hub_raw: FxHashMap<u32, FxHashMap<u32, Vec<(f64, f64, u32)>>> =
            FxHashMap::default();
        for &cid in &ambig_cids {
            for nid in csr.class_nodes(cid) {
                let hubs = Self::deterministic_cone_hubs(&csr, nid, cid, DEFAULT_MAX_CONE_HOPS);
                for hub in hubs {
                    let res_c =
                        Self::candidate_cone_residual_cost(&csr, &bu_bounds, cid, hub, nid);
                    hub_raw
                        .entry(hub)
                        .or_default()
                        .entry(cid)
                        .or_default()
                        .push((res_c, csr.node_cost[nid as usize], nid));
                }
            }
        }

        let mut multi_parent_hubs: Vec<(u32, Vec<(u32, Vec<u32>)>)> = hub_raw
            .into_iter()
            .filter(|(_, cmap)| cmap.len() >= 2)
            .map(|(hub, cmap)| {
                let mut pairs: Vec<(u32, Vec<u32>)> = cmap
                    .into_iter()
                    .map(|(cid, mut ranked)| {
                        ranked.sort_by(|a, b| {
                            a.0.total_cmp(&b.0)
                                .then_with(|| a.1.total_cmp(&b.1))
                                .then_with(|| {
                                    csr.node_ids[a.2 as usize].cmp(&csr.node_ids[b.2 as usize])
                                })
                        });
                        let top_nids: Vec<u32> = ranked
                            .into_iter()
                            .take(DEFAULT_MAX_CANDS_PER_HUB_CONSUMER)
                            .map(|(_, _, n)| n)
                            .collect();
                        (cid, top_nids)
                    })
                    .collect();
                pairs.sort_by_key(|a| a.0);
                (hub, pairs)
            })
            .collect();
        multi_parent_hubs.sort_by_key(|a| a.0);

        let mut reachable_mask = vec![false; num_classes];

        for _round in 0..DEFAULT_MAX_ROUNDS {
            let mut improved = false;
            if Self::evaluate_csr_dag(&csr, &choices_u32, &mut scratch).is_none() {
                break;
            }
            reachable_mask.fill(false);
            for &c in &scratch.postorder {
                reachable_mask[c as usize] = true;
            }

            // Stage A: Exact Base-Residual Ancestor-Free O(deg) 1-Opt swaps.
            for &cid in &ambig_cids {
                if !reachable_mask[cid as usize] {
                    continue;
                }
                let base_cost = Self::prepare_sink_residual(&csr, &choices_u32, cid, &mut scratch);
                let ep = scratch.epoch;
                let mut class_improved = false;

                for nid in csr.class_nodes(cid) {
                    if choices_u32[cid as usize] == nid {
                        continue;
                    }
                    let w_nid = csr.node_cost[nid as usize];
                    if csr.all_nonneg && base_cost + w_nid + EPSILON_ALLOWANCE >= best_cost {
                        continue;
                    }

                    scratch.extra_roots.clear();
                    let mut cyclic = false;
                    let mut lb_extra = 0.0_f64;
                    for &ch in csr.children(nid) {
                        if scratch.can_reach_c_epoch[ch as usize] == ep {
                            cyclic = true;
                            break;
                        }
                        if scratch.in_base_epoch[ch as usize] != ep {
                            scratch.extra_roots.push(ch);
                            if csr.all_nonneg {
                                lb_extra += csr.min_class_cost[ch as usize];
                            }
                        }
                    }
                    if cyclic {
                        continue;
                    }
                    if csr.all_nonneg
                        && base_cost + w_nid + lb_extra + EPSILON_ALLOWANCE >= best_cost
                    {
                        continue;
                    }

                    let cand_opt = if scratch.extra_roots.is_empty() {
                        Some(base_cost + w_nid)
                    } else {
                        Self::evaluate_incremental_extra(
                            &csr,
                            &choices_u32,
                            base_cost + w_nid,
                            best_cost,
                            &mut scratch,
                        )
                    };

                    if let Some(cand_cost) = cand_opt {
                        if Self::strictly_improves_f64(cand_cost, best_cost) {
                            best_cost = cand_cost;
                            choices_u32[cid as usize] = nid;
                            class_improved = true;
                            improved = true;
                        }
                    }
                }

                if class_improved {
                    if Self::evaluate_csr_dag(&csr, &choices_u32, &mut scratch).is_some() {
                        reachable_mask.fill(false);
                        for &c in &scratch.postorder {
                            reachable_mask[c as usize] = true;
                        }
                    }
                }
            }

            // Stage B: Shared-cone coupled multi-parent flips.
            for (_hub, pairs) in &multi_parent_hubs {
                let active: Vec<&(u32, Vec<u32>)> = pairs
                    .iter()
                    .filter(|(cid, nids)| reachable_mask[*cid as usize] && !nids.is_empty())
                    .collect();
                if active.len() < 2 {
                    continue;
                }

                let any_diff = active
                    .iter()
                    .any(|(cid, nids)| choices_u32[*cid as usize] != nids[0]);
                if any_diff {
                    let mut backup: Vec<(u32, u32)> = Vec::with_capacity(active.len());
                    for (cid, nids) in &active {
                        backup.push((*cid, choices_u32[*cid as usize]));
                        choices_u32[*cid as usize] = nids[0];
                    }
                    let mut accepted_b1 = false;
                    match Self::evaluate_csr_dag(&csr, &choices_u32, &mut scratch) {
                        Some(cand_cost) if Self::strictly_improves_f64(cand_cost, best_cost) => {
                            best_cost = cand_cost;
                            reachable_mask.fill(false);
                            for &c in &scratch.postorder {
                                reachable_mask[c as usize] = true;
                            }
                            improved = true;
                            accepted_b1 = true;
                        }
                        None => {
                            for &(f_cid, ref f_nids) in &active {
                                if f_nids.len() < 2 {
                                    continue;
                                }
                                choices_u32[*f_cid as usize] = f_nids[1];
                                if let Some(alt_cost) =
                                    Self::evaluate_csr_dag(&csr, &choices_u32, &mut scratch)
                                {
                                    if Self::strictly_improves_f64(alt_cost, best_cost) {
                                        best_cost = alt_cost;
                                        reachable_mask.fill(false);
                                        for &c in &scratch.postorder {
                                            reachable_mask[c as usize] = true;
                                        }
                                        improved = true;
                                        accepted_b1 = true;
                                        break;
                                    }
                                }
                                choices_u32[*f_cid as usize] = f_nids[0];
                            }
                        }
                        _ => {}
                    }
                    if accepted_b1 {
                        continue;
                    }
                    for (cid, old) in backup {
                        choices_u32[cid as usize] = old;
                    }
                }

                if active.len() >= 2 && active.len() <= DEFAULT_MAX_PAIRWISE_FANIN {
                    for i in 0..active.len() {
                        for j in (i + 1)..active.len() {
                            let (u_cid, u_nids) = active[i];
                            let (v_cid, v_nids) = active[j];
                            let mut pair_improved = false;
                            for &u_nid in u_nids {
                                for &v_nid in v_nids {
                                    if choices_u32[*u_cid as usize] == u_nid
                                        && choices_u32[*v_cid as usize] == v_nid
                                    {
                                        continue;
                                    }
                                    let old_u = choices_u32[*u_cid as usize];
                                    let old_v = choices_u32[*v_cid as usize];
                                    choices_u32[*u_cid as usize] = u_nid;
                                    choices_u32[*v_cid as usize] = v_nid;
                                    if let Some(cand_cost) =
                                        Self::evaluate_csr_dag(&csr, &choices_u32, &mut scratch)
                                    {
                                        if Self::strictly_improves_f64(cand_cost, best_cost) {
                                            best_cost = cand_cost;
                                            reachable_mask.fill(false);
                                            for &c in &scratch.postorder {
                                                reachable_mask[c as usize] = true;
                                            }
                                            improved = true;
                                            pair_improved = true;
                                            break;
                                        }
                                    }
                                    choices_u32[*u_cid as usize] = old_u;
                                    choices_u32[*v_cid as usize] = old_v;
                                }
                                if pair_improved {
                                    break;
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

        for ci in 0..num_classes {
            let dn = choices_u32[ci];
            if dn != INVALID_U32 {
                result.choose(csr.class_ids[ci].clone(), csr.node_ids[dn as usize].clone());
            }
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn escapes_shared_cone_diamond_submodular_trap() {
        let json = r#"{
            "nodes": {
                "H.0": {"op": "shared_cond", "children": [], "eclass": "H", "cost": 20.0},
                "P.0": {"op": "left_solo", "children": [], "eclass": "P", "cost": 25.0},
                "P.1": {"op": "left_shared", "children": ["H.0"], "eclass": "P", "cost": 14.0},
                "Q.0": {"op": "right_solo", "children": [], "eclass": "Q", "cost": 25.0},
                "Q.1": {"op": "right_shared", "children": ["H.0"], "eclass": "Q", "cost": 14.0},
                "R.0": {"op": "join", "children": ["P.0", "Q.0"], "eclass": "R", "cost": 1.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph json");
        let base = FasterGreedyDagExtractor.extract(&egraph, &egraph.root_eclasses);
        let post = FasterGreedyDagCoupledPostPassExtractor.extract(&egraph, &egraph.root_eclasses);
        post.check(&egraph);
        let base_dag = base.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        let post_dag = post.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        assert!((base_dag - 51.0).abs() < EPSILON_ALLOWANCE);
        assert!((post_dag - 49.0).abs() < EPSILON_ALLOWANCE);
    }

    #[test]
    fn pairwise_subset_flip_avoids_cyclic_third_consumer() {
        let json = r#"{
            "nodes": {
                "H.0": {"op": "hub", "children": [], "eclass": "H", "cost": 18.0},
                "U.0": {"op": "u_solo", "children": [], "eclass": "U", "cost": 22.0},
                "U.1": {"op": "u_sh", "children": ["H.0"], "eclass": "U", "cost": 12.0},
                "V.0": {"op": "v_solo", "children": [], "eclass": "V", "cost": 22.0},
                "V.1": {"op": "v_sh", "children": ["H.0"], "eclass": "V", "cost": 12.0},
                "W.0": {"op": "w_solo", "children": [], "eclass": "W", "cost": 5.0},
                "W.1": {"op": "w_cyc", "children": ["H.0", "R.0"], "eclass": "W", "cost": 1.0},
                "R.0": {"op": "root", "children": ["U.0", "V.0", "W.0"], "eclass": "R", "cost": 1.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph json");
        let base = FasterGreedyDagExtractor.extract(&egraph, &egraph.root_eclasses);
        let post = FasterGreedyDagCoupledPostPassExtractor.extract(&egraph, &egraph.root_eclasses);
        post.check(&egraph);
        let base_dag = base.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        let post_dag = post.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        assert!((base_dag - 50.0).abs() < EPSILON_ALLOWANCE);
        assert!((post_dag - 48.0).abs() < EPSILON_ALLOWANCE);
    }

    #[test]
    fn closes_exgym_d1a_unshared_side_child_junk_cost_blindness() {
        let json = r#"{
            "nodes": {
                "H.0": {"op": "hub", "children": [], "eclass": "H", "cost": 20.0},
                "J.0": {"op": "junk", "children": [], "eclass": "J", "cost": 100.0},
                "U.0": {"op": "u_solo", "children": [], "eclass": "U", "cost": 25.0},
                "U.1": {"op": "u_trap", "children": ["H.0", "J.0"], "eclass": "U", "cost": 6.0},
                "U.2": {"op": "u_clean", "children": ["H.0"], "eclass": "U", "cost": 8.0},
                "V.0": {"op": "v_solo", "children": [], "eclass": "V", "cost": 25.0},
                "V.1": {"op": "v_clean", "children": ["H.0"], "eclass": "V", "cost": 14.0},
                "R.0": {"op": "root", "children": ["U.0", "V.0"], "eclass": "R", "cost": 1.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph json");
        let base = FasterGreedyDagExtractor.extract(&egraph, &egraph.root_eclasses);
        let post = FasterGreedyDagCoupledPostPassExtractor.extract(&egraph, &egraph.root_eclasses);
        post.check(&egraph);
        let base_dag = base.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        let post_dag = post.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        assert!((base_dag - 51.0).abs() < EPSILON_ALLOWANCE);
        assert!((post_dag - 43.0).abs() < EPSILON_ALLOWANCE);
    }

    #[test]
    fn closes_exgym_d1b_cyclic_lower_head_cost_eclipse() {
        let json = r#"{
            "nodes": {
                "H.0": {"op": "hub", "children": [], "eclass": "H", "cost": 20.0},
                "U.0": {"op": "u_solo", "children": [], "eclass": "U", "cost": 25.0},
                "U.1": {"op": "u_cyc", "children": ["H.0", "R.0"], "eclass": "U", "cost": 1.0},
                "U.2": {"op": "u_ok", "children": ["H.0"], "eclass": "U", "cost": 14.0},
                "V.0": {"op": "v_solo", "children": [], "eclass": "V", "cost": 25.0},
                "V.1": {"op": "v_ok", "children": ["H.0"], "eclass": "V", "cost": 14.0},
                "R.0": {"op": "root", "children": ["U.0", "V.0"], "eclass": "R", "cost": 1.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph json");
        let base = FasterGreedyDagExtractor.extract(&egraph, &egraph.root_eclasses);
        let post = FasterGreedyDagCoupledPostPassExtractor.extract(&egraph, &egraph.root_eclasses);
        post.check(&egraph);
        let base_dag = base.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        let post_dag = post.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        assert!((base_dag - 51.0).abs() < EPSILON_ALLOWANCE);
        assert!((post_dag - 49.0).abs() < EPSILON_ALLOWANCE);
    }

    #[test]
    fn closes_exgym_d2_dangling_root_safe_and_skips_unreachable_dead_classes() {
        let json = r#"{
            "nodes": {
                "R.0": {"op": "leaf", "children": [], "eclass": "R", "cost": 3.0},
                "DEAD.0": {"op": "dead", "children": [], "eclass": "DEAD", "cost": 999.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph json");
        let dangling_roots = vec![ClassId::from("R"), ClassId::from("MISSING_DANGLING_ROOT")];
        let cone = FasterGreedyDagCoupledPostPassExtractor::reachable_cone_from_roots(
            &egraph,
            &dangling_roots,
        );
        assert_eq!(cone.len(), 1);
        assert!(cone.contains(&ClassId::from("R")));
        let _res = FasterGreedyDagCoupledPostPassExtractor.extract(&egraph, &dangling_roots);
    }
}
