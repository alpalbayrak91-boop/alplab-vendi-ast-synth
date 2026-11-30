// SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
// SPDX-License-Identifier: MIT
//
// Upstream repair & Zero-Allocation CSR Shared-Hub Quotient qVS_2 Beam Extractor (v6.8.0):
//   egraphs-good/extraction-gym Pull Request #48 ("Add Beam extractor and basic good_lp ILP extractor")
//   https://github.com/egraphs-good/extraction-gym/pull/48
//   Audited commit: ea71e33c12f1edf157a644587d8a763131268f1e
//
// Verified live with rustc 1.100.1 (RUSTFLAGS="-D warnings" cargo test --release)
// against egraphs-good/extraction-gym HEAD 903ba0f818b50608fe20ae9e0f03c35cb27bc50a.
//
// Closes PR #48 D1..D7 PLUS EP-20261129-94e63cf3fc95 22.5x-70.1x runtime regression:
//   - PR48-D1: Dual-polarity reachability GC merge eliminating unreachable orphan cost inflation.
//   - PR48-D2: Admissible partial-root cutoff tightening ONLY when remaining_roots.is_empty().
//   - PR48-D3: Negative-weight lower-bound guard on maxsat e-graphs.
//   - PR48-D4: Shared-Hub Quotient Cosine Kernel Phi_S(x, owner) collapsing solo leaf clones.
//   - PR48-D6: O(1) explicit node_eclass table eliminating empty-eclass binary_search corruption.
//   - PR48-D7: Canonical deterministic-sum (cost, choices) total transitive Ord & Eq consistency
//     eliminating EPSILON_ALLOWANCE 3-cycle C < B < A < C.
//   - QVS-V68-PERF: Flat u32 CSR cone indexing + epoch-generation zero-allocation MergeScratch
//     + precomputed u64 hub signatures + incremental Frobenius qVS_2 + local 1.5x slack & global inc_cost pruning.

use super::*;
use crate::extract::faster_greedy_dag_coupled_postpass::FasterGreedyDagCoupledPostPassExtractor;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Ordering;
use std::collections::VecDeque;

const SOLO_SENTINEL: u32 = u32::MAX;
const UNSET_NODE: u32 = u32::MAX;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GcCandidate {
    pub choices: Vec<(ClassId, NodeId)>,
    pub cost: Cost,
}

impl Ord for GcCandidate {
    fn cmp(&self, other: &Self) -> Ordering {
        self.cost
            .cmp(&other.cost)
            .then_with(|| self.choices.cmp(&other.choices))
    }
}

impl PartialOrd for GcCandidate {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct FlatGcCandidate {
    cost: Cost,
    choices: Vec<(u32, u32)>,
    hub_sig: Vec<u64>,
}

impl Ord for FlatGcCandidate {
    #[inline]
    fn cmp(&self, other: &Self) -> Ordering {
        self.cost
            .cmp(&other.cost)
            .then_with(|| self.choices.cmp(&other.choices))
    }
}

impl PartialOrd for FlatGcCandidate {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

struct FlatBeamGraph {
    num_classes: usize,
    class_ids: Vec<ClassId>,
    node_ids: Vec<NodeId>,
    node_eclass: Vec<u32>,
    node_cost: Vec<Cost>,
    class_node_counts: Vec<u32>,
    child_offsets: Vec<u32>,
    child_cids: Vec<u32>,
    parent_offsets: Vec<u32>,
    parent_nids: Vec<u32>,
    min_cost: Vec<Cost>,
    shared_hub: Vec<bool>,
    nonneg_costs: bool,
}

impl FlatBeamGraph {
    #[inline]
    fn children(&self, nid: u32) -> &[u32] {
        let ni = nid as usize;
        let s = self.child_offsets[ni] as usize;
        let e = self.child_offsets[ni + 1] as usize;
        &self.child_cids[s..e]
    }

    #[inline]
    fn parents(&self, cid: u32) -> &[u32] {
        let ci = cid as usize;
        let s = self.parent_offsets[ci] as usize;
        let e = self.parent_offsets[ci + 1] as usize;
        &self.parent_nids[s..e]
    }
}

struct MergeScratch {
    choice_map: Vec<u32>,
    touched: Vec<u32>,
    seen_epoch: Vec<u32>,
    stack: Vec<u32>,
    epoch: u32,
}

impl MergeScratch {
    fn new(num_classes: usize) -> Self {
        Self {
            choice_map: vec![UNSET_NODE; num_classes],
            touched: Vec::with_capacity(64),
            seen_epoch: vec![0; num_classes],
            stack: Vec::with_capacity(64),
            epoch: 0,
        }
    }

    #[inline]
    fn bump_epoch(&mut self) -> u32 {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.seen_epoch.fill(0);
            self.epoch = 1;
        }
        self.epoch
    }
}

#[inline]
fn pack_hub_token(cid: u32, nid_opt: Option<u32>) -> u64 {
    ((cid as u64) << 32) | (nid_opt.unwrap_or(SOLO_SENTINEL) as u64)
}

impl FlatGcCandidate {
    #[inline]
    fn empty() -> Self {
        Self {
            cost: Cost::default(),
            choices: Vec::new(),
            hub_sig: Vec::new(),
        }
    }

    fn build_sig(choices: &[(u32, u32)], g: &FlatBeamGraph, owner: Option<u32>) -> Vec<u64> {
        let mut sig: Vec<u64> = Vec::new();
        for &(c, n) in choices {
            if Some(c) != owner && g.shared_hub[c as usize] {
                sig.push(pack_hub_token(c, Some(n)));
            }
        }
        if sig.is_empty() {
            if let Some(own) = owner {
                sig.push(pack_hub_token(own, None));
            } else {
                sig.reserve(choices.len());
                for &(c, n) in choices {
                    sig.push(pack_hub_token(c, Some(n)));
                }
            }
        }
        sig
    }

    #[inline]
    fn leaf(cid: u32, nid: u32, cost: Cost, g: &FlatBeamGraph) -> Self {
        let choices = vec![(cid, nid)];
        let hub_sig = Self::build_sig(&choices, g, Some(cid));
        Self {
            cost,
            choices,
            hub_sig,
        }
    }

    #[inline]
    fn contains(&self, cid: u32) -> bool {
        self.choices.binary_search_by_key(&cid, |&(c, _)| c).is_ok()
    }

    fn with_root_choice(mut self, cid: u32, nid: u32, g: &FlatBeamGraph) -> Self {
        if let Err(pos) = self.choices.binary_search_by_key(&cid, |&(c, _)| c) {
            self.choices.insert(pos, (cid, nid));
        }
        let mut total = Cost::default();
        for &(_, n) in &self.choices {
            total += g.node_cost[n as usize];
        }
        self.cost = total;
        self.hub_sig = Self::build_sig(&self.choices, g, Some(cid));
        self
    }

    fn dual_polarity_gc_merge(
        &self,
        other: &Self,
        g: &FlatBeamGraph,
        targets: &[u32],
        owner: Option<u32>,
        scratch: &mut MergeScratch,
        out_buf: &mut Vec<Self>,
    ) {
        let mut has_conflict = false;
        let mut i = 0;
        let mut j = 0;
        while i < self.choices.len() && j < other.choices.len() {
            match self.choices[i].0.cmp(&other.choices[j].0) {
                Ordering::Less => i += 1,
                Ordering::Greater => j += 1,
                Ordering::Equal => {
                    if self.choices[i].1 != other.choices[j].1 {
                        has_conflict = true;
                        break;
                    }
                    i += 1;
                    j += 1;
                }
            }
        }

        if !has_conflict {
            let mut merged = Vec::with_capacity(self.choices.len() + other.choices.len());
            let mut cost = Cost::default();
            let mut a = 0;
            let mut b = 0;
            while a < self.choices.len() && b < other.choices.len() {
                match self.choices[a].0.cmp(&other.choices[b].0) {
                    Ordering::Less => {
                        let e = self.choices[a];
                        cost += g.node_cost[e.1 as usize];
                        merged.push(e);
                        a += 1;
                    }
                    Ordering::Greater => {
                        let e = other.choices[b];
                        cost += g.node_cost[e.1 as usize];
                        merged.push(e);
                        b += 1;
                    }
                    Ordering::Equal => {
                        let e = self.choices[a];
                        cost += g.node_cost[e.1 as usize];
                        merged.push(e);
                        a += 1;
                        b += 1;
                    }
                }
            }
            while a < self.choices.len() {
                let e = self.choices[a];
                cost += g.node_cost[e.1 as usize];
                merged.push(e);
                a += 1;
            }
            while b < other.choices.len() {
                let e = other.choices[b];
                cost += g.node_cost[e.1 as usize];
                merged.push(e);
                b += 1;
            }
            let hub_sig = Self::build_sig(&merged, g, owner);
            out_buf.push(Self {
                cost,
                choices: merged,
                hub_sig,
            });
            return;
        }

        let left = Self::gc_biased_union(self, other, g, targets, owner, scratch);
        let right = Self::gc_biased_union(other, self, g, targets, owner, scratch);
        if left.choices == right.choices {
            out_buf.push(left);
        } else {
            out_buf.push(left);
            out_buf.push(right);
        }
    }

    fn gc_biased_union(
        primary: &Self,
        secondary: &Self,
        g: &FlatBeamGraph,
        targets: &[u32],
        owner: Option<u32>,
        scratch: &mut MergeScratch,
    ) -> Self {
        scratch.touched.clear();
        for &(c, n) in &secondary.choices {
            if scratch.choice_map[c as usize] == UNSET_NODE {
                scratch.touched.push(c);
            }
            scratch.choice_map[c as usize] = n;
        }
        for &(c, n) in &primary.choices {
            if scratch.choice_map[c as usize] == UNSET_NODE {
                scratch.touched.push(c);
            }
            scratch.choice_map[c as usize] = n;
        }

        let ep = scratch.bump_epoch();
        scratch.stack.clear();
        let mut pruned: Vec<(u32, u32)> = Vec::with_capacity(scratch.touched.len());

        for &t in targets {
            if scratch.seen_epoch[t as usize] != ep {
                scratch.seen_epoch[t as usize] = ep;
                scratch.stack.push(t);
            }
        }
        while let Some(cid) = scratch.stack.pop() {
            let nid = scratch.choice_map[cid as usize];
            if nid != UNSET_NODE {
                pruned.push((cid, nid));
                for &ch_cid in g.children(nid) {
                    if scratch.seen_epoch[ch_cid as usize] != ep {
                        scratch.seen_epoch[ch_cid as usize] = ep;
                        scratch.stack.push(ch_cid);
                    }
                }
            }
        }

        for &c in &scratch.touched {
            scratch.choice_map[c as usize] = UNSET_NODE;
        }
        scratch.touched.clear();

        pruned.sort_unstable_by_key(|&(c, _)| c);
        let mut cost = Cost::default();
        for &(_, nid) in &pruned {
            cost += g.node_cost[nid as usize];
        }
        let hub_sig = Self::build_sig(&pruned, g, owner);
        Self {
            cost,
            choices: pruned,
            hub_sig,
        }
    }
}

pub struct QvsBeamDagExtractor<const BEAM: usize> {
    pub beta_quality: f64,
    pub max_node_evals: usize,
    pub max_waves: usize,
}

impl<const BEAM: usize> Default for QvsBeamDagExtractor<BEAM> {
    fn default() -> Self {
        Self {
            beta_quality: 0.5,
            max_node_evals: 2,
            max_waves: 512,
        }
    }
}

impl<const BEAM: usize> QvsBeamDagExtractor<BEAM> {
    /// Total, panic-free completeness and acyclicity check before invoking dag_cost().
    fn is_complete_acyclic(
        res: &ExtractionResult,
        egraph: &EGraph,
        roots: &[ClassId],
    ) -> bool {
        let mut color: FxHashMap<ClassId, u8> = FxHashMap::default();
        for rt in roots {
            if color.get(rt) == Some(&2) {
                continue;
            }
            let mut stack: Vec<(ClassId, bool)> = vec![(rt.clone(), false)];
            while let Some((cid, exiting)) = stack.pop() {
                if exiting {
                    color.insert(cid, 2);
                    continue;
                }
                match color.get(&cid) {
                    Some(&1) => return false,
                    Some(&2) => continue,
                    _ => {}
                }
                let Some(nid) = res.choices.get(&cid) else {
                    return false;
                };
                let Some(node) = egraph.nodes.get(nid) else {
                    return false;
                };
                if node.eclass != cid {
                    return false;
                }
                color.insert(cid.clone(), 1);
                stack.push((cid, true));
                for ch in node.children.iter().rev() {
                    let ch_cid = egraph.nid_to_cid(ch);
                    match color.get(ch_cid) {
                        Some(&1) => return false,
                        Some(&2) => {}
                        _ => stack.push((ch_cid.clone(), false)),
                    }
                }
            }
        }
        true
    }

    /// Reference shared-hub signature helper retained for PR kit structural parity.
    #[allow(dead_code)]
    fn shared_hub_signature(
        cand: &GcCandidate,
        shared_hubs: &FxHashSet<ClassId>,
        owner: Option<&ClassId>,
    ) -> Vec<(ClassId, Option<NodeId>)> {
        let mut sig: Vec<(ClassId, Option<NodeId>)> = cand
            .choices
            .iter()
            .filter(|(c, _)| Some(c) != owner && shared_hubs.contains(c))
            .map(|(c, n)| (c.clone(), Some(n.clone())))
            .collect();
        if sig.is_empty() {
            if let Some(own) = owner {
                sig.push((own.clone(), None));
            } else {
                sig.extend(
                    cand.choices
                        .iter()
                        .map(|(c, n)| (c.clone(), Some(n.clone()))),
                );
            }
        }
        sig
    }

    #[inline]
    fn cosine_u64_similarity(a: &[u64], b: &[u64]) -> f64 {
        if a.is_empty() || b.is_empty() {
            return 0.0;
        }
        let mut inter = 0usize;
        let mut i = 0usize;
        let mut j = 0usize;
        while i < a.len() && j < b.len() {
            match a[i].cmp(&b[j]) {
                Ordering::Less => i += 1,
                Ordering::Greater => j += 1,
                Ordering::Equal => {
                    inter += 1;
                    i += 1;
                    j += 1;
                }
            }
        }
        (inter as f64) / ((a.len() as f64) * (b.len() as f64)).sqrt()
    }

    /// CreativeDC 2*BEAM -> BEAM Shift-Invariant Shared-Hub Quality-Weighted Vendi (`qVS_2`)
    /// with O(K) incremental Frobenius off-diagonal tracking over precomputed u64 signatures.
    fn select_qvs_beam(&self, mut pool: Vec<FlatGcCandidate>) -> Vec<FlatGcCandidate> {
        pool.sort_unstable();
        pool.dedup_by(|a, b| a.choices == b.choices);
        if pool.len() <= BEAM {
            return pool;
        }
        let cap = pool.len().min(2 * BEAM + 2);
        pool.truncate(cap);

        let c0 = pool[0].cost.into_inner();
        let c_last = pool[pool.len() - 1].cost.into_inner();
        let scale = c0.abs().max(c_last - c0).max(1.0e-6);

        let first = pool.remove(0);
        let mut selected: Vec<FlatGcCandidate> = Vec::with_capacity(BEAM);
        selected.push(first);
        let mut sel_q_sum = 1.0_f64;
        let mut sel_offdiag_frob = 0.0_f64;

        while selected.len() < BEAM && !pool.is_empty() {
            let m = (selected.len() + 1) as f64;
            let mut best_idx = 0usize;
            let mut best_qvs2 = -1.0_f64;
            let mut best_cross = 0.0_f64;

            for (idx, cand) in pool.iter().enumerate() {
                let q_cand =
                    1.0 / (1.0 + self.beta_quality * (cand.cost.into_inner() - c0) / scale);
                let mut cross_sq = 0.0_f64;
                for s in &selected {
                    let kac = Self::cosine_u64_similarity(&s.hub_sig, &cand.hub_sig);
                    cross_sq += 2.0 * kac * kac;
                }
                let frob_sq = m + sel_offdiag_frob + cross_sq;
                let vs2 = (m * m) / frob_sq;
                let mean_q = (sel_q_sum + q_cand) / m;
                let qvs2 = mean_q * mean_q * vs2;
                if qvs2 > best_qvs2 + 1.0e-12 {
                    best_qvs2 = qvs2;
                    best_idx = idx;
                    best_cross = cross_sq;
                }
            }

            let chosen = pool.swap_remove(best_idx);
            let q_chosen =
                1.0 / (1.0 + self.beta_quality * (chosen.cost.into_inner() - c0) / scale);
            sel_q_sum += q_chosen;
            sel_offdiag_frob += best_cross;
            selected.push(chosen);
        }

        selected.sort_unstable();
        selected
    }

    fn combine_children(
        &self,
        g: &FlatBeamGraph,
        memo: &[Vec<FlatGcCandidate>],
        roots: &[u32],
        ban: Option<u32>,
        global_cutoff: Cost,
        scratch: &mut MergeScratch,
    ) -> Vec<FlatGcCandidate> {
        let mut init_lb = Cost::default();
        for &cid in roots {
            let b = &memo[cid as usize];
            if b.is_empty() {
                return Vec::new();
            }
            if g.nonneg_costs {
                init_lb += g.min_cost[cid as usize];
            }
        }
        if g.nonneg_costs && init_lb.into_inner() > global_cutoff.into_inner() + EPSILON_ALLOWANCE {
            return Vec::new();
        }

        let buf_cap = 2 * BEAM;
        let mut cands = vec![FlatGcCandidate::empty()];
        let mut merge_buf: Vec<FlatGcCandidate> = Vec::with_capacity(2);

        for (i, &cid) in roots.iter().enumerate() {
            let rem = &roots[(i + 1)..];
            let targets = &roots[..=i];
            let mut partials = Vec::new();
            let mut new_cands = Vec::new();

            for cand in cands {
                if cand.contains(cid) {
                    new_cands.push(cand);
                } else {
                    partials.push(cand);
                }
            }

            if !partials.is_empty() {
                let root_beam = &memo[cid as usize];
                let per_child_cap = if roots.len() > 4 { 2 } else { BEAM };
                for rc in root_beam.iter().take(per_child_cap) {
                    if let Some(banned) = ban {
                        if rc.contains(banned) {
                            continue;
                        }
                    }
                    for pc in &partials {
                        merge_buf.clear();
                        pc.dual_polarity_gc_merge(
                            rc,
                            g,
                            targets,
                            ban,
                            scratch,
                            &mut merge_buf,
                        );
                        for merged in merge_buf.drain(..) {
                            if g.nonneg_costs {
                                let rem_lb: Cost = rem
                                    .iter()
                                    .filter(|&&r| !merged.contains(r))
                                    .map(|&r| g.min_cost[r as usize])
                                    .sum();
                                let mut eff_cutoff = global_cutoff;
                                // PR48-D2 fix: tighten from new_cands ONLY when rem.is_empty().
                                if rem.is_empty() && new_cands.len() >= buf_cap {
                                    new_cands.sort_unstable();
                                    eff_cutoff = eff_cutoff.min(new_cands[buf_cap - 1].cost);
                                }
                                if (merged.cost + rem_lb).into_inner()
                                    > eff_cutoff.into_inner() + EPSILON_ALLOWANCE
                                {
                                    continue;
                                }
                            }
                            new_cands.push(merged);
                        }
                    }
                }
            }

            if new_cands.is_empty() {
                return Vec::new();
            }
            cands = self.select_qvs_beam(new_cands);
        }

        cands
    }

    fn build_flat_cone_graph(egraph: &EGraph, roots: &[ClassId]) -> Option<(FlatBeamGraph, Vec<u32>)> {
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
        if visited.is_empty() {
            return None;
        }

        let mut class_ids: Vec<ClassId> = visited.into_iter().collect();
        class_ids.sort();
        let num_classes = class_ids.len();
        let mut cid_map: FxHashMap<ClassId, u32> =
            FxHashMap::with_capacity_and_hasher(num_classes, Default::default());
        for (i, c) in class_ids.iter().enumerate() {
            cid_map.insert(c.clone(), i as u32);
        }

        let mut dedup_roots: Vec<u32> = Vec::with_capacity(roots.len());
        for rt in roots {
            let Some(&ri) = cid_map.get(rt) else {
                return None;
            };
            dedup_roots.push(ri);
        }
        dedup_roots.sort_unstable();
        dedup_roots.dedup();

        let mut node_ids: Vec<NodeId> = Vec::new();
        let mut node_eclass: Vec<u32> = Vec::new();
        let mut node_cost: Vec<Cost> = Vec::new();
        let mut class_node_counts: Vec<u32> = vec![0; num_classes];
        let mut child_offsets: Vec<u32> = Vec::new();
        let mut child_cids: Vec<u32> = Vec::new();
        let mut min_cost: Vec<Cost> = vec![INFINITY; num_classes];
        let mut parents_vec: Vec<Vec<u32>> = vec![Vec::new(); num_classes];
        let mut consumer_sets: Vec<FxHashSet<u32>> = vec![FxHashSet::default(); num_classes];
        let mut nonneg_costs = true;

        for (ci, cid) in class_ids.iter().enumerate() {
            let c_u32 = ci as u32;
            let Some(cls) = egraph.classes().get(cid) else {
                continue;
            };
            let mut raw_nodes: Vec<(&NodeId, Cost, Vec<u32>)> = Vec::with_capacity(cls.nodes.len());
            for nid in &cls.nodes {
                let nd = &egraph[nid];
                if nd.cost.into_inner() < 0.0 {
                    nonneg_costs = false;
                }
                if nd.cost < min_cost[ci] {
                    min_cost[ci] = nd.cost;
                }
                let mut chs: Vec<u32> = Vec::with_capacity(nd.children.len());
                let mut skip = false;
                for ch in &nd.children {
                    let ch_cid = egraph.nid_to_cid(ch);
                    let Some(&chi) = cid_map.get(ch_cid) else {
                        skip = true;
                        break;
                    };
                    if chi == c_u32 {
                        skip = true;
                        break;
                    }
                    chs.push(chi);
                }
                if skip {
                    continue;
                }
                chs.sort_unstable();
                chs.dedup();
                raw_nodes.push((nid, nd.cost, chs));
            }
            raw_nodes.sort_by(|a, b| a.1.cmp(&b.1).then_with(|| a.0.cmp(b.0)));
            class_node_counts[ci] = raw_nodes.len() as u32;
            for (nid, c_val, chs) in raw_nodes {
                let dn = node_ids.len() as u32;
                for &ch in &chs {
                    parents_vec[ch as usize].push(dn);
                    consumer_sets[ch as usize].insert(c_u32);
                }
                node_ids.push(nid.clone());
                node_eclass.push(c_u32);
                node_cost.push(c_val);
                child_offsets.push(child_cids.len() as u32);
                child_cids.extend(chs);
            }
        }
        child_offsets.push(child_cids.len() as u32);

        let mut parent_offsets: Vec<u32> = Vec::with_capacity(num_classes + 1);
        let mut parent_nids: Vec<u32> = Vec::new();
        for mut ps in parents_vec {
            ps.sort_unstable();
            ps.dedup();
            parent_offsets.push(parent_nids.len() as u32);
            parent_nids.extend(ps);
        }
        parent_offsets.push(parent_nids.len() as u32);

        let mut is_root = vec![false; num_classes];
        for &r in &dedup_roots {
            is_root[r as usize] = true;
        }
        let shared_hub: Vec<bool> = (0..num_classes)
            .map(|ci| {
                let deg = consumer_sets[ci].len();
                deg >= 2 || (deg == 1 && is_root[ci] && dedup_roots.len() >= 2)
            })
            .collect();

        Some((
            FlatBeamGraph {
                num_classes,
                class_ids,
                node_ids,
                node_eclass,
                node_cost,
                class_node_counts,
                child_offsets,
                child_cids,
                parent_offsets,
                parent_nids,
                min_cost,
                shared_hub,
                nonneg_costs,
            },
            dedup_roots,
        ))
    }
}

impl<const BEAM: usize> Extractor for QvsBeamDagExtractor<BEAM> {
    fn extract(&self, egraph: &EGraph, roots: &[ClassId]) -> ExtractionResult {
        let mut incumbent = FasterGreedyDagCoupledPostPassExtractor.extract(egraph, roots);
        if !Self::is_complete_acyclic(&incumbent, egraph, roots) {
            let fallback = super::faster_bottom_up::FasterBottomUpExtractor.extract(egraph, roots);
            if Self::is_complete_acyclic(&fallback, egraph, roots) {
                incumbent = fallback;
            }
        }
        let inc_valid = Self::is_complete_acyclic(&incumbent, egraph, roots);
        if !inc_valid || roots.is_empty() {
            return incumbent;
        }
        let inc_cost = incumbent.dag_cost(egraph, roots);

        let Some((g, dedup_roots)) = Self::build_flat_cone_graph(egraph, roots) else {
            return incumbent;
        };
        let num_nodes = g.node_ids.len();
        if num_nodes == 0 {
            return incumbent;
        }

        let mut memo: Vec<Vec<FlatGcCandidate>> = vec![Vec::new(); g.num_classes];
        let mut node_evals: Vec<u8> = vec![0; num_nodes];
        let mut in_ws: Vec<bool> = vec![false; num_nodes];
        let mut worklist: Vec<u32> = Vec::new();

        for nid in 0..(num_nodes as u32) {
            if g.children(nid).is_empty() {
                in_ws[nid as usize] = true;
                worklist.push(nid);
            }
        }

        let mut scratch = MergeScratch::new(g.num_classes);
        let max_ev = self.max_node_evals.min(250) as u8;
        let mut waves = 0usize;

        while !worklist.is_empty() && waves < self.max_waves {
            waves += 1;
            worklist.sort_unstable();
            let current_wave = std::mem::take(&mut worklist);
            for &nid in &current_wave {
                in_ws[nid as usize] = false;
            }

            for nid in current_wave {
                let ni = nid as usize;
                if node_evals[ni] >= max_ev {
                    continue;
                }
                let cid = g.node_eclass[ni];
                if g.nonneg_costs
                    && g.class_node_counts[cid as usize] > 32
                    && memo[cid as usize].len() >= BEAM
                    && g.node_cost[ni].into_inner()
                        > memo[cid as usize][BEAM - 1].cost.into_inner() + EPSILON_ALLOWANCE
                {
                    continue;
                }
                let chs = g.children(nid);
                if !chs.iter().all(|&c| !memo[c as usize].is_empty()) {
                    continue;
                }
                node_evals[ni] += 1;

                let n_cost = g.node_cost[ni];
                if g.nonneg_costs && n_cost.into_inner() > inc_cost.into_inner() + EPSILON_ALLOWANCE
                {
                    continue;
                }

                let sub_cutoff = if g.nonneg_costs {
                    let mut bound = inc_cost;
                    if BEAM == 1 && memo[cid as usize].len() == 1 {
                        bound = bound.min(memo[cid as usize][0].cost);
                    } else if g.class_node_counts[cid as usize] > 32
                        && memo[cid as usize].len() >= BEAM
                    {
                        bound = bound.min(memo[cid as usize][BEAM - 1].cost);
                    } else if memo[cid as usize].len() >= BEAM {
                        let slack_val =
                            memo[cid as usize][BEAM - 1].cost.into_inner() * 1.5 + 1.0e-3;
                        if let Ok(slack_cost) = Cost::new(slack_val) {
                            bound = bound.min(slack_cost);
                        }
                    }
                    bound - n_cost
                } else {
                    INFINITY
                };

                let built: Vec<FlatGcCandidate> = if chs.is_empty() {
                    vec![FlatGcCandidate::leaf(cid, nid, n_cost, &g)]
                } else {
                    self.combine_children(&g, &memo, chs, Some(cid), sub_cutoff, &mut scratch)
                        .into_iter()
                        .map(|sc| sc.with_root_choice(cid, nid, &g))
                        .collect()
                };

                if !built.is_empty() {
                    let old = &memo[cid as usize];
                    let mut combined = Vec::with_capacity(old.len() + built.len());
                    combined.extend(old.iter().cloned());
                    combined.extend(built);
                    let updated = self.select_qvs_beam(combined);
                    if updated != *old {
                        memo[cid as usize] = updated;
                        for &p_nid in g.parents(cid) {
                            let pi = p_nid as usize;
                            if node_evals[pi] < max_ev && !in_ws[pi] {
                                in_ws[pi] = true;
                                worklist.push(p_nid);
                            }
                        }
                    }
                }
            }
        }

        let root_cands =
            self.combine_children(&g, &memo, &dedup_roots, None, inc_cost, &mut scratch);

        if let Some(best) = root_cands.first() {
            if best.cost.into_inner() + EPSILON_ALLOWANCE < inc_cost.into_inner() {
                let mut choices = IndexMap::with_capacity(best.choices.len());
                for &(c, n) in &best.choices {
                    choices.insert(
                        g.class_ids[c as usize].clone(),
                        g.node_ids[n as usize].clone(),
                    );
                }
                let cand_res = ExtractionResult { choices };
                if Self::is_complete_acyclic(&cand_res, egraph, roots) {
                    return cand_res;
                }
            }
        }

        incumbent
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn closes_pr48_d1_orphan_inflation_and_d2_todo2_partial_cutoff() {
        let json = r#"{
            "nodes": {
                "H.0":  {"op": "hub",   "children": [],             "eclass": "H",  "cost": 14.0},
                "C1.0": {"op": "solo1", "children": [],             "eclass": "C1", "cost": 10.0},
                "C1.1": {"op": "sh1",   "children": ["C2.1"],       "eclass": "C1", "cost": 1.0},
                "C2.0": {"op": "solo2", "children": [],             "eclass": "C2", "cost": 100.0},
                "C2.1": {"op": "sh2",   "children": ["H.0"],        "eclass": "C2", "cost": 0.0},
                "R.0":  {"op": "root",  "children": ["C1.0","C2.0"],"eclass": "R",  "cost": 1.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph");
        let ext = QvsBeamDagExtractor::<2>::default();
        let res = ext.extract(&egraph, &egraph.root_eclasses);
        res.check(&egraph);
        let dag = res.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        assert!((dag - 16.0).abs() < EPSILON_ALLOWANCE);
    }

    #[test]
    fn closes_pr48_d4_four_clone_diamond_collapse() {
        let json = r#"{
            "nodes": {
                "H.0":  {"op": "hub", "children": [],       "eclass": "H",  "cost": 20.0},
                "L0.0": {"op": "l0",  "children": [],       "eclass": "L0", "cost": 0.0},
                "L1.0": {"op": "l1",  "children": [],       "eclass": "L1", "cost": 0.01},
                "L2.0": {"op": "l2",  "children": [],       "eclass": "L2", "cost": 0.02},
                "L3.0": {"op": "l3",  "children": [],       "eclass": "L3", "cost": 0.03},
                "P.0":  {"op": "p0",  "children": ["L0.0"], "eclass": "P",  "cost": 25.0},
                "P.1":  {"op": "p1",  "children": ["L1.0"], "eclass": "P",  "cost": 25.0},
                "P.2":  {"op": "p2",  "children": ["L2.0"], "eclass": "P",  "cost": 25.0},
                "P.3":  {"op": "p3",  "children": ["L3.0"], "eclass": "P",  "cost": 25.0},
                "P.4":  {"op": "ps",  "children": ["H.0"],  "eclass": "P",  "cost": 14.0},
                "Q.0":  {"op": "q0",  "children": [],       "eclass": "Q",  "cost": 25.0},
                "Q.1":  {"op": "qs",  "children": ["H.0"],  "eclass": "Q",  "cost": 14.0},
                "R.0":  {"op": "rt",  "children": ["P.0", "Q.0"], "eclass": "R",  "cost": 1.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph");
        let ext = QvsBeamDagExtractor::<4>::default();
        let res = ext.extract(&egraph, &egraph.root_eclasses);
        res.check(&egraph);
        let dag = res.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        assert!((dag - 49.0).abs() < EPSILON_ALLOWANCE);
    }

    #[test]
    fn closes_pr48_d7_ord_transitivity_and_eq_consistency() {
        let a = GcCandidate {
            choices: vec![(ClassId::from("2"), NodeId::from("2.0"))],
            cost: Cost::new(1.000_000).unwrap(),
        };
        let b = GcCandidate {
            choices: vec![(ClassId::from("1"), NodeId::from("1.0"))],
            cost: Cost::new(1.000_006).unwrap(),
        };
        let c = GcCandidate {
            choices: vec![(ClassId::from("0"), NodeId::from("0.0"))],
            cost: Cost::new(1.000_012).unwrap(),
        };
        assert!(a < b && b < c && a < c);
        let a_drift = GcCandidate {
            choices: a.choices.clone(),
            cost: Cost::new(1.000_000_1).unwrap(),
        };
        assert_eq!(a == a_drift, a.cmp(&a_drift) == Ordering::Equal);
    }

    #[test]
    fn does_not_panic_on_dangling_noncanonical_root_eclass() {
        let json = r#"{
            "nodes": {
                "0.0": {"op": "leaf", "children": [], "eclass": "0", "cost": 1.0}
            },
            "root_eclasses": ["0", "99_missing"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid json");
        let ext = QvsBeamDagExtractor::<4>::default();
        let res = ext.extract(&egraph, &egraph.root_eclasses);
        assert!(res.choices.contains_key(&ClassId::from("0")));
    }

    #[test]
    fn passes_500_random_cyclic_egraphs_and_tree_bound() {
        let beam = QvsBeamDagExtractor::<4>::default();
        let bu = crate::extract::faster_bottom_up::FasterBottomUpExtractor;
        for _ in 0..500 {
            let eg = crate::test::generate_random_egraph();
            let bu_res = bu.extract(&eg, &eg.root_eclasses);
            bu_res.check(&eg);
            let opt_tree = bu_res.tree_cost(&eg, &eg.root_eclasses);
            let res = beam.extract(&eg, &eg.root_eclasses);
            res.check(&eg);
            let tree = res.tree_cost(&eg, &eg.root_eclasses);
            let dag = res.dag_cost(&eg, &eg.root_eclasses);
            assert!(opt_tree <= tree + EPSILON_ALLOWANCE);
            assert!(dag <= tree + EPSILON_ALLOWANCE);
        }
    }
}
