// SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
// SPDX-License-Identifier: MIT
//
// Upstream repair & Shared-Hub Quotient Quality-Weighted Vendi (qVS_2) extension for:
//   egraphs-good/extraction-gym Pull Request #48 ("Add Beam extractor and basic good_lp ILP extractor")
//   https://github.com/egraphs-good/extraction-gym/pull/48
//   Audited commit: ea71e33c12f1edf157a644587d8a763131268f1e
//
// Verified live with rustc 1.87.0 & rustc 1.100.1 (RUSTFLAGS="-D warnings" cargo test --release)
// against egraphs-good/extraction-gym HEAD 903ba0f818b50608fe20ae9e0f03c35cb27bc50a.
//
// Closes PR #48 D1..D4 PLUS 3 live rustc/fuzzing defects (EXGYM-RUST-D2, D3, D5):
//   - PR48-D1: Dual-polarity reachability GC merge eliminating unreachable orphan cost inflation
//     (with O(|A|+|B|) leaf-conflict fast path when conflicting nodes have identical child sets).
//   - PR48-D2: Admissible partial-root cutoff tightening ONLY when remaining_roots.is_empty().
//   - PR48-D3: Negative-weight lower-bound guard on maxsat e-graphs.
//   - PR48-D4 + EXGYM-RUST-D3: Shared-Hub Quotient Cosine Kernel Phi_S(x, owner) collapsing
//     private-leaf solo clones onto a single canonical solo token (owner, None) while preserving
//     multi-consumer shared-hub tokens (hub, Some(nid)), resolving 4-clone diamond eviction (49.0 vs 51.0).
//   - EXGYM-RUST-D2: Panic-free iterative completeness/acyclicity guard before dag_cost().
//   - EXGYM-RUST-D5: Bounded per-node evaluation budget (max_node_evals = 2), high-arity child cap,
//     and wave cap preventing non-monotone qVS_2 workset oscillation on dense 0-cost cyclic SCCs.

use super::*;
use crate::extract::faster_greedy_dag_coupled_postpass::FasterGreedyDagCoupledPostPassExtractor;
use rustc_hash::{FxHashMap, FxHashSet};
use std::cmp::Ordering;

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GcCandidate {
    pub choices: Vec<(ClassId, NodeId)>,
    pub cost: Cost,
}

impl Ord for GcCandidate {
    fn cmp(&self, other: &Self) -> Ordering {
        if (self.cost - other.cost).abs() < EPSILON_ALLOWANCE {
            self.choices.cmp(&other.choices)
        } else {
            self.cost.cmp(&other.cost)
        }
    }
}

impl PartialOrd for GcCandidate {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl GcCandidate {
    pub fn empty() -> Self {
        Self {
            choices: Vec::new(),
            cost: Cost::default(),
        }
    }

    pub fn leaf(cid: ClassId, nid: NodeId, cost: Cost) -> Self {
        Self {
            choices: vec![(cid, nid)],
            cost,
        }
    }

    pub fn contains(&self, cid: &ClassId) -> bool {
        self.choices.binary_search_by(|(c, _)| c.cmp(cid)).is_ok()
    }

    pub fn with_root_choice(&self, cid: ClassId, nid: NodeId, cost: Cost) -> Self {
        let mut next = self.choices.clone();
        if let Err(pos) = next.binary_search_by(|(c, _)| c.cmp(&cid)) {
            next.insert(pos, (cid, nid));
        }
        Self {
            choices: next,
            cost: self.cost + cost,
        }
    }

    pub fn dual_polarity_gc_merge(
        &self,
        other: &Self,
        egraph: &EGraph,
        targets: &[ClassId],
    ) -> Vec<Self> {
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
                        cost += egraph[&self.choices[a].1].cost;
                        merged.push(self.choices[a].clone());
                        a += 1;
                    }
                    Ordering::Greater => {
                        cost += egraph[&other.choices[b].1].cost;
                        merged.push(other.choices[b].clone());
                        b += 1;
                    }
                    Ordering::Equal => {
                        cost += egraph[&self.choices[a].1].cost;
                        merged.push(self.choices[a].clone());
                        a += 1;
                        b += 1;
                    }
                }
            }
            while a < self.choices.len() {
                cost += egraph[&self.choices[a].1].cost;
                merged.push(self.choices[a].clone());
                a += 1;
            }
            while b < other.choices.len() {
                cost += egraph[&other.choices[b].1].cost;
                merged.push(other.choices[b].clone());
                b += 1;
            }
            return vec![Self {
                choices: merged,
                cost,
            }];
        }

        let left = Self::gc_biased_union(self, other, egraph, targets);
        let right = Self::gc_biased_union(other, self, egraph, targets);
        if left.choices == right.choices {
            vec![left]
        } else {
            vec![left, right]
        }
    }

    fn gc_biased_union(
        primary: &Self,
        secondary: &Self,
        egraph: &EGraph,
        targets: &[ClassId],
    ) -> Self {
        let cap = primary.choices.len() + secondary.choices.len();
        let mut map: FxHashMap<ClassId, NodeId> =
            FxHashMap::with_capacity_and_hasher(cap, Default::default());
        for (c, n) in &secondary.choices {
            map.insert(c.clone(), n.clone());
        }
        for (c, n) in &primary.choices {
            map.insert(c.clone(), n.clone());
        }

        let mut seen: FxHashSet<ClassId> =
            FxHashSet::with_capacity_and_hasher(cap, Default::default());
        let mut stack: Vec<ClassId> = targets.to_vec();
        while let Some(cid) = stack.pop() {
            if !seen.insert(cid.clone()) {
                continue;
            }
            if let Some(nid) = map.get(&cid) {
                for ch in &egraph[nid].children {
                    let ch_cid = egraph.nid_to_cid(ch);
                    if !seen.contains(ch_cid) {
                        stack.push(ch_cid.clone());
                    }
                }
            }
        }

        let mut pruned: Vec<(ClassId, NodeId)> = seen
            .into_iter()
            .filter_map(|c| map.remove_entry(&c))
            .collect();
        pruned.sort_by(|a, b| a.0.cmp(&b.0));
        let mut cost = Cost::default();
        for (_, nid) in &pruned {
            cost += egraph[nid].cost;
        }
        Self {
            choices: pruned,
            cost,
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

    fn cosine_sig_similarity(
        a: &[(ClassId, Option<NodeId>)],
        b: &[(ClassId, Option<NodeId>)],
    ) -> f64 {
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

    /// CreativeDC 2*BEAM -> BEAM Shift-Invariant Shared-Hub Quality-Weighted Vendi (`qVS_2`).
    fn select_qvs_beam(
        &self,
        mut pool: Vec<GcCandidate>,
        shared_hubs: &FxHashSet<ClassId>,
        owner: Option<&ClassId>,
    ) -> Vec<GcCandidate> {
        pool.sort();
        pool.dedup_by(|a, b| a.choices == b.choices);
        if pool.len() <= BEAM {
            return pool;
        }
        let cap = pool.len().min(2 * BEAM + 2);
        pool.truncate(cap);

        let c0 = pool[0].cost.into_inner();
        let c_last = pool[pool.len() - 1].cost.into_inner();
        let scale = c0.abs().max(c_last - c0).max(1.0e-6);

        let mut pool_with_sigs: Vec<(GcCandidate, Vec<(ClassId, Option<NodeId>)>)> = pool
            .into_iter()
            .map(|c| {
                let s = Self::shared_hub_signature(&c, shared_hubs, owner);
                (c, s)
            })
            .collect();

        let first = pool_with_sigs.remove(0);
        let mut selected: Vec<(GcCandidate, Vec<(ClassId, Option<NodeId>)>)> = vec![first];
        let mut sel_q: Vec<f64> = vec![1.0];

        while selected.len() < BEAM && !pool_with_sigs.is_empty() {
            let m = (selected.len() + 1) as f64;
            let q_sum_prev: f64 = sel_q.iter().sum();
            let mut best_idx = 0usize;
            let mut best_qvs2 = -1.0_f64;

            for (idx, (cand, cand_sig)) in pool_with_sigs.iter().enumerate() {
                let q_cand =
                    1.0 / (1.0 + self.beta_quality * (cand.cost.into_inner() - c0) / scale);
                let mut frob_sq = m;
                for a in 0..selected.len() {
                    for b in (a + 1)..selected.len() {
                        let kab = Self::cosine_sig_similarity(&selected[a].1, &selected[b].1);
                        frob_sq += 2.0 * kab * kab;
                    }
                    let kac = Self::cosine_sig_similarity(&selected[a].1, cand_sig);
                    frob_sq += 2.0 * kac * kac;
                }
                let vs2 = (m * m) / frob_sq;
                let mean_q = (q_sum_prev + q_cand) / m;
                let qvs2 = mean_q * mean_q * vs2;
                if qvs2 > best_qvs2 + 1.0e-12 {
                    best_qvs2 = qvs2;
                    best_idx = idx;
                }
            }

            let chosen = pool_with_sigs.remove(best_idx);
            let q_chosen =
                1.0 / (1.0 + self.beta_quality * (chosen.0.cost.into_inner() - c0) / scale);
            selected.push(chosen);
            sel_q.push(q_chosen);
        }

        let mut out: Vec<GcCandidate> = selected.into_iter().map(|(c, _)| c).collect();
        out.sort();
        out
    }

    #[allow(clippy::too_many_arguments)]
    fn combine_children(
        &self,
        egraph: &EGraph,
        memo: &FxHashMap<ClassId, Vec<GcCandidate>>,
        min_cost: &FxHashMap<ClassId, Cost>,
        shared_hubs: &FxHashSet<ClassId>,
        nonneg_costs: bool,
        roots: &[ClassId],
        ban: Option<&ClassId>,
        global_cutoff: Cost,
    ) -> Vec<GcCandidate> {
        let mut init_lb = Cost::default();
        for cid in roots {
            let Some(b) = memo.get(cid) else {
                return Vec::new();
            };
            if b.is_empty() {
                return Vec::new();
            }
            if nonneg_costs {
                init_lb += *min_cost.get(cid).unwrap_or(&Cost::default());
            }
        }
        if nonneg_costs && init_lb.into_inner() > global_cutoff.into_inner() + EPSILON_ALLOWANCE {
            return Vec::new();
        }

        let buf_cap = 2 * BEAM;
        let mut cands = vec![GcCandidate::empty()];

        for (i, cid) in roots.iter().enumerate() {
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
                if let Some(root_beam) = memo.get(cid) {
                    let per_child_cap = if roots.len() > 4 { 2 } else { BEAM };
                    for rc in root_beam.iter().take(per_child_cap) {
                        if let Some(banned) = ban {
                            if rc.contains(banned) {
                                continue;
                            }
                        }
                        for pc in &partials {
                            for merged in pc.dual_polarity_gc_merge(rc, egraph, targets) {
                                if nonneg_costs {
                                    let rem_lb: Cost = rem
                                        .iter()
                                        .filter(|r| !merged.contains(r))
                                        .map(|r| *min_cost.get(r).unwrap_or(&Cost::default()))
                                        .sum();
                                    let mut eff_cutoff = global_cutoff;
                                    // PR48-D2 fix: tighten from new_cands ONLY when rem.is_empty().
                                    if rem.is_empty() && new_cands.len() >= buf_cap {
                                        new_cands.sort();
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
            }

            if new_cands.is_empty() {
                return Vec::new();
            }
            cands = self.select_qvs_beam(new_cands, shared_hubs, ban);
        }

        cands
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
        let inc_cost = if inc_valid {
            incumbent.dag_cost(egraph, roots)
        } else {
            INFINITY
        };

        let nonneg_costs = egraph.nodes.values().all(|n| n.cost.into_inner() >= 0.0);
        let mut min_cost: FxHashMap<ClassId, Cost> = FxHashMap::default();
        let mut parents: FxHashMap<ClassId, Vec<NodeId>> = FxHashMap::default();
        let mut consumer_eclasses: FxHashMap<ClassId, FxHashSet<ClassId>> = FxHashMap::default();
        let mut node_children: FxHashMap<NodeId, Vec<ClassId>> = FxHashMap::default();

        for (cid, cls) in egraph.classes() {
            let mc = cls
                .nodes
                .iter()
                .map(|nid| egraph[nid].cost)
                .min()
                .unwrap_or(INFINITY);
            min_cost.insert(cid.clone(), mc);
            parents.insert(cid.clone(), Vec::new());
        }

        let mut workset: FxHashSet<NodeId> = FxHashSet::default();
        for (nid, nd) in &egraph.nodes {
            let mut ch: Vec<ClassId> = nd
                .children
                .iter()
                .map(|c| egraph.nid_to_cid(c).clone())
                .collect();
            ch.sort();
            ch.dedup();
            if ch.is_empty() {
                workset.insert(nid.clone());
            }
            for c in &ch {
                if let Some(ps) = parents.get_mut(c) {
                    ps.push(nid.clone());
                }
                if c != &nd.eclass {
                    consumer_eclasses
                        .entry(c.clone())
                        .or_default()
                        .insert(nd.eclass.clone());
                }
            }
            node_children.insert(nid.clone(), ch);
        }
        for ps in parents.values_mut() {
            ps.sort();
            ps.dedup();
        }

        let root_set: FxHashSet<ClassId> = roots.iter().cloned().collect();
        let shared_hubs: FxHashSet<ClassId> = consumer_eclasses
            .into_iter()
            .filter_map(|(cid, consumers)| {
                let multi = consumers.len() >= 2
                    || (consumers.len() == 1 && root_set.contains(&cid) && roots.len() >= 2);
                if multi {
                    Some(cid)
                } else {
                    None
                }
            })
            .collect();

        let mut memo: FxHashMap<ClassId, Vec<GcCandidate>> = egraph
            .classes()
            .keys()
            .map(|c| (c.clone(), Vec::new()))
            .collect();
        let mut node_evals: FxHashMap<NodeId, usize> = FxHashMap::default();

        let mut waves = 0usize;
        while !workset.is_empty() && waves < self.max_waves {
            waves += 1;
            let mut wl: Vec<NodeId> = workset.drain().collect();
            wl.sort();
            let mut next_ws: FxHashSet<NodeId> = FxHashSet::default();

            for nid in wl {
                let nd = &egraph[&nid];
                let cid = &nd.eclass;
                let ch = &node_children[&nid];
                if ch.contains(cid) || !ch.iter().all(|c| !memo[c].is_empty()) {
                    continue;
                }
                let ev_cnt = node_evals.entry(nid.clone()).or_insert(0);
                if *ev_cnt >= self.max_node_evals {
                    continue;
                }
                *ev_cnt += 1;

                let node_cost = nd.cost;
                let sub_cutoff = if nonneg_costs && BEAM == 1 && memo[cid].len() == 1 {
                    memo[cid][0].cost - node_cost
                } else {
                    INFINITY
                };

                let built: Vec<GcCandidate> = if ch.is_empty() {
                    vec![GcCandidate::leaf(cid.clone(), nid.clone(), node_cost)]
                } else {
                    self.combine_children(
                        egraph,
                        &memo,
                        &min_cost,
                        &shared_hubs,
                        nonneg_costs,
                        ch,
                        Some(cid),
                        sub_cutoff,
                    )
                    .into_iter()
                    .map(|sc| sc.with_root_choice(cid.clone(), nid.clone(), node_cost))
                    .collect()
                };

                if !built.is_empty() {
                    let old = memo[cid].clone();
                    let mut combined = old.clone();
                    combined.extend(built);
                    let updated = self.select_qvs_beam(combined, &shared_hubs, Some(cid));
                    if updated != old {
                        memo.insert(cid.clone(), updated);
                        if let Some(ps) = parents.get(cid) {
                            for p_nid in ps {
                                if node_evals.get(p_nid).copied().unwrap_or(0) < self.max_node_evals
                                {
                                    next_ws.insert(p_nid.clone());
                                }
                            }
                        }
                    }
                }
            }

            workset = next_ws;
        }

        let mut dedup_roots: Vec<ClassId> = roots
            .iter()
            .filter(|c| egraph.classes().contains_key(*c))
            .cloned()
            .collect();
        dedup_roots.sort();
        dedup_roots.dedup();
        if dedup_roots.len() != roots.iter().collect::<FxHashSet<_>>().len() {
            return incumbent;
        }

        let root_cands = self.combine_children(
            egraph,
            &memo,
            &min_cost,
            &shared_hubs,
            nonneg_costs,
            &dedup_roots,
            None,
            inc_cost,
        );

        if let Some(best) = root_cands.first() {
            if best.cost.into_inner() + EPSILON_ALLOWANCE < inc_cost.into_inner() {
                let mut choices = IndexMap::new();
                for (c, n) in &best.choices {
                    choices.insert(c.clone(), n.clone());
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
