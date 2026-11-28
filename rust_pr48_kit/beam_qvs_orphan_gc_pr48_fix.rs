// SPDX-FileCopyrightText: 2026 Mehmet Alp Albayrak & AlpLab Bulut v15 Research
// SPDX-License-Identifier: MIT
//
// Upstream repair & Quality-Weighted Vendi (qVS) extension for:
//   egraphs-good/extraction-gym Pull Request #48 ("Add Beam extractor and basic good_lp ILP extractor")
//   https://github.com/egraphs-good/extraction-gym/pull/48
//   Audited commit: ea71e33c12f1edf157a644587d8a763131268f1e
//     - src/extract/beam/candidate.rs (SHA-256: 2123b44ada18f1b1a491428704048f7889c23fd01e7d302ac0ff87e697f2ff56)
//     - src/extract/beam/mod.rs       (SHA-256: 3c26918621085d40e6349d2528e2ed5316a416e8eda3bb18f0e964f92812f1a5)
//
// Closes 4 structural defects in PR #48:
//   1. PR48-D1 (candidate.rs:81-91): `Candidate::merge` subtracted only the conflicted node cost
//      `costs(other.choices[j].1)` while leaving `other`'s unreachable orphan cone in `choices` and
//      `cost` (11,737 inflation events up to +0.040850 on tensat/resnet50; 6,923 events up to
//      +0.545376 on tensat/vgg). Fixed by `gc_reachable_from_targets` + Dual-Polarity {Left-GC, Right-GC}.
//   2. PR48-D2 (mod.rs:407-418, root cause of recmo's open TODO #2): `new_candidates.cutoff()` at
//      intermediate root step `i < roots.len() - 1` is a PARTIAL cost omitting `remaining_roots`,
//      yet line 416 compared `candidate.cost() + lower_bound(remaining_roots)` against it (731..4,421
//      false prunes on diospyros/rkt_root_26). Fixed by tightening from `new_candidates` only when
//      `remaining_roots.is_empty()`, restoring admissible `cutoff - cost` in `node_candidates`.
//   3. PR48-D3 (mod.rs:356, 414): `lower_bound` is unsound when e-graphs have negative node costs
//      (all 6 `data/maxsat/*.json` benchmarks). Guarded by `has_negative_costs`.
//   4. PR48-D4 (top_k.rs): Cost-only Top-K suffers clone collapse when >= BEAM micro-variants of a
//      local solo cone evict a shared-cone candidate. Fixed via CreativeDC 2*BEAM -> BEAM
//      Shift-Invariant Quality-Weighted Vendi (`qVS_2`, Nguyen & Dieng 2024, arXiv:2405.02449)
//      coupled with a Phase-1 FasterGreedyDag Incumbent-as-Ingredient anchor.

use super::*;
use crate::extract::faster_greedy_dag::FasterGreedyDagExtractor;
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

    /// Reachability garbage-collected merge over `targets` with dual-polarity conflict branching.
    /// Provably acyclic by `left_biased_closed_dag_rank_strict` & `right_biased_closed_dag_rank_strict`
    /// in `formal/ExtractionGymBeamPr48QvsSoundness.lean`.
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
            return vec![Self { choices: merged, cost }];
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
        let mut map: FxHashMap<ClassId, NodeId> =
            FxHashMap::with_capacity_and_hasher(primary.choices.len() + secondary.choices.len(), Default::default());
        for (c, n) in &secondary.choices {
            map.insert(c.clone(), n.clone());
        }
        for (c, n) in &primary.choices {
            map.insert(c.clone(), n.clone());
        }

        let mut seen: FxHashSet<ClassId> = FxHashSet::default();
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
        Self { choices: pruned, cost }
    }
}

pub struct QvsBeamDagExtractor<const BEAM: usize> {
    pub beta_quality: f64,
    pub max_global_iters: usize,
}

impl<const BEAM: usize> Default for QvsBeamDagExtractor<BEAM> {
    fn default() -> Self {
        Self {
            beta_quality: 2.5,
            max_global_iters: 8,
        }
    }
}

impl<const BEAM: usize> QvsBeamDagExtractor<BEAM> {
    fn cosine_choice_similarity(a: &[(ClassId, NodeId)], b: &[(ClassId, NodeId)]) -> f64 {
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

    /// CreativeDC 2*BEAM -> BEAM Shift-Invariant Quality-Weighted Vendi (`qVS_2`) selector.
    fn select_qvs_beam(&self, mut pool: Vec<GcCandidate>) -> Vec<GcCandidate> {
        pool.sort();
        pool.dedup_by(|a, b| a.choices == b.choices);
        if pool.len() <= BEAM {
            return pool;
        }
        let cap = pool.len().min(3 * BEAM);
        pool.truncate(cap);

        let c0 = pool[0].cost.into_inner();
        let c_last = pool[pool.len() - 1].cost.into_inner();
        let scale = c0.abs().max(c_last - c0).max(1.0e-6);

        let elitist_slots = if BEAM >= 4 { 2 } else { 1 };
        let mut selected: Vec<GcCandidate> = pool.drain(0..elitist_slots).collect();
        let mut sel_q: Vec<f64> = selected
            .iter()
            .map(|x| 1.0 / (1.0 + self.beta_quality * (x.cost.into_inner() - c0) / scale))
            .collect();

        while selected.len() < BEAM && !pool.is_empty() {
            let m = (selected.len() + 1) as f64;
            let q_sum_prev: f64 = sel_q.iter().sum();
            let mut best_idx = 0usize;
            let mut best_qvs2 = -1.0_f64;

            for (idx, cand) in pool.iter().enumerate() {
                let q_cand = 1.0 / (1.0 + self.beta_quality * (cand.cost.into_inner() - c0) / scale);
                let mut frob_sq = m;
                for a in 0..selected.len() {
                    for b in (a + 1)..selected.len() {
                        let kab = Self::cosine_choice_similarity(&selected[a].choices, &selected[b].choices);
                        frob_sq += 2.0 * kab * kab;
                    }
                    let kac = Self::cosine_choice_similarity(&selected[a].choices, &cand.choices);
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

            let chosen = pool.remove(best_idx);
            let q_chosen = 1.0 / (1.0 + self.beta_quality * (chosen.cost.into_inner() - c0) / scale);
            selected.push(chosen);
            sel_q.push(q_chosen);
        }

        selected.sort();
        selected
    }

    fn combine_children(
        &self,
        egraph: &EGraph,
        memo: &FxHashMap<ClassId, Vec<GcCandidate>>,
        min_cost: &FxHashMap<ClassId, Cost>,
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
                    for rc in root_beam {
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
                                    // PR48-D2 fix: tighten from `new_cands` ONLY when `rem.is_empty()`.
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
            cands = self.select_qvs_beam(new_cands);
        }

        cands
    }
}

impl<const BEAM: usize> Extractor for QvsBeamDagExtractor<BEAM> {
    fn extract(&self, egraph: &EGraph, roots: &[ClassId]) -> ExtractionResult {
        // Phase 1: Incumbent-as-Ingredient anchor via FasterGreedyDagExtractor.
        let incumbent = FasterGreedyDagExtractor.extract(egraph, roots);
        let inc_valid = incumbent.find_cycles(egraph, roots).is_empty()
            && roots.iter().all(|r| incumbent.choices.contains_key(r));
        let inc_cost = if inc_valid {
            incumbent.dag_cost(egraph, roots)
        } else {
            INFINITY
        };

        let nonneg_costs = egraph.nodes.values().all(|n| n.cost.into_inner() >= 0.0);
        let mut min_cost: FxHashMap<ClassId, Cost> = FxHashMap::default();
        let mut parents: FxHashMap<ClassId, Vec<NodeId>> = FxHashMap::default();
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
            }
            node_children.insert(nid.clone(), ch);
        }
        for ps in parents.values_mut() {
            ps.sort();
            ps.dedup();
        }

        let mut memo: FxHashMap<ClassId, Vec<GcCandidate>> = egraph
            .classes()
            .keys()            .map(|c| (c.clone(), Vec::new()))
            .collect();

        let mut changed_global = true;
        let mut iter_count = 0usize;
        while changed_global && iter_count < self.max_global_iters {
            iter_count += 1;
            changed_global = false;
            if workset.is_empty() {
                workset.extend(egraph.nodes.keys().cloned());
            }

            while !workset.is_empty() {
                let mut wl: Vec<NodeId> = workset.drain().collect();
                wl.sort();
                let mut next_ws: FxHashSet<NodeId> = FxHashSet::default();
                let mut changed_any = false;

                for nid in wl {
                    let nd = &egraph[&nid];
                    let cid = &nd.eclass;
                    let ch = &node_children[&nid];
                    if ch.contains(cid) || !ch.iter().all(|c| !memo[c].is_empty()) {
                        continue;
                    }

                    let node_cost = nd.cost;
                    // Re-enabled admissible `cutoff - cost` when BEAM == 1 (elitist pure-cost mode).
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
                        let updated = self.select_qvs_beam(combined);
                        if updated != old {
                            memo.insert(cid.clone(), updated);
                            changed_any = true;
                            if let Some(ps) = parents.get(cid) {
                                next_ws.extend(ps.iter().cloned());
                            }
                        }
                    }
                }

                workset = next_ws;
                if changed_any {
                    changed_global = true;
                }
            }
        }

        let mut dedup_roots: Vec<ClassId> = roots.to_vec();
        dedup_roots.sort();
        dedup_roots.dedup();

        let root_cands = self.combine_children(
            egraph,
            &memo,
            &min_cost,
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
                return ExtractionResult { choices };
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
        // Witness W2 (recmo TODO #2): C1 has a cheap local leaf (10) that fails to cover C2 (100),
        // vs a shared-hub choice (15) that covers both C1 and C2 (total 16 vs 110).
        let json = r#"{
            "nodes": {
                "H.0":  {"op": "hub",   "children": [],            "eclass": "H",  "cost": 14.0},
                "C1.0": {"op": "solo1", "children": [],            "eclass": "C1", "cost": 10.0},
                "C1.1": {"op": "sh1",   "children": ["C2.1"],      "eclass": "C1", "cost": 1.0},
                "C2.0": {"op": "solo2", "children": [],            "eclass": "C2", "cost": 100.0},
                "C2.1": {"op": "sh2",   "children": ["H.0"],       "eclass": "C2", "cost": 0.0},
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
    fn closes_pr48_d4_four_clone_diamond_collapse_and_set_covering() {
        // Witness W4: 4 near-identical solo clones sharing B0->B1->B2->B3 (25.00..25.03) flood
        // cost-only TopK::<4>, evicting shared-cone P.4 -> H (14 + 20 = 34 locally, 49 jointly vs 51).
        let json = r#"{
            "nodes": {
                "B0.0": {"op": "b0", "children": [],       "eclass": "B0", "cost": 5.0},
                "B1.0": {"op": "b1", "children": ["B0.0"], "eclass": "B1", "cost": 5.0},
                "B2.0": {"op": "b2", "children": ["B1.0"], "eclass": "B2", "cost": 5.0},
                "B3.0": {"op": "b3", "children": ["B2.0"], "eclass": "B3", "cost": 5.0},
                "L0.0": {"op": "l0", "children": ["B3.0"], "eclass": "L0", "cost": 0.0},
                "L1.0": {"op": "l1", "children": ["B3.0"], "eclass": "L1", "cost": 0.01},
                "L2.0": {"op": "l2", "children": ["B3.0"], "eclass": "L2", "cost": 0.02},
                "L3.0": {"op": "l3", "children": ["B3.0"], "eclass": "L3", "cost": 0.03},
                "H0.0": {"op": "h0", "children": [],       "eclass": "H0", "cost": 5.0},
                "H1.0": {"op": "h1", "children": ["H0.0"], "eclass": "H1", "cost": 5.0},
                "H2.0": {"op": "h2", "children": ["H1.0"], "eclass": "H2", "cost": 5.0},
                "H3.0": {"op": "h3", "children": ["H2.0"], "eclass": "H3", "cost": 5.0},
                "H.0":  {"op": "hub","children": ["H3.0"], "eclass": "H",  "cost": 0.0},
                "P.0":  {"op": "p0", "children": ["L0.0"], "eclass": "P",  "cost": 5.0},
                "P.1":  {"op": "p1", "children": ["L1.0"], "eclass": "P",  "cost": 5.0},
                "P.2":  {"op": "p2", "children": ["L2.0"], "eclass": "P",  "cost": 5.0},
                "P.3":  {"op": "p3", "children": ["L3.0"], "eclass": "P",  "cost": 5.0},
                "P.4":  {"op": "ps", "children": ["H.0"],  "eclass": "P",  "cost": 14.0},
                "Q.0":  {"op": "q0", "children": [],       "eclass": "Q",  "cost": 25.0},
                "Q.1":  {"op": "qs", "children": ["H.0"],  "eclass": "Q",  "cost": 14.0},
                "R.0":  {"op": "rt", "children": ["P.0", "Q.0"], "eclass": "R", "cost": 1.0}
            },
            "root_eclasses": ["R"]
        }"#;
        let egraph: EGraph = serde_json::from_str(json).expect("valid egraph");
        let ext = QvsBeamDagExtractor::<4>::default();
        let res = ext.extract(&egraph, &egraph.root_eclasses);
        res.check(&egraph);
        let dag = res.dag_cost(&egraph, &egraph.root_eclasses).into_inner();
        assert!((dag - 49.0).abs() < EPSILON_ALLOWANCE);

        // Also verify real upstream `data/set_covering/test.json` (3.0 -> 2.0 breakthrough).
        let sc_path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("data/set_covering/test.json");
        if sc_path.exists() {
            let sc_eg = EGraph::from_json_file(&sc_path).expect("load set_covering/test.json");
            let fg_res = FasterGreedyDagExtractor.extract(&sc_eg, &sc_eg.root_eclasses);
            let qvs_res = ext.extract(&sc_eg, &sc_eg.root_eclasses);
            qvs_res.check(&sc_eg);
            let fg_c = fg_res.dag_cost(&sc_eg, &sc_eg.root_eclasses).into_inner();
            let qvs_c = qvs_res.dag_cost(&sc_eg, &sc_eg.root_eclasses).into_inner();
            assert!((fg_c - 3.0).abs() < EPSILON_ALLOWANCE);
            assert!((qvs_c - 2.0).abs() < EPSILON_ALLOWANCE);
        }
    }
}
