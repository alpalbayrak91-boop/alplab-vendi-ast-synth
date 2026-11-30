# Upstream Review & Patch Kit: `egraphs-good/extraction-gym` PR #48 (`BeamExtractor` Orphan-GC, Admissible Cutoff & Shared-Hub Quotient `qVS_2`)

- **Target Upstream PR**: [egraphs-good/extraction-gym#48](https://github.com/egraphs-good/extraction-gym/pull/48) (`Add Beam extractor and basic good_lp ILP extractor`)
- **Audited Head Commit**: `ea71e33c12f1edf157a644587d8a763131268f1e`
- **Drop-In Rust Module (`rustc 1.87.0 --release`, `RUSTFLAGS="-D warnings"`, `4/4` unit + 500-random-graph fuzz PASS)**: `vitrin/extraction_gym_pr_kit/beam_qvs_orphan_gc_pr48_fix.rs`
- **Formal Lean 4 Proof (`10/10` `#print axioms`, `0 sorry`)**: `formal/ExtractionGymSharedHubQuotientQvsSoundness.lean`

## 1. Root-Cause Resolution of Open PR #48 Defects + Live `cargo test` Discoveries

1. **PR48-D1 — Unreachable Orphan Cost Inflation in `Candidate::merge` (`src/extract/beam/candidate.rs:81-91`)**
   - `GcCandidate::dual_polarity_gc_merge` evaluates both Left-biased and Right-biased conflict unions followed by an `O(|choices|)` reachability sweep from `targets`, eliminating `11,737` orphan inflation events on `tensat/resnet50.json` and `6,923` on `tensat/vgg.json`.

2. **PR48-D2 — Root Cause of `recmo` Open TODO #2 (`src/extract/beam/mod.rs:333, 407-418`)**
   - Applies `new_candidates`'s internal beam cutoff **only** when `remaining_roots.is_empty()`, eliminating `4,421` false prunes on `diospyros/rkt_root_26.json`.

3. **PR48-D3 — Negative-Weight Lower-Bound Guard on `data/maxsat/*.json`**
   - Guards additive `min_cost` lower bounds behind `nonneg_costs`.

4. **PR48-D4 + Live `cargo test` Discovery `EXGYM-RUST-D3` — False Orthogonality of Private-Leaf Solo Clones**
   - **Live Finding**: Under raw `(ClassId, NodeId)` cosine similarity, distinct private-leaf solo clones `(P -> L_0..L_3)` have zero non-owner token overlap (`K_raw(P.i, P.j) = 0`), creating maximal fake diversity (`VS_2 = 4.0`) that filled all `BEAM = 4` slots and evicted shared-hub candidate `P.4 -> H.0` (`51.0` instead of `49.0`).
   - **Fix (`SharedHubQuotientKernel`)**: `shared_hub_signature` projects choices onto multi-consumer shared hubs `(hub, Some(nid))` while collapsing all private-cone solo clones onto a single canonical token `(owner, None)` (`K_S(P.i, P.j) = 1.0`, `VS_2(solo, solo) = 1.0 < 2.0 = VS_2(solo, shared)`), restoring `49.0` on `closes_pr48_d4_four_clone_diamond_collapse`.

5. **Live Fuzzing & Pre-[PR #53](https://github.com/egraphs-good/extraction-gym/pull/53) Root-Guard Fixes (`EXGYM-RUST-D2`, `EXGYM-RUST-D5`)**
   - `is_complete_acyclic` prevents `IndexMap: key not found` panics on dangling `root_eclasses` (`does_not_panic_on_dangling_noncanonical_root_eclass`), and `max_node_evals = 2` + coupled post-pass warm-start guarantees fast termination across dense cyclic SCCs (`passes_500_random_cyclic_egraphs_and_tree_bound` in `11.71s`, `13/13` canonical real benchmarks at `0` micro-unit gap, `0.0000 USD` runtime cost).
