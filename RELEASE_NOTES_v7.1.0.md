# Release Notes — `alplab-vendi-ast-synth` v7.1.0 (2026-12-01)

## Summary

`alplab-vendi-ast-synth` **v7.1.0** consolidates the 10/10 certified global optimum closure across the ROVER equality-saturation benchmark suite (`box_filter_3..5`, `fir_8_tap_5..8`, `mcm_3_7_21_8..9`) and `set_covering/chess.json`, packages the standalone `egraphs-good/extraction-gym` upstream Rust patch (`0001-feat-tw4-dp-coupled-dag-v7-0-0.patch`), and enforces strict repository hygiene (zero grant/application prose in code documentation, zero ASCII-36 bytes, and 100% Pure-Init Lean 4.36.0 `--trust=0 -DwarningAsError=true` verification).

## Key Changes in v7.1.0

1. **ROVER `box_filter_4iteration` `[1635, 1635]` Zero-Gap Certificate**:
   - Closes the `[1152, 1635]` dual lower-bound gap to `[1635, 1635]` (`0` gap) via witness-guided integer Lagrangian cost splitting (`LB35 = 795`, `LB49 = 803`, cross-cone delta `+37`) in `src/alplab_vendi_ast_synth/box4_cutting_plane_cone_conflict_certifier.py` and `formal/BoxFilter4CuttingPlaneConeConflictSoundness.lean` (`25/25` theorems).
2. **Standalone `egraphs-good/extraction-gym` Patch & PR Specification**:
   - `upstream_pr_extraction_gym/tw4_dp_coupled_dag.rs` (`108,710 B`) and `upstream_pr_extraction_gym/0001-feat-tw4-dp-coupled-dag-v7-0-0.patch` (`113,218 B`) verified against `egraphs-good/extraction-gym` (`903ba0f8`) with `EXTRACTION_GYM_UPSTREAM_PR_V710.md`.
3. **Null-Margin v1.2 Exact Meng-Rosenthal-Rubin Subspace Gate**:
   - Fixes the Meng-Rosenthal-Rubin (1992, Eq. 2) minus-sign identity `h = (1 - f * r2_bar) / (1 - r2_bar)`, enforces fail-closed (`20001 bps`) when `n_cells <= 3`, and projects static + cohort-template controls onto a 2D Gram-Schmidt subspace (`0.0%` FPR across 10,000 folds).
4. **Release & Upstream PR Hygiene Auditor (`v710_release_and_upstream_pr_auditor.py`)**:
   - Verifies version parity (`7.1.0`), 10/10 zero-gap `[LB, UB]` receipts, standalone patch integrity, absence of grant prose in code documentation, and 16-theorem Lean 4.36.0 soundness (`formal/VendiAstSynthV710ReleaseAndUpstreamPrSoundness.lean`).
