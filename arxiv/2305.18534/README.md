# Actis: A Strictly Local Union-Find Decoder (`arXiv:2305.18534`)

## Source & Attribution

- **Title**: *Actis: A Strictly Local Union-Find Decoder*
- **Author(s)**: Tim Chan, Simon C. Benjamin
- **Copyright**: Copyright © 2023 Tim Chan, Simon C. Benjamin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.18534 (`arXiv:2305.18534`); DOI: https://doi.org/10.22331/q-2023-11-14-1183
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, lemmas, propositions, algorithms, correctness proofs, and combinatorial/asymptotic runtime scaling results of Tim Chan and Simon C. Benjamin, *Actis: A Strictly Local Union-Find Decoder* (`arXiv:2305.18534`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

All declarations live inside `namespace Papers.arxiv_2305_18534` and are re-exported by [Papers/arxiv_2305_18534.lean](Papers/arxiv_2305_18534/). Empirical Monte Carlo runtime plots and fitted log–log exponents in Section 5 (Table 1 and Figures 10–12) are experimental data rather than mathematical theorems; the analytical countdown-reset peak formula `max 3 (4 * r - 1)` in Section 5 and the `O(d^2) ≤ O(N)` staging/signalling overhead bounds in Section 4.3 are formalized in full.

## Module Structure

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2305_18534/Defs.lean) | `bigSymmDiff`, `DecodingGraph`, `syndrome` (`eq:syndrome_definition`), `n`-error distributivity (`eq:syndrome_of_n_errors`, `eq:syndrome_of_2_errors`), `IndexedDecodingGraph`, `LocalDecodingGraph`, concrete 2D and 3D surface codes (Figures 1 and 2). |
| [SurfaceCode.lean](Papers/arxiv_2305_18534/SurfaceCode.lean) | Lemma 1 (`lem:leftover`, Appendix A), 3D faulty-measurement difference sheets (`eq:2D_sheet`, `eq:2D_difference_sheet`), Lemma 2 (`lem:cluster_activity`), and Appendix B. |
| [AlmostLocalUF.lean](Papers/arxiv_2305_18534/AlmostLocalUF.lean) | Algorithms 1–4 (`advanceAlmostLocalController`, `stepGrowing`, `stepMerging`, `stepPresyncing`, `stepSyncing`, `stepBurning`, `stepPeeling`, `alufStep`), `PointerValid`, and `AnyonParityValid`. |
| [SyndromeValidation.lean](Papers/arxiv_2305_18534/SyndromeValidation.lean) | Merging/syncing quiescence, termination bounds (`≤ 2 N`, `≤ N`), activity-flag correctness, and `≤ 2 D` (`≤ d` on 2D/3D surface codes) growth-round bounds. |
| [BurningPeeling.lean](Papers/arxiv_2305_18534/BurningPeeling.lean) | 1-timestep spanning-forest extraction (`burning_is_spanning_forest`) and parallel syndrome-conserving peeling correctness (`peeling_quiescent_correct`) and `≤ N` termination (`peeling_terminates`). |
| [ALUFCorrectness.lean](Papers/arxiv_2305_18534/ALUFCorrectness.lean) | End-to-end ALUF decoding correctness on general decoding graphs (`aluf_decodes_correctly`) and 2D/3D surface codes (`aluf_surfaceCode2D_decodes_correctly`, `aluf_surfaceCode3D_decodes_correctly`). |
| [Doppler.lean](Papers/arxiv_2305_18534/Doppler.lean) | Algorithms 5–6 (`advanceLocalController`, `slufStep`), Proposition 1 (`prop:doppler`, Doppler effect: `doppler_effect_general`, `doppler_effect_merging`, `doppler_effect_syncing`, `doppler_effect_peeling`), and controller countdown safety and termination (`controller_countdown_safe`, `controller_countdown_terminates`). |
| [StrictlyLocalUF.lean](Papers/arxiv_2305_18534/StrictlyLocalUF.lean) | Staging Synchronization Theorem (`sluf_staging_sync`) and end-to-end SLUF (Actis) decoding correctness on general local decoding graphs (`sluf_decodes_correctly`) and 2D/3D surface codes (`sluf_surfaceCode2D_decodes_correctly`, `sluf_surfaceCode3D_decodes_correctly`). |
| [RuntimeScaling.lean](Papers/arxiv_2305_18534/RuntimeScaling.lean) | Section 4.3 `O(d^2) ≤ O(N)` staging/signalling overhead bounds (`sluf_staging_signalling_overhead_2D`, `sluf_staging_signalling_overhead_3D`) and Section 5 countdown-reset peak formula (`countdown_resets_eq`, `countdown_resets_small`). |
| [Witnesses.lean](Papers/arxiv_2305_18534/Witnesses.lean) | Unconditional non-degenerate intended-domain witnesses on `surfaceCode2D 5`, `surfaceCode3D 3 3`, and `surfaceCode2DLocal 3`. |

## Paper-to-Lean Mapping

| Paper Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2305_18534.*`) | Module |
| :--- | :--- | :--- |
| Syndrome definition (`eq:syndrome_definition`, L317) | `DecodingGraph.syndrome`, `DecodingGraph.mem_syndrome_iff` | [Defs.lean](Papers/arxiv_2305_18534/Defs.lean) |
| 2D & 3D surface codes (Secs. 2.1.1–2.1.2, Figs. 1–2) | `surfaceCode2D`, `surfaceCode2DLocal`, `surfaceCode3D`, `surfaceCode3DLocal` | [Defs.lean](Papers/arxiv_2305_18534/Defs.lean) |
| Appendix A Lemma (`eq:syndrome_of_n_errors`, `eq:syndrome_of_2_errors`, L1753–1769) | `DecodingGraph.syndrome_symmDiff`, `DecodingGraph.syndrome_bigSymmDiff`, `DecodingGraph.syndrome_bigSymmDiff_finset` | [Defs.lean](Papers/arxiv_2305_18534/Defs.lean) |
| Lemma 1 (`lem:leftover`, L340; Appendix A, L1747–1809) | `IsLeftoverDecomp`, `leftover_decomposition`, `surfaceCode2D_leftover_decomposition`, `surfaceCode3D_leftover_decomposition` | [SurfaceCode.lean](Papers/arxiv_2305_18534/SurfaceCode.lean) |
| Faulty measurements (`eq:2D_sheet`, `eq:2D_difference_sheet`, L416–427) | `cumulativeSheet`, `differenceSheet`, `differenceSheet_eq`, `syndrome_surfaceCode3D_eq_differenceSheets` | [SurfaceCode.lean](Papers/arxiv_2305_18534/SurfaceCode.lean) |
| Lemma 2 (`lem:cluster_activity`, L573) & Appendix B (`eq:inactive_def`, L1814–1862) | `ClusterInactive`, `ClusterActive`, `cluster_inactive_iff`, `cluster_active_iff`, `cluster_active_iff_finset` | [SurfaceCode.lean](Papers/arxiv_2305_18534/SurfaceCode.lean) |
| Algorithm 1 (`alg:controller_advance`, L928) & Algorithm 2 (`alg:node_advance`, L983) | `advanceAlmostLocalController`, `stepGrowing`, `stepMerging`, `stepPresyncing`, `stepSyncing`, `alufStep` | [AlmostLocalUF.lean](Papers/arxiv_2305_18534/AlmostLocalUF.lean) |
| Algorithm 3 (`alg:burning`, L1149) & Algorithm 4 (`alg:peeling`, L1178) | `stepBurning`, `stepPeeling`, `burning_is_spanning_forest`, `peeling_quiescent_correct`, `peeling_terminates` | [AlmostLocalUF.lean](Papers/arxiv_2305_18534/AlmostLocalUF.lean), [BurningPeeling.lean](Papers/arxiv_2305_18534/BurningPeeling.lean) |
| Syndrome validation correctness & `≤ 2 D` (`≤ d`) growth rounds (Sec. 3.2) | `merging_quiescent_correct`, `merging_terminates`, `syncing_terminates`, `presyncing_syncing_correct`, `syndromeValidation_growth_rounds_le`, `surfaceCode2D_growth_rounds_le`, `surfaceCode3D_growth_rounds_le` | [SyndromeValidation.lean](Papers/arxiv_2305_18534/SyndromeValidation.lean) |
| End-to-end ALUF decoding correctness (Sec. 3) | `aluf_decodes_correctly`, `aluf_surfaceCode2D_decodes_correctly`, `aluf_surfaceCode3D_decodes_correctly` | [ALUFCorrectness.lean](Papers/arxiv_2305_18534/ALUFCorrectness.lean) |
| Algorithm 5 (`alg:controller_advance_strictly_local`, L1320) & Algorithm 6 (`alg:wrappers`, L1433) | `SLUFState`, `slufInit`, `advanceLocalController`, `slufStep` | [Doppler.lean](Papers/arxiv_2305_18534/Doppler.lean) |
| Proposition 1 — Doppler effect (`prop:doppler`, L1389) | `controllerSeesBusy`, `doppler_effect_general`, `doppler_effect_merging`, `doppler_effect_syncing`, `doppler_effect_peeling`, `controller_countdown_safe`, `controller_countdown_terminates` | [Doppler.lean](Papers/arxiv_2305_18534/Doppler.lean) |
| Staging synchronization & end-to-end SLUF decoding correctness (Sec. 4) | `sluf_staging_sync`, `sluf_decodes_correctly`, `sluf_surfaceCode2D_decodes_correctly`, `sluf_surfaceCode3D_decodes_correctly` | [StrictlyLocalUF.lean](Papers/arxiv_2305_18534/StrictlyLocalUF.lean) |
| Worst-case staging/signalling overhead (`sec:runtime_scaling2`, L1493–1504) | `sluf_staging_signalling_overhead_2D`, `sluf_staging_signalling_overhead_3D` | [RuntimeScaling.lean](Papers/arxiv_2305_18534/RuntimeScaling.lean) |
| Countdown-reset peak formula (`sec:runtime_data`, L1592–1601) | `svCountdownResets`, `countdown_resets_eq`, `countdown_resets_small` | [RuntimeScaling.lean](Papers/arxiv_2305_18534/RuntimeScaling.lean) |
| Non-degenerate intended-domain witnesses (Figs. 1–2, Lemma 1, Lemma 2, Prop. 1) | `witness_surfaceCode2D_5_nontrivial_decode`, `witness_surfaceCode2D_5_leftover_cycle`, `witness_surfaceCode2D_5_cluster_activity`, `witness_surfaceCode3D_3_3_spacetime_decode`, `witness_doppler_effect_merging_2D` | [Witnesses.lean](Papers/arxiv_2305_18534/Witnesses.lean) |
