# Quantum Algorithm for Finding Minimum Values in a Quantum Random Access Memory (`arXiv:2301.05122`)

Lean 4 (`v4.36.0`) formalization of *Quantum algorithm for finding minimum values in a Quantum
Random Access Memory* (`arXiv:2301.05122`) by Anton S. Albino, Lucas Q. Galvão, Ethan Hansen,
Mauro Q. Nooblath Neto, and Clebson Cruz, verified under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Quantum algorithm for finding minimum values in a Quantum Random Access Memory*
- **Author(s)**: Anton S. Albino, Lucas Q. Galvão, Ethan Hansen, Mauro Q. Nooblath Neto, Clebson Cruz
- **Copyright**: Copyright © 2023 Anton S. Albino, Lucas Q. Galvão, Ethan Hansen, Mauro Q. Nooblath Neto, Clebson Cruz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.05122 (`arXiv:2301.05122v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Module Structure

All paper-specific declarations live under `namespace Papers.arxiv_2301_05122` and re-export via
`Papers/arxiv_2301_05122.lean`, building on upstream quantum query-complexity infrastructure in
`CslibFrontier` (`Cslib.Quantum.grover`, `Cslib.Quantum.orStage`, `Cslib.Quantum.valueOracle`,
`Cslib.Quantum.kthSmallest_involution_lower_bound`) and the general textbook module
`PaperLib.Computability.Quantum.MinimumSearch`:

1. **`Papers/arxiv_2301_05122/Defs.lean`** — *QRAM Registers, Synthesis Gates, and Full Circuit*:
   - Two-register `(n, m)`-qubit QRAM states `qramInitReg` (Equation (1)) and `qramLoadedReg`
     (Equation (2)), elementary multi-controlled NOT gates `mcxCellPerm` (Figure 2), reversible QRAM
     operator `qramRegUnitary`, and sentinel padding `padDatabase`.
   - Three-register `(n + m + 1)`-qubit minimum-search circuit states `qmsInitState` and
     `qmsLoadedState` (Algorithm 1, Steps 2–3), coherent QRAM lookup `qramUnitary`, open/closed
     control MSB-prefix gate `prefixPhaseGate` (Figures 3, 5, 6), address-register diffuser
     `qmsDiffuser` (Figure 1), complete QRAM-Grover step `qmsGroverStep`, isometric embedding
     `qmsEmbedGrover`, and address readout distribution `qmsAddrProb`.

2. **`Papers/arxiv_2301_05122/MinimumSearch.lean`** — *Section II: QRAM Minimum Search & Complexity*:
   - **QRAM state preparation and MCX synthesis**: `qramRegUnitary_qramInitReg` (Equation (2)),
     `qramRegUnitary_involutive`, `listProd_mcxCellPerm_apply` (Figure 2 block synthesis), and
     `minWord_padDatabase` (exact preservation of the minimum under `maxData` sentinel padding for
     any dataset size `1 ≤ K ≤ 2 ^ n`).
   - **Open-control synthesis, phase kickback, and circuit evolution**:
     `prefixFlipPerm_eq_conj_openControlMask` (Figures 3, 5, 6), `qmsPhaseKickback_embed`,
     `qmsDiffuser_embed`, `iterate_qmsGroverStep_qmsInitState`, and `sum_qmsAddrProb_prefix`
     (`sin²((2r + 1)θ)` probability formula).
   - **Zero-match stationarity, `O(√(N / t))` amplification, and Algorithm 1**:
     `qmsGroverStep_no_match` (zero rotation when no cell matches the queried prefix,
     `main.tex:218`), `qms_stage_amplification` (`O(√(2 ^ n / t))` queries per active bit stage with
     success probability `≥ max(1 - t / 2^n, 1 / 2)`), and `qms_algorithm_correctness` (`c`-stage
     adaptive QMS starting from a `c`-bit initial guess achieves success probability
     `≥ (1 - (9 / 16) ^ R) ^ c` in `4 * c * R * (⌊√(2^n)⌋ + 1)` oracle stages).
   - **Worked 5-item QRAM example (`[5, 4, 12, 10, 8]`, Figures 2–7)**: `exampleQram_minWord`,
     `exampleQram_iter1` (exact probability `1 / 2` on `|000⟩` and `1 / 2` on `|001⟩`),
     `exampleQram_iter2_no_rotation` (`1 / 8` uniform distribution on prefix `|00⟩`), and
     `exampleQram_iter3_4` (`25 / 32` after 1 step and `121 / 128` after 2 steps on `|001⟩`).
   - **Complexity bounds and Figure 8 crossovers**: `classical_min_query_lower_bound` (`N` value
     queries required by any deterministic classical query tree), `classicalSeqMin_spec` (`N - 1`
     comparisons), `classicalPairMinMax_spec` (`(3 / 2) N - 2` simultaneous min-max comparisons),
     `qms_qram_query_lower_bound` (`√(2 ^ n) + √(2 ^ n - 1) ≤ 288 * T` quantum QRAM lower bound),
     `quantum_bitDepth_lt_seqMin`, and `fig8_crossover_bounds`.

3. **`Papers/arxiv_2301_05122/KMeans.lean`** — *Section III: Quantum K-Means Clustering*:
   - `kMeansObjective` and `kMeansObjective_eq_cluster_sum` (Equation (3)),
     `kMeansObjective_lloydStep_le`, QRAM-accelerated cluster assignment `quantumKMeansAssignPMF`
     and centroid update `quantumKMeansStepPMF`, `quantumKMeans_descent_guarantee`
     (`((1 - (9 / 16) ^ R) ^ m) ^ S` Voronoi descent probability in `O(S * m * R * √(2 ^ n))` QRAM
     stages), and `fig9_quantumKMeans_nonvacuity` (12-point, 4-centroid 2D Euclidean witness
     matching Figures 9–10 with strict inertia reduction).
