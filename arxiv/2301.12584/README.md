# Fast Exact Leverage Score Sampling from Khatri-Rao Products with Applications to Tensor Decomposition (`arXiv:2301.12584`)

Lean 4 formalization of the mathematical definitions, data structures, sampling algorithms, lemmas,
theorems, and corollaries of `arXiv:2301.12584` under standard Lean axioms.

## Formalization Notes

- **Title**: *Fast Exact Leverage Score Sampling from Khatri-Rao Products with Applications to Tensor Decomposition*
- **Authors**: Vivek Bharadwaj, Osman Asif Malik, Riley Murray, Laura Grigori, Aydin Buluc, James Demmel
- **Source**: `arXiv:2301.12584` (https://arxiv.org/abs/2301.12584; unversioned source snapshot dated `2023-01-29` in `neurips_2023.tex`)

All headline numbered theorems and corollaries remain true under their standing hypotheses. Three intermediate combinatorial and complexity claims inside the compiled proofs of Appendices A.8 and A.10 are false under standing assumptions and are formalized below with Lean counterexamples and adjusted formulations.

---

### 1. Appendix A.8 Greedy Leaf-Count Bound (`L ≤ ⌈nnz(U) / R^2⌉ + 1`)

- **Source location**: `neurips_2023.tex`, Appendix A.8 (lines 1598–1601).
- **Statement in source**: In proving Corollary A.1, the paper asserts that partitioning the rows `[0, I)` of `U ∈ ℝ^{I × R}` into contiguous segments holding at most `R^2` nonzero entries yields at most `L ≤ ⌈nnz(U) / R^2⌉ + 1` leaves.
- **Obstruction**: Because a single whole row cannot be split across segments when the accumulated nonzero count would exceed `R^2`, adjacent segments can hold as few as `R^2 / 2 + 1` (or `R^2 + 1` combined over two adjacent segments) nonzeros rather than `R^2` each.
- **Counterexample (`Papers/arxiv_2301_12584/SparsePartition.lean`)**:
  - `erratumSparseLeafCountU` is a `13 × 2` matrix (`R = 2`, `R^2 = 4`) whose rows alternate `2` and `1` nonzero entries, giving `matrixNnz erratumSparseLeafCountU = 20`.
  - `erratumSparseLeafCount_counterexample` proves that the greedy partition has `L = 7` leaves, whereas `⌈20 / 4⌉ + 1 = 6 < 7`.
  - `erratumSparseLeafCount_no_partition_le_six` proves that *no* contiguous partition of `[0, 13)` into segments of `≤ 4` nonzeros has length `≤ 6`.
- **Formalization**: Since any two consecutive greedy segments together contain at least `R^2 + 1` nonzeros (`sparseGreedySegments_chain_overflow`), every greedy partition obeys `L ≤ 2 * ⌊nnz(U) / (R^2 + 1)⌋ + 1` (`sparseGreedySegments_length_le_div_succ`), preserving `O(nnz(U))` persistent storage with explicit constant `4`: `sparseStorageScalars U ≤ 4 * nnz(U)` (`sparseStorageScalars_le`, `sparseKrpStorageScalars_le`).

---

### 2. Appendix A.8 Tree Depth vs. Leaf Count Conflation

- **Source location**: `neurips_2023.tex`, Appendix A.8 (lines 1633–1645).
- **Statement in source**: The text refers to `⌈nnz(U) / R^2⌉ + 1` as the *depth* of the sparse segment tree (writing "depth `O(⌈nnz(U) / R^2⌉)`" on line 1644) while simultaneously analyzing logarithmic query/update traversal cost along a root-to-leaf path.
- **Obstruction**: `⌈nnz(U) / R^2⌉ + 1` bounds (up to the factor-of-`2` correction in Note 1) the *leaf count* `L`, not the tree *depth*. On dense or nearly-dense matrices, `L` can be linear in `I / R` while balanced binary tree depth is logarithmic (`⌈log₂ L⌉`). Conversely, by Note 1, `L` itself can exceed `⌈nnz(U) / R^2⌉ + 1`.
- **Counterexample (`Papers/arxiv_2301_12584/SparseSampler.lean`)**:
  - `erratumSparseDepthU` is the `16 × 2` all-ones matrix (`I = 16`, `R = 2`, `matrixNnz = 32`).
  - `erratumSparseDepth_witness` proves `L = 8` greedy leaves and balanced tree edge-depth `t.depth = 3 < 8 < 9 = ⌈32 / 4⌉ + 1`, with `t.depth = Nat.clog 2 ⌈16 / 2⌉ = 3`.
- **Formalization**: Balancing the binary tree over the `L` greedy leaves yields edge-depth `t.depth = Nat.clog 2 L` (`buildSparseSegTree_depth_eq`), and `L ≤ 2 * ⌈I / R⌉` (`sparseGreedySegments_length_le_ceilDiv`) gives `Nat.clog 2 L ≤ Nat.clog 2 ⌈I / R⌉ + 1` (`sparseGreedySegments_clog_le`), preserving the `O(R^2 log ⌈I / R⌉ + R^2)` query and `O(R log(I / R))` update bounds of Corollary A.1 (`sparseQueryOps_isBigO_log`, `sparseKrpSingleUpdateOps_isBigO`).

---

### 3. Appendix A.10 Mode-`j` Sketched Least-Squares Solve Complexity

- **Source location**: `neurips_2023.tex`, Appendix A.10 (lines 1787–1791, proof of Corollary 3.3).
- **Statement in source**: For the `J × R` sketched design matrix against the `J × I_j` subsampled observation matrix (`J = Õ(R / (ε δ))`), the proof states: "The cost to assemble the corresponding subset of the observation matrix is `O(J I_j) = Õ(R I_j / (ε δ))`. The cost to solve the downsampled least squares problem is `O(J R^2) = Õ(I_j R^2 / (ε δ))`, which dominates the cost of forming the subset of the observation matrix."
- **Obstructions**: Both claims fail under the theorem's standing assumptions (`0 < R`, `0 < I_j`, `2 ≤ max I_j R`, `ε, δ ∈ (0, 1)`):
  1. Forming `S * mat(T, j)ᵀ` costs `Θ(J I_j)`, which is *larger* than `J R^2` whenever `R^2 < I_j`.
  2. Solving `min_X ‖(S A) X - (S B)‖_F` with `I_j` right-hand sides costs `Θ(J R^2 + J R I_j + I_j R^2)` (not `O(J R^2)` alone), and since `J = Θ(R / (ε δ))`, `J R^2 = Θ(R^3 / (ε δ))` is *not* `Õ(I_j R^2 / (ε δ))` when `I_j` is fixed (`I_j < R`) and `R → ∞`.
- **Counterexamples (`Papers/arxiv_2301_12584/STSCP.lean`)**:
  - `erratum_stscp_observation_domination_counterexample`: for `R = 2`, `I_j = 10`, `ε = δ = 1/2`, `J = stsCpSampleCount 2 (1/2) (1/2) = 288`, we have `J * R^2 = 1152 < 2880 = J * I_j`.
  - `erratum_stscp_solve_not_isBigO_fixed_dim`: for fixed `I_j = 2`, `ε = δ = 1/2`, `stsCpSampleCount R (1/2) (1/2) * R^2` fails `O(2 R^2 (1 + max 0 (log(R / (1/2)))) / ((1/2)(1/2)))` as `R → ∞` (`Filter.atTop`).
- **Formalization**: Using the true multi-RHS cost `2 J R^2 + 2 J R I_j + I_j R^2` (`stsCpModeSolveOps`), `stscp_mode_solve_sharp_terms` proves:
  1. `J * I_j ≤ J * R * I_j` and `2 J R I_j + 3 I_j R + I_j R^2 ≤ 78 * (1 + max 0 (log(R / δ))) * I_j R^2 / (ε δ)`;
  2. `2 J R^2 = Õ(R^3 / (ε δ))` is absorbed into the mode-`j` sampling term `Õ(N R^3 log max(I_j, R) / (ε δ))` (`N ≥ 1`, `2 ≤ max(I_j, R)`), so the final Corollary 3.3 bound (`stsCpTotalOps_le`, `sts_cp_als_corollary`) holds verbatim.

## Source & Attribution

- **Title**: *Fast Exact Leverage Score Sampling from Khatri-Rao Products with Applications to Tensor Decomposition*
- **Author(s)**: Vivek Bharadwaj, Osman Asif Malik, Riley Murray, Laura Grigori, Aydin Buluc, James Demmel
- **Copyright**: Copyright © 2023 Vivek Bharadwaj, Osman Asif Malik, Riley Murray, Laura Grigori, Aydin Buluc, James Demmel (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.12584 (`arXiv:2301.12584`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Source snapshot disclosure**: Formalizes the unversioned staged snapshot of `arXiv:2301.12584` (`neurips_2023.tex`, recorded in `SOURCE_LICENSE.txt` with publication date `2023-01-29` and no version tag).
- **Formalized mathematical scope**: Covers Sections 1–4 and Appendices A.1–A.10 of `neurips_2023.tex`, including all numbered theorems, lemmas, and corollaries, Algorithms 1–6 (`ConstructKRPSampler`, `KRPSample`, `BuildSampler`, `RowSample`, `UpdateSampler`, `CP-ALS`), Table 1 uniform-mode complexity, Section 3.2 two-stage spectral mixture decomposition, Section 4.2 / Appendix A.9 sketch distortion `κ(S U) - 1`, and Section 4.3 `tensorFit`.
- **Non-theorem empirical scope boundary**: Empirical C++/MPI/OpenMP runtime benchmarks, synthetic/real-world tensor accuracy plots, and hardware configurations in Sections 4.1, 4.3, 5, and Appendices A.11–A.13 (`tabular_data/accuracy_table.tex`) state no mathematical theorems and are outside formalization scope.

## Module Map

All paper-specific declarations reside inside `namespace Papers.arxiv_2301_12584` and are re-exported by `Papers/arxiv_2301_12584.lean`:

| Module | Contents |
|:--- |:--- |
| `PaperLib/NumericalAnalysis/LinearAlgebra/LeverageLeastSquares.lean` | Reusable Moore-Penrose row leverage score distribution (`Matrix.mpLeverageScore`, `Matrix.mpLeverageScorePMF`), multi-RHS leverage-score sketched least-squares `(1 + ε)` Frobenius guarantee (`Matrix.probReal_leverageScore_leastSquares`), and sketch distortion SVD-via-QR invariance (`Matrix.sketchDistortion_eq_of_svd_factorization`). |
| `Papers/arxiv_2301_12584/Preliminaries.lean` | Generalized Hadamard inner product (`genInner`, `genInnerFin`), Hadamard/Kronecker/Khatri-Rao products (`hadamardFin`, `khatriRao`, `krpFin`), Gram-Hadamard identity (`transpose_krpFin_mul_self`), exact row leverage PMF (`rowLeveragePMF`), and Theorem 2.1 (`leverage_score_least_squares_guarantee`). |
| `Papers/arxiv_2301_12584/SketchDistortion.lean` | Section 4.2 & Appendix A.9 spectral condition number (`condNumber`), sketch distortion `sketchDistortion`, SVD-via-QR reduction (`sketchDistortion_eq_of_svd`, `krpFin_sketchDistortion_eq_of_svd`), and `O(J R^2 + R^3 + ∑_j I_j R^2)` complexity (`distortionComputeOps_isBigO`). |
| `Papers/arxiv_2301_12584/RowSamplerTree.lean` | Target quadratic row distribution (`rowQuadWeight`, `rowNormConst`, `rowDist`, `rowDistPMF`), partial Gram matrices (`segmentGram`), and balanced segment-tree construction (`SegTree`, `SegTree.IsValid`, `buildSegTree`). |
| `Papers/arxiv_2301_12584/RowSampler.lean` | Section 3.1 Lemma 3.2 & Appendix A.5 `RowSampler` (Algorithms 3–4 `BuildSampler`/`RowSample`, omitting the tree in `O(1)` space when `I < F`), exact CDF inversion pushforward (`RowSampler.map_volume_Ico_querySample`), and general-`Y` / rank-1 `Y = (1)` bounds (`buildOps_isBigO`, `storageScalars_isBigO`, `queryOps_isBigO_log`, `rank1QueryOps_isBigO_log`). |
| `Papers/arxiv_2301_12584/RowSamplerUpdate.lean` | Shared Algorithm 5 (`UpdateSampler`) single-entry perturbation (`matrixUpdateEntry`), symmetric rank-2 Gram increment (`rankTwoEntryDelta`), and root-to-leaf path update (`SegTree.updateEntry`, `RowSampler.updateEntry`). |
| `Papers/arxiv_2301_12584/ConditionalLeverage.lean` | Section 3 Theorem 3.1 & Appendix A.4 sequential conditional Khatri-Rao leverage scores (`malik2022_conditional_leverage`, `krpSequentialPMF_eq_rowLeveragePMF`) and Section 3.2 two-stage spectral mixture decomposition (`mixtureWeightVec_eq_firstStage_rowDist`, `secondStage_conditional_eq_rowDist`, `twoStage_bindOnSupport_eq_rowDistPMF`). |
| `Papers/arxiv_2301_12584/SparsePartition.lean` | Row/segment nonzero counters (`rowNnz`, `segmentNnz`, `matrixNnz`), greedy partition `sparseGreedySegments` with sharp bound `L ≤ 2 * (nnz(U) / (R^2 + 1)) + 1`, leaf row lists (`sparseLeafRows`), and Appendix A.8 leaf-count formalization note (`erratumSparseLeafCount_counterexample`, `erratumSparseLeafCount_no_partition_le_six`). |
| `Papers/arxiv_2301_12584/SparseSamplerTree.lean` | Sparse segment tree `SparseSegTree` (leaf `rows`, internal `leftGram`, optional `rootGram`), `SparseRowSampler`, and zero-skipping query exactness (`sparseQuerySample`, `map_volume_Ico_sparseQuerySample`). |
| `Papers/arxiv_2301_12584/SparseSampler.lean` | Appendix A.7–A.8 path-based `SparseRowSampler.updateEntry`, `O(R nnz(U))` build and `≤ 4 nnz(U)` persistent storage bounds (`sparseStorageScalars_le`), query/update complexity bounds, and Appendix A.8 depth-vs-leaf formalization note (`erratumSparseDepth_witness`). |
| `Papers/arxiv_2301_12584/TensorCP.lean` | Section 3.3, Section 4.3, and Appendix A.10 `N`-way tensors (`TensorFin`), CP decomposition (`cpTensor`, `tensorFit`, `tensorFit_eq_one_iff`), mode-`j` matricization (`matricize`), leave-one-out Khatri-Rao matrix (`krpLeaveOneOut`), Algorithm 6 column renormalization (`alsRenormalizeMatrix`), and mode-`j` sketched ALS guarantee (`sketched_cpAls_mode_guarantee`). |
| `Papers/arxiv_2301_12584/KRPSampler.lean` | Theorem 1.1, Algorithms 1, 2, 5, and Appendices A.6–A.7 dense `KRPSampler` (`constructKRPSampler`, `KRPSampler.sampleBatch`, `KRPSampler.sampleBatchLowMem`, `KRPSampler.sampleBatchLowMem_least_squares_guarantee`, `KRPSampler.sampleSubfamilyBatch`, `KRPSampler.sampleLeaveOneOutBatch`, `KRPSampler.updateMatrix`, `KRPSampler.updateEntry`), two-stage query (`map_krpPairMeasure_twoStageQuery`), and `efficient_krp_leverage_sampling`. |
| `Papers/arxiv_2301_12584/SparseKRPSamplerCore.lean` | Sparse-factor Khatri-Rao sampler core (`SparseKRPSampler`, `constructSparseKRPSampler`), path-based `updateEntry`, zero-leak single-leaf `factorGram` (`singleLeaf_gram_ops_le`), `stage1Sampler`, and exact batch / low-memory / subfamily / leave-one-out pushforwards. |
| `Papers/arxiv_2301_12584/SparseKRPSampler.lean` | Appendix A.8 Corollary A.1 least-squares guarantees (`sampleBatchLowMem_least_squares_guarantee`), `O(R ∑ nnz(U_j))` build, `≤ 4 ∑ nnz(U_j)` storage (`sparseKrpStorageScalars_le`, `constructSparseKRPSampler_storageScalars`), `O(N R^3 + J ∑ R^2 log max(I_k, R))` sampling, `O(R log(I_j / R))` updates (`sparse_input_krp_modification`), and mixed multi-leaf/single-leaf witness (`sparseKrpWitness_verification`). |
| `Papers/arxiv_2301_12584/STSCP.lean` | Section 3.3 Corollary 3.3 & Table 1 end-to-end `STS-CP` (Algorithm 6) mode guarantee (`stsCp_mode_solve_guarantee`), multi-round `Õ` complexity (`sts_cp_als_corollary`, `stsCpTotalOps_isBigO`, `stsCpUniformRoundOps_isBigO`), and Appendix A.10 intermediate solve-bound formalization note (`erratum_stscp_observation_domination_counterexample`, `erratum_stscp_solve_not_isBigO_fixed_dim`, `stscp_mode_solve_sharp_terms`). |

## Source Correspondence

| Source Item (`neurips_2023.tex`, snapshot `2023-01-29`) | Lean Declaration(s) (`Papers.arxiv_2301_12584`) |
|:--- |:--- |
| Theorem 1.1 & Appendices A.6–A.7 | `KRPSampler`, `constructKRPSampler`, `KRPSampler.updateMatrix`, `KRPSampler.updateEntry`, `KRPSampler.sampleBatchLowMem`, `KRPSampler.sampleSubfamilyBatch`, `KRPSampler.sampleLeaveOneOutBatch`, `efficient_krp_leverage_sampling` |
| Section 2 & Appendix A.2 (Notation, KRP, Hadamard inner product) | `genInner`, `genInnerFin`, `hadamardFin`, `khatriRao`, `krpFin`, `transpose_krpFin_mul_self`, `rowLeverageScore`, `rowLeveragePMF`, `leverageSamplingMatrix` |
| Theorem 2.1 | `leverage_score_least_squares_guarantee` (built on `Matrix.probReal_leverageScore_leastSquares`) |
| Theorem 3.1 & Appendix A.4 | `krpHistory`, `krpFutureGram`, `malik2022_conditional_leverage`, `krpSequentialPMF_eq_rowLeveragePMF` |
| Section 3.1 Lemma 3.2 & Algorithms 3–4 | `RowSampler`, `buildRowSampler`, `RowSampler.querySample`, `RowSampler.map_volume_Ico_querySample`, `buildOps_isBigO`, `storageScalars_isBigO`, `queryOps_isBigO_log`, `rank1QueryOps_isBigO_log` |
| Algorithm 5 | `matrixUpdateEntry`, `rankTwoEntryDelta`, `SegTree.updateEntry`, `RowSampler.updateEntry`, `SparseSegTree.updateEntry`, `SparseRowSampler.updateEntry` |
| Section 3.2 Eqs. `\eqref{eq:first_dist}`–`\eqref{eq:second_conditional_dist}` | `mixtureWeightVec`, `mixtureWeightVec_eq_firstStage_rowDist`, `secondStage_conditional_eq_rowDist`, `twoStage_bindOnSupport_eq_rowDistPMF`, `map_krpPairMeasure_twoStageQuery` |
| Section 3.3 Corollary 3.3, Table 1, Algorithm 6 & Appendix A.10 | `TensorFin`, `cpTensor`, `matricize`, `krpLeaveOneOut`, `alsRenormalizeMatrix`, `sketched_cpAls_mode_guarantee`, `stsCp_mode_solve_guarantee`, `sts_cp_als_corollary`, `stsCpTotalOps_isBigO`, `stsCpUniformRoundOps_isBigO`, `stscp_mode_solve_sharp_terms` |
| Section 4.2 & Appendix A.9 | `condNumber`, `sketchDistortion`, `sketchDistortion_eq_of_svd`, `krpFin_sketchDistortion_eq_of_svd`, `distortionComputeOps_isBigO` |
| Section 4.3 (`tensorFit`) | `tensorFrobeniusNorm`, `tensorFit`, `tensorFit_self`, `tensorFit_le_one`, `tensorFit_eq_one_iff` |
| Appendix A.8 Corollary A.1 | `SparseRowSampler`, `sparseQuerySample`, `SparseKRPSampler`, `SparseKRPSampler.updateEntry`, `SparseKRPSampler.sampleBatchLowMem`, `SparseKRPSampler.map_sampleBatchLowMem_eq_productMeasure`, `sparse_input_krp_modification` |
