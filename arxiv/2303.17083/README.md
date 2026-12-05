# Stochastic Dynamics of Noisy Average Consensus: Analysis and Optimization (`arXiv:2303.17083v1`)

## Formalization Notes

Source: Tadashi Wadayama and Ayano Nakai-Kasai, *Stochastic Dynamics of Noisy Average Consensus: Analysis and Optimization*, `arXiv:2303.17083v1` (2023-03-29), `arXiv.tex`.

Two implicit modeling conventions from the source paper are made explicit in the Lean formalization:

- **Continuous-time noisy consensus mild solution (`noisyConsensusSol`)**: In Section 3.1 (Eq. (22)) and Section 4.4 (Theorem 1), the source paper analyzes the linear Ornstein–Uhlenbeck SDE $d\bm{x}(t) = -\bm{L}\bm{x}(t)\,dt + \alpha\,d\bm{b}(t)$ by appealing to the weak-convergence property of the Euler–Maruyama scheme. To avoid axiomatizing an external SDE weak-convergence theorem, `noisyConsensusSol` (in `NoisyMeanSquaredError.lean`) defines the continuous-time noisy consensus state directly via its canonical Duhamel/Itô mild-solution formula $\bm{x}(t) = \exp(-t\bm{L})\bm{c} + \alpha \int_0^t \exp(-(t-s)\bm{L})\,d\bm{b}(s)$ on `MultiWienerSpace (Fin n)`, without proving equivalence to the integral SDE form $\bm{x}(t) = \bm{c} - \int_0^t \bm{L}\bm{x}(s)\,ds + \alpha \bm{b}(t)$. Using this representation, Theorem 1 (`noisyConsensus_mean_and_cov_eq_em_limit`) and Corollary 1 (`integral_norm_sq_noisyConsensusResidual_eq_mse`) derive the exact first and second moments, verify equality with the $N \to \infty$ Euler–Maruyama limits from Lemmas 2–3, and establish the closed-form MSE from first principles.
- **Off-diagonal non-edge convention in Section 5 (`IsFeasibleOptA`, `IsFeasibleOptB`, `nonEdgeMask`, `roundOptA`, `roundOptB`)**: On a loopless simple graph $G$, a diagonal pair $(i, i)$ is formally not an edge of $G$, whereas the diagonal entries $L_{ii}$ of the Laplacian are governed by the degree or diagonal-sum constraints rather than constrained to zero. Accordingly, the non-edge sparsity condition $L_{ij} = 0$ for $(i, j) \notin E$ (Eq. (70) and Eq. (75)), the mask matrix `nonEdgeMask`, and the rounding procedures `roundOptA` and `roundOptB` (Algorithms 2–3) explicitly restrict $(i, j) \notin E$ to distinct off-diagonal pairs $i \ne j$.

## Source & Attribution

- **Title**: *Stochastic Dynamics of Noisy Average Consensus: Analysis and Optimization*
- **Author(s)**: Tadashi Wadayama, Ayano Nakai-Kasai
- **Copyright**: Copyright © 2023 Tadashi Wadayama, Ayano Nakai-Kasai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.17083 (`arXiv:2303.17083`, version `arXiv:2303.17083v1`, submitted 2023-03-29); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory formalizes the mathematical definitions, lemmas, theorems, corollaries, and algorithms of Tadashi Wadayama and Ayano Nakai-Kasai, *Stochastic Dynamics of Noisy Average Consensus: Analysis and Optimization* (`arXiv:2303.17083v1`), inside `namespace Papers.arxiv_2303_17083` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All mathematical claims—including the spectral theory of weighted graph Laplacians, the Euler–Maruyama residual recursion and $N \to \infty$ moment limits, the continuous-time Itô/Duhamel SDE solution and moment identification (Theorem 1), the closed-form MSE and asymptotic MSE formulas (Corollary 1), and the optimization constraints, penalties, deep-unfolding training loop, and feasibility rounding algorithms (Algorithms 1–3)—are proved unconditionally from `Mathlib`, `TauCeti`, and `PaperLib` under standard Lean axioms. Empirical Monte Carlo trajectory and training plots in Section 3.3 and Section 6 (Figures 2, 4, 6–8, 10–11) are numerical experiments rather than mathematical theorems; the underlying benchmark graphs ($10$-cycle, Petersen graph, and house graph) and their Laplacian identities are formalized in `GraphModels.lean`.

## Module Map

- [`Papers/arxiv_2303_17083.lean`](Papers/arxiv_2303_17083/): Root umbrella importing all five modules below.
- [`Papers/arxiv_2303_17083/GraphModels.lean`](Papers/arxiv_2303_17083/GraphModels.lean): Concrete finite simple graphs ($10$-cycle `cycleGraph 10`, Petersen graph `petersenGraph` on `Fin 10`, and house graph `houseGraph` on `Fin 5`), connectivity, degree profiles, and explicit adjacency/Laplacian matrix identities.
- [`Papers/arxiv_2303_17083/LaplacianConsensus.lean`](Papers/arxiv_2303_17083/LaplacianConsensus.lean): Weighted degrees `weightedDegree`, weighted graph Laplacian `weightedLaplacian`, symmetry, positive semidefiniteness, kernel characterization, ascending eigenvalues `weightedLapEigenvalues`, coherent orthonormal eigenbasis `weightedLapEigenbasis`, orthogonal diagonalization `weightedLapOrthMatrix`, consensus average `consensusAvg`/`consensusAvgVec`, matrix exponential `exp(-t • L)`, and noiseless consensus convergence.
- [`Papers/arxiv_2303_17083/NoisyConsensus.lean`](Papers/arxiv_2303_17083/NoisyConsensus.lean): Euler–Maruyama discretization (`emStepSize`, `eulerMaruyamaVecSeq`, `emWienerNoise`), residual error recursion (Lemma 1, `emResidualError_succ`), deterministic mean and covariance recursions (`emResidualMean`, `emResidualCov`), exact Gaussian moments on `MultiWienerSpace (Fin n)`, and $N \to \infty$ limits (Lemmas 2 and 3, `tendsto_emResidualMean`, `tendsto_emResidualCov`).
- [`Papers/arxiv_2303_17083/NoisyMeanSquaredError.lean`](Papers/arxiv_2303_17083/NoisyMeanSquaredError.lean): Continuous-time noisy consensus SDE solution (`noisyConsensusSol`) and residual (`noisyConsensusResidual`), exact mean and covariance identification with the Euler–Maruyama limit (Theorem 1, `noisyConsensus_mean_and_cov_eq_em_limit`), initial-state transfer matrix `meanCovFactor` ($\bm{Q}(t)$), closed-form MSE (Corollary 1, `integral_norm_sq_noisyConsensusResidual_eq_mse`), and asymptotic MSE convergence (`tendsto_noisyConsensusMSE_sub_asymptoticMSE`).
- [`Papers/arxiv_2303_17083/Optimization.lean`](Papers/arxiv_2303_17083/Optimization.lean): Feasibility predicates `IsFeasibleOptA` and `IsFeasibleOptB`, unweighted Laplacian feasibility witnesses, non-edge mask `nonEdgeMask`, penalty functions `penaltyOptA` and `penaltyOptB`, mini-batch DU-EM loss `duEmLoss`, training loop (Algorithm 1, `duEmIterates`, `duEmOptimizeOptA`, `duEmOptimizeOptB`), and feasibility rounding algorithms (Algorithms 2 and 3, `roundOptA`, `roundOptB`).

## Source Correspondence

| Source Reference (`arXiv:2303.17083v1`) | Lean Declaration(s) (`Papers.arxiv_2303_17083`) |
|:--- |:--- |
| Section 2.2 (Eqs. (8), (9), (17), (18)) | `weightedDegree`, `weightedLaplacian`, `weightedLapEigenvalues`, `weightedLapEigenbasis`, `weightedLapOrthMatrix`, `consensusAvg`, `consensusAvgVec`, `exp_neg_smul_weightedLaplacian_eq`, `hasDerivAt_exp_neg_smul_weightedLaplacian_mulVec`, `tendsto_exp_neg_smul_weightedLaplacian_mulVec` |
| Section 3.1 (Eq. (22)) & Section 3.3 (Eq. (25), Figure 2) | `noisyConsensusSol`, `emStepSize`, `emGridTime`, `eulerMaruyamaVecStep`, `eulerMaruyamaVecSeq`, `emWienerNoise`, `connected_cycleGraph_ten`, `diag_cycleGraph_ten_lapMatrix` |
| Section 4.1, Lemma 1 (Eq. (26), Eq. (33)) | `initial_eq_sum_eigenbasis`, `one_sub_smul_weightedLaplacian_mulVec_consensusAvgVec`, `emResidualError`, `emResidualError_succ`, `emResidualError_eq_sum` |
| Section 4.2, Lemma 2 (Eq. (41)) | `emResidualMean`, `integral_emResidualError_apply`, `tendsto_emResidualMean` |
| Section 4.2 (Eq. (38)) & Section 4.3, Lemma 3 (Eq. (45)) | `emResidualCov`, `posSemidef_emResidualCov`, `covariance_emResidualError_apply`, `asympCovEigenvalue`, `asympCovDiag`, `tendsto_emResidualCov` |
| Section 4.4, Theorem 1 (Eqs. (56)–(57)) | `integral_noisyConsensusResidual_apply`, `covariance_noisyConsensusResidual_apply`, `noisyConsensus_mean_and_cov_eq_em_limit` |
| Section 4.5, Corollary 1 (Eqs. (62), (64), (65)) | `meanCovFactor`, `noisyConsensusMSE`, `integral_norm_sq_noisyConsensusResidual_cond`, `integral_norm_sq_noisyConsensusResidual_eq_mse`, `asymptoticMSE`, `tendsto_noisyConsensusMSE_sub_asymptoticMSE` |
| Section 5.1 (Eqs. (67)–(70), Eq. (74)) | `IsFeasibleOptA`, `lapMatrix_isFeasibleOptA`, `IsFeasibleOptB`, `lapMatrix_isFeasibleOptB` |
| Section 5.2, Algorithms 1–3 | `nonEdgeMask`, `penaltyOptA`, `penaltyOptB`, `duEmLoss`, `duEmIterates`, `duEmOptimizeOptA`, `duEmOptimizeOptB`, `roundOptA`, `roundOptA_isFeasibleOptA`, `roundOptB`, `roundOptB_isFeasibleOptB` |
| Section 6.2 & 6.4 (Figure 6, Table I, Figure 8, Figure 11) | `petersenGraph`, `isRegularOfDegree_petersenGraph`, `connected_petersenGraph`, `diag_petersenGraph_lapMatrix`, `houseGraph`, `connected_houseGraph`, `houseGraph_degree`, `houseGraph_lapMatrix_eq`, `trace_houseGraph_lapMatrix` |
