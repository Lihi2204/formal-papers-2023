# Improving Tensor Regression by Optimal Model Averaging

Lean 4 formalization of the mathematical framework and asymptotic theory of Qiushi Bu, Hua Liang,
Xinyu Zhang, and Jiahui Zou, *Improving tensor regression by optimal model averaging*
(`arXiv:2311.13412v1`).

## Formalization Notes

Notes on minor statement discrepancies encountered while formalizing Qiushi Bu, Hua Liang, Xinyu
Zhang, and Jiahui Zou, *Improving tensor regression by optimal model averaging*
(`arXiv:2311.13412v1`, licensed under CC BY 4.0).

1. **Multilinearity of the Kruskal operator in factor matrices (`Tensor_OMA_HL.tex`, Section 2.3,
   line 107)**:
   Line 107 of `Tensor_OMA_HL.tex` writes
   $$\widehat{\mathcal{B}}(\mathbf{w}) = \sum_{s=1}^S w_s \widehat{\mathcal{B}}_{(s)} =
     \sum_{s=1}^S w_s \llbracket \widehat{\mathbf{B}}_{(s),1}, \ldots, \widehat{\mathbf{B}}_{(s),D} \rrbracket =
     \llbracket \widehat{\mathbf{B}}_1(\mathbf{w}), \ldots, \widehat{\mathbf{B}}_D(\mathbf{w}) \rrbracket,$$
   where $\widehat{\mathbf{B}}_d(\mathbf{w}) = \sum_{s=1}^S w_s \widehat{\mathbf{B}}_{(s),d}$. For
   tensor order $D \ge 2$, the Kruskal operator $\llbracket \mathbf{B}_1, \dots, \mathbf{B}_D \rrbracket$
   is $D$-linear rather than linear in the factor tuple $(\mathbf{B}_1, \dots, \mathbf{B}_D)$, so the
   third equality fails in general; a formal counterexample for $D = 2$, $R = 1$, $p = (2, 2)$ is
   proved in `Papers.arxiv_2311_13412.kruskal_not_linear_in_factors` (`TensorCP.lean`). In
   `ExpFamilyCV.lean`, `modelAvgTensor` is defined directly as the tensor-space convex combination
   $\sum_{s=1}^S w_s \widehat{\mathcal{B}}_{(s)}$ (the first equality on line 107), which is used
   throughout Sections 2.3 and 3.

2. **Parameter domain in Condition 2 (`Tensor_OMA_HL.tex`, line 172)**:
   Condition 2 writes
   $$\sup_{\mathbf{B} \in \mathbb{B}} \max_{1 \le i \le n}
     \left\|\frac{\partial \theta_i\{\mathbf{B}\}}{\partial \boldsymbol{\beta}_{\mathbf{B}}}\right\|
     \le c_0 < \infty,$$
   using the symbol $\mathbb{B}$ (introduced in Section 2.1 and Condition 1 for the ambient
   tensor parameter space $\mathcal{B} \in \mathbb{B}$) to refer to a bounded domain of CP factor
   tuples $\mathbf{B} = [\mathbf{B}_1, \dots, \mathbf{B}_D]$. For tensor order $D \ge 2$ and rank
   $R \ge 2$, restricting only the Kruskal product $\mathrm{kruskalTensor}(\mathbf{B}) \in
   \mathbb{B}$ does not bound the factor norm $\|\boldsymbol{\beta}_{\mathbf{B}}\|$ or the
   Kruskal Jacobian; `Papers.arxiv_2311_13412.kruskal_zero_unbounded_thetaGrad` (`TensorCP.lean`)
   proves that for $D = 2$, $R = 2$, $p = (2, 2)$, and any $c_0 \in \mathbb{R}$, there exists
   $\mathbf{B}$ with `kruskalTensor B = 0` and $c_0 < \|\mathrm{thetaGrad}\, X\, \mathbf{B}\|$. In
   `Condition2` (`RegularityConditions.lean`), the supremum is stated over bounded candidate factor
   balls $\|\boldsymbol{\beta}_{\mathbf{B}_{(s)}}\| \le M_B$, in agreement with Remark 2
   (`condition2_of_bounded_factors_covariates`).

## Source & Attribution

- **Title**: *Improving tensor regression by optimal model averaging*
- **Authors**: Qiushi Bu, Hua Liang, Xinyu Zhang, Jiahui Zou
- **Copyright**: Copyright © 2023 the author(s), retained under the Creative Commons Attribution
  4.0 International license.
- **Source**: <https://arxiv.org/abs/2311.13412> (`arXiv:2311.13412v1`, submitted 2023-11-22)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legalcode:
  <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work and this derivative work are provided without
  warranties of any kind, as set forth in Section 5 of CC BY 4.0.
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2311_13412.lean`,
  `Papers/arxiv_2311_13412/*.lean`, `Papers/arxiv_2311_13412/README.md`, and
  `## Formalization Notes`) is an AI-generated derivative work adapted from
  `arXiv:2311.13412v1`, translating its definitions, regularity conditions, and asymptotic
  theorems into formal Lean 4 proofs. No endorsement by or affiliation with the original authors
  or copyright holders is implied.

## Scope

- **Formalized content**: All mathematical definitions, remarks, regularity conditions (Conditions
  1–7), intermediate lemmas, and main theoretical results (Theorems 1, 2, and 3) from Sections 2–3
  of `arXiv:2311.13412v1`, together with concrete non-degenerate Gaussian CP tensor regression
  witnesses in `Witnesses.lean`.
- **Out of scope**: Section 4 Monte Carlo simulation studies and empirical data-analysis
  experiments.

## Module Overview

- [`Papers/arxiv_2311_13412/TensorCP.lean`](Papers/arxiv_2311_13412/TensorCP.lean) (Section 2.1, Section 2.3): column-major
  tensor vectorization `vecEuclideanEquiv`, CP Kruskal operator `kruskalTensor`, CP rank bounds
  `isCPDecomp_kruskalTensor` / `cpRank_kruskalTensor_le` / `exists_kruskalTensor_of_cpRank_le`,
  zero-padding embeddings `zeroPadFactors`, stacked factor vectorization `factorVecEquiv`, local
  factor Lipschitz continuity `frobeniusNorm_kruskalTensor_sub_le`, explicit Fréchet derivative
  `thetaGrad` and norm bound `norm_thetaGrad_le`, and formal counterexamples
  `kruskal_not_linear_in_factors` and `kruskal_zero_unbounded_thetaGrad`.
- [`Papers/arxiv_2311_13412/ExpFamilyCV.lean`](Papers/arxiv_2311_13412/ExpFamilyCV.lean) (Sections 2.2–2.3, Section 3.1):
  canonical one-parameter exponential families `CanonicalExpFamily` with dispersion $\phi > 0$,
  cumulant function `cumulantFn`, tilted law `tiltedLaw`, mean/variance identities
  `canonicalMean_eq_integral` / `canonicalVar_eq_variance`, product Kullback–Leibler identity
  `two_mul_toReal_klDiv_pi_eq`, probability simplex weights `WeightSimplex`, model-averaged tensor
  `modelAvgTensor`, KL losses `klLoss` / `klLossStar` / `xiInf`, $J$-fold cross-validation
  criterion `cvCriterion`, existence of minimizers `exists_isMinOn_cvCriterion`, and the exact CV
  decomposition `cvCriterion_sub_const_eq_klLoss_add`.
- [`Papers/arxiv_2311_13412/RegularityConditions.lean`](Papers/arxiv_2311_13412/RegularityConditions.lean) (Section 3):
  two-sided Taylor Bregman sandwich `bregman_taylor_sandwich`, asymptotic setup
  `AsymptoticTRMASetup`, Regularity Conditions 1–7 (`Condition1`–`Condition7`), Remark 1
  tensor-level $O_p(n_k^{-1/2})$ consistency `isBigOInProbability_vec_sub_of_condition1`, Remark 2
  gradient bounds `thetaGrad_bound_of_bounded_factors_covariates` and
  `condition2_of_bounded_factors_covariates`, Remark 3 sample Gram full-rank theorem
  `gramMatrix_rank_eq_card` and two-sided quadratic sandwich `design_quadratic_sandwich`,
  Bregman KL sandwiches `bregman_sandwich_on_BSpace` / `klLossTensor_sandwich`, and the centered
  score-sum bound `isBigOInProbability_norm_score_sum`.
- [`Papers/arxiv_2311_13412/AsymptoticOptimality.lean`](Papers/arxiv_2311_13412/AsymptoticOptimality.lean) (Section 3.1,
  Theorem 1): uniform Bregman and CV plug-in remainder bounds `sum_abs_bregman_tensor_diff_le` /
  `abs_cvPlugInRemainder_le`, fold score-sum bound `isBigOInProbability_norm_fold_score_sum`, and
  **Theorem 1** (`asymptoticOptimality_trma`), proving $\mathrm{KL}(\widehat{\mathbf{w}}) /
  \inf_{\mathbf{w} \in \mathcal{W}} \mathrm{KL}(\mathbf{w}) \xrightarrow{p} 1$ under Conditions
  1–6.
- [`Papers/arxiv_2311_13412/ConsistencyAndWeights.lean`](Papers/arxiv_2311_13412/ConsistencyAndWeights.lean) (Sections
  3.2–3.3, Theorems 2–3): quadratic inequality bound `quadratic_bound_root`, **Theorem 2**
  (`consistency_trma`), proving $\|\mathrm{vec}(\widehat{\mathcal{B}}(\widehat{\mathbf{w}})) -
  \mathrm{vec}(\mathcal{B}_0)\| = O_p(n_k^{-1/2})$ under Conditions 1–5 when a correct model is
  included, and **Theorem 3** (`isBigOInProbability_underfittedWeightSum`,
  `underfitted_weights_tendsto_zero`), proving $\widehat{w}_{\Delta, n} = O_p(n_k^{-1/2}) =
  o_p(1)$ under Conditions 1–5 and Condition 7.
- [`Papers/arxiv_2311_13412/Witnesses.lean`](Papers/arxiv_2311_13412/Witnesses.lean): unit-variance normal canonical
  exponential family `gaussianCanonicalExpFamily`, non-degenerate rank-$2$ identity tensor
  `exampleB0` (`exampleB0_not_rank_one`), and concrete joint inhabitations of Conditions 1–7 and
  Theorems 1–3 (`example_asymptoticOptimality_trma`, `example_consistency_trma`,
  `example_underfitted_weights_tendsto_zero`).
- [`Papers/arxiv_2311_13412.lean`](Papers/arxiv_2311_13412/): barrel module exporting all six
  files.
