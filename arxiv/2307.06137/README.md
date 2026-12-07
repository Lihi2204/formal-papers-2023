# Distribution-on-Distribution Regression with Wasserstein Metric: Multivariate Gaussian Case (`arXiv:2307.06137v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ryo Okano and Masaaki Imaizumi, *"Distribution-on-Distribution Regression with Wasserstein Metric: Multivariate Gaussian Case"* (`arXiv:2307.06137v3`, `stat.ME`), using the compiled source `draft_arXiv.tex`. All declarations live inside `namespace Papers.arxiv_2307_06137` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, with zero `sorry`s and using only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Distribution-on-Distribution Regression with Wasserstein Metric: Multivariate Gaussian Case*
- **Author(s)**: Ryo Okano, Masaaki Imaizumi
- **Copyright**: Copyright © 2023 Ryo Okano, Masaaki Imaizumi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.06137 (`arXiv:2307.06137v3`); arXiv stat.ME (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Coverage**: Formalizes all mathematical definitions, models, algorithms, propositions, theorems, remarks, and proofs in `arXiv:2307.06137v3` (Sections 2–5, 6.2, Appendices A–C), together with formal counterexamples and repaired theorems for seven mathematical issues identified in the source preprint (documented in [Formalization Notes](#formalization-notes)). Empirical simulation plots (Section 6.1–6.3 of the paper text, aside from the boundary projection in Section 6.2) and real-data weather tables/plots (Section 7 of the paper text) are experimental illustrations rather than mathematical theorems.

## Module Map

| Module | Source Coverage | Key Formalized Declarations |
|---|---|---|
| [`Defs.lean`](Papers/arxiv_2307_06137/Defs.lean) | Sections 1.2, 2.3, 3, 4, 5, 6.2, Appendices B–C | `XiSpace`, `xiInner`, `xiNorm`, `gaussianTransportMat`, `gaussianLogMap`, `gaussianExpMap`, `IsInGaussianLogRange`, `IsDiagInBasis`, `wassersteinDistGaussian`, `Tensor4`, `outerProd4`, `cpTensor4`, `IsBasicTensor`, `blockTensor4`, `IsLowRankTensor`, `gammaLin`, `gammaGaussian`, `frechetRiskEmpirical`, `lsqObjective`, `blockObjective`, `sampleMean`, `sampleCov`, `boundaryProjFactor`, `boundaryProjXi`, `inSampleWassersteinRisk`, `IsIdentBasicTensor`, `IsScaledFactorMatrices`, `IsOrderedFactorMatrices`, `IsIdentLowRankTensor`, `freeAugIdx`, `vechStar`, `vecStar`, `mCriterion`. |
| [`Geometry.lean`](Papers/arxiv_2307_06137/Geometry.lean) | Sections 3.1, 3.2, 3.4, Remark 1, Appendix A | `xiInner_eq_integral_multivariateGaussian`, `gaussianExpMap_gaussianLogMap`, `gaussianLogMap_gaussianExpMap`, `prop_isomet_ref`, `prop_isomet_diag_class`, `wassersteinDistGaussian_le_xiNorm_sub`, `gammaGaussian_frechetMean`, `scalarRegressionPred`, `wassersteinEDist_toReal_eq_sqrt_gaussianWassersteinSq_of_isEllipticalWith`, `wassersteinEDist_toReal_eq_sqrt_gaussianWassersteinSq_of_elliptical_posDef`. |
| [`Estimation.lean`](Papers/arxiv_2307_06137/Estimation.lean) | Sections 4.1, 4.2, 6.2, Algorithm 1 | `frechetRiskEmpirical_nonneg`, `lsqObjective_nonneg`, `blockObjective_nonneg`, `IsBlockRelaxationStep`, `IsBlockRelaxationTrajectory`, `blockObjective_antitone_of_step`, `tendsto_blockObjective_of_trajectory`, `sampleCov_isSymm`, `sampleCov_posSemidef`, `boundaryProjFactor_mem_Icc`, `isInGaussianLogRange_boundaryProjXi`, `boundaryProjXi_eq_self_of_mem`. |
| [`Vectorization.lean`](Papers/arxiv_2307_06137/Vectorization.lean) | Appendix C vectorization & gradient | `card_freeAugIdx`, `card_freeAugIdx_prod`, `xiSpaceEquivFreeAugIdx`, `identBasicTensorEquiv`, `vechStar_gammaAugMat_vecStarInv_vechStarInv`, `refInnerMatrix`, `refInnerMatrix_posDef`, `mCriterion_eq_dotProduct_mulVec`, `mCriterionGrad`, `hasFDerivAt_mCriterion`, plus Appendix C dimension/index counterexamples. |
| [`PolynomialCovering.lean`](Papers/arxiv_2307_06137/PolynomialCovering.lean) | Quantitative covering infrastructure for Theorem 2 | `log_finset_card_le_of_isSeparated_polyImage`, `packingNumber_polyImage_ne_top`, `coveringNumber_subset_polyImage_ne_top`, `log_coveringNumber_subset_polyImage_le`, `dudleyEntropyIntegral_polyImage_quartic_le`, `polyImage_quartic_separation_and_dudley_witness`. |
| [`HilbertRate.lean`](Papers/arxiv_2307_06137/HilbertRate.lean) | Appendix A Hilbert LS prediction rate (Theorem 3) | `hilbertEmpNorm`, `hilbertLsqRisk`, `hilbertEmpBall`, `pred_error_hilbert_subspace_isBigOInProbability`, `pred_error_hilbert_submodule_isBigOInProbability`, `pred_error_hilbert_chaining_tail_le`, `pred_error_hilbert_chaining_isBigOInProbability`, plus two counterexamples to the uncentered / non-star-shaped statement. |
| [`PredictionErrorBasic.lean`](Papers/arxiv_2307_06137/PredictionErrorBasic.lean) | Section 5 & Appendix A Theorem 1, `‖·‖'''` discrepancy | `xiEmbed`, `inner_xiEmbed_eq_xiInner`, `inSampleWassersteinRisk_le_hilbertEmpNorm`, `thm_conv_rate_basic_moment_le`, `thm_conv_rate_basic_tail_le`, `thm_conv_rate_basic_uniform`, `thm_conv_rate_basic`, `normTriplePrime`, `errata_thm2_quartic_norm_counterexample`. |
| [`PredictionError.lean`](Papers/arxiv_2307_06137/PredictionError.lean) | Section 5 & Appendix A Theorem 2 & non-vacuity | `thm_conv_rate_low_tail_le`, `thm_conv_rate_low_uniform`, `thm_conv_rate_low`, `exists_thm1_thm2_nonvacuity_witness`. |
| [`Identification.lean`](Papers/arxiv_2307_06137/Identification.lean) | Appendix B parameter identification | `basic_model_identifiable`, `basic_model_gammaLin_identifiable`, `twoKFactorB1`–`twoKFactorB4`, `blockTensor4_eq_cpTensor4_twoK`, `symSliceFactor`, `low_rank_model_identifiable_of_kRank`, `errata_low_rank_twoK_kRank_le`, `exists_low_rank_identifiable_nonvacuity_witness`, plus counterexamples to Appendix B.1 (`draft_arXiv.tex:1319`) and Appendix B.2 (`draft_arXiv.tex:1423-1430`). |
| [`Asymptotics.lean`](Papers/arxiv_2307_06137/Asymptotics.lean) | Appendix C consistency (Theorem 4), asymptotic normality (Theorem 5), Remark 2 | `popDesignGram`, `popHessian`, `popHessian_posDef`, `popHessian_zero_one_eq_blockDiagonal`, `thm_consist_ae`, `thm_consist_inProb`, `covMatrix_mCriterionGrad_eq`, `thm_asymnorm`, `thm_asymnorm_secondMoment`, `exists_joint_consist_and_asymnorm_witness`, plus counterexamples to Theorem 4 and Remark 2. |

## Verification

Verified on the frozen `HEAD` commit with:

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe axioms` across all `Papers.arxiv_2307_06137.*` modules (standard Lean axioms only: `propext`, `Classical.choice`, `Quot.sound`)

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source `draft_arXiv.tex` of Ryo Okano and Masaaki Imaizumi, *"Distribution-on-Distribution Regression with Wasserstein Metric: Multivariate Gaussian Case"* (`arXiv:2307.06137v3`). Each item below is accompanied in Lean 4 by a formal counterexample (under all relevant standing and local assumptions of the paper) and a formally verified sharp repair. Standard type-level conventions and benign notation shorthands are not listed here.

---

### 1. Hilbert-Space Least-Squares Prediction Rate (Theorem 3)

- **Compiled source location**: `draft_arXiv.tex`, lines 1211–1222 (Appendix A, citing Park et al. 2023, Section 4.1).
- **Literal statement issue**:
  1. The empirical localized ball $\mathcal{B}_n(\delta; \mathcal{G}) = \{g \in \mathcal{G} : \|g\|_n \le \delta\}$ is uncentered around $0$ rather than centered around the true regression function $g_0$.
  2. No star-shapedness (e.g., star-convexity at $g_0$, convexity, or linear subspace structure) is imposed on $\mathcal{G} - g_0$.
- **Counterexamples (`Papers.arxiv_2307_06137` in [`HilbertRate.lean`](Papers/arxiv_2307_06137/HilbertRate.lean))**:
  - `errata_pred_error_hilbert_uncentered_fixed_counterexample`: takes $\mathcal{X} = \mathrm{Fin}\,1$, $x_i = 0$, $g_0 \equiv 10$, compact class $\mathcal{G} = \{0\} \cup \{g : g(0) \in [10, 11]\}$, $\delta_n = n^{-1}$, and i.i.d. $\mathcal{N}(0, 1)$ noise. The uncentered ball is $\{0\}$, giving Dudley integral $0 \le \sqrt{n}\delta_n^2$, yet the global empirical least-squares estimator satisfies $\|\hat{g}_n - g_0\|_n > (2\sqrt{n})^{-1}$ with uniform positive probability $c > 0$, refuting $\|\hat{g}_n - g_0\|_n = O_P(\delta_n)$.
  - `errata_pred_error_hilbert_non_starshaped_counterexample`: centers at $g_0 \equiv 0$ on $\mathcal{X} = \mathbb{N}$, $x_i = i$, with $\mathcal{G} = \{0\} \cup \{g : \mathbb{N} \to \{-1, 1\}\}$ (not star-shaped at $0$) and $\delta_n = (2\sqrt{n})^{-1}$. The centered empirical ball $\mathcal{B}_n(\delta_n; \mathcal{G} - g_0)$ equals $\{0\}$ (`J(δₙ) = 0`), while the empirical least-squares estimator satisfies $\|\hat{g}_n - g_0\|_n = 1$ with probability tending to $1$.
- **Sharp repairs (`HilbertRate.lean`)**:
  - **Form A (finite-dimensional affine/linear subspaces)**: `pred_error_hilbert_subspace_sq_le`, `pred_error_hilbert_submodule_sq_le`, `pred_error_hilbert_subspace_isBigOInProbability`, `pred_error_hilbert_submodule_isBigOInProbability`.
  - **Form B (centered star-shaped hull Dudley chaining)**: `pred_error_hilbert_chaining_tail_le` and `pred_error_hilbert_chaining_isBigOInProbability`.

---

### 2. Factor-Space Functional `‖·‖'''` in the Proof of Theorem 2

- **Compiled source location**: `draft_arXiv.tex`, lines 1273–1294 (Appendix A, proof of Theorem 2).
- **Literal proof step issue**: The proof defines $\|(\mathrm{vec}(A_1), \mathrm{vec}(A_2), \mathrm{vec}(A_3), \mathrm{vec}(A_4))\|''' := \|(\mathbb{A} + \mathbb{A}^*)/2\|''$ on $\mathbb{R}^{2K(d_1+d_2+1)}$, states that the $\delta$-ball of $\mathscr{F}_{\mathrm{low}}$ is isometric to a $\delta$-ball in $(\mathbb{R}^{2K(d_1+d_2+1)}, \|\cdot\|''')$, and invokes a norm volume-ratio covering bound. Because $(A_1, A_2, A_3, A_4) \mapsto (\mathbb{A} + \mathbb{A}^*)/2$ is $4$-linear rather than $1$-linear, `‖·‖'''` is not a norm or seminorm: it is quartically homogeneous, violates subadditivity, has an unbounded unit ball, and has a non-convex unit ball.
- **Counterexample (`Papers.arxiv_2307_06137` in [`PredictionErrorBasic.lean`](Papers/arxiv_2307_06137/PredictionErrorBasic.lean))**:
  - `errata_thm2_quartic_norm_counterexample`: exhibits explicit $d_1 = d_2 = K = n = 1$ data and factor matrices $(A_1, A_2, A_3, A_4)$ with `normTriplePrime ... = 1` where doubling all factors yields `16 ≠ 2`, the triangle inequality fails (`1 + 1 < 16`), rescaling `(t • A₁, t⁻¹ • A₂, A₃, A₄)` keeps `normTriplePrime = 1` for all `t > 0` (unbounded unit ball), and averaging `(2 A₁, 2⁻¹ A₂)` with `(2⁻¹ A₁, 2 A₂)` yields `625 / 256 > 1` (non-convex unit ball).
- **Sharp repair ([`PolynomialCovering.lean`](Papers/arxiv_2307_06137/PolynomialCovering.lean) & [`PredictionError.lean`](Papers/arxiv_2307_06137/PredictionError.lean))**:
  - The statement of Theorem 2 (`O_P(√(K(d₁ + d₂)) / √n)` with zero logarithmic factor) remains true. Replacing the norm volume-ratio step with real-algebraic polynomial-image packing via Warren's strict sign-pattern theorem (`log_finset_card_le_of_isSeparated_polyImage`, `dudleyEntropyIntegral_polyImage_quartic_le`) and Form B centered chaining yields `thm_conv_rate_low_tail_le`, `thm_conv_rate_low_uniform`, and `thm_conv_rate_low`.

---

### 3. Basic Model Identifiability Column Upper Bound (Appendix B.1)

- **Compiled source location**: `draft_arXiv.tex`, line 1319 (Appendix B.1).
- **Literal condition**: $\mathbb{B}[p, q, r, s] = 0$ for $1 \le p \le d_1$ and $p + 2 \le q \le d_2 + 1$.
- **Discrepancy**: The column index $q$ of $\mathbb{B}[\cdot, \cdot, r, s] \in \mathbb{R}^{d_1 \times (d_1+1)}$ ranges up to $d_1 + 1$, not $d_2 + 1$. Whenever $d_1 > d_2$, the condition $p + 2 \le q \le d_2 + 1$ misses columns $d_2 + 2 \le q \le d_1 + 1$ (and is completely vacuous when $d_1 = 2, d_2 = 1$).
- **Counterexample (`Papers.arxiv_2307_06137` in [`Identification.lean`](Papers/arxiv_2307_06137/Identification.lean))**:
  - `errata_basic_ident_upper_bound_counterexample`: exhibits distinct tensors $B \ne B'$ in $\mathcal{B}$ at $d_1 = 2, d_2 = 1$ that satisfy $B_{p,q,r,s} = B'_{p,q,r,s} = 0$ whenever $p + 2 \le q \le d_2 + 1$, yet induce identical operators `gammaAugMat B X = gammaAugMat B' X` for every $X \in \Xi_2$.
- **Sharp repair ([`Defs.lean`](Papers/arxiv_2307_06137/Defs.lean) & [`Identification.lean`](Papers/arxiv_2307_06137/Identification.lean))**:
  - Replace $d_2 + 1$ by $d_1 + 1$ in `IsIdentBasicTensor`; identifiability holds unconditionally under `basic_model_identifiable` and `basic_model_gammaLin_identifiable`.

---

### 4. Ordinary Matrix Rank vs. Kruskal Rank in Low-Rank Identifiability (Appendix B.2)

- **Compiled source location**: `draft_arXiv.tex`, lines 1389–1430 (Appendix B.2).
- **Literal claim**: Forms the rank-$2K$ matrices $B_1 = [A_1, A_1]$, $B_2 = [A_2, A_2]$, $B_3 = [A_3, C]$, $B_4 = [(A_4 + B)/2, D/2]$, assumes $\mathrm{rank}(B_1) + \mathrm{rank}(B_2) + \mathrm{rank}(B_3) + \mathrm{rank}(B_4) \ge 4K + 3$ using ordinary matrix rank, cites Proposition 3 of Zhou, Li, and Zhu (2013), and concludes unique identifiability in $\mathcal{B}_{\mathrm{low}}^\ast$.
- **Discrepancy**:
  1. Ordinary matrix rank allows linear dependence inside a subset of factor columns (e.g., collinear columns in $A_1, A_2$) and does not imply uniqueness of $(A_1, A_2, A_3, A_4)$ in $\mathcal{B}_{\mathrm{low}}^\ast$ even when $\sum_{j=1}^4 \mathrm{rank}(B_j) \ge 4K + 3$.
  2. Moreover, directly replacing ordinary rank with Kruskal rank in the $4$-way rank-$2K$ condition $\sum_{j=1}^4 \mathrm{kRank}(B_j) \ge 4K + 3$ cannot hold for any $K \ge 1$, because $B_1 = [A_1, A_1]$ and $B_2 = [A_2, A_2]$ duplicate every column $k$ at $K + k$, forcing $\mathrm{kRank}(B_1), \mathrm{kRank}(B_2) \le 1$ and $\sum_{j=1}^4 \mathrm{kRank}(B_j) \le 4K + 2 < 4K + 3$ identically.
- **Counterexamples & impossibility (`Papers.arxiv_2307_06137` in [`Identification.lean`](Papers/arxiv_2307_06137/Identification.lean))**:
  - `errata_low_rank_twoK_kRank_le`: proves $\mathrm{kRank}(B_1) + \mathrm{kRank}(B_2) + \mathrm{kRank}(B_3) + \mathrm{kRank}(B_4) \le 4K + 2$ for every $K \ge 1$ and arbitrary $(A_1, A_2, A_3, A_4)$.
  - `errata_low_rank_ordinary_rank_counterexample`: at $d_1 = 3, d_2 = 6, K = 3$ (satisfying $1 \le K \le \min(d_1, d_2)$), constructs two distinct tuples $(A_1, A_2, A_3, A_4)$ and $(A_1', A_2', A_3', A_4')$ inside $\mathcal{B}_{\mathrm{low}}^\ast$ (`IsScaledFactorMatrices` and `IsOrderedFactorMatrices`, with $A_3 \neq A_3'$ and $A_4 \neq A_4'$) whose rank-$2K$ factors both satisfy $\sum_{j=1}^4 \mathrm{rank}(B_j) = 1 + 2 + 6 + 6 = 15 = 4K + 3$, yet `blockTensor4 A₁ A₂ A₃ A₄ = blockTensor4 A₁' A₂' A₃' A₄'`.
- **Sharp repair ([`Identification.lean`](Papers/arxiv_2307_06137/Identification.lean))**:
  - `symSliceFactor`, `blockTensor4_apply_eq_sum_symSliceFactor`, `low_rank_model_identifiable_of_kRank`: groups the symmetric output modes $(r, s)$ into the matricized symmetric-slice factor $M = \mathrm{symSliceFactor}(A_3, A_4) \in \mathbb{R}^{d_2(d_2+1) \times K}$, recovers $(A_1, A_2, A_3, A_4)$ uniquely for $K = 1$ directly from `IsScaledFactorMatrices`, and for $K \ge 2$ proves unique recovery under the $3$-way Kruskal rank condition $2K + 2 \le \mathrm{kRank}(A_1) + \mathrm{kRank}(A_2) + \mathrm{kRank}(M)$, jointly witnessed non-vacuously at $K = 2, d_1 = 2, d_2 = 2$ by `exists_low_rank_identifiable_nonvacuity_witness`.

---

### 5. Appendix C Parameter Dimension and Output Slice Range of `vecStar`

- **Compiled source location**: `draft_arXiv.tex`, lines 1452–1488 (Appendix C).
- **Literal statements**:
  1. `vecStar(B)` is written as lying in $\mathbb{R}^{d_1(d_1+1)d_2(d_2+1)/4}$ and called a one-to-one correspondence between $\mathcal{B}^\ast$ and $\mathbb{R}^{d_1(d_1+1)d_2(d_2+1)/4}$.
  2. Lines 1456 and 1480 index the output slice $(r, s)$ by $1 \le r \le d_2,\, r + 2 \le s \le d_2 + 1$.
- **Discrepancy**: Each symmetric-input slice $\mathbb{B}[\cdot, \cdot, r, s]$ in $\mathcal{B}^\ast$ has $\mathrm{vech}^\ast$ dimension $d_1(d_1+3)/2$, and the free output-slice index set `freeAugIdx d₂` ($1 \le r \le d_2, 1 \le s \le r + 1$) has cardinality $d_2(d_2+3)/2$, giving total dimension $d_1(d_1+3)d_2(d_2+3)/4$ rather than $d_1(d_1+1)d_2(d_2+1)/4$. Meanwhile, $1 \le r \le d_2,\, r + 2 \le s \le d_2 + 1$ selects the strictly upper-triangular redundant complement ($0$ elements when $d_2 = 1$ vs. `2` in `freeAugIdx 1`).
- **Counterexamples (`Papers.arxiv_2307_06137` in [`Vectorization.lean`](Papers/arxiv_2307_06137/Vectorization.lean))**:
  - `errata_appendix_c_vecStar_dim_counterexample`: proves $d_1(d_1+1)d_2(d_2+1)/4 < \mathrm{card}(\mathrm{freeAugIdx}\,d_1 \times \mathrm{freeAugIdx}\,d_2)$ for all $d_1, d_2 \ge 1$.
  - `errata_appendix_c_vecStar_dim_one`: evaluates $1 \ne 4$ at $d_1 = d_2 = 1$.
  - `errata_appendix_c_index_range_counterexample`: shows `{rs : Fin 1 × Fin 2 // rs.1.1 + 1 < rs.2.1}` is empty while `Fintype.card (freeAugIdx 1) = 2`.
- **Sharp repair ([`Defs.lean`](Papers/arxiv_2307_06137/Defs.lean) & [`Vectorization.lean`](Papers/arxiv_2307_06137/Vectorization.lean))**:
  - `freeAugIdx`, `card_freeAugIdx` ($d(d+3)/2$), `card_freeAugIdx_prod` ($d_1(d_1+3)d_2(d_2+3)/4$), `xiSpaceEquivFreeAugIdx`, and `identBasicTensorEquiv`.

---

### 6. Missing Identifiability Hypothesis in Theorem 4

- **Compiled source location**: `draft_arXiv.tex`, lines 1487–1491 (Appendix C).
- **Literal claim**: Assumes $\theta_0 \in \Theta_0$ compact and bounded support for $(\mathrm{vech}^\ast(X_i), \mathrm{vech}^\ast(Y_i))$, concluding that $\tilde{\theta}_n$ is consistent for $\theta_0$.
- **Discrepancy**: Without covariate design non-singularity ($\mathbb{E}[\mathrm{vech}^\ast(X)\mathrm{vech}^\ast(X)^\top] \succ 0$, or strict population separation of $\theta_0$), $\theta_0$ need not be an isolated population risk minimizer even when $\Theta_0$ is compact and the sample has bounded support.
- **Counterexample (`Papers.arxiv_2307_06137` in [`Asymptotics.lean`](Papers/arxiv_2307_06137/Asymptotics.lean))**:
  - `errata_thm3_consist_counterexample`: constructs an i.i.d. bounded data-generating process supported on $\{0\}$ with $\Sigma_{2\oplus} = I_1$, compact $\Theta_0 = \overline{B}(0, 1)$, interior $\theta_0 = 0$, population orthogonality, and exact empirical minimizer $\hat{\theta}_n \equiv \theta_1$ ($\|\theta_1\| = 1$) that fails to converge to $\theta_0$ almost surely or in probability.
- **Sharp repairs ([`Asymptotics.lean`](Papers/arxiv_2307_06137/Asymptotics.lean))**:
  - `thm_consist_ae` and `thm_consist_inProb`: establish strong consistency and convergence in probability under `S₂Star.PosDef`, `(popDesignGram zX μ).PosDef`, compact `Θ₀`, `θ₀ ∈ Θ₀`, i.i.d. bounded `(zX, zY)`, and population orthogonality at `θ₀`.

---

### 7. Population Hessian Block Weights in Remark 2

- **Compiled source location**: `draft_arXiv.tex`, lines 1530–1543 (Appendix C).
- **Literal claim**: States that for $m_{2\oplus} = 0$ and $\Sigma_{2\oplus} = I_{d_2}$, the Hessian $V_{\theta_0} = \nabla_\theta^2 \mathbb{E}[m_\theta]$ equals $\mathrm{blockdiag}(\mathbb{E}[\mathrm{vech}^\ast(X_i)\mathrm{vech}^\ast(X_i)^\top], \dots)$ with diagonal blocks $G_X = \mathbb{E}[\mathrm{vech}^\ast(X_i)\mathrm{vech}^\ast(X_i)^\top]$.
- **Discrepancy**: Differentiating the squared criterion $m_\theta$ introduces a factor of $2$, and the Frobenius inner product on symmetric $d_2 \times d_2$ matrices weights strictly off-diagonal entries by $2$, yielding diagonal blocks $2 G_X$ on translational/diagonal coordinates and $4 G_X$ on strictly subdiagonal coordinates for $d_2 \ge 2$ (though the qualitative nonsingularity equivalence $V_{\theta_0}$ invertible $\iff G_X$ invertible remains true).
- **Counterexample (`Papers.arxiv_2307_06137` in [`Asymptotics.lean`](Papers/arxiv_2307_06137/Asymptotics.lean))**:
  - `errata_remark2_hessian_blocks_counterexample`: constructs an i.i.d. bounded process in the image of `gaussianLogMap 0 1` with `S.PosDef` and `(popDesignGram zX μ).PosDef`, proving `popHessian 0 1 G_X ≠ Matrix.blockDiagonal (fun _ ↦ G_X)` for both $d_2 = 1$ (diagonal block `2 • G_X`) and $d_2 = 2$ (subdiagonal block `4 • G_X`).
- **Sharp repairs ([`Vectorization.lean`](Papers/arxiv_2307_06137/Vectorization.lean) & [`Asymptotics.lean`](Papers/arxiv_2307_06137/Asymptotics.lean))**:
  - `offDiagWeight`, `refInnerMatrix_zero_one_eq_diagonal`, `popHessian_zero_one_eq_blockDiagonal`, `popHessian_zero_one_posDef_iff`, and `popHessian_zero_one_isUnit_det_iff`.
