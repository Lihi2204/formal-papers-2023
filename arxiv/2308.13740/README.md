# Some New Results on Gaussian Product Inequalities (`arXiv:2308.13740v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Qian-Qian Zhou, Han Zhao, Ze-Chun Hu, and Renming Song, *Some new results on Gaussian product inequalities* (`main.tex`). All declarations live in `namespace Papers.arxiv_2308_13740` and are stated on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, `ProbabilityTheory.HasGaussianLaw`, `ProbabilityTheory.multivariateGaussian`, `TauCeti.covMatrix`, `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.pearsonCorr`, `ProbabilityTheory.bivariateGaussianMomentBound`, and `Real.Gamma`).

## Source & Attribution

- **Title**: *Some new results on Gaussian product inequalities*
- **Author(s)**: Qian-Qian Zhou, Han Zhao, Ze-Chun Hu, Renming Song
- **Copyright**: Copyright © 2023 Qian-Qian Zhou, Han Zhao, Ze-Chun Hu, Renming Song (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.13740 (`arXiv:2308.13740v1`); DOI: https://doi.org/10.1016/j.jmaa.2023.127907; Journal of Mathematical Analysis and Applications (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every lemma, proposition, remark, theorem, and counterexample in `Papers/arxiv_2308_13740/` is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms.

Formalization scope notes:

- **Theorem 1.3 (eq. `(1.12)`)**: `theorem_1_3_lintegral` establishes the inequality unconditionally in `[0, ∞]` (`ℝ≥0∞`) for every centered multivariate Gaussian vector. In `ℝ` (Bochner integration), `theorem_1_3_of_integrable` proves both joint integrability and the inequality whenever `∏ᵢ |Xᵢ|^{-αᵢ}` is integrable, and `theorem_1_3` verifies this condition when the leading `n × n` covariance block is positive definite (covering all non-degenerate correlations and preventing Bochner totalization to `0` when the leading block is singular with `αᵢ + αⱼ ≥ 1`).
- **Statement Discrepancies & Repaired Theorems**: Three printed inequalities in `main.tex` (`Remark 1.2(ii)`, `Remark 1.4(ii)` eq. `(1.13)`, and `Proposition 1.7` eq. `(1.16)`) omit exponents or variance-normalization hypotheses; explicit counterexamples on positive-definite multivariate Gaussian measures are formalized in `ErrataCounterexamples.lean` and documented in `README.md#formalization-notes`, alongside both the sharp repaired statements (`remark_1_2_ii_repaired`, `remark_1_4_ii_repaired`, `remark_1_4_ii_unit_var`, `proposition_1_7_repaired`) and the exact parameter regimes where the printed inequalities hold (`remark_1_2_ii_of_le_two`, `proposition_1_7_of_le_two`).
- **Lemma 2.2**: `inv_fromBlocks₂₂` uses the intended invertibility hypothesis on the lower-right block `D` (`IsUnit D`, matching Bernstein Fact 2.8.17) rather than the typographical `A` invertible printed in `main.tex:257`.

## Module Structure & Source Correspondence

| Source Item (`main.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- |
| Subsection 2.1 (Lemmas 2.1–2.3), tilting & standardization | [`BlockMatrix.lean`](Papers/arxiv_2308_13740/BlockMatrix.lean) | `inv_fromBlocks₁₁`, `inv_fromBlocks₂₂`, `schur_posDef_of_fromBlocks_posDef₂₂`, `tilt_cov_lowerRight_diag_bounds`, `tilt_cov_last_diag_eq`, `det_one_add_two_smul_snoc_zero`, `pearsonCorr_coord_of_hasGaussianLaw`, `stdCoord`, `standardizeGaussian` |
| Gamma identity, tilting density, Wei (2014) `(1.9)` | [`GaussianTilt.lean`](Papers/arxiv_2308_13740/GaussianTilt.lean) | `rpow_neg_eq_integral_exp_neg_rpow`, `ennreal_rpow_neg_eq_lintegral_exp_neg_rpow`, `integral_exp_neg_quad_mul_multivariateGaussian`, `integral_exp_neg_quad_multivariateGaussian`, `wei_neg_gpi_two`, `wei_cholesky_upper_bound` |
| Gaussian pushforwards, null sets, polynomial growth, `regCov`, Tonelli comparison | [`GaussianRegularization.lean`](Papers/arxiv_2308_13740/GaussianRegularization.lean) | `map_submatrix_multivariateGaussian`, `covMatrix_posSemidef`, `regScale`, `regCov`, `tendsto_integral_exp_neg_quad_mul_regCov`, `tonelli_single_neg_lower`, `tonelli_single_neg_upper`, `posDef_mul_transpose_of_lowerTriangular` |
| Theorem 1.3 (`(1.12)`), Remark 1.4(i)–(ii) (`(1.13)`) | [`TheoremOneThree.lean`](Papers/arxiv_2308_13740/TheoremOneThree.lean) | `theorem_1_3_lintegral`, `theorem_1_3_of_integrable`, `theorem_1_3`, `remark_1_4_i_lintegral`, `remark_1_4_i`, `remark_1_4_ii_repaired`, `remark_1_4_ii_unit_var` |
| Theorem 1.1 (`(1.11)`), Remark 1.2(i)–(ii), non-vacuity | [`TheoremOneOne.lean`](Papers/arxiv_2308_13740/TheoremOneOne.lean) | `theorem_1_1_unit_multivariateGaussian`, `theorem_1_1`, `remark_1_2_i_zero_corr`, `remark_1_2_i_implies_frenkel`, `remark_1_2_ii_repaired`, `remark_1_2_ii_of_le_two`, `nonvacuity_main_theorems` |
| Proposition 1.5 (`(1.14)`), zero-correlation corollary | [`PropositionOneFive.lean`](Papers/arxiv_2308_13740/PropositionOneFive.lean) | `proposition_1_5_two_mul`, `proposition_1_5`, `proposition_1_5_zero_corr` |
| Proposition 1.6 (`(1.15)`) | [`PropositionOneSix.lean`](Papers/arxiv_2308_13740/PropositionOneSix.lean) | `proposition_1_6` |
| Proposition 1.7 (`(1.16)`), algebraic optimization, non-vacuity | [`PropositionOneSeven.lean`](Papers/arxiv_2308_13740/PropositionOneSeven.lean) | `prop17Cov`, `prop17_quadForm_eq`, `prop17_quadForm_le_g`, `prop17_g_le_sup`, `prop17_tilt_var_ge`, `proposition_1_7_repaired`, `proposition_1_7_of_le_two`, `nonvacuity_low_dim_propositions` |
| Counterexamples for Proposition 1.7, Remark 1.2(ii), Remark 1.4(ii) | [`ErrataCounterexamples.lean`](Papers/arxiv_2308_13740/ErrataCounterexamples.lean) | `counterexample_prop_1_7`, `counterexample_prop_1_7_repaired_holds`, `counterexample_remark_1_2_ii`, `counterexample_remark_1_2_ii_repaired_holds`, `counterexample_remark_1_4_ii_missing_exponent`, `counterexample_remark_1_4_ii_unnormalized_variance` |

Shared background prerequisites imported from `PaperLib`:
`PaperLib.Statistics.Dependence.Correlation` (`ProbabilityTheory.pearsonCorr`),
`PaperLib.LinearAlgebra.Matrix.PermanentInequality` (Marcus's permanent inequality),
`PaperLib.Probability.Moments.GaussianProductBivariate` (bivariate GPI and hypergeometric bound `ProbabilityTheory.bivariateGaussianMomentBound`),
`PaperLib.Probability.Moments.GaussianProductFrenkel` (multivariate Gaussian law identification and Frenkel's inequality), and
`PaperLib.Probability.Moments.GaussianProductTrivariate` (Herry–Malicet–Poly strong 3D even-moment GPI).

## Verification

```bash
lake build
```

## Formalization Notes

All references below are to the compiled LaTeX source `main.tex` of Qian-Qian Zhou, Han Zhao, Ze-Chun Hu, and Renming Song, *Some new results on Gaussian product inequalities* (`arXiv:2308.13740v1`, DOI `10.1016/j.jmaa.2023.127907`, 2023).

### Statement Discrepancies

### 1. Missing Exponent `α₃ / 2` and `|a| < 1` Condition in Proposition 1.7 (eq. `(1.16)`)

- **Source location**: `main.tex`, lines 217–228 (statement) and lines 771–780 (proof).
- **Discrepancy**: Equation `(1.16)` prints the lower-bound factor as
  $$\frac{\det(\Sigma)}{1 - a^2}$$
  for all $\alpha_3 > 0$, omitting the exponent $\alpha_3 / 2$. In the proof (line 652), the integrand contains $(\mathrm{Var}(Y_3))^{\alpha_3 / 2}$, and line 774 proves $\mathrm{Var}(Y_3) \ge \det(\Sigma) / (1 - a^2) \in [0, 1]$, which yields
  $$(\mathrm{Var}(Y_3))^{\alpha_3 / 2} \ge \left(\frac{\det(\Sigma)}{1 - a^2}\right)^{\alpha_3 / 2}.$$
  Because $\det(\Sigma) / (1 - a^2) \le 1$, raising it to the power $\alpha_3 / 2$ makes the factor larger when $\alpha_3 \in (0, 2]$ and strictly smaller when $\alpha_3 > 2$ (provided $0 < \det(\Sigma) / (1 - a^2) < 1$). Consequently, the printed inequality with exponent $1$ fails in general for $\alpha_3 > 2$. In addition, $\lvert a \rvert < 1$ is needed so that $1 - a^2 \ne 0$ and the right-hand side expectation $\mathbb{E}[\lvert X_1 \rvert^{-\alpha_1} \lvert X_2 \rvert^{-\alpha_2}]$ is finite whenever $\alpha_1 + \alpha_2 \ge 1$.
- **Lean counterexample**: `Papers.arxiv_2308_13740.counterexample_prop_1_7` (`ErrataCounterexamples.lean`) constructs the positive-definite centered Gaussian measure `multivariateGaussian 0 Σ` with
  $$\Sigma = \begin{pmatrix} 1 & 0 & 1/2 \\ 0 & 1 & 0 \\ 1/2 & 0 & 1 \end{pmatrix}, \qquad a = 0,\quad \det(\Sigma) = \frac{3}{4},\quad (\alpha_1, \alpha_2, \alpha_3) = \left(\frac{9}{10}, \frac{1}{2}, 4\right),$$
  verifies integrability of every term, and proves strictly that
  $$\mathbb{E}\!\left[\lvert X_1 \rvert^{-9/10} \lvert X_2 \rvert^{-1/2} \lvert X_3 \rvert^4\right] = \frac{2901}{1600} \, \mathbb{E}[\lvert X_1 \rvert^{-9/10}] \, \mathbb{E}[\lvert X_2 \rvert^{-1/2}] < \frac{3600}{1600} \, \mathbb{E}[\lvert X_1 \rvert^{-9/10}] \, \mathbb{E}[\lvert X_2 \rvert^{-1/2}],$$
  where the right-hand value is the printed lower bound $(3/4) \cdot 3 \cdot \mathbb{E}[\lvert X_1 \rvert^{-9/10}] \, \mathbb{E}[\lvert X_2 \rvert^{-1/2}]$.
- **Repaired theorems**: `Papers.arxiv_2308_13740.proposition_1_7_repaired` (`PropositionOneSeven.lean`) proves the sharp bound with factor $(\det(\Sigma) / (1 - a^2))^{\alpha_3 / 2}$ under $\lvert a \rvert < 1$ (verified on the counterexample witness by `counterexample_prop_1_7_repaired_holds`, giving $2700/1600 \le 2901/1600$), and `proposition_1_7_of_le_two` establishes the printed bound for $0 < \alpha_3 \le 2$ under $\lvert a \rvert < 1$.

### 2. Missing Exponent `α₂ / 2` in Remark 1.2(ii)

- **Source location**: `main.tex`, lines 158–160.
- **Discrepancy**: For $n = 2$, $-1 < \alpha_1 < 0$, and $\alpha_2 > 0$, Remark 1.2(ii) prints the lower bound
  $$(1 - \rho_{12}^2)\,\mathbb{E}[\lvert X_1 \rvert^{\alpha_1}]\,\mathbb{E}[\lvert X_2 \rvert^{\alpha_2}] \le \mathbb{E}[\lvert X_1 \rvert^{\alpha_1}\lvert X_2 \rvert^{\alpha_2}].$$
  Theorem 1.1 gives the factor $(1 - \rho_{12}^2)$ when $\alpha_2 = 2$; for general $\alpha_2 > 0$, the Gaussian tilting variance bound $\mathrm{Var}(Y_2) \ge 1 - \rho_{12}^2$ gives $\mathbb{E}[\lvert Y_2 \rvert^{\alpha_2}] \ge (1 - \rho_{12}^2)^{\alpha_2 / 2} \mathbb{E}[\lvert X_2 \rvert^{\alpha_2}]$, so the sharp factor is $(1 - \rho_{12}^2)^{\alpha_2 / 2}$. When $\alpha_2 > 2$ and $0 < \lvert \rho_{12} \rvert < 1$, $(1 - \rho_{12}^2)^{\alpha_2 / 2} < 1 - \rho_{12}^2$, and the printed bound fails.
- **Lean counterexample**: `Papers.arxiv_2308_13740.counterexample_remark_1_2_ii` (`ErrataCounterexamples.lean`) constructs the positive-definite centered bivariate Gaussian measure `multivariateGaussian 0 Σ₂` with
  $$\Sigma_2 = \begin{pmatrix} 1 & 1/2 \\ 1/2 & 1 \end{pmatrix}, \qquad \rho_{12} = \frac{1}{2},\quad \alpha_1 = -\frac{9}{10},\quad \alpha_2 = 4,$$
  and proves that the joint expectation $(2901/1600)\,\mathbb{E}[\lvert X_1 \rvert^{-9/10}]$ is strictly less than the printed lower bound $(3600/1600)\,\mathbb{E}[\lvert X_1 \rvert^{-9/10}]$.
- **Repaired theorems**: `Papers.arxiv_2308_13740.remark_1_2_ii_repaired` (`TheoremOneOne.lean`) proves the two-sided bound with $(1 - \rho_{12}^2)^{\alpha_2 / 2}$ for all $\alpha_2 > 0$ (verified on the witness in `counterexample_remark_1_2_ii_repaired_holds`), and `remark_1_2_ii_of_le_two` establishes the printed lower bound when $0 < \alpha_2 \le 2$.

### 3. Missing Exponent `αₙ` and Variance Normalization in Remark 1.4(ii) (eq. `(1.13)`)

- **Source location**: `main.tex`, lines 177–183.
- **Discrepancy**: Equation `(1.13)` writes
  $$\mathbb{E}\!\left[\lvert X_1 \rvert^{-\alpha_1}\cdots\lvert X_{n-1} \rvert^{-\alpha_{n-1}}\lvert X_n \rvert^{\alpha_n}\right] \le \prod_{j=1}^{n-1} \left(\frac{1}{m_{j,j}}\right)^{\alpha_j} \prod_{j=1}^{n-1} \mathbb{E}[\lvert X_j \rvert^{-\alpha_j}] \, \mathbb{E}[\lvert X_n \rvert].$$
  Two distinct issues affect the printed right-hand side:
  1. The exponent $\alpha_n$ is omitted on $\lvert X_n \rvert$ inside $\mathbb{E}[\lvert X_n \rvert]$ (as compared with $\mathbb{E}[\lvert X_n \rvert^{\alpha_n}]$ in eq. `(1.12)`).
  2. Even with $\mathbb{E}[\lvert X_n \rvert^{\alpha_n}]$ restored, applying Wei [22, Theorem 3.1] directly with Cholesky entries $m_{j,j}$ compares $\mathbb{E}[\prod_{j=1}^{n-1} \lvert X_j \rvert^{-\alpha_j}]$ against $\prod_{j=1}^{n-1} m_{j,j}^{-\alpha_j} \mathbb{E}[\lvert Z_j \rvert^{-\alpha_j}]$ for *standard* normal $Z_j \sim N(0, 1)$. Expressing $\mathbb{E}[\lvert Z_j \rvert^{-\alpha_j}]$ in terms of $\mathbb{E}[\lvert X_j \rvert^{-\alpha_j}]$ introduces the scale factor $(\sqrt{\mathrm{Var}(X_j)})^{\alpha_j}$, so the prefactor $\prod_{j=1}^{n-1} (1 / m_{j,j})^{\alpha_j}$ requires unit variances $\mathrm{Var}(X_j) = 1$ (for $j = 1, \dots, n-1$), and otherwise becomes $\prod_{j=1}^{n-1} (\sqrt{\mathrm{Var}(X_j)} / m_{j,j})^{\alpha_j}$.
- **Lean counterexamples**:
  - `Papers.arxiv_2308_13740.counterexample_remark_1_4_ii_missing_exponent` (`ErrataCounterexamples.lean`) takes $n = 2$, $\Sigma = M = I_2$, $\alpha_1 = 1/2$, $\alpha_2 = 2$, where $\mathbb{E}[\lvert X_1 \rvert^{-1/2} \lvert X_2 \rvert^2] = \mathbb{E}[\lvert X_1 \rvert^{-1/2}]$ strictly exceeds the printed bound $\sqrt{2/\pi}\,\mathbb{E}[\lvert X_1 \rvert^{-1/2}]$.
  - `Papers.arxiv_2308_13740.counterexample_remark_1_4_ii_unnormalized_variance` (`ErrataCounterexamples.lean`) takes $n = 2$, $\Sigma = 4 I_2$, $M = 2 I_2$, $\alpha_1 = 1/2$, $\alpha_2 = 2$, showing that even with $\mathbb{E}[\lvert X_2 \rvert^{\alpha_2}]$ restored, the printed prefactor $(1 / m_{1,1})^{\alpha_1} = 2^{-1/2} < 1$ strictly underestimates the joint expectation.
- **Repaired theorems**: `Papers.arxiv_2308_13740.remark_1_4_ii_repaired` (`TheoremOneThree.lean`) proves the general bound with $\mathbb{E}[\lvert X_n \rvert^{\alpha_n}]$ and prefactor $\prod_{j=1}^{n-1} (\sqrt{\mathrm{Var}(X_j)} / m_{j,j})^{\alpha_j}$ (under $m_{j,j} > 0$), and `remark_1_4_ii_unit_var` recovers $\prod_{j=1}^{n-1} (1 / m_{j,j})^{\alpha_j}$ under $\mathrm{Var}(X_j) = 1$.

### Additional Formalization Notes

- **Theorem 1.3 (eq. `(1.12)`, `main.tex:163–171`)**: In the extended-nonnegative codomain $[0, \infty]$, `theorem_1_3_lintegral` (`TheoremOneThree.lean`) holds without any non-degeneracy hypothesis on $\Sigma$. For real-valued Bochner integration (`theorem_1_3_of_integrable` and `theorem_1_3`), integrability of $\prod_{k=1}^{n-1} \lvert X_k \rvert^{-\alpha_k}$ is needed (for instance, when $X_1 = X_2$ and $\alpha_1 + \alpha_2 \ge 1$, the negative-exponent product has infinite expectation and both sides take the extended value $+\infty$); positive definiteness of the leading $(n-1) \times (n-1)$ covariance submatrix suffices to ensure finite expectations.
- **Lemma 2.2 (`main.tex:257`)**: The statement prints "$A$ be an $m \times m$ invertible matrix" while using $D^{-1}$ in $(A - B D^{-1} C)^{-1}$; `inv_fromBlocks₂₂` (`BlockMatrix.lean`) carries the intended hypothesis `IsUnit D` (matching Bernstein [BD09, Fact 2.8.17]).
