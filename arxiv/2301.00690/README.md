# Isotonic Regression Estimators for Simultaneous Estimation of Order-Restricted Location/Scale Parameters of a Bivariate Distribution

Lean 4 formalization of Naresh Garg and Neeraj Misra, *Isotonic Regression Estimators For Simultaneous Estimation of Order Restricted Location/Scale Parameters of a Bivariate Distribution: A Unified Study* (`arXiv:2301.00690v1`, `math.ST`, 2023).

All sound definitions, lemmas, theorems, remarks, and analytical applications in Sections 2, 3, 4, 4.1, 5, and 5.1 of `arXiv:2301.00690v1` (`Paper5.tex`) are formalized inside `namespace Papers.arxiv_2301_00690`, while `Lemma 5.1 (b)` and `Theorem 5.1 (b)` (`Paper5.tex:746-758`) are formally refuted under the standing positive-support assumptions of Section 5 (see `## Refuted Key Results` and `## Formalization Notes` below).

## Source & Attribution

- **Title**: *Isotonic Regression Estimators For Simultaneous Estimation of Order Restricted Location/Scale Parameters of a Bivariate Distribution: A Unified Study*
- **Author(s)**: Naresh Garg, Neeraj Misra
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2301.00690 (`arXiv:2301.00690v1`); arXiv math.ST (2023)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion documentation are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized results**: Every sound mathematical definition, lemma, theorem, remark, and analytical application in Sections 2, 3, 4, 4.1, 5, and 5.1 of `arXiv:2301.00690v1` (`Paper5.tex`) is formalized inside `namespace Papers.arxiv_2301_00690` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with standard-Lean-axioms refutations of `Lemma 5.1 (b)` and `Theorem 5.1 (b)` and counterexamples/repairs for `Remark 3.1 (c)` and Eq. (4.14)–(4.15).
- **Scope boundary**: The Monte Carlo simulation experiments and risk plots in Sections 4.2 and 5.2 (`Paper5.tex:435-605` and `Paper5.tex:832-912`) report empirical finite-sample simulations and carry no mathematical theorem statements.

## Refuted Key Results

- **`Lemma 5.1 (b)` (`Paper5.tex:746-748`, `arXiv:2301.00690v1`)**: Refuted under standing Section 5 positive-support assumptions (`supp(f) ⊆ ℝ_{++}²`, `c_{0,1}, c_{0,2} > 0`, `0 < scaleAlpha1Den f c₀ λ`) by `Papers.arxiv_2301_00690.scaleKernel_antitoneOn_lam_forces_zero`, `Papers.arxiv_2301_00690.not_antitoneOn_scaleAlpha1`, and `Papers.arxiv_2301_00690.not_monotoneOn_scaleAlpha` (with standing-hypothesis non-vacuity witness `Papers.arxiv_2301_00690.gamma_scale_refutation_nonvacuity`).
- **`Theorem 5.1 (b)` (`Paper5.tex:758`, `arXiv:2301.00690v1`)**: Refuted under standing Section 5 positive-support assumptions by `Papers.arxiv_2301_00690.not_tendsto_scaleAlpha_atTop` and `Papers.arxiv_2301_00690.scaleIre_not_isAdmissibleInClass_of_gt_split` (with standing-hypothesis non-vacuity witness `Papers.arxiv_2301_00690.gamma_scale_refutation_nonvacuity`).

No downstream results in the paper depend on `Lemma 5.1 (b)` or `Theorem 5.1 (b)` (`Example 5.1.1` and `Example 5.1.2` both rely exclusively on `Lemma 5.1 (a)` and `Theorem 5.1 (a)`, which are proved in full).

## Formalization Notes

All results in Sections 2, 3 (`Lemma 3.1`, `Theorem 3.1`, `Remark 3.1 (a)–(b)`), 4 (`Lemma 4.1`, `Theorem 4.1`, `Remark 4.1`, `Example 4.1.1`, `Example 4.1.2`), and 5 (`Lemma 5.1 (a)` primary branch, `Theorem 5.1 (a)`, `Example 5.1.1`, `Example 5.1.2`) of compiled `Paper5.tex` in `arXiv:2301.00690v1` hold and are proved under standard Lean axioms. The following mathematical discrepancies in `Paper5.tex` are formalized and documented:

1. **Incompatibility of `Lemma 5.1 (b)` and `Theorem 5.1 (b)` with Section 5 positive-support scale models (`Paper5.tex:746-758`, `arXiv:2301.00690v1`)**:
   - Under the standing assumption `Paper5.tex:663` (`supp(f) ⊆ ℝ_{++}²`), we have $Z_1, Z_2 > 0$ a.e. and $c_{0,1}, c_{0,2} > 0$. On the violation event $Z_2 / Z_1 < c_{0,1} / (c_{0,2} \lambda)$, the integrand $Z_1 (c_{0,1} - c_{0,2} \lambda Z_2 / Z_1)$ is strictly positive, so whenever `scaleAlpha1Den f c₀ λ > 0` and $\lambda > 1$, `scaleAlpha1Num f c₀ λ > 0`, giving `scaleAlpha1 f c₀ λ > 0 = scaleAlpha1 f c₀ 1` (`Papers.arxiv_2301_00690.scaleAlpha1_pos_of_gt_one`) and `scaleAlpha p₁ p₂ f c₀ λ < p₁ / (p₁ + p₂) = scaleAlpha p₁ p₂ f c₀ 1` (`Papers.arxiv_2301_00690.scaleAlpha_lt_of_gt_one`).
   - Consequently, on any non-degenerate Section 5 scale model: (i) `k(t, λ)` cannot be decreasing in $\lambda \in [1, \infty)$ unless $h_1 = 0$ on $(0, c_{0,1}/c_{0,2})$ because $k(t, 1) = 0$ (`Papers.arxiv_2301_00690.scaleKernel_antitoneOn_lam_forces_zero`); (ii) `α₁(λ)` cannot be decreasing and `α(λ)` cannot be increasing on $[1, \infty)$ (`Papers.arxiv_2301_00690.not_antitoneOn_scaleAlpha1`, `Papers.arxiv_2301_00690.not_monotoneOn_scaleAlpha`); (iii) `α(λ)` cannot diverge to $+\infty$ (`Papers.arxiv_2301_00690.not_tendsto_scaleAlpha_atTop`); and (iv) every $\alpha > p_1 / (p_1 + p_2)$ is inadmissible within $\mathcal{D}$, strictly dominated by $\delta_{p_1/(p_1+p_2)}^M$ (`Papers.arxiv_2301_00690.scaleIre_not_isAdmissibleInClass_of_gt_split`, consistent with `Theorem 3.1 (b)` / `Remark 3.1 (b)`). All standing hypotheses of these refutations are jointly verified on the Gamma model in `Papers.arxiv_2301_00690.gamma_scale_refutation_nonvacuity`.
   - Note also that the parenthetical decreasing-$t$ branch of `Lemma 5.1 (a)` (`Paper5.tex:743`, requiring $k(t, \lambda) = \frac{(\lambda - 1) h_1(\dots)}{(1 - t) h_2(\dots)}$ to be decreasing in $t \in (0, 1)$) cannot hold for continuous positive $h_1 / h_2$ due to the $(1 - t)^{-1}$ pole as $t \to 1^-$; the primary increasing-$t$ branch of `Lemma 5.1 (a)` (`scaleAlpha1_monotoneOn`) and all of `Theorem 5.1 (a)` hold and are proved in full.

2. **Scale-invariant relative loss in `Remark 3.1 (c)` (`Paper5.tex:232-236`, `arXiv:2301.00690v1`)**:
   - The source states the loss $L(\underline{\theta}, \underline{a}) = p_1 W(a_1/\theta_1 - 1) + p_2 W(a_2/\theta_2 - 1)$ with $W(1) = 0$ and monotone branches around $1$ (a centering slip for $W(0) = 0$ matching the shifted argument $a_i / \theta_i - 1$, formalized via `scaleRelLoss` with `IsBowlLoss W`), and asserts `Lemma 3.1` whenever $\delta_1 > \delta_2 > 0$ and $\underline{\theta} \in \Theta_0^+$.
   - Even with $W(0) = 0$, when $\delta_1 < \theta_1 < \theta_2$, both standardized ratios $\delta_i/\theta_i - 1$ can lie strictly below $0$ with $\delta_2/\theta_2 > \delta_1/\theta_1$, so convex averaging increases the loss (`Papers.arxiv_2301_00690.scaleRelLoss_counterexample` for $W(t) = t^2$, $p_1 = p_2 = 1$, $\alpha = 1/2$, $\underline{\theta} = (1, 100)$, $\underline{\delta} = (1/2, 1/10)$).
   - Repaired positive statements are proved in `Papers.arxiv_2301_00690.scaleRelLoss_mixedPoint_lt_of_eq` ($\theta_1 = \theta_2 > 0$, $\max\{0, (p_1 - p_2)/p_1\} < \alpha < 1$) and `Papers.arxiv_2301_00690.scaleRelLoss_mixedPoint_lt_of_le_fst` ($0 < \theta_1 < \theta_2$, $\theta_1 \le \delta_2 < \delta_1$, $\max\{0, (p_1 - p_2)/p_1\} \le \alpha < 1$).

3. **Second coordinate of $\underline{\delta}_{HP}$ and $\underline{\delta}_{PDT}$ in Eq. (4.14)–(4.15) (`Paper5.tex:388, 392`, `arXiv:2301.00690v1`)**:
   - In `Example 4.1.1`, displays Eq. (4.14) and Eq. (4.15) print $\max\{X_1, \alpha_0 X_1 + (1 - \alpha_0) X_2\}$ (resp. $\alpha_0^+$) in the second coordinate instead of $\max\{X_2, \dots\}$.
   - When $0 < \alpha_0 < 1$, at $\underline{x} = (1, 0)$ the literal printed formulas evaluate to $(\alpha_0, 1) \neq (\alpha_0, \alpha_0) = \underline{\delta}_R(1, 0)$ (`Papers.arxiv_2301_00690.bivNormalHwangPeddada_ne_bivNormalRestrictedMle_at_unit`), and neither lies in $\mathcal{D}$ when $p_1 \neq p_2$ (`bivNormalHwangPeddada_mem_locIreClass_iff`, `bivNormalTanPeddada_mem_locIreClass_iff`).
   - Replacing $X_1$ by $X_2$ in the second coordinate (`bivNormalHwangPeddadaCorrected`) recovers exact pointwise equality with $\underline{\delta}_R$ for $0 \le \alpha_0 \le 1$ (`Papers.arxiv_2301_00690.bivNormalHwangPeddadaCorrected_eq_restrictedMle`).

4. **Minor typographical slips in `Example 4.1.2` and `Example 5.1.2` (`Paper5.tex:403, 811, 819`, `arXiv:2301.00690v1`)**:
   - Line 403 describes $(X_1, X_2)$ as "independently and identically distributed" even though $(\theta_1, \sigma_1)$ and $(\theta_2, \sigma_2)$ are distinct location/scale parameters (formalized as independent marginals in `expProdPdf`).
   - Line 811 writes $\delta_{i,0}(\underline{X}) = \frac{\alpha_1+2}{\alpha_i+1} X_i$ in place of $\frac{\alpha_i+2}{\alpha_i+1} X_i$ (line 827 writes $\frac{\alpha_2+2}{\alpha_2+1} X_2$ correctly), and line 819 writes $\alpha_1 + \alpha_1 + 2$ in place of $\alpha_1 + \alpha_2 + 2$ in the numerator of $k(z, \lambda)$ (matching $h_2(z)$ at line 818). Both are formalized with the intended $\alpha_1 + \alpha_2 + 2$ and $(\alpha_i + 2)/(\alpha_i + 1)$ expressions.

## Module Map

- [`Papers/arxiv-2301.00690.lean`](Papers/arxiv_2301_00690/): Root module re-exporting all formalization leaves.
- [`Preliminaries.lean`](Papers/arxiv_2301_00690/Preliminaries.lean): Section 2 (`Definition 2.2` log-concavity and log-convexity on convex sets, `Property P1` cross-ratio characterization on open intervals, `Proposition 2.1` expectation inequalities under stochastic dominance, and bivariate Lebesgue density risk/admissibility bridges).
- [`GeneralInadmissibility.lean`](Papers/arxiv_2301_00690/GeneralInadmissibility.lean): Section 3 (`Assumption D1`, weighted bowl-shaped loss Eq. (3.1), mixed/isotonic regression estimators, `Lemma 3.1 (a)–(c)`, `Theorem 3.1 (a)–(b)`, and `Remark 3.1 (a)–(c)` including counterexample and sharp positive bounds for the scale-invariant relative loss).
- [`LocationAdmissibility.lean`](Papers/arxiv_2301_00690/LocationAdmissibility.lean): Section 4 (Eq. (4.1)–(4.12), location-equivariant estimators, BLEE optimality, quadratic risk expansion, tilted family likelihood-ratio and stochastic dominance, `Lemma 4.1`, `Theorem 4.1`, and `Remark 4.1`).
- [`LocationExampleBridges.lean`](Papers/arxiv_2301_00690/LocationExampleBridges.lean): Reusable second-moment integrability bounds, violation-set moment integrability, and dominated-convergence continuity bridges for bivariate location families.
- [`LocationExamples.lean`](Papers/arxiv_2301_00690/LocationExamples.lean): Section 4.1, `Example 4.1.1` (`Paper5.tex:371-395`, Eq. (4.13)–(4.15): bivariate normal location model, admissibility and dominance of isotonic regression estimators, restricted MLE `δ_R`, Hwang–Peddada `δ_{HP}`, and Tan–Peddada `δ_{PDT}`).
- [`LocationExpExample.lean`](Papers/arxiv_2301_00690/LocationExpExample.lean): Section 4.1, `Example 4.1.2` (`Paper5.tex:403-410`: independent exponential location model, marginal Laplace-type difference density, log-concavity, tail divergence `α_∞ = -∞`, admissibility, and dominance over the BLEE).
- [`ScaleRisk.lean`](Papers/arxiv_2301_00690/ScaleRisk.lean): Section 5 (Eq. (5.1)–(5.6), scale-equivariant estimators, BSEE optimality, quadratic risk expansion, and tilted conditional-moment representation).
- [`ScaleAdmissibility.lean`](Papers/arxiv_2301_00690/ScaleAdmissibility.lean): Section 5 (tilted family likelihood-ratio and stochastic dominance, `Lemma 5.1 (a)`, `Theorem 5.1 (a)`, and formal refutations of `Lemma 5.1 (b)` and `Theorem 5.1 (b)`).
- [`ScaleExampleBridges.lean`](Papers/arxiv_2301_00690/ScaleExampleBridges.lean): Product-measure moment reductions, scale-measure probability preservation, and definitional unfolding lemmas for bivariate scale families.
- [`ScaleExamples.lean`](Papers/arxiv_2301_00690/ScaleExamples.lean): Section 5.1, `Example 5.1.1` (`Paper5.tex:780-803`: independent gamma scale model, Beta-prime ratio density, conditional moments, admissibility, dominance over the BSEE, and refutation non-vacuity witness).
- [`ScalePowerExample.lean`](Papers/arxiv_2301_00690/ScalePowerExample.lean): Section 5.1, `Example 5.1.2` (`Paper5.tex:808-828`: independent power-function scale model, ratio and conditional moments, admissibility, and dominance over the BSEE).
