# Type-II Saddles and Probabilistic Stability of Stochastic Gradient Descent

Lean 4 formalization of the mathematical definitions, theorems, propositions, and proofs of Liu Ziyin, Botao Li, Tomer Galanti, and Masahito Ueda, *Type-II Saddles and Probabilistic Stability of Stochastic Gradient Descent* (`arXiv:2303.13093v1`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Type-II Saddles and Probabilistic Stability of Stochastic Gradient Descent*
- **Author(s)**: Liu Ziyin, Botao Li, Tomer Galanti, Masahito Ueda
- **Copyright**: Copyright © 2023 Liu Ziyin, Botao Li, Tomer Galanti, Masahito Ueda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.13093 (`arXiv:2303.13093v1`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical definition, proposition, theorem, equation, and proof in the compiled source (`version5_arxiv.tex`, Sections 3–5 and Appendices A.1, B.1–B.5) is formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with sharp repairs and public counterexamples for five minor boundary/typo discrepancies documented in [Formalization Notes](#formalization-notes). Empirical simulation figures and experimental training curves on CIFAR-10 / ResNet-18 / Adam (Sections 5.2, 5.4, and Appendices A.2–A.8) are non-theorem experimental plots outside formal proof scope.

## Module Map

| Module | Source Correspondence (`arXiv:2303.13093v1`) | Main Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2303_13093.lean`](Papers/arxiv_2303_13093/) | Umbrella export module | Re-exports all seven formalization modules below |
| [`Papers/arxiv_2303_13093/Defs.lean`](Papers/arxiv_2303_13093/Defs.lean) | Sections 3 & 4.1: Definition 1, Eqs. (3)–(4), Definition 2, Definition 3 (labelled `def:2` in `version5_arxiv.tex`), Eq. (10) | `IsTypeIISaddle`, `linearizedSGDIterate`, `projectedSGDIterate`, `projectedSGDIterate_eq_linearized`, `IsProbabilisticallyStable`, `IsLpStable`, `isLpStable_iff_bochner`, `IsLpStable.isProbabilisticallyStable`, `maximalLyapunovExponent`, `uniformBoolMeasure`, `bernoulliProductMeasure` |
| [`Papers/arxiv_2303_13093/RankOneStability.lean`](Papers/arxiv_2303_13093/RankOneStability.lean) | Section 4.2 & Appendix B.1: Eq. (5), Theorem 1, Eq. (7) | `rankOneOp`, `scalarSGDIterate`, `inner_linearizedSGDIterate_rankOne`, `rankOne_probabilisticStability_of_zero_step_pos`, `rankOne_probabilisticStability_iff`, `not_rankOne_probabilisticStability_of_symm_mean_zero`, `secondOrderExpansion_neg_iff`, `abs_integral_log_abs_one_sub_add_secondOrder_le`, `errata_rankOne_m_between_zero_and_one_counterexample`, `exists_rankOne_strictSaddle_probabilisticallyStable` |
| [`Papers/arxiv_2303_13093/MomentInstability.lean`](Papers/arxiv_2303_13093/MomentInstability.lean) | Section 4.3 & Appendix B.2: Theorem 2 (Parts 1 & 2), Proposition 2 | `exists_probabilisticallyStable_not_isLpStable`, `errata_half_threshold_counterexample`, `integral_linearizedSGDIterate_sub`, `not_tendsto_integral_convex_dist_of_escape_dir`, `exists_init_not_tendsto_integral_convex_dist`, `not_isLpStable_of_escape_dir`, `addHaar_setOf_isLpStable_eq_zero`, `volume_setOf_isLpStable_eq_zero`, `exists_strictSaddle_volume_isLpStable_zero` |
| [`Papers/arxiv_2303_13093/LyapunovStability.lean`](Papers/arxiv_2303_13093/LyapunovStability.lean) | Section 4.4 & Appendix B.3: Theorem 3, Eq. (12) | `stepCocycle`, `ae_tendsto_log_norm_stepCocycle_div`, `tendsto_integral_log_norm_stepCocycle_div`, `probabilisticStability_forall_iff_maximalLyapunovExponent_neg`, `log_le_maximalLyapunovExponent_le_log`, `log_lt_maximalLyapunovExponent_lt_log`, `probabilisticStability_of_expectation_log_norm_le_neg`, `errata_largest_eigenvalue_counterexample`, `exists_lyapunov_probabilisticallyStable_witness` |
| [`Papers/arxiv_2303_13093/SmallLearningRateStability.lean`](Papers/arxiv_2303_13093/SmallLearningRateStability.lean) | Section 4.4: Eqs. (13)–(14) (small-learning-rate stability at positive-definite expected Hessians) | `maximalLyapunovExponent_neg_of_posDef_expectation_small_lr`, `exists_posDef_small_lr_witness` |
| [`Papers/arxiv_2303_13093/NeuralInitAndPhases.lean`](Papers/arxiv_2303_13093/NeuralInitAndPhases.lean) | Sections 5.1, 5.3, Appendix A.1 & Appendix B.4: Theorem 4 | `twoLayerNet_zero_isTypeIISaddle`, `deepMLP_zero_isTypeIISaddle`, `errata_deepMLP_depth_one_counterexample`, `spredLoss_isTypeIISaddle`, `singleNeuronReLU_zero_isTypeIISaddle`, `deriv_u_reluLoss_zero` |
| [`Papers/arxiv_2303_13093/BilinearPhases.lean`](Papers/arxiv_2303_13093/BilinearPhases.lean) | Section 5.3 & Appendix B.5: Proposition 1, Phases Ia–IV | `bilinear_sub_eq_scalarSGDIterate`, `bilinear_add_eq_scalarSGDIterate`, `bilinear_phaseDiagram_iff`, `bilinear_minibatch_phaseDiagram_iff`, `bilinear_probabilisticStability_of_sub_and_add`, `errata_phaseDiagram_diagonal_init_counterexample`, `integral_twoPoint_log_abs_add`, `integral_twoPoint_log_abs_sub`, `isLpStable_two_bilinear_sub_twoPoint_iff`, `IsPhaseIa`–`IsPhaseIV`, `IsPhaseIa.dynamical_behavior`–`IsPhaseIV.dynamical_behavior` |

## Building & Checking

```bash
lake build
lake exe runLinter --no-build
```

## Formalization Notes

All line references below refer to the compiled preprint `version5_arxiv.tex` (`arXiv:2303.13093v1`). Note that in `version5_arxiv.tex`, the third `definition` environment (`IsLpStable` in Section 4.1, rendered as Definition 3) carries the raw LaTeX label `def:2`.

### 1. Moment Divergence Threshold in Appendix B.2 (`version5_arxiv.tex:723`)

- **Source location**: Appendix B.2, Proof of Theorem 2, `version5_arxiv.tex:721–739` (`arXiv:2303.13093v1`).
- **Discrepancy**: In constructing a two-point equiprobable distribution with $h(x_1) = 1/\lambda$ and $h(x_2) = c_0$ that is probabilistically stable yet fails $L_p$-norm stability, the text writes $|1 - \lambda c_0|^p > \frac{1}{2}$ (`line 723`) and then asserts $\frac{1}{2^t} |1 - \lambda c_0|^{pt} \not\to 0$ (`lines 737–739`). For $\frac{1}{2^t}|1 - \lambda c_0|^{pt} = \left(\frac{|1 - \lambda c_0|^p}{2}\right)^t$ to fail to converge to zero, the required threshold is $|1 - \lambda c_0|^p \ge 2$ (or strictly $|1 - \lambda c_0|^p > 2$ for divergence to $+\infty$).
- **Counterexample & Formalization**: When $\frac{1}{2} < |1 - \lambda c_0|^p < 2$, the paper's printed inequality holds yet $\mathbb{E}[\|z_t\|^p] = \|z_0\|^p (|1 - \lambda c_0|^p / 2)^t \to 0$, so the process is $L_p$-stable. This is explicitly verified in `Papers.arxiv_2303_13093.errata_half_threshold_counterexample` (`MomentInstability.lean`, with $\lambda = 1$, $p = 1$, $c_0 = 0$, where $|1 - \lambda c_0|^1 = 1 > 1/2$), while `exists_probabilisticallyStable_not_isLpStable` uses $|1 - \lambda c_0|^p = 3 > 2$.

### 2. Boundary Inequality Typo in Appendix B.1 (`version5_arxiv.tex:709`)

- **Source location**: Appendix B.1, Proof of Theorem 1, `version5_arxiv.tex:707–711` (`arXiv:2303.13093v1`).
- **Discrepancy**: The piecewise limit formula writes $\lim_{t\to\infty} \mathbb{P}(|n^\top w_t| < \epsilon) = 0$ if $m > 1$ (`line 709`), where $m = t\,\mathbb{E}_x[\log |1 - \lambda h_t|]$. The second case corresponds to positive Lyapunov exponent $\mathbb{E}_x[\log |1 - \lambda h_t|] > 0$ (i.e., $m > 0$ for $t \ge 1$).
- **Counterexample & Formalization**: `Papers.arxiv_2303_13093.errata_rankOne_m_between_zero_and_one_counterexample` (`RankOneStability.lean`) constructs a rank-1 process on $\mathbb{R}$ with $h_t = -1$, $\lambda = 1$, $\theta^* = 0$, and $\theta_0 = 1$, where $\mathbb{E}[\log|1 - \lambda h_0|] = \log 2 \in (0, 1)$, proving that probabilistic stability already fails and $\mathbb{P}(|n^\top(\theta_t - \theta^*)| < \varepsilon) \to 0$. `rankOne_probabilisticStability_iff` proves the sharp equivalence $\mathbb{E}[\log |1 - \lambda h_0|] < 0$ for $\mathbb{E}[\log |1 - \lambda h_0|] \neq 0$, and `not_rankOne_probabilisticStability_of_symm_mean_zero` verifies instability at the zero-exponent boundary.

### 3. Largest-Eigenvalue Stability Claim in Section 4.4 (`version5_arxiv.tex:296`)

- **Source location**: Section 4.4, `version5_arxiv.tex:296` (`arXiv:2303.13093v1`).
- **Discrepancy**: The text states that if $h^*(x)$ is the largest eigenvalue of $\hat{H}(x)$ and $1 - h^*(x) > 0$ for all $x$, then $\mathbb{E}_x[\log|1 - \lambda h^*(x)|] < 0$ implies $\theta_t \to_p 0$. Because $\hat{H}(x)$ may also have negative eigenvalues $h_-(x)$ with $|1 - \lambda h_-(x)| > 1$, bounding only the largest eigenvalue does not control the operator norm $\|I - \lambda \hat{H}(x)\|$ or the top Lyapunov exponent $\Lambda$.
- **Counterexample & Formalization**: `Papers.arxiv_2303_13093.errata_largest_eigenvalue_counterexample` (`LyapunovStability.lean`) constructs $\hat{H} = \mathrm{diag}(1/2, -1)$ on $\mathbb{R}^2$ with $\lambda = 1$, where the largest eigenvalue is $h^* = 1/2$ satisfying $1 - h^* = 1/2 > 0$ and $\mathbb{E}[\log|1 - \lambda h^*|] = \log(1/2) < 0$, yet from $\theta_0 = (0, 1)$ the second coordinate grows as $2^t$, refuting probabilistic stability. `probabilisticStability_of_expectation_log_norm_le_neg` formalizes the sharp corrected sufficient condition $\|I - \lambda \hat{H}_0\| \le |1 - \lambda h^*|$ almost surely.

### 4. Implicit Depth Hypothesis in Theorem 4 (`version5_arxiv.tex:363`)

- **Source location**: Section 5.3, Theorem 4, `version5_arxiv.tex:358–365`, and Appendix B.4 (`lines 815–825`) (`arXiv:2303.13093v1`).
- **Discrepancy**: Theorem 4 states that $(W^{(l)}, b^{(l)}) = 0$ is a Type-II saddle for a depth-$D$ network whenever it is not a local minimum of the expected loss. At $D = 1$, $f(x) = W^{(1)} x$ has no hidden layers and its sample gradient with respect to $W^{(1)}$ at zero is $-2 y x^\top$, which is nonzero whenever $x \neq 0$ and $y \neq 0$, violating condition (1) of Definition 1. The theorem holds for all multilayer networks of depth $D \ge 2$.
- **Counterexample & Formalization**: `Papers.arxiv_2303_13093.errata_deepMLP_depth_one_counterexample` (`NeuralInitAndPhases.lean`) verifies that at $D = 1$ with `dims = ![1, 1]`, $\sigma = \mathrm{id}$, and sample $(1, 1)$, $\theta = 0$ is not a Type-II saddle. `twoLayerNet_zero_isTypeIISaddle` and `deepMLP_zero_isTypeIISaddle` formalize both the two-layer architecture and general depth $D \ge 2$ multilayer perceptrons.

### 5. Off-Diagonal Initialization Condition in Proposition 1 (`version5_arxiv.tex:391–393`)

- **Source location**: Section 5.3, Proposition 1, `version5_arxiv.tex:391–393` (`arXiv:2303.13093v1`).
- **Discrepancy**: Proposition 1 states that for any $w_0, u_0 \in \mathbb{R} \setminus \{0\}$, $w_t - u_t \to_p 0 \iff \mathbb{E}_B[\log|1 - \lambda \chi|] < 0$ and $w_t + u_t \to_p 0 \iff \mathbb{E}_B[\log|1 + \lambda \chi|] < 0$. When $w_0 = u_0 \neq 0$ (respectively $w_0 = -u_0 \neq 0$), the decoupled mode $w_t - u_t \equiv 0$ (respectively $w_t + u_t \equiv 0$) vanishes identically at every step and therefore converges to $0$ in probability regardless of the sign of the Lyapunov exponent.
- **Counterexample & Formalization**: `Papers.arxiv_2303_13093.errata_phaseDiagram_diagonal_init_counterexample` (`BilinearPhases.lean`) verifies both diagonal counterexamples ($w_0 = u_0 = 1$ with $\chi = -1$, and $w_0 = 1, u_0 = -1$ with $\chi = 1$, where the Lyapunov exponent is $\log 2 > 0$ yet the corresponding mode is identically zero). `bilinear_sub_probabilisticStability_iff`, `bilinear_add_probabilisticStability_iff`, `bilinear_phaseDiagram_iff`, and `bilinear_minibatch_phaseDiagram_iff` formalize the exact equivalences under $w_0 \neq u_0$ and $w_0 \neq -u_0$.
