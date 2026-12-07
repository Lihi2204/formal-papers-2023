# Composite Federated Learning with Heterogeneous Data (`arXiv:2309.01795v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Uniform Subgradient Bound in Theorem 3.4 for Compact Convex Indicator Functions

- **Source Location**: `arXiv:2309.01795v1`, Section 3, Assumption 3.2 and Theorem 3.4 (proof in Section 6.3, Appendix).
- **Note**:
  Assumption 3.2 allows the regularizer $g : \mathbb{R}^d \to \mathbb{R} \cup \{\infty\}$ to satisfy either:
  1. every subgradient $\widetilde{\nabla} g(x) \in \partial g(x)$ has norm $\|\widetilde{\nabla} g(x)\| \le B_g$ for some finite constant $0 < B_g < \infty$, or
  2. $g = I_{\mathcal{C}}$ is the indicator function of a nonempty compact convex set $\mathcal{C} \subset \mathbb{R}^d$.

  Theorem 3.4 is stated simultaneously under Assumption 3.2 with a right-hand side containing $\frac{21\tau\eta\eta_g}{\mu n} B_g^2$, and its proof invokes $\|\widetilde{\nabla} g(x)\| \le B_g$ (Eq. (28) and subsequent steps in Section 6.3). However, when $g = I_{\mathcal{C}}$ for a nonempty compact convex set $\mathcal{C}$, the normal cone $\partial I_{\mathcal{C}}(x) = N_{\mathcal{C}}(x)$ is an unbounded cone at every boundary point $x \in \partial\mathcal{C}$ (and $\partial\mathcal{C}$ is always nonempty for a nonempty compact subset of $\mathbb{R}^d$), so no finite constant $B_g < \infty$ bounding $\|\widetilde{\nabla} g(x)\|$ exists. Consequently, the constant $B_g$ in Theorem 3.4 is undefined under the second bullet of Assumption 3.2.
- **Formalized Counterexample**:
  In `Papers/arxiv_2309_01795/Examples.lean`, `Papers.arxiv_2309_01795.compact_indicator_unbounded_subdifferential` constructs the compact convex singleton $\mathcal{C} = \{0\} \subset \mathbb{R}$ and proves that $g = I_{\{0\}}$ satisfies `IndicatorConvexRegularizer ({0} : Set ℝ) g`, while every $s \in \mathbb{R}$ lies in $\partial I_{\{0\}}(0)$, giving a counterexample to `∃ B_g : ℝ, BoundedSubgradRegularizer B_g g`.
- **Sharp Amended Statement**:
  In `Papers/arxiv_2309_01795/Convergence.lean`, Theorem 3.4 (`compositeFL_linear_convergence`) is formalized under the first branch (`BoundedSubgradRegularizer B_g g`), while `compositeFL_linear_convergence_indicator_general` proves the sharp bound for any nonempty closed convex indicator $g = I_{\mathcal{C}}$ without requiring a finite subgradient bound $B_g$ or Assumption 3.5 ($\nabla f(x^\star) = 0$):
  $$\mathbb{E}[\Omega^{R+1}] \le \left(1 - \frac{\mu\tilde{\eta}}{3}\right)^R \mathbb{E}[\Omega^1] + \frac{30\eta\eta_g}{\mu}\frac{\sigma^2}{nb} + \frac{6\tau\eta\eta_g}{\mu n}\|\nabla f(x^\star)\|^2.$$
  When Assumption 3.5 ($\nabla f(x^\star) = 0$) is added, the last term vanishes and recovers Corollary 3.6 (`compositeFL_linear_convergence_indicator`).

## Source & Attribution

- **Title**: *Composite federated learning with heterogeneous data*
- **Authors**: Jiaojiao Zhang, Jiang Hu, Mikael Johansson
- **arXiv**: [arXiv:2309.01795v1](https://arxiv.org/abs/2309.01795) (`v1`, latest `v1`)
- **Copyright**: Copyright © 2023 the author(s)
- **License**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer**: Adapted AI-generated Lean 4 formalization; provided without warranties; no endorsement by the original authors is implied.

## Scope & Overview

This formalization covers all theoretical definitions, algorithmic constructions, intermediate lemmas, and main convergence theorems of Sections 1–3 and Section 6 (Appendix) of `arXiv:2309.01795v1` on an arbitrary real Hilbert space `H`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 4 reports empirical simulation benchmarks on synthetic sparse logistic regression datasets and is outside the mathematical theorem scope; its $\ell_1$-regularized composite structure is instantiated concretely in `Examples.lean`.

### Key Mathematical Components

1. **Composite Federated Algorithm & Algebraic Equivalences (`Algorithm.lean`)**:
   - Defines the distributed composite objective $f(x) + g(x) = \frac{1}{n}\sum_{i=1}^n f_i(x) + g(x)$ (`avgObj`, `avgGrad`), the effective step size $\tilde{\eta} = \eta\eta_g\tau$ (`tEta`), and the exact stochastic iterates $x^r$, $c_i^r$, $u^r = P_{\tilde{\eta} g}(\bar{x}^r)$, $\hat{z}_{i,t}^r$, and $z_{i,t}^r$ of Algorithm 1.
   - Proves the equivalence between the compact local correction form (Eq. (7)) and the decoupled illustration form (Eq. (2)), zero-sum correction invariance (`sum_correction_eq_zero`), the Lyapunov discrepancy vector $\Lambda_i^r$ and potential $\Omega^r$ (Eq. (4)), and the single-worker $\tau = 2$ optimal fixed-point invariance of Section 6.2 (Algorithm 2).

2. **Regularity Assumptions & Stochastic Filtration (`Assumptions.lean`)**:
   - Formalizes Assumption 3.1 (`LocalSmoothStrongConvex`, $\mu$-strong convexity and $L$-smoothness of each $f_i$, implying $\mu$-strong convexity and $L$-smoothness of $f$ and $\mu \le L$), Assumption 3.2 (`BoundedSubgradRegularizer` for uniform subgradient bound $B_g$, and `IndicatorConvexRegularizer` for $g = I_{\mathcal{C}}$), Assumption 3.3 (`FilteredStochasticGradients` with filtration $\mathcal{F}_t^r$, unbiasedness, and variance bound $\sigma^2/b$), and Assumption 3.5 (`InteriorOptimalGradZero`, $\nabla f(x^\star) = 0$).
   - Proves the proximal displacement bound $\|P_{\beta g}(\omega) - \omega\| \le \beta B_g$ (Eq. (28)), optimality gradient bound $\|\nabla f(x^\star)\| \le B_g$, nonexpansiveness of indicator proximal steps, progressive $\mathcal{F}_t^r$-measurability and $L^2$-integrability of all iterates, and the $1/(nb)$ multi-worker variance reduction (Eq. (16)).

3. **Lyapunov Descent & Client-Drift Bounds (`Lemmas.lean`, `Drift.lean`)**:
   - Proves the proximal three-point inequality (`proximalOp_three_point_le`, Eq. (20)), Lemma 6.1 bounding $\mathbb{E}[\|\Lambda^{r+1} - \overline{\Lambda}^{r+1}\|^2]$ (`expect_lambda_diff_sq_sub_le`, Eq. (14)), Lemma 6.2 bounding $\mathbb{E}[\|P_{\tilde{\eta} g}(\bar{x}^{r+1}) - x^\star\|^2]$ (`expect_preProx_sub_opt_sq_le`, Eq. (17)), and Lemma 6.3 bounding the cumulative client drift $\sum_{t=0}^{\tau-1}\sum_{i=1}^n \mathbb{E}[\|z_{i,t}^r - P_{\tilde{\eta} g}(\bar{x}^r)\|^2]$ in both the bounded-subgradient regime (`expect_local_drift_sum_sq_le`, Eq. (26)) and the convex-indicator regime (`expect_local_drift_sum_sq_le_of_indicator`).

4. **Linear Convergence Theorems & Concrete Witnesses (`Convergence.lean`, `Examples.lean`)**:
   - Formalizes the step-size regime $\tilde{\eta} = \eta\eta_g\tau \le \mu/(150 L^2)$ with $\eta_g = \sqrt{n}$ (`StepSizeChoice`, Eq. (5)), one-step Lyapunov contraction (`lyapunov_one_step_contraction`, `lyapunov_one_step_contraction_indicator`, Eq. (33)), **Theorem 3.4** (`compositeFL_linear_convergence`), **Corollary 3.6** (`compositeFL_linear_convergence_indicator`), and a sharp convex-indicator convergence theorem without interiority (`compositeFL_linear_convergence_indicator_general`).
   - Instantiates all hypotheses jointly on a heterogeneous two-worker $\ell_1$-regularized quadratic problem and a closed unit-ball indicator problem in `EuclideanSpace ℝ (Fin 2)` (`Examples.lean`).

## Module Map & Source Correspondence

| Source Reference (`arXiv:2309.01795v1`) | Lean Module | Key Declarations (`Papers.arxiv_2309_01795.*`) |
|:--- |:--- |:--- |
| Section 1, Eq. (1) | `Papers/arxiv_2309_01795/Algorithm.lean` | `avgObj`, `avgGrad` |
| Section 2, Algorithm 1, Eq. (2) | `Papers/arxiv_2309_01795/Algorithm.lean` | `tEta`, `xBarSeq`, `corrSeq`, `preProxGlobal`, `zHatSeq`, `zSeq`, `algOutput` |
| Section 6.1 (Appendix), Eqs. (7)–(12) | `Papers/arxiv_2309_01795/Algorithm.lean` | `zHatSeq_eq_sub_sum`, `decoupled_update_laws`, `sum_correction_eq_zero`, `zHat_succ_illustration`, `lambdaVec_succ_eq_sum` |
| Section 6.2 (Appendix), Algorithm 2 | `Papers/arxiv_2309_01795/Algorithm.lean` | `single_worker_tau_two_fixedPoint` |
| Section 3, Assumption 3.1 | `Papers/arxiv_2309_01795/Assumptions.lean` | `LocalSmoothStrongConvex`, `avgObj_strongConvexOn`, `avgObj_hasLipschitzGrad`, `mu_le_L` |
| Section 3, Assumption 3.2; Section 6.3, Eq. (28) | `Papers/arxiv_2309_01795/Assumptions.lean` | `BoundedSubgradRegularizer`, `norm_proximalOp_sub_le`, `norm_avgGrad_le_of_isMin`, `IndicatorConvexRegularizer`, `norm_proximalOp_sub_proximalOp_le_of_indicator` |
| Section 3, Assumption 3.3; Section 6.3, Eq. (16) | `Papers/arxiv_2309_01795/Assumptions.lean` | `FilteredStochasticGradients`, `stronglyMeasurable_iterates`, `memLp_iterates`, `integral_norm_sum_noise_sq_le` |
| Section 3, Assumption 3.5 | `Papers/arxiv_2309_01795/Assumptions.lean` | `InteriorOptimalGradZero` |
| Section 3, Eq. (4) | `Papers/arxiv_2309_01795/Algorithm.lean`, `Convergence.lean` | `lambdaVec`, `lyapunovOmega`, `expectLyapunovOmega` |
| Section 6.3 (Appendix), Lemma 6.1 (Eq. (14)) | `Papers/arxiv_2309_01795/Lemmas.lean` | `expect_lambda_diff_sq_sub_le` |
| Section 6.3 (Appendix), Lemma 6.2 (Eqs. (17), (20)) | `Papers/arxiv_2309_01795/Lemmas.lean` | `proximalOp_three_point_le`, `expect_preProx_sub_opt_sq_le` |
| Section 6.3 (Appendix), Lemma 6.3 (Eq. (26)) | `Papers/arxiv_2309_01795/Drift.lean` | `expect_local_drift_sum_sq_le`, `expect_local_drift_sum_sq_le_of_indicator` |
| Section 3, Eq. (5), **Theorem 3.4**; Section 6.3, Eq. (33) | `Papers/arxiv_2309_01795/Convergence.lean` | `StepSizeChoice`, `lyapunov_one_step_contraction`, `compositeFL_linear_convergence` |
| Section 3, **Corollary 3.6** & boundary-free indicator theorem | `Papers/arxiv_2309_01795/Convergence.lean` | `lyapunov_one_step_contraction_indicator`, `compositeFL_linear_convergence_indicator`, `compositeFL_linear_convergence_indicator_general` |
| Non-vacuity witnesses & compact-indicator counterexample | `Papers/arxiv_2309_01795/Examples.lean` | `compositeFL_linear_convergence_witness`, `compositeFL_linear_convergence_indicator_witness`, `compact_indicator_unbounded_subdifferential` |
