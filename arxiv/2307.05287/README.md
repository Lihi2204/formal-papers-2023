# Lean 4 Formalization of `arXiv:2307.05287v1`

Lean 4 formalization of:

> Chenzheng Guo, Jing Zhao, and Qiao-Li Dong, *"A stochastic two-step inertial Bregman proximal alternating linearized minimization algorithm for nonconvex and nonsmooth problems"*, `arXiv:2307.05287v1` (2023).

All declarations live in `namespace Papers.arxiv_2307_05287` and are exported through `Papers/arxiv_2307_05287.lean`. Every theorem is proved with zero `sorry`s under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Summary

This formalization covers all mathematical definitions, assumptions, lemmas, propositions, and theorems in Sections 2–4 and Appendices A–B of `arXiv:2307.05287v1` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- Product Hilbert space `WithLp 2 (Ex × Ey)` (`BlockSpace Ex Ey`) and `EuclideanSpace ℝ (Fin d)`.
- Limiting subdifferential `VariationalAnalysis.limitingSubdiff`, KŁ property `VariationalAnalysis.SatisfiesSubdiffKLOn`, and semialgebraic KŁ theorem (`VariationalAnalysis.IsSemialgebraicEReal`).
- Bregman divergence `Optimization.bregmanDivergence`, omega-limit sets `TauCeti.omegaLimitSet`, and Łojasiewicz profiles `TauCeti.lojasiewiczProfile`.
- Almost-supermartingale convergence (`MeasureTheory.IsAlmostSupermartingale`) and conditional independence (`ProbabilityTheory.CondIndepFun`, `ProbabilityTheory.iCondIndepFun`).

Four verified discrepancies in the compiled `arXiv:2307.05287v1` source are documented below under `## Formalization Notes`, with compiling genuine-carrier counterexamples in `ErrataCounterexamples.lean` and sharp repairs proved together with all downstream theorems.

Section 5 (*Numerical experiments*: sparse nonnegative matrix factorization on the Yale and ORL face databases and blind image-deblurring on Kodim images, Figures 1–12) consists of empirical numerical experiments and plots, and Section 6 (*Conclusion*) is concluding narrative.

## Formalization Notes

For each of the four verified discrepancies in `A_stochastic_two-step_inertial_Bregman_proximal_alternating_linearized_minimization_algorithm.tex` (`arXiv:2307.05287v1`), we prove a genuine-carrier counterexample under standard Lean axioms in `Papers/arxiv_2307_05287/ErrataCounterexamples.lean` and prove a sharp repair together with all downstream results.

### 1. SAGA `y`-block variance constants and `(A.9)` norm exponent (Proposition 3.1, Appendix A Lemma 6.2)

- **Source location**: Section 3, Proposition 3.1 (`A_stochastic_two-step_inertial_Bregman_proximal_alternating_linearized_minimization_algorithm.tex:465-466`), Appendix A, Lemma 6.2 (equations `(A.3)`–`(A.4)`, lines `2030-2048`), and equation `(A.9)` (lines `2129-2135`), `arXiv:2307.05287v1`.
- **Note**:
  1. Appendix A Lemma 6.2 and Proposition 3.1 state the SAGA variance-reduction constants as $V_1 = 16 N^2 \gamma^2 / b$ and $V_2 = 4 N \gamma / \sqrt{b}$, where $\gamma = \max\{\gamma_1, \gamma_2\}$. In the proof of Appendix A Lemma 6.2, the term $\|x_{k+1} - x_k\|^2$ carries coefficient $8 N^2 / b$ (independent of $\gamma$), while the inertial terms carry coefficient $16 N^2 \gamma^2 / b$. Consequently, the stated constants $V_1 = 16 N^2 \gamma^2 / b$ and $V_2 = 4 N \gamma / \sqrt{b}$ fail whenever $\gamma < 1/\sqrt{2}$ (for example, in the non-inertial case $\gamma_1 = \gamma_2 = 0$, where $V_1 = V_2 = 0$ even though $x_{k+1} \neq x_k$).
  2. Equation `(A.9)` (lines `2133-2134`) prints squared norms $\|\cdot\|^2$ inside $\Gamma_{k+1}$, whereas `(A.4)` and Definition 3.4 require unsquared norms $\|\cdot\|$.
- **Counterexample**: `Papers.arxiv_2307_05287.counterexample_saga_lemmaA2_paper_constants` (`ErrataCounterexamples.lean`) constructs an explicit $n = 2$, $b = 1$ polynomial problem on $\mathbb{R} \times \mathbb{R}$ ($H_1(x,y) = \tfrac{1}{2} x y^2$, $H_2 = -H_1$) with $\gamma_1 = \gamma_2 = 0$ satisfying all standing hypotheses, where both `(A.3)` and `(A.4)` with $V_1 = 16 N^2 \gamma^2 / b = 0$ and $V_2 = 4 N \gamma / \sqrt{b} = 0$ strictly fail.
- **Sharp repair**: In `SAGAVariance.lean`, we prove the sharp bounds with $V_1 = 8 N^2 \max(1, 2\gamma^2) / b$ and $V_2 = 4 N \max(1/\sqrt{2}, \gamma) / \sqrt{b}$ (`saga_mse_y_bound`, `saga_l1_y_bound`, `isVarianceReducedEstimator_saga`) and unsquared norms in $\Gamma_{k+1}$ (`vGamma_sagaV_eq`). Under the additional condition $1 \le 2\gamma^2$, we also recover the exact printed constants $16 N^2 \gamma^2 / b$ and $4 N \gamma / \sqrt{b}$ (`saga_mse_y_bound_of_ge`, `saga_l1_y_bound_of_ge`, `isVarianceReducedEstimator_saga_of_gamma_ge`).

### 2. Misprinted step index in SARAH conditional $L^1$ bound (Appendix B Lemma 6.1)

- **Source location**: Appendix B, Lemma 6.1 (`A_stochastic_two-step_inertial_Bregman_proximal_alternating_linearized_minimization_algorithm.tex:2283-2301`, specifically line `2296` and repeated at line `2425`), `arXiv:2307.05287v1`.
- **Note**: The conditional $L^1$ inequality prints step-$k$ iterates $(u_k, y_k)$ and $(x_{k+1}, v_k)$ inside the right-hand side $\sqrt{1 - 1/p}\,(\|\widetilde{\nabla}_x(u_k, y_k) - \nabla_x H(u_k, y_k)\| + \|\widetilde{\nabla}_y(x_{k+1}, v_k) - \nabla_y H(x_{k+1}, v_k)\|)$ instead of the step-$(k-1)$ iterates $(u_{k-1}, y_{k-1})$ and $(x_k, v_{k-1})$ matching the $\mathcal{F}_k$-measurable quantity $\Gamma_k$ defined in `(B.1)` (line `2436`) and used downstream at line `2451`. On the full-gradient refresh event $\{p_k = 0\}$, the right-hand side vanishes while the conditional expectation on the left-hand side is strictly positive.
- **Counterexample**: `Papers.arxiv_2307_05287.counterexample_sarah_lemmaB1_l1_misprint` (`ErrataCounterexamples.lean`) constructs an explicit SARAH step with $p = 2$, $n = 2$, $b = 1$, and zero inertia where the printed step-$k$ inequality fails with positive probability on the refresh event.
- **Sharp repair**: `Papers.arxiv_2307_05287.sarah_l1_bound` and `isVarianceReducedEstimator_sarah` (`SARAHVariance.lean`) prove the inequality with the intended step-$(k-1)$ right-hand side $\sqrt{1 - 1/p}\,(\|\widetilde{\nabla}_x(u_{k-1}, y_{k-1}) - \nabla_x H(u_{k-1}, y_{k-1})\| + \|\widetilde{\nabla}_y(x_k, v_{k-1}) - \nabla_y H(x_k, v_{k-1})\|)$ and the exact constants $V_1, V_2, V_\Upsilon, \rho$.

### 3. Expectation KŁ inequality and finite-step $\vartheta = 0$ convergence on infinite probability spaces (Lemma 4.4, Theorem 4.2(iii))

- **Source location**: Section 4, Lemma 4.4 (`A_stochastic_two-step_inertial_Bregman_proximal_alternating_linearized_minimization_algorithm.tex:1149-1153`, citing Lemma 4.5 of `[DT]` at line `1199`) and Theorem 4.2(iii) (lines `1437-1445`), `arXiv:2307.05287v1`.
- **Note**: Lemma 4.4 states that if $\Phi$ is semialgebraic with KŁ exponent $\vartheta \in [0, 1)$, then an expectation-level KŁ inequality $\varphi'(\mathbb{E}[\Phi(z_k) - \Phi_k^*])\,\mathbb{E}\operatorname{dist}(0, \partial\Phi(z_k)) \ge 1$ holds for all sufficiently large $k$ on an arbitrary probability space, and Theorem 4.2(iii) deduces finite-step attainment $\mathbb{E}\Phi(z_k) = \mathbb{E}\Phi(z^*)$ when $\vartheta = 0$. Both fail on infinite probability spaces: a stochastic variance-reduced run with a geometric stopping time $T \sim \mathrm{Geom}(1/2)$ on $\Phi(x, y) = |x|$ (which is semialgebraic with KŁ exponent $\vartheta = 0$ everywhere) satisfies all standing hypotheses and Assumption 3.2, yet $\mathbb{E}\operatorname{dist}(0, \partial\Phi(z_k)) = 2^{-k} \to 0$ while $\mathbb{E}\Phi(z_k) > \mathbb{E}\Phi(z^*) = 0$ for every $k \in \mathbb{N}$ and $\varphi'(\mathbb{E}[\Phi(z_k) - \Phi_k^*])\,\mathbb{E}\operatorname{dist}(0, \partial\Phi(z_k))$ cannot stay bounded below by $1$ for any $\vartheta \in [0, 1)$ and any desingularizing profile $\varphi(r) = a r^{1-\vartheta}/(1-\vartheta)$.
- **Counterexample**: `Papers.arxiv_2307_05287.counterexample_lemma44_and_theorem42_iii` (`ErrataCounterexamples.lean`) formally disproves both the general-space statement of Lemma 4.4 (for all $\vartheta \in [0, 1)$, all $a > 0$, all $m$, and all nondecreasing $\Phi_k^* \to \mathbb{E}\Phi(z^*)$) and Theorem 4.2(iii) on this genuine $\mathbb{R} \times \mathbb{R}$ problem.
- **Sharp repair**:
  1. In `LimitPoints.lean`, we formalize the expectation KŁ property explicitly as `HasExpectationKLExponent` and prove it unconditionally on every finite probability space (`hasExpectationKLExponent_of_fintype`) and for deterministic runs (`hasExpectationKLExponent_of_subsingleton`).
  2. In `ConvergenceKL.lean` and `ConvergenceRates.lean`, we prove Theorems 4.1 and 4.2(i)–(iii) under `HasExpectationKLExponent` (`theorem41_finite_length`, `theorem42_linear_rate`, `theorem42_sublinear_rate`, `theorem42_finite_step_zero_le`, `theorem42_finite_step_zero`, `theorem42_finite_step_zero_of_twoSided`), together with unconditional finite-space corollaries (`theorem41_finite_length_of_fintype`, `theorem42_linear_rate_of_fintype`, `theorem42_sublinear_rate_of_fintype`).

### 4. Missing desingularizing function $\varphi$ in $\Delta_{p,q}$ (Theorem 4.1(i), equation `(3.16)`)

- **Source location**: Section 4, Theorem 4.1(i) (equation `(3.16)`, `A_stochastic_two-step_inertial_Bregman_proximal_alternating_linearized_minimization_algorithm.tex:1208-1218`), `arXiv:2307.05287v1`.
- **Note**: The statement of Theorem 4.1(i) at line `1218` defines $\Delta_{p,q} = \mathbb{E}[\Psi_p - \Phi_p^*] - \mathbb{E}[\Psi_q - \Phi_q^*]$, leaving out the desingularizing function $\varphi$. Because $\mathbb{E}[\Psi_m - \Phi_m^*]$ scales quadratically in the distance to the minimizer on $\Phi(x, y) = \tfrac{1}{2} x^2$ whereas the left-hand side of `(3.16)` scales linearly, the bound with $\Delta_{p,q}$ without $\varphi$ fails for all sufficiently large $m$ (whereas the proof at line `1351` actually uses $\Delta_{p,q} = \varphi(\mathbb{E}[\Psi_p - \Phi_p^*]) - \varphi(\mathbb{E}[\Psi_q - \Phi_q^*])$).
- **Counterexample**: `Papers.arxiv_2307_05287.counterexample_theorem41_eq316_without_phi` (`ErrataCounterexamples.lean`) constructs a deterministic gradient-descent run on $\Phi(x, y) = \tfrac{1}{2} x^2$ satisfying all hypotheses of Theorem 4.1 where `(3.16)` with the statement's $\varphi$-free $\Delta_{p,q}$ fails for every $m \ge 4$.
- **Sharp repair**: `Papers.arxiv_2307_05287.theorem41_finite_length` (`ConvergenceKL.lean`) proves `(3.16)` with the intended definition $\Delta_{m, i+1} = \varphi(\mathbb{E}[\Psi_m - \Phi_m^*]) - \varphi(\mathbb{E}[\Psi_{i+1} - \Phi_{i+1}^*])$ matching line `1351`.

## Module Map

| Module | Paper Coverage | Key Declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2307_05287.lean` | Umbrella export | Re-exports all 11 modules below |
| `Preliminaries.lean` | Section 2: Defs 2.1–2.3, Lemmas 2.1–2.3 | `HasKLExponentAt`, `exists_hasKLExponentAt_of_isSemialgebraicEReal_comp`, `IsConvexEReal`, `IsStronglyConvexEReal`, `bregmanDivergence_eq_inner_grad`, `abs_sub_sub_inner_grad_le`, `bregman_two_step_prox_le`, `bregman_sufficient_decrease` |
| `Minibatch.lean` | Ostrowski connectedness, Appendix A Lemma 6.1, minibatch combinatorics | `isConnected_omegaLimitSet_of_isBounded_of_tendsto_dist_zero`, `condExp_norm_sum_sq_eq_of_iCondIndepFun`, `avg_powersetCard_sum_eq`, `avg_powersetCard_norm_sub_sq_le`, `tendsto_geom_conv_zero` |
| `Defs.lean` | Section 1 `(MP)`, Section 3 Assumptions 3.1–3.2, Algorithm 3.1 | `BlockSpace`, `StandingAssumptions`, `InertialSchedule`, `Assumption41`, `IsSTiBPALMRun` |
| `Estimators.lean` | Section 3 Defs 3.1–3.4, Lemma 3.1, non-vacuity witness | `sgdGradX`, `sagaGradX`, `sarahGradXStep`, `IsVarianceReducedEstimator`, `supermartingale_convergence`, `exists_nontrivial_standingAssumptions_and_run` |
| `SAGAVariance.lean` | Appendix A Lemmas 6.2–6.4, Prop 3.1 (SAGA) | `IsSAGARun`, `saga_mse_x_bound`, `saga_mse_y_bound`, `saga_l1_x_bound`, `saga_l1_y_bound`, `saga_geom_decay`, `saga_estimator_conv`, `isVarianceReducedEstimator_saga`, `isVarianceReducedEstimator_saga_of_gamma_ge` |
| `SARAHVariance.lean` | Appendix B Lemmas 6.1–6.3, Prop 3.1 (SARAH) | `IsSARAHRun`, `sarah_mse_bound`, `sarah_l1_bound`, `sarah_geom_decay`, `sarah_estimator_conv`, `isVarianceReducedEstimator_sarah` |
| `LyapunovSubgradient.lean` | Section 4 `(3.1)`, Lemmas 4.1–4.2 | `lyapunovSeq`, `lyapunov_telescope_bound`, `lyapunov_summable_diff_sq`, `subgradBlock`, `toDual_subgradBlock_mem_limitingSubdiff`, `condExp_subgradBlock_le`, `exists_condExp_subgradBlock_le_of_isBounded` |
| `LimitPoints.lean` | Section 4 Lemmas 4.3–4.4 | `lemma43_limit_points`, `HasExpectationKLExponent`, `hasExpectationKLExponent_of_fintype`, `hasExpectationKLExponent_of_subsingleton` |
| `ConvergenceKL.lean` | Section 4 Theorem 4.1 | `convK1`, `convK2`, `convK3`, `theorem41_finite_length`, `theorem41_finite_length_of_fintype` |
| `ConvergenceRates.lean` | Section 4 Theorem 4.2 | `theorem42_linear_rate`, `theorem42_sublinear_rate`, `theorem42_finite_step_zero_le`, `theorem42_finite_step_zero`, `theorem42_finite_step_zero_of_twoSided`, `theorem42_linear_rate_of_fintype`, `theorem42_sublinear_rate_of_fintype` |
| `ErrataCounterexamples.lean` | Compiling counterexamples for `## Formalization Notes` | `counterexample_saga_lemmaA2_paper_constants`, `counterexample_sarah_lemmaB1_l1_misprint`, `counterexample_lemma44_and_theorem42_iii`, `counterexample_theorem41_eq316_without_phi` |

## Source & Attribution

- **Title**: *A stochastic two-step inertial Bregman proximal alternating linearized minimization algorithm for nonconvex and nonsmooth problems*
- **Authors / Creators**: Chenzheng Guo, Jing Zhao, Qiao-Li Dong
- **Copyright**: Copyright © 2023 Chenzheng Guo, Jing Zhao, Qiao-Li Dong
- **Source**: `arXiv:2307.05287v1` (<https://arxiv.org/abs/2307.05287>)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — canonical URI <https://creativecommons.org/licenses/by/4.0/>, full legal code <https://creativecommons.org/licenses/by/4.0/legalcode>
- **Warranties**: Provided as-is without warranties of any kind (see CC BY 4.0 Section 5, <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation Notice**: This directory contains an AI-generated Lean 4 formalization and accompanying documentation adapted from the `arXiv:2307.05287v1` preprint. Mathematical definitions, statements, and proofs were translated and verified in Lean 4, including sharp repairs and counterexamples for four verified source discrepancies documented under `## Formalization Notes`.
- **Non-Endorsement**: No endorsement of this adaptation by the original authors is implied.
