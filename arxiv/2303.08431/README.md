# Formalization of `arXiv:2303.08431v5`: Policy Gradient for Nearly Linear-Quadratic Regulators

> This formalization is of v5 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical statement discrepancies identified while formalizing Yinbin Han,
Meisam Razaviyayn, and Renyuan Xu, *"Policy Gradient Converges to the Globally Optimal Policy for
Nearly Linear-Quadratic Regulators"* (`arxiv.tex`,
`arXiv:2303.08431v5`), together with compiling Lean 4 counterexamples and amended theorems.

### 1. Assumption 4.1 Codomain Dimension (`arxiv.tex:373`)

- **Paper statement**: Assumption 4.1 writes $\phi : \mathbb{R}^n \to \mathbb{R}^m$ (`arxiv.tex:373`),
  whereas Section 2 (`arxiv.tex:200--202`) defines $\phi(x) = (\phi_1(x), \dots, \phi_d(x))^\top \in \mathbb{R}^d$.
- **Formalization**: `FeatureAssump` (`Papers/arxiv_2303_08431/Defs.lean`) uses the consistent
  codomain `EuclideanSpace ℝ (Fin d)`.

### 2. Example 4.2 Polynomial Kernel Bounds (`arxiv.tex:379--405`)

- **Paper statement discrepancies**:
  1. **Degree zero (`arxiv.tex:380`)**: Example 4.2 allows integers $N_i \ge 0$. When $N_i = 0$
     and $\alpha_i > 0$, the empty product gives $\phi_i(0) = \alpha_i \ne 0$, violating the
     normalization $\phi(0) = 0$ required by Assumption 4.1.
  2. **Dimension exponent (`arxiv.tex:380, 398, 402`)**: Example 4.2 writes fixed powers $n^2$
     and $n^3$ inside the square-root sums for $\ell$ and $\ell'$. Since each vector $w_j^i \in
     \{-1, 1\}^n$ has Euclidean norm $\sqrt{n}$, the product over $N_i$ factors contributes $(\sqrt{n})^{N_i}$,
     so the sharp dimensional coefficient inside the squared sums is $n^{N_i}$.
  3. **Local vs. global Lipschitzness (`arxiv.tex:380`)**: Polynomial maps of degree $N_i \ge 2$
     satisfy the Lipschitz and gradient-Lipschitz bounds only on `Metric.closedBall 0 M₀` rather
     than globally on $\mathbb{R}^n$.
- **Counterexamples (`Papers/arxiv_2303_08431/PolynomialKernel.lean`)**:
  - `prop_kernel_deg_zero_counterexample`: exhibits `N = ![0]`, `α = ![1]` with `polyKernel N α w 0 ≠ 0`.
  - `prop_kernel_not_global_lip`: proves `polyKernel` of degree `2` has no global Lipschitz constant on $\mathbb{R}^1$.
  - `prop_kernel_paper_counterexample` and `not_prop_kernel_paperPolyLip`: for `n = 2`, `d = 1`,
    `N = ![3]`, `M₀ = 1`, `x = (7/10, 7/10)`, `y = (3/5, 3/5) ∈ closedBall 0 1`, proves
    `paperPolyLip 2 N α 1 * ‖x - y‖ < ‖polyKernel N α w x - polyKernel N α w y‖`.
  - `prop_kernel_paper_grad_counterexample` and `not_prop_kernel_paperPolyGradLip`: for `n = 2`,
    `d = 1`, `N = ![4]`, `M₀ = 1`, `x = (7/10, 7/10)`, `y = (3/5, 3/5) ∈ closedBall 0 1`, proves
    `paperPolyGradLip 2 N α 1 * ‖x - y‖ < ‖fderiv ℝ (polyKernel N α w) x - fderiv ℝ (polyKernel N α w) y‖`.
- **Amended result (`Papers/arxiv_2303_08431/PolynomialKernel.lean`)**:
  - `prop_kernel_repaired` proves `polyKernel N α w 0 = 0`, global differentiability, and the sharp
    `repairedPolyLip` and `repairedPolyGradLip` bounds on `Metric.closedBall 0 M₀` for `∀ i, 1 ≤ N i`.

### 3. Proposition 4.6 Design-Matrix Sample Complexity (`arxiv.tex:461--481`)

- **Paper statement discrepancies**:
  1. **Minus-sign threshold (`arxiv.tex:476`)**: The proof defines
     $N_0 := (d_1\sqrt{n+p+d} - \sqrt{\tfrac{1}{d_2}\log(2/\nu)})^2$. Taking $\nu = 2\exp(-d_2 d_1^2 (n+p+d)) \in (0, 1)$
     makes $N_0 = 0$, allowing $N = 1$ even when $n + p + d \ge 2$ (`Φ_Nᵀ Φ_N` is singular with probability `1`).
  2. **$\nu$-independence (`arxiv.tex:462`)**: Proposition 4.6 states invertibility for all $N \gtrsim n+p+d$
     independently of $\nu \in (0, 1)$. Under Algorithm 2's control law (`u₀ ∼ (1/2) N(0, I_p) + (1/2) δ_0`),
     all $N$ controls vanish simultaneously with probability $(1/2)^N$, rendering the design matrix singular
     and violating probability $1 - \nu$ whenever $\nu < (1/2)^N$.
- **Counterexamples (`Papers/arxiv_2303_08431/DesignMatrixCounterexamples.lean`)**:
  - `prop_inv_design_minus_sign_counterexample`: satisfies `FeatureAssump` and `InitDistrAssump` on
    `EuclideanSpace ℝ (Fin 1)` and refutes both the symbolic `(d₁, d₂)` threshold and `(prop41D1, prop41D2)`
    under `alg2SampleMeasure`.
  - `prop_inv_design_nu_indep_counterexample`: proves that for every `N : ℕ`, choosing `ν = (1/2)^(N + 1)`
    forces `(alg2SampleMeasure μ₀ 1 N).real {ω | IsUnit (Φ_Nᵀ Φ_N)} ≤ 1 - (1/2)^N < 1 - ν`.
- **Amended result (`Papers/arxiv_2303_08431/ParameterRecovery.lean`)**:
  - `prop_inv_design_matrix_repaired` proves invertibility and exact `(A, B, C, P, linK1, linK2, linK)`
    recovery with probability at least `1 - ν` above the additive threshold
    `(prop41D1 ℓ D₀ σ_x * √(n + p + d) + √((1 / prop41D2 ℓ D₀ σ_x) * log(2 / ν)))^2 < N`.

### 4. Theorem 4.7 Landscape Radius, `arxiv.tex:598`, and Part (b) (`arxiv.tex:489--502, 598`)

- **Paper statement discrepancies**:
  1. **Missing `Γ^3 D₀` in `δ` (`arxiv.tex:497, 598`)**: Multiplying $C_1 = \frac{4c^3 \Gamma D_0^2}{(1-\rho)^2}$
     and $C_E = \frac{3(c_1+c_2)\Gamma^4 c^3}{(1-\rho)^2}$ in `arxiv.tex:585` gives $\Gamma^5 D_0^2$ in the
     denominator of $\mu / (12 C_1 C_E)$, whereas `arxiv.tex:497, 598` states $\Gamma^2 D_0$.
  2. **Vacuity of `arxiv.tex:598`**: The intermediate bound
     $\ell \le \frac{(1-\rho)^4 \sigma_x \sigma}{30 c_2 c^8 (1+\Gamma)^6 D_0^2}$ is unreachable whenever
     $1 \le d$, $1 \le p$, and $\ell \le 1$, because `InitDistrAssump` implies $\sigma_x \le \ell^2 D_0^2$
     and `CostAssump` implies $\sigma \le (1 + \Gamma)^2$, forcing the right-hand side to be strictly less than $\ell$.
  3. **Omitted `nlScale` / $\lVert C - B K_2^{\mathrm{lin}} \rVert$ dependence in part (b) (`arxiv.tex:493--494, 498`)**:
     When $\lVert C - B K_2^{\mathrm{lin}} \rVert$ is large while $K^{\mathrm{lin}} \in \Omega$, comparing
     `costFun` against `linK` outside `Lambda linK (δ / 3)` incurs a linear drift term controlled by
     `nlScale B C (linK A B C Q R) = max ‖C - B * linK2‖ (‖linK2‖ + 1)` rather than a polynomial in
     $\Gamma^{-1}$ alone. For any fixed prefactors $c_\ell, c_{\ell'} > 0$, a 1D system satisfying `arxiv.tex:493--494`
     admits a point $K_{\mathrm{better}} \in \Omega$ with strictly lower cost than every $K \in \Lambda(\delta/3)$.
- **Counterexamples (`Papers/arxiv_2303_08431/LandscapeCounterexample.lean` & `LandscapeErrata.lean`)**:
  - `thm_landscape_delta_counterexample`: for arbitrary $c_0, c_\ell, c_{\ell'} > 0$, constructs a 1D system
    satisfying all standing and smallness hypotheses where `¬ (Lambda linK δ_paper ⊆ Omega)`.
  - `thm_landscape_598_vacuous`: proves `((1 - (ρ₁ + 1) / 2)^4 * σ_x * σ) / (30 * c₂ * (2 * c₁)^8 * (1 + Γ)^6 * D₀^2) < ℓ`
    under `1 ≤ d`, `1 ≤ p`, `ℓ ≤ 1`, and standing assumptions.
  - `thm_landscape_part_b_counterexample`: for any `c_ℓ, c_ℓ' > 0`, constructs a 1D cosine-feature system
    (`leA = 3/4`, `leB = 1/2`, `leC = 20`) satisfying all standing and `arxiv.tex:493--494` conditions where
    every `δ` with `Lambda linK δ ⊆ Omega` satisfies `δ ≤ 2/5` while `leKBetter ∈ Omega` strictly outperforms
    every `K ∈ Lambda linK (δ/3)`.
- **Amended result (`Papers/arxiv_2303_08431/Landscape.lean` & `JointWitness.lean`)**:
  - `thm_landscape_repaired` establishes local `(σ_x * σ)`-strong convexity, `smoothConst`-smoothness,
    and existence/uniqueness of the global minimizer `Kstar ∈ Lambda (linK A B C Q R) (δ / 3)` on `Omega`
    under explicit non-vacuous conditions factored through `nlScale B C (linK A B C Q R)` and `L_G_scaled`.
  - `non_vacuity_witness` proves all hypotheses of `thm_landscape_repaired` and `thm_conv_of_algo_zoSampleMeasure`
    are jointly satisfiable on a non-degenerate 1D system (`C ≠ 0`, `φ ≠ 0`).

## Source & Attribution

- **Title**: *Policy Gradient Converges to the Globally Optimal Policy for Nearly Linear-Quadratic Regulators*
- **Author(s)**: Yinbin Han, Meisam Razaviyayn, Renyuan Xu
- **Copyright**: Copyright © 2023 Yinbin Han, Meisam Razaviyayn, Renyuan Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.08431 (`arXiv:2303.08431v5`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical setup, assumptions, kernel examples, least-squares initialization analysis, optimization landscape, zeroth-order gradient estimation, and finite-sample high-probability convergence theorem of `arXiv:2303.08431v5` (`arxiv.tex`) strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or external theorem assumptions.

- Four mathematical statement discrepancies identified in `arXiv:2303.08431v5` (Assumption 4.1, Example 4.2, Proposition 4.6, and Theorem 4.7) are documented in `## Formalization Notes`, accompanied by compiling counterexamples and amended theorems (`prop_kernel_repaired`, `prop_inv_design_matrix_repaired`, `thm_landscape_repaired`, `thm_conv_of_algo`, and `thm_conv_of_algo_zoSampleMeasure`).
- Section 5 (`Numerical Experiments`, `arxiv.tex:733--788`, `figures/conv.pdf`, `figures/ell.pdf`) presents synthetic empirical plots and is outside the mathematical theorem inventory.
- `non_vacuity_witness` (`Papers/arxiv_2303_08431/JointWitness.lean`) constructs an explicit non-degenerate 1D system and hyperparameter tuple jointly realizing every hypothesis of both `thm_landscape_repaired` and `thm_conv_of_algo_zoSampleMeasure`.

## Module Map & Result Coverage

| Module | Source correspondence (`arxiv.tex`) | Key declarations |
|:--- |:--- |:--- |
| `Defs.lean` | Sections 2, 3, 4; Assumptions 4.1, 4.3–4.5; Eq. (3.4)–(3.6) | `FeatureAssump`, `CostAssump`, `InitDistrAssump`, `InitAssump`, `traj`, `valFun`, `costFun`, `Omega`, `Lambda`, `dareP`, `linK`, `Gamma`, `existsUnique_isStabilizingDARE_of_posDef` |
| `PolynomialKernel.lean` | Assumption 4.1 sinusoidal example & Example 4.2 | `sinKernel`, `featureAssump_sinKernel`, `polyKernel`, `prop_kernel_deg_zero_counterexample`, `prop_kernel_not_global_lip`, `prop_kernel_paper_counterexample`, `prop_kernel_paper_grad_counterexample`, `prop_kernel_repaired` |
| `BellmanDefs.lean` | Sections 4.2, 6.2–6.7 | `P_K1`, `F12_K`, `F21_K`, `F22_K`, `G_K`, `gradG_K`, `Q_K`, `advantage_K`, `E_K`, `SigmaPsiPsi`, `SigmaGPsi`, `C_P`, `L_G`, `C_E`, `C_1`, `C_2`, `C_max` |
| `LeastSquares.lean` | Section 3 (Alg. 2, least squares) | `regFeature`, `designMat`, `respMat`, `olsObj`, `olsTheta`, `ols_exact_recovery_of_isUnit`, `alg2ControlLaw`, `alg2SampleMeasure` |
| `DesignMatrixSubgaussian.lean` | Section 6.1; Lemmas 6.1–6.2 | `subgaussian_rows_min_singularValue`, `popRegSecondMoment`, `posDef_popRegSecondMoment`, `isUnit_popRegSecondMoment` |
| `ParameterRecovery.lean` | Proposition 4.6 (repaired) | `alg2WhitenedSubgParam`, `prop41D1`, `prop41D2`, `isSubgaussianTailVec_whitened_regFeature`, `prop_inv_design_matrix_repaired` |
| `DesignMatrixCounterexamples.lean` | Proposition 4.6 formalization notes | `prop_inv_design_minus_sign_counterexample`, `prop_inv_design_nu_indep_counterexample` |
| `TrajectoryStability.lean` | Lemmas 6.6–6.7 | `traj_norm_le`, `differentiable_traj_init`, `fderiv_traj_init_sub_norm_le`, `lyapunov_eq_P_K1`, `posDef_P_K1`, `spectralNorm_P_K1_le_C_P` |
| `ValueFunction.lean` | Lemma 6.3, Eq. `C_max` | `valFun_eq_quad_add_G_K`, `G_K_eq_trace`, `valFun_le_C_max` |
| `CostDifference.lean` | Lemmas 6.5, 6.11 | `costFun_sub_costFun`, `posSemidef_SigmaPsiPsi_sub_popPsiSecondMoment`, `posDef_SigmaPsiPsi`, `spectralNorm_SigmaPsiPsi_le` |
| `GradientG.lean` | Lemma 6.8 | `hasFDerivAt_G_K`, `gradG_K_eq_tsum`, `gradG_K_zero`, `norm_gradG_K_sub_le`, `norm_gradG_K_le` |
| `PolicySensitivity.lean` | Lemma 6.9, Section 6.6 (`‖P_{K₁} - P‖`) | `differentiable_traj_policy`, `opNorm_fderiv_traj_policy_le`, `norm_P_K1_sub_dareP_le` |
| `MomentPerturbation.lean` | Lemma 6.10 | `E_K_linK_eq_zero`, `norm_E_K_le`, `norm_SigmaPsiPsi_sub_le`, `norm_SigmaGPsi_sub_le`, `norm_SigmaGx_sub_le` |
| `GradientCalculus.lean` | Lemma 6.4 (`gradC`, differentiability) | `gradC`, `gradC_linK`, `costFun_sub_costFun_sub_inner_gradC_sub_quad_le`, `hasFDerivAt_costFun`, `continuousOn_costFun_lambda` |
| `LandscapeCounterexample.lean` | Theorem 4.7 (`δ` scaling formalization note) | `lambda_subset_omega`, `linK_mem_omega`, `thm_landscape_delta_counterexample` |
| `ZerothOrder.lean` | Section 3 (Alg. 1, Eq. (3.1)) | `policyDim`, `sphereMeasure`, `truncRolloutCost`, `zoGradEst`, `pgStep`, `pgIter`, `zoPgIter` |
| `SphericalStokes.lean` | Section 6.7 (`e₁`) | `localized_spherical_stokes`, `integral_sphereMeasure_eq_uniformBallMeasure`, `localized_spherical_stokes_bias_le` |
| `VectorConcentration.lean` | Section 6.7 (`e₂`, `e₄`) | `measureReal_norm_avg_sub_mean_gt_le`, `measureReal_norm_rollout_centered_gt_le` |
| `RolloutTail.lean` | Section 6.7 (`C_max`, `e₅`) | `continuous_truncRolloutCost_pair`, `costFun_le_C_max`, `truncation_tail_norm_le`, `policySphereMeasure` |
| `ZerothOrderEstimator.lean` | Section 6.7, Lemma 6.12 | `zoGradEst_error_bound` |
| `ScaledGradient.lean` | Sections 4.2, 6.2–6.6 (`nlScale`) | `nlScale`, `L_G_scaled`, `hessianQuad_lower_bound`, `costFun_quad_bounds_on_lambda` |
| `Landscape.lean` | Theorem 4.7 (repaired) | `smoothConst`, `mu_le_smoothConst`, `strongConvexOn_of_tangent_lower`, `grad_lipOn_lambda_of_convex_smooth`, `thm_landscape_repaired` |
| `LandscapeModel1D.lean` | Theorem 4.7(b) 1D model | `leA`, `leB`, `leC`, `lePhi`, `leMu0`, `leKBetter`, `le_delta_le_two_fifths`, `scTraj`, `resTerm`, `costFun_leMu0_eq` |
| `LandscapePerturbation1D.lean` | Theorem 4.7(b) comparison | `costFun_sub_K_K0_ge` |
| `LandscapeErrata.lean` | `arxiv.tex:598` & Theorem 4.7(b) formalization notes | `thm_landscape_598_vacuous`, `thm_landscape_part_b_counterexample` |
| `PolicyGradientMeasure.lean` | Algorithm 1 joint product space & contraction | `ZOSampleSpace`, `zoSampleMeasure`, `hasLaw_zoSampleMeasure`, `iIndepFun_zoSampleMeasure`, `radialRetract`, `exact_pg_contraction`, `noisy_pg_step_bound` |
| `Convergence.lean` | Theorem 4.8 | `thm_conv_of_algo`, `thm_conv_of_algo_zoSampleMeasure` |
| `JointWitness.lean` | Joint non-vacuity of Theorems 4.7–4.8 | `non_vacuity_witness` |

## Verification

Build and inspect the formalization from the repository root with:

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2303_08431
```
