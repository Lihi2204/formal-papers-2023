# You Shall Pass: Dealing with the Zero-Gradient Problem in Predict and Optimize for Convex Optimization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record three statement discrepancies identified while formalizing Grigorii Veviurko, Wendelin Böhmer, and Mathijs de Weerdt, *"You Shall Pass: Dealing with the Zero-Gradient Problem in Predict and Optimize for Convex Optimization"*, `arXiv:2307.16304v2`, together with compiling Lean 4 counterexamples under standard Lean axioms and the corresponding amended statements.

---

### 1. Omission of Second-Order Sufficiency in Lemma 3.6

- **Source location**: Section 3.1, Lemma 3.6 (`main.tex`, lines 230–239) in `arXiv:2307.16304v2`.
- **Note**: Lemma 3.6 restates Theorem 2.1 of Fiacco (1976) (*"Sensitivity analysis for nonlinear programming using penalty methods"*, Mathematical Programming 10(1), 287–311) by asserting that under Assumptions 3.1–3.3 and strict complementary slackness ($\alpha_i(\hat{w}) > 0$ for all $i \in I(\hat{x})$), the Jacobian $\nabla_{\hat{w}} x^\ast(\hat{w})$ exists at $\hat{w}$ and each active multiplier $\alpha_i(\cdot)$ is continuous around $\hat{w}$. However, Theorem 2.1 of Fiacco (1976) additionally requires the **Second-Order Sufficient Condition (SOSC)** — that the Hessian of the Lagrangian $\nabla^2_{xx} L(\hat{x}, \hat{w}, \alpha)$ is strictly definite on the tangent space $\mathcal{N}(\hat{x})^\perp$ of the active constraints — as well as joint $C^2$ regularity of $f$ in $(x, w)$ and $C^2$ regularity of the active constraints $g_i$. Assumption 3.1 assumes only concavity of $x \mapsto f(x, w)$ ($\nabla^2_{xx} f \preceq 0$), which permits flat fourth-order behavior along $\mathcal{N}(\hat{x})^\perp$ even when $f(\cdot, w)$ is strictly concave and has a unique global maximizer for every $w$.
- **Counterexample under standing assumptions**: Consider $n = 2$, $u = 1$, $l = 1$ (`EuclideanSpace ℝ (Fin 2)` and `EuclideanSpace ℝ (Fin 1)`), with objective
  $$f((x_0, x_1), w) = x_0 + w_0 x_1 - x_1^4$$
  and constraint $g_0(x_0, x_1) = x_0 \le 0$.
  - $f(\cdot, w)$ is concave (in fact strictly concave) and $C^\infty$ in $x$ for every $w$ (`satisfiesAssumption1_counterexampleObj`).
  - $g_0$ is convex and $C^\infty$, and its gradient $(1, 0)$ is nonzero everywhere, so active constraint gradients are linearly independent at every feasible point (`satisfiesAssumption2_counterexampleCon`).
  - $f(x, \cdot)$ is $C^\infty$ in $w$ for every $x$ (`satisfiesAssumption3_counterexampleObj`).
  - For every parameter $w$, $f(\cdot, w)$ has a unique global maximizer $x^\ast(w) = (0, (w_0 / 4)^{1/3})$ on $\mathcal{C} = \{x \mid x_0 \le 0\}$ (`isInternalSolution_counterexample_iff`).
  - At $\hat{w} = 0$ and $\hat{x} = (0, 0)$, the constraint $g_0$ is active ($0 \in I(\hat{x})$) and $\nabla_x f(\hat{x}, 0) = (1, 0) = 1 \cdot \nabla g_0(\hat{x})$, so strict complementary slackness holds with $\alpha_0(0) = 1 > 0$.
  - Yet any local optimal solution map $x^\ast$ around $\hat{w} = 0$ satisfies $4 (x^\ast(w)_1)^3 = w_0$ near $0$ and is therefore **not differentiable** at $\hat{w} = 0$ (`Papers.arxiv_2307_16304.not_differentiableAt_internalSolution_of_assumptions123_strictCompl` in `Papers/arxiv_2307_16304/Sensitivity.lean`).
- **Formalized statement**:
  1. Adding the Lagrangian Second-Order Sufficient Condition (`HasLagrangeSOSC`) and joint $C^2$ regularity at $(\hat{x}, \hat{w}, \alpha)$ guarantees the existence of a local optimal solution map $x^\ast$ and KKT multiplier map $\alpha(\cdot)$ around $\hat{w}$ such that $x^\ast$ is differentiable at $\hat{w}$ and each $\alpha_i(\cdot)$ is continuous at $\hat{w}$ (`Papers.arxiv_2307_16304.exists_differentiableAt_and_continuousAt_kktMultiplier_of_sosc`, with joint 2D non-vacuity witness `Papers.arxiv_2307_16304.exists_hasLagrangeSOSC_witness_fin2`, in `Papers/arxiv_2307_16304/Sensitivity.lean`).
  2. Furthermore, continuity of the unique KKT multipliers $\alpha_i(\cdot)$ at $\hat{w}$ holds under Assumptions 3.1–3.2 whenever a local solution map $x^\ast$ is continuous at $\hat{w}$ and $\nabla_x f, \nabla_x g_i$ are continuous at $(\hat{x}, \hat{w})$ (`Papers.arxiv_2307_16304.continuousAt_kktMultiplier_of_continuousAt_solution`), and both Lemma 3.7 (`inner_fderiv_solution_eq_zero_of_mem_gradientConeSpan`) and Theorem 3.8 (`gradient_theta_eq_zero_of_gradient_mem_gradientConeSpan`) hold without requiring `HasLagrangeSOSC`.

---

### 2. Boundary Curvature in the Tangential Eigenvalues of Lemma 3.9 and Property 3.11

- **Source location**: Section 3.2, Lemma 3.9 (`main.tex`, lines 288–295), Appendix A ("Proof of Lemma 6", referring to compiled Lemma 3.9; `main.tex`, lines 528–575), and Section 3.3, Property 3.11 (`main.tex`, lines 333–339) in `arXiv:2307.16304v2`.
- **Note**:
  - Lemma 3.9 states that under Assumptions 3.1–3.3 and strict complementary slackness for the quadratic programming problem $x^\ast_{\mathrm{QP}}(\hat{w}) = \arg\max_{x \in \mathcal{C}} -\|x - \hat{w}\|_2^2$, the Jacobian $\nabla_{\hat{w}} x^\ast_{\mathrm{QP}}(\hat{w})$ in a basis $\{n_i\}_{i \in I(\hat{x})} \cup \{e_j\}$ (where $\{e_j\}$ spans $\mathcal{N}(\hat{x})^\perp$) is diagonal with $|I(\hat{x})|$ zeros followed by $n - |I(\hat{x})|$ ones (i.e. $\nabla_{\hat{w}} x^\ast_{\mathrm{QP}}(\hat{w}) \Delta\hat{w} = \Delta\hat{w}$ for all $\Delta\hat{w} \perp \mathcal{N}(\hat{x})$). While the vanishing of $\nabla_{\hat{w}} x^\ast_{\mathrm{QP}}(\hat{w})$ on $\mathcal{N}(\hat{x})$ holds for all convex differentiable constraints (`qpSolution_eventually_const_along_gradientConeSpan`), the tangential action on $\mathcal{N}(\hat{x})^\perp$ equals the identity only when the active constraint boundary has zero second-order curvature on $\mathcal{N}(\hat{x})^\perp$ (for instance, when the active constraints are affine, as in all polyhedral feasible sets). When an active constraint $g_i$ has positive curvature on $\mathcal{N}(\hat{x})^\perp$, the tangential eigenvalues lie strictly in $(0, 1)$.
  - Consequently, in Property 3.11, where the locally smoothed feasible set $\mathcal{C}_r(\hat{x}, \hat{w}) = \{y \in \mathbb{R}^n \mid \|y - c\|_2 \le r\}$ is a Euclidean ball of finite radius $r > 0$, the exact Jacobian $\nabla_{\hat{w}} x^\ast_r(\hat{w})$ at $\hat{w} \neq \hat{x}$ in an orthogonal basis $\{e_1, e_2, \dots, e_n\}$ (with $e_1 = \nabla_x f_{\mathrm{QP}}(\hat{x}, \hat{w}) = 2(\hat{w} - \hat{x}) \neq 0$) is diagonal with first entry $0$ and remaining diagonal entries equal to
    $$\frac{r}{r + \|\hat{w} - \hat{x}\|_2} \in (0, 1)$$
    rather than $1$ (contrary to the remark that $r$ does not affect the Jacobian; the eigenvalue converges to $1$ only in the half-space limit $r \to \infty$).
- **Counterexamples under standing assumptions**:
  1. For Lemma 3.9, consider $n = 2$, $l = 1$ (`EuclideanSpace ℝ (Fin 2)`) with the unit-disk constraint $g_0(x) = \|x\|_2^2 - 1 \le 0$, prediction $\hat{w} = (2, 0)$, and QP optimal solution $\hat{x} = (1, 0)$:
     - $f_{\mathrm{QP}}$ satisfies Assumptions 3.1 and 3.3, and $g_0$ is convex, $C^\infty$, and satisfies LICQ (`SatisfiesAssumption2`).
     - At $\hat{w} = (2, 0)$ and $\hat{x} = (1, 0)$, $g_0$ is active with normal $n_0 = (2, 0)$ and strict complementary slackness holds with $\alpha_0 = 1 > 0$.
     - For the unit tangent vector $e_1 = (0, 1) \in \mathcal{N}(\hat{x})^\perp$, the directional derivative of $x^\ast_{\mathrm{QP}}(w) = w / \|w\|_2$ (for $\|w\|_2 > 1$) at $\hat{w} = (2, 0)$ is
       $$\nabla_{\hat{w}} x^\ast_{\mathrm{QP}}(\hat{w}) e_1 = \frac{1}{2} e_1 \neq e_1$$
       (`Papers.arxiv_2307_16304.not_fderiv_qpSolution_eq_id_on_orth_unitDisk` in `Papers/arxiv_2307_16304/LocalSmoothing.lean`).
  2. For Property 3.11, for every $r > 0$, every $\hat{w} \neq \hat{x}$, and every nonzero $e \perp e_1$, the tangential eigenvalue satisfies $0 < \frac{r}{r + \|\hat{w} - \hat{x}\|_2} < 1$ and $\nabla_{\hat{w}} x^\ast_r(\hat{w}) e \neq e$ (`Papers.arxiv_2307_16304.fderiv_localSmoothedSolution_apply_ne_self_of_orth` in `Papers/arxiv_2307_16304/LocalSmoothing.lean`).
- **Amended statements**:
  1. When the constraint system is affine (`IsAffineConstraintSystem g a b`), $\nabla_{\hat{w}} x^\ast_{\mathrm{QP}}(\hat{w})$ coincides with the orthogonal projection onto $\mathcal{N}(\hat{x})^\perp$, mapping every $v \in \mathcal{N}(\hat{x})$ to $0$ and every $e \in \mathcal{N}(\hat{x})^\perp$ to $e$ (`Papers.arxiv_2307_16304.hasFDerivAt_qpSolution_of_affine`, `fderiv_qpSolution_apply_of_mem_gradientConeSpan`, `fderiv_qpSolution_apply_of_mem_orth` in `Papers/arxiv_2307_16304/QPApproximation.lean`).
  2. For the local smoothed ball problem $P_r(\hat{x}, \hat{w})$ of radius $r > 0$ at $\hat{w} \neq \hat{x}$, the exact Jacobian is $\nabla_{\hat{w}} x^\ast_r(\hat{w}) = \frac{r}{r + \|\hat{w} - \hat{x}\|_2} P_{e_1^\perp}$, which maps $e_1 = \nabla_x f_{\mathrm{QP}}(\hat{x}, \hat{w})$ to $0$, maps every $e \perp e_1$ to $\frac{r}{r + \|\hat{w} - \hat{x}\|_2} e$ (converging to $1$ as $r \to \infty$), and has the exact 1-dimensional null space $\mathbb{R} \cdot e_1$ (`Papers.arxiv_2307_16304.hasFDerivAt_localSmoothedSolution`, `fderiv_localSmoothedSolution_apply_internalGrad`, `fderiv_localSmoothedSolution_apply_of_orth`, `tendsto_localSmoothedScale_atTop_one`, `ker_fderiv_localSmoothedSolution_eq_span`).
  3. Theorem 3.12 holds in full generality for **arbitrary** closed convex feasible sets satisfying Assumptions 3.1 and 3.2 (curved or affine, without even requiring strict complementary slackness) for both any positive scalar multiple $c \cdot P_{e_1^\perp}$ (`Papers.arxiv_2307_16304.eventually_trueObjective_qpSolution_ge_of_smoothedUpdate`) and the exact locally smoothed Jacobian adjoint $(\nabla_{\hat{w}} x^\ast_r(\hat{w}))^\ast$ for all $r > 0$ (`Papers.arxiv_2307_16304.eventually_trueObjective_qpSolution_ge_of_localSmoothed` in `Papers/arxiv_2307_16304/LocalSmoothing.lean`).

---

### 3. Missing Square in the Orthogonal Projection Denominator in Algorithm 1

- **Source location**: Section 3.4, Algorithm 1 (`main.tex`, line 369) in `arXiv:2307.16304v2`.
- **Note**: Line 4 of Algorithm 1 defines the projection of the true gradient $f_x$ onto the smoothed null space $\mathbb{R} \cdot \hat{f}_x$ as
  $$f^0 \gets \hat{f}_x \frac{f_x^\top \hat{f}_x}{\|\hat{f}_x\|_2},$$
  with an unsquared Euclidean norm $\|\hat{f}_x\|_2$ in the denominator. When $\|\hat{f}_x\|_2 \neq 1$ and $\langle f_x, \hat{f}_x \rangle \neq 0$, the resulting residual $f_x - f^0$ is not orthogonal to $\hat{f}_x$: its inner product with $\hat{f}_x$ is $\langle f_x, \hat{f}_x \rangle (1 - \|\hat{f}_x\|_2) \neq 0$ (`Papers.arxiv_2307_16304.not_inner_unsquared_proj_eq_zero` in `Papers/arxiv_2307_16304/LocalSmoothing.lean`).
- **Amended formula**: Squaring the denominator to $f^0 = \frac{\langle f_x, \hat{f}_x \rangle}{\|\hat{f}_x\|_2^2} \hat{f}_x$ yields the exact orthogonal projection $f_x - f^0 = P_{\hat{f}_x^\perp}(f_x)$ (`Papers.arxiv_2307_16304.smoothedOrthProj_apply_eq_sub`, used in `smoothedTrainingStep`).

## Source & Attribution

- **Title**: *You Shall Pass: Dealing with the Zero-Gradient Problem in Predict and Optimize for Convex Optimization*
- **Author(s)**: Grigorii Veviurko, Wendelin Böhmer, Mathijs de Weerdt
- **Copyright**: Copyright © 2023 Grigorii Veviurko, Wendelin Böhmer, Mathijs de Weerdt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.16304 (`arXiv:2307.16304v2`); arXiv cs.LG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This directory contains a Lean 4 formalization of `arXiv:2307.16304v2`, which investigates the **zero-gradient phenomenon** in differentiable convex optimization within the Predict-and-Optimize (P&O) paradigm and introduces **quadratic programming (QP) approximation with local feasible-set smoothing** and **projection distance regularization**.

All mathematical definitions, standing assumptions, properties, lemmas, theorems, proofs (including Appendices A and B), and benchmark problem formulations (Section 4 and Appendix C) are formalized under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorem axioms. The empirical neural-network training curves and runtime tables in Section 4 are numerical experiments rather than formal theorems; their mathematical objective functions, feasible sets, and regret metric are formalized in `Benchmarks.lean`.

## Module Mapping

| Source Section | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.2 (Problem Formulation & Chain Rule: True Problem, Eq. (1), Eq. (2)) | `Papers/arxiv_2307_16304/Defs.lean`, `Papers/arxiv_2307_16304/ZeroGradient.lean` | `feasibleSet`, `IsInternalSolution`, `poLoss`, `fderiv_comp_solution_predictor`, `gradient_comp_solution_predictor`, `fderiv_poLoss`, `gradient_poLoss` |
| Section 3 & Section 3.1 (Assumptions 3.1–3.3, Definition 3.4, Property 3.5) | `Papers/arxiv_2307_16304/Defs.lean`, `Papers/arxiv_2307_16304/ZeroGradient.lean` | `SatisfiesAssumption1`, `SatisfiesAssumption2`, `SatisfiesAssumption3`, `activeIndices`, `constraintNormal`, `IsKKTMultiplier`, `gradientCone`, `gradientConeSpan`, `HasStrictComplementarySlackness`, `unique_kktMultiplier_of_assumption2`, `isInternalSolution_iff_gradient_mem_gradientCone`, `existsUnique_kktMultiplier_of_isInternalSolution` |
| Section 3.1 (Lemma 3.6, Fiacco Sensitivity) | `Papers/arxiv_2307_16304/Sensitivity.lean` | `not_differentiableAt_internalSolution_of_assumptions123_strictCompl`, `continuousAt_kktMultiplier_of_continuousAt_solution`, `HasLagrangeSOSC`, `exists_differentiableAt_and_continuousAt_kktMultiplier_of_sosc`, `exists_hasLagrangeSOSC_witness_fin2` |
| Section 3.1 & Appendix A (Lemma 3.7, Theorem 3.8) | `Papers/arxiv_2307_16304/ZeroGradient.lean` | `inner_fderiv_solution_eq_zero_of_mem_activeIndices`, `inner_fderiv_solution_eq_zero_of_mem_gradientConeSpan`, `adjoint_fderiv_solution_eq_zero_of_mem_gradientConeSpan`, `inner_rightDeriv_eq_zero_of_strictComplementarySlackness`, `fderiv_theta_eq_zero_of_gradient_mem_gradientConeSpan`, `gradient_theta_eq_zero_of_gradient_mem_gradientConeSpan`, `gradient_theta_eq_zero_forall_of_gradientConeSpan_eq_top` |
| Section 3.2 & Appendix A (QP Approximation Eq. (4), Lemma 3.9) | `Papers/arxiv_2307_16304/Defs.lean`, `Papers/arxiv_2307_16304/QPApproximation.lean`, `Papers/arxiv_2307_16304/LocalSmoothing.lean` | `qpObjective`, `IsQPSolution`, `qpSolution`, `existsUnique_isQPSolution`, `range_qpSolution_eq_feasibleSet`, `norm_qpSolution_sub_sq_le_inner`, `qpSolution_eventually_const_along_gradientConeSpan`, `IsAffineConstraintSystem`, `hasFDerivAt_qpSolution_of_affine`, `fderiv_qpSolution_eq_starProjection`, `fderiv_qpSolution_apply_of_mem_gradientConeSpan`, `fderiv_qpSolution_apply_of_mem_orth`, `not_fderiv_qpSolution_eq_id_on_orth_unitDisk` |
| Section 3.3 & Appendix A (Local Smoothing Definition 3.10, Property 3.11, Theorem 3.12) | `Papers/arxiv_2307_16304/Defs.lean`, `Papers/arxiv_2307_16304/LocalSmoothing.lean` | `smoothCenter`, `localSmoothedFeasibleSet`, `IsLocalSmoothedSolution`, `localSmoothedSolution`, `localSmoothedSolution_self`, `smoothedOrthProj`, `adjoint_smoothedOrthProj`, `hasFDerivAt_localSmoothedSolution`, `hasFDerivAt_localSmoothedSolution_self`, `fderiv_localSmoothedSolution_apply_internalGrad`, `fderiv_localSmoothedSolution_apply_of_orth`, `fderiv_localSmoothedSolution_apply_ne_self_of_orth`, `ker_fderiv_localSmoothedSolution_eq_span`, `fderiv_trueObjective_qpSolution_apply_smoothedUpdate`, `eventually_trueObjective_qpSolution_ge_of_smoothedUpdate`, `eventually_trueObjective_qpSolution_ge_of_localSmoothed` |
| Section 3.4 (Projection Distance Regularization Eq. (6) & Algorithm 1) | `Papers/arxiv_2307_16304/Defs.lean`, `Papers/arxiv_2307_16304/LocalSmoothing.lean` | `projDistPenalty`, `gradient_projDistPenalty`, `regPerturbation`, `inner_smoothedOrthProj_regPerturbation_eq_zero`, `smoothedTrainingStep`, `not_inner_unsquared_proj_eq_zero` |
| Appendix B (Equality Constraints) | `Papers/arxiv_2307_16304/ZeroGradient.lean` | `feasibleSet_cons_eq_inter`, `isKKTMultiplier_drop_neg_eqCon_of_lt`, `hasStrictComplementarySlackness_drop_neg_eqCon_of_lt`, `isInternalSolution_drop_neg_eqCon_of_lt`, `exists_reduced_eqCon_of_ne`, `inner_fderiv_solution_eqCon_eq_zero`, `gradient_theta_eq_zero_eqCon` |
| Section 4 & Appendix C (Portfolio, Regret, LogSumExp, DC-OPF, Knapsack & Intended-Domain Non-Vacuity) | `Papers/arxiv_2307_16304/Benchmarks.lean` | `portfolioObjective`, `portfolioSimplex`, `satisfiesAssumption1_portfolioObjective`, `satisfiesAssumption3_portfolioObjective_joint`, `poRegret`, `poRegret_nonpos_of_isInternalSolution`, `poRegret_eq_zero_iff_isInternalSolution`, `logSumExpObjective`, `concaveOn_logSumExpObjective`, `satisfiesAssumption1_logSumExpObjective`, `dcOpfObjective`, `dcOpfFeasibleSet`, `knapsackObjective`, `knapsackFeasibleSet`, `exists_intended_domain_zero_gradient_and_smoothing_escape_fin2` |
