# The Effect of Approximate Coarsest-Level Solves on the Convergence of Multigrid V-Cycle Methods

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *The Effect of Approximate Coarsest-Level Solves on the Convergence of Multigrid V-Cycle Methods*
- **Author(s)**: Petr Vacek, Erin Carson, Kirk M. Soodhalter
- **Copyright**: Copyright © 2024 Petr Vacek, Erin Carson, Kirk M. Soodhalter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.06182 (`arXiv:2306.06182`, formalized version `arXiv:2306.06182v3`); DOI: https://doi.org/10.1137/23m1578255; *SIAM Journal on Scientific Computing* (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical analysis of approximate coarsest-level solvers in
multigrid V-cycle methods for symmetric positive definite linear systems from `arXiv:2306.06182v3`
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external
megatheorems or conditional conjecture assumptions.

- **Formalized mathematical content**: All definitions, algorithms, lemmas, theorems, stopping
  criteria, and derivations in Section 2 (excluding Section 2.1), Section 3 (including
  Subsections 3.1 and 3.2), Section 4, Section 5, Appendix A, and Appendix B.
- **Outside deductive scope**: The empirical FEniCS and MATLAB numerical experiments in
  Section 2.1 and Section 6, together with their numerical figures and the external
  Gauss–Radau quadrature error-estimator heuristic cited in Experiment 6.4.
- **Formalization conventions and statement discrepancies**:
  - In Algorithm 1, the restriction step uses the current level's right-hand side $\vec{f}_j$ in
    $\mathbf{P}_j^{\top}(\vec{f}_j - \mathbf{A}_j \vec{v}^{[1]}_j)$, matching the Section 4
    coarse-level RHS rewrites rather than the printed subscript $\vec{f}_{j-1}$.
  - Prolongation operators are indexed `0`-based from coarse to fine (`P k : Matrix (I (k + 1))
    (I k) ℝ` for `k < J`, corresponding to $\mathbf{P}_{k+1}$ in the paper).
  - Ratio inequalities are guarded explicitly against zero denominators (`x_prev ≠ x` or
    `vCycleCoarseRhs A P M J b x_prev ≠ 0`), alongside unconditional multiplicative forms.
  - Nonemptiness of the coarsest index space (`[Nonempty (I 0)]`) is stated explicitly where
    norm attainment (`\|\mathbf{S}\|_{\mathbf{A}_0, \mathbf{A}} = 1` for omitted post-smoothing, or
    spectral-radius maximum attainment) is invoked.
  - Two statement discrepancies in Section 5 (residual-based upper bound) and Appendix A are
    documented with compiling counterexamples and sharp repaired statements in
    [Formalization Notes](#formalization-notes).

## Module Structure & Source Mapping

All declarations reside in `namespace Papers.arxiv_2306_06182` and build on shared matrix energy
norms and multigrid carriers from `PaperLib.NumericalAnalysis.LinearAlgebra.EnergyOperatorNorm`,
`PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient`, and
`PaperLib.NumericalAnalysis.LinearAlgebra.LocalMultigrid`.

| Module | Source Section(s) (`arXiv:2306.06182v3`) | Principal Formalized Results |
| :--- | :--- | :--- |
| `Hierarchy.lean` | Section 2 (Galerkin condition, smoother contraction, Algorithm 1) | `IsGalerkinHierarchy`, `IsContractiveSmoother`, `IsAdmissibleSmoother`, standalone smoother convergence (`energyNorm_sub_affineSmoother_le`, `energyNorm_sub_affineSmoother_lt`), recursive `vCycleStep`, `exVCycleStep`, `exVCycleIterate`, `inVCycleIterate`, `vCycleCoarseRhs`, `inVCycleCoarseRhs` |
| `Perturbation.lean` | Section 3 opening (Footnote 1, error decomposition and coarse-error perturbation bounds) | `exVCycleErrorMatrix` ($\mathbf{E}$), `exVCycleStep_error_eq`, `coarseErrorPropMatrix` ($\mathbf{S}$), `exVCycleStep_sub_vCycleStep`, variational characterization `isGreatest_energyNorm_coarseErrorPropMatrix_div`, product and contraction bounds (`energyOpNorm_coarseErrorPropMatrix_le_prod`, `energyOpNorm_coarseErrorPropMatrix_lt_one`, `energyOpNorm_coarseErrorPropMatrix_eq_one_of_zero`, `energyOpNorm_coarseErrorPropMatrix_le_one`), single-step perturbation estimates |
| `Convergence.lean` | Subsections 3.1 & 3.2 (relative accuracy, Theorem 3.1, uniform convergence, absolute accuracy, Theorem 3.2) | `thm_oneVCycle`, multi-step geometric decay and `Filter.Tendsto` (`tendsto_inVCycleIterate_of_rel`), uniform family convergence (`uniform_inVCycle_rate_lt`, `uniform_inVCycle_convergence`), multi-step perturbation telescoping sum (`exVCycleIterate_sub_inVCycleIterate_eq_sum`), a posteriori sum bounds, `thm_absolute_approach` |
| `RelativeResidual.lean` | Section 4 (relative residual stopping criterion) & Appendix B | Appendix B residual–energy inequalities (`inv_sqrt_opNorm_inv_mul_coarse_error_le_residual`, `finest_residual_norm_le_sqrt_opNorm_mul_energyNorm`), fine-to-coarse residual propagator `residualPropMatrix` ($\mathbf{T}$), `vCycleCoarseRhs_eq_residualPropMatrix_mul`, `l2_opNorm_residualPropMatrix_le_prod`, `relResidualGamma`, guarded ratio and scale-cleared single-step bounds |
| `StoppingCriteria.lean` | Section 4 multi-step corollaries & Section 5 (absolute stopping criteria and residual estimator) | `tendsto_inVCycleIterate_of_relResidual`, estimator stopping bounds (`energyNorm_exVCycleIterate_sub_inVCycleIterate_le_of_estimator`, `energyNorm_exVCycleIterate_sub_inVCycleIterate_le_div_one_sub`), target calibration `ε = (1 - α)θ` (`energyNorm_sub_inVCycleIterate_le_add_theta_of_estimator`), repaired `resErrorEstimator` and counterexample `errata_eq_res_upper_bound_neg_half_counterexample` |
| `Appendix.lean` | Appendix A | Matrix-free action `sub_exVCycleStep_mul_zero_eq`, multilevel $\mathbf{A}$-self-adjointness (`isEnergySelfAdjoint_exVCycleErrorMatrix`, `isEnergySelfAdjoint_exVCycleErrorMatrix_symmGaussSeidel`), symmetric preconditioner representation `exists_isSymm_precond_of_isEnergySelfAdjoint`, spectral-radius equality `isGreatest_norm_spectrum_one_sub_inv_mul`, commuting characterization `energyOpNorm_one_sub_inv_mul_eq_norm_of_isSymm`, and counterexample `errata_appendix_symmetric_vcycle_l2_norm_counterexample` |

## Formalization Notes

This file records two mathematical statement discrepancies encountered while formalizing
Petr Vacek, Erin Carson, and Kirk M. Soodhalter, *The Effect of Approximate Coarsest-Level Solves
on the Convergence of Multigrid V-Cycle Methods* (`arXiv:2306.06182v3`, *SIAM Journal on Scientific
Computing*, 2024, `doi:10.1137/23m1578255`), together with their Lean counterexamples on canonical
multigrid carriers and the corresponding repaired statements.

---

### 1. Exponent Sign on $\|\mathbf{A}_0^{-1}\|$ in the Residual-Based Estimator (Section 5)

- **Compiled source location**: `ex_article_current.tex`, Section 5, residual-based estimator
  display, lines 638–641 (`arXiv:2306.06182v3`).
- **Statement discrepancy**: To obtain a computable coarsest-level error upper bound
  $\|\vec{v}_0 - \vec{v}_{0,\mathrm{in}}\|_{\mathbf{A}_0} \le \eta(\vec{v}_{0,\mathrm{in}})$
  from the coarsest-level residual-to-energy inequality
  ($\|\mathbf{A}_0^{-1}\|^{-1/2} \|\vec{v}_0 - \vec{v}_{0,\mathrm{in}}\|_{\mathbf{A}_0} \le
  \|\vec{f}_0 - \mathbf{A}_0 \vec{v}_{0,\mathrm{in}}\|$), the printed display writes
  \[
    \eta(\vec{v}_{0,\mathrm{in}})
    = \|\mathbf{A}_0^{-1}\|^{-1/2} \|\vec{f}_0 - \mathbf{A}_0 \vec{v}_{0,\mathrm{in}}\|
  \]
  with exponent $-1/2$ instead of $+1/2$. Dividing the lower residual bound by
  $\|\mathbf{A}_0^{-1}\|^{-1/2}$ flips the sign of the exponent to $+1/2$; whenever
  $\|\mathbf{A}_0^{-1}\| > 1$ (equivalently, when the smallest eigenvalue of $\mathbf{A}_0$ is
  strictly less than $1$), the $-1/2$ factor underestimates
  $\|\vec{v}_0 - \vec{v}_{0,\mathrm{in}}\|_{\mathbf{A}_0}$ by a factor of $\|\mathbf{A}_0^{-1}\|$
  and can also violate the resulting finest-level difference bound
  $\|\vec{x}^{(n)}_{\mathrm{ex}} - \vec{x}^{(n)}_{\mathrm{in}}\|_{\mathbf{A}} \le
  \epsilon / (1 - \|\mathbf{E}\|_{\mathbf{A}})$.
- **Counterexample in Lean**: `Papers.arxiv_2306_06182.errata_eq_res_upper_bound_neg_half_counterexample`
  (`Papers/arxiv_2306_06182/StoppingCriteria.lean`) constructs a non-diagonal two-level SPD
  Galerkin V-cycle (`I 0 = Fin 1`, `I 1 = Fin 2`,
  $\mathbf{A}_1 = \bigl(\begin{smallmatrix} 1/4 & -1/8 \\ -1/8 & 1/4 \end{smallmatrix}\bigr)$,
  full-rank prolongation $\mathbf{P}_0 = [1, 1]^{\top}$, Galerkin coarse matrix
  $\mathbf{A}_0 = [1/4]$ with $\|\mathbf{A}_0^{-1}\| = 4$, and contractive damped Jacobi smoothers
  $\mathbf{M}_1 = \mathbf{N}_1 = \frac{8}{3}\mathbf{I}_1$ giving $\|\mathbf{E}_1\|_{\mathbf{A}_1}
  = 0 < 1$). For $\vec{b} = [3/4, 3/4]^{\top}$, $\vec{x}^{(0)} = \vec{0}$, $\vec{v}_{0,\mathrm{in}}
  = \vec{0}$, and $\epsilon = 1/2$, the printed $-1/2$ formula evaluates to $1/2 \le \epsilon$, yet
  $\|\vec{v}_0 - \vec{v}_{0,\mathrm{in}}\|_{\mathbf{A}_0} = 2 > 1/2$ and
  $\|\vec{x}^{(1)}_{\mathrm{ex}} - \vec{x}^{(1)}_{\mathrm{in}}\|_{\mathbf{A}_1} = 4/3 > 1/2 =
  \epsilon / (1 - \|\mathbf{E}_1\|_{\mathbf{A}_1})$.
- **Repaired statement**: `Papers.arxiv_2306_06182.resErrorEstimator` defines
  $\eta(\vec{v}_{0,\mathrm{in}}) = \|\mathbf{A}_0^{-1}\|^{1/2}
  \|\vec{f}_0 - \mathbf{A}_0 \vec{v}_{0,\mathrm{in}}\|$, and
  `coarse_error_le_resErrorEstimator`,
  `energyNorm_exVCycleIterate_sub_le_of_resErrorEstimator`, and
  `energyNorm_sub_inVCycleIterate_le_theta_of_resErrorEstimator` establish the coarsest-level
  estimator bound, the finest-level difference bound, and the target calibration bound for all
  symmetric positive definite $\mathbf{A}_0$.

---

### 2. $\mathbf{A}$-Self-Adjointness and Spectral Radius vs. Euclidean Norm in Appendix A

- **Compiled source location**: `ex_article_current.tex`, Appendix A, lines 983–992
  (`arXiv:2306.06182v3`).
- **Statement discrepancy**: For an exact V-cycle using one iteration of symmetric Gauss–Seidel for
  both pre- and post-smoothing, Appendix A states that $\mathbf{E} = \mathbf{I} - \mathbf{B}^{-1}
  \mathbf{A}$ is symmetric ($\mathbf{E}^{\top} = \mathbf{E}$) for a symmetric matrix $\mathbf{B}$,
  and concludes from the eigenvalue equality between $\mathbf{A}^{1/2}\mathbf{B}^{-1}\mathbf{A}^{1/2}$
  and $\mathbf{B}^{-1}\mathbf{A}$ that
  \[
    \|\mathbf{I} - \mathbf{A}^{1/2}\mathbf{B}^{-1}\mathbf{A}^{1/2}\|
    = \|\mathbf{I} - \mathbf{B}^{-1}\mathbf{A}\|
    \qquad\text{and hence}\qquad
    \|\mathbf{E}\|_{\mathbf{A}} = \|\mathbf{E}\|
  \]
  in the Euclidean vector-induced matrix norm $\|\cdot\|$. In general, when $\mathbf{A}$ and
  $\mathbf{B}$ are symmetric but do not commute, $\mathbf{E} = \mathbf{I} - \mathbf{B}^{-1}\mathbf{A}$
  is $\mathbf{A}$-self-adjoint ($\mathbf{A}\mathbf{E} = \mathbf{E}^{\top}\mathbf{A}$) rather than
  Euclidean-symmetric ($\mathbf{E}^{\top} = \mathbf{I} - \mathbf{A}\mathbf{B}^{-1} \ne \mathbf{E}$).
  Similarity preserves the eigenvalues and spectral radius $\rho(\mathbf{E})$, so
  $\|\mathbf{E}\|_{\mathbf{A}} = \|\mathbf{I} - \mathbf{A}^{1/2}\mathbf{B}^{-1}\mathbf{A}^{1/2}\| =
  \rho(\mathbf{E})$ — which validates the authors' actual numerical procedure in lines 992–995
  (computing the largest-magnitude eigenvalue of $\vec{x} \mapsto \vec{x} - \mathbf{V}(\dots,
  \mathbf{A}\vec{x}, \vec{0}, J) = \mathbf{E}\vec{x}$ via `eigs`) — whereas the Euclidean operator
  norm $\|\mathbf{E}\|$ can strictly exceed $\|\mathbf{E}\|_{\mathbf{A}}$.
- **Counterexample in Lean**: `Papers.arxiv_2306_06182.errata_appendix_symmetric_vcycle_l2_norm_counterexample`
  (`Papers/arxiv_2306_06182/Appendix.lean`) instantiates a two-level 1D Poisson Galerkin V-cycle
  (`I 0 = Fin 1`, `I 1 = Fin 2`,
  $\mathbf{A}_1 = \bigl(\begin{smallmatrix} 2 & -1 \\ -1 & 2 \end{smallmatrix}\bigr)$,
  $\mathbf{P}_0 = [1, 1]^{\top}$, $\mathbf{A}_0 = [2]$) with one iteration of symmetric
  Gauss–Seidel pre- and post-smoothing (`M 1 = N 1 = (A 1).symmGaussSeidelPrecond`). Every
  standing and Appendix A assumption holds (`IsGalerkinHierarchy 1 A P`, contractive symmetric
  smoother, `IsEnergySelfAdjoint (A 1) E`, and `E = 1 - B⁻¹ * A 1` for symmetric invertible `B`),
  giving $\mathbf{E} = \bigl(\begin{smallmatrix} 0 & 1/128 \\ 0 & 1/64 \end{smallmatrix}\bigr)$
  with $\mathbf{E}^{\top} \ne \mathbf{E}$ and
  $\|\mathbf{E}\|_{\mathbf{A}_1} = \rho(\mathbf{E}) = 1/64 < \sqrt{5}/128 = \|\mathbf{E}\|$.
- **Repaired statements**: In `Papers/arxiv_2306_06182/Appendix.lean`,
  `isEnergySelfAdjoint_exVCycleErrorMatrix` and
  `isEnergySelfAdjoint_exVCycleErrorMatrix_symmGaussSeidel` prove multilevel
  $\mathbf{A}$-self-adjointness of $\mathbf{E}$, `exists_isSymm_precond_of_isEnergySelfAdjoint`
  proves the symmetric preconditioner representation $\mathbf{E} = \mathbf{I} - \mathbf{B}^{-1}
  \mathbf{A}$, `isGreatest_norm_spectrum_exVCycleErrorMatrix` and
  `isGreatest_norm_spectrum_one_sub_inv_mul` prove that $\|\mathbf{E}\|_{\mathbf{A}}$ equals the
  spectral radius of $\mathbf{E}$ (justifying `eigs` applied to `sub_exVCycleStep_mul_zero_eq`),
  and `energyOpNorm_one_sub_inv_mul_eq_norm_of_isSymm` establishes Euclidean norm equality
  $\|\mathbf{E}\|_{\mathbf{A}} = \|\mathbf{E}\|$ under the exact commuting condition
  $(\mathbf{I} - \mathbf{B}^{-1}\mathbf{A})^{\top} = \mathbf{I} - \mathbf{B}^{-1}\mathbf{A}$
  (`isSymm_one_sub_inv_mul_iff`).
