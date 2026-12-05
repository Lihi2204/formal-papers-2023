# Dropout Ensemble Kalman Inversion for High Dimensional Inverse Problems

Lean 4 formalization of the mathematical theory in Shuigen Liu, Sebastian Reich, and Xin T. Tong,
*Dropout Ensemble Kalman Inversion for High Dimensional Inverse Problems* (`arXiv:2308.16784`,
SIAM Journal on Numerical Analysis, 2025, DOI `10.1137/23m159860x`).

## Formalization Notes

Source: Shuigen Liu, Sebastian Reich, and Xin T. Tong, *Dropout Ensemble Kalman Inversion for High
Dimensional Inverse Problems* (`arXiv:2308.16784`, SIAM Journal on Numerical Analysis, 2025, DOI
`10.1137/23m159860x`; compiled LaTeX source `DEKI.tex`).

The items below record compiled statements and proof steps in `DEKI.tex` that do not hold
literally under the paper's standing assumptions, together with formalized counterexamples and
adjusted formulations in `namespace Papers.arxiv_2308_16784`.

### 1. Lemma B.2(4) (Appendix B, `DEKI.tex` lines 1222–1246)

- **Claim in source**: For positive semidefinite matrices $0 \preceq A \preceq B$ and any monotone
  increasing function $\psi : \mathbb{R} \to \mathbb{R}$, $\psi(A) \preceq \psi(B)$ in the Loewner
  order (and $\psi(A) \succeq \psi(B)$ for any monotone decreasing $\psi$).
- **Issue**: Ordinary scalar monotonicity does not imply operator monotonicity; when $A$ and $B$ do
  not commute, $\psi(A) \preceq \psi(B)$ fails for general monotone functions (for example,
  $\psi(x) = x^3$ or $\psi(x) = (1 + x)^{-2}$).
- **Counterexample**: `Papers.arxiv_2308_16784.not_cfc_mono_of_monotone`
  (`MatrixAnalysis.lean`), exhibiting $2 \times 2$ non-commuting positive semidefinite matrices
  $0 \preceq A \preceq B$ for which $A^3 \not\preceq B^3$.
- **Formalization**:
  - Ordered eigenvalue comparison holds unconditionally for arbitrary monotone or antitone $\psi$:
    `eigenvalues₀_cfc_le_of_monotone` and `eigenvalues₀_cfc_le_of_antitone` (`MatrixAnalysis.lean`).
  - Loewner comparison holds when $A$ and $B$ commute: `cfc_le_cfc_of_commute_of_monotone`
    (`MatrixAnalysis.lean`).

### 2. Lemma B.3 (Appendix B, `DEKI.tex` lines 1248–1283) and intermediate proof step (3.7) in Proposition 3.1 (Section 3.2, `DEKI.tex` line 331)

- **Claim in source**: Lemma B.3 asserts that for positive semidefinite
  $A, B \in \mathbb{R}^{n \times n}$ with $0 < m \le M$ and $m I \preceq A \preceq M I$,
  $$B(I + M B)^{-2} \preceq (I + B A)^{-1} B (I + A B)^{-1} \preceq B(I + m B)^{-2}.$$
  Its proof applies Lemma B.2(4) to $\psi(x) = (1 + x)^{-2}$, which is not operator antitone.
  The proof of Proposition 3.1 then invokes Lemma B.3 at display (3.7) to bound $C_{n+1}^{uu}$ in
  terms of $C_n^{uu}$.
- **Issue**: Both the upper and lower Loewner inequalities in Lemma B.3 (and consequently the
  intermediate display (3.7) in the proof of Proposition 3.1) fail in general when $A$ and $B$ do not
  commute. By contrast, all final stated conclusions of Proposition 3.1 itself hold verbatim.
- **Counterexamples**: `Papers.arxiv_2308_16784.not_lem_Ccmp_loewner_upper` and
  `Papers.arxiv_2308_16784.not_lem_Ccmp_loewner_lower` (`MatrixAnalysis.lean`), both using
  $B = \mathrm{diag}(1, 2)$ and $A = \bigl(\begin{smallmatrix} 2 & 1 \\ 1 & 2 \end{smallmatrix}\bigr)$
  (satisfying $1 \cdot I \preceq A \preceq 3 \cdot I$).
- **Formalization**:
  - Using operator antitonicity of matrix inversion ($X \preceq Y \implies Y^{-1} \preceq X^{-1}$
    for positive definite $X, Y$) together with $B_\varepsilon = B + \varepsilon I \to B$, the
    Kalman covariance update satisfies the exact Loewner bounds
    `kalman_cov_loewner_upper`:
    $$(I + B A)^{-1} B (I + A B)^{-1} \preceq B (I + 2 m B)^{-1},$$
    and `kalman_cov_loewner_lower_general` / `kalman_cov_loewner_lower`:
    $$B (I + (2 M + M^2 \|B\|) B)^{-1} \preceq (I + B A)^{-1} B (I + A B)^{-1},$$
    which specializes to $B (I + 3 M B)^{-1} \preceq (I + B A)^{-1} B (I + A B)^{-1}$ whenever
    $M \|B\| \le 1$ (`MatrixAnalysis.lean`).
  - For the $L^2$ operator norm, the exact quadratic contraction factor holds whenever $m \|B\| \le 1$:
    `l2_opNorm_kalman_cov_le` proves
    $$\|(I + B A)^{-1} B (I + A B)^{-1}\| \le \frac{\|B\|}{(1 + m \|B\|)^2}$$
    (`MatrixAnalysis.lean`).
  - With these amended bounds replacing Lemma B.3 and display (3.7), the downstream ordered
    eigenvalue sandwich (3.8), the uniform modified condition number bound (3.5), the exponential
    operator-norm decay (3.6), and all stated claims of Propositions 3.1 and 3.2 hold verbatim
    (`EnsembleCollapse.lean`).

### 3. Lemma A.1 (Appendix A.5, `DEKI.tex` lines 1169–1209)

- **Claim in source**: Under the adaptive step size $\tilde{h}_n = \mu \|C_n^{uu}\|^{-1}$,
  $$\|z - \mathcal{H}(\bar{u}_{n+1})\| \le (1 + M \sqrt{\mu / 2}) \|z - \mathcal{H}(\bar{u}_n)\|.$$
- **Issue**: Line 1202 invokes that $\mathcal{H}$ is $M$-Lipschitz, whereas Assumptions 3.1
  (Section 3.1, `DEKI.tex` lines 262–289) impose $M$ only on the truncated linearizations
  $H_n$ (equation (3.2)), not on $\nabla \mathcal{H}$. Because the truncation threshold
  $M_G$ in equation (2.10) (`DEKI.tex` line 194) is chosen independently of $\sup_u \|\nabla \mathcal{G}(u)\|$,
  Assumptions 3.1 do not imply $M$-Lipschitzness of $\mathcal{H}$.
- **Counterexample**: `Papers.arxiv_2308_16784.not_lem_meanstab_without_lipschitz`
  (`LinearizationError.lean`), exhibiting a smooth Tikhonov-regularized problem satisfying all of
  Assumptions 3.1 and $0 < \mu \le L^{-1}$ for which the stated residual inequality fails.
- **Formalization**:
  - `norm_dekiMeanStep_sub_le` (`LinearizationError.lean`) establishes the unconditional parameter
    increment bound $\|\bar{u}_{n+1} - \bar{u}_n\| \le \sqrt{\mu / 2} \|z - \mathcal{H}(\bar{u}_n)\|$.
  - `mean_stability` and `norm_res_dekiMeanSeq_le` (`LinearizationError.lean`) prove the residual
    bound with the explicit hypothesis `∀ u v, ‖H u - H v‖ ≤ M * ‖u - v‖`.

### 4. Lemma 3.5 (Section 3.3, `DEKI.tex` lines 493–508; Appendix A.2, lines 898–982) and Theorem 3.4 (Section 3.3, `DEKI.tex` lines 462–473 & 510–545)

- **Claim in source**: Under Assumptions 3.1 and the adaptive step sizes
  $h_n = \theta \|C_n^{uu}\|^{-1}$, $\tilde{h}_n = \mu \|C_n^{uu}\|^{-1}$ with $\theta \le M^{-2}$
  and $\mu \le L^{-1}$, Lemma 3.5 asserts
  $$\mathbb{E}_n l(\bar{u}_{n+1}) - l_{\min} \le (1 - 2\beta_0 + \Delta_n)(l(\bar{u}_n) - l_{\min}) + \Delta_n l_{\min},$$
  and Theorem 3.4 deduces exponential convergence for $n \ge n_0$.
- **Issue**: Appendix A.2 (lines 915 and 960) uses $\|G_n\| = \|\nabla \mathcal{H}(\bar{u}_n)\| \le M$,
  which is not implied by Assumptions 3.1 (`H_n^\top H_n \preceq M^2 I` bounds only the truncated
  linearizations $H_n$). Without $\|\nabla \mathcal{H}(u)\| \le M$, the Gauss–Newton damping factor
  $(I + \tilde{h}_n G_n \tilde{C}_n^{uu} G_n^\top)^{-1}$ can be much smaller than $(1 + \mu M^2)^{-1}$,
  making the actual one-step decrease strictly smaller than $2\beta_0 (l(\bar{u}_n) - l_{\min})$.
- **Counterexample**: `Papers.arxiv_2308_16784.not_lem_onestep_without_lipschitz`
  (`OneStepCounterexample.lean`), exhibiting a concrete Tikhonov-regularized inverse problem
  ($\mathcal{G}(u) = (\cos 20u, \sin 20u)$, $\mathcal{C}_0^{-1/2} = 1$, $y = 0$, $d_u = 1, d_y = 2, J = 2$)
  satisfying every condition of Assumptions 3.1 (`HasBoundedHessian`, `HasBoundedLinearizations`,
  `IsLSmooth`, `SatisfiesPL`), step-size constraints, zero-sum initial deviations, and positive
  projector diagonal, on which the inequality of Lemma 3.5 strictly fails.
- **Formalization**: Adding the explicit $M$-Lipschitz hypothesis `∀ u, ‖fderiv ℝ H u‖ ≤ M`, both the
  one-step inequality (`one_step_expected_loss_le`, `condExp_loss_dekiMeanSeq_succ_le` in
  `OneStep.lean`) and exponential convergence (`convergence_condExp`, `convergence_expected` in
  `Convergence.lean`) hold with the paper's explicit rates $\beta_0$, $\beta$, $\Delta_n$, and $n_0$.
- **Minor proof-text notes (amended statements unaffected)**:
  - In the proof of Theorem 3.4 (`DEKI.tex` line 544), the displayed constant
    $C_2 = (1 - \beta)^{n_0} C_1 / (1 - \beta - \delta)$ omits the factor $l_{\min}$ carried
    through lines 534–539; `constC2` (`OneStep.lean`) retains $l_{\min}$, giving
    $C_2 = (1 - \beta)^{n_0} C_1 l_{\min} / (1 - \beta - \delta)$ and preserving the existential
    claim of Theorem 3.4 (`DEKI.tex` line 472).
  - In Appendix A.2 (`DEKI.tex` line 954), the text writes
    $\tilde{h}_n \le \mu \|\tilde{C}_n^{uu}\|^{-1}$ (reversing the inequality implied by
    $\|\tilde{C}_n^{uu}\| \le \|C_n^{uu}\|$), whereas the estimate actually used on line 961 is
    $\tilde{h}_n \|\tilde{C}_n^{uu}\|^{3/2} = \mu \|C_n^{uu}\|^{-1} \|\tilde{C}_n^{uu}\|^{3/2} \le \mu \|\tilde{C}_n^{uu}\|^{1/2}$,
    which holds directly and is proved without the reversed intermediate step in `OneStep.lean`.

## Source & Attribution

- **Title**: *Dropout Ensemble Kalman Inversion for High Dimensional Inverse Problems*
- **Author(s)**: Shuigen Liu, Sebastian Reich, Xin T. Tong
- **Copyright**: Copyright © 2025 Shuigen Liu, Sebastian Reich, Xin T. Tong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.16784 (`arXiv:2308.16784`); DOI: https://doi.org/10.1137/23m159860x; SIAM Journal on Numerical Analysis
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled mathematical definition, assumption, construction, lemma, proposition, theorem, and
  proof in Sections 1–3 and Appendices A–C of `DEKI.tex`
  (`arXiv:2308.16784`) is formalized inside `namespace Papers.arxiv_2308_16784` on canonical
  `Mathlib`, `TauCeti`, and `PaperLib` carriers (`EuclideanSpace ℝ (Fin d)`, `Matrix.PosSemidef`,
  Loewner order `≤`, `Matrix.Norms.L2Operator`, continuous functional calculus `cfc`,
  `Submodule.starProjection`, `ProbabilityTheory.bernoulliMeasure`, `Measure.pi`,
  `Measure.infinitePi`, `MeasureTheory.Filtration`, and `MeasureTheory.condExp`).
- All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
  `sorry`s and zero external axioms.
- Section 4 (numerical experiments, Figures 1–4) and Appendix D (LEKI numerical comparison
  configuration) consist of empirical simulation setups and plots rather than mathematical theorems
  and are outside the theorem scope.
- Where compiled statements in `arXiv:2308.16784` fail literally under the stated hypotheses
  (Lemmas B.2(4), B.3, A.1, and 3.5, and Theorem 3.4 without explicit `M`-Lipschitzness of `H`),
  both compiling counterexamples and sharp amended theorems are formalized and documented in
  `## Formalization Notes`.

## Module Map

| Module | Paper Coverage | Main Declarations |
| --- | --- | --- |
| [`Papers/arxiv_2308_16784.lean`](Papers/arxiv_2308_16784/) | Umbrella export | Re-exports all 9 submodules below |
| [`MatrixAnalysis.lean`](Papers/arxiv_2308_16784/MatrixAnalysis.lean) | Appendix B (Lemmas B.1–B.3) | `sherman_morrison_woodbury`, `eigenvalues₀_le_of_le`, `mul_le_mul_transpose`, `cfc_le_cfc_of_le_on_spectrum`, `not_cfc_mono_of_monotone`, `eigenvalues₀_cfc_le_of_monotone`, `cfc_le_cfc_of_commute_of_monotone`, `not_lem_Ccmp_loewner_upper`, `not_lem_Ccmp_loewner_lower`, `kalman_cov_loewner_upper`, `kalman_cov_loewner_lower_general`, `kalman_cov_loewner_lower`, `l2_opNorm_kalman_cov_le` |
| [`Defs.lean`](Papers/arxiv_2308_16784/Defs.lean) | Sections 1–2, 3.1, Appendix C | `regForward`, `regData`, `loss`, `jacMatrix`, `empCov`, `dropCovUU`, `integral_dropCovUU_eq`, `ekiStep_mem_span`, `dekiMeanStep`, `gaussNewtonStep`, `dekiDevStep`, `dekiDevSeq`, `dekiMeanSeq`, `HasBoundedHessian`, `HasBoundedLinearizations`, `IsLSmooth`, `SatisfiesPL`, `remark_linearize_transpose_mul`, `remark_linearize_bounds`, `reduced_qr_pseudoinverse_eq`, `l2_opNorm_orth_mul_orth` |
| [`LinearizationTruncation.lean`](Papers/arxiv_2308_16784/LinearizationTruncation.lean) | Section 2.3 (equation (2.10)), Section 3.1, Appendix C | `frobeniusSq`, `svdTrunc`, `l2_opNorm_svdTrunc_le`, `frobeniusSq_sub_svdTrunc_le`, `reducedQRTruncOp`, `l2_opNorm_reducedQRTruncOp_le`, `frobeniusSq_sub_reducedQRTruncOp_le`, `frobeniusSq_stacked_sub_reducedQRTruncOp_le`, `reducedQRTruncOp_mul_eq`, `reducedQR_truncation_equiv` |
| [`EnsembleCollapse.lean`](Papers/arxiv_2308_16784/EnsembleCollapse.lean) | Section 3.2 (Propositions 3.1–3.2) | `modCondNum`, `condUpperBound`, `rank_empCov_dekiDevSeq`, `modCondNum_dekiDevSeq_le`, `l2_opNorm_empCov_dekiDevSeq_le`, `range_empCov_dekiDevSeq_eq`, `projMatrix`, `diag_empCov_dekiDevSeq_ge`, `pos_min_diag_projMatrix_iff` |
| [`LinearizationError.lean`](Papers/arxiv_2308_16784/LinearizationError.lean) | Section 3.3 (Proposition 3.3), Appendices A.1, A.5 (Lemma A.1) | `norm_dekiMeanStep_sub_gaussNewtonStep_le`, `norm_gaussNewtonStep_sub_le`, `norm_dekiMeanStep_sub_le`, `not_lem_meanstab_without_lipschitz`, `mean_stability`, `norm_res_dekiMeanSeq_le` |
| [`OneStep.lean`](Papers/arxiv_2308_16784/OneStep.lean) | Section 3.3 (Lemma 3.5), Appendix A.2 | `beta0`, `deltaN`, `deltaCollapse`, `constC1`, `betaRate`, `warmupSteps`, `constC2`, `dekiMaskSpace`, `dekiFiltration`, `one_step_gaussNewton_expected_descent`, `one_step_expected_loss_le`, `condExp_loss_dekiMeanSeq_succ_le` |
| [`OneStepCounterexample.lean`](Papers/arxiv_2308_16784/OneStepCounterexample.lean) | Section 3.3 (Lemma 3.5 formalization note) | `not_lem_onestep_without_lipschitz` |
| [`Convergence.lean`](Papers/arxiv_2308_16784/Convergence.lean) | Section 3.3 (Theorem 3.4, Remarks (2)/(4), Lemma 3.6), Appendix A.3 | `convergence_condExp`, `convergence_expected`, `integral_loss_dekiMeanSeq_warmup_le`, `condExp_weighted_excess_loss_succ_le`, `summable_weighted_error`, `betaRate_le_scaling`, `scaling_rate_and_warmup`, `warmupSteps_le_log_dim`, `intended_domain_deki_convergence_witness` |
| [`QueryComplexity.lean`](Papers/arxiv_2308_16784/QueryComplexity.lean) | Section 3.4 (Proposition 3.7), Appendix A.4 | `tikhonovLossLinear`, `tikhonovOptLinear`, `isMinOn_tikhonovOptLinear`, `ZerothOrderAlgo`, `query_complexity_lower_bound_of_lt`, `query_complexity_lower_bound` |
