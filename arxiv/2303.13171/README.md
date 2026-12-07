# Adaptive Step-Size Control for Global Approximation of SDEs Driven by Countably Dimensional Wiener Process (`arXiv:2303.13171v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, constructions, lemmas, propositions,
theorems, remarks, and Section 5.2 benchmark model of Łukasz Stępień, *Adaptive step-size control
for global approximation of SDEs driven by countably dimensional Wiener process*
(`arXiv:2303.13171v1`, submitted 2023-03-23), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

This section records three mathematical boundary and quantifier discrepancies identified while
formalizing Łukasz Stępień, *Adaptive step-size control for global approximation of SDEs driven by
countably dimensional Wiener process* (`arXiv:2303.13171v1`).
Each item is accompanied by a public counterexample theorem proved under standard Lean axioms on
genuine infinite-dimensional SDE carriers satisfying all standing assumptions, together with the
amended theorem used for all downstream results.

---

### 1. Theorem 2 (Equations (23) and (24))

- **Source statement (`arXiv:2303.13171v1`, Section 3, Theorem 2, Equations (23)–(24))**: For every $\bar{M} =
  (M_n)_{n=1}^\infty \in \mathcal{G}_\delta$, Theorem 2 writes the lower bounds as pointwise-in-$n$
  infima over the entire classes $\chi_{noneq}^{\bar{M}}$ and $\chi_{eq}^{\bar{M}}$:
  $$M_n^{1/2}\,\mathcal{C}_{noneq} \lessapprox \inf_{\overline{X} \in \chi_{noneq}^{\bar{M}}}
    \bigl(\operatorname{cost}(\overline{X}_{M_n, \bar{k}_n})\bigr)^{1/2}
    \|X - \overline{X}_{M_n, \bar{k}_n}\|_2,$$
  $$M_n^{1/2}\,\mathcal{C}_{eq} \lessapprox \inf_{\overline{X} \in \chi_{eq}^{\bar{M}}}
    \bigl(\operatorname{cost}(\overline{X}_{M_n, \bar{k}_n})\bigr)^{1/2}
    \|X - \overline{X}_{M_n, \bar{k}_n}\|_2.$$
- **Note**: In Section 3 (Equation (13)), the step-count window
  $\overline{C}_2 n^{1/2} \le \bar{k}_n \le \overline{C}_1 n$ is required only for $n \ge n_0$
  with an algorithm-dependent threshold $n_0 = n_0(\overline{X})$ (and, in $\chi_{eq}$,
  equidistance holds from an algorithm-dependent index $n_1(\overline{X})$). Note that the paper's
  own proof (Equations (20) and (22)) actually fixes an individual method
  $\overline{X}$ first and takes $n \to \infty$. When the infimum is instead taken pointwise in $n$
  before $n \to \infty$ over all $\overline{X} \in \chi_{noneq}^{\bar{M}}$ (or
  $\chi_{eq}^{\bar{M}}$), at each fixed index $m$ one can choose an equidistant admissible method
  $\overline{X}^{(m)}$ with $n_0(\overline{X}^{(m)}) = m + 1$, $\bar{k}_m = 1$, and identically
  zero output at index $m$. For $a \equiv 0$, $x_0 = 0$, and $\sigma(t) =
  (1 + \varepsilon - t)^{-1} e_0$ ($\varepsilon = (e^8 - 1)^{-1}$), the resulting pointwise infimum
  is strictly positive of order $\Theta(M_m^{1/2})$ while bounded above by $\sqrt{8}\,M_m^{1/2} <
  \frac{8}{9}\,M_m^{1/2}\,\mathcal{C}_{noneq} \le \frac{8}{9}\,M_m^{1/2}\,\mathcal{C}_{eq}$, so
  the asymptotic ratio exceeds $9 / 8 > 1$.
- **Formal counterexamples (standard Lean axioms)**:
  - `Papers.arxiv_2303_13171.not_asympLe_pointwise_inf_noneq`
    (`Papers/arxiv_2303_13171/PointwiseInfCounterexample.lean`)
  - `Papers.arxiv_2303_13171.not_asympLe_pointwise_inf_eq`
    (`Papers/arxiv_2303_13171/PointwiseInfCounterexample.lean`)
- **Sharp amended theorems**:
  - Individual-method asymptotic lower bounds (Equations (20) and (22)):
    `Papers.arxiv_2303_13171.proof_lower_bound_noneq` and
    `Papers.arxiv_2303_13171.proof_lower_bound_eq` (`Papers/arxiv_2303_13171/LowerBounds.lean`).
  - Pointwise-in-$n$ infimum lower bounds over subclasses with uniform step-window parameters
    $(\overline{C}_1, \overline{C}_2, n_0)$ (and uniform equidistance threshold $n_1$):
    `Papers.arxiv_2303_13171.th_AC_noneq_uniform_inf` and
    `Papers.arxiv_2303_13171.th_AC_eq_uniform_inf` (`Papers/arxiv_2303_13171/LowerBounds.lean`).

---

### 2. Theorem 3 (Second Clause, Equations (50)–(51))

- **Source statement (`arXiv:2303.13171v1`, Section 4.3, Theorem 3)**: Under standing assumptions `(S1)`–
  `(S3)` for an arbitrary positive strictly decreasing decay sequence $\delta(k) \to 0$, Theorem 3
  asserts that for every sequence $\bar{M} = (M_n)_{n=1}^\infty$ satisfying $\delta^{-1}(n^{-1/2})
  = o(M_n)$, there exists an admissible truncation sequence $\bar{M}^* = (M_n^*)_{n=1}^\infty \in
  \mathcal{G}_\delta$ with $M_n^* = o(M_n)$ attaining Equations (50) and (51).
- **Note**: For slowly (logarithmically) decaying sequences such as $\delta(k) =
  1 / \log(k + 2)$ — which satisfies `(S1)`–`(S3)` for genuine infinite-dimensional diffusions —
  one has $\delta^{-1}(n^{-1/2}) \le e^{\sqrt{n}}$, whereas membership $M^* \in
  \mathcal{G}_\delta$ requires $\sqrt{n} / \log(M_n^* + 2) \to 0$, i.e., $M_n^* \ge e^{\omega(\sqrt{n})}$.
  Choosing $M_n = (n + 1)(\lceil e^{\sqrt{n}} \rceil + 1)$ gives $\delta^{-1}(n^{-1/2}) = o(M_n)$,
  yet every sequence with $M_n^* \le M_n$ eventually satisfies $\log(M_n^* + 2) = O(\sqrt{n})$ and
  therefore cannot belong to $\mathcal{G}_\delta$.
- **Formal counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2303_13171.not_exists_littleO_admissibleTruncations_logDecay`
    (`Papers/arxiv_2303_13171/OptimalAlgorithms.lean`)
- **Sharp amended theorems**:
  - **Scaling-decay sufficient condition**: under the moderate upper-scaling condition
    `IsScalingDecaySeq δ` (`∀ η > 0, ∃ C ≥ 1, ∀ᶠ k, δ(C k) ≤ η δ(k)`, satisfied by all power
    decays $(k + 1)^{-q}$ with $q > 0$, `isScalingDecaySeq_rpow`), every sequence $M$ with
    $\delta^{-1}(n^{-1/2}) = o(M_n)$ admits $M^* \in \mathcal{G}_\delta$ with $M_n^* = o(M_n)$
    such that `adaptiveEulerMethod` and `equidistantEulerMethod` satisfy Equations (50) and (51):
    `Papers.arxiv_2303_13171.exists_admissibleTruncation_littleO` and
    `Papers.arxiv_2303_13171.th_AC_final_almost_optimal`
    (`Papers/arxiv_2303_13171/OptimalAlgorithms.lean`).
  - **Exact unconstrained necessary-and-sufficient condition**: for **every** decay sequence
    `IsDecaySeq δ` (without any scaling assumption, including logarithmic decays), an admissible
    refinement $M^* \in \mathcal{G}_\delta$ with $M_n^* = o(M_n)$ exists if and only if
    $\forall c > 0,\ \sqrt{n}\,\delta(\lfloor c M_n \rfloor) \to 0$
    (`Papers.arxiv_2303_13171.exists_admissibleTruncation_littleO_iff`), under which Equations (50)
    and (51) hold unconditionally in `Papers.arxiv_2303_13171.th_AC_final_almost_optimal_of_tendsto`
    (`Papers/arxiv_2303_13171/OptimalAlgorithms.lean`).

---

### 3. Section 5.2 Exponential Integral vs. Incomplete Gamma Identification (Equations (55)–(56))

- **Source statement (`arXiv:2303.13171v1`, Section 5.2)**: After deriving the upper bound
  $$\|\sigma(t) - P_l(\sigma(t))\|_{\ell^2}^2 \le (e^{2T} + 2)^2
    \int_{(2p - 1)\log(l + 1)}^{+\infty} e^{-v} v^{-1}\,\mathrm{d}v$$
  (Equation (55)), Section 5.2 identifies the integral on the right-hand side with the
  upper incomplete gamma function $\Gamma(1, (2p - 1)\log(l + 1))$ and applies Equation (56)
  ($\Gamma(1, x) = e^{-x}$) to conclude $\|\sigma(t) - P_l(\sigma(t))\|_{\ell^2} \le
  (e^{2T} + 2)(l + 1)^{1/2 - p}$ for all $p > 1 / 2$ and $l > 1$.
- **Note**: Because $\Gamma(s, x) = \int_x^\infty v^{s - 1} e^{-v}\,\mathrm{d}v$, the
  integrand $v^{-1} e^{-v}$ corresponds to $s = 0$ ($\Gamma(0, x) = E_1(x)$), whereas
  $\Gamma(1, x) = \int_x^\infty e^{-v}\,\mathrm{d}v = e^{-x}$. When $x = (2p - 1)\log(l + 1)$ is
  small (for instance $l = 2$ and $p = \frac{1}{2} + \frac{1}{200 \log 3} > \frac{1}{2}$, where
  $x = 1 / 100$), $\int_x^\infty e^{-v} v^{-1}\,\mathrm{d}v > 1 > e^{-x} = \Gamma(1, x)$.
- **Formal counterexample (standard Lean axioms)**:
  - `Papers.arxiv_2303_13171.exists_exp_integral_gt_incompleteGamma_one`
    (`Papers/arxiv_2303_13171/SimulationModel.lean`)
- **Sharp amended theorems**:
  - Equation (55) and Equation (56) (for integer $s \ge 1$) hold as stated:
    `Papers.arxiv_2303_13171.simDiffusion_norm_sub_projL2_sq_le_integral` and
    `Papers.arxiv_2303_13171.incompleteGamma_nat_eq`.
  - Whenever $(2p - 1)\log(M + 1) \ge 1$, $v^{-1} \le 1$ on $(x_M, \infty)$ yields the unit-prefactor
    bound $\|\sigma(t) - P_M(\sigma(t))\|_{\ell^2} \le (e^{2T} + 2)(M + 1)^{1/2 - p}$:
    `Papers.arxiv_2303_13171.simDiffusion_norm_sub_projL2_le_of_one_le`.
  - Across all $M \ge 0$ and all $p > 1 / 2$, `simDiffusion` satisfies `(S1)`–`(S3)` with decay
    sequence $\delta(M) = (M + 1)^{1/2 - p}$ and constant `simDiffusionConst T hp`:
    `Papers.arxiv_2303_13171.diffusionHypotheses_simDiffusion`
    (`Papers/arxiv_2303_13171/SimulationModel.lean`).

## Source & Attribution

- **Title**: *Adaptive step-size control for global approximation of SDEs driven by countably dimensional Wiener process*
- **Author(s)**: Łukasz Stępień
- **Copyright**: Copyright © 2023 Łukasz Stępień (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.13171 (`arXiv:2303.13171v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Conventions

- **Mathematical scope**: Covers Sections 1–4, Section 5.2's analytical benchmark SDE model and
  asymptotic constants, and the Appendix (Fact 2, Lemma 2, and the proof of Proposition 2). Section 5.1
  consists of an illustrative Python/Numba CUDA kernel listing and Table 1 in Section 5.2 reports
  empirical Monte Carlo simulation ratios; all mathematical formulas, hypotheses, tail estimates,
  and closed-form constants in Section 5.2 are formalized in `SimulationModel.lean`. Lemma 1
  is formalized both verbatim (`p = 2`, `lemma_sol`) and in the full `[PPMSLS]` generality
  `p ∈ [2, ∞)` (`lemma_sol_lp`, `integral_rpow_truncSol_sub_le`, `integral_rpow_sol_sub_le`).
- **Standing non-degeneracy convention**: When $\sigma \equiv 0$ on $[0, T]$, both the
  informational cost (`methodCost_of_forall_eq_zero`) and the constants $\mathcal{C}_{noneq},
  \mathcal{C}_{eq}$ equal $0$ (`constNoneq_pos_iff`, `constEq_pos_iff`); asymptotic ratio
  relations `AsympLe` and `AsympEq` are stated under the non-degeneracy condition
  $\exists t \in [0, T], \sigma(t) \ne 0$.
- **Source refinements**: Three boundary/quantifier refinements in Theorem 2, Theorem 3, and
  Section 5.2 are documented with compiling counterexamples and sharp amended statements in
  `## Formalization Notes`.

## Module Map

| Module | Contents & Source Correspondence (`arXiv:2303.13171v1`) |
|:--- |:--- |
| `Papers/arxiv_2303_13171/Basic.lean` | Section 2 (preliminaries, Equation (4), Remark 2 derivative bounds in Equation (11) and truncation-class properties) and Appendix Fact 2 (deterministic Riemann-sum convergence): $\ell^2(\mathbb{R})$ (`SeqL2`), coordinate projections `projL2`, asymptotic relations (`AsympLe`, `AsympEq`, `LittleO`, `BigOmega`), decay sequences `IsDecaySeq`, generalized inverse `decayInv`, truncation class `admissibleTruncations` ($\mathcal{G}_\delta$), `DriftHypotheses`, `DiffusionHypotheses`, constants `constNoneq` ($\mathcal{C}_{noneq}$) and `constEq` ($\mathcal{C}_{eq}$), `constNoneq_le_constEq`, and Fact 2 Riemann-sum bounds `norm_sum_projL2_sub_integral_le` and `norm_sq_sum_projL2_sub_integral_le`. |
| `Papers/arxiv_2303_13171/TimePartition.lean` | Deterministic partitions `TimePartition T`, `TimePartition.meshSize`, `TimePartition.subintervalIdx`, and uniform meshes `equidistantPartition` (`equidistantPartition_meshSize`). |
| `Papers/arxiv_2303_13171/ProcessL2Norm.lean` | Global $L^2(\Omega \times [0, T])$ process seminorm `l2ProcessNorm` (`l2ProcessNormSq`), triangle inequality, and Fubini slice identities. |
| `Papers/arxiv_2303_13171/WienerIntegral.lean` | Finite-rank and Hilbert–Schmidt deterministic Wiener integrals `wienerInt` and `wienerIntInf`, Doob $L^2$ maximal bounds, and $L^2$ increment bounds. |
| `Papers/arxiv_2303_13171/WienerLpBounds.lean` | General `L^p` (`1 < p`) centered-Gaussian increment moment bounds and Doob $L^p$ maximal inequalities `integral_rpow_sSup_wienerInt_le` and `integral_rpow_sSup_wienerIntInf_le` for `wienerInt` and `wienerIntInf`. |
| `Papers/arxiv_2303_13171/TruncatedSDE.lean` | Section 2 Lemma 1 (Equations (1), (5), (6)) and Proposition 1 (Equation (7)): unique strong solutions `sol` ($X$) and `truncSol` ($X^M$), uniform $L^2$ bounds and $1/2$-Hölder regularity (`lemma_sol`), arbitrary `p ∈ [2, ∞)` $L^p$ running-supremum and $1/2$-Hölder bounds (`lemma_sol_bound_trunc_lp`, `lemma_sol_bound_inf_lp`, `lemma_sol_regularity_trunc_lp`, `lemma_sol_regularity_inf_lp`, `lemma_sol_lp`), and global truncation rate `prop_infdim` (`sup_{0 ≤ t ≤ T} ‖X(t) - X^M(t)‖_{L^2} ≤ K₁ δ(M)`). |
| `Papers/arxiv_2303_13171/GridEulerBridge.lean` | Section 3 conditional grid Euler diffusion `gridCondEulerDiff` and piecewise Brownian bridge decomposition `gridEulerDiff_sub_gridCondEulerDiff_eq_bridge`. |
| `Papers/arxiv_2303_13171/BridgeIndependence.lean` | Gaussian covariance vanishing and joint independence between discrete Wiener evaluations `gridWienerVec` and subinterval Brownian bridges (`indepFun_bridge_eval_gridWienerVec`). |
| `Papers/arxiv_2303_13171/BrownianBridgeProjection.lean` | Section 3 (Equations (16)–(17)): exact conditional projection error (`l2ProcessNormSq_gridEulerDiff_sub_cond`) and $L^2$ orthogonality minimization (`l2ProcessNormSq_gridEulerDiff_sub_measurable_ge`). |
| `Papers/arxiv_2303_13171/TruncatedRegularity.lean` | Appendix fourth-moment and arbitrary `2 ≤ p` increment regularity bounds (`integral_pow_four_truncSol_sub_le`, `integral_rpow_truncSol_sub_le`, `integral_rpow_sol_sub_le`) for `truncSol` and `sol`. |
| `Papers/arxiv_2303_13171/DriftDiscretization.lean` | Appendix proof of Proposition 2: three-term drift discretization $A_{n,1}, A_{n,2}, A_{n,3}$, Taylor remainder with martingales, and Gronwall closure. |
| `Papers/arxiv_2303_13171/EulerUpperBound.lean` | Section 2 Proposition 2 (Equation (10)), Theorem 1, and Appendix Lemma 2: continuous-time truncated Euler process `eulerProcess` ($\widetilde{X}_{M,n}^E$, Equation (9)), piecewise-linear Euler interpolant `eulerInterp`, uniform second-moment bound `lemma_scheme_bound`, finite-dimensional error bound `prop_findim` / `l2ProcessNorm_truncSol_sub_eulerProcess_le`, and combined upper bound `upper_bound` / `l2ProcessNorm_sol_sub_eulerProcess_le`. |
| `Papers/arxiv_2303_13171/AdmissibleMethods.lean` | Section 3 (Equations (12)–(15)): non-degeneracy characterizations `constNoneq_pos_iff` and `constEq_pos_iff`, admissible classes `AdmissibleMethod` ($\chi_{noneq}$) and `AdmissibleMethod.IsEquidistant` ($\chi_{eq}$), `methodCost`, zero-cost deterministic case ($\sigma \equiv 0$, `methodCost_of_forall_eq_zero`), augmented partition `unionPartition` (`unionPartition_steps_le`), and mesh-refinement lifting `refineWienerVec`. |
| `Papers/arxiv_2303_13171/LowerBounds.lean` | Section 3 (Equations (18)–(24)) and Theorem 2: error lower-bound estimate `err_lower_est_1` (Equation (18)), individual-method lower bounds `proof_lower_bound_noneq` (Equation (20)) and `proof_lower_bound_eq` (Equation (22)), and uniform step-window infimum bounds `th_AC_noneq_uniform_inf` and `th_AC_eq_uniform_inf` (Equations (23)–(24)). |
| `Papers/arxiv_2303_13171/PointwiseInfCounterexample.lean` | Counterexamples `not_asympLe_pointwise_inf_noneq` and `not_asympLe_pointwise_inf_eq` showing why unrestricted pointwise-in-$n$ infima in Equations (23)–(24) fail without uniform step-window thresholds. |
| `Papers/arxiv_2303_13171/EquidistantEuler.lean` | Section 4.1: `equidistantEulerMethod` ($X_{M_n^*, n}^{Eq*} \in \chi_{eq}$, Equations (25)–(26)), Equations (27)–(29) (`equiv_optimal_1`, `equiv_optimal_2`, `eq_limit_final`), and asymptotic optimality `equidistantEulerMethod_asympEq` (Equation (30)). |
| `Papers/arxiv_2303_13171/AdaptiveStepSize.lean` | Section 4.2: `IsStepControlSeq` (Equation (31)), adaptive mesh `adaptiveRawGrid` (Equation (32)), `adaptiveSteps`, `adaptivePartition`, `adaptiveEulerMethod` ($X_{M_n^*, k_n^*}^* \in \chi_{noneq}$), Fact 1 (`fact_stepsize`), Equations (41), (45), (46), (48) (`step_sum1_integral`, `step_limit_square`, `step_limit_change`, `step_cnoneq_limit_1`), and `adaptiveEulerMethod_asympEq`. |
| `Papers/arxiv_2303_13171/OptimalAlgorithms.lean` | Section 4.3: Theorem 3 lower bounds `th_final_AC_noneq_lower` and `th_final_AC_eq_lower` (Equation (49)), logarithmic-decay counterexample `not_exists_littleO_admissibleTruncations_logDecay`, `IsScalingDecaySeq`, `th_AC_final_almost_optimal`, unconstrained necessary-and-sufficient characterization `exists_admissibleTruncation_littleO_iff` and `th_AC_final_almost_optimal_of_tendsto` (Equations (50)–(51)), Remark 7 (`remark_asymptotic_benefit`), and `logDivTruncation_mem_admissibleTruncations` (Equation (52)). |
| `Papers/arxiv_2303_13171/SimulationModel.lean` | Section 5.2 (Equations (53)–(57)): benchmark coefficients `simDrift` and `simDiffusion`, `incompleteGamma_nat_eq`, `exists_exp_integral_gt_incompleteGamma_one`, closed-form constants `constNoneq_simDiffusion` and `constEq_simDiffusion`, strict inequality `constNoneq_lt_constEq_simDiffusion`, `simTruncation_mem_admissible`, end-to-end instantiation `simModel_adaptive_and_equidistant_asympEq`, and nonlinear oscillatory model (`dampedSinDrift`, `oscillatoryDiffusion`). |
| `PaperLib/Probability/SDE/PathwiseFlow.lean` | Reusable pathwise contraction, Carathéodory measurability, Gronwall stability, and $L^p$ moment theory for scalar ODEs perturbed by continuous additive paths. |
