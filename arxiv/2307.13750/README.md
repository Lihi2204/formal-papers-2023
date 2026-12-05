# Formalization of *Solution Path of Time-varying Markov Random Fields with Discrete Regularization* (`arXiv:2307.13750v1`)

## Source & Attribution

- **Title**: *Solution Path of Time-varying Markov Random Fields with Discrete Regularization*
- **Author(s)**: Salar Fattahi, Andres Gomez
- **Copyright**: Copyright © 2023 Salar Fattahi, Andres Gomez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.13750 (`arXiv:2307.13750`, version `v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This repository directory provides a Lean 4 formalization of the mathematical theory developed in Salar Fattahi and Andrés Gómez, *"Solution Path of Time-varying Markov Random Fields with Discrete Regularization"* (`arXiv:2307.13750v1`, `main_arXiv.tex`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero extra axioms.

- **Formalized sections**:
  - **Section 2** (Problem formulation): exponential-family densities, population and empirical mean parameters, Gaussian precision/covariance parameterization, and discrete node/edge indicator MRFs.
  - **Section 4** (Proposed method): `(ProxGL)` constrained formulation, exact coordinatewise decoupling, sparsely-changing and smoothly-changing parameter classes (Definitions 1–2), deterministic estimation error and sparsistency (Theorem 2), and the $\mathcal{O}(p T^3)$ solution-path guarantee (Theorem 1).
  - **Section 5** (Efficient algorithm): $\gamma = 1$ closed form, fixed-parameter and parametric cardinality dynamic programming (Propositions 1, Lemmas 1–4), the $\mathcal{O}(T)$ greedy $\ell_0$ subproblem solver (Lemma 5, Algorithm 1, Proposition 2), and piecewise-linear Jensen interpolation + $\mathcal{O}(T^3)$ DP for $q \ge 1$ (Lemma 6).
  - **Section 6** (Statistical guarantees): local Lipschitzness and exponential tail deviation (Definition 3, Assumption 1, Proposition 3), GMRF quadratic-form concentration and soft-thresholded precision estimation (Assumption 2, Definition 4, Lemmas 7–10, Theorem 3, diagonal-dominance and unconstrained-sparsity remarks), DMRF Hoeffding bounds and tree-reweighted backward mapping (Assumption 3, Lemmas 11–13, Theorem 4), and single-sample-per-time kernel averaging with sub-gamma MGF control (Assumptions 4–5, Lemmas 14–16, Propositions 4–6).
  - **Non-vacuity & repaired statements**: joint satisfiability witnesses on concrete $2 \times 2$ time-varying GMRFs and 2-node binary DMRFs, alongside 14 machine-checked counterexamples for source statement discrepancies (see [Formalization Notes](#formalization-notes)).
- **Out of scope**: Section 7 reports empirical computational experiments on synthetic and stock-market datasets and contains no formal mathematical theorems.

## Module Map

| Module | Paper Coverage | Key Declarations |
| :--- | :--- | :--- |
| [Defs.lean](Papers/arxiv_2307_13750/Defs.lean) | Sec. 2, Sec. 4 (`exp`, `generalopt1`, `generaloptrepeated`, Defs. 1–2) | `expFamilyDensity`, `meanParam`, `empiricalMean`, `proxGLObjective`, `IsProxGLOptimal`, `isProxGLOptimal_iff_forall_coord`, `IsSparselyChanging`, `IsSmoothlyChanging` |
| [StatisticalFoundation.lean](Papers/arxiv_2307_13750/StatisticalFoundation.lean) | Sec. 4 (Thm. 2), Sec. 6 (Def. 3, Assump. 1, Prop. 3) | `estimation_error_of_proxGLOptimal`, `sparsistency_smooth_of_proxGLOptimal`, `sparsistency_sparse_of_proxGLOptimal`, `IsLocallyLipschitzBackMap`, `HasExpTailBound`, `backward_mapping_deviation` |
| [DynamicProgramming.lean](Papers/arxiv_2307_13750/DynamicProgramming.lean) | Sec. 5.1–5.2 (Eqs. `eq:opt`, `eq_v`, `eq:defCont`, `eq:optCard`, Lemmas 1–4) | `gammaOneCoordSolver`, `dpValueV`, `dpValueV_eq_min_recursion`, `computeFixedDP_eq_dpValueV`, `paramValueNu`, `paramValueNu_eq_iInf_recursion`, `evalParametricPath_eq_ofReal_dpValueV` |
| [SubproblemSolvers.lean](Papers/arxiv_2307_13750/SubproblemSolvers.lean) | Sec. 5.3.1 ($q = 0$, Eq. `eq:defCont01`, Lemma 5, Alg. 1, Prop. 2) | `dummyExtValue_eq_subproblemValueF`, `one_le_sum_temporalPenalty_zero_of_sup_gt_inf`, `l0GreedySolve_optimal`, `l0GreedyPrefixScan_optimal`, `computeL0SubproblemTable_eq_subproblemValueF` |
| [ConvexSubproblems.lean](Papers/arxiv_2307_13750/ConvexSubproblems.lean) | Sec. 5.3.2 ($q \ge 1$, Lemma 6, Eqs. `eq:interpolation`, `eq:recursion2`) | `linearInterp`, `jensen_linearInterp_le`, `exists_subintervalOptimal_interpolation`, `convexDPValueF1_eq_min_recursion`, `computeConvexSubproblemTable_optimal`, `convexSubproblemOps_le` |
| [SolutionPath.lean](Papers/arxiv_2307_13750/SolutionPath.lean) | Sec. 4 (Thm. 1), Sec. 5 (Prop. 1) | `buildCoordSolutionPath`, `isScaled1DOptimal_evalScaled1DSolutionPath`, `coordSolutionPathOps_le`, `buildProxGLSolutionPath`, `isProxGLOptimal_evalProxGLSolutionPath`, `proxGLSolutionPathOps_le`, `proxGLSolutionPath_nonvacuous` |
| [GaussianMRF.lean](Papers/arxiv_2307_13750/GaussianMRF.lean) | Sec. 2 (`gmrf`), Sec. 6.1 (Assump. 2, Def. 4, Lemmas 7–10, Thm. 3) | `multivariateGaussianPDFReal_inv_eq_expFamilyDensity`, `gmrfSampleCov_hasExpTailBound`, `matrixSoftThreshold_opNorm_sub_le_general`, `gmrfApproxBackward_bias_and_lip`, `gmrf_sample_complexity`, `isWeaklySparse_of_diagDominant` |
| [DiscreteMRF.lean](Papers/arxiv_2307_13750/DiscreteMRF.lean) | Sec. 2 (`dmrf`), Sec. 6.2 (Assump. 3, Eq. `eq_tre`, Lemmas 11–13, Thm. 4) | `dmrfMeasure`, `dmrf_empiricalMean_tail_bound`, `dmrfTRWBackward_isLocallyLipschitz`, `dmrf_backward_mapping_deviation`, `dmrf_sample_complexity_error`, `dmrf_sample_complexity_smooth`, `dmrf_sample_complexity_sparse`, `dmrf_sample_complexity_nonvacuous` |
| [KernelConcentration.lean](Papers/arxiv_2307_13750/KernelConcentration.lean) | Sec. 6.3 (Eq. `eq_ker`, Assumps. 4–5, Lemmas 14–16, Prop. 4) | `kernelEmpiricalMean`, `HasBoundedMeanDerivatives`, `IsSmoothingKernel`, `triweightKernel_isSmoothingKernel`, `kernel_expectation_bias`, `kernel_mean_deviation`, `kernel_mean_error`, `kernel_backward_mapping_deviation` |
| [KernelAveraging.lean](Papers/arxiv_2307_13750/KernelAveraging.lean) | Sec. 6.3 (Props. 5–6) & intended-domain witnesses | `gmrf_kernel_sample_complexity`, `dmrf_kernel_sample_complexity`, `gmrf_sample_complexity_nonvacuous`, `gmrf_kernel_sample_complexity_nonvacuous`, `dmrf_kernel_sample_complexity_nonvacuous` |
| [Counterexamples.lean](Papers/arxiv_2307_13750/Counterexamples.lean) | Counterexamples to source discrepancies | 14 counterexample theorems covering Thms. 2–4, Prop. 2–3, 6, Alg. 1, Assump. 5, and Lemmas 6–10, 14–15 |
| [arxiv-2307.13750.lean](Papers/arxiv_2307_13750/) | Top-level paper umbrella | Re-exports all modules under `Papers.«arxiv-2307.13750»` |

## Formalization Notes

Several statement and proof discrepancies in `arXiv:2307.13750v1`—such as transposed weights $0 < \gamma < 1 / (1 + D)$ vs. $D / (1 + D) < \gamma \le 1$, weak vs. strict signal inequalities, non-strict overlap in Algorithm 1 and right-boundary closeout in Proposition 2, zero-pinned boundary averages in Lemma 6, inverted variance scale and soft-thresholding conditions in GMRF Lemmas 7–10, and interior/sub-gamma conditions in kernel averaging—are formalized with machine-checked counterexamples in [Counterexamples.lean](Papers/arxiv_2307_13750/Counterexamples.lean) and documented in [Formalization Notes](#formalization-notes).

This document records statement and proof-propagation discrepancies identified while formalizing
Salar Fattahi and Andrés Gómez, *"Solution Path of Time-varying Markov Random Fields with Discrete
Regularization"*, `arXiv:2307.13750v1` (`main_arXiv.tex`). Each item
cites the compiled location in `arXiv:2307.13750v1`, states the mathematical discrepancy on the
paper's canonical carriers, pairs it with a machine-checked counterexample in
`Papers/arxiv-2307.13750/Counterexamples.lean` verified under standard Lean axioms, and identifies
the sharp repaired statement proved in `Papers/arxiv-2307.13750/`.

---

### 1. Theorem 2 (`thm_constrained`): Smooth-Regime Weight Range for $\gamma$

- **Source location (`arXiv:2307.13750v1`)**: Theorem 2 (`thm_constrained`,
  `main_arXiv.tex:414`) and its proof (`main_arXiv.tex:450-471`, specifically lines `452` and
  `459-466`), together with the corresponding smooth-sparsistency clauses in Theorem 3
  (`thm_gmrf_sample`, `main_arXiv.tex:882`), Theorem 4 (`thm_dmrf_sample`,
  `main_arXiv.tex:993`), Proposition 5 (`prop_gmrf_sample_ker`, `main_arXiv.tex:1170`), and
  Proposition 6 (`prop_dmrf_sample_ker`, `main_arXiv.tex:1208`).
- **Discrepancy**: In `(ProxGL)` (`generalopt1`, `main_arXiv.tex:362-367`, repeated at
  `main_arXiv.tex:450-455`), the objective places weight $\gamma$ on the absolute $\ell_0$
  regularizer $\sum_{t=0}^T \|\theta_t\|_0$ and weight $1 - \gamma$ on the temporal $\ell_q$
  regularizer $\sum_{t=1}^T \|\theta_t - \theta_{t-1}\|_q^q$. In lines `459-466` of the proof, the
  two weights are transposed to $(1 - \gamma)$ on $\sum_{t=0}^T \mathbb{I}\{\theta_{t;i} \ne 0\}$
  and $\gamma$ on $\sum_{t=1}^T |\theta_{t;i} - \theta_{t-1;i}|^q$, leading to the condition
  $\gamma D / (1 - \gamma) < 1$, i.e., $0 < \gamma < 1 / (1 + D)$. Under the `(ProxGL)` objective as
  defined in `generalopt1`, eliminating false positives via
  $\gamma \sum_{t \notin \mathcal{S}} \mathbb{I}\{\widehat{\theta}_{t;i} \ne 0\} \le (1 - \gamma) D
  < \gamma$ requires $(1 - \gamma) D < \gamma$, which corresponds to the complementary regime
  $D / (1 + D) < \gamma \le 1$. When $0 < \gamma < 1 / (1 + D)$ with $D > 0$, paying an extra
  $\ell_0$ active penalty $\gamma$ can strictly reduce the temporal variation cost $(1 - \gamma) D$,
  producing false positives outside $\mathrm{supp}(\theta^\star_t)$.
- **Lean counterexample**:
  `Papers.«arxiv-2307.13750».counterexample_thm_constrained_smooth_gamma`
  (`Papers/arxiv-2307.13750/Counterexamples.lean`), with $T = 1$, $p = 1$, $q = 1$, $D = 1$,
  $\gamma = 1/4 \in (0, 1 / (1 + D))$, $c = (1, 1/4)$, $\lambda = (1/4, 1/4)$, and
  $\theta^\star = (1, 0)$, where every `(ProxGL)` minimizer satisfies $\widehat{\theta}_1 \ne 0$
  (attaining optimal value $11/16$ at $\widehat{\theta} = (3/4, 1/2)$, whereas $\theta_1 = 0$ forces
  objective $\ge 13/16$).
- **Repaired declarations**:
  `Papers.«arxiv-2307.13750».sparsistency_smooth_of_proxGLOptimal`
  (`Papers/arxiv-2307.13750/StatisticalFoundation.lean`), and the smooth-regime clauses of
  `gmrf_sample_complexity`, `dmrf_sample_complexity_smooth`, `gmrf_kernel_sample_complexity`, and
  `dmrf_kernel_sample_complexity` under $D / (1 + D) < \gamma \le 1$.

---

### 2. Theorem 2 (`thm_constrained`): Strict vs. Weak Minimum-Signal Separation

- **Source location (`arXiv:2307.13750v1`)**: Theorem 2 (`thm_constrained`,
  `main_arXiv.tex:414, 418`) and its proof (`main_arXiv.tex:444-448` and `475-479`).
- **Discrepancy**: Theorem 2 states weak inequalities
  $2 \lambda_t \le \min_{i \in \mathcal{S}_t} |\theta^\star_{t;i}|$ (lines `414`, `418`) and
  $2 \lambda_t + 2 \lambda_{t-1} \le \min_{i \in \mathcal{D}_t} |\theta^\star_{t;i} -
  \theta^\star_{t-1;i}|$ (line `418`), whereas the proof steps at lines `447` and `478` deduce
  strict positivity $|\widehat{\theta}_{t;i}| \ge |\theta^\star_{t;i}| - 2 \lambda_t > 0$ and
  $|\widehat{\theta}_{t;i} - \widehat{\theta}_{t-1;i}| \ge |\theta^\star_{t;i} -
  \theta^\star_{t-1;i}| - 2 \lambda_t - 2 \lambda_{t-1} > 0$. At the boundary equality
  $2 \lambda_t = |\theta^\star_{t;i}|$ (for example $c_t = \lambda_t = 1/2$ and
  $\theta^\star_t = 1$), the identically zero trajectory $\theta = 0$ is box-feasible with objective
  value $0$ and is the unique `(ProxGL)` minimizer for every $\gamma \in (0, 1]$ and $q \ge 0$, so
  $\mathrm{supp}(\widehat{\theta}_t) = \emptyset \ne \mathrm{supp}(\theta^\star_t)$. (In addition,
  the proof for $q = 0$ at `main_arXiv.tex:482-488` does not depend on the upper bound $D_0$, so the
  repaired sparse-change statement omits the unused `IsSparselyChanging` hypothesis.)
- **Lean counterexample**:
  `Papers.«arxiv-2307.13750».counterexample_thm_constrained_nonstrict_signal`
  (`Papers/arxiv-2307.13750/Counterexamples.lean`).
- **Repaired declarations**:
  `Papers.«arxiv-2307.13750».sparsistency_smooth_of_proxGLOptimal` and
  `Papers.«arxiv-2307.13750».sparsistency_sparse_of_proxGLOptimal`
  (`Papers/arxiv-2307.13750/StatisticalFoundation.lean`), using strict signal inequalities `<`.

---

### 3. Algorithm 1 (`alg_greedy`) and Proposition 2 (`prop_beta1`): Non-Strict Overlap and Prefix Closeout

- **Source location (`arXiv:2307.13750v1`)**: Algorithm 1 (`alg_greedy`,
  `main_arXiv.tex:615-642`, Line 7 at `main_arXiv.tex:626`) and Proposition 2 (`prop_beta1`,
  `main_arXiv.tex:644-659`, specifically `main_arXiv.tex:645`).
- **Discrepancy**:
  1. Line 7 of Algorithm 1 (`main_arXiv.tex:626`) tests strict inequality
     $\max\{\ell_t, \bar\ell\} < \min\{u_t, \bar u\}$ to extend a constant segment. A single
     constant value is feasible across the segment whenever the closed intervals have nonempty
     intersection, i.e., $\max\{\ell_t, \bar\ell\} \le \min\{u_t, \bar u\}$ (matching the strict
     separation hypothesis $\max \ell_t > \min u_t$ of Lemma 5, `lem:lb0`,
     `main_arXiv.tex:605`). In particular, when $a > 0$ (so the dummy endpoint at $a - 1$ has
     $\ell_{a-1} = u_{a-1} = 0$, `main_arXiv.tex:596`) and $\ell_a < 0 < u_a$, the intersection is
     the singleton $\{0\}$ with $\max\{\ell_a, 0\} = 0 = \min\{u_a, 0\}$; strict `<` triggers
     spurious breakpoints at both $a$ and $b < T + 1$, returning $\bar f = 2$ when $f(a, b) = 0$.
  2. The second sentence of Proposition 2 (`main_arXiv.tex:645`) states that for $b_0 < b$, the raw
     truncated array $\{\hat\theta_t\}_{a-1}^{b_0}$ from a run on $[a, b)$ is optimal for
     $f(a, b_0)$. When $b = T + 1$ (unpinned right boundary $\ell_b = -\infty, u_b = +\infty$) and
     $b_0 < T + 1$ (where `eq:defCont0`, `main_arXiv.tex:591-595`, includes the $0$-pinned right
     endpoint penalty $\mathbb{I}[\theta_{b_0 - 1} \ne 0]$, i.e., $\ell_{b_0} = u_{b_0} = 0$), a
     later bound $\ell_{b - 1} > 0$ can shift the final segment midpoint $(\bar\ell + \bar u) / 2$
     away from $0$, giving objective $1$ on $[a, b_0)$ when $f(a, b_0) = 0$. Because the forward
     loop state after $b_0 - a$ steps depends only on indices $a, \dots, b_0 - 1$, applying the
     $b_0$ right-dummy step and tail assignment to each prefix state recovers $f(a, b_0)$ and an
     optimal subinterval trajectory for all $b_0 \in (a, T + 1]$ in a single $\mathcal{O}(T)$ scan.
- **Lean counterexamples**:
  `Papers.«arxiv-2307.13750».counterexample_alg_greedy_strict_lt` and
  `Papers.«arxiv-2307.13750».counterexample_prop_beta1_raw_truncation`
  (`Papers/arxiv-2307.13750/Counterexamples.lean`).
- **Repaired declarations**:
  `Papers.«arxiv-2307.13750».l0GreedyStep`, `l0GreedySolve_optimal`,
  `l0GreedySolve_subinterval_optimal`, `l0GreedyPrefixScan`, and `l0GreedyPrefixScan_optimal`
  (`Papers/arxiv-2307.13750/SubproblemSolvers.lean`).

---

### 4. Lemma 6 (`lem:interpolation`): Zero-Pinned Endpoint Averages for $q \ge 1$

- **Source location (`arXiv:2307.13750v1`)**: Lemma 6 (`lem:interpolation`,
  `main_arXiv.tex:668-670`, under $0 < a < b < T + 1$ from `main_arXiv.tex:665`).
- **Discrepancy**: In `eq:defCont` (`main_arXiv.tex:515-520`), the subproblem objective $f(a, b)$
  includes the zero-pinned boundary penalties $\mathbb{I}[a > 0] |\theta_a - 0|^q$ and
  $\mathbb{I}[b < T + 1] |\theta_{b-1} - 0|^q$. When $a > 0$ and $a + 1 < b$, coordinate $\theta_a$
  enters the objective through $|\theta_a - 0|^q + |\theta_{a+1} - \theta_a|^q$, so an unconstrained
  minimizer satisfies $\theta^*_a = (0 + \theta^*_{a+1}) / 2 = \theta^*_{a+1} / 2$ rather than
  $\theta^*_a = \theta^*_{a+1}$ (and symmetrically $\theta^*_{b-1} = \theta^*_{b-2} / 2$ when
  $b < T + 1$, whereas $\theta^*_a = \theta^*_{a+1}$ holds at $a = 0$ and
  $\theta^*_{b-1} = \theta^*_{b-2}$ holds at $b = T + 1$; when $b = a + 1$ with $a > 0$ or
  $b < T + 1$, an unconstrained minimizer satisfies $\theta^*_a = 0$).
- **Lean counterexample**:
  `Papers.«arxiv-2307.13750».counterexample_lem_interpolation_left_endpoint`
  (`Papers/arxiv-2307.13750/Counterexamples.lean`), with $T = 3$, $q = 2$, $a = 1$, $b = 3$,
  $\ell = (-10, -10, 3, -10)$, and $u = (10, 10, 10, 10)$, where the unique minimizer on $[1, 3)$
  has $\theta^*_1 = 3 / 2$ and $\theta^*_2 = 3$, so $\theta^*_1 \notin \{\theta^*_2, \ell_1, u_1\}$.
- **Repaired declarations**:
  `Papers.«arxiv-2307.13750».HasBoundaryOrMidpointValues` and
  `Papers.«arxiv-2307.13750».exists_subintervalOptimal_interpolation`
  (`Papers/arxiv-2307.13750/ConvexSubproblems.lean`).

---

### 5. Proposition 3 (`lem_back_dev`): Retention of the Tail Prefactor $c'$

- **Source location (`arXiv:2307.13750v1`)**: Proposition 3 (`lem_back_dev`,
  `main_arXiv.tex:741-746`, specifically line `744`, vs. proof line `754`).
- **Discrepancy**: Assumption 1 (`asp_exp`, `main_arXiv.tex:728-733`) bounds each coordinate
  tail by $c' \exp(-c N_t \delta^2)$ for some prefactor $c' > 0$. The proof of Proposition 3 at
  `main_arXiv.tex:754` derives the high-probability bound $1 - c' p^{-\tau}$ via a union bound over
  $p$ coordinates, whereas the theorem statement at `main_arXiv.tex:744` writes $1 - p^{-\tau}$
  without $c'$ (subsequent applications in Lemma 10 with $c' = 4$ and Lemma 13 with $c' = 2$ use the
  proof's $1 - c' p^{-\tau}$ form).
- **Lean counterexample**:
  `Papers.«arxiv-2307.13750».counterexample_lem_back_dev_missing_prefactor`
  (`Papers/arxiv-2307.13750/Counterexamples.lean`).
- **Repaired declaration**:
  `Papers.«arxiv-2307.13750».backward_mapping_deviation`
  (`Papers/arxiv-2307.13750/StatisticalFoundation.lean`).

---

### 6. Lemmas 7–10 and Theorem 3 (`l_Sigma`, `lem_error_lip`, `lem_yang`, `lem_bound_gmrf`, `thm_gmrf_sample`): GMRF Tail Scale, Soft-Thresholding Conditions, and Constants

- **Source location (`arXiv:2307.13750v1`)**: Lemma 7 (`l_Sigma`, `main_arXiv.tex:770-772`),
  Lemma 8 (`lem_error_lip`, `main_arXiv.tex:798-805`), Lemma 9 (`lem_yang`,
  `main_arXiv.tex:808-814`), Lemma 10 (`lem_bound_gmrf`, `main_arXiv.tex:853, 861-870`), and
  Theorem 3 (`thm_gmrf_sample`, `main_arXiv.tex:874-894`).
- **Discrepancies**:
  1. *Inverted variance scale in Lemma 7 (`main_arXiv.tex:771`)*: Adapting Lemma 1 of Ravikumar,
     Wainwright, Raskutti, and Yu (*Electronic Journal of Statistics* 5:935–980, 2011), Lemma 7
     writes $c = 3200 \max_i \{\Sigma^\star_{t;ii}\}^2$ in $\mathbb{P}(|\widehat{\Sigma}_{t;ij} -
     \Sigma^\star_{t;ij}| \ge \delta) \le 4 \exp(-c N_t \delta^2)$ rather than the reciprocal
     variance scale $c = 1 / (3200 (\max_i \Sigma^\star_{t;ii})^2)$ required by quadratic-form
     rescaling $X \mapsto \sigma X$.
  2. *Threshold bound in the first bullet of Lemma 8 (`main_arXiv.tex:802-803`)*: Lemma 8 places the
     upper bound $\nu \le (\kappa_2 / (20 s))^{1 / (1 - r)}$ only in its second bullet, although the
     proof of the first bullet (`main_arXiv.tex:824-828`) uses the same bound to guarantee
     $\|\mathrm{ST}_\nu(\Sigma^\star_t) - \Sigma^\star_t\|_\infty \le \kappa_2 / 2$, invertibility
     of $\mathrm{ST}_\nu(\Sigma^\star_t)$, and $\|[\mathrm{ST}_\nu(\Sigma^\star_t)]^{-1}\|_\infty
     \le 2 / \kappa_2$. Without this upper bound on $\nu$, $\mathrm{ST}_\nu(\Sigma^\star_t)$ can
     become nearly singular and exceed $(2 \kappa_1 / \kappa_2) \nu$.
  3. *Diagonal dominance in Lemma 9 (`main_arXiv.tex:811`)*: Adapting Lemma 1 of Yang, Lozano, and
     Ravikumar (*Advances in Neural Information Processing Systems* 27:2159–2167, 2014), separating
     the unthresholded diagonal entry ($|\Sigma_{ii} - \Sigma^\star_{t;ii}| \le \alpha$) from the
     off-diagonal entries gives the general bound
     $\|\mathrm{ST}_\nu(\Sigma) - \Sigma^\star_t\|_\infty \le 3 s \nu^{1 - r} + 2 s \nu^{-r} \alpha
     + \alpha$ (`matrixSoftThreshold_opNorm_sub_le_general`). Absorbing $+\alpha$ into
     $3 s \nu^{-r} \alpha$ requires $1 \le s \nu^{-r}$, which can fail on standalone $(s, r)$-weakly
     sparse matrices with small diagonal entries ($s \ll 1$), though it holds automatically whenever
     Assumption 2 (`asp_bound`) and $0 < \nu \le (\kappa_2 / (20 s))^{1 / (1 - r)}$ hold
     (`one_le_mul_rpow_neg_of_hasGMRFBoundedNorm`).
  4. *Propagated constants in Lemma 10 and Theorem 3 (`main_arXiv.tex:853, 862, 876`)*: Substituting
     $c = 1 / (3200 \kappa_3^2)$ and $p = |n|^2$ ($\log p = 2 \log |n|$ at $\tau' = 15/2$ so
     $p^{-\tau'} = |n|^{-15}$) yields threshold $\nu_t = 480 \kappa_3 \sqrt{\log |n| / N_t}$, sample
     prefactor $\mathcal{N}_{\mathrm{g}} = (480 \kappa_3)^2 (20 s / \kappa_2)^{2 / (1 - r)}$, and
     error prefactor $\mathcal{E}_{\mathrm{g}} = 960 \kappa_3 (\kappa_1 + 1) / \kappa_2^2$ (rather
     than unscaled $\nu_t = \sqrt{\log n / N_t}$ and inverse $\kappa_3$ dependencies in
     `main_arXiv.tex:853`), and the union bound across all $T + 1$ steps $t = 0, \dots, T$ yields
     probability $1 - 4 (T + 1) |n|^{-15}$ rather than $1 - 4 T |n|^{-15}$ (and similarly
     $1 - 2 (T + 1) p^{-8}$ in Theorem 4, `main_arXiv.tex:987`).
- **Lean counterexamples**:
  `Papers.«arxiv-2307.13750».counterexample_l_Sigma_uninverted_variance`,
  `counterexample_lem_error_lip_missing_nu_bound`, `counterexample_lem_yang_small_diag`, and
  `counterexample_lem_bound_gmrf_constants` (`Papers/arxiv-2307.13750/Counterexamples.lean`).
- **Repaired declarations**:
  `Papers.«arxiv-2307.13750».gmrfSampleCov_hasExpTailBound`,
  `matrixSoftThreshold_opNorm_sub_le_general`, `one_le_mul_rpow_neg_of_hasGMRFBoundedNorm`,
  `matrixSoftThreshold_opNorm_sub_le`, `gmrfApproxBackward_bias_and_lip`, `gmrfSampleThreshold`,
  `gmrfErrorConst`, `gmrf_backward_mapping_deviation`, and `gmrf_sample_complexity`
  (`Papers/arxiv-2307.13750/GaussianMRF.lean`).

---

### 7. Assumption 5 (`asp_kernel`) and Lemma 14 (`lem_ker_exp`): Boundary Truncation Bias and Kernel Derivative Scaling

- **Source location (`arXiv:2307.13750v1`)**: Assumption 5 (`asp_kernel`,
  `main_arXiv.tex:1027-1038`) and Lemma 14 (`lem_ker_exp`, `main_arXiv.tex:1045-1075`,
  specifically lines `1033`, `1048`, and `1068-1073`).
- **Discrepancies**:
  1. *Boundary truncation at $t / T \notin [h, 1 - h]$ and compact support*: Lemma 14
     (`main_arXiv.tex:1048`) states a vanishing $O(h^2 + h + T^{-2} h^{-5})$ expectation-bias bound
     for every $t \in \{0, \dots, T\}$, and Assumption 5 (`main_arXiv.tex:1028-1036`) omits compact
     support $\mathrm{supp}(K) \subseteq [-1, 1]$ and symmetry $K(-u) = K(u)$ from its formal
     conditions (mentioning symmetry in prose at `main_arXiv.tex:1020`). Even for a smooth,
     symmetric kernel supported on $[-1, 1]$ with $\int_{-1}^1 K(u)\,du = 1$ and constant mean
     $\mu(x) \equiv 1$ ($\Gamma_1 = \Gamma_2 = 0$), at the boundary $t = 0$ half of the kernel
     support lies outside $[0, 1]$, so $\int_0^1 h^{-1} K(x / h)\,dx = \int_0^1 K(u)\,du = 1 / 2$
     for every $0 < h \le 1$, leaving a non-vanishing bias $|1 - 1 / 2| = 1 / 2$ (and without
     compact support outside $[-1, 1]$, $K \equiv 1 / 2$ on $\mathbb{R}$ gives discrete bias $3 / 2$
     at $T = 4, h = 1 / 4$ while the verbatim right-hand side is $0$). On interior time steps
     $h \le t / T \le 1 - h$, the window $[t / T - h, t / T + h]$ lies inside $[0, 1]$, symmetry
     cancels the linear Taylor term ($\mathcal{A} \le (\Gamma_2 / 2) h^2$), and endpoint vanishing
     $f(0) = f(1) = 0$ equates the sum $\frac{1}{T} \sum_{s=0}^T f(s / T)$ to the composite
     trapezoidal rule with error bounded by $\max_{x \in [0, 1]} \|f''(x)\|_\infty / (12 T^2)$.
  2. *Unscaled kernel derivative bounds*: Line `1033` writes $|K'(x / h)| \le K_1 h^{-1}$ and
     $|K''(x / h)| \le K_2 h^{-2}$ for $-h \le x \le h$ and $0 < h \le 1$, whereas $u = x / h$
     already ranges over $[-1, 1]$ independently of $h$ and the chain-rule differentiation of
     $x \mapsto h^{-1} K((x - t / T) / h)$ in `main_arXiv.tex:1068` already supplies the factors
     $h^{-2}$ and $h^{-3}$. Formulating `IsSmoothingKernel` with standard unscaled bounds
     $|K'(u)| \le K_1$ and $|K''(u)| \le K_2$ yields
     $\|f''(x)\|_\infty \le \Gamma_2 K_u h^{-1} + 2 \Gamma_1 K_1 h^{-2} + \Gamma_0 K_2 h^{-3}$ and
     preserves the $O(T^{-1/4})$ rate at $h = T^{-1/4}$.
- **Lean counterexample**:
  `Papers.«arxiv-2307.13750».counterexample_lem_ker_exp_verbatim`
  (`Papers/arxiv-2307.13750/Counterexamples.lean`).
- **Repaired declarations**:
  `Papers.«arxiv-2307.13750».IsSmoothingKernel`, `triweightKernel_isSmoothingKernel`,
  `kernel_bias_continuous`, `kernel_bias_trapezoidal`, and `kernel_expectation_bias`
  (`Papers/arxiv-2307.13750/KernelConcentration.lean`).

---

### 8. Lemma 15 (`lem_ker_dev`), Lemma 16, and Propositions 4–6: Sub-Gamma MGF Concentration Across Time

- **Source location (`arXiv:2307.13750v1`)**: Lemma 15 (`lem_ker_dev`,
  `main_arXiv.tex:1077-1113`, specifically line `1080` and proof lines `1084-1091`), Lemma 16
  (`lem_backward_ker`, `main_arXiv.tex:1116-1124`), Proposition 4
  (`lem_back_dev_ker`, `main_arXiv.tex:1126-1145`), Proposition 5
  (`prop_gmrf_sample_ker`, `main_arXiv.tex:1162-1192`), and Proposition 6
  (`prop_dmrf_sample_ker`, `main_arXiv.tex:1200-1223`).
- **Discrepancy**: The proof of Lemma 15 (`main_arXiv.tex:1084-1091`) invokes sub-exponential sum
  concentration (Wainwright, *High-Dimensional Statistics*, Cambridge University Press, 2019,
  Proposition 2.9) using only Assumption 1 (`asp_exp`, `main_arXiv.tex:728-733`) at
  $N_s = 1$, which bounds $\mathbb{P}(|\phi(x_s)_i - \mu^\star_{s;i}| \ge \delta) \le c' \exp(-c
  \delta^2)$ only on the finite interval $\delta \in (0, v]$ and leaves tail behavior for
  $\delta > v$ unconstrained. Whenever $c' \exp(-c v^2) \ge 1$, Assumption 1 at $N_s = 1$ holds
  vacuously for centered random variables of arbitrarily large amplitude (for example independent
  Rademacher variables taking values $\pm 100$ with $v = 1$, $c = (\log 2) / 2$, and $c' = 3 / 2$),
  causing the kernel-averaged deviation at $T = 2, h = 1 / 2$ to exceed the claimed threshold with
  probability $1$. In addition, a kernel supported on $[-1, 1]$ vanishes outside $[t / T - h,
  t / T + h]$ and therefore cannot satisfy a uniform global lower bound $0 < K_l \le K((s - t) /
  (T h))$ across all $s \in \{0, \dots, T\}$ (`main_arXiv.tex:1104`). Formulating Lemma 15 and
  Proposition 4 under two-sided sub-gamma moment-generating-function control
  (`HasTwoSidedSubGammaMGF`) requires only the upper bound $0 \le K \le K_u$ and is satisfied
  unconditionally by centered GMRF sufficient statistics ($v_0 = 2 \kappa_3^2, c_0 = 2 \kappa_3$)
  and $[0, 1]$-valued DMRF sufficient statistics ($v_0 = 1 / 4, c_0 = 0$), yielding $O(T^{-1/4})$
  estimation and sparsistency guarantees on any interior sub-horizon $t_0, \dots, t_0 + M$ with
  $T^{-1/4} \le t_0 / T$ and $(t_0 + M) / T \le 1 - T^{-1/4}$ (with union-bound probabilities
  $1 - 2 (M + 1) |n|^{-15}$ in Proposition 5 and $1 - 2 (M + 1) p^{-8}$ in Proposition 6, and
  $\sqrt{\log |n|}$ scaling in $\lambda_t$ at `main_arXiv.tex:1164, 1189`).
- **Lean counterexample**:
  `Papers.«arxiv-2307.13750».counterexample_lem_ker_dev_heavy_tail`
  (`Papers/arxiv-2307.13750/Counterexamples.lean`).
- **Repaired declarations**:
  `Papers.«arxiv-2307.13750».kernel_mean_deviation`, `kernel_mean_error`, and
  `kernel_backward_mapping_deviation` (`Papers/arxiv-2307.13750/KernelConcentration.lean`), and
  `Papers.«arxiv-2307.13750».gmrf_kernel_sample_complexity` and `dmrf_kernel_sample_complexity`
  (`Papers/arxiv-2307.13750/KernelAveraging.lean`).

---

### 9. Theorem 4 (`thm_dmrf_sample`) and Proposition 6 (`prop_dmrf_sample_ker`): DMRF Approximation-Bias Thresholds and Estimation Error

- **Source location (`arXiv:2307.13750v1`)**: Theorem 4 (`thm_dmrf_sample`,
  `main_arXiv.tex:986-1005`, specifically lines `993` and `997`) and Proposition 6
  (`prop_dmrf_sample_ker`, `main_arXiv.tex:1200-1220`, specifically lines `1202`, `1206`,
  `1208`, and `1212`).
- **Discrepancies**:
  1. *Approximation-bias threshold $\Delta_t \le \bar\theta_t / 2$ and $\Delta_t \le \theta^{\min}_t / 2$*:
     Both Theorem 4 (`main_arXiv.tex:993, 997`) and Proposition 6 (`main_arXiv.tex:1208, 1212`)
     require only $\Delta_t \le \bar\theta_t / 2$ (smoothly-changing DMRFs) and $\Delta_t \le
     \theta^{\min}_t / 2$ (sparsely-changing DMRFs), while choosing $\lambda_t = \Delta_t +
     \text{rate}_t$ (`main_arXiv.tex:987, 1202`). Even when $\Delta_t = \bar\theta_t / 2 =
     \theta^{\min}_t / 2$ and the statistical rate term is arbitrarily small, we have
     $2 \lambda_t > \bar\theta_t$ (`2 * λ_t = 2 * Δ_t + 2 * rate_t > \bar\theta_t`), allowing the
     zero trajectory $\theta = 0$ to lie strictly inside the `(ProxGL)` feasible box
     $\Vert \widehat{\theta}^{\mathrm{back}}_t - \theta \Vert_\infty \le \lambda_t$ with high
     probability and forcing every `(ProxGL)` minimizer to collapse to $0$ (failing support
     recovery). On a 2-node binary DMRF ($p = 12$) with uniform edge weights $\rho \equiv 1$,
     node potentials $-2 \log 2$, and zero edge potentials, exact calculation gives marginal lower
     bound $\mu_{\min} = 1 / 4$, $\Delta_t = \log 2 = \bar\theta_t / 2 = \theta^{\min}_t / 2$, and
     support-recovery probability at most $4 p^{-8}$ for every sample size $N_0 \ge (16 /
     \mu_{\min}^2) \log p$ (Theorem 4) and every interior sub-horizon of arbitrarily large length
     $T$ (Proposition 6). Replacing $\Delta_t \le \bar\theta_t / 2$ and $\Delta_t \le
     \theta^{\min}_t / 2$ with $\Delta_t \le \bar\theta_t / 4$ and $\Delta_t \le
     \theta^{\min}_t / 4$ leaves room for the statistical deviation term inside
     $2 \lambda_t < \bar\theta_t$ (and $2 \lambda_t < \theta^{\min}_t$) as required by Theorem 2.
  2. *Omitted $\Delta_t +$ term in Proposition 6 estimation error (`main_arXiv.tex:1206`)*: Although
     line `1202` chooses $\lambda_t \asymp \Delta_t + \mathcal{E}^{\mathrm{ker}}_{\mathrm{d}}
     \sqrt{\log p} / T^{1/4}$, the estimation-error display at line `1206` writes
     $\Vert \widehat{\theta}_t - \theta^\star_t \Vert_\infty \lesssim
     \mathcal{E}^{\mathrm{ker}}_{\mathrm{d}} \frac{\sqrt{\log p}}{T^{1/4}}$ without the
     approximation-bias term $\Delta_t +$ (whereas Theorem 4 at `main_arXiv.tex:991` retains
     $\Delta_t +$); Theorem 2 gives $\Vert \widehat{\theta}_t - \theta^\star_t \Vert_\infty \le
     2 \lambda_t = 2 \Delta_t + \frac{12 \mathcal{A}_{\mathrm{d}}}{\mu_{\min} T^{1/4}}$.
  3. *Symbol typo in Theorem 4 (`main_arXiv.tex:997`)*: Line `997` writes
     $N_t \gtrsim (\mu_{\min} \cdot \theta^{\min}_t)^{-2} \log n$ instead of $\log p$ (where $p$
     is the dimension of the DMRF parameter vector $\theta^\star_t$).
- **Lean counterexamples**:
  `Papers.«arxiv-2307.13750».counterexample_thm_dmrf_half_bias` and
  `Papers.«arxiv-2307.13750».counterexample_prop_dmrf_ker_half_bias`
  (`Papers/arxiv-2307.13750/Counterexamples.lean`).
- **Repaired declarations**:
  `Papers.«arxiv-2307.13750».dmrf_sample_complexity_smooth` and
  `Papers.«arxiv-2307.13750».dmrf_sample_complexity_sparse`
  (`Papers/arxiv-2307.13750/DiscreteMRF.lean`), and
  `Papers.«arxiv-2307.13750».dmrf_kernel_sample_complexity` (`2 * dmrfKernelRadius ...` and
  $\Delta_t \le \bar\theta_t / 4, \theta^{\min}_t / 4$ in
  `Papers/arxiv-2307.13750/KernelAveraging.lean`).
