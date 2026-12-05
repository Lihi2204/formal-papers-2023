# Finite Elements with Switch Detection for Direct Optimal Control of Nonsmooth Systems with Set-Valued Step Functions (`arXiv:2303.18066v2`)

## Formalization Notes

The notes below record mathematical statement discrepancies, minor typographical corrections, and modeling details encountered when formalizing `cdc2023_fesd_step.tex` (`arXiv:2303.18066v2`, Armin Nurkanović, Jonathan Frey, Anton Pozharskiy, and Moritz Diehl, *Finite Elements with Switch Detection for Direct Optimal Control of Nonsmooth Systems with Set-Valued Step Functions*), together with compiling Lean 4 counterexamples on genuine domains satisfying all standing assumptions of the paper and sharp amended statements in [`Papers/arxiv_2303_18066/Errata.lean`](Papers/arxiv_2303_18066/Errata.lean).

### 1. Proposition 2: Codimension-2 Canopy vs. Full Filippov Convex Hull

- **Source location**: `cdc2023_fesd_step.tex` (`arXiv:2303.18066v2`), Section II.A, Proposition 2, lines 337–342.
- **Note**: Proposition 2 states unconditionally that for $\theta_i = \prod_{j \in \mathcal{C}_i} \bigl(\frac{1 - S_{i,j}}{2} + S_{i,j}\alpha_j\bigr)$, the step-function convexification $F_{\mathrm{S}}(x)$ coincides with the Filippov set $F_{\mathrm{F}}(x)$. While $\theta_i \ge 0$, $\sum_{i=1}^{n_f} \theta_i = 1$, and $F_{\mathrm{S}}(x) \subseteq F_{\mathrm{F}}(x)$ hold everywhere for any complete binary sign-tree partition (`stepFilippovSet_subset_filippovSet`), equality $F_{\mathrm{F}}(x) = F_{\mathrm{S}}(x)$ holds in general only when at most one switching function vanishes at $x$ (codimension $\le 1$). At a codimension-2 intersection $c_1(x) = c_2(x) = 0$, the multi-affine parameterization $\theta_i(\alpha)$ traces a rank-one surface inside the simplex that can be strictly smaller than the full convex hull of the neighboring vector fields.
- **Counterexample (`Papers.arxiv_2303_18066.prop3_codim2_counterexample`)**: Partition $\mathbb{R}^2$ into the four open quadrants via $c(x) = (x_1, x_2)$ and the complete $4 \times 2$ sign matrix `quadrantSignMatrix` $= [[1,1], [1,-1], [-1,1], [-1,-1]]$, with smooth constant quadrant vector fields $f_1 = (1, 1)$, $f_2 = (0, -1)$, $f_3 = (0, -1)$, $f_4 = (-1, 1)$. At the origin $x = (0, 0) \in \bigcap_{i=1}^4 \overline{R}_i$:
  - Taking $\theta = (\tfrac{1}{2}, 0, 0, \tfrac{1}{2})$ gives $(0, 1) \in F_{\mathrm{F}}(0)$.
  - For any $\alpha = (\alpha_0, \alpha_1) \in \Gamma(c(0)) = [0, 1]^2$, matching the first coordinate requires $\alpha_0 \alpha_1 - (1 - \alpha_0)(1 - \alpha_1) = 0$, i.e., $\alpha_1 = 1 - \alpha_0$, which forces the second coordinate to equal $4\alpha_0(1 - \alpha_0) - 1 = -(2\alpha_0 - 1)^2 \le 0 < 1$. Hence $(0, 1) \notin F_{\mathrm{S}}(0)$.
- **Adjusted formulation (`Papers.arxiv_2303_18066.prop3_sharp_repair`, `filippovSet_eq_stepFilippovSet_of_atMostOneZero`, `filippovSet_eq_stepFilippovSet_example1`)**: For any complete binary sign-tree partition $S$, $F_{\mathrm{S}}(x) \subseteq F_{\mathrm{F}}(x)$ holds unconditionally, and $F_{\mathrm{F}}(x) = F_{\mathrm{S}}(x)$ holds whenever $\{j \in \{1, \dots, n_c\} \mid c_j(x) = 0\}$ has cardinality at most $1$ (as well as everywhere for the 3-region binary tree in Example 1).

### 2. Table I: Union and Set-Difference Multiplier Formulas

- **Source location**: `cdc2023_fesd_step.tex` (`arXiv:2303.18066v2`), Section II.B, Table I, lines 458 and 461.
- **Note**: For $A = \{x \mid c_1(x) > 0\}$ and $B = \{x \mid c_2(x) > 0\}$, Table I lists $\theta_i = \alpha_1 + \alpha_2$ for $R_i = A \cup B$ and $\theta_i = \alpha_1 - \alpha_2$ for $R_i = A \setminus B$. These linear formulas hold when $A$ and $B$ are disjoint ($\alpha_1 \alpha_2 = 0$) and when $B \subseteq A$ ($\alpha_1 \alpha_2 = \alpha_2$), respectively, but fail in general when $A \cap B \neq \emptyset$ or $B \not\subseteq A$.
- **Counterexamples (`Papers.arxiv_2303_18066.table1_union_counterexample`, `table1_sdiff_counterexample`)**: Taking $c(x) = (x_1, x_2)$ on $\mathbb{R}^2$:
  - At $x = (1, 1) \in A \cap B$, the unique selector is $\alpha = (1, 1) \in \Gamma(c(x))$, giving $\alpha_1 + \alpha_2 = 2 \notin \gamma(\max(c_1(x), c_2(x))) = \{1\}$.
  - At $x = (-1, 1) \in B \setminus A$, the unique selector is $\alpha = (0, 1) \in \Gamma(c(x))$, giving $\alpha_1 - \alpha_2 = -1 \notin \gamma(\min(c_1(x), -c_2(x))) = \{0\}$.
- **Adjusted formulation (`Papers.arxiv_2303_18066.table1_union_general`, `table1_union_of_disjoint`, `table1_sdiff_general`, `table1_sdiff_of_subset`)**: The general inclusion-exclusion identities are $\theta_{A \cup B} = \alpha_1 + \alpha_2 - \alpha_1\alpha_2 \in \gamma(\max(c_1(x), c_2(x)))$ and $\theta_{A \setminus B} = \alpha_1 - \alpha_1\alpha_2 = \alpha_1(1 - \alpha_2) \in \gamma(\min(c_1(x), -c_2(x)))$, specializing to $\alpha_1 + \alpha_2$ when $\alpha_1\alpha_2 = 0$ and to $\alpha_1 - \alpha_2$ when $\alpha_1\alpha_2 = \alpha_2$.

### 3. Section IV.A, Eq. (23): Post-Switch Trajectory Sign

- **Source location**: `cdc2023_fesd_step.tex` (`arXiv:2303.18066v2`), Section IV.A, Eq. (23), line 781.
- **Note**: For $T > t_{\mathrm{s}} = 1$ in region $R_2 = \{x \mid \|x\|_2^2 > 1\}$ governed by $\dot{x} = A_2 x$ with $A_2 = \begin{bmatrix} 1 & -\omega \\ \omega & 1 \end{bmatrix}$ ($\omega = 2\pi$), the exact trajectory from $x(1) = (1, 0)$ is printed with a leading minus sign in its second component:
  $$x_{\mathrm{printed}}(t) = \bigl(\exp(t - t_{\mathrm{s}})\cos(\omega(t - t_{\mathrm{s}})),\; -\exp(t - t_{\mathrm{s}})\sin(\omega(t - t_{\mathrm{s}}))\bigr).$$
  Because $A_2$ induces counterclockwise rotation ($+\omega$ in the $(2, 1)$ entry), $x_{\mathrm{printed}}$ solves $\dot{x} = A_1 x$ rather than $\dot{x} = A_2 x$.
- **Counterexample (`Papers.arxiv_2303_18066.section4a_printed_post_ne_ode`)**: Evaluating at $t = \tfrac{5}{4} > 1$ gives $\frac{\mathrm{d}}{\mathrm{d}t}(x_{\mathrm{printed}, 1})(\tfrac{5}{4}) = -2\pi \exp(\tfrac{1}{4}) \neq +2\pi \exp(\tfrac{1}{4}) = (A_2 x_{\mathrm{printed}}(\tfrac{5}{4}))_1$.
- **Adjusted formulation (`Papers.arxiv_2303_18066.section4a_repaired_post_hasDerivAt`, `section4a_repaired_post_at_one`, `section4a_repaired_post_mem_region2`)**: Replacing the minus sign by a plus sign,
  $$x(t) = \bigl(\exp(t - t_{\mathrm{s}})\cos(\omega(t - t_{\mathrm{s}})),\; +\exp(t - t_{\mathrm{s}})\sin(\omega(t - t_{\mathrm{s}}))\bigr),$$
  solves $\dot{x}(t) = A_2 x(t)$ for all $t \in \mathbb{R}$, matches $x(1) = (1, 0)$, and satisfies $\|x(t)\|_2^2 - 1 > 0$ for all $t > 1$.

### 4. Minor Source Typos and Indexing Conventions

- **Section II.A, Eq. (7)**: In the definition of $F_{\mathrm{S}}(x)$, the factor inside the product over $j \in \mathcal{C}_i$ is printed as $\frac{1 - S_{i,j}}{2} + S_{i,j}\alpha_i$ with row index $\alpha_i$ instead of column index $\alpha_j$ (as used consistently in Example 1, Proposition 2 / Eq. (8), and Eq. (12b)). `stepMultiplier` and `stepFilippovSet` use the intended $\alpha_j$.
- **Section III.B–E, Eqs. (16)–(17), (21), and (22d)**: Eq. (16) writes $n = 1, \dots, N_{\mathrm{FE}}$ and Eq. (17) writes $n = 0, \dots, N_{\mathrm{FE}} - 1$ for $\lambda_{n,n_{\mathrm{s}}} = \lambda_{n+1,0}$; with 0-indexed finite elements $0, \dots, N_{\mathrm{FE}} - 1$, interior element boundaries are $n + 1 < N_{\mathrm{FE}}$ (i.e., $n = 0, \dots, N_{\mathrm{FE}} - 2$), and the prose below Lemma 4 writing $\lambda_{n+1,0} = \lambda_{n,0}$ refers to $\lambda_{n+1,0} = \lambda_{n,n_{\mathrm{s}}}$ from Eq. (17). In Eqs. (21) and (22d), $G_{\mathrm{std}}$ and $G_{\mathrm{FESD}}$ abbreviate the full argument tuple $(Z, h, s_0, q, T)$ introduced in Eqs. (15) and (20).
- **Section IV.B (Planar hopper)**: In the free-flight vector field $f_1(x, u)$ (line 828), the first block is printed as $q$, i.e. $(q, M^{-1} f_v(q, u), 1)$, instead of generalized velocity $v$, i.e. $(v, M^{-1} f_v(q, u), 1)$, and line 836 prints $x(0)$ with 8 entries omitting the initial clock state $t(0) = 0$. `hopperDynamics` uses $(v, M^{-1} f_v(q, u), 1)$.

### 5. Modeling Choices in `IsStepOCPFeasible` and `IsFESDStep`

- **`IsStepOCPFeasible` (Section I, Eq. 1)**: Enforces continuity on $[0, T]$ (`ContinuousOn x (Set.Icc 0 T)`) and almost-everywhere differentiability with respect to Lebesgue measure (`∀ᵐ t ∂volume, t ∈ Set.Icc 0 T → HasDerivAt x (dx t) t ∧ ...`), matching the a.a. $t \in [0, T]$ differential inclusion in Eq. (1c) and admitting piecewise-smooth switching trajectories such as the Section IV.A oscillator (while relaxing full absolute continuity on $[0, T]$ to continuity plus a.e. classical derivative).
- **`IsFESDStep` (Section III.B–D, Remark 3 and Eqs. 20–21)**: Includes step-size non-negativity `∀ n, 0 ≤ h n` (allowing zero-length finite elements so zero-horizon feasibility holds directly) together with the Remark 3 pre-computed initial boundary multipliers `lamP0 ⟨0, h0⟩ = initLambdaPos (c s₀)` and `lamN0 ⟨0, h0⟩ = initLambdaNeg (c s₀)` whenever $N_{\mathrm{FE}} > 0$.

## Source & Attribution

- **Title**: *Finite Elements with Switch Detection for Direct Optimal Control of Nonsmooth Systems with Set-Valued Step Functions*
- **Author(s)**: Armin Nurkanović, Jonathan Frey, Anton Pozharskiy, Moritz Diehl
- **Copyright**: Copyright © 2023 Armin Nurkanović, Jonathan Frey, Anton Pozharskiy, Moritz Diehl (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.18066 (`arXiv:2303.18066v2`, source file `cdc2023_fesd_step.tex`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization establishes all analytical definitions, reformulations, lemmas, propositions, and benchmark models in Sections I–IV of `arXiv:2303.18066v2` in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Set-valued step functions and Aizerman–Pyatnitskii optimal control (`FilippovStepDCS.lean`)**: Scalar and vector set-valued step functions $\gamma(y_i)$ and $\Gamma(y)$, convexity and nonemptiness, continuous-time OCP feasibility `IsStepOCPFeasible`, equivalence with the parametric box linear program $\min_{0 \le \alpha \le 1} -c(x)^\top \alpha$ (`IsParametricLPMin`) and its KKT conditions (`IsStepKKT`), closed-form multiplier uniqueness $\lambda^{\mathrm{p}} = \max(c(x), 0)$ and $\lambda^{\mathrm{n}} = -\min(c(x), 0)$, and multiplier continuity along continuous trajectories.
- **Sign-matrix piecewise-smooth systems and Filippov convexification (`FilippovStepDCS.lean`)**: Valid sign matrices $S \in \{-1, 0, 1\}^{n_f \times n_c}$, polyhedral regions $R_i$, multi-affine convex multipliers $\theta_i = \prod_{j \in \mathcal{C}_i} ((1 - S_{i,j})/2 + S_{i,j}\alpha_j)$, Dieci and Lopez's sign-product identity $\sum_{i=1}^{2^m} p_i = 2^m$ (Lemma 1), partition of unity for complete binary sign-tree partitions (Proposition 2), Example 1 full-space Filippov equality $F_{\mathrm{F}}(x, u) = F_{\mathrm{S}}(x, u)$, codimension-1 Filippov equivalence, algebraic Dynamic Complementarity System (DCS) and Fischer–Burmeister nonsmooth DAE equivalences (`IsStepDCSAlg`, `IsStepDAEAlg`), and the elementary Boolean set-operation formulas of Table I.
- **Finite Elements with Switch Detection (FESD) and direct OCP MPCC (`FESDDiscretization.lean`)**: Differential-representation Runge–Kutta discretization of the DCS (`IsSingleElementRKDCS`, `IsStdRKDCS`), equivalence with `ButcherTableau.IsStageSolution` and last-stage collapse under stiff accuracy (`ButcherTableau.IsStifflyAccurate`), inter-element discrete multiplier continuity (`HasDiscreteMultiplierContinuity`), Remark 3 pre-computed initial multipliers $\lambda^{\mathrm{p}}_{0,0}, \lambda^{\mathrm{n}}_{0,0}$, cross complementarity (`SatisfiesCrossComplementarity`), all four implications of Lemma 4, exact switch detection ($c_j(x_{n+1}) = 0$ at active-set changes for right-endpoint collocation methods), the bilinear step-equilibration switch indicator $\eta_n$ with piecewise-uniform grid recovery (`step_equilibration_uniform_grid`), compact FESD equations (`IsFESDStep`), and the discrete-time MPCC (`IsFESDOCPFeasible`, `fesdOCPObjective`, `IsFESDOCPOptimal`).
- **Numerical benchmark models (`NumericalBenchmarks.lean`)**:
  - *Section IV.A (Switched spiral oscillator)*: Exact continuous piecewise-smooth trajectory on $[0, \pi/2]$ crossing the unit circle transversally at $t_{\mathrm{s}} = 1$, vector-field jump $(0, 4\pi)$, proof that irrationality of $\pi$ prevents any uniform grid on $[0, \pi/2]$ from hitting $t_{\mathrm{s}} = 1$, and $O(h^4)$ local ($O(h^3)$ global, $p = 2n_{\mathrm{s}} - 1$) truncation error for 2-stage Radau IIA (`ButcherTableau.radauIIA2`) on switch-aligned subintervals.
  - *Section IV.B (Planar hopper with state jumps and friction)*: Diagonal inertia matrix $M$, gap function $f_c(q)$, contact normal and tangent Jacobians $J_{\mathrm{n}}(q), J_{\mathrm{t}}(q)$, 9-state time-freezing vector $x = (q, v, t)$, 4-row complete binary sign-tree partition decomposing $R_1 \cup R_2 \cup R_3$, normal contact force multiplier identity $\theta_2 + \theta_3 = (1 - \alpha_0)(1 - \alpha_1)$, free-flight and impact dynamics with clock rate $1 - (1 - \alpha_0)(1 - \alpha_1)$, and the no-slip complementarity path constraint.

Empirical `NOSNOC`/`IPOPT` solver timings plotted in Figures 1–4 of the preprint are computational solver experiments rather than analytical theorems and are not formalized.

## Module Architecture

- **`Papers/arxiv_2303_18066.lean`**: Top-level entry point re-exporting all modules under `Papers.arxiv_2303_18066`.
- **`Papers/arxiv_2303_18066/FilippovStepDCS.lean`**: Sections I–II (Eqs. 1–13, Example 1, Lemma 1, Proposition 2, Table I).
- **`Papers/arxiv_2303_18066/FESDDiscretization.lean`**: Section III (Eqs. 14–22, Remark 3, Lemma 4, exact switch detection, step equilibration, FESD OCP MPCC).
- **`Papers/arxiv_2303_18066/NumericalBenchmarks.lean`**: Section IV (Eqs. 23–24, switched oscillator exact solution and Radau IIA order recovery, time-freezing planar hopper).
- **`Papers/arxiv_2303_18066/Errata.lean`**: Compiling counterexamples and adjusted formulations for three statements in `arXiv:2303.18066v2`.
- **`PaperLib/NumericalAnalysis/TimeIntegration/RadauCollocation.lean`**: Shared numerical-analysis definitions and theorems for right-endpoint collocation stiff accuracy and 1-, 2-, and 3-stage Radau IIA Butcher tableaus (`ButcherTableau.radauIIA1`, `ButcherTableau.radauIIA2`, `ButcherTableau.radauIIA3`, and $O(h^4)$ single-step superconvergence).

## Section-to-Module Mapping

| Source Location (`cdc2023_fesd_step.tex`, `arXiv:2303.18066v2`) | Formalized Module | Key Declarations (`Papers.arxiv_2303_18066.*`) |
|:--- |:--- |:--- |
| Section I, Eqs. (1)–(2) | `FilippovStepDCS.lean` | `stepFun`, `vecStepFun`, `convex_stepFun`, `IsStepOCPFeasible` |
| Section II.A, Eqs. (3)–(7), Example 1 | `FilippovStepDCS.lean` | `filippovSet`, `pssRegion`, `stepMultiplier`, `stepFilippovSet`, `example1SignMatrix`, `filippovSet_eq_stepFilippovSet_example1` |
| Section II.A, Lemma 1 & Proposition 2 | `FilippovStepDCS.lean`, `Errata.lean` | `sum_sign_products_eq_two_pow`, `sum_stepMultiplier_eq_one`, `stepFilippovSet_subset_filippovSet`, `filippovSet_eq_stepFilippovSet_of_atMostOneZero`, `prop3_codim2_counterexample`, `prop3_sharp_repair` |
| Section II.B, Eqs. (8)–(13) & Table I | `FilippovStepDCS.lean`, `Errata.lean` | `IsParametricLPMin`, `mem_vecStepFun_iff_isParametricLPMin`, `IsStepKKT`, `isStepKKT_multipliers_eq`, `continuousOn_stepKKT_multipliers`, `IsStepDCSAlg`, `IsStepDAEAlg`, `table1_inter`, `table1_compl`, `table1_union_general`, `table1_sdiff_general` |
| Section III.A, Eqs. (14)–(15) | `FESDDiscretization.lean` | `rkStageState`, `isStageSolution_rkStageState`, `IsSingleElementRKDCS`, `isSingleElementRKDCS_iff_dae`, `stdRKStateOut`, `IsStdRKDCS` |
| Section III.B, Eqs. (16)–(18), Remark 3 & Lemma 4 | `FESDDiscretization.lean` | `HasDiscreteMultiplierContinuity`, `initLambdaPos`, `initLambdaNeg`, `isStepKKT_initLambda_of_mem_vecStepFun`, `SatisfiesCrossComplementarity`, `crossComp_lambdaNeg_eq_zero_of_alpha_pos`, `crossComp_alpha_eq_zero_of_lambdaNeg_pos`, `crossComp_lambdaPos_eq_zero_of_alpha_lt_one`, `crossComp_alpha_eq_one_of_lambdaPos_pos`, `exact_switch_detection_of_active_set_change` |
| Section III.C–E, Eqs. (19)–(22) | `FESDDiscretization.lean` | `switchIndicator`, `switchIndicator_pos_of_no_switch`, `switchIndicator_eq_zero_of_switch`, `SatisfiesStepEquilibration`, `step_equilibration_uniform_grid`, `fesdStateOut`, `IsFESDStep`, `IsFESDOCPFeasible`, `fesdOCPObjective`, `IsFESDOCPOptimal` |
| Section IV.A, Eq. (23) | `NumericalBenchmarks.lean`, `Errata.lean` | `oscillatorExactSol`, `continuous_oscillatorExactSol`, `hasDerivAt_oscillatorSwitch_exactSol_one`, `oscillator_vectorField_jump_at_one`, `not_exists_uniform_grid_hit_one`, `oscillator_radauIIA2_local_order_four`, `section4a_printed_post_ne_ode`, `section4a_repaired_post_hasDerivAt` |
| Section IV.B, Eq. (24) | `NumericalBenchmarks.lean` | `hopperSignMatrix`, `isCompleteSignPartition_hopperSignMatrix`, `hopperR1_eq_union`, `hopper_normal_force_multiplier`, `hopperDynamics`, `hopper_convex_clock_rate`, `HopperNoSlipConstraint`, `hopperNoSlip_imp_tangential_zero_of_contact` |
