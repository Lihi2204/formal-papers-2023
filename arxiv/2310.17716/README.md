# Formalization of *Unifying (Quantum) Statistical and Parametrized (Quantum) Algorithms*

## Source & Attribution

- **Title**: *Unifying (Quantum) Statistical and Parametrized (Quantum) Algorithms*
- **Author(s)**: Alexander Nietner
- **Copyright**: Copyright © 2023 Alexander Nietner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.17716 (`arXiv:2310.17716`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 (`v4.36.0`) package formalizes the compiled mathematical content of Alexander Nietner's
preprint *Unifying (Quantum) Statistical and Parametrized (Quantum) Algorithms*
(`arXiv:2310.17716`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s and zero megatheorem axioms.

In the staged LaTeX source (`main.tex`, 1,019 lines), Sections 1–7
(lines 646–795) contain section and subsection headings without body text, whereas the Appendix
(Appendices A, B, and C, lines 805–1008) contains the full compiled definitions, examples, lemmas,
corollaries, and proofs. This formalization covers 100% of the compiled mathematical statements
present in `main.tex` (Appendices A, B, and C), together with
formal counterexamples and sharp repairs for five statement discrepancies noted below.

## Module Layout & Source Correspondence

Entrypoint umbrella: `Papers/arxiv_2310_17716.lean` (`Papers.arxiv_2310_17716`). All
declarations reside in `namespace Papers.arxiv_2310_17716`.

| Source item (`main.tex`) | Lean module | Main Lean declaration(s) |
| :--- | :--- | :--- |
| Def. A.1 (`def:boostablelearning`, L820–839): Boostable & Exact Learning | `BoostableLearning.lean` | `paramSet`, `boostedParam`, `IsBoostableWith`, `IsBoostable`, `IsExactLearningProblem`, `isExactLearningProblem_iff_eq_of_nonempty_inter`, `isBoostable_singleton_iff_isExact` |
| Ex. A.1 (L845–849): Decision, Metric-Ball & PAC Boostability | `BoostableLearning.lean` | `decisionProblem`, `isExactLearningProblem_decisionProblem`, `metricOpenBallProblem`, `metricClosedBallProblem`, `not_isBoostable_metricOpenBall_Icc_one_real`, `not_isBoostable_metricOpenBall_Icc_one_unitDiam`, `isBoostableWith_three_metricOpenBall_top`, `isBoostableWith_three_metricClosedBall`, `isBoostableWith_three_metricOpenBall_of_lt`, `pacLearning_error_map_graph_eq`, `isBoostableWith_three_pacLearningOpen_top`, `isBoostableWith_three_pacLearningClosed_one`, `isBoostableWith_three_sqDisagreementClosed_one` |
| Setup & Def. B.1 (`def:alpharegularizer`, L857–869): Dual Norm & `α`-Regularizer | `MirrorDescent.lean` | `dualNorm`, `dualNorm_norm_eq_norm`, `abs_inner_le_dualNorm_mul`, `StrongConvexOnWith`, `IsAlphaRegularizerWith`, `strongConvexOnWith_norm_iff`, `IsAlphaRegularizerWith.strictConvexOn` |
| Def. B.2 (`def:bregmandivergence`, L871–877) & Strong-Convexity Characterization (L886–889) | `MirrorDescent.lean` | `bregmanDivergence_literal_neg_counterexample`, `bregmanDivergence`, `bregmanDivergence_three_point`, `bregmanDivergence_pythagorean_of_inner_nonneg`, `strongConvexOnWith_iff_bregmanDivergence_ge`, `bregmanDivergence_nonneg_of_convexOn`, `bregmanDivergence_eq_zero_iff_of_strictConvexOn` |
| Eqs. (B.3)–(B.5) & Pinsker Inequalities (L879–890): Euclidean, Shannon–KL, von Neumann–Quantum Relative Entropy | `MirrorDescent.lean` | `euclideanReg`, `bregmanDivergence_euclideanReg`, `isAlphaRegularizerWith_euclideanReg`, `negShannonReg`, `klBregmanDiv`, `bregmanDivergence_negShannonReg_eq_klBregmanDiv`, `klBregmanDiv_ge_half_l1_sq`, `isAlphaRegularizerWith_negShannonReg_posSimplex`, `strictConvexOn_negShannonReg_posOrthant`, `negVonNeumannReg`, `quantumBregmanDiv`, `quantumBregmanDiv_literal_plus_neg_counterexample`, `quantumBregmanDiv_nonneg_of_posDef`, `quantumPinsker_inv_log_two_counterexample`, `quantumPinsker_natLog`, `quantumPinsker_base2` |
| Defs. B.3–B.5 (`def:mirrormap`, `def:constraintset`, `def:bregmanprojection`, L892–922) | `MirrorDescent.lean` | `IsMirrorMap`, `IsConstraintSet`, `IsBregmanProjection`, `isMirrorMap_euclideanReg`, `isMirrorMap_negShannonReg`, `isBregmanProjection_unique`, `isBregmanProjection_first_order`, `isBregmanProjection_pythagorean`, `existsUnique_isBregmanProjection_of_isCompact`, `existsUnique_isBregmanProjection` |
| Def. C.1 & Hilbert Reduction (L933–956): Metric Variance & Metric Mean | `MetricVariance.lean` | `metricEVariance`, `metricVariance`, `rvMetricEVariance`, `rvMetricVariance`, `IsMetricMean`, `isMetricMean_iff_unique_frechetPower_minimizer`, `metricVariance_hilbert_eq_sub`, `metricVariance_hilbert_eq_integral_norm_sub_sq`, `metricVariance_real_eq_variance`, `rvMetricVariance_real_eq_variance`, `isMetricMean_hilbert_integral`, `frechetPower_two_hilbert_integral_eq_metricEVariance` |
| Lem. C.1 (`lem:metric-chebyshev`, L961–976): Chebyshev's Inequality for Metric Variance | `MetricVariance.lean` | `metric_chebyshev_ennreal_sharp`, `metric_chebyshev_ennreal`, `metric_chebyshev_real_sharp`, `metric_chebyshev_real` |
| Cor. C.2 (`cor:variance-bound-qnt-metric`, L981–1005): Variance Bound for `q_nt` | `MetricVariance.lean` | `evalFrac`, `qnt`, `qnt_ge_half_tau_sq_mul_inv_metricEVariance`, `qnt_ge_quarter_tau_sq_mul_inv_metricEVariance`, `pointwise_mean_symmetry_false_for_all_real_measures`, `pointwise_mean_symmetry_false_bernoulli`, `qnt_ge_tau_sq_mul_inv_metricEVariance_of_integrated`, `qnt_ge_tau_sq_mul_inv_metricEVariance_hilbert`, `qnt_ge_tau_sq_mul_inv_metricEVariance_of_pointwise` |

Non-vacuity witnesses on concrete non-degenerate instances are proved in
`Papers.arxiv_2310_17716.boostableLearning_nonvacuity`,
`Papers.arxiv_2310_17716.mirrorDescent_nonvacuity`, and
`Papers.arxiv_2310_17716.metricVariance_nonvacuity`.

## Upstream Libraries Reused

- **`Mathlib`**: `StrongConvexOn`, `StrictConvexOn`, `HasGradientAt` / `gradient`,
  `ProbabilityTheory.variance`, Markov's inequality (`mul_meas_ge_le_lintegral₀`,
  `mul_meas_ge_le_integral_of_nonneg`), `EuclideanSpace`, continuous functional calculus (`cfc`).
- **`TauCeti`**: `TauCeti.frechetPower`, `TauCeti.frechetBarycenters`,
  `TauCeti.IsFrechetBarycenter`, `Matrix.vonNeumannEntropy`, `Matrix.relativeEntropy`,
  `Matrix.PosSemidef.re_trace_sub_trace_le_relativeEntropy`, `TauCeti.hasGradientAt_mul_norm_sq_add`,
  `TauCeti.hasGradientAt_inner_const_left`.
- **`Cslib`**: `Cslib.MachineLearning.PACLearning.ConceptClass`,
  `Cslib.MachineLearning.PACLearning.error`, `Cslib.Probability.PMF.instMetricSpace`.
- **`CslibFrontier`**: `Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv` (with
  `bregmanDiv_three_point`, `bregman_pythagorean`, `bregmanDiv_sq_norm_half`),
  `Cslib.MachineLearning.StatisticalQuery.disagreement`,
  `Cslib.Probability.PMF.two_mul_dist_sq_le_sum_mul_log_div` (classical Pinsker),
  `Cslib.Quantum.IsDensityMatrix`, `Cslib.Quantum.relativeEntropyReal`,
  `Cslib.Quantum.traceNorm_sub_sq_div_two_le_relativeEntropy` (quantum Pinsker),
  `Matrix.traceNorm`, `strongConvexOn_mul_norm_sq`.

## Formalization Notes

During formalization of the compiled source (`main.tex`,
`arXiv:2310.17716`), five statement discrepancies were identified and verified with compiling
counterexample theorems and sharp repairs under standard Lean axioms:

1. **Open metric balls on a bounded parameter interval (Example A.1, `main.tex:847`)**:
   Stated over $\epsilon \in (0, 1)$ with strict open balls
   $\mathcal{Z}^\epsilon(s) = \{t \in \mathcal{T} \mid m(t, f(s)) < \epsilon\}$, Definition A.1's
   cap $c\bar\epsilon = \min(c\epsilon, 1) \le 1$ fails both for general unbounded metrics on
   $\mathbb{R}$ (`Papers.arxiv_2310_17716.not_isBoostable_metricOpenBall_Icc_one_real`) and even
   for diameter-$1$ metric spaces such as $[0, 1]$ at endpoints of distance $1$
   (`Papers.arxiv_2310_17716.not_isBoostable_metricOpenBall_Icc_one_unitDiam`). The triangle
   inequality yields boostability with $c = 3$ whenever either the parameter interval is unbounded
   $[\epsilon_0, \infty)$ (`Papers.arxiv_2310_17716.isBoostableWith_three_metricOpenBall_top`),
   closed balls $\{t \mid m(t, f(s)) \le \epsilon\}$ are used on a metric space of diameter
   $\le \epsilon_1$ (`Papers.arxiv_2310_17716.isBoostableWith_three_metricClosedBall`), or the
   metric satisfies $m(t_1, t_2) < \epsilon_1$ everywhere
   (`Papers.arxiv_2310_17716.isBoostableWith_three_metricOpenBall_of_lt`). Both open-ball
   unbounded and closed-ball $[0, 1]$ forms are proved for PAC learning.

2. **Gradient evaluation point in Bregman divergence (Definition B.2, `def:bregmandivergence`,
   `main.tex:874`)**:
   The display formula $R(x) - R(y) - \langle \nabla R(x), x - y \rangle$ evaluates $\nabla R$ at
   $x$ rather than $y$. For $R_2(z) = z^2 / 2$ at $x = 1, y = 0$, this literal expression equals
   $-1/2 < 0$ (`Papers.arxiv_2310_17716.bregmanDivergence_literal_neg_counterexample`),
   contradicting the stated codomain $\mathbb{R}_{\ge 0}$, Eqs. (B.3)–(B.5), and the lower bound
   $D_f(x, y) \ge \frac{\alpha}{2} \|x - y\|^2$. Replacing $\nabla R(x)$ by $\nabla R(y)$ yields
   the standard Bregman divergence (`Papers.arxiv_2310_17716.bregmanDivergence`, directly
   instantiating `Cslib.MachineLearning.OnlineLearning.OCO.bregmanDiv`), under which all subsequent
   formulas and properties hold.

3. **Sign of the trace term in quantum Bregman divergence (Eq. (B.5), `main.tex:883`)**:
   The display writes $D_N(X, Y) = \operatorname{tr}[X \ln X - X \ln Y] + \operatorname{tr}[X - Y]$
   with a plus sign. While $\operatorname{tr}[X - Y] = 0$ on unit-trace density matrices, off the
   unit-trace slice the plus sign produces strictly negative values for positive definite matrices
   such as $X = \tfrac{1}{2} I_1$, $Y = I_1$
   (`Papers.arxiv_2310_17716.quantumBregmanDiv_literal_plus_neg_counterexample`). The Bregman
   divergence generated by $R_N(X) = \operatorname{tr}[X \ln X]$ carries $-\operatorname{tr}[X - Y]$
   (`Papers.arxiv_2310_17716.quantumBregmanDiv`), matching the classical $-x_i + y_i$ term in
   Eq. (B.3) and satisfying nonnegativity on all positive definite matrices
   (`Papers.arxiv_2310_17716.quantumBregmanDiv_nonneg_of_posDef`).

4. **Logarithm base in the quantum Pinsker constant (`main.tex:890`)**:
   With $D_N$ defined using the natural logarithm $\ln$ in Eq. (B.5), the stated constant
   $\zeta_N = \frac{1}{\ln 2}$ in $D_N(\rho, \sigma) \ge \frac{\zeta_N}{2} \|\rho - \sigma\|_{\mathrm{tr}}^2$
   is violated on the $2 \times 2$ diagonal density matrices $\rho = \operatorname{diag}(3/5, 2/5)$
   and $\sigma = \operatorname{diag}(1/2, 1/2)$
   (`Papers.arxiv_2310_17716.quantumPinsker_inv_log_two_counterexample`). The sharp constant is
   $\zeta_N = 1$ for natural-logarithm relative entropy
   (`Papers.arxiv_2310_17716.quantumPinsker_natLog`), whereas $\zeta_N = \frac{1}{\ln 2}$ holds
   for base-$2$ quantum relative entropy $D_N(\rho, \sigma) / \ln 2$
   (`Papers.arxiv_2310_17716.quantumPinsker_base2`).

5. **Pointwise vs. integrated mean-deviation hypothesis (Corollary C.2,
   `cor:variance-bound-qnt-metric`, `main.tex:986, 992`)**:
   The statement requires $\mathrm{d}(v, \overline{X})^2 \le \frac{1}{2} \mathbf{E}_X[\mathrm{d}(v, X)^2]$
   for all $v \in M$, and the remark on line 992 states that this holds in any convex metric space.
   In fact, on $\mathbb{R}$ it fails for every probability distribution with finite second moment
   and every $m \in \mathbb{R}$ as $|v| \to \infty$
   (`Papers.arxiv_2310_17716.pointwise_mean_symmetry_false_for_all_real_measures`; concrete
   $\mathrm{Bernoulli}(1/2)$ witness at $v = 2$ in
   `Papers.arxiv_2310_17716.pointwise_mean_symmetry_false_bernoulli`). The proof on line 1002
   uses only the integrated inequality
   $\mathbf{E}_X[\mathrm{d}(X, \overline{X})^2] \le \frac{1}{2} \mathbf{E}_{X, Y}[\mathrm{d}(X, Y)^2] = \mathbf{Var}[X]$,
   which holds with equality in every real or complex Hilbert space. We formalize Corollary C.2
   Part 2 under this integrated hypothesis
   (`Papers.arxiv_2310_17716.qnt_ge_tau_sq_mul_inv_metricEVariance_of_integrated`), derive its
   unconditional Hilbert-space specialization
   (`Papers.arxiv_2310_17716.qnt_ge_tau_sq_mul_inv_metricEVariance_hilbert`), and also prove that
   the literal pointwise hypothesis implies the integrated one
   (`Papers.arxiv_2310_17716.qnt_ge_tau_sq_mul_inv_metricEVariance_of_pointwise`, inhabited on a
   4-point star metric space in `Papers.arxiv_2310_17716.metricVariance_nonvacuity`).

6. **Sharper factor of $2$ in Lemma C.1 and Corollary C.2 Part 1 (`main.tex:961–985`)**:
   In the proof of Lemma C.1 (`main.tex:972–974`), $(2\tau)^2 = 4\tau^2$ together with
   $\mathbf{E}[\mathrm{d}^2] = 2\mathbf{Var}[X]$ yields the sharper bound
   $\mathbf{Var}[X] / (2\tau^2)$ (`Papers.arxiv_2310_17716.metric_chebyshev_ennreal_sharp`,
   `Papers.arxiv_2310_17716.metric_chebyshev_real_sharp`), which implies the stated
   $\mathbf{Var}[X] / \tau^2$ bound (`metric_chebyshev_ennreal`, `metric_chebyshev_real`).
   Similarly, Corollary C.2 Part 1 holds with constant $\tau^2 / 2$
   (`qnt_ge_half_tau_sq_mul_inv_metricEVariance`), implying the stated $\tau^2 / 4$ bound
   (`qnt_ge_quarter_tau_sq_mul_inv_metricEVariance`).
