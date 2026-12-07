# On the Required Radio Resources for Ultra-Reliable Communication in Highly Interfered Scenarios

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gilberto Berardinelli and Ramoni Adeogun, *On the required radio resources
for ultra-reliable communication in highly interfered scenarios* (`arXiv:2306.06393v1`).

## Formalization Notes

The following minor repairable discrepancies in the compiled source of `arXiv:2306.06393v1`
(`main.tex`) were identified during formalization, formally
disproved under the standing hypotheses using standard Lean axioms, and repaired so that all
downstream theorems hold rigorously.

### 1. Non-convexity of $f(n)$ in the proof of Theorem III.1 (`main.tex:142`)

- **Compiled claim**: The proof of Theorem III.1 states that the continuous resource function
  $f(n) = n / \bigl(1 - (1 - (P_f^{(\mathrm{T})})^{1/n})^{1/d}\bigr)$ is convex on $[1, \infty)$
  and therefore attains its minimum at the zero of its derivative.
- **Lean 4 counterexample and formalization**: For $d > 1$, $f(n)$ is not convex on $[1, \infty)$. At the concrete standing
  parameters $P_f^{(\mathrm{T})} = 1/2$ and $d = 2$ (witnessed by
  `Papers.arxiv_2306_06393.nonconvex_witness_mem_standing_hypotheses`), Jensen's inequality fails
  at $4, 100 \in [1, \infty)$ with midpoint $52$, proved in
  `Papers.arxiv_2306_06393.not_convexOn_continuousRequiredRU0`.
- **Formalization**: Although not convex, $f(n)$ is strictly unimodal on $(0, \infty)$ for every
  $P_f^{(\mathrm{T})} \in (0, 1)$ and $d \ge 1$: it has a unique critical point
  `exactOptimalRepetitions0 pf d`, is strictly decreasing on $(0, n^*]$
  (`strictAntiOn_continuousRequiredRU0_left`), and is strictly increasing on $[n^*, \infty)$
  (`strictMonoOn_continuousRequiredRU0_right`), hence attains its unique global minimum at the
  unique zero of its derivative (`isMinOn_continuousRequiredRU0_exactOptimalRepetitions0`). As
  $d \to \infty$, both the minimizer and the minimum converge to the paper's asymptotic formulas
  (`tendsto_exactOptimalRepetitions0`, `tendsto_exactMinRU0_div_continuousMinRU0`).

### 2. Sign discrepancy in the Lambert $W$ branch argument (`main.tex:271`)

- **Compiled claim**: In the proof of Theorem IV.1, immediately after deriving
  $b = n d a / W(-a / e)$ in Equation (17) with $a = 1 - (P_f^{(\mathrm{T})})^{1/n} \in (0, 1)$,
  the text states that for $-1/e \le x < 0$, $W(x)$ is two-valued as $W_0(a/e)$ and $W_{-1}(a/e)$
  (and also refers to Equation (14) `eq:secondproof3` rather than Equation (16) `eq:secondproof4`).
- **Lean 4 counterexample and formalization**: Because $a > 0$, the argument $a/e$ is strictly positive and does not lie in
  $[-1/e, 0)$; over $\mathbb{R}$, $w e^w = a/e$ has only the single solution $w = W_0(a/e)$, proved
  in `Papers.arxiv_2306_06393.lambertW_pos_arg_not_two_valued` (non-vacuity witness
  `Papers.arxiv_2306_06393.lambertW_pos_arg_witness`).
- **Formalization**: The intended two-valued argument is $-a/e = ((P_f^{(\mathrm{T})})^{1/n} - 1)/e \in
  (-1/e, 0)$, where the principal branch $W_0(-a/e)$ gives a negative $-n d / (W + 1)$ while the
  negative branch $W_{-1}(-a/e)$ gives a strictly positive $N_{\mathrm{RU}}$
  (`Papers.arxiv_2306_06393.lambertW_neg_arg_branch_signs`), matching Equation (11).

### 3. Non-convexity of $g(z)$ in the proof of Theorem IV.2 (`main.tex:294`)

- **Compiled claim**: In the proof of Theorem IV.2, the text states that
  $g(z) = \ln(1 + e z)[W_{-1}(z) + 1]$ is a convex function on $(-1/e, 0)$ with a maximum at
  $z \approx -0.2798$.
- **Lean 4 counterexample and formalization**: A function with a strict interior maximum cannot be convex on $(-1/e, 0)$. Using
  the interior maximizer `optimalZ1` (witnessed by `Papers.arxiv_2306_06393.optimalZ1_mem_Ioo`),
  Jensen's inequality fails on `optimalZ1 ± 0.01`, proved in
  `Papers.arxiv_2306_06393.not_convexOn_lambertDenominatorG`.
- **Formalization**: $g(z)$ is strictly unimodal on $(-1/e, 0)$: it is strictly increasing on
  $(-1/e, z^*]$ (`strictMonoOn_lambertDenominatorG_left`) and strictly decreasing on $[z^*, 0)$
  (`strictAntiOn_lambertDenominatorG_right`), attaining a unique global maximum at `optimalZ1`
  (`isMaxOn_lambertDenominatorG_optimalZ1`, `deriv_lambertDenominatorG_optimalZ1`) with
  $|z^* - (-0.2798)| < 10^{-4}$ (`optimalZ1_approx`). Consequently, `continuousRequiredRU1 pf · d`
  attains its unique global minimum on $(0, \infty)$ at `optimalRepetitions1 pf`
  (`isMinOn_continuousRequiredRU1_optimalRepetitions1`).

### 4. Minus sign pulled outside the ceiling operator in Equations (8), (11), and (18) (`main.tex:177, 216, 278`)

- **Compiled claim**: Equations (8), (11), and (18) pull a minus sign outside the ceiling operator,
  writing $-\lceil -x \rceil$ for positive continuous resource expressions $x > 0$ (where the text
  preceding Equation (11) at `main.tex:271` states that the ceiling operator is applied to the
  positive resource expression).
- **Note**: For every real $x$, $-\lceil -x \rceil = \lfloor x \rfloor$
  (`Papers.arxiv_2306_06393.neg_ceil_neg_eq_floor`, `requiredRU1_eq_floor`), which is strictly
  less than $\lceil x \rceil$ whenever $x \notin \mathbb{Z}$
  (`Papers.arxiv_2306_06393.neg_ceil_neg_lt_ceil`). In particular, for non-integer
  `continuousRequiredRU1 pf n d`, the literal floor `requiredRU1 pf n d` strictly exceeds the
  target failure probability under the Poisson-limit model
  (`Papers.arxiv_2306_06393.poissonFailureProb1_requiredRU1_gt_of_not_int`), whereas the true
  ceiling `⌈continuousRequiredRU1 pf n d⌉` achieves `≤ pf`
  (`Papers.arxiv_2306_06393.poissonFailureProb1_ceil_continuousRequiredRU1_le`). Both the
  paper's literal $-\lceil -x \rceil$ formulas (evaluating to $2875$ and $1036$ at the Section V
  benchmark parameters $P_f^{(\mathrm{T})} = 10^{-6}, d = 100$) and the true ceiling guarantee are
  formalized.

## Source & Attribution

- **Title**: *On the required radio resources for ultra-reliable communication in highly interfered scenarios*
- **Author(s)**: Gilberto Berardinelli, Ramoni Adeogun
- **Copyright**: Copyright © 2023 Gilberto Berardinelli, Ramoni Adeogun (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.06393 (`arXiv:2306.06393v1`); DOI: https://doi.org/10.1109/LCOMM.2023.3265265; in IEEE Communications Letters, vol. 27, no. 6, pp. 1639-1643,   June 2023
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, theorems, derivations, and analytical benchmark checks from
`arXiv:2306.06393v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with no external axioms or unproved hypotheses. Binomial collision probabilities are
connected to Mathlib's canonical `ProbabilityTheory.binomial`, and the real Lambert $W$ branches
use the canonical `Real.lambertW` and `Real.lambertWNeg` definitions from
`PaperLib.Analysis.SpecialFunctions.{LambertW,LambertWBranches}`.

Four minor repairable formalization notes in the proof text and rounding formulas of `arXiv:2306.06393v1`
(claimed convexity of $f(n)$ at `main.tex:142`, sign discrepancy in the Lambert $W$ branch argument at
`main.tex:271`, claimed convexity of $g(z)$ at `main.tex:294`, and pulling a minus sign outside the
ceiling operator in Equations (8), (11), and (18) at `main.tex:177, 216, 278`) are formally
disproved under the standing hypotheses and repaired with exact unimodality, global optimality,
sign, and ceiling theorems; see `## Formalization Notes` for details. Empirical Monte Carlo simulations and
plots in Section V (Figures 3–4, including numerical root-finding curves for
$N_{\mathrm{c}}^{\max} = 2, 3$) are outside formal proof scope, while the analytical benchmark
values for $P_f^{(\mathrm{T})} = 10^{-6}$, $d = 100$ are formally certified.

## Section-to-Module Mapping

| Paper Section / Result (`arXiv:2306.06393v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section II: Resource grid $N_{\mathrm{RU}} = p q$, hopping constraint $1 \le n \le \min(p, q)$, and Figure 2 ($8 \times 5$ grid, $n = 3$) | `Papers/arxiv-2306.06393/CollisionFree.lean` | `resourceGridUnits`, `card_resourceGrid`, `resourceGrid_freq_split`, `resourceGrid_time_split`, `IsHoppingPattern`, `IsHoppingPattern.bounds`, `exists_isHoppingPattern_iff`, `fig2BluePattern`, `fig2YellowPattern`, `isHoppingPattern_fig2BluePattern`, `isHoppingPattern_fig2YellowPattern`, `disjoint_fig2BluePattern_fig2YellowPattern` |
| Section III, Equations (1)–(2): No-collision probability $P_0$ (bridged to `ProbabilityTheory.binomial`), failure probability $P_{f,0}$, and exact required resource units $N_{\mathrm{RU}}$ | `Papers/arxiv-2306.06393/CollisionFree.lean` | `singleNoCollisionProb`, `card_sdiff_hoppingPattern_div`, `noCollisionProb0`, `noCollisionProb0_eq_binomial_real_zero`, `failureProb0`, `failureProb0Real`, `continuousRequiredRU0`, `requiredRU0`, `failureProb0Real_eq_iff_eq_continuousRequiredRU0`, `failureProb0Real_le_iff_continuousRequiredRU0_le`, `failureProb0Real_requiredRU0_le` |
| Section III, Theorem III.1 & Equations (3)–(7): Quotient derivative, finite-$d$ strict unimodality & unique global minimizer, asymptotic convergence as $d \to \infty$, optimal repetition count $n^* = -\ln(P_f^{(\mathrm{T})})/\ln 2$, minimum resource units $N_{\mathrm{RU}}^{\min}$, and non-convexity disproof | `Papers/arxiv-2306.06393/CollisionFreeOpt.lean` | `stationaryNumerator0`, `hasDerivAt_continuousRequiredRU0`, `rescaledStationary0`, `asymptoticStationary0`, `tendsto_rescaledStationary0`, `asymptoticStationary0_eq_zero_iff_mem_Icc`, `optimalRepetitions0`, `continuousMinRU0`, `minRequiredRU0`, `exactOptimalRepetitions0`, `isMinOn_continuousRequiredRU0_exactOptimalRepetitions0`, `tendsto_exactOptimalRepetitions0`, `tendsto_exactMinRU0_div_continuousMinRU0`, `not_convexOn_continuousRequiredRU0` |
| Section III, Equation (8): Maclaurin expansion $-\lceil d \ln(P_f^{(\mathrm{T})}) / \ln^2(2) \rceil$, constant $1/\ln^2(2) \approx 2.0814$, and ceiling-vs-floor identity | `Papers/arxiv-2306.06393/CollisionFreeOpt.lean` | `maclaurinMinRU0Exact`, `maclaurinMinRU0Decimal`, `maclaurin_substitution_continuousMinRU0`, `tendsto_continuousMinRU0_div`, `inv_log_two_sq_bounds`, `neg_ceil_neg_eq_floor`, `neg_ceil_neg_lt_ceil` |
| Section IV, Equations (9)–(10): Binomial collision distribution $P(N_{\mathrm{c}} = c)$ and failure probability $P_{f, N_{\mathrm{c}}^{\max}}$ bridged to `ProbabilityTheory.binomial` | `Papers/arxiv-2306.06393/ResolvableCollision.lean` | `collisionCountPMF`, `sum_collisionCountPMF`, `collisionCountPMF_eq_binomial_real_singleton`, `failureProbNc`, `failureProbNc_eq_binomial_real_Iic`, `failureProbNc_zero`, `failureProbNc_antitone` |
| Subsection IV-A, Theorem IV.1 & Equations (11)–(17): Required resource units $N_{\mathrm{RU}}$ via canonical `Real.lambertWNeg`, finite-$d$ exact inversion & convergence as $d \to \infty$, ODE/branch-point derivation, and branch-sign disproof | `Papers/arxiv-2306.06393/ResolvableCollision.lean` | `failureProb1`, `failureProbNc_one`, `deriv_mul_noCollisionProb0Real_nru`, `continuousRequiredRU1`, `requiredRU1`, `requiredRU1_eq_floor`, `tendsto_failureProb1_poisson`, `poissonFailureProb1_eq_iff_continuousRequiredRU1`, `exactRequiredRU1`, `tendsto_exactRequiredRU1_div_continuousRequiredRU1`, `branchPointConstantB_spec`, `lambertLinearizedSolution_branchPoint`, `lambertW_pos_arg_not_two_valued`, `lambertW_neg_arg_branch_signs` |
| Subsection IV-A, Theorem IV.2 & Equations (18)–(20) and Section V: Exact unimodality & unique global maximizer `optimalZ1` of $g(z)$, non-convexity disproof, certified bounds at `optimalZ1` and $z_0 = -0.2798$, $\sim 2.77\times$ reduction factor, ceiling-vs-floor bounds, and $P_f^{(\mathrm{T})} = 10^{-6}, d = 100$ benchmark | `Papers/arxiv-2306.06393/ResolvableOpt.lean` | `lambertDenominatorG`, `continuousRequiredRU1Param`, `continuousRequiredRU1_eq_param`, `optimalZ1`, `isMaxOn_lambertDenominatorG_optimalZ1`, `not_convexOn_lambertDenominatorG`, `optimalRepetitions1`, `isMinOn_continuousRequiredRU1_optimalRepetitions1`, `optimalZ1_approx`, `singleCollision_coefficients_at_optimalZ1`, `singleCollision_coefficients_at_z0`, `singleCollision_reduction_factor_bounds`, `poissonFailureProb1_ceil_continuousRequiredRU1_le`, `poissonFailureProb1_requiredRU1_gt_of_not_int`, `section5_benchmark_validation` |
