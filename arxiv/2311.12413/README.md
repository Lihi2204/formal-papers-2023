# On the calculation of upper variance under multiple probabilities

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled LaTeX source `variance.tex` (`arXiv:2311.12413v1`, Xinpeng Li, Miao Yu, Shiyi Zheng, *On the calculation of upper variance under multiple probabilities*, 2023) during formalization.

### 1. Clamped intersection bound in the proof of Lemma 3.2 (`variance.tex:335`)

- **Location**: `variance.tex`, lines 334–336 (proof of Lemma 3.2).
- **Compiled statement in paper**: With $\mu_1 < \mu_2$, $\kappa_i = E_{P_i}[X^2]$, and $h(x) = f_1(x) = x^2 - 2\mu_1 x + \kappa_1$, the paper states:
  > In fact, if $\frac{\kappa_2 - \kappa_1}{2(\mu_2 - \mu_1)} \notin [\mu_1, \mu_2]$, then we have
  > $$h(\mu_1) \vee h(\mu_2) \le \max\{\kappa_1 - \mu_1^2, \kappa_2 - \mu_2^2\}.$$
  > We take $\mu_1$ or $\mu_2$ instead of $\frac{\kappa_2 - \kappa_1}{2(\mu_2 - \mu_1)}$ in this case.
- **Why it does not hold as stated**: Under all standing assumptions of Lemma 3.2, take $\mu_1 = 0$, $\mu_2 = 1$, $\kappa_1 = 2$, and $\kappa_2 = 1$ (realized by the Gaussian probability measures $P_1 = \mathcal{N}(0, 2)$ and $P_2 = \mathcal{N}(1, 0)$ on $\mathbb{R}$). Then $\mu_1 < \mu_2$ and
  $$\frac{\kappa_2 - \kappa_1}{2(\mu_2 - \mu_1)} = -\frac{1}{2} \notin [0, 1],$$
  while $h(x) = x^2 + 2$ gives $h(\mu_1) = 2$ and $h(\mu_2) = 3$. Hence
  $$h(\mu_1) \vee h(\mu_2) = \max\{2, 3\} = 3 > 2 = \max\{\kappa_1 - \mu_1^2, \kappa_2 - \mu_2^2\}.$$
- **Formalization**: Since $\mu_1 < \mu_2$, one always has $h(\mu_2) = (\kappa_1 - \mu_1^2) + (\mu_2 - \mu_1)^2 > \kappa_1 - \mu_1^2 = h(\mu_1)$. Rather than bounding $h(\mu_1) \vee h(\mu_2)$ (or trivially taking $\min\{h(\mu_1), h(\mu_2)\} = h(\mu_1)$), the true inequality holds specifically at the clamped parameter $\mu_{12} = (\mu_1 \vee \frac{\kappa_2 - \kappa_1}{2(\mu_2 - \mu_1)}) \wedge \mu_2$:
  $$h(\mu_{12}) \le \max\{\kappa_1 - \mu_1^2, \kappa_2 - \mu_2^2\}.$$
  Specifically, when $\frac{\kappa_2 - \kappa_1}{2(\mu_2 - \mu_1)} < \mu_1$, the clamped parameter is $\mu_{12} = \mu_1$ and $h(\mu_{12}) = h(\mu_1) = \kappa_1 - \mu_1^2$; when $\frac{\kappa_2 - \kappa_1}{2(\mu_2 - \mu_1)} > \mu_2$, the clamped parameter is $\mu_{12} = \mu_2$ and $h(\mu_{12}) = h(\mu_2) = \mu_2^2 - 2\mu_1\mu_2 + \kappa_1 < \kappa_2 - \mu_2^2$ (even though $h(\mu_2) > h(\mu_1)$). Thus in both subcases $h(\mu_{12}) \le \max\{\kappa_1 - \mu_1^2, \kappa_2 - \mu_2^2\}$, and the conclusion $\overline{V}(X) = \max\{\kappa_1 - \mu_1^2, \kappa_2 - \mu_2^2, h(\mu_{12})\}$ of Lemma 3.2 holds as stated.
- **Formal Lean 4 verification** (in [`Papers/arxiv_2311_12413/Algorithm.lean`](Papers/arxiv_2311_12413/Algorithm.lean)):
  - Counterexample: `Papers.arxiv_2311_12413.errata_line335_counterexample`
  - Clamped-midpoint bound: `Papers.arxiv_2311_12413.clamped_parabola_min_le_max_variance`

## Source & Attribution

- **Title**: *On the calculation of upper variance under multiple probabilities*
- **Author(s)**: Xinpeng Li, Miao Yu, Shiyi Zheng
- **Copyright**: Copyright © 2023 Xinpeng Li, Miao Yu, Shiyi Zheng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.12413 (`arXiv:2311.12413v1`); arXiv math.PR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope & Architecture

This directory contains a complete, `sorry`-free Lean 4 formalization of every mathematical definition, construction, lemma, proposition, theorem, corollary, example, and remark in `variance.tex` (`arXiv:2311.12413v1`, Sections 1–4), verified unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

- **Formalized mathematical content**: All definitions and results from Sections 2–4 of `variance.tex` are formalized on canonical Mathlib probability/measure-theory carriers (`MeasureTheory.Measure`, `MeasureTheory.IsProbabilityMeasure`, `MeasureTheory.MemLp`, `ProbabilityTheory.variance`, `ProbabilityTheory.gaussianReal`) and the TauCeti standard simplex (`Convexity.StdSimplex ℝ (Fin K)`), with all declarations scoped inside `namespace Papers.arxiv_2311_12413`.
- **Non-theorem content**: The empirical financial return sample-mean and sample-variance estimation formulas in Section 3 (`variance.tex:401-406`) are an illustrative data-estimation recipe rather than a mathematical claim, and are outside the formal theorem inventory.

## Module Map

- [`Papers/arxiv_2311_12413/Defs.lean`](Papers/arxiv_2311_12413/Defs.lean): Foundational definitions and properties from Section 2 (`variance.tex:156-198`):
  - Uniform square-integrability (`HasFiniteUpperSecondMoment`), sublinear upper expectation (`upperExpectation`), and conjugate lower expectation (`lowerExpectation`) with monotonicity, constant preservation, sub-additivity, and positive homogeneity.
  - Finite convex hull of probability measures (`measureConvexHull`), simplex mixtures (`simplexMixture`), and preservation of upper expectation under `co(𝒫)`.
  - Mean-uncertainty interval (`upperMean`, `lowerMean`, `meanInterval`), upper and lower variances (`upperVariance`, `lowerVariance`), unconstrained infimum characterizations (`upperVariance_eq_sInf_univ`, `lowerVariance_eq_sInf_univ`), strict convexity (`strictConvexOn_upperExpectation_sub_sq`), and existence and uniqueness of the optimal mean parameter `μ* ∈ M_X` (`existsUnique_upperVariance_minimizer`).
- [`Papers/arxiv_2311_12413/Envelope.lean`](Papers/arxiv_2311_12413/Envelope.lean): Main representation results from Section 2 (`variance.tex:202-240`):
  - Theorem 2.3 (i)–(ii) (Variance Envelope Theorem): `upperVariance_eq_sSup_measureConvexHull`, `lowerVariance_eq_sInf_measureConvexHull`, and `lowerVariance_eq_sInf`.
  - Example 2.5: two-Gaussian witness `bullGaussian` (`N(0.1, 0.4)`), `bearGaussian` (`N(-0.1, 0.4)`), and `midpointGaussianMixture`, proving `V̄(X) = 0.41 > 0.4` and `V̲(X) = 0.4` (`gaussianExample_upper_and_lower_variance`).
- [`Papers/arxiv_2311_12413/Algorithm.lean`](Papers/arxiv_2311_12413/Algorithm.lean): Closed-form calculation and algorithm from Section 3 (`variance.tex:263-398`):
  - Parabola envelope geometry (`parabolaObj`, `pairMidpoint`), Lemma 3.1 (`optimal_minimizer_vertex_or_intersection`), Lemma 3.2 (`upperVariance_fin2`), Theorem 3.3 (`upperVariance_eq_closedForm`), Corollary 3.4 (`upperVariance_eq_sup'_pairUpperVariance`), and the sorting-based upper and lower variance algorithms (`upperVariance_eq_sortedClosedForm`, `lowerVariance_eq_closedForm`).
  - Clamped-midpoint bound (`clamped_parabola_min_le_max_variance`) and Gaussian counterexample (`errata_line335_counterexample`) for the clamped intersection inequality in `variance.tex:335`.
- [`Papers/arxiv_2311_12413/QuadraticProgramming.lean`](Papers/arxiv_2311_12413/QuadraticProgramming.lean): Exact convex quadratic programming solver from Section 4 (`variance.tex:417-483`):
  - Proposition 4.1 (`upperVariance_eq_sSup_qpObjective`), Theorem 4.2 (`qpObjective_sSup_eq_closedForm`, `exists_qpObjective_maximizer`, `qpObjective_exact_solution`), and Remark 4.3 (`exists_gaussian_realization_of_pos_variance`).
