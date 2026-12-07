# Epidemiological Strategy Comparison Framework (`arXiv:2312.01517`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical framework, age-structured SVEAIR analysis, cohort strategy
constructions, and analytical comparison theory from `arXiv:2312.01517`, proved under standard Lean
axioms.

## Formalization Notes

The following notes record three mathematical statement discrepancies identified in the compiled
source `IDM_BGT_Age_based_restrictions.tex` (`arXiv:2312.01517`) during formalization, together
with compiling Lean counterexamples and amended statements proved under standard Lean axioms
inside `namespace Papers.arxiv_2312_01517`.

### 1. Uniqueness Condition for Strategic Scales (Section 2.1, Proposition 3)

- **Source location**: `IDM_BGT_Age_based_restrictions.tex`, lines 427–435 (`\label{strpr3}` and
  `\eqref{uniqcond}`, `arXiv:2312.01517`).
- **Note**: Condition `\eqref{uniqcond}` requires only that the zero vector
  `(0, ..., 0) ∈ ℝ^{n₁ + n₂}` does not lie in the image `(\boldsymbol{\beta}_0(\mathcal{X}),
  \boldsymbol{\gamma}_0(\mathcal{X}))` (`NonZeroVectorEverywhere`). While this coincides with
  componentwise nonvanishing when `n₁ + n₂ = 1`, for any nonempty domain `\mathcal{X}` and total
  parameter dimension `n₁ + n₂ ≥ 2` a reference map can avoid the zero vector everywhere while
  having a zero in one coordinate (for instance `(1, 0, ..., 0)`). Because Hadamard multiplication
  acts componentwise, the corresponding coordinate of the strategic scale is unconstrained, so
  uniqueness fails.
- **Lean counterexamples** (`Papers/arxiv_2312_01517/Strategy.lean`):
  - `nonZeroVectorEverywhere_not_imp_componentwiseNonzero`
  - `exists_nonZeroVectorEverywhere_not_existsUnique_strategicScale`
- **Amended statements** (`Papers/arxiv_2312_01517/Strategy.lean`):
  - `existsUnique_strategicScale_of_nonZeroVector_dim_one` (the original condition holds when
    `n₁ + n₂ = 1`)
  - `existsUnique_strategicScale_of_componentwiseNonzero` (sufficiency of `ComponentwiseNonzero`)
  - `componentwiseNonzero_of_forall_existsUnique` (necessity of `ComponentwiseNonzero` whenever the
    reference map takes values in the target range `\mathcal{P}_{\mathrm{tr,r}}`)

### 2. Comparison Table Inequality Direction (Section 2.2.3, Step 3)

- **Source location**: `IDM_BGT_Age_based_restrictions.tex`, lines 560–566 (`\label{epcov}`,
  `arXiv:2312.01517`), compared against Section 3.4.2 and Table 4 (lines 1096–1164).
- **Note**: Step 3 of the comparison-table construction defines cell `\star_{ij} = \checkmark`
  when the `\mathcal{R}_0` of substrategy `S_{2_i}` is *greater than or equal to* grade `G_j` (with
  grades ordered `G_1 < \dots < G_k`). Epidemiologically, lower `\mathcal{R}_0` represents stronger
  containment, and in Section 3.4 (Table 4) a cell is marked `\checkmark` when `S_{2_i}` achieves
  `\mathcal{R}_0` at or below `G_j` (equivalently equal to `G_j`), yielding monotonically increasing
  social coverage `31.25% ≤ 68.75% ≤ 100%` across `G_1 < G_2 < G_3`. Under the literal `≥ G_j`
  criterion (`literalComparisonTable`), social coverage is instead antitone in `j`, and whenever
  every `S_{2_i}` admits interventions with `\mathcal{R}_0 ≥ G_k` (for example near the
  uncontrolled baseline as `(a, b) → (1⁻, 1⁻)`), every cell evaluates to `\checkmark` and all
  coverages collapse to `100%`, even for substrategies that cannot reduce `\mathcal{R}_0` to `G_1`.
- **Lean counterexamples** (`Papers/arxiv_2312_01517/Comparison.lean`,
  `Papers/arxiv_2312_01517/CohortComparison.lean`):
  - `literalComparisonTable_antitone_grade` and `socialCoverage_literalComparisonTable_antitone`
  - `literalComparisonTable_all_true_of_ge` and
    `exists_gradedStrategy_literalCoverage_one_achievesCoverage_zero`
  - `sarsCutoff_cohortR0_row10_gt` and `sars_erratum2_literal_vs_achieves` (on the age-structured
    SVEAIR model with Appendix B parameters and the five-cohort partition: row `10`, targeting the
    4th and 5th cohorts, cannot achieve any of `G_1, G_2, G_3` under `comparisonTable`, whereas
    `literalComparisonTable` assigns `100%` coverage to all rows, columns, and the full table)
- **Amended statements** (`Papers/arxiv_2312_01517/Comparison.lean`,
  `Papers/arxiv_2312_01517/CohortComparison.lean`):
  - `AchievesGrade`, `comparisonTable`, `comparisonTable_mono_grade`, and
    `socialCoverage_comparisonTable_mono`
  - `achievesGrade_iff_matchesGrade_of_isPreconnected`, `achievesGrade_iff_matchesGrade_cohortPair`,
    and `comparisonTable_eq_exactComparisonTable_sixteen` (showing that for connected images reaching
    baseline `\mathcal{R}_0`, including all sixteen cohort-pair substrategies, achievability
    `≤ G_j` coincides identically with exact grade matching `= G_j`)

### 3. Maximality Phrasing for the Age-Based Substrategy `S_2` (Section 3.3.2)

- **Source location**: `IDM_BGT_Age_based_restrictions.tex`, lines 873–878
  (`\label{sec:agedbasedNPI}`, `arXiv:2312.01517`), relative to Definition 3 (lines 388–401).
- **Note**: Definition 3 defines a substrategy `S_0 ⊆ S` to be `x_i`-based when it is *not*
  horizontal with respect to `x_i`, meaning at least one element of `S_0` has no `x_i`-independent
  strategic scale. Section 3.3.2 then defines `S_2` by excluding `(W_{\boldsymbol{\beta}}, W_\gamma)
  ∈ \{\varnothing, \{1,\dots,5\}\}^2` and describes `S_2` as "the largest aged-based substrategy of
  `S`, ... which implies that every substrategy of `S_2` is aged-based." Under Definition 3,
  however, the entire general strategy `S` is already age-based and strictly contains `S_2` (as it
  also contains horizontal elements), while the empty substrategy `\varnothing ⊆ S_2` is horizontal
  rather than age-based. Precisely, `S_2 = S \setminus S_{\mathrm{hor}}` is the largest *purely*
  age-based substrategy of `S`—the largest substrategy whose every nonempty subset (equivalently
  every singleton) is age-based.
- **Lean counterexamples** (`Papers/arxiv_2312_01517/CohortStrategy.lean`):
  - `generalStrategy_isCoordBased_and_ssubset`
  - `not_isCoordBased_empty`
- **Amended statements** (`Papers/arxiv_2312_01517/CohortStrategy.lean`):
  - `ageBasedSubstrategy_eq_sdiff_horizontalAge`
  - `isCoordBased_of_nonempty_subset_ageBasedSubstrategy`
  - `ageBasedSubstrategy_largest_purely_ageBased`

## Source & Attribution

- **Title**: *A novel comparison framework for epidemiological strategies applied to age-based restrictions versus horizontal lockdowns*
- **Author(s)**: Vasiliki Bitsouni, Nikolaos Gialelis, Vasilis Tsilidis
- **Copyright**: Copyright © 2023 Vasiliki Bitsouni, Nikolaos Gialelis, Vasilis Tsilidis (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.01517 (`arXiv:2312.01517v2`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, propositions, analytical models, and
parameter derivations in `IDM_BGT_Age_based_restrictions.tex` (`arXiv:2312.01517`) under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with all declarations inside
`namespace Papers.arxiv_2312_01517`.

**Scope boundary for Section 3.4 numerical simulations:** The paper's Mathematica simulations
(Figures 7–14 and the empirical numerical values reported in Table 4) rely on manually digitized
contact and asymptomatic-fraction curves from Figures 3–5 that are not embedded as data tables in
the LaTeX source. Those numerical plots and empirical table entries are not numerically reproduced;
instead, all underlying mathematical structure is proved analytically in full generality:
monotonicity in scaling intensity `(a, b)` and cohort inclusion, dominance inequalities across the
sixteen age-based substrategies of Table 3, continuity of `\mathcal{R}_0` via dominated
convergence, equivalence between inequality achievability (`≤ G_j`) and exact level-set matching
(`= G_j`), and joint intended-domain instantiation on an explicit SARS-CoV-2 reference epidemic
using the exact Appendix B parameters.

For real-valued strategic scales `g_W(θ; b) = 1 / b` in Section 3.1, the finite-valued domain
`b ∈ (0, 1)` is used in place of `[0, 1)` (where `b = 0` corresponds to the extended-real value
`∞` in `[1, ∞]`).

## Section-to-Module Map

| Paper section | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 2 & 2.1 | `Papers/arxiv_2312_01517/Strategy.lean` | Transmission and removal rates (`\eqref{beta-def}`, `\eqref{gamma-def}`), Hadamard scaling, strategies and substrategies, horizontal and `x_i`-based strategies, subset and union closure, largest strategy, uniqueness characterization (`\label{strpr3}`, `\eqref{uniqcond}`), strategic scale map, predicate substrategies. |
| Section 2.2 | `Papers/arxiv_2312_01517/Comparison.lean` | Reproduction measure `\mathcal{R}_0`, gradable and graded strategies, unique ascending arrangement, comparison tables, epidemiological/social/total coverage, Fubini averaging identities, grade and subset monotonicity, preconnected-image equivalence between `≤` and `=`, and separation from the literal `≥` cell rule. |
| Appendix A | `Papers/arxiv_2312_01517/SveairModel.lean`, `Papers/arxiv_2312_01517/SveairAnalysis.lean` | Age-structured SVEAIR PDE/ODE system (`\eqref{SVEIAR-age-scl}`), disease-free equilibrium, survival probabilities and characteristic ODEs, `\mathcal{R}_0` integral formula (`\eqref{R0-definition}`), positivity, scaling, monotonicity in `(\beta_A, \beta_I)`, antitonicity in `\gamma_I`, dominated convergence and continuity, and latent exit fraction bound. |
| Sections 3.1–3.3 | `Papers/arxiv_2312_01517/CohortStrategy.lean` | General `n`-cohort lifespan partitions `AgePartition`, `contactScale` (`\rho_W`), `removalScale` (`g_W`), `cohortStrategicScale`, exact age-independence characterizations, five-cohort partition `[0, 6, 18, 24, 65, 90]` and worked example, SVEAIR `ReproductionMeasure` bridge, horizontal lockdowns `S₁`, gradability and `(ℋ, ℳ, ℒ)` gradation, `S₂ = S \ S_hor`, and the sixteen cohort-pair substrategies of Table 3. |
| Appendix B & Table 1 | `Papers/arxiv_2312_01517/SarsParameters.lean` | Explicit SARS-CoV-2 scalar parameters (`N_0, \mu, p, \epsilon, \zeta, \xi, \gamma_A, \gamma_I`), derivations (`p = (54\% - 45\%)/90`, `\mu \approx 16 \cdot 10^{-3}/365`, `\beta_I = \frac{8}{3}\beta_A`), piecewise `\chi(\theta)` (`\eqref{eq:valuechi}`) and `k(\theta)` (`\eqref{eq:valuek}`) with `k = \chi / (1 - \chi)`, measurability/integrability, and positive-`\mathcal{R}_0` SARS-CoV-2 reference epidemics. |
| Section 3.4 analytical theory | `Papers/arxiv_2312_01517/CohortComparison.lean` | Monotonicity of `cohortR0` in `a`, `b`, and cohort inclusion, dominance inequalities across the sixteen Table 3 substrategies, continuity and `t → 1⁻` limit, exact achievability-locus equivalence (`comparisonTable = exactComparisonTable`), joint intended-domain non-vacuity on `sarsCutoffEpidemic` and `sarsBaselineEpidemic`, and intended-domain separation between the repaired (`≤`) and literal (`≥`) comparison rules. |
