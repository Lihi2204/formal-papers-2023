# New Bounds for the Extreme and the Star Discrepancy of Double-Infinite Matrices

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jasmin Fiedler, Michael Gnewuch, and Christian Weiß, *New Bounds for the Extreme and the Star Discrepancy of Double-Infinite Matrices* (`arXiv:2305.04686v1`).

## Scope

This formalization covers every mathematical definition, background theorem, proof step, constant comparison, and headline result compiled in `main.tex` (`arXiv:2305.04686v1`), including the Koksma–Hlawka inequality and its sharpness, the Einmahl–Mason maximal Bernstein inequality, the Gnewuch–Puchhammer–Weiß bracketing upper bound, Gnewuch's unanchored-vs-anchored covering and bracketing squaring bounds, the Aistleitner–Weimar star discrepancy bound, and the paper's main probabilistic bounds for both star and extreme discrepancy of i.i.d. uniform double-infinite random matrices, together with deterministic existence witnesses on the canonical infinite-product probability space. Section 3 numerical plots (`c_dep_N.jpg`, `A_dep_s.jpg`, `A_dep_s_big.jpg`) are empirical visualizations outside formal theorem scope; all analytical constant bounds and comparisons discussed in Section 3 (`constB < 178`, `constAStar 2 ≤ 942`, `constAAW 1 ≤ 1165`, `constAExt 1 ≤ 2548`, `zetaInvTwo < 1.73`, comparisons between `constAStar`, `constAAW`, and `constAExt`, and the non-monotonicity of $A_s$ past $s = 101$) are formally proved.

All theorems are stated on canonical shared carriers for discrepancy, Hardy–Krause variation, covering/bracketing numbers, and probability spaces, and are proved completely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s. All simultaneous discrepancy bounds quantify over $s \ge 1$ and $N \ge 2$ (the natural domain where $\ln(\log_2 N)$ is defined, matching Theorem 2 and the Section 2 dyadic proof).

## Module Map

### Paper Modules (`namespace Papers.arxiv_2305_04686`)

- `Papers/arxiv_2305_04686/Defs.lean`: Row projections `rowVec`, prefix matrices `prefixMatrix`, uniform distribution `unitIntervalUniform`, i.i.d. uniform predicate `IsDoubleInfiniteUniform`, canonical infinite-product space `doubleInfiniteUniformMeasure`, dyadic chaining sequences (`bSeq`, `aExt`, `aStar`, `aAW`), aggregated constants (`constB`, `constAExt`, `constAStar`, `constAAW`), real Riemann zeta `realZeta` and `zetaInvTwo`, and `log2`.
- `Papers/arxiv_2305_04686/Constants.lean`: Rational Taylor certificates for `constB_lt_178`, `constAStar_two_le_942`, `constAAW_one_le_1165`, `constAExt_one_le_2548`, strict antitonicity on $1 \le s \le 101$, uniform upper bounds (`constAStar_le_942`, `constAExt_le_2548`, `constAAW_le_1165`), and Section 3 constant comparisons (`constAStar_one_eq_constAAW_one`, `constAStar_lt_constAAW`, `constAStar_lt_constAExt`).
- `Papers/arxiv_2305_04686/ConstantEnvelopes.lean`: Non-monotonicity counterexamples at $s = 101 \to 102$ (`constAStar_101_lt_102`, `constAExt_101_lt_102`), globally antitone envelopes `constAStarEnvelope` and `constAExtEnvelope`, and the explicit zeta bound `realZeta_173_lt_two` / `zetaInvTwo_lt_173`.
- `Papers/arxiv_2305_04686/ChainingEngine.lean`: Steps 1–4 of the dyadic chaining proof via the maximal Bernstein inequality, yielding the general family theorem `prob_discrepancy_family_bound` (formalizing Section 2 and Remark 3).
- `Papers/arxiv_2305_04686/DiscrepancyBounds.lean`: Dyadic bracketing cardinality bounds (`bracketing_card_bound_unanchored`, `bracketing_card_bound_anchored_star`, `bracketing_card_bound_anchored_aw`) and exact simultaneous discrepancy probability bounds (`prob_extremeDiscrepancy_bound`, `prob_starDiscrepancy_bound`, `prob_starDiscrepancy_aw_bound`, `prob_starDiscrepancy_aw_diag_bound`).
- `Papers/arxiv_2305_04686/MainTheorems.lean`: Headline theorems of the paper, cited background results, sharp formalization-note repairs, and non-vacuous deterministic existence corollaries.

### Reusable Prerequisite Modules

- `PaperLib.Probability.Concentration.MaximalBernstein`: Einmahl–Mason maximal Bernstein inequality (Lemma 2.2) proved from Bennett/Bernstein MGF bounds.
- `PaperLib.NumberTheory.BracketingCover.DeltaCover`: $\delta$-covers, covering numbers, sharp covering-vs-bracketing comparison, counterexample to the unadjusted upper bound, and Gnewuch's unanchored covering squaring lemma (Lemma 1.17).
- `PaperLib.NumberTheory.BracketingCover.SharpUpperBound`: Sharp bracketing upper bound $N_{[]}(\delta, \mathcal{C}^d) \le \frac{d^d}{d!}(\delta^{-1}+1)^d$, Stirling refinements, and the Gnewuch–Puchhammer–Weiß constant `gpwConstant` (Theorem 2.5).
- `PaperLib.NumberTheory.Discrepancy.HardyKrauseVariation`: Vitali and Hardy–Krause variation on $[0, 1]^d$.
- `PaperLib.NumberTheory.Discrepancy.KoksmaHlawka`: Koksma–Hlawka inequality and its sharpness.

## Paper-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration |
| --- | --- |
| Section 1, Definition 1 ($D_N^s$, $D_N^{*s}$) | `NumberTheory.BracketingCover.extremeDiscrepancy`, `starDiscrepancy` |
| Section 1, Theorem 1 (Koksma–Hlawka inequality + sharpness) | `Papers.arxiv_2305_04686.koksma_hlawka_inequality`, `koksma_hlawka_inequality_sharp` |
| Section 1, Remark 1 ($\zeta$ strictly decreasing, $\zeta^{-1}$) | `strictAntiOn_realZeta`, `existsUnique_realZeta_eq_two`, `zetaInvTwo`, `zetaInvTwo_lt_173` |
| Section 1, Theorem 2 (Aistleitner–Weimar) | `aistleitner_weimar_star_discrepancy` |
| Section 1, Theorem 3 (Einmahl–Mason) | `maximal_bernstein_inequality` |
| Section 1, Theorem 4 (Main star discrepancy bound) | `star_discrepancy_double_infinite`, `star_discrepancy_double_infinite_monotone`, `exists_doubleInfinite_star_discrepancy` |
| Section 1, $D_N^s \le 2^s D_N^{*s}$ | `extreme_le_two_pow_mul_star` |
| Section 1, Theorem 5 (Main extreme discrepancy bound) | `extreme_discrepancy_double_infinite`, `extreme_discrepancy_double_infinite_monotone`, `exists_doubleInfinite_extreme_discrepancy` |
| Section 2, Definition 2 & covering/bracketing bounds | `covering_le_two_mul_bracketing`, `two_mul_bracketing_le_covering_add_one_mul`, `covering_bracketing_counterexample` |
| Section 2, Theorem 6 (Gnewuch–Puchhammer–Weiß) | `gpw_bracketing_upper_bound` |
| Section 2, Theorem 7 (Unanchored covering/bracketing bounds) | `unanchored_covering_le_sq`, `unanchored_bracketing_le_sq` |
| Section 2, Remark 3 (General set families) | `prob_discrepancy_family_bound` |
| Section 2, Remark 2 & Section 3 constant comparisons ($\alpha = \beta = 1.73$) | `constAStar_one_eq_constAAW_one`, `constAStar_lt_constAAW`, `constAStar_lt_constAExt`, `section3_symmetric_param_valid`, `exists_doubleInfinite_extreme_discrepancy_173` |

See `## Formalization Notes` for two minor discrepancies in the source preprint (with compiling counterexamples and adjusted formulations) and one implicit-domain clarification.

## Formalization Notes

Source preprint: Jasmin Fiedler, Michael Gnewuch, Christian Weiß, *New Bounds for the Extreme and the Star Discrepancy of Double-Infinite Matrices*, `arXiv:2305.04686v1` (`main.tex`).

1. **Global monotonicity of $A_s$ in Section 1 (`main.tex`, lines 705 and 720, Theorems 4 and 5)**
   - *Compiled statement*: Both theorems assert that the dimension-dependent constant $A_s$ "decreases as $s$ increases" for all dimensions $s$.
   - *Issue*: By the definition in Section 2 (`main.tex`, lines 815, 819, and 1008), $A_s$ depends on the Gnewuch–Puchhammer–Weiß constant $C_s = \max\{1, 1.1^{s - 101}\}$ from Theorem 6. As noted by the authors in Section 3 (`main.tex`, line 1075), $C_s$ increases exponentially for $s \ge 101$, causing $A_s$ to increase past $s = 101$.
   - *Formal counterexamples*: `Papers.arxiv_2305_04686.constAStar_101_lt_102` (`constAStar 101 < constAStar 102`) and `Papers.arxiv_2305_04686.constAExt_101_lt_102` (`constAExt 101 < constAExt 102`).
   - *Adjusted formulations*:
     - For the exact constants defined in Section 2, $A_s$ is strictly decreasing on $1 \le s \le 101$ (`constAStar_strictAntiOn_le_101`, `constAExt_strictAntiOn_le_101`) and satisfies the uniform upper bounds `constAStar s ≤ 942` for all $s \ge 2$ (`constAStar_le_942`) and `constAExt s ≤ 2548` for all $s \ge 1$ (`constAExt_le_2548`).
     - Replacing $A_s$ by its globally antitone upper envelope `constAStarEnvelope s` (for all $s \ge 1$, with `constAStarEnvelope 2 ≤ 942` and hence `≤ 942` for all $s \ge 2$) or `constAExtEnvelope s` (for all $s \ge 1$, with `≤ 2548` for all $s \ge 1$) yields a nonincreasing dimension-dependent constant satisfying the exact same upper bounds and full simultaneous probability inequalities for all $s \ge 1, N \ge 2$ (`star_discrepancy_double_infinite_monotone`, `extreme_discrepancy_double_infinite_monotone`).

2. **Upper bound relating bracketing and covering numbers in Section 2 (`main.tex`, line 780)**
   - *Compiled statement*: Following Definition 2 (`main.tex`, lines 768–777), the text states that for any $\delta > 0$ and $\mathcal{A} \subseteq \mathcal{P}([0, 1]^s)$,
     $$N(\delta, \mathcal{A}) \le 2 N_{[]}(\delta, \mathcal{A}) \le N(\delta, \mathcal{A})(1 + N(\delta, \mathcal{A})).$$
   - *Issue*: Definition 2 allows a $\delta$-cover $\Gamma \subseteq \mathcal{A}$ to bracket sets using endpoints $U, V \in \Gamma \cup \{\emptyset\}$, so $\emptyset$ need not be counted in $|\Gamma|$ (and need not even lie in $\mathcal{A}$), whereas a $\delta$-bracketing cover $\Delta \subseteq \mathcal{A} \times \mathcal{A}$ must use endpoints in $\mathcal{A}$ and cover every $A \in \mathcal{A}$. For $\mathcal{A} = \{\emptyset, [0, 1)\} \subseteq \mathcal{C}^1$ and $\delta = 1/2$, $\Gamma = \{[0, 1)\}$ is a $(1/2)$-cover of size $N(1/2, \mathcal{A}) = 1$, while every $(1/2)$-bracketing cover requires at least $N_{[]}(1/2, \mathcal{A}) = 2$ brackets, yielding $2 N_{[]}(1/2, \mathcal{A}) = 4 > 2 = N(1/2, \mathcal{A})(1 + N(1/2, \mathcal{A}))$. (When $\emptyset \notin \mathcal{A}$, $N_{[]}(\delta, \mathcal{A})$ can even be $\infty$ while $N(\delta, \mathcal{A}) = 1$, e.g., if $\mathcal{A}$ contains an infinite antichain inside a set of measure $\le \delta$.)
   - *Formal counterexample*: `Papers.arxiv_2305_04686.covering_bracketing_counterexample` (from `NumberTheory.BracketingCover.exists_setCoveringNumber_two_mul_bracketing_gt`).
   - *Adjusted formulation*: Whenever $\emptyset \in \mathcal{A}$ (which holds for $\mathcal{C}^s$ and $\mathcal{R}^s$), adjoining $\emptyset$ to a minimal $\delta$-cover yields at most $N(\delta, \mathcal{A}) + 1$ endpoints, giving
     $$2 N_{[]}(\delta, \mathcal{A}) \le (N(\delta, \mathcal{A}) + 1)(N(\delta, \mathcal{A}) + 2)$$
     (`two_mul_bracketing_le_covering_add_one_mul` / `NumberTheory.BracketingCover.two_mul_setBracketingNumber_le_setCoveringNumber_add_one_mul`). The main proofs in Section 2 use only the unaffected left inequality $N(\delta, \mathcal{A}) \le 2 N_{[]}(\delta, \mathcal{A})$ (`covering_le_two_mul_bracketing`).

3. **Domain guard $s \ge 1, N \ge 2$ in Theorems 4 and 5 (`main.tex`, lines 702 and 717)**
   - *Compiled statement*: Theorems 4 and 5 state the simultaneous bound for "all $s, N \in \mathbb{N}$" (where `main.tex`, line 140 defines $\mathbb{N} = \{1, 2, \dots\}$), whereas the expression $\ln(\log_2(N))$ is undefined in $\mathbb{R}$ at $N = 1$ ($\log_2(1) = 0$).
   - *Formalization*: Matching Theorem 2 (`main.tex`, line 679, which explicitly states $S \in \mathbb{N}$ and $N \ge 2$) and the Section 2 dyadic proof (`main.tex`, lines 991–994, which handles dyadic blocks $M \ge 1$, i.e., $N \ge 2$), all simultaneous bounds in `MainTheorems.lean` quantify over `1 ≤ s` and `2 ≤ N`, guarding the Mathlib totalization `Real.log 0 = 0`.

## Source & Attribution

- **Title**: *New Bounds for the Extreme and the Star Discrepancy of Double-Infinite Matrices*
- **Author(s)**: Jasmin Fiedler, Michael Gnewuch, Christian Weiß
- **Copyright**: Copyright © 2023 Jasmin Fiedler, Michael Gnewuch, Christian Weiß (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.04686 (`arXiv:2305.04686v1`); DOI: https://doi.org/10.1007/978-3-031-59762-6_11; In: Hinrichs, A., Kritzer, P., Pillichshammer, F. (eds) Monte Carlo and Quasi-Monte Carlo Methods. MCQMC 2022. Springer Proceedings in Mathematics & Statistics.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
