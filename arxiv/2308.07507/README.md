# Condition-Based Production for Stochastically Deteriorating Systems: Optimal Policies and Learning

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of the analytical results from *Condition-Based Production for Stochastically Deteriorating Systems: Optimal Policies and Learning* by Collin Drent, Melvin Drent, and Joachim Arts (`arXiv:2308.07507v2`, staged LaTeX source dated 2023-08-14).

## Formalization Notes

The notes below record mathematical statement discrepancies found while formalizing the compiled source (`settings.tex`, `arXiv:2308.07507v2`, staged 2023-08-14). Every discrepancy below is backed by a compiling counterexample on a genuine `IsStandingSystem` instance in [`Papers/arxiv_2308_07507/ErrataAndWitnesses.lean`](Papers/arxiv_2308_07507/ErrataAndWitnesses.lean) together with its amended theorem in `Model.lean`, `StructuralProperties.lean`, or `BangBangAndMaintenance.lean`.

---

### 1. HJB Boundary Equation and Time-Monotonicity Under $r(0) < 0$

- **Source location**: Assumption 1, Lemma 1 (`(2)`), and Lemma 2 (`settings.tex` lines 274, 296–305, 317–319).
- **Note**: Assumption 1 imposes only $r(0) \le 0$ (and Remark 2 explicitly introduces demand-penalty functions with $r(0) < 0$), whereas Lemma 1 states $\partial_t J^*_\lambda(\xi, t) = 0$ at the failure boundary $x = \xi$, and Lemma 2 states that $J^*_\lambda(x, t)$ is increasing in $t$. At $x = \xi$, the only admissible control is $s = 0$, so any admissible policy accumulates constant revenue rate $r(0)$ per unit time and earns $J^*_\lambda(\xi, t) = -c_m(\xi) + t\, r(0)$, which strictly decreases in $t$ whenever $r(0) < 0$. Even for the stated ODE solution `hjbValue` solving `(2)` with zero derivative at $x = \xi$, $J^*_\lambda(0, t)$ can strictly decrease in $t$ when $r(0) < 0$.
- **Lean counterexample**: `errataNegRevSystem` (`isStandingSystem_errataNegRevSystem` with $\xi = 1$, $\bar{s} = 1$, $f(s) = s$, $r(s) = s - 2$, $c_m(0) = 0$, $c_m(1) = 1$) and `counterexample_r_zero_neg_monotone_t` prove at $\lambda = 0$, $T = 1$:
  - `feedbackProfit ... = -3 < -1 = hjbValue ... 1 1`, giving a counterexample to `(2)` at $x = \xi$;
  - `hjbValue ... 0 1 = -1 < 0 = hjbValue ... 0 0`, giving a counterexample to `t`-monotonicity.
- **Formalization repair**: `feedbackProfit_le_hjbValue`, `feedbackProfit_optFeedbackMax`, `hjbValue_eq_sSup_feedbackProfit`, `hjbDelta_nonneg`, `hjbValue_antitone_x`, `hjbValue_monotone_t`, and `hjbValue_antitone_lam` explicitly include `(hr0 : P.r 0 = 0)`.

---

### 2. Discrete Concavity in Deterioration Level Under $r(0) < 0$

- **Source location**: Proposition 1 (`settings.tex` lines 325–327, proof lines 930–933).
- **Note**: The base-case induction step for $\Delta^2_\lambda(\xi - 2, t) \le 0$ relies on $\partial_t \Delta_\lambda(\xi - 1, t) = \partial_t J^*_\lambda(\xi - 1, t) \ge 0$ (Lemma 2). Under Assumption 1 with $r(0) < 0$, $\partial_t J^*_\lambda(\xi - 1, t)$ can be negative, and the HJB value function need not be discretely concave in $x$.
- **Lean counterexample**: `errataConcaveSystem` (`isStandingSystem_errataConcaveSystem` with $\xi = 2$, $\bar{s} = 1$, $f(s) = s$, $r(s) = s - 2$, $c_m(x) = x + 1$) and `counterexample_r_zero_neg_not_concave_x` solve the HJB ODE explicitly on $[0, 1]$ at $\lambda = 1$ to show `0 < hjbDelta2 errataConcaveSystem hA 1 0 1` ($\Delta^2_1(0, 1) = 2 e^{-1} > 0$).
- **Formalization repair**: `hjbDelta2_nonpos` and `hjbValue_discreteConcave_x` require `(hr0 : P.r 0 = 0)`.

---

### 3. Ratio Bang-Bang Criterion Under $r(0) < 0$

- **Source location**: Proposition 5 (`(3)`, `settings.tex` lines 408–414, proof lines 1154–1161).
- **Note**: In the proof (`settings.tex` line 1157), the term $(1 - f(s)/f(\bar{s})) r(0)$ from line 1155 is dropped as if $r(0) = 0$. When $r(0) < 0$, the strict ratio inequality $r(s)/f(s) < r(\bar{s})/f(\bar{s})$ on $(0, \bar{s})$ (even with $f(s) > 0$ everywhere on $(0, \bar{s}]$) does not guarantee a bang-bang maximizer.
- **Lean counterexample**: `errataBangBangNegR0System` (`isStandingSystem_errataBangBangNegR0System` with $\xi = 1$, $\bar{s} = 1$, $f(s) = s^2$, $r(s) = s - 1$, $c_m(0) = 0$, $c_m(1) = 1$) and `counterexample_r_zero_neg_not_bangbang` verify $f(s) > 0$ on $(0, 1]$ and $r(s)/f(s) = (s - 1)/s^2 < 0 = r(1)/f(1)$ on $(0, 1)$, whereas at $(\lambda, x, t) = (1, 0, 0)$ ($\Delta_1(0, 0) = 1$) the stage payoff is $s - 1 - s^2$, whose unique maximizer is the strictly interior rate $s = 1/2 \notin \{0, 1\}$.
- **Formalization repair**: `bangbang_attained_of_ratio_le`, `bangbang_attained_of_div_le`, `isBangBang_of_strict_ratio_lt`, and `feedbackProfit_bangbangFeedbackPolicy` include `(hr0 : P.r 0 = 0)`. (Note that Corollary 1(i) and (iii) hold without `P.r 0 = 0`; see `bangbang_of_eq` and `bangbang_of_convex_concave`.)

---

### 4. Unweighted Submodularity of $J^*_\lambda(x, t)$ in $(x, \lambda)$

- **Source location**: Proposition 4 (`settings.tex` lines 360–362, proof lines 1082–1089).
- **Note**: Even when $r(0) = 0$, the unweighted value function $J^*_\lambda(x, t)$ is not in general submodular in $(x, \lambda)$. In the discrete-time proof (`settings.tex` lines 1084–1085), the step replacing $g_{\lambda_1}(s^*_{\lambda_1}(x_1, k), x_1, k) + g_{\lambda_2}(s^*_{\lambda_2}(x_2, k), x_2, k)$ by $g_{\lambda_2}(s^*_{\lambda_1}(x_1, k), x_1, k) + g_{\lambda_1}(s^*_{\lambda_2}(x_2, k), x_2, k)$ compares submodular differences across two different controls $s^*_{\lambda_1}(x_1, k) \neq s^*_{\lambda_2}(x_2, k)$ and neglects boundary clamping $s = 0$ at $x = \xi$.
- **Lean counterexample**: `errataSubmodSystem` (`isStandingSystem_errataSubmodSystem` with $\xi = 1$, $\bar{s} = 1$, $r(s) = f(s) = s$, $r(0) = 0$, $c_m(0) = 0$, $c_m(1) = 1$) and `counterexample_unweighted_submodvalue` show $J^*_0(1, 1) - J^*_0(0, 1) = -1 - 1 = -2 < -1 = -1 - 0 = J^*_1(1, 1) - J^*_1(0, 1)$, violating submodularity in $(x, \lambda)$.
- **Formalization repair**: Under $r(0) = 0$ and `IsStandingSystem`, the scaled value $\lambda J^*_\lambda(x, t)$ IS submodular in $(x, \lambda)$ on $\mathbb{N} \times [0, \infty)$ (`scaledHjbDelta_monotoneOn_lam` and `scaledHjbValue_submodular` in `StructuralProperties.lean`), which is precisely the inequality required in the proof of Theorem 1 (`settings.tex` line 1130).

## Source & Attribution

- **Title**: *Condition-Based Production for Stochastically Deteriorating Systems: Optimal Policies and Learning*
- **Author(s)**: Collin Drent, Melvin Drent, Joachim Arts
- **Copyright**: Copyright © 2023 Collin Drent, Melvin Drent, Joachim Arts (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.07507 (`arXiv:2308.07507`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Included analytical content**: Every formalizable analytical definition, assumption, lemma, proposition, corollary, remark, and theorem across Sections 3–6 and Appendices A–C is formalized:
  - Problem formulation, HJB ODE existence/uniqueness, and verification over admissible measurable Markov feedback policies driven by non-homogeneous forward CTMC flows (Section 3, Appendix A.1).
  - Structural monotonicity and concavity properties of the value function, submodularity preservation, scaled `(x, λ)` submodularity, and Topkis monotonicity of the canonical extremal optimal policies `optRateMin` and `optRateMax` (Section 4.1, Appendices A.2–A.7).
  - Bang-bang ratio and extremal convex/concave criteria, monotonicity of the switching curve, and global optimality of strict local maximizers for the tactical maintenance interval problem (Sections 4.1.1–4.2, Appendices A.8–A.9).
  - Static fixed-rate Erlang objective and limit behavior, plus increasing hazard rate and unique optimal sequential age-based maintenance interval under the standard Barlow–Proschan threshold conditions `2 ≤ ξ`, `0 < λ`, `0 < c_p`, and `c_p < (c_u - c_p)(ξ - 1)` (Section 5).
  - Gamma–Poisson Bayesian base-rate learning under general production effort (`0 < S ∨ y = 0` positive-likelihood regime), Negative Binomial predictive marginal, certainty-equivalent (CE) phase policies, and base-rate invariance of the bang-bang regime (Section 6, Appendix A.10).
  - Multi-system demand HJB ODE and single-system reduction (Appendix B.1), and explicit forward-Euler finite-difference dynamic programming `O(Δt)` Grönwall convergence (Appendix C).
- **Excluded empirical material**: Numerical experiments, Monte Carlo simulation procedures, tables, and parametric figures in Sections 4.1.1, 4.2, 5.1.1–5.2.2, 6.3–6.4, Appendix B.2, and Appendix D are not formalized.
- **Typographical and formalization notes**:
  - Appendix B (`settings.tex` line 1237) writes index limit `n` instead of `N` in the multi-system objective equation and types $r : \mathscr{S}^N \to \mathbb{R}_+$ despite signed shortfall penalties; `MultiSystemParams` uses `Fin N` and real-valued `r`.
  - Section 3 (Remark 1) notes that the analysis does not depend on `r` being increasing and that decreasing `r` leads to zero production; `isMaxOn_zero_of_antitoneOn_r` formalizes that zero-rate conclusion for antitone `r` without `IsAssumptionOne`, while the main theorems follow Assumption 1 (`IsAssumptionOne`) in keeping `MonotoneOn P.r` in the standing bundle (without invoking `monotoneOn_r` in the HJB verification or structural value proofs).
  - Four statement-level mathematical discrepancies discovered during formalization (sensitivity to `r(0) < 0` in Lemma 1, Lemma 2, Proposition 1, and Proposition 5, plus failure of unweighted `(x, λ)` submodularity in Proposition 4) are proved with explicit counterexamples and amended theorems in `ErrataAndWitnesses.lean` and documented in `## Formalization Notes`.

## Module Structure

| Module | Paper Sections / Results | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2308_07507/Model.lean` | §3 (Assumption 1, Remarks 1–2, (1)–(2), Lemma 1) | `SystemParams`, `IsAssumptionOne`, `IsCostAssumptions`, `IsStandingSystem`, `demandRevenue`, `isMaxOn_zero_of_antitoneOn_r`, `hjbHam`, `hjbValue`, `hjbDelta`, `optRateMin`, `optRateMax`, `feedbackDist`, `feedbackProfit`, `feedbackProfit_le_hjbValue`, `hjbValue_eq_sSup_feedbackProfit` |
| `Papers/arxiv_2308_07507/StructuralProperties.lean` | §4.1, Apps. A.2–A.7 (Lemmas 2–4, Propositions 1–4, Definition 1, Theorem 1) | `hjbDelta_nonneg`, `hjbValue_antitone_x`, `hjbValue_monotone_t`, `hjbValue_antitone_lam`, `hjbDelta2_nonpos`, `hjbValue_discreteConcave_x`, `hjbDelta_monotoneOn_t`, `hjbValue_concaveOn_t`, `IsSubmodular2On`, `isSubmodular2On_mul_right`, `isSubmodular2On_expect_add`, `scaledHjbDelta_monotoneOn_lam`, `scaledHjbValue_submodular`, `optRateMin_antitone_*`, `optRateMax_antitone_*` |
| `Papers/arxiv_2308_07507/BangBangAndMaintenance.lean` | §§4.1.1, 4.2, 5.1, 5.2 (Definition 2, Proposition 5, (3)–(4), Corollaries 1–2, Theorem 2, static & sequential maintenance equations) | `IsBangBangRate`, `IsBangBangPolicy`, `bangbang_attained_of_ratio_le`, `bangbang_attained_of_div_le`, `isBangBang_of_strict_ratio_lt`, `bangbangFeedbackPolicy`, `feedbackProfit_bangbangFeedbackPolicy`, `bangbang_of_eq`, `bangbang_of_rpow`, `bangbang_of_convex_concave`, `switchCurve`, `switchCurve_monotone_t`, `switchCurve_eq_zero`, `switchCurve_antitone_lam`, `optAvgProfit_strictGlobalMax`, `fixedRateObj`, `exists_isMaxOn_fixedRateObj`, `seqMaintRate`, `strictMonoOn_erlangHazard`, `existsUnique_min_seqMaintRate` |
| `Papers/arxiv_2308_07507/BayesianAndExtensions.lean` | §6, Apps. B.1, C (Proposition 6, Bayesian CE policies, multi-system HJB extension, finite-difference DP procedure) | `cumulativeEffort`, `bayesPosteriorMeasure_eq_gammaMeasure`, `gammaPoissonMarginal_eq_negativeBinomial`, `bayesPosteriorMean`, `ceEpoch`, `cePhasePolicy`, `ceBangBangPhasePolicy`, `bangbang_regime_independent_of_lam`, `MultiSystemParams`, `multiHjbValue`, `hasDerivAt_multiHjbValue`, `multiHjbValue_toMulti_eq_hjbValue`, `eulerHjbVec`, `dist_eulerHjbVec_sub_hjbVec_gronwall` |
| `Papers/arxiv_2308_07507/ErrataAndWitnesses.lean` | Intended-domain witnesses and formalization notes counterexamples | `canonicalSystem`, `canonicalSystem_joint_witness`, `canonicalDemandSystem`, `canonicalMultiSystem`, `canonicalBayesianAndMulti_joint_witness`, `counterexample_r_zero_neg_monotone_t`, `counterexample_r_zero_neg_not_concave_x`, `counterexample_r_zero_neg_not_bangbang`, `counterexample_unweighted_submodvalue` |

## Verification

Build and check the umbrella module and submodules:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2308_07507
lake exe axioms --module Papers.arxiv_2308_07507
```
