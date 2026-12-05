# Partial Identification of Causal Effects Using Proxy Variables (`arXiv:2304.04374v1`)

## Formalization Notes

The notes below record two statement discrepancies in Section 4 of `arXiv:2304.04374v1`
(*Partial Identification of Causal Effects Using Proxy Variables* by AmirEmad Ghassami, Yunshu
Zhang, Ilya Shpitser, and Eric Tchetgen Tchetgen), together with their finite-sample
counterexamples in `Papers/arxiv_2304_04374/HiddenMediatorWitnesses.lean` and repaired
formulations in `Papers/arxiv_2304_04374/MediationProxy.lean` and
`Papers/arxiv_2304_04374/FrontDoorProxy.lean`.

---

### 1. Subsection 4.1, Assumption 8 and Theorem 4

#### Source Location
- `main.tex` (`arXiv:2304.04374v1`), Subsection 4.1, Assumption 8
  (, lines 437–443), Theorem 4 (,
  lines 497–505), and Appendix proof of Theorem 4 (lines 973–977).

#### Description of the Discrepancy
Assumption 8 formulates unconfounded mediation via three pairwise
conditional independence statements given $X$:
$$(i)\; Y^{(a,m)} \perp\!\!\!\perp A \mid X, \qquad (ii)\; M^{(a)} \perp\!\!\!\perp A \mid X, \qquad (iii)\; Y^{(a,m)} \perp\!\!\!\perp M^{(a')} \mid X,$$
citing Imai, Keele, and Tingley (2010). The first step of the Appendix proof of Theorem 4
(line 977) invokes the classical mediation formula
$$\mathbb{E}[Y^{(1, M^{(0)})}] = \mathbb{E}\Big[\mathbb{E}\big[\mathbb{E}[Y \mid A = 1, X, M] \big| A = 0, X\big]\Big],$$
which requires equating $\mathbb{E}[Y^{(1, m)} \mid X = x]$ with
$\mathbb{E}[Y^{(1, m)} \mid A = 1, M^{(1)} = m, X = x] = \mathbb{E}[Y \mid A = 1, M = m, X = x]$.
However, the pairwise independences $Y^{(1, m)} \perp\!\!\!\perp A \mid X$ and
$Y^{(1, m)} \perp\!\!\!\perp M^{(1)} \mid X$ (even together with
$M^{(a)} \perp\!\!\!\perp A \mid X$) do not imply conditional independence given treatment
$Y^{(1, m)} \perp\!\!\!\perp M^{(1)} \mid (A, X)$ (sequential ignorability as stated in Imai,
Keele, and Tingley 2010). Without conditioning on $A$ in $(iii)$, the mediation formula at
line 977 and the resulting lower bound in Theorem 4 need not hold.

#### Compiling Counterexample on Genuine Carriers
In `Papers/arxiv_2304_04374/HiddenMediatorWitnesses.lean`, the theorem
`Papers.arxiv_2304_04374.errata_mediation_pairwise_counterexample` constructs a uniform
four-point probability space $\Omega = \mathrm{Bool} \times \mathrm{Bool}$ with $Y \in [0, 1]$,
treatment $A(\omega) = \omega_1$, potential and observed mediators
$M^{(a)}(\omega) = M(\omega) = \omega_2$, proxy $W(\omega) = \omega_2$, single covariate stratum
$X(\omega) = ()$, and Bernstein-triad potential outcomes
$$Y^{(a, m)}(\omega) = \mathbf{1}_{\{(\omega_1 = \omega_2) = m\}}, \qquad Y(\omega) = Y^{(A(\omega), M(\omega))}(\omega).$$
Because $\omega_1$, $\omega_2$, and $\mathbf{1}_{\{\omega_1 = \omega_2\}}$ are pairwise
independent under the uniform measure on $\mathrm{Bool} \times \mathrm{Bool}$:
1. All positivity and consistency conditions of Assumption 7 (`IsHiddenMediatorModel`) hold, with
   $p(M = m \mid A = a, X) = 1/2 > 0$ and $p(A = a \mid X) = 1/2 > 0$.
2. All three pairwise conditional independence clauses $(i)$, $(ii)$, $(iii)$ of verbatim
   Assumption 8 (`IsMediationPairwiseUnconfounded`) hold.
3. Proxy conditional independence $W \perp\!\!\!\perp A \mid (X, M)$ (`IsMediatorOutcomeProxy`,
   Assumption 9) and existence of a non-negative bridge function $h(w, x) = 1 \ge 0$ matching
   $\mathbb{E}[Y \mid A = 1, X, M] = 1$ (`HasMediatorBridgeFunction`, Assumption 10) hold.
4. Yet $\mathbb{E}[Y^{(1, M^{(0)})}] = 1/2$, whereas the Theorem 4 lower bound evaluates to
   `mediationProxyLowerBound` $= 1 > 1/2$.

#### Amended Statement
In `Papers/arxiv_2304_04374/MediationProxy.lean`, `IsMediationSequentialIgnorability` augments
`IsMediationPairwiseUnconfounded` with within-arm conditional mediator exchangeability
$Y^{(a, m)} \perp\!\!\!\perp M^{(a)} \mid (A, X)$ (`condIndep_outcome_mediator_given_treatment`).
Under `IsMediationSequentialIgnorability`, the mediation formula
`crossPotentialOutcomeMean_eq_mediationFormula`, the two-sided partial identification bounds of
Theorem 4 (`mediationProxy_crossPotentialOutcomeMean_bounds`), and the downstream NIE/NDE bounds
(`mediationProxy_naturalIndirectEffect_bounds`, `mediationProxy_naturalDirectEffect_bounds`) are
proved in full under standard Lean axioms, and `exists_nondegenerate_mediation_model` in
`Papers/arxiv_2304_04374/HiddenMediatorWitnesses.lean` verifies joint satisfiability on a
16-state noisy-proxy model with strictly informative bounds.

---

### 2. Subsection 4.2, Assumption 11 and Theorem 5

#### Source Location
- `main.tex` (`arXiv:2304.04374v1`), Subsection 4.2, Assumption 11
  (, lines 512–522), Theorem 5 (, lines 575–584),
  and Appendix proof of Theorem 5 (lines 1004–1009).

#### Description of the Discrepancy
Assumption 11 posits:
$$(i)\; M^{(a)} \perp\!\!\!\perp A \mid X, \qquad (ii)\; Y^{(m)} \perp\!\!\!\perp M \mid (A, X), \qquad Y^{(a, m)} = Y^{(m)}.$$
In the Appendix proof of Theorem 5 (line 1009), the counterfactual arm contribution
$\mathbb{E}[I(A = 1-a) Y^{(A=a)}] = \mathbb{E}[I(A = 1-a) Y^{(M^{(a)})}]$ is expanded as
$$\sum_{m, y, x} y\,p(y \mid A = 1-a, m, x)\,p(m \mid A = a, x)\,p(A = 1-a \mid x)\,p(x).$$
On the event $\{A = 1-a\}$, consistency identifies the observed mediator $M$ with $M^{(1-a)}$, so
clause $(ii)$ provides $Y^{(m)} \perp\!\!\!\perp M^{(1-a)} \mid (A = 1-a, X)$, which identifies
$\mathbb{E}[Y^{(m)} \mid A = 1-a, X = x] = \mathbb{E}[Y \mid A = 1-a, M = m, X = x]$. However,
factoring $\mathbb{E}[Y^{(M^{(a)})} \mid A = 1-a, X = x] = \sum_m \mathbb{E}[Y^{(m)} \mid A = 1-a, M^{(a)} = m, X = x]\,p(M^{(a)} = m \mid A = 1-a, X = x)$
also requires cross-world independence $Y^{(m)} \perp\!\!\!\perp M^{(a)} \mid (A = 1-a, X)$
between $Y^{(m)}$ and the counterfactual mediator $M^{(a)}$ on the $\{A = 1-a\}$ arm. Clause $(ii)$
only constrains the observed mediator $M = M^{(1-a)}$ on that arm, leaving the joint dependence of
$(Y^{(m)}, M^{(a)})$ on $\{A = 1-a\}$ unrestricted.

#### Compiling Counterexample on Genuine Carriers
In `Papers/arxiv_2304_04374/HiddenMediatorWitnesses.lean`, the theorem
`Papers.arxiv_2304_04374.errata_frontDoor_pairwise_counterexample` constructs a uniform
eight-point probability space $\Omega = \mathrm{Bool} \times \mathrm{Bool} \times \mathrm{Bool}$
with $Y \in [0, 1]$, treatment $A(\omega) = \omega_1$, potential mediators
$M^{(0)}(\omega) = \omega_2$ and $M^{(1)}(\omega) = \omega_3$, observed mediator
$M(\omega) = M^{(A(\omega))}(\omega)$, proxy $W(\omega) = M(\omega)$, single covariate stratum
$X(\omega) = ()$, and potential outcomes
$$Y^{(a, m)}(\omega) = Y^{(m)}(\omega) = \mathbf{1}_{\{\neg \omega_1 \,\wedge\, (\omega_3 = m)\}}, \qquad Y(\omega) = Y^{(M(\omega))}(\omega).$$
Because $(\omega_1, \omega_2, \omega_3)$ are mutually independent fair coins:
1. All positivity and consistency conditions of Assumption 7 (`IsHiddenMediatorModel`) hold.
2. Proxy conditional independence $W \perp\!\!\!\perp A \mid (X, M)$ (`IsMediatorOutcomeProxy`,
   Assumption 9) holds.
3. All conditions of verbatim Assumption 11 (`IsFrontDoorPairwiseUnconfounded`) hold: in
   particular, conditional on $A = 0$, $Y^{(m)}$ depends only on $\omega_3$ while $M = \omega_2$,
   so $Y^{(m)} \perp\!\!\!\perp M \mid (A = 0, X)$; and conditional on $A = 1$, $Y^{(m)} = 0$ is
   constant, so $Y^{(m)} \perp\!\!\!\perp M \mid (A = 1, X)$.
4. A non-negative front-door bridge function $h(w, a, x) = \text{if } a \text{ then } 0 \text{ else } 1/2$
   satisfies Assumption 12 (`HasFrontDoorBridgeFunction`).
5. Yet for $a = 1$ (`true`), on $\{A = 0\}$ we have $Y^{(1)}(\omega) = Y^{(M^{(1)}(\omega))}(\omega) = \mathbf{1}_{\{\omega_3 = \omega_3\}} = 1$,
   so $\mathbb{E}[Y^{(A=1)}] = 1/2$, whereas the Theorem 5 upper bound evaluates to
   `frontDoorProxyUpperBound` $= 1/4 < 1/2$.

#### Amended Statement
In `Papers/arxiv_2304_04374/FrontDoorProxy.lean`, `IsFrontDoorUnconfounded` augments
`IsFrontDoorPairwiseUnconfounded` with cross-world mediator independence
$Y^{(m)} \perp\!\!\!\perp M^{(a)} \mid (A, X)$ (`condIndep_outcome_counterfactual_mediator`).
Under `IsFrontDoorUnconfounded`, the front-door decomposition
`marginalPotentialOutcomeMean_eq_frontDoorFormula`, the two-sided partial identification bounds of
Theorem 5 (`frontDoorProxy_marginalPotentialOutcomeMean_bounds`), and the downstream ATE bounds
(`frontDoorProxy_averageTreatmentEffect_bounds`) are proved in full under standard Lean axioms,
and `exists_nondegenerate_frontDoor_model` in
`Papers/arxiv_2304_04374/HiddenMediatorWitnesses.lean` verifies joint satisfiability on a
16-state genuinely confounded noisy-proxy model with strictly informative bounds.

## Source & Attribution

- **Title**: *Partial Identification of Causal Effects Using Proxy Variables*
- **Author(s)**: AmirEmad Ghassami, Yunshu Zhang, Ilya Shpitser, Eric Tchetgen Tchetgen
- **Copyright**: Copyright © 2023 AmirEmad Ghassami, Yunshu Zhang, Ilya Shpitser, Eric Tchetgen Tchetgen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.04374 (`arXiv:2304.04374v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory contains a Lean 4 formalization of the mathematical definitions, assumptions,
theorems, corollaries, remarks, and analytical simulation constructions of `arXiv:2304.04374v1`,
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and bridged to
canonical `Mathlib` and `PaperLib` causal-inference and LogSumExp carriers
(`ProbabilityTheory.avgTreatmentEffect`, `ProbabilityTheory.avgNaturalDirectEffect`,
`ProbabilityTheory.avgNaturalIndirectEffect`, `ProbabilityTheory.avgTotalMediationEffect`,
`Finset.logSumExp`, `Finset.softmin`, `Finset.softmax`):

- **Section 2**: causal estimands ($\theta_{\mathrm{ETT}}$,
  $\theta_{\mathrm{ATE}}$, conditional and marginal potential outcome means), single-proxy partial
  identification using an outcome confounding proxy $W$ (Subsection 2.1, Assumptions 1–3,
  Theorem 1 , ETT bounds, Corollary 1 , ATE bounds,
  Remarks 1–4 including full unconfounded $g$-formula/IPW collapse), and single-proxy partial
  identification using a treatment confounding proxy $Z$ (Subsection 2.2, Assumptions 4–5,
  Theorem 2 , ETT bounds, Corollary 2 , ATE bounds,
  Remarks 5–8 including full unconfounded $g$-formula/IPW collapse).
- **Section 3**: partial identification using two conditionally
  independent invalid proxies $(W, Z)$ (Assumption 6 , Theorem 3
  , ETT bounds, and unconfounded dependency-ratio, conditional, and
  marginal $g$-formula/IPW collapse).
- **Section 4**: partial identification in the presence of an unobserved
  mediator $M$ (Assumption 7 ), natural indirect and direct effect
  decomposition and partial identification of $\mathbb{E}[Y^{(1, M^{(0)})}]$, NIE, and NDE
  (Subsection 4.1, Assumptions 8–10, Theorem 4 ), and partial identification
  of $\mathbb{E}[Y^{(A=a)}]$ and ATE in the hidden front-door model (Subsection 4.2,
  Assumptions 11–12, Theorem 5 ), together with formal counterexamples,
  amended statements for two conditional-independence discrepancies in Assumptions 8 and 11
  documented in `## Formalization Notes`, and 16-state noisy-proxy non-degenerate witnesses.
- **Section 5**: scaled LogSumExp smooth approximation calculus, sandwich
  inequalities, $\alpha \to \pm\infty$ limits, Corollary 3 Parts (a) and
  (b), and bootstrap pivot confidence intervals $C_{W_n}(\alpha)$ and $C_{Z_n}(\alpha)$.
- **Section 6**: multinomial logit (softmax) conditional probability kernels
  for the simulation data-generating process and a concrete 16-state genuinely confounded
  noisy-proxy probability model jointly instantiating the hypotheses of Theorems 1–3 and
  Corollaries 1–3 with strictly informative bounds.

Section 7 summarizes an empirical data analysis on the SUPPORT right heart catheterization study
and contains no additional formal theorems.

## Section-to-Module Mapping

| Paper section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 shared primitives & Assumptions 1–3 | `Papers/arxiv_2304_04374/Defs.lean` | `condProbEvent`, `condExpEvent`, `CondIndepGiven`, `condPotentialOutcomeMean`, `marginalPotentialOutcomeMean`, `effectOnTreated`, `averageTreatmentEffect`, `averageTreatmentEffect_eq_avgTreatmentEffect`, `IsOutcomeConfoundingProxy`, `IsOutcomeBridgeFunction`, `HasOutcomeBridgeFunction`, `IsLatentExchangeableModel`, `outcomeProxyMinRatio`, `outcomeProxyMaxRatio` |
| Subsection 2.1: Theorem 1, Corollary 1, Remarks 1–4 | `Papers/arxiv_2304_04374/SingleProxy.lean` | `outcomeProxy_condPotentialOutcomeMean_bounds`, `outcomeProxy_effectOnTreated_bounds`, `outcomeProxy_marginalPotentialOutcomeMean_bounds`, `outcomeProxy_averageTreatmentEffect_bounds`, `outcomeProxyRatio_eq_one_of_condIndepGiven`, `outcomeProxyCondBounds_eq_of_condIndepGiven`, `outcomeProxyMarginalBounds_eq_gFormula_and_ipw_of_condIndepGiven`, `boundedBelowOutcomeProxy_condPotentialOutcomeMean_bounds`, `controlOutcomeProxy_condPotentialOutcomeMean_bounds`, `controlOutcomeProxy_effectOnTreated_bounds`, `multiOutcomeProxy_condPotentialOutcomeMean_bounds` |
| Subsection 2.2: Theorem 2, Corollary 2, Remarks 5–8 | `Papers/arxiv_2304_04374/TreatmentProxy.lean` | `IsTreatmentConfoundingProxy`, `IsTreatmentBridgeFunction`, `HasTreatmentBridgeFunction`, `treatmentProxy_condPotentialOutcomeMean_bounds`, `treatmentProxy_marginalPotentialOutcomeMean_bounds`, `treatmentProxy_effectOnTreated_bounds`, `treatmentProxy_averageTreatmentEffect_bounds`, `treatmentProxyCondBounds_within_support`, `treatmentProxyOutcome_eq_of_condIndepGiven`, `treatmentProxyCondBounds_eq_of_condIndepGiven`, `treatmentProxyMarginalBounds_eq_gFormula_and_ipw_of_condIndepGiven`, `controlTreatmentProxy_condPotentialOutcomeMean_bounds`, `controlTreatmentProxy_effectOnTreated_bounds`, `multiTreatmentProxy_condPotentialOutcomeMean_bounds` |
| Section 3: Assumption 6, Theorem 3 & unconfounded collapse | `Papers/arxiv_2304_04374/DoubleProxy.lean` | `IsCondIndepProxies`, `IsDoubleInvalidProxyModel`, `doubleProxy_condPotentialOutcomeMean_bounds`, `doubleProxy_effectOnTreated_bounds`, `doubleProxyRatio_eq_one_of_condIndepGiven`, `doubleProxyCondBounds_eq_of_condIndepGiven`, `doubleProxyMarginalBounds_eq_gFormula_and_ipw_of_condIndepGiven` |
| Section 4 setup & Subsection 4.1 | `Papers/arxiv_2304_04374/MediationProxy.lean` | `composedPotentialOutcome`, `mediatorOnlyPotentialOutcome`, `IsHiddenMediatorModel`, `crossPotentialOutcomeMean`, `naturalIndirectEffect`, `naturalDirectEffect`, `averageTreatmentEffect_eq_naturalIndirectEffect_add_naturalDirectEffect`, `naturalDirectEffect_eq_avgNaturalDirectEffect`, `naturalIndirectEffect_eq_avgNaturalIndirectEffect`, `averageTreatmentEffect_composed_eq_avgTotalMediationEffect`, `IsMediationPairwiseUnconfounded`, `IsMediationSequentialIgnorability`, `IsMediatorOutcomeProxy`, `IsMediatorBridgeFunction`, `HasMediatorBridgeFunction`, `mediationProxy_crossPotentialOutcomeMean_bounds`, `mediationProxy_naturalIndirectEffect_bounds`, `mediationProxy_naturalDirectEffect_bounds` |
| Subsection 4.2: hidden front-door model | `Papers/arxiv_2304_04374/FrontDoorProxy.lean` | `IsFrontDoorPairwiseUnconfounded`, `IsFrontDoorUnconfounded`, `IsFrontDoorBridgeFunction`, `HasFrontDoorBridgeFunction`, `marginalPotentialOutcomeMean_eq_frontDoorFormula`, `frontDoorProxy_marginalPotentialOutcomeMean_bounds`, `frontDoorProxy_averageTreatmentEffect_bounds` |
| Section 4 formalization notes counterexamples & 16-state noisy-proxy witnesses | `Papers/arxiv_2304_04374/HiddenMediatorWitnesses.lean` | `errata_mediation_pairwise_counterexample`, `errata_frontDoor_pairwise_counterexample`, `exists_nondegenerate_mediation_model`, `exists_nondegenerate_frontDoor_model` |
| Section 5 LogSumExp calculus & Section 6 softmax kernels | `Papers/arxiv_2304_04374/LogSumExp.lean` | `scaledLSE`, `sup'_le_scaledLSE`, `sup'_lt_scaledLSE`, `scaledLSE_le_sup'_add`, `inf'_add_log_card_div_le_scaledLSE`, `scaledLSE_le_inf'`, `scaledLSE_lt_inf'`, `tendsto_scaledLSE_atTop`, `tendsto_scaledLSE_atBot`, `pairLSE`, `bootstrapLowerEndpoint`, `bootstrapUpperEndpoint`, `bootstrapConfidenceInterval`, `logitLinearScore`, `logitLinearScore3`, `logitLinearScore4`, `logitCondKernel` |
| Section 5 Corollary 3 & bootstrap CIs | `Papers/arxiv_2304_04374/SmoothBounds.lean` | `rW`, `psiLW`, `psiUW`, `smoothOutcomeProxy_condPotentialOutcomeMean_bounds`, `tendsto_psiLW_atTop`, `tendsto_psiUW_atTop`, `bootstrapConfidenceIntervalW`, `condPotentialOutcomeMean_mem_bootstrapConfidenceIntervalW`, `rZ`, `psiLZ`, `psiUZ`, `smoothTreatmentProxy_condPotentialOutcomeMean_bounds`, `tendsto_psiLZ_atTop`, `tendsto_psiUZ_atTop`, `bootstrapConfidenceIntervalZ`, `condPotentialOutcomeMean_mem_bootstrapConfidenceIntervalZ` |
| Section 6 16-state confounded noisy-proxy witness | `Papers/arxiv_2304_04374/ConcreteModel.lean` | `SimSampleSpace`, `simMeasure`, `sim_genuine_confounding`, `sim_noisy_proxies`, `sim_averageTreatmentEffect_eq_one`, `exists_nondegenerate_singleAndDoubleProxy_model`, `sim_outcomeProxy_condPotentialOutcomeMean_bounds`, `sim_treatmentProxy_condPotentialOutcomeMean_bounds`, `sim_doubleProxy_condPotentialOutcomeMean_bounds`, `sim_smoothOutcomeProxy_condPotentialOutcomeMean_bounds`, `sim_smoothTreatmentProxy_condPotentialOutcomeMean_bounds`, `sim_strictly_informative_bounds_false` |
