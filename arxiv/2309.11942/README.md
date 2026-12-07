# *On the Probability of Immunity* (`arXiv:2309.11942v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jose M. Peña, *On the Probability of Immunity* (`arXiv:2309.11942v2`), covering all definitions, algebraic identities, bounds, causal-mediation distribution equivalence, sensitivity analysis (both discrete categorical and general measurable/continuous confounders and mediators), worked examples, and Figure 1 characterizations under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with minor boundary and quantifier-scope repairs and counterexamples documented in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *On the Probability of Immunity*
- **Author(s)**: Jose M. Peña
- **Copyright**: Copyright © 2023 Jose M. Peña (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.11942 (`arXiv:2309.11942v2`); arXiv stat.ME (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical shared carriers**: Built on `Mathlib` probability and conditional expectation (`IndepFun`, `CondIndep`, `CondIndepFun`, `IsMarkovKernel`, `Measure.compProd`, `Measure.rnDeriv`, `essSup`, `essInf`) together with shared causal-inference modules in `PaperLib.Statistics.Causal.{PotentialOutcome,Mediation,Intervention,DSeparation}` (`realizedOutcome`, `avgTreatmentEffect`, `IsUnconfounded`, `naturalIndirectEffect`, `avgNaturalIndirectEffect`, `frontdoorMeasure`, `latentFrontdoorLaw`, `backdoorMeasure`, `IsBayesianInverse`, `Digraph`, `Digraph.IsAcyclic`).
- **Discrete categorical and continuous/general measurable settings**: In Section 3 (`IndirectMediation.lean`) and Section 4 (`Sensitivity.lean`), results are formalized both for finite discrete confounder and mediator alphabets (`[Fintype 𝒰]` / `[Finite 𝒰]` and `[Fintype 𝒵]`, matching the categorical-variable main derivation) and for general measurable (including continuous) confounder and mediator spaces (`main.tex:357` footnote 2): Markov-kernel $G \leftrightarrow H$ distribution equivalence and measure-theoretic front-door / $G$-adjustment identities (`exists_hMeasure_of_gMeasure`, `exists_gMeasure_of_hMeasure`, `q_interventional_eq_frontdoorMeasure`, `gAdjustmentMeasure_eq_frontdoorMeasure`, `interventionalIndirectEffectMeas`), Radon–Nikodym conditional outcome probabilities (`saCondProbU`), essential-infimum/supremum sensitivity bounds (`saEssMinY`, `saEssMaxY`, `saImmunity_ess_bounds_of_condIndepFun`), finite-discrete equivalence bridges (`saEssMinY_eq_saMinY`, `saEssMaxY_eq_saMaxY`), an explicit atomless continuous-confounder witness (`sensitivity_continuous_confounder_witness`), and marginal conditional unconfoundedness $X \perp Y_a \mid U$ (`CondIndepFun` / `X ⟂ᵢ[U, hU; μ] Y a`, matching `main.tex:367`).
- **Minor statement discrepancies (repaired)**: Two strict-vs-non-strict boundary and equivalence discrepancies in Section 4 (`main.tex:427` and `main.tex:437`) and decimal-rounding differences in Sections 2.3 and 4.1 are disproved on valid probability models and paired with sharp repaired theorems; see [Formalization Notes](#formalization-notes).

## Module Map

All declarations live in `namespace Papers.arxiv_2309_11942` across the standalone leaf modules below.

| Module | Lines | Source Coverage (`main.tex`) |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2309_11942/Defs.lean) | 674 | Section 1 (`main.tex:67-88`): principal strata, observational/interventional probabilities, Eqs. (1)–(3) |
| [`NonImmunity.lean`](Papers/arxiv_2309_11942/NonImmunity.lean) | 845 | Sections 2, 2.1, 2.2 & 5 (`main.tex:89-187, 461`): Eqs. (4)–(9), harm swap, and `p(doom)` duality |
| [`IndirectMediation.lean`](Papers/arxiv_2309_11942/IndirectMediation.lean) | 1045 | Section 3 first half (`main.tex:237-297`): mediation DAG, `NIE`/`IIE`/`PIIE`, `NIE = IIE`, graphs $G$ and $H$ equivalence (discrete and general measurable), front-door formula, $G$-adjustment, and `TE` as association |
| [`IndirectImmunity.lean`](Papers/arxiv_2309_11942/IndirectImmunity.lean) | 531 | Sections 3 second half & 5 (`main.tex:299-317, 461`): indirect `IB`/`IH`, Eqs. (10)–(11), $\epsilon$-bounds, `p(harm)` extension, and 16-point joint witness |
| [`Sensitivity.lean`](Papers/arxiv_2309_11942/Sensitivity.lean) | 1488 | Section 4 (`main.tex:342-445`): marginal unconfoundedness, discrete and continuous sensitivity bounds (Eq. (12)), possible regions (Eq. (13)), sharp informative regions, non-vacuity witness, and `main.tex:427`/`437` counterexamples |
| [`Examples.lean`](Papers/arxiv_2309_11942/Examples.lean) | 1466 | Sections 2.3, 3.1, 4.1 & Figure 1 (`main.tex:188-236, 318-341, 439-458`): Examples 1–2, Pearl (2012) Example 3.1, Section 4.1 epidemiological example, Figure 1 (`LB.png`, `UB.png`), continuous-confounder witness, and rounding checks |

## Key Formalized Results

- **Section 1 (Principal strata & RCT relations, [`Defs.lean`](Papers/arxiv_2309_11942/Defs.lean))**: Partition identities (`immuneSet`, `doomedSet`, `benefitedSet`, `harmedSet`), `probYx_eq_probImmunity_add_probBenefit` (Eq. (2)), `probYxp_eq_probImmunity_add_probHarm` (Eq. (3)), `ate_eq_probBenefit_sub_probHarm` (Eq. (1)), `ate_eq_avgTreatmentEffect_indicator`, and `probImmunity_eq_zero_of_probYxp_eq_zero`.
- **Section 2 & Section 5 duality ([`NonImmunity.lean`](Papers/arxiv_2309_11942/NonImmunity.lean))**:
  - Tian–Pearl bounds `tianPearlBenefitLower_le_probBenefit` and `probBenefit_le_tianPearlBenefitUpper` (Eq. (4)), and derived immunity bounds `immunityLower_le_probImmunity`, `probImmunity_le_immunityUpper` (Eq. (5)).
  - Zero-immunity and $\epsilon$-bounded immunity criteria (`NonImmunitySufficient`, `NonImmunityNecessary`, `EpsImmunitySufficient`, `EpsImmunityNecessary`, Eqs. (6)–(8)).
  - Tightened $\epsilon$-bounds `epsBenefitLower_le_probBenefit` (Eq. (9)), exact tightening equivalence `tianPearlBenefitLower_lt_epsBenefitLower_iff_lt_immunityUpper` (showing tightening occurs iff $\epsilon < \text{immunityUpper}$, which entails $\epsilon < \min(p(y_{x'}), p(y))$), and validity equivalence `epsBenefitLower_le_tianPearlBenefitUpper_iff`.
  - Dual bounds for $p(\text{harm})$ via `swapTreatment`/`swapObsX` and Section 5 `p(doom)` duality (`doomLower`, `doomUpper`, `NonDoom*`, `EpsDoom*`, `doomEpsHarmLower_le_probHarm`).
- **Section 3 (Indirect benefit, harm, and mediation, [`IndirectMediation.lean`](Papers/arxiv_2309_11942/IndirectMediation.lean), [`IndirectImmunity.lean`](Papers/arxiv_2309_11942/IndirectImmunity.lean))**:
  - Original mediation DAG `originalMediationDigraph`, literature measures `naturalIndirectEffectExp` (aligned with `avgNaturalIndirectEffect`), `interventionalIndirectEffect`, `interventionalIndirectEffectMeas` (with general-to-finite bridge `interventionalIndirectEffectMeas_eq_interventionalIndirectEffect`), `popInterventionIndirectEffect`, and VanderWeele et al.'s identity `nie_eq_iie`.
  - Acyclic DAGs `mediatedGraphG` ($G$, empty back-door adjustment set via `mediatedGraphG_isBackDoorSet_empty`) and `frontdoorGraphH` ($H$), bidirectional distribution equivalence on discrete (`exists_hFactorization_of_gFactorization`, `exists_gFactorization_of_hFactorization`) and general measurable spaces (`exists_hMeasure_of_gMeasure`, `exists_gMeasure_of_hMeasure`), Bayesian inverse verification `isBayesianInverse_discrete`, front-door identification (`q_interventional_eq_frontdoorProb`, `q_interventional_eq_frontdoorMeasure`), $G$-adjustment (`gAdjustment_eq_frontdoorProb`, `gAdjustment_sub_eq_frontdoorProb_sub`, `gAdjustmentMeasure_eq_frontdoorMeasure`), and `totalEffect_g_eq_association` (and `_of_gFactorization`).
  - Indirect non-immunity and $\epsilon$-immunity conditions (`indirect_nonImmunity_sufficient` / Eq. (10), `indirect_nonImmunity_necessary` / Eq. (11), `indirect_eps_benefit_bounds`, `indirect_eps_harm_bounds`), Section 5 indirect `p(harm)` extension (`indirectHarm_bounds`, `indirect_monotonicity_*`, `indirectBenefit_bounds_of_eps_harm`), and 16-point joint witness `exists_frontdoor_mediation_witness`.
- **Section 4 (Sensitivity analysis under unmeasured confounding, [`Sensitivity.lean`](Papers/arxiv_2309_11942/Sensitivity.lean))**:
  - Counterfactual decomposition (`probYx_eq_condProb_mul_add`, `probYxp_eq_condProb_mul_add`), marginal conditional unconfoundedness bridges (`condIndepFun_of_isUnconfounded`, `condEventProb_Y_eq_condEventProb_Yobs_of_condIndepFun`, `saImmunity_bounds_of_condIndepFun`), and discrete sensitivity bounds (`saImmunityLower_le_probImmunity`, `probImmunity_le_saImmunityUpper`, `saImmunity_bounds_of_isUnconfounded` / Eq. (12), `saMinY_le_condProb_le_saMaxY` / Eq. (13)).
  - General measurable / continuous confounder sensitivity analysis (`saCondProbU`, `saEssMinY`, `saEssMaxY`, `saEssMinY_le_condProb_le_saEssMaxY`, `saEssMinY_le_condProb_Y_of_condIndepFun`, `condProb_Y_le_saEssMaxY_of_condIndepFun`, `saImmunity_ess_bounds_of_condIndepFun`) and finite-discrete equivalence bridges (`map_restrict_absolutelyContinuous_of_pos`, `saEssMinY_eq_saMinY`, `saEssMaxY_eq_saMaxY`).
  - Sharp repaired informative regions (`saImmunityLower_pos_iff_condProb`, `saImmunityUpper_lt_probObsY_iff_possibleRegion`, `exists_saImmunityUpper_lt_probObsY_iff`), non-vacuity witness `sensitivity_nonvacuity_witness`, and explicit counterexamples (`refute_lower_informative_region_boundary`, `refute_upper_informative_eq_possible_region`, `refute_upper_always_informative`).
- **Worked Examples & Figure 1 ([`Examples.lean`](Papers/arxiv_2309_11942/Examples.lean))**:
  - Exact DGM probability spaces and rounded-table verification for Section 2.3 Examples 1 and 2 (`ex1_dgm`, `ex1_rounded_observational`, `ex2_dgm`, `ex2_rounded_observational`).
  - Pearl (2012) mediation example (`ex3_pearl2012`), proving failure of Eq. (6), satisfaction of Eq. (7) for the existing drug, and failure of both Eq. (10) and Eq. (11) for the planned drug.
  - Epidemiological example in Section 4.1 (`exSa_dgm`, `exSa_rough_sensitivity_bounds`), exact analytical characterizations of Figure 1 (`LB.png` via `exSa_figBounds_lower`, `UB.png` via `exSa_figBounds_upper`), and atomless continuous-confounder witness (`sensitivity_continuous_confounder_witness` on `ℝ × Bool × Bool`).

## Formalization Notes

All items below concern minor, repairable discrepancies (boundary inequalities, quantifier scope in informative-region criteria, and decimal rounding in illustrative tables) in `main.tex` (`arXiv:2309.11942v2`). Every item is paired with a standard-Lean-axioms counterexample or exact verification theorem and a sharp repaired theorem in `Papers/arxiv_2309_11942/`.

---

### 1. Swapped Strict/Non-Strict Endpoint Inequalities in Lower Informative Region (`main.tex:427`)

- **Compiled source statement (`main.tex:421-428`)**:
  After stating that `saImmunityLower > 0` iff $0 < p(x') m_x - p(x', y')$ or $0 < p(x) m_{x'} - p(x, y')$, the text writes the informative regions for $m_x$ and $m_{x'}$ as
  $$p(y' \mid x') < m_x \le p(y \mid x) \qquad\text{and}\qquad p(y' \mid x) \le m_{x'} < p(y \mid x').$$
- **Discrepancy**:
  When $p(x) > 0$, rearranging $0 < p(x) m_{x'} - p(x, y')$ gives the strict lower inequality $p(y' \mid x) < m_{x'}$, while the upper bound from Eq. (13) is the non-strict inequality $m_{x'} \le p(y \mid x')$ — symmetric with the $m_x$ interval at `main.tex:423`. Thus the `<` and `\le` symbols are swapped in the displayed interval for $m_{x'}$:
  1. At the left endpoint $m_{x'} = p(y' \mid x)$ (with $m_x = 0$), the term $p(x) m_{x'} - p(x, y')$ vanishes, so `saImmunityLower = 0` (non-informative), provided $p(y' \mid x) < p(y \mid x')$.
  2. At the right endpoint $m_{x'} = p(y \mid x')$ (when $p(y' \mid x) < p(y \mid x')$), the literal interval excludes $m_{x'}$ even though $p(x) m_{x'} - p(x, y') > 0$ makes `saImmunityLower > 0` (consistent with the right-closed vertical axis $[0, 59/95]$ of `LB.png` in Figure 1).
- **Lean disproof & sharp repair**:
  - Counterexample (`Sensitivity.lean`): `Papers.arxiv_2309_11942.refute_lower_informative_region_boundary` constructs an explicit unconfounded discrete model (`μ1` on `Bool × Bool × Bool`) with full positivity where $p(y' \mid x) < p(y \mid x')$, verifying both that `saImmunityLower = 0` at $(0, p(y' \mid x))$ and that `0 < saImmunityLower` at $(0, p(y \mid x'))$ (`saImmunityLower_eq_zero_at_left_endpoint`, `saImmunityLower_pos_at_right_endpoint`).
  - Sharp repair (`Sensitivity.lean`): `Papers.arxiv_2309_11942.saImmunityLower_pos_iff_condProb` proves that for $(m_x, m_{x'}) \in [0, p(y \mid x)] \times [0, p(y \mid x')]$, `0 < saImmunityLower` holds iff
    $$p(y' \mid x') < m_x \le p(y \mid x) \quad\lor\quad p(y' \mid x) < m_{x'} \le p(y \mid x').$$

---

### 2. Upper-Bound Informative Condition and Coincidence with the Possible Region (`main.tex:437`)

- **Compiled source statement (`main.tex:429-437`)**:
  The text states that `saImmunityUpper < p(y)` holds iff $p(x, y) + p(x') M_x < p(y)$ or $p(x', y) + p(x) M_{x'} < p(y)$, and then writes:
  > "which occurs if and only if $p(y|x) < p(y|x')$ or $p(y|x') < p(y|x)$. Therefore, our upper bound is always informative, and thus the informative regions for $M_x$ and $M_{x'}$ coincide with their possible regions."
- **Discrepancy**:
  Three related slips occur here:
  1. **Pointwise vs. existential equivalence**: For given sensitivity parameters $(M_x, M_{x'})$ in the possible region $[p(y \mid x), 1] \times [p(y \mid x'), 1]$, `saImmunityUpper < p(y)` holds iff $M_x < p(y \mid x')$ or $M_{x'} < p(y \mid x)$ (`saImmunityUpper_lt_probObsY_iff_condProb`), which is equivalent to $p(y \mid x) \ne p(y \mid x')$ only after quantifying existentially over $(M_x, M_{x'})$ in the possible region (`exists_saImmunityUpper_lt_probObsY_iff`). At $(M_x, M_{x'}) = (1, 1)$, one always has `saImmunityUpper = p(y)` even when $p(y \mid x) \ne p(y \mid x')$ (`saImmunityUpper_one_one_eq_probObsY`).
  2. **Non-informative subset of the possible region**: Even in the paper's own Section 4.1 example (`main.tex:449-457`, Figure 1 `UB.png`), where $p(y \mid x) = 5/6$ and $p(y \mid x') = 59/95$, the top strip $(M_x, M_{x'}) \in [5/6, 1] \times [5/6, 1]$ inside the possible region $[5/6, 1] \times [59/95, 1]$ satisfies `saImmunityUpper = p(y) = 0.672` identically (`exSa_figBounds_upper`), matching the flat dark-red upper plateau visible in `UB.png`.
  3. **Equal conditional probabilities**: When $p(y \mid x) = p(y \mid x')$, neither $p(y \mid x) < p(y \mid x')$ nor $p(y \mid x') < p(y \mid x)$ holds, and `saImmunityUpper = p(y)` everywhere on the possible region (`saImmunityUpper_eq_probObsY_of_condProb_eq`), so the upper bound is not always informative.
- **Lean disproofs & sharp repairs**:
  - Counterexamples (`Sensitivity.lean`):
    - `Papers.arxiv_2309_11942.refute_upper_informative_eq_possible_region`: witnesses an unconfounded model with $p(y \mid x) \ne p(y \mid x')$ and $(M_x, M_{x'}) = (1, 1)$ in the possible region where `saImmunityUpper = p(y)`.
    - `Papers.arxiv_2309_11942.refute_upper_always_informative`: witnesses an unconfounded model with $p(y \mid x) = p(y \mid x') = 1/2$ where `saImmunityUpper = p(y)` for every $(M_x, M_{x'})$ in the possible region.
  - Sharp repairs (`Sensitivity.lean` & `Examples.lean`):
    - `Papers.arxiv_2309_11942.saImmunityUpper_lt_probObsY_iff_condProb` and `Papers.arxiv_2309_11942.saImmunityUpper_lt_probObsY_iff_possibleRegion` give the exact pointwise informative region $p(y \mid x) \le M_x < p(y \mid x') \lor p(y \mid x') \le M_{x'} < p(y \mid x)$.
    - `Papers.arxiv_2309_11942.exists_saImmunityUpper_lt_probObsY_iff` gives the exact existential equivalence to $p(y \mid x) \ne p(y \mid x')$.
    - `Papers.arxiv_2309_11942.exSa_figBounds_upper` proves the exact `UB.png` characterization `saImmunityUpper < 672/1000 ↔ M_{x'} < 5/6` on $[5/6, 1] \times [59/95, 1]$.

---

### 3. Display-Rounding Notes in Worked Numerical Examples (`main.tex:208-211, 224-235, 457`)

These are minor rounding artifacts from computing the reported bounds directly from the unrounded DGM while displaying rounded observational tables in the text:

1. **Section 2.3, Example 1 (`main.tex:208-211`)**:
   - The DGM yields exact observational probabilities $(p(x,y), p(x,y'), p(x',y), p(x',y')) = (0.495, 0.195, 0.199, 0.111)$ and $p(y) = 0.694$, giving unrounded Tian–Pearl bounds $[0.45, 0.606]$ (`ex1_dgm`, where `0.606` rounds to `0.61` as printed at `main.tex:211`).
   - Substituting the displayed 1-decimal rounded table $(0.5, 0.2, 0.2, 0.1)$ into Eq. (4) gives upper bound `0.60` (`ex1_rounded_observational`), while the lower bound `0.45`, `EpsImmunityNecessary` at $\epsilon = 0.25$, and tightened lower bound `0.51` remain unchanged.
2. **Section 2.3, Example 2 (`main.tex:224-225, 235`)**:
   - The DGM yields exact observational probabilities $(0.084, 0.196, 0.252, 0.468)$ and $p(y) = 0.336$, giving exact Eq. (5) bounds $[0, 0.336]$ (printed as $[0, 0.34]$) and Eq. (4) bounds $[0.144, 0.48]$ (printed as $[0.14, 0.48]$; `ex2_dgm`).
   - Substituting the displayed 2-decimal rounded table $(0.08, 0.20, 0.25, 0.47)$ yields `[0, 0.33]` for Eq. (5) and `[0.15, 0.48]` for Eq. (4) (`ex2_rounded_observational`).
3. **Section 4.1, Example (`main.tex:457`)**:
   - The exact observational-only upper bound in Section 4.1 is $p(y) = 0.672$, printed rounded to two decimals as `0.67` (`exSa_dgm`).
