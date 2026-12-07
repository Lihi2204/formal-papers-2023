# A Distributionally Robust Approach to Regret Optimal Control using the Wasserstein Distance

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Feras Al Taha, Shuhao Yan, and Eilyan Bitar**, *A Distributionally Robust Approach to Regret Optimal Control using the Wasserstein Distance* (`arXiv:2304.06783`, 2023), verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

None.

All formal mathematical definitions, equations, lemmas, theorems, and examples across Sections II–V of Feras Al Taha, Shuhao Yan, and Eilyan Bitar, *A Distributionally Robust Approach to Regret Optimal Control using the Wasserstein Distance* (`arXiv:2304.06783`, 2023), hold as stated under the paper's standing assumptions.

## Source & Attribution

- **Title**: *A Distributionally Robust Approach to Regret Optimal Control using the Wasserstein Distance*
- **Author(s)**: Feras Al Taha, Shuhao Yan, Eilyan Bitar
- **Copyright**: Copyright © 2023 Feras Al Taha, Shuhao Yan, Eilyan Bitar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.06783v2 (`arXiv:2304.06783v2`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized mathematical scope**: All mathematical definitions, equations, assumptions, theorems (Theorems 1–4), remarks, Table 1 closed-form policies/costs, and analytical examples across Sections II–V of `arXiv:2304.06783` are formalized inside `namespace Papers.arxiv_2304_06783`, supported by general Borel-center type-2 Wasserstein strong duality in `PaperLib.Optimization.WassersteinDRO.BorelDuality`. Empirical Monte Carlo quantile plots (`Fig. 1` and `Fig. 2`) in Section III-B and Section V are numerical visualizations rather than formal mathematical theorems and are outside the formal scope.

## Module Map

| Module | Paper Section | Key Declarations (`namespace Papers.arxiv_2304_06783`) |
|---|---|---|
| `Papers.arxiv_2304_06783.SystemModel` | Section II-A, II-B (`Formulation.tex`) | `ltvStateRollout`, `ltvInputMatrix`, `ltvDisturbanceMatrix`, `packStateTraj_ltvStateRollout`, `ltvDisturbanceInvMatrix`, `causalControllerSet`, `causalControllerSubmodule`, `mulVec_packDisturbanceTraj_slice`, `stateDisturbanceFeedbackEquiv` |
| `Papers.arxiv_2304_06783.Formulation` | Section II-C, II-D (`Formulation.tex`) | `controlHessian`, `posDef_controlHessian`, `quadControlCost`, `convexOn_quadControlCost_feedback`, `optimalNoncausalGain`, `optimalNoncausalControl`, `quadControlCost_eq_add_optimal`, `isMin_policy_optimalNoncausalControl`, `controllerRegret`, `regretMatrix`, `integral_controllerRegret_eq_trace_secondMoment`, `mrocOptimalValue`, `drocOptimalValue` |
| `Papers.arxiv_2304_06783.Example` | Section III (`Example.tex`) | `exampleAmbiguitySet`, `exampleRealizingMeasure_mem_exampleAmbiguitySet`, `example_expectedCost_optimalNoncausal`, `example_expectedCost_optimalCausal`, `example_expectedCost_mro`, `example_expectedCost_dro`, `example_mrocOptimalValue`, `example_drocOptimalValue`, `example_mro_expectedCost_lt_dro_of_lt_half`, `example_dro_worstCaseCost_lt_mro`, `example_dro_regret_at_neg_one_eq_four_mul_mro` |
| `Papers.arxiv_2304_06783.QuadraticDuality` | Section IV-A (`Reformulation.tex`, Thm. 1–2) | `strong_duality_wasserstein_euclidean`, `ae_inner_ne_zero_of_absolutelyContinuous`, `posDef_secondMomentMatrix_of_absolutelyContinuous`, `wassersteinMoreauEnv_quadFormEval_of_posDef`, `extendedIntegral_wassersteinMoreauEnv_quadFormEval_eq_bot_of_not_posDef`, `strong_duality_quadratic` |
| `Papers.arxiv_2304_06783.WorstCaseDistribution` | Section IV-B (`Reformulation.tex`, Thm. 3) | `worstCaseLinearMatrix`, `worstCasePushforward`, `worstCaseMultiplierEq`, `strictConvexOn_quadDualObjective`, `existsUnique_worstCaseMultiplierEq_of_maxEigenvalue_pos`, `worst_dist`, `sSup_quadForm_eq_integral_worstCasePushforward`, `wassersteinEDist_worstCasePushforward_eq`, `worst_dist_intended_domain_witness` |
| `Papers.arxiv_2304_06783.SDP` | Section IV-C, V (`Reformulation.tex` Thm. 4, `Experiments.tex`) | `mrocLMI₁`, `mrocLMI₂`, `mrocSDPFeasible`, `mrocSDPOptimalValue`, `sdp_reformulation_mroc`, `mrocOptimalValue_eq_zero_of_mem`, `randomWalkStateRollout`, `hasFiniteMoment_multivariateGaussian`, `absolutelyContinuous_multivariateGaussian`, `empiricalSecondMomentMatrix`, `secondMomentMatrix_empiricalMeasure`, `droc_strong_duality_reformulation`, `mrocOptimalValue_zero_radius`, `drocOptimalValue_zero_radius`, `drocOptimalValue_zero_radius_eq_optimal_add_mrocOptimalValue`, `mroc_sdp_intended_domain_witness` |
| `PaperLib.Optimization.WassersteinDRO.BorelDuality` | Section IV-A (`thm:strong_duality`, Thm. 1) | `Optimization.extendedIntegral`, `Optimization.wassersteinMomentBall`, `Optimization.wassersteinMoreauEnv`, `Optimization.sSup_extendedIntegral_wassersteinMomentBall_two_eq_iInf`, `Optimization.sSup_integral_wassersteinMomentBall_two_eq_sInf` |
