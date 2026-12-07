# Personalised Decision-Making without Counterfactuals (`arXiv:2301.11976v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

1. **Section 4.2 (`analysis2.tex`, line 223, `arXiv:2301.11976v2`)**:
   - **Compiled source statement**: Following the covariate-adjusted Fréchet bound for $\xi$ in
     Section 4.2, line 223 writes $\rho = 1 - \sum_s \rho(l) \times \Pr(L = l)$ alongside
     $\tau = \sum_s \tau(l) \times \Pr(L = l)$ (line 222).
   - **Note**: By the definition $\rho := p + q - 1 = \Pr(Y = 1 \mid X \leftarrow 1) - \Pr(Y = 0 \mid X \leftarrow 0)$
     in Section 4.1 (`analysis2.tex`, line 55) and the conditional definition of $\rho(l)$ in
     Section 4.2 (`analysis2.tex`, line 197), the law of total probability over $L$ gives
     $\rho = \sum_l \rho(l) \Pr(L = l)$ without the leading `$1 -$` (the `$1 -$` belongs to the
     upper bound $U = 1 - \sum_l |\rho(l)| \Pr(L = l)$ in Section 4.2). For instance, in the
     paper's parameter regime $\rho = -0.30$ (Examples 1–4),
     $\sum_l \rho(l) \Pr(L = l) = -0.30 = \rho$, whereas
     $1 - \sum_l \rho(l) \Pr(L = l) = 1.30 \neq \rho$.
   - **Lean counterexample & amended theorem**:
     - Counterexample: `Papers.arxiv_2301_11976.errata_analysis_line187_rho_counterexample` in
       `Papers/arxiv_2301_11976/FrechetBounds.lean`.
     - Amended statement: `Papers.arxiv_2301_11976.sum_condRho_mul_marginal_eq_rhoParam` in
       `Papers/arxiv_2301_11976/FrechetBounds.lean`.

2. **Section 6, Example 2 (`ex2.tex`, line 28, `arXiv:2301.11976v2`)**:
   - **Compiled source statement**: In Example 2, applying the fourth formula of Section 4.5
     ($\Pr(X^* = 0) \times \rho(0) = \Pr(Y = 1 \mid X \leftarrow 1) - K$) to Table 2, line 28
     displays `$0.3 \times \rho(0) = 0.11$`.
   - **Note**: In Example 2, $\Pr(Y = 1 \mid X \leftarrow 1) = 0.49$ and
     $K = \Pr(Y = 1, X = 1) + \Pr(Y = 0, X = 0) = 0.19 + 0.09 = 0.28$, so
     $0.3 \times \rho(0) = 0.49 - 0.28 = 0.21$ (giving $\rho(0) = 0.7$, which is the value used by
     the paper's subsequent calculations $\mathrm{PB}_+(0) = \frac{1}{2}(1 - |\rho(0)| + \tau(0))
     = 0.3$ and $\mathrm{PB} = 0.28$ in lines 39–48).
   - **Lean counterexample & amended theorem**:
     - Both $w_0 \rho(0) = 21/100$ and $w_0 \rho(0) \neq 11/100$ are proved in
       `Papers.arxiv_2301_11976.example2_females_complete_analysis` in
       `Papers/arxiv_2301_11976/IntentionToTreat.lean`.

3. **Manuscript v2 terminology and numbering note**:
   - In `arXiv:2301.11976v2`, the binary covariate $X^*$ is called the *preferred treatment* (PT)
     rather than *intention to treat* (ITT) as in v1 (see Section 4.3, `analysis2.tex`), and the
     main identification theorem and consistency-constraint remark compile as Theorem 3 and
     Remark 4 (numbered Theorem 1 and Remark 3 in v1). The Lean module filename
     `IntentionToTreat.lean` and declaration names such as `IsITTCombinedModel`,
     `dawid_theorem1_identification`, and `dawid_remark3_consistency_constraint` retain their
     original identifiers while formalizing the corresponding v2 statements verbatim.

## Source & Attribution

- **Title**: *Personalised Decision-Making without Counterfactuals*
- **Author(s)**: A. Philip Dawid, Stephen Senn
- **Copyright**: Copyright © 2025 A. Philip Dawid, Stephen Senn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.11976 (`arXiv:2301.11976v2`); arXiv stat.ME (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical definitions, equations, Remarks 1, 2, and 4, Theorem 3,
Corollary 1, Section 4.1.2, Section 7, and Examples 1–4 of `arXiv:2301.11976v2` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), stated on canonical `MeasureTheory.Measure`,
`ProbabilityTheory.cond`, `ProbabilityTheory.individualEffect`,
`ProbabilityTheory.avgTreatmentEffect`, `Matrix`, `Finset`, and `tsum` (`Countable`) carriers
inside `namespace Papers.arxiv_2301_11976`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2301.11976v2`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 1, Section 3.1, Example 1 | `Papers/arxiv_2301_11976/DecisionTheory.lean` | `interventionalProb`, `condInterventionalProb`, `condRecoveryProb`, `cate`, `ate`, `treat_iff_cate_pos`, `condExpectedUtility`, `condExpectedUtility_binary_eq`, `condExpectedUtility_gt_iff_cate_pos`, `policyCondRecovery`, `dtPolicy`, `policyCondRecovery_le_dtPolicy`, `policyCondRecovery_lt_dtPolicy_of_ne`, `populationRecoveryRate_le_dtPolicy`, `example1_simple_cate_and_optimality` |
| Section 3.3 (Missing information) | `Papers/arxiv_2301_11976/DecisionTheory.lean` | `sum_condInterventionalProb_mul_marginal`, `sum_condRecoveryProb_mul_marginal_eq_unconditional`, `sum_cate_mul_marginal_eq_ate` |
| Section 3.2 (Unit selection) | `Papers/arxiv_2301_11976/DecisionTheory.lean` | `expectedRecoveries`, `expectedRecoveries_eq_sum_add_sum_cate`, `expectedRecoveries_le_iff_sum_cate_le`, `expectedRecoveries_le_filter_cate_pos`, `expectedRecoveries_le_of_cate_priority` |
| Section 2.1, Section 2.2, Section 3.3.1, Section 5.5, Section 8.1 | `Papers/arxiv_2301_11976/DecisionTheory.lean` | `potentialOutcomeReal`, `iteEffect`, `iteEffect_mem_three_values`, `iteEffect_eq_one_iff`, `iteEffect_eq_neg_one_iff`, `iteEffect_eq_zero_iff`, `IsPotentialOutcomeConsistent`, `condRecoveryProb_eq_integral_potentialOutcomeReal`, `cate_eq_integral_iteEffect`, `deterministic_potentialOutcome_cate_eq_iteEffect`, `probBenefit`, `probHarm`, `probBenefit_sub_probHarm_eq_avgTreatmentEffect`, `sum_potentialOutcome_strata_ite_eq_sub`, `exists_isPotentialOutcomeConsistent_witness`, `populationRecoveryRate_lt_dtPolicy_of_ne`, `dtPolicy_eq_of_cate_sign_equiv`, `expectedRecoveries_le_of_study_cate_order_equiv` |
| Section 4.1, Table 1, Remark 1, Section 4.1.1, Section 4.1.2 (Biased data) | `Papers/arxiv_2301_11976/FrechetBounds.lean` | `tauParam`, `rhoParam`, `rhoParam_eq_add_sub_one`, `transitionMatrix`, `transitionMatrix_eq_interventionalProb`, `transitionMatrix_nonneg_iff`, `abs_tau_add_abs_rho_eq_one_iff_exists_transitionMatrix_eq_zero`, `jointOutcomeTable`, `slackXi`, `measureReal_potentialOutcome_pair_eq_jointOutcomeTable`, `jointOutcomeTable_nonneg_iff`, `slackXi_bounds`, `frechetInterval_singleton_iff_degenerate`, `joint_prob_eq_zero_of_marginal_eq_zero`, `pbLower`, `pbUpper`, `phLower`, `phUpper`, `pbLower_eq_max`, `pbUpper_eq_min`, `probBenefit_and_probHarm_bounds`, `example1_benefit_and_harm_bounds`, `biased_data_unknown_rho_bounds`, `biased_data_unknown_rho_sharpness`, `biased_data_probBenefit_and_probHarm_bounds`, `example1_biased_data_bounds` |
| Section 4.2, Remark 2, Section 4.2.1 | `Papers/arxiv_2301_11976/FrechetBounds.lean` | `covLowerBound`, `covUpperBound`, `covLowerBound_le_sum_xi_and_le_covUpperBound`, `sum_condRho_mul_marginal_eq_rhoParam`, `errata_analysis_line187_rho_counterexample`, `covBounds_subset_unconditional_bounds`, `covBounds_strict_subset_of_sign_heterogeneity`, `cov_probBenefit_bounds_eq_sum_stratum_bounds`, `covBounds_eq_iff_forall_stratum_degenerate`, `IsObservationalSufficientCovariate`, `observational_identifies_stratum_tau_and_rho`, `exists_isObservationalSufficientCovariate_witness`, `measure_covariate_slackXi_and_probBenefit_bounds` |
| Section 4.3 (Preferred treatment, PT), Section 4.4 (Theorem 3, Corollary 1, Remark 4), Section 4.5, Section 6 (Examples 2–4), Section 7 (Another approach), Section 8.2 | `Papers/arxiv_2301_11976/IntentionToTreat.lean` | `IsITTCombinedModel`, `dawid_theorem1_diagonal`, `dawid_theorem1_law_of_total_prob_zero`, `dawid_theorem1_law_of_total_prob_one`, `dawid_theorem1_identification`, `dawid_corollary1_joint_identification`, `dawid_remark3_consistency_constraint`, `section7_2_itt_marginal_mismatch_breaks_eq10`, `ittConcordanceK`, `ittLowerBoundL`, `ittUpperBoundU`, `section5_5_itt_stratum_tau_rho_and_bounds`, `section5_5_point_identification_iff_eq18_and_eq19`, `measure_section5_5_itt_stratum_identities`, `example2_females_complete_analysis`, `example3_males_complete_analysis`, `example4_non_point_identified_analysis`, `exists_isITTCombinedModel_example2_witness`, `section7_pt_dt_policy_optimal`, `section7_example2_and_example3_pt_optimal`, `section7_example4_pt_conditioned_probs` |
