# Formalization of `arXiv:2309.13493`: Structure of the Probability Mass Function of the Poisson Distribution of Order $k$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the definitions, recurrences, mode and median characterizations, inequalities, and open conjectures in S. R. Mane, *"Structure of the probability mass function of the Poisson distribution of order $k$"* (`arXiv:2309.13493`).

## Source & Attribution

- **Title**: *Structure of the probability mass function of the Poisson distribution of order $k$*
- **Author(s)**: S. R. Mane
- **Copyright**: Copyright © 2023 S. R. Mane (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.13493 (`arXiv:2309.13493v1`); arXiv math.PR (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Conditional conjectures**: The paper's proposed non-asymptotic median bounds for $\lambda \in ((\ln 2)/k, 1)$ and mode lower bound for $\lambda \in (\hat\lambda_k, 2)$ are formalized as explicit `Prop` predicates (`OrderPoissonMedianLowerBoundConjecture`, `OrderPoissonMedianUpperBoundConjecture`, `OrderPoissonModeLowerBoundConjecture`) and proved as conditional two-sided bounds (`orderPoissonMedian_bounds_of_conjectures`, `orderPoissonMode_bounds_of_conjecture`).
- **Scope boundaries**: The heuristic/approximate large-$\lambda$ formulas for the median ($\lambda \ge 1$) and mode ($\lambda \ge 2$), together with numerical histogram scans for higher-order multi-peak regimes ($k \in [4, 14]$, $k \in [15, 41]$, $k \ge 42$), are outside the formal scope.

## Module & Section Correspondence

| Paper Section (`CC23_6.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`def:pmf_Poisson_order_k`, `eq:pmf_Poisson_order_k`) & Section 2 ($\kappa$) | `Papers.arxiv_2309_13493.Defs` | `kappa`, `weightTuples`, `orderPoissonScaledPmf`, `orderPoissonPmfReal`, `orderPoissonPMF`, `orderPoissonMeasure`, `hasSum_orderPoissonPmfReal`, `orderPoissonMeasure_one_eq_poissonMeasure` |
| Section 1 (Adelson compound Poisson) & Section 2 (moments, Item 1) | `Papers.arxiv_2309_13493.MomentsAndRecurrences` | `orderPoissonMeasure_eq_compoundPoissonMeasure`, `orderPoissonScaledPmf_recurrence`, `orderPoissonScaledPmf_diff_recurrence`, `orderPoissonScaledPmf_three_term_recurrence`, `orderPoissonScaledPoly`, `strictMonoOn_orderPoissonScaledPmf`, `integral_natCast_orderPoissonMeasure`, `variance_natCast_orderPoissonMeasure` |
| Section 2 ($k=1$ modes, Items 2–4) & Section 3.6 (`sec:excluded`) | `Papers.arxiv_2309_13493.ModesAndFirstDoubleMode` | `IsOrderPoissonMode`, `IsUniqueOrderPoissonMode`, `IsDoubleOrderPoissonMode`, `isOrderPoissonMode_le_floor_mean`, `orderPoissonRk`, `orderPoissonScaledPmf_strictMonoOn_Icc`, `orderPoissonScaledPmf_k_gt_succ`, `not_isOrderPoissonMode_one`, `not_isOrderPoissonMode_succ_order` |
| Section 2 (`prop:upbound_hatmk`, `prop:lowbound_hatlam`, `eq:ineq_hatlam_rk1`, `eq:newboundmodezero`) | `Papers.arxiv_2309_13493.FirstDoubleMode` | `scaledPmfMaxPos`, `firstDoubleModeRate`, `firstDoubleModeLoc`, `firstDoubleModeLoc_le_kappa_mul`, `firstDoubleModeLoc_bounds`, `firstDoubleModeRate_ge_two_div_succ`, `firstDoubleModeRate_bounds`, `isUniqueOrderPoissonMode_zero_of_lt_two_div_succ`, `firstDoubleModeLoc_two`, `firstDoubleModeRate_two` |
| Section 2 (median definition & zero-median Remark/Proof) & Section 4 (`sec:median`) | `Papers.arxiv_2309_13493.MedianAndZeroMode` | `orderPoissonCdf`, `orderPoissonMedian`, `orderPoissonMedian_eq_zero_iff`, `log_two_div_lt_two_div_succ`, `isUniqueOrderPoissonMode_zero_of_median_eq_zero`, `half_succ_mul_log_two_gt_floor`, `OrderPoissonMedianLowerBoundConjecture`, `OrderPoissonMedianUpperBoundConjecture`, `not_forall_orderPoissonMedian_le_floor_sub_shift` |
| Section 3.2/3.5 ($k=2$ second double mode), Section 3.6 (mode jump), Section 5 (`sec:mode`) | `Papers.arxiv_2309_13493.ModeStructureAndBounds` | `firstDoubleMode_jump_ge_order`, `exists_secondDoubleMode_two`, `isUniqueOrderPoissonMode_two_four_thirds`, `OrderPoissonModeLowerBoundConjecture`, `orderPoissonMode_bounds_of_conjecture`, `not_forall_orderPoissonMode_le_floor_sub_shift`, `orderPoissonStdDev_div_kappa_eq`, `orderPoissonStdDev_div_kappa_strictAnti`, `asymptoticMeanModeDiff_div_kappa_le` |
| Umbrella export | `Papers.arxiv_2309_13493` | Re-exports all six submodules above |
