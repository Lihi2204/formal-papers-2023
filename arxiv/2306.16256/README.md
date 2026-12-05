# The interdependence between hospital choice and waiting time -- with a case study in urban China (`arXiv:2306.16256v1`)

## Source & Attribution

- **Title**: *The interdependence between hospital choice and waiting time -- with a case study in urban China*
- **Author(s)**: Joris van de Klundert, Roberto Cominetti, Yun Liu, Qingxia Kong
- **Copyright**: Copyright © 2023 Joris van de Klundert, Roberto Cominetti, Yun Liu, Qingxia Kong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.16256 (`arXiv:2306.16256v1`); arXiv math.OC (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

Lean 4 formalization of all mathematical definitions, propositions, theorems, and proofs in `choiceandwaiting.tex` (`arXiv:2306.16256v1`, up to `\end{document}`), formalized inside `namespace Papers.arxiv_2306_16256`.

## Module Map

### Reusable Discrete-Choice Foundations (`PaperLib`)

- `PaperLib.Probability.Decision.DiscreteChoice.Surplus`: additive random utility expected surplus $\mathbb{E}[\max_j (u_j + \varepsilon_j)]$, convexity, Lipschitz continuity, recession limit, tie-free condition, and Williams–Daly–Zachary $C^1$ gradient theorem ($\partial \mathbb{E}[U]/\partial u_i = \mathbb{P}(U_i \ge U_j\ \forall j) = \mathbb{P}(U_i > U_j\ \forall j)$).
- `PaperLib.Probability.Decision.DiscreteChoice.Logit`: centered Gumbel law $\mathrm{Gumbel}(-\gamma/\beta, 1/\beta)$, shifted-Gumbel maximum identity, log-sum-exp expected surplus, and multinomial logit softmax choice probabilities.

### Paper Formalization (`Papers.arxiv_2306_16256`)

- [Papers/arxiv_2306_16256.lean](Papers/arxiv_2306_16256/): root umbrella re-exporting all five paper modules.
- [Papers/arxiv_2306_16256/RandomUtility.lean](Papers/arxiv_2306_16256/RandomUtility.lean): linear-in-waiting-time deterministic utilities with and without an opt-out alternative (`waitUtilityWithOptOut`, `waitUtilityNoOptOut`), **Theorem 1** (`theorem_1_surplus_convex_smooth`, `theorem_1_of_absolutelyContinuous`, `theorem_1_of_pairwise_indepFun_noAtoms`, `theorem_1_zero_mean`), exact recession limits, and the bounded-noise zero-choice-probability criterion with an explicit `Fin 2` centered-uniform witness.
- [Papers/arxiv_2306_16256/DelayInverse.lean](Papers/arxiv_2306_16256/DelayInverse.lean): delay-map regularity `IsDelayMap` on `[0, xBar)` for finite or infinite saturation capacity `xBar : WithTop ℝ≥0`, continuous strictly increasing negative extension `delayExt`, global inverse `delayInv`, strictly convex $C^1$ antiderivative potential `delayPotential` ($H_i(w_i) = \int_{w_i^0}^{w_i} \theta_i^{-1}(z)\,dz$), and exact directional recession limits.
- [Papers/arxiv_2306_16256/Equilibrium.lean](Papers/arxiv_2306_16256/Equilibrium.lean): coupled choice-and-waiting-time equilibrium systems with opt-out (`IsEquilibriumWithOptOut`) and without opt-out (`IsEquilibriumNoOptOut`), reduced waiting-time systems, boundary zero-flow remark (`remark_nonneg_flow_and_wait`, `remark_zero_flow_of_choiceProb_eq_zero`), coercivity of proper continuous convex functions with strictly positive recession function (`existsUnique_isMinOn_of_recessionFun_pos`), **Theorem 2** (`theorem_2_equilibrium_withOptOut`), non-saturation condition (`NonSaturation`), and **Theorem 3** (`theorem_3_equilibrium_noOptOut`).
- [Papers/arxiv_2306_16256/Examples.lean](Papers/arxiv_2306_16256/Examples.lean): **Example 1** Multinomial Logit specialization (`mnlSurplusWithOptOut`, `mnlChoiceProbWithOptOut`, `theorem_2_mnl_equilibrium`, `theorem_3_mnl_equilibrium`), **Example 2** `M/M/1` (`mm1Wait`, `isDelayMap_mm1`, `delayInv_mm1_eq`) and `M/M/s` Erlang-C (`erlangCWaitRatio`, `mmsWait`, `isDelayMap_mms`) queuing delay functions, and exact rational equilibrium witnesses (`fin1_mnl_mm1_equilibrium_witness`, `remark_zero_flow_boundary_witness`, `fin2_noOptOut_symmetric_equilibrium_witness`).
- [Papers/arxiv_2306_16256/CaseStudy.lean](Papers/arxiv_2306_16256/CaseStudy.lean): Section 3 urban China (Shanghai) three-level facility (`FacilityLevel`) and two-severity patient (`PatientSeverity`) specification with exact Table 1 and Table 2 parameters, all six scenarios (`UrbanChinaScenario`), `M/M/1` queueing and sojourn delay maps, equilibrium existence and uniqueness (`urbanChina_unique_equilibrium`, `urbanChina_sojourn_unique_equilibrium`), and analytical propositions comparing endogenous equilibria against the fixed-wait MNL model (`fixedWaitMNL_invariant_under_uniformWTS`, `endogenous_changes_under_uniformWTS`, `equilibrium_strictly_subcritical`, `totalAnnualPatients_gt_levelCapacity`, `endogenous_feedback_dampening`).

## Scope Notes

- All mathematical theorems, definitions, examples, and analytical structural propositions of `arXiv:2306.16256v1` are formalized and proved under standard Lean axioms.
- Empirical Monte Carlo perturbation tables and summary statistics (Section 3.5 Tables 3–5 and Appendix B `appendix2montecarloresults.pdf`) report floating-point numerical simulation runs from external Python scripts and are outside the theorem scope.
