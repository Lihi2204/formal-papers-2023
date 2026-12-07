# Pointwise Limit of Metric Integral Operators Approximating Set-Valued Functions (`arXiv:2304.12375`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Intermediate Graph-Compactness Assertion in the Proof of Proposition 3.2

- **Source location**: Section 3, proof of Proposition 3.2 (`Propos_RightContSelections`, `main.tex`, line 532) in `arXiv:2304.12375` (submitted 2023-04-24).
- **Note**: In the proof of Proposition 3.2, to construct a left-continuous metric selection through a point $y \in F(x^*)$, the proof modifies $F \in \mathcal{F}[a, b]$ at $x^*$ to
  $$\widetilde{F}^-(t) = \begin{cases} F(t), & t \in [a, b] \setminus \{x^*\}, \\ F(x^*-), & t = x^*, \end{cases}$$
  and states that $\widetilde{F}^- \in \mathcal{F}[a, b]$ (and symmetrically $\widetilde{F}^+ \in \mathcal{F}[a, b]$ when replacing $F(x^*)$ by $F(x^*+)$). By definition of $\mathcal{F}[a, b]$, membership requires $\mathrm{Graph}(\widetilde{F}^-)$ to be compact in $[a, b] \times E$, which fails whenever $F(x^*+) \not\subseteq F(x^*-)$ because points $(t_n, y_n)$ with $t_n \downarrow x^*$ and $y_n \in F(t_n)$ can converge to $(x^*, y^+)$ with $y^+ \in F(x^*+) \setminus F(x^*-) = F(x^*+) \setminus \widetilde{F}^-(x^*)$.
- **Impact on Proposition 3.2**: The statement of Proposition 3.2 itself remains completely true: $\widetilde{F}^-$ still has bounded variation on $[a, b]$, and every metric selection of $\widetilde{F}^-$ is automatically a metric selection of $F$ because $\widetilde{F}^-(t) \subseteq F(t)$ for all $t \in [a, b]$ (by Result 3.1, $F(x^*-) \subseteq F(x^*)$).
- **Formalized counterexample and repaired proof**:
  - Counterexample: [`not_isCompact_svfGraph_update_left`](Papers/arxiv_2304_12375/Example2AndErrata.lean) and [`not_isCompact_svfGraph_update_right`](Papers/arxiv_2304_12375/Example2AndErrata.lean) construct $F : [0, 2] \to \mathcal{K}(\mathbb{R})$ with $F(t) = \{0\}$ on $[0, 1)$, $F(1) = \{0, 1\}$, and $F(t) = \{1\}$ on $(1, 2]$, prove $F \in \mathcal{F}[0, 2]$ ([`isInClassF_erratumStepSVF`](Papers/arxiv_2304_12375/Example2AndErrata.lean)), and show that neither $\widetilde{F}^- = \mathrm{update}\ F\ 1\ F(1-)$ nor $\widetilde{F}^+ = \mathrm{update}\ F\ 1\ F(1+)$ has a compact graph.
  - Repaired proof: [`propos_rightContSelections_left`](Papers/arxiv_2304_12375/OneSidedSelections.lean) and [`propos_rightContSelections_right`](Papers/arxiv_2304_12375/OneSidedSelections.lean) establish bounded variation of $\widetilde{F}^-$ and $\widetilde{F}^+$ directly and apply Helly's selection principle to metric chains of $\widetilde{F}^-$ and $\widetilde{F}^+$.

## Source & Attribution

- **Title**: *The pointwise limit of metric integral operators approximating set-valued functions*
- **Author(s)**: Elena E. Berdysheva, Nira Dyn, Elza Farkhi, Alona Mokhov
- **Copyright**: Copyright © 2023 Elena E. Berdysheva, Nira Dyn, Elza Farkhi, Alona Mokhov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.12375 (`arXiv:2304.12375v1`); arXiv math.FA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, remarks, lemmas, propositions, theorems, corollaries, and Section 4 examples of `arXiv:2304.12375` (submitted 2023-04-24) completely and unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2304_12375` and are built directly on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` (`TopologicalSpace.NonemptyCompacts`, `Metric.hausdorffDist`, `Metric.infDist`, `eVariationOn`, `BoundedVariationOn`, `variationOnFromTo`, `TopologicalSpace.seqSetLiminf`, `TopologicalSpace.seqSetLimsup`, and Helly's selection principle `BoundedVariationOn.exists_subseq_tendsto_Icc`).

## Paper-to-Module Map

| Paper Section / Result | TeX Label | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| §2.1 Metric projections, pairs, chains, linear combinations, Kuratowski limits | `Def_MetChain_MetCombination` | [`Defs.lean`](Papers/arxiv_2304_12375/Defs.lean) | `metricProj`, `metricPairs`, `isMetricChain`, `metricComb`, `metricLinearComb2`, `kuratowskiLimsupFn`, `kuratowskiLiminfFn`, `kuratowskiPairLimsup` |
| §2.2 Partitions, variation, local moduli, one-sided limits, quasi-moduli | — | [`Defs.lean`](Papers/arxiv_2304_12375/Defs.lean) | `Partition`, `mesh`, `partVar`, `totalVar`, `varFunc`, `localMod`, `leftLocalMod`, `rightLocalMod`, `leftLimOn`, `rightLimOn`, `leftQuasiMod`, `rightQuasiMod` |
| §3–§4 Class $\mathcal{F}[a, b]$, chain functions, metric selections, limit set $A_F(x)$, Properties 1 & 2 | — | [`Defs.lean`](Papers/arxiv_2304_12375/Defs.lean) | `svfGraph`, `IsInClassF`, `chainFunc`, `IsMetricSelection`, `limitSet`, `HasProperty1`, `HasProperty2` |
| §2.1 Hausdorff distance via metric pairs | Eq. (1) (`haus_MetrPair`) | [`MetricPairs.lean`](Papers/arxiv_2304_12375/MetricPairs.lean) | `dist_le_hausdorffDist_of_mem_metricPairs`, `exists_mem_metricPairs_dist_eq_hausdorffDist`, `hausdorffDist_eq_sSup_metricPairs` |
| §2.1 Kuratowski closure of metric pairs & metric chain construction | `Lemma_Help`, `Lemma_Limit_of_MP_is_MP`, `Corol_Inclusion1`, `Remar_ThereIsChain` | [`MetricPairs.lean`](Papers/arxiv_2304_12375/MetricPairs.lean) | `lemma_help`, `lemma_limit_of_mp_is_mp`, `corol_inclusion1`, `exists_metricChain_through` |
| §2.2 Total variation & one-sided continuity via $v_f$ | `Result_f_OneSidedCont->v_f_OneSidedCont` | [`VariationAndModuli.lean`](Papers/arxiv_2304_12375/VariationAndModuli.lean) | `dist_le_varFunc_sub`, `varFunc_sub_eq_totalVar`, `boundedVariationOn_varFunc`, `result_oneSidedCont_iff_varFunc_left`, `result_oneSidedCont_iff_varFunc_right` |
| §2.2 Local quasi-moduli bounded by $v_f$ | `Lemma_QuasiMod_f<=QuasiMod_v_f` | [`VariationAndModuli.lean`](Papers/arxiv_2304_12375/VariationAndModuli.lean) | `tendsto_leftQuasiMod_zero`, `tendsto_rightQuasiMod_zero`, `result_quasiMod_le_varFunc_left`, `result_quasiMod_le_varFunc_right` |
| Appendix §A Lemma A.1 & §3 variation / local modulus inheritance | `Lemma_Var(chain)`, `Result_MetrSel_InheritVariation`, `Result_LocModuli_s<=LocModuli_v_F` | [`ChainVariation.lean`](Papers/arxiv_2304_12375/ChainVariation.lean) | `lemma_var_chain_left`, `lemma_var_chain_right`, `result_metrSel_inheritVariation`, `result_locModuli_le_varFunc` |
| §3 Metric selections through any point & representation of $F$ | `Result_MetSel_ThroughAnyPoint_Repres`, `Corol_Repres_F`, `lemma_contin` | [`MetricSelections.lean`](Papers/arxiv_2304_12375/MetricSelections.lean) | `tendsto_chainFunc_isMetricSelection`, `result_metSel_throughAnyPoint`, `corol_repres_F`, `lemma_contin` |
| §3 One-sided limits in $F(x)$ & left/right-continuous metric selections | `Result_Right-Left_Limits_in_F`, `Propos_RightContSelections`, `corol_contin` | [`OneSidedSelections.lean`](Papers/arxiv_2304_12375/OneSidedSelections.lean) | `result_right_left_limits_in_F`, `propos_rightContSelections_left`, `propos_rightContSelections_right`, `corol_contin` |
| §4 Continuity characterization & Properties 1 and 2 | `Remark_LimitSet=F`, `Remark_Prop1`, `Remark_Prop2`, `Lemma_ContImpliesProp2` | [`LimitSet.lean`](Papers/arxiv_2304_12375/LimitSet.lean) | `remark_limitSet_eq_of_continuous`, `remark_prop1_of_continuous`, `remark_prop2_iff_limsup`, `lemma_cont_implies_prop2` |
| §4 & Appendix §§B–C Main characterization theorem | `Prop_FirstInclusion`, `Propos_SecondInclusion`, `Theorem_MainResult` | [`LimitSet.lean`](Papers/arxiv_2304_12375/LimitSet.lean) | `prop_firstInclusion`, `propos_secondInclusion`, `theorem_mainResult` |
| §4 First counterexample & positive modification (`[BDFM:2021]`, Ex. 7.3) | — | [`Example1.lean`](Papers/arxiv_2304_12375/Example1.lean) | `not_hasProperty1_example1F`, `not_limitSet_subset_example1F`, `limitSet_example1FTilde_eq` |
| §4 Second counterexample (`[BDFM:2021]`, Ex. 7.4) & Proposition 3.2 formalization note | — | [`Example2AndErrata.lean`](Papers/arxiv_2304_12375/Example2AndErrata.lean) | `not_hasProperty2_example2G`, `not_metricLinearComb2_subset_example2G`, `limitSet_example2GTilde_eq`, `not_isCompact_svfGraph_update_left` |
