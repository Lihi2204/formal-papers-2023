# Asymptotics of Maximum Distance Minimizers (`arXiv:2309.08055`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Enrique G. Alvarado, Louisa Catalano, Tomás Merchán, and Lisa Naples,
*"Asymptotics of maximum distance minimizers"* (`arXiv:2309.08055v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Asymptotics of maximum distance minimizers*
- **Author(s)**: Enrique G. Alvarado, Louisa Catalano, Tomás Merchán, Lisa Naples
- **Copyright**: Copyright © 2023–2026 Enrique G. Alvarado, Louisa Catalano, Tomás Merchán, Lisa Naples (2023 arXiv preprint; 2026 journal version in *Annali di Matematica Pura ed Applicata*, retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2309.08055 (`arXiv:2309.08055v1`, 2023); journal version DOI: https://doi.org/10.1007/s10231-026-01702-3 (*Annali di Matematica Pura ed Applicata*, 2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

All declarations for the paper live inside `namespace Papers.arxiv_2309_08055` and are built on
canonical Euclidean, Hausdorff-measure, thickening, bounded-variation, hyperspace, and continuum
carriers (`EuclideanSpace ℝ (Fin n)`, `MeasureTheory.Measure.hausdorffMeasure 1`,
`Metric.cthickening`, `Metric.hausdorffDist`, `Metric.directedHausdorffDist`, `eVariationOn`,
`TopologicalSpace.NonemptyCompacts`). Every theorem in the compiled source
(`AsymptoticsPaper.tex`) is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), including the Paolini–Stepanov no-loops theorem
(Theorem 4.5), Ważewski's continuum parametrization theorem, and Gołąb's lower semicontinuity
theorem.

In Section 2 (Theorem 2.1 and Remark 2.2), we formalize:
- full-filter (`r → 0⁺`) and full-sequence convergence of `Λ(B(E, r), r)` and `Λ(E, r)` to the
  Analyst's Traveling Salesman Problem infimum `atspInfimum E`;
- the exact Blaschke-subsequence Hausdorff and `1`-dimensional Hausdorff measure convergence proved
  in Section 2 (`exists_subseq_isMaxDistMinimizer_cthickening_tendsto_atsp` and
  `exists_subseq_isMaxDistMinimizer_tendsto_atsp`); and
- full-sequence Hausdorff convergence without passing to a subsequence whenever `E` has a unique
  ATSP minimizer (in particular whenever `E` is itself a rectifiable curve, or a two-point set).

## Section-to-Module Mapping

| Source section & results | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 1 (Equations (1) and (3)), Section 3.1 (Lemmas 3.2–3.3), Section 3.3 (Equation (7)) | `Papers/arxiv_2309_08055/Defs.lean` | `IsRectifiableCurve`, `mdpInfimum`, `IsMaxDistMinimizer`, `atspInfimum`, `paramMdpInfimum`, `IsBiHolderCurveWith`, `appropriateScale`, `isMaxDistMinimizer_segment_union_closedBall`, `diam_le_mdpInfimum_cthickening`, `half_diam_le_mdpInfimum` |
| Section 2 (Theorem 2.1, Remark 2.2) | `Papers/arxiv_2309_08055/TravelingSalesman.lean` | `exists_isMaxDistMinimizer`, `exists_isAtspMinimizer`, `tendsto_mdpInfimum_cthickening_nhdsGT`, `tendsto_mdpInfimum_nhdsGT`, `exists_subseq_isMaxDistMinimizer_cthickening_tendsto_atsp`, `exists_subseq_isMaxDistMinimizer_tendsto_atsp`, `exists_isMaxDistMinimizer_cthickening_tendsto_self_of_isRectifiableCurve` |
| Section 3.2 (von Koch curve, Claim 3.7, Lemma 3.4, Claim 3.5, Lemma 3.6, Corollary 3.8) | `Papers/arxiv_2309_08055/VonKochCurve.lean`, `Papers/arxiv_2309_08055/VonKochBounds.lean` | `vonKochSnowflake`, `vonKochCurve`, `vonKochSubpiece_inter_vonKochGroup_eq_empty`, `mdpInfimum_cthickening_vonKochSnowflake_unit_scale`, `exists_snowflake_scale`, `exists_mdpInfimum_cthickening_vonKochSnowflake_scale`, `exists_mdpInfimum_cthickening_vonKochSnowflake_bounds` |
| Appendix A (Lemma A.1) | `Papers/arxiv_2309_08055/SphereCircleCover.lean` | `exists_planarCircle_cover_closedBall` |
| Section 3.3 (Theorem 3.9, Corollary 3.10, Lemmas 3.12–3.13, Remark 3.14) | `Papers/arxiv_2309_08055/BiHolderBounds.lean` | `exists_mdpInfimum_cthickening_ge_of_isBiHolderCurveWith`, `exists_mdpInfimum_cthickening_le_of_isBiHolderCurveWith`, `exists_mdpInfimum_cthickening_bounds_of_isBiHolderCurveWith`, `exists_paramMdpInfimum_cthickening_bounds_of_isBiHolderCurveWith`, `exists_mdpInfimum_bounds_of_isBiHolderCurveWith` |
| Section 4 (Lemma 4.4, Theorem 4.5) | `Papers/arxiv_2309_08055/NoLoops.lean` | `exists_chain_of_isMaxDistMinimizer_cthickening`, `IsRectifiableTree`, `treeArc`, `isRectifiableTree_of_isMaxDistMinimizer`, `isRectifiableTree_of_isMaxDistMinimizer_cthickening`, `isRectifiableTree_of_not_exists_isRectifiableCurve_subset` |
| Section 4.1 (tree terminology, Lemma 4.6 (P1)–(P3)) | `Papers/arxiv_2309_08055/TreePruning.lean` | `IsSubtree`, `IsLooseBranch`, `IsBranchPoint`, `directedOpenArc`, `IsLimb`, `no_nonCovering_looseBranch_cthickening`, `hausdorffMeasure_limb_le_four_mul_cthickening`, `IsSubtree.finite_branchPoints_cthickening` |
| Section 4.1 (Lemma 4.7, Theorem 4.1, Corollary 4.2, Remark 4.3, Remark 4.9) | `Papers/arxiv_2309_08055/Convergence.lean` | `exists_binary_subtree_hausdorffMeasure_ge_cthickening`, `cthickening_minimizer_subset_cthickening_explicit`, `cthickening_minimizer_subset_cthickening`, `tendsto_hausdorffDist_minimizer_cthickening`, `not_cthickening_segment_subset_cthickening_pair`, `cthickening_minimizer_subset_cthickening_of_isMaxDistMinimizer` |

## Shared Geometric Measure Theory Prerequisites

Two general geometric measure theory modules were also added to `PaperLib` under standard Lean
axioms:
- `PaperLib.MeasureTheory.Geometric.WazewskiContinuum`: Ważewski's continuum parametrization
  theorem, arc variation equality `μH[1] (range α) = eVariationOn α [0, 1]`, local/path
  connectedness of finite-length continua, and countable `1`-rectifiability.
- `PaperLib.MeasureTheory.Geometric.GolabSemicontinuity`: Gołąb's lower semicontinuity theorem
  for `1`-dimensional Hausdorff measure under Hausdorff convergence of continua and direct-method
  continuum minimization.

## Building

```bash
lake build
```
