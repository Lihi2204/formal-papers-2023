# Formalization of *A note on the semistability of singular projective hypersurfaces* (`arXiv:2312.09774`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Inverse-Matrix Index Convention in Proposition 3.1 (`main.tex`, line 857)

- **Source location**: `main.tex`, Section 3, Proposition 3.1 (line 857).
- **Note**: In `main.tex:857–859`, Proposition 3.1 states that when $\deg_\alpha(F_H \circ g) < \alpha_u + (d-1)\alpha_v$ with $u + v + s = N$, the singular locus $H_{\mathrm{sing}}$ satisfies
  $$\dim(H_{\mathrm{sing}}) \ge \dim\big(H_{\mathrm{sing}} \cap ((g \cdot X)_0 = \dots = (g \cdot X)_{v-1} = 0)\big) \ge s,$$
  where $(g \cdot X)_i = \sum_{j=0}^N g_{ij} X_j$. Under the paper's action convention $g^{-1}(H) = V(F_H \circ g)$ (`main.tex:792, 871`), Lemma 3.3 (`main.tex:871`) produces the coordinate subspace $(X_0 = \dots = X_{v-1} = 0)$ inside $g^{-1}(H)_{\mathrm{sing}}$, and transporting it back to $H_{\mathrm{sing}}$ via $g$ pulls back the linear forms $X_i$ by $g^{-1}$, giving $(g^{-1} \cdot X)_i = \sum_{j=0}^N (g^{-1})_{ij} X_j$ (`invLinearForm`) rather than $(g \cdot X)_i$ (`literalLinearForm`).
- **Counterexample (`Papers.arxiv_2312_09774.prop_3_1_literal_counterexample`)**: Over any algebraically closed field $k$ of characteristic $\ne 2$, take $N = 2$, $d = 2$, $F_H = X_1^2$ (a double line in $\mathbb{P}^2_k$), the $3$-cycle $g \in \mathrm{GL}_3(k)$ with $(g \cdot X) = (X_2, X_0, X_1)$, weights $\alpha = (-1, 0, 1)$, and $(u, v, s) = (0, 2, 0)$. Every hypothesis of Proposition 3.1 holds ($\deg_\alpha(F_H \circ g) = -2 < 0 = \alpha_0 + \alpha_2$), yet
  $$H_{\mathrm{sing}} \cap ((g \cdot X)_0 = (g \cdot X)_1 = 0) = V(X_1) \cap V(X_2, X_0) = \emptyset$$
  has projective dimension $-1 < 0 = s$.
- **Amended statement (`Papers.arxiv_2312_09774.prop_3_1_repaired` and `benoist_projDim_inter_ge`)**: Replacing $(g \cdot X)_i$ by $(g^{-1} \cdot X)_i = \sum_{j=0}^N (g^{-1})_{ij} X_j$ restores the sharp inequality
  $$\dim\big(H_{\mathrm{sing}} \cap ((g^{-1} \cdot X)_0 = \dots = (g^{-1} \cdot X)_{v-1} = 0)\big) \ge s,$$
  from which $\dim(H_{\mathrm{sing}}) \ge s$ (`benoist_projDim_ge`) and all downstream results follow unchanged.

## Source & Attribution

- **Title**: *A note on the semistability of singular projective hypersurfaces*
- **Author(s)**: Thomas Mordant
- **Copyright**: Copyright © 2024 Thomas Mordant (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.09774 (`arXiv:2312.09774v2`); DOI: https://doi.org/10.1007/s00209-024-03472-1; *Mathematische Zeitschrift*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all original definitions, propositions, lemmas, theorems, corollaries, and the Appendix comparison (Proposition 5.1 and Section 5.4) of `arXiv:2312.09774` completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. Cited literature background results in Appendix Sections 5.2–5.3 (Propositions 5.2–5.5) are intentionally out of scope. All declarations live inside `namespace Papers.arxiv_2312_09774` and are built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`MvPolynomial (Fin (N + 1)) k`, `GL (Fin (N + 1)) k`, `Projectivization k (Fin (N + 1) → k)`, `MvPolynomial.projectiveZeroSet`, `AlgebraicGeometry.mumfordMaxWeight`, and `ringKrullDim`).

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2312_09774/AlphaDegree.lean` | §2 (`Definition 2.1`, §2.1) | `alphaMonomialDeg`, `alphaDeg`, `alphaDeg_eq_mumfordMaxWeight`, `exists_monotone_alphaDeg_eq`, `IsGITSemistable`, `IsGITStable`, `IsGITSemistable.forall_alphaDeg_nonneg`, `IsGITStable.forall_alphaDeg_pos` |
| `Papers/arxiv_2312_09774/HilbertMumfordCriterion.lean` | §2 (`Proposition 2.2`) | `isGITSemistable_iff_forall_alphaDeg_nonneg`, `isGITSemistable_iff_forall_monotone_alphaDeg_nonneg`, `isGITStable_iff_forall_alphaDeg_pos`, `isGITStable_iff_forall_monotone_alphaDeg_pos` |
| `Papers/arxiv_2312_09774/LocalBounds.lean` | §2 (`Proposition 2.3`) | `chartPolyAt`, `polyOrderAtZero`, `multiplicityAt`, `maxMultiplicity`, `initialFormAt`, `IsHyperplaneSupport`, `IsConeOverHyperplaneHypersurface`, `alphaDeg_ge_of_notMem_projectiveZeroSet`, `alphaDeg_ge_of_multiplicityAt`, `alphaDeg_ge_of_not_isHyperplaneSupport`, `alphaDeg_ge_of_not_isConeOverHyperplane` |
| `Papers/arxiv_2312_09774/BenoistBound.lean` | §3 (`Proposition 3.1`; `Lemmas 3.2–3.3`; `Corollaries 3.4–3.5`) | `irrelevantIdeal`, `singularIdeal`, `projDim`, `exists_lt_dvd_of_alphaDeg_lt`, `singularIdeal_sup_span_X_le`, `invLinearForm`, `benoist_projDim_inter_ge`, `benoist_projDim_ge`, `alphaDeg_ge_of_projDim`, `sum_le_mul_alphaDeg_of_projDim` |
| `Papers/arxiv_2312_09774/MainTheorem.lean` | §1 & §4.1 (`Theorem 1.1`; §1.2 corollaries) | `mainThm_part1_semistable`, `mainThm_part1_stable`, `mainThm_part2_semistable`, `mainThm_part2_stable`, `smooth_isGITSemistable`, `smooth_isGITStable`, `isolated_dim_one_isGITSemistable`, `isolated_dim_one_isGITStable`, `isolated_isGITSemistable`, `isolated_isGITStable`, `isolated_not_cone_isGITSemistable`, `isolated_not_cone_isGITStable` |
| `Papers/arxiv_2312_09774/Variants.lean` | §4.2 (`Section 4.2.1`; `Theorem 4.1`) | `maxHyperplaneSectionProjDim`, `variant_421_part1_semistable`, `variant_421_part1_stable`, `variant_421_part2_semistable`, `variant_421_part2_stable`, `variant_421_part1_of_section_dim_lt_semistable`, `variant_421_part1_of_section_dim_lt_stable`, `th_hm_mult_semistable`, `th_hm_mult_stable` |
| `Papers/arxiv_2312_09774/Examples.lean` | Intended-domain singular curve witnesses | `singularSexticPoly`, `singularSexticPoly_isGITSemistable`, `singularQuarticPoly`, `singularQuarticPoly_isGITStable` |
| `Papers/arxiv_2312_09774/AppendixLee.lean` | §5 (`Proposition 5.1`; §5.4 comparisons) | `weightedMult`, `leeLocalInvariant`, `leeGlobalInvariant`, `isGITSemistable_iff_leeGlobalInvariant_ge`, `isGITStable_iff_leeGlobalInvariant_gt`, `lee_criterion_forces_deg_ge_succ`, `lee_criterion_strict_forces_deg_gt_succ`, `surface_projection_p3_bounds`, `lee_semiHomogeneous_bound_iff`, `isolated_semihomogeneous_incomparability` |
| `Papers/arxiv_2312_09774/Errata.lean` | §3 (`Proposition 3.1` index discrepancy) | `literalLinearForm`, `prop_3_1_literal_counterexample`, `prop_3_1_repaired` |
