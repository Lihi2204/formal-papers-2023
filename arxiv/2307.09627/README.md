# Formalization of *Multivariate polynomial splines on generalized oranges* (`arXiv:2307.09627v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Multivariate polynomial splines on generalized oranges*
- **Author(s)**: Maritza Sirvent, Tatyana Sorokina, Nelly Villamizar, Beihui Yuan
- **Copyright**: Copyright © 2024 Maritza Sirvent, Tatyana Sorokina, Nelly Villamizar, Beihui Yuan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.09627 (`arXiv:2307.09627v1`); DOI: https://doi.org/10.1016/j.jat.2024.106016; Journal of Approximation Theory (Rank #169)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, lemmas, propositions, theorems, corollaries, and concrete spline dimension examples from the compiled TeX source `oranges.tex` (`arXiv:2307.09627v1`), proved entirely **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero external axioms, and zero unproved hypotheses.

Two minor typographical discrepancies in the literal printed text of `arXiv:2307.09627v1` — the inner subscript in Eq. (1) and the left-hand side of Theorem 5.2 — are documented alongside compiling counterexamples and verified repairs in [Formalization Notes](#formalization-notes).

## Mathematical Overview & Module Map

All paper-specific declarations live inside `namespace Papers.arxiv_2307_09627`, built atop `Mathlib`, `TauCeti`, and paper-independent spline/Hilbert-series infrastructure in `PaperLib`.

### Shared Library Carriers (`Mathlib` / `TauCeti` / `PaperLib`)

- **Simplicial complexes**: `Geometry.SimplicialComplex ℝ E`, `PreAbstractSimplicialComplex.IsPure` (`TauCeti.AlgebraicTopology.SimplicialComplex.Pure`), `SimplicialComplex.map` (`TauCeti.Analysis.Convex.SimplicialComplex.Map`).
- **Filtered Hilbert series & tensor filtrations**: `TauCeti.tensorFiltration` (`TauCeti.LinearAlgebra.TensorProduct.Filtration.Basic`) and `PaperLib.RingTheory.PowerSeries.FiltrationHilbert` (`Submodule.filtrationHilbertSeries`, `Submodule.finrank_tensorFiltration_restrictTotalDegree`).
- **Simplex splines & Bernstein–Bézier spaces**:
  - `PaperLib.NumericalAnalysis.SimplexSpline.PiecewiseSpline`: `splineSpace`, `totalSplineSpace`, `facetPoly`, `facetPolyLM`, affine invariance.
  - `PaperLib.NumericalAnalysis.SimplexSpline.CofactorCriterion`: `IsHereditary` and Billera's ridge smoothing cofactor criterion.
  - `PaperLib.NumericalAnalysis.SimplexSpline.BernsteinSimplex`: simplex barycentric coordinates, Bernstein polynomials, and face restrictions.
  - `PaperLib.NumericalAnalysis.SimplexSpline.BernsteinDomainPoints`: domain points, $C^0$ Bernstein bijection, and minimal determining sets.

### Paper Modules (`Papers/arxiv_2307_09627/`)

| Module | Source Coverage (`oranges.tex`) | Key Formalized Results |
| :--- | :--- | :--- |
| [`Papers.arxiv_2307_09627.OrangeDefs`](Papers/arxiv_2307_09627/OrangeDefs.lean) | Sec. 1 Def., Sec. 2 | `IsClosedStarOf`, `IsOrange`, `medialSimplex`, extremal cases `i = 0, k`, `orangeProj`, `medialProj`, `orangeSplitEquiv`, `IsMedialAligned`, affine normalization `exists_affineEquiv_isMedialAligned` |
| [`Papers.arxiv_2307_09627.ProjectedOrange`](Papers/arxiv_2307_09627/ProjectedOrange.lean) | Sec. 2 (`\label{prop:ProjectionIsSimplicial}` through `\label{lemma:lemma4_for_prop1}`) | `projFace`, affine independence & join formulas (Lemmas 2.2, 2.4, Cor. 2.3), unique preimages (Cor. 2.5–2.7 `facetsEquiv`), intersections (Lemma 2.8, Cor. 2.9, Lemma 2.10), `projectedOrange` & `isOrange_projectedOrange` (Prop. 2.1) |
| [`Papers.arxiv_2307_09627.CofactorsHilbert`](Papers/arxiv_2307_09627/CofactorsHilbert.lean) | Sec. 3, Sec. 4, Sec. 1 | `totalSplineTensorEquiv`, `splineSpaceTensorFiltrationEquiv`, `splineSpaceEquivOfSameMedialSubspace`, `one_sub_X_pow_mul_hilbertSeries_splineSpace`, `hilbertSeries_splineSpace_eq`, `finrank_splineSpace_eq_sum_choose` & `multichoose` + coordinate-free forms |
| [`Papers.arxiv_2307_09627.HereditaryCofactors`](Papers/arxiv_2307_09627/HereditaryCofactors.lean) | Sec. 3 cofactor factorization, Fig. 1 (`orange1.pdf`), Eq. (1) subscript check | `ridge_affineMap_factors_through_orangeProj`, `isHereditary_iff_projectedOrange`, `bipyramid4Orange`, `fig1Orange`, `skewFig1Orange`, `twoTriangleOrange`, `twoTriangleOrange_eq_main_result_formula_counterexample` |
| [`Papers.arxiv_2307_09627.LiftedOrange`](Papers/arxiv_2307_09627/LiftedOrange.lean) | Sec. 3–5 standard lifted orange $\mathcal{O}' = \mathcal{C} * \tau$ & layer splitting | `embedProj`, `embedMedial`, `joinSimplex`, `IsMedialAligned.liftedOrange`, Bernstein polynomial factorization, graded isomorphism `liftedSplineLayerEquiv` |
| [`Papers.arxiv_2307_09627.BernsteinBezier`](Papers/arxiv_2307_09627/BernsteinBezier.lean) | Sec. 5 | `scaledProjectedOrange`, `medialDomainPoints`, `liftedOrange_domainPoints_eq_biUnion` (Lemma 5.1), `isMinimalDeterminingSet_liftedMDS` & `finrank_splineSpace_eq_card_liftedMDS` (Thm. 5.2) |
| [`Papers.arxiv_2307_09627.Examples`](Papers/arxiv_2307_09627/Examples.lean) | Fig. 2 & Thm. 5.2 literal-text check | Exact formula on `C = [-1, 0] ∪ [0, 1]`, `twoTriangleOrange_liftedOrange_eq`, `dim S^0_3 = 16`, `dim S^1_3 = 13`, `twoTriangleOrange_thm52_literal_text_counterexample` |
| [`Papers.arxiv_2307_09627.Examples3D`](Papers/arxiv_2307_09627/Examples3D.lean) | Fig. 3 & joint witnesses | `twoTetraOrange` `(3, 1)`-orange, `dim S^0_3 = 30`, `dim S^1_3 = 24`, `30` domain points, `fig1Orange_joint_witness`, `twoTetraOrange_joint_witness` |
| [`Papers.arxiv_2307_09627`](Papers/arxiv_2307_09627/) | Root umbrella module | Re-exports all eight formalization modules above |

### Note on Figures

- **Figure 1** (`orange1.pdf`) depicts a 5-tetrahedron bipyramidal `(3, 2)`-orange around an interior medial edge $\tau = [v_0, v_1]$ as an illustrative motivation; `fig1Orange` (`bipyramid4Orange 0`) and its non-lifted companion `skewFig1Orange` in [`HereditaryCofactors.lean`](Papers/arxiv_2307_09627/HereditaryCofactors.lean) realize concrete 4-tetrahedron bipyramidal `(3, 2)`-oranges with interior medial edge `{(0, 0, 0), (0, 0, 1)}`, witnessing all hypotheses of the paper's `(3, 2)`-theorems simultaneously (`fig1Orange_joint_witness`).
- **Figure 2** (`\label{twotriangles}`, `oranges.tex:618-634, 732-733`) and **Figure 3** (`\label{twotetra}`, `oranges.tex:664-737`) are formalized verbatim as `twoTriangleOrange` (`(2, 1)`-orange in $\mathbb{R}^2$) and `twoTetraOrange` (`(3, 1)`-orange in $\mathbb{R}^3$), reproducing every graded dimension and domain-point layer count annotated in the figures.

## Verification

On the frozen commit, the scoped formalization builds and passes all checks under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2307_09627'
lake exe axioms --module 'Papers.arxiv_2307_09627'
```

## Formalization Notes

This document records typographical discrepancies between the literal compiled text of `oranges.tex` (`arXiv:2307.09627v1`) and the mathematically intended statements proved in the paper's proofs and verified in Lean 4 under standard Lean axioms.

### 1. Subscript Index in Equation (1) (`oranges.tex:252`, Theorem `\label{theor:sumdim}`)

- **Location**: `oranges.tex`, Section 1, line 252 (Theorem `\label{theor:sumdim}`, Equation `\label{eq:main_result_formula}`).
- **Literal printed statement**:
  $$\dim S^r_d(\mathcal{O}) = \sum_{j=0}^d \binom{d+k-i-j-1}{k-i-1} \dim S^r_i(\mathcal{C}).$$
  The right-hand summand prints subscript $i$ in $\dim S^r_i(\mathcal{C})$ instead of the summation index $j$ in $\dim S^r_j(\mathcal{C})$ (as used in `oranges.tex:560`, `oranges.tex:733`, and `oranges.tex:736`). In addition, when $i = k$, the binomial coefficient $\binom{d-j-1}{-1}$ relies on the multichoose convention $\left(\!\binom{k-i}{d-j}\!\right) = \delta_{j,d}$ so that the formula yields $\dim S^r_d(\mathcal{O}) = \dim S^r_d(\mathcal{C})$ as noted at `oranges.tex:256`.
- **Counterexample**: [`Papers.arxiv_2307_09627.twoTriangleOrange_eq_main_result_formula_counterexample`](Papers/arxiv_2307_09627/HereditaryCofactors.lean) instantiates Figure 2's medial-aligned, hereditary `(2, 1)`-orange `twoTriangleOrange` ($k = 2, i = 1, i < k$) at smoothness $r = 0$ and degree $d = 0$, proving:
  $$\dim S^0_0(\mathcal{O}) = 1 \neq 3 = \binom{0 + 2 - 1 - 0 - 1}{2 - 1 - 1} \dim S^0_1(\mathcal{C}).$$
- **Verified repair**: `IsMedialAligned.finrank_splineSpace_eq_sum_choose` (`i < k`), `IsMedialAligned.finrank_splineSpace_eq_sum_multichoose` (unconditional for all `0 ≤ i ≤ k`), and coordinate-free counterparts `IsOrange.exists_projected_orange_finrank_splineSpace_eq_choose` / `IsOrange.exists_projected_orange_finrank_splineSpace_eq` in [`CofactorsHilbert.lean`](Papers/arxiv_2307_09627/CofactorsHilbert.lean) prove the exact formula with summand $\dim S^r_j(\mathcal{C})$.

### 2. Left-Hand Side Target Space in Theorem 5.2 (`oranges.tex:745`, Theorem `\label{mds}`)

- **Location**: `oranges.tex`, Section 5, line 745 (Theorem `\label{mds}`, Equation `\label{card}`).
- **Literal printed statement**: *"Moreover, the dimension of $S_j^r(\mathcal{C}_j)$ can be computed by adding the corresponding cardinalities as follows:*
  $$\sum_{j=0}^d \binom{d+k-j-i-1}{k-i-1} |\mathcal{M}_j|.\text{"}$$
  The target space on the left-hand side literally names $S^r_j(\mathcal{C}_j)$ instead of $S^r_d(\mathcal{O}')$ (whereas the theorem's proof at `oranges.tex:753–755` explicitly identifies Eq. `\label{card}` with $\dim S^r_d(\mathcal{O}')$ from Eq. (1)).
- **Counterexample**: [`Papers.arxiv_2307_09627.twoTriangleOrange_thm52_literal_text_counterexample`](Papers/arxiv_2307_09627/Examples.lean) instantiates `twoTriangleOrange` ($k = 2, i = 1$) at smoothness $r = 0$ and degree $d = 1$ with minimal determining sets $\mathcal{M}_0, \mathcal{M}_1$ produced by Theorem 5.2, proving that the weighted sum equals $\dim S^0_1(\mathcal{O}') = 4$, whereas $\dim S^0_j(\mathcal{C}_j) \in \{1, 3\}$ for every $j \le 1$ and never equals $4$.
- **Verified repair**: `IsMedialAligned.finrank_splineSpace_eq_card_liftedMDS_choose` (`i < k`) and `IsMedialAligned.finrank_splineSpace_eq_card_liftedMDS` (unconditional multichoose form) in [`BernsteinBezier.lean`](Papers/arxiv_2307_09627/BernsteinBezier.lean) prove that Eq. `\label{card}` equals $\dim S^r_d(\mathcal{O}')$ (and $\dim S^r_d(\mathcal{O})$).
