# Less than Equable Triangles on the Eisenstein Lattice

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Less than Equable Triangles on the Eisenstein lattice* (`arXiv:2312.10866`, version `arXiv:2312.10866v1`, 2023-12-17) by Christian Aebi and Grant Cairns.

## Formalization Notes

Note that the paper implicitly uses $\mathbb{N} = \{1, 2, 3, \dots\}$ for positive integers (as reflected in its positive side-length and area usage and Remark 2), whereas Lean's `ℕ` includes `0`, so positivity conditions `0 < x` and `0 < y` are written explicitly where needed.

## Source & Attribution

- **Title**: *Less than Equable Triangles on the Eisenstein lattice*
- **Author(s)**: Christian Aebi, Grant Cairns
- **Copyright**: Copyright © 2023 Christian Aebi, Grant Cairns (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.10866 (`arXiv:2312.10866`, `arXiv:2312.10866v1`); arXiv math.CO, math.MG (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every definition, theorem, remark, table, and illustrated example in `arXiv:2312.10866v1` is formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external axiomatic pillars or unformalized sections:

- **Geometric carriers**: Euclidean triangles are modeled on `Affine.Triangle ℝ P` in arbitrary real inner-product affine spaces `(V, P)` (specializing to `ℂ` and `EuclideanSpace ℝ (Fin 2)` for planar and lattice realizations), with area given by `Affine.Simplex.volume` and metric perimeter/semiperimeter given via `T.toPolygon.perimeter` and `T.toPolygon.semiperimeter`.
- **Eisenstein and integer lattices**: Modeled in `ℂ` as `AddSubgroup.closure {1, eisensteinOmega}` (where $\omega = -\frac{1}{2} + i\frac{\sqrt{3}}{2}$) and `AddSubgroup.closure {1, Complex.I}`, together with the explicit equilateral unit-triangle tiling of `ℂ` (`upwardUnitTile`, `downwardUnitTile`).
- **Cited lattice realizability result**: The theorem cited from Aebi and Cairns (`arXiv:2309.13551`) — that every triangle with side lengths in $\sqrt{3}\,\mathbb{N}_{>0}$ and area in $\frac{\sqrt{3}}{4}\,\mathbb{N}_{>0}$ can be drawn on the Eisenstein lattice — is proved from scratch under standard Lean axioms via Euclidean-domain norm factorization in the Eisenstein integer ring `QuadraticAlgebra ℤ (-1) 1`, alongside explicit closed-form vertex formulas for all three infinite families.

## Section-to-Module Mapping

| Source section / item (`arXiv:2312.10866v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1: Introduction (perimeter-dominance, Heron triangles, Eisenstein analogue) | `Papers/arxiv_2312_10866/Defs.lean` | `trianglePerimeter`, `triangleSemiperimeter`, `HasSideLengths`, `IsPerimeterDominant`, `IsEquable`, `IsHeronTriangle`, `IsEisensteinHeronTriangle` |
| Section 2: Heron's formula & Equation `(1)` | `Papers/arxiv_2312_10866/Defs.lean` | `sixteen_mul_volume_sq_eq`, `volume_sq_eq_heron`, `volume_eq_sqrt_heron`, `eisensteinHeron_area_sq_eq`, `isPerimeterDominant_iff_lt_four_mul_sum`, `isPerimeterDominant_iff_sq_lt_sixteen_mul_sq` |
| Section 2: Equation `(2)`, Table 1, and Diophantine case analysis | `Papers/arxiv_2312_10866/MainTheorem.lean` | `three_div_sixteen_lt_inv_sum_iff`, `u_le_three_of_inv_sum`, `diophantine_uvw_iff` |
| Section 2: Main Theorem | `Papers/arxiv_2312_10866/MainTheorem.lean` | `isPerimeterDominant_and_isEisensteinHeronTriangle_iff`, `branches_pairwise_disjoint`, `equilateral_and_isPerimeterDominant_and_isEisensteinHeronTriangle_iff`, `scalene_of_caseC`, `exists_euclideanPlane_triangles_of_pell_families` |
| Section 2: Remark 1 & Table 2 (perimeters, areas, and $\sqrt{3}\,\mathbb{N}_{>0}$ area criterion) | `Papers/arxiv_2312_10866/MainTheorem.lean` | `perimeter_and_volume_exceptional`, `perimeter_and_volume_caseA`, `perimeter_and_volume_caseB`, `perimeter_and_volume_caseC`, `odd_y_of_caseA`, `two_le_and_even_x_and_odd_y_of_caseC`, `exists_volume_eq_nat_mul_sqrt_three_iff` |
| Section 2: Remark 2 (Pell equations, Chebyshev recurrences, initial 5 terms, OEIS A094347 / A001075 / A302329) | `Papers/arxiv_2312_10866/MainTheorem.lean` | `pellGenThree`, `pellGenFifteen`, `isFundamental_pellGenThree`, `isFundamental_pellGenFifteen`, `caseA_iff_exists_index`, `caseB_iff_exists_index`, `caseC_iff_exists_index`, `caseAX_add_two`, `caseBX_add_two`, `caseCX_add_two`, `map_caseAX_first_five`, `map_caseBX_first_five`, `map_caseCX_first_five`, `infinite_caseA_sideTriples`, `infinite_caseB_sideTriples`, `infinite_caseC_sideTriples` |
| Section 3: Integer vs. Eisenstein lattices, equilateral unit tiling, and lattice realizability | `Papers/arxiv_2312_10866/Defs.lean`, `Papers/arxiv_2312_10866/EisensteinLattice.lean`, `Papers/arxiv_2312_10866.lean` | `eisensteinOmega`, `eisensteinLattice`, `HasEisensteinVertices`, `HasIntegerVertices.exists_two_mul_volume_eq_nat`, `IsEisensteinHeronTriangle.not_hasIntegerVertices`, `iUnion_unitTile_convexHull`, `unitTile_vertices_eq_eisensteinLattice`, `HasEisensteinVertices.exists_volume_eq_mul_sqrt_three_div_four`, `hasEisensteinVertices_isEisensteinHeronTriangle_iff`, `IsEisensteinHeronTriangle.exists_congruent_hasEisensteinVertices`, `caseAEisensteinTriangle`, `caseBEisensteinTriangle`, `caseCEisensteinTriangle`, `hasEisensteinVertices_isPerimeterDominant_and_sides_iff`, `exists_hasEisensteinVertices_of_all_branches` |
| Figure 1: Five plotted perimeter-dominant Eisenstein lattice triangles | `Papers/arxiv_2312_10866/EisensteinLattice.lean` | `fig1EquilateralOne`, `fig1EquilateralTwo`, `fig1EquilateralThree`, `fig1IsoscelesSeven`, `fig1ScaleneThreeFiveSeven` (and `*_coords`, `*_properties`) |
