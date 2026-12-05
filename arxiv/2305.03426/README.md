# Formalization of *The R-IFSs and their attractors* (`arXiv:2305.03426v1`)

## Formalization Notes

This document records statement discrepancies identified while formalizing Nguyen Viet Hung, Mai The Duy, and Vu Thi Hong Thanh, *The R-IFSs and their attractors* (`arXiv:2305.03426v1`, 2023-05-05).

## Source & Attribution

- **Title**: *The R-IFSs and their attractors*
- **Author(s)**: Hung Nguyen Viet, Duy Mai The, Thanh Vu Thi Hong
- **Copyright**: Copyright © 2023 Hung Nguyen Viet, Duy Mai The, Thanh Vu Thi Hong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.03426 (`arXiv:2305.03426v1`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Scope

This directory contains a Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of *The R-IFSs and their attractors* (`arXiv:2305.03426v1`, 2023-05-05) by Nguyen Viet Hung, Mai The Duy, and Vu Thi Hong Thanh.

Every definition, theorem, remark, and example in the preprint is formalized (with explicit counterexamples and a sharp injective repair for Proposition 1; see `## Formalization Notes`):

- **Definitions 1–5** (`Papers/arxiv_2305_03426/Defs.lean`): Banach contractions and isometries on metric spaces, contraction iterated function systems (IFSs) and the weak Hutchinson operator, Kuratowski sequential limits, invariant sets, Hutchinson attractors, semiattractors, minimal invariant sets, the group $C$ of origin-fixing isometries on $\mathbb{R}^d$, R-IFSs $\mathcal{F}_R = \{R_1, \dots, R_m, f_1, \dots, f_n\}$, and finite isometry-word evaluations.
- **Theorems 1–4 and Remarks 1–2** (`Papers/arxiv_2305_03426/Semiattractor.lean`): relationships among Hutchinson attractors, bounded invariant sets, and semiattractors (Theorem 1), existence of infinitely many compact invariant closed balls for every R-IFS (Theorem 2), existence and uniqueness of the minimal invariant set $X_0$ (Theorem 3), the compact semiattractor property of $X_0$ (Remark 1), reduction of $X_0$ to a Hutchinson attractor when the generated isometry group is finite (Theorem 4), and embedding of any contraction IFS into an R-IFS by adjoining the identity map (Remark 2).
- **Examples 1–2 and Remark 2 Witness** (`Papers/arxiv_2305_03426/Examples.lean`): representation of the Sierpinski gasket via a two-map R-IFS (Example 1, including identification with the standard three-homothety Sierpinski gasket IFS), minimal invariant sets of fractal $n$-gon R-IFSs (Example 2), and a concrete unit-interval witness for Remark 2.
- **Cantor Target and Proposition 1** (`Papers/arxiv_2305_03426/CantorTarget.lean`, `Papers/arxiv_2305_03426/CantorTargetIFS.lean`): density of irrational planar rotation orbits on circles, R-IFS generation of the Cantor target $C = \{z \in \mathbb{R}^2 : \|z\| \in F\} = \bigcup_{r \in F} S(0, r)$, explicit counterexamples showing that step `(1)` and the Cantor-target non-IFS claim in the proof of Proposition 1 do not hold for non-injective Banach contractions (`radialFoldContraction`, `cantorTargetContractionIFS`, `exists_contractionIFS_isInvariantSet_cantorTarget`), and the sharp amended theorem establishing that $C$ is not an invariant set of any finite IFS of injective Banach contractions (`cantorTarget_not_isInvariantSet_of_injective`, `exists_rifs_minimalInvariantSet_not_injective_ifs_invariant`, `exists_injective_isContractionIFS_e2`; see `## Formalization Notes`).
- **Example 3** (`Papers/arxiv_2305_03426/RingAndCircleExamples.lean`): R-IFS representations of the Cantor ring and the unit circle under irrational planar rotations.

## Item-by-Item Correspondence

| Paper item (`The_RIFS_paper.tex`) | Lean module | Main declarations in `Papers.arxiv_2305_03426` |
|:--- |:--- |:--- |
| Definition 1 (lines 90–98) | `Defs.lean` | `IsBanachContractionWith`, `IsBanachContraction` |
| Definition 2 (lines 100–111) | `Defs.lean` | `IsContractionIFS`, `weakHutchinsonOp`, `weakHutchinsonOp_closure_eq`, `iterate_weakHutchinsonOp_eq_closure` |
| Definition 3 (lines 114–120) | `Defs.lean` | `HasKuratowskiLimit`, `hasKuratowskiLimit_iff_eq_and_eq`, `isClosed_of_hasKuratowskiLimit` |
| Definition 4 (lines 124–136) | `Defs.lean` | `IsInvariantSet`, `IsHutchinsonAttractor`, `IsSemiattractor`, `IsMinimalInvariantSet` |
| Theorem 1 (`\label{dl1}`, lines 139–151) | `Semiattractor.lean` | `isInvariantSet_of_isHutchinsonAttractor`, `eq_of_isHutchinsonAttractor_of_isInvariantSet`, `existsUnique_isHutchinsonAttractor_of_isContractionIFS`, `isSemiattractor_subset_of_isInvariantSet`, `isCompact_and_isSemiattractor_of_isHutchinsonAttractor`, `hasKuratowskiLimit_iterate_of_isSemiattractor` |
| Definition 5 (lines 155–159, 174) | `Defs.lean` | `zeroFixingIsometryGroup`, `IsRIFS`, `isometryWordEval`, `isometryWordRange` |
| Theorem 2 (`\label{dl2}`, lines 164–172) | `Semiattractor.lean` | `closedBall_isInvariantSet_of_isRIFS`, `infinite_compact_isInvariantSet_of_isRIFS` |
| Theorem 3 (`\label{dl3}`, lines 176–198) | `Semiattractor.lean` | `rifsPrefix`, `tendsto_rifsPrefix_zero`, `minimalInvariantPre`, `minimalInvariantSet`, `isCompact_minimalInvariantSet`, `isInvariantSet_minimalInvariantSet`, `isMinimalInvariantSet_minimalInvariantSet`, `existsUnique_isMinimalInvariantSet_of_isRIFS` |
| Remark 1 (lines 200–201) | `Semiattractor.lean` | `isSemiattractor_minimalInvariantSet`, `hasKuratowskiLimit_minimalInvariantSet` |
| Theorem 4 (lines 205–216) | `Semiattractor.lean` | `exists_subgroup_of_finite_isometryWordRange`, `isContractionIFS_isometryWordRange_comp`, `isHutchinsonAttractor_minimalInvariantSet_of_range_eq`, `isHutchinsonAttractor_minimalInvariantSet_of_finite_isometryWordRange` |
| Remark 2 (lines 218–220) | `Semiattractor.lean`, `Examples.lean` | `isRIFS_adjoin_id`, `minimalInvariantSet_adjoin_id_eq_attractor`, `minimalInvariantSet_adjoin_id_unitIntervalIFS_eq` |
| Example 1 (lines 222–236) | `Examples.lean` | `sierpinskiR`, `sierpinskiF`, `sierpinskiIFS`, `isRIFS_sierpinski`, `sierpinski_minimalInvariantSet_eq_attractor`, `sierpinski_minimalInvariantSet_eq_standard_gasket`, `sierpinskiVertex_mem_minimalInvariantSet`, `sierpinski_minimalInvariantSet_subset_convexHull` |
| Example 2 (lines 238–242) | `Examples.lean` | `ngonRot`, `ngonBaseF`, `ngonIFS`, `ngonRotatedIFS`, `isRIFS_ngon`, `ngon_minimalInvariantSet_eq_rotated_attractor`, `ngon_minimalInvariantSet_eq_attractor` |
| Cantor target & R-IFS representation (lines 246–258, 282–284) | `CantorTarget.lean` | `cantorTarget`, `cantorTarget_eq_biUnion_sphere`, `isCompact_cantorTarget`, `minimalInvariantSet_cantorTarget_eq` |
| Proposition 1 counterexamples & adjusted formulation (lines 276–293) | `CantorTargetIFS.lean` | `radialFoldContraction`, `not_frontier_image_subset_image_frontier_radialFoldContraction`, `cantorTargetContractionIFS`, `exists_contractionIFS_isInvariantSet_cantorTarget`, `cantorTarget_not_isInvariantSet_of_injective`, `exists_rifs_minimalInvariantSet_not_injective_ifs_invariant`, `exists_injective_isContractionIFS_e2` |
| Example 3 (`\label{newex}`, lines 295–298) | `RingAndCircleExamples.lean` | `ringExampleF`, `cantorRingSet`, `isRIFS_ringExample`, `minimalInvariantSet_ringExample_eq`, `circleExampleF`, `isRIFS_circleExample`, `minimalInvariantSet_circleExample_eq` |

## 1. Proposition 1 (`The_RIFS_paper.tex`, lines 277–293, `arXiv:2305.03426v1`)

### Source statement and proof step

Proposition 1 (`The_RIFS_paper.tex`, lines 277–280) states:

> *There are R-IFSs of which the minimal invariant sets are not the invariants of any IFS consisting of a system of Banach contractions.*

In the proof (lines 282–293), the authors consider the R-IFS on $\mathbb{R}^2$ consisting of an irrational rotation $g$ by angle $2\pi\alpha$ ($\alpha \in \mathbb{R} \setminus \mathbb{Q}$) and the two radial contractions
$$f_1(x, y) = \left(\frac{\sqrt{x^2 + y^2}}{3}, 0\right), \qquad f_2(x, y) = \left(\frac{\sqrt{x^2 + y^2}}{3}, 0\right) + \left(\frac{2}{3}, 0\right).$$

- **First part of the proof (lines 282–284)**: The minimal invariant set $X_0$ of $\{g; f_1, f_2\}$ is the Cantor target $C = \{z \in \mathbb{R}^2 : \|z\| \in F\}$, where $F \subset [0, 1]$ is the middle-third Cantor set. This holds unconditionally and is formalized in `Papers.arxiv_2305_03426.minimalInvariantSet_cantorTarget_eq` (`Papers/arxiv_2305_03426/CantorTarget.lean`).
- **Second part of the proof (lines 285–292)**: Assuming $C = \bigcup_{i=1}^n h_i(C)$ for a finite IFS $\{h_1, \dots, h_n\}$ of Banach contractions on $\mathbb{R}^2$, step `(1)` (line 288) asserts that for every $i = 1, \dots, n$,
  $$\partial(h_i(D_{x_0})) \subseteq h_i(\partial D_{x_0}),$$
  where $D_{x_0} = \overline{B}(0, 1)$ is the closed unit disk, and deduces $h_i(D_{x_0}) \subseteq C_{x_i^*}$ for a single circle $C_{x_i^*} = S(0, r_i^*)$ ($r_i^* \in F$).

### Discrepancy for general (non-injective) Banach contractions

For general Banach contractions on $\mathbb{R}^2$ without injectivity, both step `(1)` and the conclusion that $C$ is not an invariant set of any contraction IFS admit explicit counterexamples:

1. **Counterexample to step `(1)`**: Define $h : \mathbb{R}^2 \to \mathbb{R}^2$ by
   $$h(z) = \frac{1}{4} \max\!\bigl(0, 1 - \|z\|^2\bigr)\, e_0.$$
   In `Papers/arxiv_2305_03426/CantorTargetIFS.lean`, `Papers.arxiv_2305_03426.isBanachContractionWith_radialFoldContraction` proves that $h$ is a Banach contraction on $\mathbb{R}^2$ with contraction ratio $1/2$, `radialFoldContraction_image_sphere` proves $h(\partial D_1) = \{0\}$, and `not_frontier_image_subset_image_frontier_radialFoldContraction` proves that the topological frontier of $h(D_1) = [0, 1/4] \times \{0\}$ in $\mathbb{R}^2$ is not contained in $h(\partial D_1) = \{0\}$.
2. **Counterexample to the Cantor-target non-IFS claim for general Banach contractions (`The_RIFS_paper.tex`, lines 276, 285–292)**: Using $100$ Lipschitz angular fold maps covering $S(0, 1)$ together with three piecewise-affine radial contractions into $F$ (ratio $1/3$ for $F \cap [0, 1/3]$, and two maps of ratio $1/3$ mapping $F \cap [2/3, 1]$ onto $F \cap [2/3, 7/9]$ and $F \cap [8/9, 1]$), `Papers.arxiv_2305_03426.cantorTargetContractionIFS` constructs a $300$-branch finite IFS of Banach contractions on $\mathbb{R}^2$ (`isContractionIFS_cantorTargetContractionIFS`) whose unique Hutchinson attractor and compact invariant set is the Cantor target $C$ (`isHutchinsonAttractor_cantorTargetContractionIFS`, `isInvariantSet_cantorTargetContractionIFS`, packaged in `exists_contractionIFS_isInvariantSet_cantorTarget`).

### Sharp amended statement

When the Banach contractions $h_i$ of the candidate IFS are additionally assumed to be **injective** (for example, contracting similarities on $\mathbb{R}^2$), each branch maps circles of positive radius onto entire circles rather than collapsing or folding them, so no finite injective contraction IFS can have $C$ as an invariant set. This sharp amended theorem (together with a non-vacuity witness showing injective contraction IFSs exist on $\mathbb{R}^2$) is proved under standard Lean axioms in `Papers/arxiv_2305_03426/CantorTargetIFS.lean`:

- `Papers.arxiv_2305_03426.cantorTarget_not_isInvariantSet_of_injective`
- `Papers.arxiv_2305_03426.exists_rifs_minimalInvariantSet_not_injective_ifs_invariant`
- `Papers.arxiv_2305_03426.exists_injective_isContractionIFS_e2`
