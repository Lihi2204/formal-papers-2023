# Grand Motzkin paths and $\{0,1,2\}$-trees -- a simple bijection

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Helmut Prodinger, *"Grand Motzkin paths and $\{0,1,2\}$-trees -- a simple
bijection"* ([arXiv:2308.07884](https://arxiv.org/abs/2308.07884), version `arXiv:2308.07884v1`) in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope

All definitions, bijections, enumerative theorems, formal power series / formal Laurent residue
extractions, and complex contour-integral chains from Sections 1–3 (including Figures 1, 2, and 3)
are formalized unconditionally in Lean 4.

## Source & Attribution

- **Title**: *Grand Motzkin paths and $\{0,1,2\}$-trees -- a simple bijection*
- **Author**: Helmut Prodinger
- **Source**: https://arxiv.org/abs/2308.07884 (`arXiv:2308.07884` / `arXiv:2308.07884v1`); arXiv math.CO (2023)
- **Copyright**: Copyright © 2023 Helmut Prodinger (retained by the author under CC BY 4.0)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0),
  https://creativecommons.org/licenses/by/4.0/
  (legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original author or copyright holder is implied.

## Section-to-Module Mapping

| Source location (`main.tex`, `arXiv:2308.07884v1`) | Lean module | Main declarations |
| --- | --- | --- |
| Section 1, lines 100–177 & Figure 1 | [`TreesPaths.lean`](Papers/arxiv_2308_07884/TreesPaths.lean) | `StepWalk`, `MotzkinPathToLevel`, `OrdinaryMotzkinPath`, `figureOnePaths`, `card_ordinaryMotzkinPath_four`, `firstReturnEquiv`, `card_ordinaryMotzkinPath`, `OrderedTreeOfNodes`, `UnaryBinaryTree`, `deutschShapiroEquiv`, `card_unaryBinaryTree_succ` |
| Section 2, lines 178–229 & Figure 2 (lines 182–227) | [`TreesPaths.lean`](Papers/arxiv_2308_07884/TreesPaths.lean) | `LengthSplit`, `MotzkinChain`, `splitLastZeroEquiv`, `motzkinPathToLevelDecompEquiv`, `card_motzkinPathToLevel` |
| Section 2, lines 232–272 & Figure 3 (lines 236–256) | [`GrandMotzkinBijection.lean`](Papers/arxiv_2308_07884/GrandMotzkinBijection.lean) | `GrandMotzkinPath`, `minDepth`, `firstMinTime`, `lastMinTime`, `grandMotzkinMinDepthZeroEquiv`, `splitFirstMinEquiv`, `grandMotzkinThreePartEquiv`, `grandMotzkinAtDepthEquiv`, `IsSuperRootedUnaryBinaryTree`, `SuperRootedUnaryBinaryTree`, `OddUnaryBinaryTreeList`, `grandMotzkinEquivOddTreeList`, `grandMotzkinEquivSuperTree`, `card_grandMotzkinPath` |
| Section 1, lines 156–173 & Section 2, lines 229, 257–268 | [`GeneratingSeries.lean`](Papers/arxiv_2308_07884/GeneratingSeries.lean) | `unaryBinaryTreeSeries`, `orderedTreeSeries`, `levelMotzkinSeries`, `grandMotzkinSeries`, `superTreeSeries`, `unaryBinaryTreeSeries_eq`, `orderedTreeSeries_sq_add_X`, `one_sub_sq_mul_grandMotzkinSeries`, `hasSum_grandMotzkinSeries`, `motzkinDiscriminant_mul_grandMotzkinSeries_sq`, `grandMotzkinSeries_eq_invOfUnit_posSqrt` |
| Section 3, lines 273–295 (trinomials & formal residues) | [`TrinomialResidue.lean`](Papers/arxiv_2308_07884/TrinomialResidue.lean) | `trinomialCoeff`, `intTrinomialCoeff`, `prodingerSubst`, `unaryBinaryTreeSeries_eq_lagrangeSeries`, `derivative_prodingerSubst`, `coeff_grandMotzkinSeries_eq_centralTrinomial`, `coeff_unaryBinaryTreeSeries_pow`, `motzkin_eq_intTrinomialCoeff_sub`, `coeff_levelMotzkinSeries` |
| Section 3, lines 279–295 (complex contour integrals) | [`TrinomialContour.lean`](Papers/arxiv_2308_07884/TrinomialContour.lean) | `complexMotzkin`, `complexUnaryBinary`, `complexGrandMotzkin`, `complexSubst`, `deformedCircleCurve`, `windingNumber_deformedCircle_eq_one`, `integral_deformedCircle_eq_circleIntegral`, `contour_chain_grandMotzkin`, `cauchy_integral_complexGrandMotzkin`, `contour_chain_unaryBinary_pow` |
| Sections 1–3 (enumerative bridges) | [`EnumerativeBridges.lean`](Papers/arxiv_2308_07884/EnumerativeBridges.lean) | `coeff_orderedTreeSeries_eq_card`, `coeff_unaryBinaryTreeSeries_eq_card`, `coeff_levelMotzkinSeries_eq_card`, `card_motzkinPathToLevel_eq_intTrinomialCoeff`, `UnaryBinaryTreeTuple`, `coeff_unaryBinaryTreeSeries_pow_eq_card`, `card_unaryBinaryTreeTuple_eq_intTrinomialCoeff`, `coeff_grandMotzkinSeries_eq_card`, `card_grandMotzkinPath_eq_centralTrinomial`, `card_superRootedUnaryBinaryTree_eq_centralTrinomial`, `coeff_superTreeSeries_eq_card` |
