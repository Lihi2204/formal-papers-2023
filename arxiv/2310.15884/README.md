# Efficiently Generating Inverse-Wishart Matrices and Their Cholesky Factors

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Seth D. Axen, *Efficiently generating inverse-Wishart matrices and their Cholesky factors* (`arXiv:2310.15884v1`).

## Source & Attribution

- **Title**: *Efficiently generating inverse-Wishart matrices and their Cholesky factors*
- **Author(s)**: Seth D. Axen
- **Copyright**: Copyright © 2023 Seth D. Axen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.15884 (`arXiv:2310.15884v1`); arXiv stat.CO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All definitions, lemmas, theorems, corollaries, sampling algorithms, and operation-count comparisons in `arXiv:2310.15884v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Upper Cholesky factorization, Frobenius norm, Wishart & inverse-Wishart densities | `Papers/arxiv_2310_15884/CholeskyDistributions.lean` | `PosDiagUpperTriangular`, `upperCholesky`, `upperCholeskyEquiv`, `frobenius_norm_sq_eq_trace_transpose_mul`, `frobenius_norm_eq_sqrt_trace_transpose_mul`, `wishartPDFReal_eq_const_mul_kernel`, `inverseWishartPDFReal_eq_const_mul_kernel` |
| Section 2: Upper Cholesky Jacobian, Cholesky-Wishart density, Cholesky-inverse-Wishart density | `Papers/arxiv_2310_15884/CholeskyDistributions.lean` | `det_fderiv_upperCholeskyReconstructionCoordinates`, `map_upperCholesky_symmetricLebesgue`, `cholWishartMeasure`, `cholWishartPDFReal`, `cholWishartMeasure_eq_withDensity`, `cholInvWishartMeasure`, `cholInvWishartPDFReal`, `cholInvWishartMeasure_eq_withDensity` |
| Section 3.2: Triangular inversion Jacobian, triangular multiplication Jacobian, composite transformation $U_B = Z^{-1} U_\Omega$ | `Papers/arxiv_2310_15884/TriangularJacobians.lean` | `upperLeftMul`, `upperRightMul`, `det_upperLeftMul`, `det_upperRightMul`, `upperInvCoordinates`, `invertibleUpperRegion`, `abs_det_fderiv_upperInvCoordinates`, `map_upperInvCoordinates_invertibleUpperRegion`, `map_upperInvCoordinates_withDensity_posDiagUpperRegion`, `upperLeftDivCoordinates`, `abs_det_fderiv_upperLeftDivCoordinates`, `map_upperLeftDivCoordinates_withDensity_posDiagUpperRegion` |
| Section 3.1 & 3.2: Wishart Bartlett decomposition and inverse-Wishart Bartlett decomposition | `Papers/arxiv_2310_15884/BartlettDecompositions.lean` | `upperBartlettCoordinateMeasure`, `wishart_bartlett_measure_iff`, `wishart_bartlett_iff`, `invBartlettCoordinateMeasure`, `invWishart_bartlett_measure_iff`, `invWishart_bartlett_iff` |
| Section 3 & Section 4: Algorithms 1–5 and Table 1 operation-count comparison | `Papers/arxiv_2310_15884/SamplingAlgorithms.lean` | `rwishartChol`, `choleskyUpper`, `rinvwishartIndirectMatrix`, `rinvwishartIndirectChol`, `rinvwishartChol`, `rinvwishartDirectMatrix`, `rinvwishartDirectChol`, `card_upperTriangle_diag`, `card_upperTriangle_strict`, `rinvwishartIndirectOpCounts`, `rinvwishartDirectOpCounts`, `rinvwishartIndirect_total_lt_direct_of_iscov`, `rinvwishartDirect_componentwise_lt_indirect_of_not_iscov` |
