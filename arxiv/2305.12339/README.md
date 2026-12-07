# Bilinear Estimate of Ozawa and Rogers for the 1D Klein–Gordon Equation and Related Lower Jacobian Estimates

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Shirong Chen, Yi C. Huang, and Shaozhen Xu, *"On the bilinear estimate of Ozawa and Rogers for the one-dimensional Klein-Gordon equation and some related lower Jacobian estimates"* (`arXiv:2305.12339v2`).

## Source & Attribution

- **Title**: *On the bilinear estimate of Ozawa and Rogers for the one-dimensional Klein-Gordon equation and some related lower Jacobian estimates*
- **Author(s)**: Shirong Chen, Yi C. Huang, Shaozhen Xu
- **Copyright**: Copyright © 2023 Shirong Chen, Yi C. Huang, Shaozhen Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.12339 (`arXiv:2305.12339v2`); arXiv math.AP (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Section-to-Module Mapping

| Source Reference | Description | Lean Module & Key Declarations |
| --- | --- | --- |
| Section 1 | Ozawa–Rogers bilinear estimate for $e^{it\sqrt{1-\Delta}}f_1 e^{it\sqrt{1-\Delta}}f_2$ with disjoint Fourier supports | [`Papers/arxiv_2305_12339/BilinearEstimate.lean`](Papers/arxiv_2305_12339/BilinearEstimate.lean): `ozawa_rogers_bilinear_estimate`, `ozawa_rogers_bilinear_estimate_lp`; [`Papers/arxiv_2305_12339/Witness.lean`](Papers/arxiv_2305_12339/Witness.lean): `exists_disjoint_fourier_witness` |
| Section 1 | New bilinear estimate with spherical unit-vector inner-product weight | [`Papers/arxiv_2305_12339/BilinearEstimate.lean`](Papers/arxiv_2305_12339/BilinearEstimate.lean): `chen_huang_xu_bilinear_estimate`, `chen_huang_xu_bilinear_estimate_lp`, `bilinear_estimate_of_jacobian_inv_bound` |
| Section 1 & Section 2 | Convexity proof via second derivatives of the Ozawa–Rogers elementary inequality | [`Papers/arxiv_2305_12339/ElementaryInequalities.lean`](Papers/arxiv_2305_12339/ElementaryInequalities.lean): `ozawaRogersAux`, `ozawaRogersAuxSecondDeriv_nonneg`, `ozawa_rogers_elementary_ineq` |
| Section 1 & Section 3 (, footnote 3) | Optimality of the exponent $3/4$ in  and failure for $\alpha < 1/2$ | [`Papers/arxiv_2305_12339/ElementaryInequalities.lean`](Papers/arxiv_2305_12339/ElementaryInequalities.lean): `optimalityAux`, `ozawa_rogers_exponent_optimal`, `ozawa_rogers_exponent_lt_half_fails` |
| Section 4 | Symmetrization, Ozawa–Rogers frequency change of variables, $L^2(\mathbb{R})$ propagator identification, and space-time $L^2$ Plancherel identity | [`Papers/arxiv_2305_12339/PlancherelIdentity.lean`](Papers/arxiv_2305_12339/PlancherelIdentity.lean): `kgChangeOfVars`, `det_kgChangeOfVarsFDeriv`, `injOn_kgChangeOfVars`, `ozawa_rogers_plancherel_identity` |
| Section 4 & Section 5 | Concavity/derivative proof of the spherical unit-vector Jacobian lower bound | [`Papers/arxiv_2305_12339/ElementaryInequalities.lean`](Papers/arxiv_2305_12339/ElementaryInequalities.lean): `kgUnitAux`, `kgUnitAuxSecondDeriv_nonpos`, `kg_unit_vector_ineq`, `kg_unit_vector_inner_ineq` |
| Section 6 | Interpolation and non-trigonometric proof of $\sigma_\alpha(\xi_1, \xi_2) \leq 2^{\alpha-1} J(\xi_1, \xi_2)$ on $\mathbb{R}$ and $\mathbb{R}^* = \mathbb{R} \cup \{\pm\infty\}$ | [`Papers/arxiv_2305_12339/JacobianEstimates.lean`](Papers/arxiv_2305_12339/JacobianEstimates.lean): `deformedChordalDistReal`, `deformedChordalDistReal_interpolation`, `kgJacobianReal_eq_div`, `ozawa_rogers_lower_jacobian_real`, `ozawa_rogers_lower_jacobian_ereal` |
| Section 6 (Remarks 6.2–6.5) | Interior constant non-sharpness, extension of $\alpha = 2$ to $\mathbb{C}$ and $\widehat{\mathbb{C}}$, sharpness of constants $1$ and $2$, and necessity of $\alpha \geq 1$ | [`Papers/arxiv_2305_12339/JacobianRemarks.lean`](Papers/arxiv_2305_12339/JacobianRemarks.lean): `deformedChordalDistEReal_le_of_mem_Ioo`, `lower_jacobian_alpha_two_complex`, `lower_jacobian_alpha_two_onePoint`, `lower_jacobian_sharp_alpha_one`, `lower_jacobian_sharp_alpha_two`, `lower_jacobian_fails_lt_one` |
