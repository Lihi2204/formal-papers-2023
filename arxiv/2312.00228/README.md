# Multi-Axis and Multi-Vector Gradient Estimations: Using Multi-Sampled Complex Unit Vectors to Estimate Gradients of Real Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of Ergun Akleman and Alan D. Freed, *Multi-Axis and Multi-Vector Gradient Estimations: Using Multi-Sampled Complex Unit Vectors to Estimate Gradients of Real Functions* (`arXiv:2312.00228v1`).

## Formalization Notes

The following discrepancies in the compiled source `main.tex` (`arXiv:2312.00228v1`, 2023-11-30) were identified and addressed during formalization:

1. **Sign of the opposing-ray term in the bidirectional line Squire–Trapp formula (Section 3.2, Equation (3), `main.tex:187`)**:
   - *Source statement*: Equation (3) writes the line complex-step approximation along opposing rays $\vec{\mathbf{n}}_k$ and $-\vec{\mathbf{n}}_k$ as
     $$\frac{\Im(F(\mathbf{p}_0 + \vec{\mathbf{n}}_k i h)) + \Im(F(\mathbf{p}_0 + (-\vec{\mathbf{n}}_k i h)))}{2h}.$$
   - *Discrepancy*: Because the directional derivative along $-\vec{\mathbf{n}}_k$ is the negative of the directional derivative along $\vec{\mathbf{n}}_k$, adding the two imaginary parts cancels the first-order derivative instead of averaging it. For example, for the linear coordinate function $F(z) = z_0$ on $\mathbb{C}^1$ at $p_0 = 0$, $v = (1)$, and $h = 1$, the exact directional derivative is $1$, whereas the printed plus-sign expression evaluates to $0$.
   - *Lean witness and repair*: Formalized in `Papers/arxiv_2312_00228/DirectionalDerivatives.lean` via `dirSquireTrappLineRaw`, the compiling counterexample `dirSquireTrappLineRaw_counterexample`, and the repaired minus-sign average `dirSquireTrappLine` with convergence theorem `tendsto_dirSquireTrappLine` and quadratic exactness `dirSquireTrappLine_quadratic`.

2. **Orthogonal-triple decomposition remark for the truncated octahedron (Section 5, `main.tex:311`)**:
   - *Source statement*: Section 5 states that the truncated octahedron (with $24$ unit vertices $\frac{1}{\sqrt{5}}(\pm \sigma(0, 1, 2))$ in $\mathbb{R}^3$) "consists of four distinct sets of perpendicular directions and can be used for multi-axis gradient estimation."
   - *Discrepancy*: While the $24$ unit vertices of the truncated octahedron form an isotropic spherical frame in $\mathbb{R}^3$ (with frame constant $K/n = 24/3 = 8$, valid for multi-vector gradient estimation) and partition into $12$ orthogonal *pairs* within the three coordinate planes, no three vertices are mutually orthogonal: any two orthogonal vertices share the same zero coordinate and span a coordinate plane, leaving no third vertex orthogonal to both.
   - *Lean verification*: Formalized in `Papers/arxiv_2312_00228/PolyhedraFrames.lean` via `truncatedOctahedronVecs`, the isotropy theorem `isIsotropicFrame_truncatedOctahedronVecs`, and the formal proof `truncatedOctahedronVecs_no_orth_triple`.

3. **Exponent typography in the fourth circle implicit function (Section 5.1, `main.tex:380`)**:
   - *Source statement*: Line 380 writes $F_3(\mathbf{p}) = (x^2 + y^2)^a - r^2 a$ alongside $F_0(\mathbf{p}) = x^2 + y^2 - r^2$ and $F_2(\mathbf{p}) = \sqrt{x^2 + y^2} - r$ for a circle of radius $r > 0$.
   - *Discrepancy*: For the zero level set $\{F_3(\mathbf{p}) = 0\}$ to coincide with the circle $x^2 + y^2 = r^2$, the additive constant is $r^{2a}$ rather than $r^2 a$. Because the constant term has zero gradient, both expressions have the identical gradient $\nabla F_3(\mathbf{p}) = 2a(x^2 + y^2)^{a-1}(x, y)$ and unit normal $\frac{(x, y)}{\|(x, y)\|}$ away from the origin.
   - *Lean formalization*: Formalized in `Papers/arxiv_2312_00228/ImplicitNormals.lean` via `circleImplicit3` and `unitNormal_circleImplicit_eq`.

## Source & Attribution

- **Title**: *Multi-Axis and Multi-Vector Gradient Estimations: Using Multi-Sampled Complex Unit Vectors to Estimate Gradients of Real Functions*
- **Author(s)**: Ergun Akleman, Alan Freed
- **Copyright**: Copyright © 2023 Ergun Akleman, Alan Freed (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.00228 (`arXiv:2312.00228v1`); arXiv math.NA (2023-11-30)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

This formalization covers the mathematical definitions, identities, convergence theorems, quadratic exactness theorems, polyhedral frame constructions, and implicit-surface unit-normal properties in Sections 1–5.1 of `arXiv:2312.00228v1` (`main.tex`), proved under standard Lean axioms:

1. **One-Dimensional and Directional Derivative Estimators (Sections 2.1, 3.1, 3.2)**:
   - Central finite-difference quotient `centralDiff1D` and Squire–Trapp complex-step estimator `squireTrappDeriv1D`, their convergence as $h \to 0$, $O(h^2)$ truncation error bounds (`abs_centralDiff1D_sub_le`, `abs_squireTrappDeriv1D_sub_le`), and exactness of `squireTrappDeriv1D` on general real quadratics (`squireTrappDeriv1D_quadratic`).
   - Directional extensions `dirCentralDiff` and `dirSquireTrapp` on `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℂ (Fin n)`, convergence to $\langle \nabla F(\mathbf{p}_0), \vec{\mathbf{n}} \rangle$, and quadratic exactness (`dirSquireTrapp_quadratic`).
   - Bidirectional line Squire–Trapp estimator: disproof of the plus-sign expression printed in Equation (3) (`dirSquireTrappLineRaw_counterexample`) and verification of the repaired minus-sign average (`dirSquireTrappLine`, `tendsto_dirSquireTrappLine`, `dirSquireTrappLine_quadratic`).

2. **Multi-Axis Gradient Estimation & 2D Half-Circle Analysis (Sections 4.1, 4.2)**:
   - Orthonormal basis representation `gradient_eq_sum_orthonormalBasis`, single-axis estimators `singleAxisCentralDiff` and `singleAxisSquireTrapp`, and explicit 2D positively oriented and reflected frames (`rotFrame2DPos`, `rotFrame2DRefl`).
   - Multi-axis gradient average identity `gradient_eq_multiAxis_avg` over $K > 0$ orthogonal transformations $M_k \in O(n)$ (`EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)`), estimators `multiAxisCentralDiff` and `multiAxisSquireTrapp`, quadratic exactness (`multiAxisSquireTrapp_quadratic`), and symmetric error cancellation (`multiAxis_error_cancellation`).
   - 2D half-circle unit vectors `halfCircleVec`, pairwise orthogonality for even $K$ (`inner_halfCircleVec_orth`), exact trigonometric sum identities (`sum_cos_sq_halfCircle`, `sum_sin_sq_halfCircle`, `sum_sin_mul_cos_halfCircle`), and closed-form exactness on $F(x, y) = x^2 + y^2$ (`halfCircleSquireTrappSum_circle`) and general 2D quadratics (`halfCircleSquireTrapp_quadratic`).

3. **Hart's Multisample Estimator, Multi-Vector Frames, Polyhedra & Implicit Normals (Sections 2.2, 2.3, 4.3, 5, 5.1)**:
   - Hart's inside-outside fractal black-box estimator `hartBlackBox` and `hartEstimator`, tangential cancellation for balanced sample sets (`hartEstimator_blackBox_balanced`), and $O(n)$ antialiasing equivariance (`hartEstimator_orthogonal_equivariant`).
   - Multi-vector gradient estimators `multiVectorCentralDiff` and `multiVectorSquireTrapp` over isotropic unit frames `IsIsotropicFrame`, convergence to $\nabla F(\mathbf{p}_0)$, quadratic exactness (`multiVectorSquireTrapp_quadratic`), and $O(n)$ equivariance (`isIsotropicFrame_orthogonal_map`).
   - Isotropy and non-orthogonality properties of 2D regular $K$-gons (`regularPolygonVec`, `isIsotropicFrame_regularPolygonVec`, `regularPolygonVec_not_orth_of_mod_four_eq_two`) and 3D regular/semiregular polyhedra (`octahedronVecs`, `tetrahedronVecs`, `cubeVecs`, `icosahedronVecs`, `dodecahedronVecs`, `truncatedOctahedronVecs`, `truncatedOctahedronVecs_no_orth_triple`).
   - Unit normal scale invariance (`unitNormal_const_mul`), equivalence of unit normals across all four circle implicit functions (`unitNormal_circleImplicit_eq`), and cosine / gray-level error bounds and characterizations (`grayLevelError_mem_Icc`, `grayLevelError_eq_one_iff`, `grayLevelError_eq_zero_iff`).

Qualitative visual rendering comparisons in Section 5.1 (`main.tex:397–408`) are empirical remarks outside the formal mathematical statements.

## Module Structure

| Module | Source Sections | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv-2312.00228.DirectionalDerivatives` | Sec. 2.1, 3.1, 3.2 | `centralDiff1D`, `squireTrappDeriv1D`, `dirCentralDiff`, `dirSquireTrapp`, `dirSquireTrappLineRaw_counterexample`, `dirSquireTrappLine` |
| `Papers.arxiv-2312.00228.MultiAxis` | Sec. 4.1, 4.2 | `gradient_eq_sum_orthonormalBasis`, `singleAxisSquireTrapp`, `rotFrame2DPos`, `rotFrame2DRefl`, `gradient_eq_multiAxis_avg`, `multiAxisSquireTrapp`, `halfCircleVec`, `sum_cos_sq_halfCircle`, `halfCircleSquireTrappSum_circle` |
| `Papers.arxiv-2312.00228.MultiVector` | Sec. 2.2, 2.3, 4.3 | `hartBlackBox`, `hartEstimator_blackBox_balanced`, `hartEstimator_orthogonal_equivariant`, `IsIsotropicFrame`, `isIsotropicFrame_of_multiAxis`, `multiVectorCentralDiff`, `multiVectorSquireTrapp`, `multiVectorSquireTrapp_quadratic` |
| `Papers.arxiv-2312.00228.PolyhedraFrames` | Sec. 5 | `regularPolygonVec`, `isIsotropicFrame_regularPolygonVec`, `regularPolygonVec_not_orth_of_mod_four_eq_two`, `octahedronVecs`, `tetrahedronVecs`, `cubeVecs`, `icosahedronVecs`, `dodecahedronVecs`, `truncatedOctahedronVecs`, `truncatedOctahedronVecs_no_orth_triple` |
| `Papers.arxiv-2312.00228.ImplicitNormals` | Sec. 5.1 | `unitNormal`, `unitNormal_const_mul`, `circleImplicit0`–`circleImplicit3`, `unitNormal_circleImplicit_eq`, `cosineError`, `grayLevelError`, `grayLevelError_mem_Icc` |
| `Papers.arxiv-2312.00228` | All | Top-level entry module re-exporting all formalization modules |

See `## Formalization Notes` for formalization notes on minor formula and geometric remarks in `arXiv:2312.00228v1`.
