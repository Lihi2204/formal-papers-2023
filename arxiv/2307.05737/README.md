# D'Alembert-Lagrange Principle for Point Masses Yields Weighted Balancing Unit Vectors in $\mathbb{R}^3$

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Anastasios N. Zachos, *D'Alembert-Lagrange principle for point masses yields a system of weighted balancing unit vectors in the three dimensional Euclidean Space* (`arXiv:2307.05737v1`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record discrepancies found in the compiled text of `main.tex` (`arXiv:2307.05737v1`) during formalization, together with compiling counterexamples on the intended geometric domains and the adjusted formulations formalized in `Papers/arxiv_2307_05737/`.

### 1. Unoriented Angles in the Intermediate Sine Equation of Theorem 1

- **Location**: `main.tex`, Section 2, lines 124, 137, and 165–180 (proof of Theorem 1, Eq. (2.3)).
- **Note**: The text sets $\alpha_{i0j} \equiv \angle A_i A_0 A_j$ with $0 < \alpha_{j0i} < \pi$ (unoriented angle in $(0, \pi)$) and applies the angle-addition identity $\angle A_j A_0 A_i = \angle A_j A_0 A_k + \angle A_k A_0 A_i$ to deduce the sine equation
  $$\sum_{i=1}^{m} b_i \sin \alpha_{j0i} = 0.$$
  For unoriented angles $\alpha_{j0i} \in [0, \pi]$, every sine term satisfies $\sin \alpha_{j0i} \ge 0$, so the weighted sum with positive weights $b_i > 0$ cannot vanish unless all rays are collinear.
- **Counterexample**: `Papers.arxiv_2307_05737.equilateral_unoriented_sum_sin_ne_zero` in `Papers/arxiv_2307_05737/PlanarLagrangeMach.lean`. For the regular equilateral triangle equilibrium around $A_0 = (0, 0)$ with vertices at angles $0, 2\pi/3, 4\pi/3$ and equal unit weights $b_i = 1$, all standing equilibrium assumptions hold (`equilateral_nonvacuity_witness`), yet using unoriented angles yields $\sum_{i=1}^3 \sin(\angle A_1 A_0 A_i) = \sqrt{3} \ne 0$.
- **Formalization**: Measuring $\alpha_{j0i}$ as the oriented planar angle `planarOrientation.oangle (A j - A₀) (A i - A₀)` in `Real.Angle` restores exact angle addition, the cancellation step (`sin_oangle_mul_sum_sin_oangle_eq_zero`), and the sine equation (`sum_sin_oangle_eq_zero_of_sum_cos_oangle_eq_zero`), yielding Theorem 1 unconditionally (`dalembertLagrangeMach_planar`).

### 2. Radius Bound $R = I = \mathrm{inj}(M)$ for Geodesic Uniqueness in Theorem 2

- **Location**: `main.tex`, Section 2, lines 194–196 and 199–209 (setup and statement of Theorem 2).
- **Note**: The setup takes a bounded connected region $D \subset B_{X; I}$ inside an open geodesic ball of radius $R = I = \mathrm{inj}(M)$ containing $\{A_0, A_1, \ldots, A_m\}$ and asserts that every geodesic arc connecting points in $D$ is a unique shortest segment so that $\exp_{A_0}^{-1}(A_i)$ is well defined. However, points inside a ball of radius $I$ can be at distance up to $2 I > I$, reaching or exceeding the cut locus of $A_0$.
- **Counterexample**: `Papers.arxiv_2307_05737.sphere_two_inj_ball_counterexample` in `Papers/arxiv_2307_05737/SurfaceLagrangeMach.lean`. On the round unit 2-sphere $S^2 \subset \mathbb{R}^3$ equipped with its intrinsic Riemannian metric, $\mathrm{inj}(S^2) = \pi$ (`injectivityRadius_sphere_two`), the open disk $B(X, \pi)$ centered at the North pole $X = (0, 0, 1)$ is bounded and connected, and the antipodal equatorial points $A_0 = (1, 0, 0)$ and $A_1 = (-1, 0, 0)$ both lie in $B(X, \pi)$ at distance $\pi/2 < \pi$ from $X$. Yet $\mathrm{dist}(A_0, A_1) = \pi$, $A_1 \notin \exp_{A_0}(B(0, \pi))$, and two distinct minimizing great-circle geodesics join $A_0$ to $A_1$.
- **Formalization**: Requiring $D \subseteq B(X, R)$ with $2 R \le I \le \mathrm{inj}(M)$ on a complete Riemannian manifold (so $\mathrm{dist}(A_i, A_0) < I$ for all $i$ by the triangle inequality), or directly assuming overlapping normal balls around $A_0$ and each $A_i$ without completeness, ensures $\exp_{A_0}^{-1}(A_i)$ is well defined and smooth and yields Theorem 2 (`dalembertLagrangeMach_surface`, `dalembertLagrangeMach_manifold`), witnessed on $S^2 \subset \mathbb{R}^3$ by `sphere_two_dalembertLagrangeMach_witness`.

### 3. Unsigned Elevation Angles and Negative Projection-Branch Sign in Section 3

- **Location**: `main.tex`, Section 3, lines 227–233 and 347–363 (definition of $\alpha_{i,j0k}$, $c_{i,j0k}$, and proof of Theorem 3, Eq. (3.15)).
- **Discrepancy (a) — Unsigned elevation angle**: Defining $\alpha_{k, 102} \equiv \angle A_k A_0 A_{k, 102}$ as an unsigned angle in $[0, \pi/2]$ forces $\sin \alpha_{k, 102} \ge 0$, so the third scalar balancing equation $\sum_{k=1}^m b_k \sin \alpha_{k, 102} = 0$ cannot hold on any non-coplanar equilibrium with positive weights.
  - **Counterexample**: `Papers.arxiv_2307_05737.regularTetrahedron_unsigned_elevation_sum_sin_ne_zero` in `Papers/arxiv_2307_05737/SpatialLagrangeMach.lean`. On the regular tetrahedron equilibrium around $A_0 = 0$ with equal unit weights (`regularTetrahedron_spatial_witness`), the unsigned elevation-angle sine sum is strictly positive.
  - **Formalization**: Defining `elevationAngle e₂ u = Real.arcsin ⟪u, e₂⟫` in $[-\pi/2, \pi/2]$ and `azimuthAngle e₀ e₁ u` in $(-\pi, \pi]$ relative to the adapted orthonormal frame $(e_0, e_1, e_2)$ yields the exact spherical-coordinate representation (`orthonormal_triple_spherical_coords`), all three scalar equations (`sum_cos_cos_eq_zero_of_directional`, `sum_cos_sin_eq_zero_of_directional`, `sum_sin_elevation_eq_zero_of_directional`), and Theorem 3 (`dalembertLagrangeMach_spatial_of_noncoplanar`, `dalembertLagrangeMach_spatial`).
- **Discrepancy (b) — Sign of the obtuse branch of $c_{i,j0k}$**: Line 231 defines the negative-projection branch as $-\delta \xi_k \cos \omega_{i,j0k} \cos \alpha_{i,j0k}$ using the original obtuse angle $\omega_{i,j0k} = \angle A_{i,j0k} A_0 A_j$ (where $\cos \omega_{i,j0k}$ is already negative) rather than the acute reflected angle $\pi - \omega_{i,j0k}$, which flips the sign from negative to positive.
  - **Counterexample**: `Papers.arxiv_2307_05737.spatialProjCoeff_raw_neg_branch_ne_inner` in `Papers/arxiv_2307_05737/SpatialLagrangeMach.lean`. For vertices $A_0, A_1$ of the regular tetrahedron around $0$ with $\delta = 1$, $\langle u(0, A_0), u(0, A_1) \rangle = -1/3$, whereas $-\cos \omega \cos \alpha = +1/3 \ne -1/3$.
  - **Formalization**: Replacing $\omega_{i,j0k}$ by the reflected azimuth angle $\angle A_{i', j0k} A_0 A_j = \pi - \omega_{i,j0k}$ in the negative branch (`spatialProjCoeff`) makes both branches agree with $\delta \langle u(A_0, A_i), u(A_0, A_j) \rangle$ (`spatialProjCoeff_eq_mul_inner`).

### 4. Explicit Positivity and Pairwise Distinctness Hypotheses in Lemma 1

- **Location**: `main.tex`, Section 1, lines 75 and 92–107 (Problem 1 and Lemma 1).
- **Note**: The source text leaves implicit that the physical weights satisfy $b_i > 0$ (uniqueness in Lemma 1(I) fails when $b_i = 0$ for all $i$) and that the $m$ anchor points $\{A_1, \ldots, A_m\}$ are pairwise distinct (if two anchors coincide, e.g., $A_1 = A_2 = 0$ with $b_1 = b_2 = 1$ and $A_3 = (1,0,0)$ with $b_3 = 3/2$, the dominance inequality $\|\sum_{j \ne i} b_j u(A_j, A_i)\| > b_i$ holds at every index $i$, yet the minimizer is $A_0 = 0 \in \{A_1, A_2, A_3\}$, violating Lemma 1(II)(a)).
- **Formalization**: `WeightedFermat.lean` (`existsUnique_isWeightedFermatPoint`, `weightedFermatPoint_not_mem_and_balancing`, `weightedFermat_R3_char`) makes `0 < b i` (or `0 ≤ b i` where sufficient) and `Set.InjOn A s` / `Function.Injective A` explicit.

### 5. Minor Typographical Index Slips Noted

The compiled text also contains minor notational typos that are normalized transparently in the formalization without affecting mathematical truth: $\delta \xi_i$ for $\delta \xi_j$ in `main.tex:155`; the two-argument notation $\exp_{A_0}^{-1}(A_0, A_i)$ for $\exp_{A_0}^{-1}(A_i)$ in `main.tex:202`; doubled $\delta \xi_k$ in `main.tex:278`; and $b_i$ under $\sum_{k=1}^m$ in `main.tex:300, 328, 334, 341, 353, 357–361`.

## Source & Attribution

- **Title**: *D'Alembert-Lagrange principle for point masses yields a system of weighted balancing unit vectors in the three dimensional Euclidean Space*
- **Author(s)**: Anastasios N. Zachos
- **Copyright**: Copyright © 2023 Anastasios N. Zachos (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.05737 (`arXiv:2307.05737v1`); arXiv math.GM (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

Every compiled mathematical result in `main.tex` (`arXiv:2307.05737v1`) is formalized and proved under standard Lean axioms inside `namespace Papers.arxiv_2307_05737`, using canonical Euclidean spaces (`EuclideanSpace ℝ (Fin 2)`, `EuclideanSpace ℝ (Fin 3)`), oriented and unoriented angles (`Orientation.oangle`, `InnerProductGeometry.angle`), and smooth Riemannian manifolds (`IsManifold`, `IsRiemannianManifold`, `TauCeti.Manifold.IsNormalDomain`, `riemannianExp`, `riemannianLog`, `mgradient`, `TauCeti.IsIsometricEmbedding`, `TauCeti.Manifold.injectivityRadius`):

- **Problem 1 & Lemma 1 (`WeightedFermat.lean`)**: The weighted Fermat problem (`IsWeightedFermatPoint`, `pulleyPotential_R3_eq`), strict convexity for positive weights and non-collinear anchors (`strictConvexOn_pulleyPotential`), existence and uniqueness (`existsUnique_isWeightedFermatPoint`), exteriority and balancing under the dominance inequality (`weightedFermatPoint_not_mem_and_balancing`), full equivalence with weighted balancing away from anchors (`isWeightedFermatPoint_iff_sum_smul_unitVec_eq_zero_of_ne`), specialization to non-coplanar points in $\mathbb{R}^3$ (`weightedFermat_R3_char`), and a concrete regular-tetrahedron witness (`regularTetrahedron_weightedFermat_witness`).
- **Section 2 — Planar Theorem 1 & Corollary 1 (`PlanarLagrangeMach.lean`)**: Virtual displacements (`virtualStep`), orthogonal projections onto anchor rays (`orthProjOntoLine`), piecewise projection coefficients `c_{i,j}` (`planarProjCoeff`), the oriented-angle trigonometric derivation of the cosine and sine virtual-work equations (`sum_cos_oangle_eq_zero_of_projCoeff_sum`, `sum_sin_oangle_eq_zero_of_sum_cos_oangle_eq_zero`, `planar_cos_sin_imply_balancing`), Theorem 1 (`dalembertLagrangeMach_planar`, `dalembertLagrangeMach_planar_of_projCoeff_sum`, `isDALEquilibrium_planar_iff_balancing`), Corollary 1 (`lagrangeMach_planar_unweighted_three`), and an equilateral-triangle witness (`equilateral_nonvacuity_witness`).
- **Section 2 — Smooth Surface Theorem 2 (`SurfaceLagrangeMach.lean`)**: Intrinsic pulley potential (`surfacePulleyPotential`) and virtual-work equilibrium (`IsSurfaceDALEquilibrium`), distance-gradient symmetry on overlapping normal balls (`mgradient_dist_right_eq_neg_unit_riemannianLog`), injectivity-radius normal-ball bridges (`isNormalDomain_ball_of_le_injectivityRadiusAt`, `exists_normalDomain_pair_of_ball_half_inj`), exact tangent-space reduction via $\exp_{A_0}^{-1}$ (`isSurfaceDALEquilibrium_iff_isDALEquilibrium_tangentSpace`), Theorem 2 on general smooth Riemannian manifolds (`dalembertLagrangeMach_manifold`) and on smooth embedded 2-dimensional surfaces $M \subset \mathbb{R}^3$ under $2 R \le I \le \mathrm{inj}(M)$ (`dalembertLagrangeMach_surface`), plus the round unit 2-sphere witness (`sphere_two_dalembertLagrangeMach_witness`).
- **Section 3 — Spatial Theorem 3 (`SpatialLagrangeMach.lean`)**: Two-step orthogonal projection geometry (`orthProjOntoPlane`, `spatialLineProj`, `spatialTwoStepProj`, `spatialTwoStepProj_eq`), repaired piecewise 3D coefficients (`spatialProjCoeff`), adapted orthonormal spherical-coordinate frame and derivation of the three scalar balancing equations (`sum_cos_cos_eq_zero_of_directional`, `sum_cos_sin_eq_zero_of_directional`, `sum_sin_elevation_eq_zero_of_directional`, `dalembertLagrangeMach_spatial_of_noncoplanar`), unconditional Theorem 3 (`dalembertLagrangeMach_spatial`, `dalembertLagrangeMach_spatial_of_projCoeff_sum`), equivalence with the weighted Fermat-Torricelli solution (`isDALEquilibrium_spatial_iff_isWeightedFermatPoint`), and a regular-tetrahedron witness (`regularTetrahedron_spatial_witness`).

Statement and proof discrepancies encountered in `arXiv:2307.05737v1` (with compiling counterexamples and adjusted formulations) are documented in `## Formalization Notes`.

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2307_05737/Defs.lean` | `unitVec`, `reflectPoint`, `pulleyPotential`, `IsDALEquilibrium`, `IsDirectionalWorkEquilibrium`, core inner-product balancing |
| `Papers/arxiv_2307_05737/WeightedFermat.lean` | Problem 1, Lemma 1 (existence, uniqueness, dominance exteriority, balancing), $\mathbb{R}^3$ specialization, regular tetrahedron witness |
| `Papers/arxiv_2307_05737/PlanarLagrangeMach.lean` | Section 2 planar pulley geometry, oriented-angle trigonometric proof of Theorem 1, Corollary 1, equilateral witness, unoriented-angle counterexample |
| `Papers/arxiv_2307_05737/SurfaceLagrangeMach.lean` | Section 2 smooth surface & Riemannian manifold Theorem 2, distance-gradient symmetry, injectivity-radius bridges, $S^2$ witness & $R = \mathrm{inj}(S^2)$ counterexample |
| `Papers/arxiv_2307_05737/SpatialLagrangeMach.lean` | Section 3 two-step 3D projection geometry, adapted spherical frame & coordinate proof of Theorem 3, Fermat equivalence, regular tetrahedron witness & Section 3 counterexamples |
