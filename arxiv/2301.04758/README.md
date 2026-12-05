# High-Order Mixed Finite Element Variable Eddington Factor Methods

Lean 4 formalization of the mathematical results from Samuel Olivier and Terry S. Haut,
*High-Order Mixed Finite Element Variable Eddington Factor Methods* (`arXiv:2301.04758`,
`doc.tex`).

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled source of Samuel
Olivier and Terry S. Haut, *High-Order Mixed Finite Element Variable Eddington Factor Methods*,
`arXiv:2301.04758` (`doc.tex`), together with formalized
counterexamples and sharp amended statements in `Papers/arxiv_2301_04758/`. Note: the staged
compiled source (`doc.tex`, accompanied by `style.sty` dated `2023-03-27` and containing
post-review response blocks) is a revised arXiv version whose exact `vN` revision suffix is not
recorded in `SOURCE_LICENSE.txt`.

### 1. Missing $1/J$ factor in the cotangent basis formula (Appendix A, line 1595)

- **Source statement (`doc.tex`, line 1595)**: Using the tangent basis vectors
  $\mathbf{t}_1, \mathbf{t}_2$ (columns of the element Jacobian $\mathbf{F}$) and cotangent basis
  vectors $\mathbf{n}_1, \mathbf{n}_2$ (rows of $\mathbf{F}^{-1}$, satisfying
  $\mathbf{t}_i \cdot \mathbf{n}_j = \delta_{ij}$), the preprint writes
  $$\mathbf{n}_1 = \mathbf{t}_2 \times \hat{\mathbf{e}}_3, \qquad \mathbf{n}_2 = \hat{\mathbf{e}}_3 \times \mathbf{t}_1.$$
- **Note**: For a planar diffeomorphism with Jacobian determinant $J = \det(\mathbf{F})$,
  using the paper's 1-based matrix indexing ($F_{11} = \partial x / \partial \xi$,
  $F_{12} = \partial x / \partial \eta$, $F_{21} = \partial y / \partial \xi$,
  $F_{22} = \partial y / \partial \eta$), the $90^\circ$ rotations
  $\mathbf{t}_2 \times \hat{\mathbf{e}}_3 = (F_{22}, -F_{12})$ and
  $\hat{\mathbf{e}}_3 \times \mathbf{t}_1 = (-F_{21}, F_{11})$ equal $J\mathbf{n}_1$ and
  $J\mathbf{n}_2$, respectively, rather than $\mathbf{n}_1$ and $\mathbf{n}_2$. The subsequent
  derivation in lines 1598–1615 implicitly uses the scaled quantities $J\mathbf{n}_i$.
- **Counterexample**: For the uniform scaling $T(\xi) = 2\xi$ ($J = 4$),
  $\mathbf{n}_1 = (1/2, 0)$ whereas $\mathbf{t}_2 \times \hat{\mathbf{e}}_3 = (2, 0)$. Formalized
  in `Papers.arxiv_2301_04758.cotangentBasis_zero_scaleTwo_ne_unscaled_rot`
  ([`PiolaTransform.lean`](Papers/arxiv_2301_04758/PiolaTransform.lean)).
- **Formalized statement**: $J \mathbf{n}_1 = \mathbf{t}_2 \times \hat{\mathbf{e}}_3$ and
  $J \mathbf{n}_2 = \hat{\mathbf{e}}_3 \times \mathbf{t}_1$ whenever $J \neq 0$. Formalized in
  `Papers.arxiv_2301_04758.jacobianDet_smul_cotangentBasis_zero` and
  `Papers.arxiv_2301_04758.jacobianDet_smul_cotangentBasis_one`
  ([`PiolaTransform.lean`](Papers/arxiv_2301_04758/PiolaTransform.lean)).

### 2. Missing factor of 2 in the off-diagonal MMS second angular moment (Section 7.1, line 1155)

- **Source statement (`doc.tex`, lines 1121–1122 and 1154–1156)**: For the manufactured angular flux
  $\psi(\mathbf{x}, \hat{\Omega}) = \frac{1}{4\pi}[\alpha(\mathbf{x}) + \hat{\Omega} \cdot
  \vec{\beta}(\mathbf{x}) + (\hat{\Omega} \otimes \hat{\Omega}): \mathbf{\Theta}(\mathbf{x})]$,
  the preprint states
  $$\mathbf{P}(\mathbf{x}) = \frac{\alpha(\mathbf{x})}{3}\mathbf{I} + \frac{1}{15} \begin{bmatrix} 3\Theta_{11}(\mathbf{x}) + \Theta_{22}(\mathbf{x}) & \Theta_{12}(\mathbf{x}) \\ \Theta_{21}(\mathbf{x}) & \Theta_{11}(\mathbf{x}) + 3\Theta_{22}(\mathbf{x}) \end{bmatrix}.$$
- **Note**: Expanding $(\hat{\Omega} \otimes \hat{\Omega}) : \mathbf{\Theta}$ produces the
  cross term $\Omega_1 \Omega_2 (\Theta_{12} + \Theta_{21})$. Integrating against
  $\Omega_1 \Omega_2$ over $\mathbb{S}^2$ yields
  $\frac{1}{4\pi}\int_{\mathbb{S}^2} \Omega_1^2 \Omega_2^2 \,\mathrm{d}\Omega = \frac{1}{15}$, so
  $P_{12} = P_{21} = \frac{1}{15}(\Theta_{12} + \Theta_{21})$. For symmetric $\mathbf{\Theta}$
  (as in Eq. ), this equals $\frac{2}{15}\Theta_{12}$ rather than
  $\frac{1}{15}\Theta_{12}$.
- **Counterexamples**: For any symmetric $\mathbf{\Theta}$ with $\Theta_{12} \neq 0$,
  $P_{12} \neq \frac{1}{15}\Theta_{12}$; in particular, for the paper's manufactured
  $\mathbf{\Theta}(\mathbf{x})$ at $\mathbf{x} = (9/40, 31/40) \in [0, 1]^2$,
  $\Theta_{12}(\mathbf{x}) = -1$. Formalized in
  `Papers.arxiv_2301_04758.mmsSecondMoment_zero_one_ne_one_fifteenth` and
  `Papers.arxiv_2301_04758.mmsSecondMoment_mmsTheta_ne_one_fifteenth_at_witness`
  ([`ManufacturedSolutions.lean`](Papers/arxiv_2301_04758/ManufacturedSolutions.lean)).
- **Formalized statement**: $P_{12} = P_{21} = \frac{1}{15}(\Theta_{12} + \Theta_{21})$ in general,
  and $P_{12} = \frac{2}{15}\Theta_{12}$ when $\mathbf{\Theta}$ is symmetric (using 0-based `Fin 2`
  indices `(0, 1)` and `(1, 0)` in Lean). Formalized in
  `Papers.arxiv_2301_04758.mmsSecondMoment_zero_one`,
  `Papers.arxiv_2301_04758.mmsSecondMoment_one_zero`, and
  `Papers.arxiv_2301_04758.mmsSecondMoment_zero_one_of_isSymm`
  ([`ManufacturedSolutions.lean`](Papers/arxiv_2301_04758/ManufacturedSolutions.lean)).

### 3. Insufficient offset $\delta = 1.25$ for positivity of the MMS angular flux (Section 7.1, line 1144)

- **Source statement (`doc.tex`, lines 1121–1144)**: With $\alpha(\mathbf{x}) = \sin(\pi x)
  \sin(\pi y) + \delta$, $\zeta = 0.1$, $\omega = 0.05$, and $\mathbf{x} \in [0, 1]^2$, the
  preprint states that "$\delta = 1.25$ is used to ensure $\psi > 0$".
- **Note**: On $[0, 1]^2 \times \mathbb{S}^2$, the linear and quadratic anisotropy terms
  $\hat{\Omega} \cdot \vec{\beta}(\mathbf{x})$ and
  $(\hat{\Omega} \otimes \hat{\Omega}) : \mathbf{\Theta}(\mathbf{x})$ can simultaneously be
  negative with combined magnitude exceeding $\alpha(\mathbf{x})$.
- **Counterexample**: At $\mathbf{x} = (9/40, 31/40) \in [0, 1]^2$ and unit direction
  $\hat{\Omega} = (\frac{\sqrt{2}}{2}, \frac{\sqrt{2}}{2}, 0) \in \mathbb{S}^2$, we have
  $\psi(\mathbf{x}, \hat{\Omega}) < 0$. Formalized in
  `Papers.arxiv_2301_04758.mmsPsi_paper_neg_at_witness`
  ([`ManufacturedSolutions.lean`](Papers/arxiv_2301_04758/ManufacturedSolutions.lean)).
- **Formalized statement**: Choosing any $\delta > \sqrt{2} + \frac{3}{2}$ guarantees
  $\psi(\mathbf{x}, \hat{\Omega}) > 0$ for all $\mathbf{x} \in [0, 1]^2$ and
  $\hat{\Omega} \in \mathbb{S}^2$. Formalized in
  `Papers.arxiv_2301_04758.mmsPsi_pos_of_delta_gt`
  ([`ManufacturedSolutions.lean`](Papers/arxiv_2301_04758/ManufacturedSolutions.lean)).

### 4. Two notational/indexing discrepancies in the single-element inf-sup analysis (Appendix B.2, lines 1849 and 1860)

#### 4a. Set union instead of direct sum for $N(\mathbf{D})$ on $W_1 \times Y_0$ (line 1849)

- **Source statement (`doc.tex`, lines 1849–1852)**: For the single-element $W_1 \times Y_0$
  discretization on $K = [0, 1]^2$, the preprint writes
  $N(\mathbf{D}) = N(\nabla \cdot W_1) \cup N_{\mathrm{spurious}}$ with
  $N_{\mathrm{spurious}} = \mathrm{span}\{ (x(y - 1/2), 0)^\top, (0, (x - 1/2)y)^\top \}$.
- **Note**: $N(\mathbf{D})$ is a vector subspace of $W_1$ that strictly contains the
  set-theoretic union of the two subspaces $N(\nabla \cdot W_1)$ and $N_{\mathrm{spurious}}$.
- **Counterexample**: The sum $(1, 0)^\top + (x(y - 1/2), 0)^\top$ lies in $N(\mathbf{D})$ but in
  neither $N(\nabla \cdot W_1)$ nor $N_{\mathrm{spurious}}$. Formalized in
  `Papers.arxiv_2301_04758.discreteDivKerW1Y0_ne_union`
  ([`SingleElementInfSup.lean`](Papers/arxiv_2301_04758/SingleElementInfSup.lean)).
- **Formalized statement**: $N(\mathbf{D})$ is the internal direct sum
  $N(\nabla \cdot W_1) \oplus N_{\mathrm{spurious}}$ (i.e., the submodule supremum with trivial
  intersection). Formalized in `Papers.arxiv_2301_04758.discreteDivKerW1Y0_eq_sup` and
  `Papers.arxiv_2301_04758.disjoint_ker_polyDiv_spuriousModesW1Y0`
  ([`SingleElementInfSup.lean`](Papers/arxiv_2301_04758/SingleElementInfSup.lean)).

#### 4b. Off-by-one degree index in $Y_p \subset \nabla \cdot W_p \subset Y_{p+1}$ (line 1860)

- **Source statement (`doc.tex`, line 1860)**: Summarizing the $W \times Y$ degree mismatch on
  quadrilaterals, the preprint writes "In general, $Y_p \subset \nabla \cdot W_p \subset Y_{p+1}$".
- **Note**: For $W_p = [\mathbb{Q}_p]^2$, differentiating lowers one coordinate degree by
  one, so $\nabla \cdot W_p \subseteq Y_p$ (with strict inclusion $\nabla \cdot W_p \subsetneq Y_p$
  because the highest-degree term $x^p y^p \in Y_p$ is never in the range of $\nabla \cdot$ on
  $W_p$). Thus $Y_p \not\subseteq \nabla \cdot W_p$; the intended sandwich uses $W_{p+1}$.
- **Counterexamples**: Neither $Y_0 \subseteq \nabla \cdot W_0$ (since $\nabla \cdot W_0 = \{0\}$)
  nor $Y_1 \subseteq \nabla \cdot W_1$ (since $xy \in Y_1 \setminus \nabla \cdot W_1$). Formalized
  in `Papers.arxiv_2301_04758.not_refDG_zero_le_map_polyDiv_refH1Vec_zero` and
  `Papers.arxiv_2301_04758.not_refDG_one_le_map_polyDiv_refH1Vec_one`
  ([`LocalDeRham.lean`](Papers/arxiv_2301_04758/LocalDeRham.lean)).
- **Formalized statement**: For every $p \in \mathbb{N}$,
  $Y_p \subsetneq \nabla \cdot W_{p+1} \subsetneq Y_{p+1}$. Formalized in
  `Papers.arxiv_2301_04758.refDG_lt_map_polyDiv_refH1Vec_succ` and
  `Papers.arxiv_2301_04758.map_polyDiv_refH1Vec_succ_lt_refDG_succ`
  ([`LocalDeRham.lean`](Papers/arxiv_2301_04758/LocalDeRham.lean)).

## Source & Attribution

- **Title**: *High-Order Mixed Finite Element Variable Eddington Factor Methods*
- **Author(s)**: Samuel Olivier, Terry S. Haut
- **Copyright**: Copyright © 2023 Samuel Olivier, Terry S. Haut (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2301.04758 (`arXiv:2301.04758`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions and theorems are isolated in `namespace Papers.arxiv_2301_04758`, exported by
[`Papers/arxiv_2301_04758.lean`](Papers/arxiv_2301_04758/), with zero `sorry`s and zero additional
axioms.

### Covered mathematical content

- **High-order curved-element Piola calculus (§3.2, Appendix A)**: Jacobian matrix, tangent and
  cotangent bi-orthonormal bases, scalar/vector/contravariant Piola transformations, curved Piola
  gradient with Hessian correction matrix and flattened implementation form, affine vanishing,
  Piola divergence identity, Frobenius-contraction pullback, boundary normal-flux integral
  invariance, integral transformation identities, and a non-affine curved quadrilateral witness.
- **Conformity characterizations on rectangular and curved quadrilateral meshes (§2, §3.1, §3.3
  Proposition 1 `prop:div`, §5.1 Proposition 2 `prop:edd`)**: distributional weak divergence and
  weak tensor-gradient contraction against bundled compactly supported test functions `𝓓(Ω, ℝ)` on
  `EuclideanSpace ℝ (Fin 2)`, cellwise tensor Green's identities on closed rectangles and $C^2$
  orientation-preserving curved quadrilateral elements, mesh-wide integration by parts and
  smooth-bump interior-face localization on both `RectMesh` and arbitrary conforming piecewise-$C^2$
  curved quadrilateral meshes (`CurvedQuadMesh`), both directions of Propositions 1 and 2 for
  cellwise-$C^1$ fields and tensors, row-wise $H(\mathrm{div})$ characterization, global continuity
  sufficiency, and explicit separation witnesses on both rectangular and genuinely non-affine
  curved meshes showing a field in $H(\mathrm{div}; \Omega)$ failing $\nabla v : E \in L^2(\Omega)$
  for constant, spatially varying, and discontinuous row-wise-$H(\mathrm{div})$ SPD Eddington
  tensors.
- **Discrete $S_N$ VEF closures, DG flux identities, and Miften–Larsen boundary conditions (§2,
  §4, §5.2–5.3)**: symmetry, positive (semi-)definiteness, entrywise and trace bounds, acute-angle
  positivity, thick-diffusion collapse `E = (1/3)I` (with an explicit 4-ordinate quadrature
  witness), DG jump/average product identity, Miften–Larsen boundary elimination, and thick
  diffusion collapse of the Raviart–Thomas VEF numerical flux.
- **Block preconditioning, hybridization, and static condensation (§5.4, §6.1–6.3, Appendix B.1)**:
  lower block triangular preconditioning of the $2 \times 2$ VEF block system, exact minimal
  polynomial and two-step GMRES termination property, forward substitution, row and
  component-block lumping with zero-fill-in inverse, mixed Poisson inf-sup solvability,
  variational hybridization with penalty divergence and strong normal continuity, $3 \times 3$
  static condensation without requiring invertibility of the absorption mass matrix $\mathbf{M}_a$,
  and SPD characterization of the reduced diffusion Schur complement.
- **Reference-element de Rham complex and single-element inf-sup analysis (§3.3, Appendix B.2)**:
  unit-square $L^2$/divergence bilinear forms on `MvPolynomial (Fin 2) ℝ`, spaces $Y_p$, $W_p$,
  $\mathrm{RT}_p$, exact 2D de Rham sequence, strict degree-$p$ inclusion sandwich
  $Y_p \subsetneq \nabla \cdot W_{p+1} \subsetneq Y_{p+1}$, general $\mathrm{RT}_p \times Y_p$
  inf-sup solvability with no spurious modes, $W_1 \times Y_1$ checkerboard adjoint nullspace, and
  $W_1 \times Y_0$ spurious divergence modes and direct-sum kernel decomposition.
- **Spherical moments, manufactured solutions, and Dirichlet Laplacian eigenmodes (§7.1, §7.5)**:
  exact spherical integration on $\mathbb{S}^2$ up to fourth-order moments and half-range normal
  moments, MMS angular moments, linearly anisotropic diffusion limits (`E = (1/3)I`, `E_b = 1/2`),
  repaired positivity bound for $\psi > 0$, and exact Dirichlet Laplacian eigenvalues
  $\pi^2(k_x^2 + k_y^2)$ on $[0, 1]^2$.

### Notes on numerical experiments & formalization notes

- **Empirical numerical experiments**: Convergence plots, mesh-distortion studies, multi-material
  iteration counts, algebraic multigrid benchmarks, and parallel weak-scaling tables (Sections
  7.2–7.4, 7.6, and Appendix C) are empirical computational experiments rather than mathematical
  theorems.
- **Formalization notes**: Four mathematical discrepancies in the compiled source `doc.tex`
  (`arXiv:2301.04758`) are documented with formalized counterexamples and adjusted formulations in
  `## Formalization Notes`.

## Module Map

| Module | Source sections | Main contents |
| --- | --- | --- |
| [`PiolaTransform.lean`](Papers/arxiv_2301_04758/PiolaTransform.lean) | §3.2, App. A | Jacobian, tangent/cotangent bases, Piola transform, line-1595 repair |
| [`PiolaGradient.lean`](Papers/arxiv_2301_04758/PiolaGradient.lean) | §3.2, App. A | Curved Piola gradient, Hessian correction, Piola identity, integral pullbacks |
| [`RectMeshGreen.lean`](Papers/arxiv_2301_04758/RectMeshGreen.lean) | §2, §3.3, §5.1 | Weak div / grad-contraction, rectangle tensor Green's identity, `RectMesh` |
| [`MeshFaceLocalization.lean`](Papers/arxiv_2301_04758/MeshFaceLocalization.lean) | §5.1 | `MemLp` of cellwise fields, rectangular mesh tensor IBP, face localization |
| [`ConformityPropositions.lean`](Papers/arxiv_2301_04758/ConformityPropositions.lean) | §3.3 Prop. 1, §5.1 Prop. 2 | Propositions 1 & 2 on `RectMesh`, continuity sufficiency, SPD separation witnesses |
| [`CurvedElementGreen.lean`](Papers/arxiv_2301_04758/CurvedElementGreen.lean) | §2, §3.1–3.3, §5.1 | Curved-element div & tensor Green's identities, `CurvedQuadMesh`, face matching |
| [`CurvedMeshLocalization.lean`](Papers/arxiv_2301_04758/CurvedMeshLocalization.lean) | §3.3, §5.1 | `MemLp` of cellwise fields, curved-mesh tensor IBP, smooth-bump face localization |
| [`CurvedConformity.lean`](Papers/arxiv_2301_04758/CurvedConformity.lean) | §3.3 Prop. 1, §5.1 Prop. 2 | Propositions 1 & 2 on `CurvedQuadMesh`, non-affine curved two-cell witness |
| [`VEFClosures.lean`](Papers/arxiv_2301_04758/VEFClosures.lean) | §2, §4, §5.2–5.3 | Discrete $S_N$ VEF closures, DG identities, Miften–Larsen elimination |
| [`SphericalMoments.lean`](Papers/arxiv_2301_04758/SphericalMoments.lean) | §7.1 | Exact angular integrals on $\mathbb{S}^2$ up to degree 4 and half-range $|\Omega_0|$ |
| [`ManufacturedSolutions.lean`](Papers/arxiv_2301_04758/ManufacturedSolutions.lean) | §7.1, §7.5 | MMS moments, diffusion limits, line-1155/1144 repairs, Laplacian eigenmodes |
| [`BlockSolvers.lean`](Papers/arxiv_2301_04758/BlockSolvers.lean) | §5.4, App. B.1 | $2 \times 2$ block preconditioner, minimal poly, lumping, mixed Poisson inf-sup |
| [`Hybridization.lean`](Papers/arxiv_2301_04758/Hybridization.lean) | §6.1–6.3 | Variational hybridization, strong continuity, $3 \times 3$ static condensation, SPD |
| [`LocalDeRham.lean`](Papers/arxiv_2301_04758/LocalDeRham.lean) | §3.3, App. B.2 | $Y_p$, $W_p$, $\mathrm{RT}_p$, 2D de Rham exactness, degree-$p$ sandwich, $\mathrm{RT}_p \times Y_p$ |
| [`SingleElementInfSup.lean`](Papers/arxiv_2301_04758/SingleElementInfSup.lean) | App. B.2 | Lowest-order spans/nullspaces, $W_1 \times Y_1$ checkerboard, $W_1 \times Y_0$ spurious modes |
| [`../arxiv-2301.04758.lean`](Papers/arxiv_2301_04758/) | All | Root export importing all 15 modules |
