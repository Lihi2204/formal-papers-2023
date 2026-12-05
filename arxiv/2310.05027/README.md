# Rigid Clumps in the MercuryDPM Particle Dynamics Code (`arXiv:2310.05027v1`)

Lean 4 formalization of the mathematical foundations, inertia algorithms, rotational integration
schemes, periodic boundary conventions, Haar-uniform orientation sampling, and analytical
benchmarks in Igor Ostanin, Vasileios Angelidakis, Timo Plath, Sahar Pourandi, Anthony Thornton,
and Thomas Weinhart, *Rigid Clumps in the MercuryDPM Particle Dynamics Code*
(`arXiv:2310.05027v1`).

## Formalization Notes

The notes below record three mathematical statement discrepancies identified while formalizing
`paper_arxiv.tex` (`arXiv:2310.05027v1`: I. Ostanin,
V. Angelidakis, T. Plath, S. Pourandi, A. Thornton, and T. Weinhart, *Rigid Clumps in the
MercuryDPM Particle Dynamics Code*, 2023), together with their formal counterexamples and
amended formulations under standard Lean axioms. Minor cross-reference typos in prose (such as
line 352 referencing `(eq8)` where `(eq17)` is intended, line 259 reusing $\mathbf{x}_j$ for
voxel centers in `(eq8)`, and line 446 referencing `(eq27)` where `(eq28)`/`(eq29)` is
intended) are noted inline in the corresponding modules.

---

### 1. Section 3.3.3 (`(eq12)`, line 302): Orientation Sign of the $4 \times 4$ Determinant

- **Compiled location**: `paper_arxiv.tex`, Section 3.3.3, `(eq12)`
  and surrounding prose (lines 293–303).
- **Source statement**: For a tetrahedron with vertices $[\mathbf{a}^1_j, \mathbf{a}^2_j,
  \mathbf{a}^3_j, \mathbf{a}^4_j]$, `(eq12)` defines
  \[
    V_j = \frac{1}{6}
    \begin{vmatrix}
      (a^1_j)_x & (a^1_j)_y & (a^1_j)_z & 1 \\
      (a^2_j)_x & (a^2_j)_y & (a^2_j)_z & 1 \\
      (a^3_j)_x & (a^3_j)_y & (a^3_j)_z & 1 \\
      (a^4_j)_x & (a^4_j)_y & (a^4_j)_z & 1
    \end{vmatrix},
  \]
  and line 302 states that $V_j$ carries a *negative* sign when
  $(\mathbf{a}_3 - \mathbf{a}_2) \times (\mathbf{a}_4 - \mathbf{a}_2)$ points into the
  half-space containing $\mathbf{a}_1$.
- **Note**: Expanding the $4 \times 4$ determinant along the first row yields the scalar
  triple product
  \[
    6 V_j = (\mathbf{a}_1 - \mathbf{a}_2) \cdot
      \bigl((\mathbf{a}_3 - \mathbf{a}_2) \times (\mathbf{a}_4 - \mathbf{a}_2)\bigr),
  \]
  so $V_j > 0$ (strictly positive, not negative) precisely when
  $(\mathbf{a}_3 - \mathbf{a}_2) \times (\mathbf{a}_4 - \mathbf{a}_2)$ points into the
  half-space containing $\mathbf{a}_1$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2310_05027.tetVolDet_pos_iff` (`Papers/arxiv_2310_05027/ClumpTetrahedral.lean`)
    establishes the exact equivalence `0 < Dynamics.tetSignedVolDet a ↔ 0 < (a 0 - a 1) ⬝ᵥ
    ((a 2 - a 1) ⨯₃ (a 3 - a 1))`.
  - `Papers.arxiv_2310_05027.erratum_eq12_sign_counterexample`
    (`Papers/arxiv_2310_05027/ClumpTetrahedral.lean`) instantiates the simplex
    $\mathbf{a}_1 = (0, 0, 1)$, $\mathbf{a}_2 = (0, 0, 0)$, $\mathbf{a}_3 = (1, 0, 0)$,
    $\mathbf{a}_4 = (0, 1, 0)$ (`![![0, 0, 1], ![0, 0, 0], ![1, 0, 0], ![0, 1, 0]]`), where
    $(\mathbf{a}_3 - \mathbf{a}_2) \times (\mathbf{a}_4 - \mathbf{a}_2) = (0, 0, 1)$ satisfies
    $(\mathbf{a}_1 - \mathbf{a}_2) \cdot (0, 0, 1) = 1 > 0$ (pointing into the half-space
    containing $\mathbf{a}_1$), yet $V_j = +1/6 > 0$ rather than negative.

---

### 2. Section 3.3.3 (`(eq13)`, line 307): Missing Total-Volume Normalization in Center of Mass

- **Compiled location**: `paper_arxiv.tex`, Section 3.3.3, `(eq13)`
  (lines 304–311).
- **Source statement**: For a triangulated surface $\Gamma$ with tetrahedron centroids
  $\mathbf{c}_j$ and signed volumes $V_j$, `(eq13)` writes
  \[
    \mathbf{x}_c = \sum \mathbf{c}_j V_j,
  \]
  omitting division by the total signed volume $V = \sum V_j$.
- **Note**: The unnormalized sum $\sum \mathbf{c}_j V_j$ equals the volume first moment
  $V \mathbf{x}_c$ rather than the center of mass $\mathbf{x}_c$. Whenever $V \neq 1$, it
  disagrees with the true centroid and fails translation equivariance under $\mathbf{x} \mapsto
  \mathbf{x} + \mathbf{v}$ (shifting by $V \mathbf{v}$ instead of $\mathbf{v}$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2310_05027.surfaceCOM` (`Papers/arxiv_2310_05027/ClumpTetrahedral.lean`)
    defines the normalized center of mass $\mathbf{x}_c = (\sum V_j)^{-1} \sum \mathbf{c}_j V_j$,
    proven apex-independent (`surfaceCOM_eq`), translation-equivariant (`surfaceCOM_add_const`),
    and equal to the continuous Lebesgue center of mass (`surfaceCOM_simplex_eq_setCOM`).
  - `Papers.arxiv_2310_05027.erratum_eq13_unnormalized_counterexample`
    (`Papers/arxiv_2310_05027/ClumpTetrahedral.lean`) exhibits a closed oriented tetrahedron of
    volume $V = 4/3$, demonstrating that $\sum \mathbf{c}_j V_j$ differs from the centroid and
    violates translation equivariance under $\mathbf{v} = (1, 0, 0)$, whereas `surfaceCOM`
    recovers the exact centroid and shifts by $\mathbf{v}$.

---

### 3. Section 3.4 (`(eq26)`–`(eq27)`, lines 412–423): Congruence Convention in Principal-Axis Alignment

- **Compiled location**: `paper_arxiv.tex`, Section 3.4, `(eq25)`–
  `(eq27)` (lines 407–425).
- **Source statement**: Given right-handed orthonormal eigenvectors $\mathbf{e}_1, \mathbf{e}_2,
  \mathbf{e}_3$ of $\mathbf{I}$ (`(eq24)`), `(eq27)` defines the rotation matrix with rows
  $\mathbf{e}_1^{\top}, \mathbf{e}_2^{\top}, \mathbf{e}_3^{\top}$:
  \[
    \mathbf{Q} =
    \begin{pmatrix}
      \mathbf{n}_1 \cdot \mathbf{e}_1 & \mathbf{n}_2 \cdot \mathbf{e}_1 & \mathbf{n}_3 \cdot \mathbf{e}_1 \\
      \mathbf{n}_1 \cdot \mathbf{e}_2 & \mathbf{n}_2 \cdot \mathbf{e}_2 & \mathbf{n}_3 \cdot \mathbf{e}_2 \\
      \mathbf{n}_1 \cdot \mathbf{e}_3 & \mathbf{n}_2 \cdot \mathbf{e}_3 & \mathbf{n}_3 \cdot \mathbf{e}_3
    \end{pmatrix},
  \]
  and transforms body coordinates by $\mathbf{x} := \mathbf{Q}\mathbf{x}$ (`(eq25)`) and the
  inertia tensor by $\mathbf{I} := \mathbf{Q}^{\top}\mathbf{I}\mathbf{Q}$ (`(eq26)`).
- **Note**: Because the *rows* of $\mathbf{Q}$ are $\mathbf{e}_i^{\top}$, we have
  $\mathbf{Q}\mathbf{e}_i = \mathbf{n}_i$ and $\mathbf{Q}^{\top}\mathbf{n}_i = \mathbf{e}_i$.
  Under the active coordinate rotation $\mathbf{x}' = \mathbf{Q}\mathbf{x}$ of `(eq25)`, the
  inertia tensor transforms as $\mathbf{I}' = \mathbf{Q}\mathbf{I}\mathbf{Q}^{\top} =
  \mathrm{diag}(\lambda_1, \lambda_2, \lambda_3)$, whereas $\mathbf{Q}^{\top}\mathbf{I}\mathbf{Q}$
  is in general non-diagonal whenever $\mathbf{Q}^{\top} \neq \mathbf{Q}$.
- **Counterexample and formalization**:
  - `Papers.arxiv_2310_05027.pdAlignMatrix_conj_diagonal`
    (`Papers/arxiv_2310_05027/ClumpDynamics.lean`) proves `Q * I * Qᵀ = Matrix.diagonal lam` for
    the row-eigenvector matrix `Q = pdAlignMatrix e ∈ SO(3)`.
  - `Papers.arxiv_2310_05027.erratum_eq26_transpose_counterexample`
    (`Papers/arxiv_2310_05027/ClumpDynamics.lean`) exhibits an explicit symmetric inertia tensor
    with eigenvalues $(25, 50, 50)$ and a non-symmetric alignment rotation $\mathbf{Q} \in
    \mathrm{SO}(3)$ for which $\mathbf{Q}\mathbf{I}\mathbf{Q}^{\top} = \mathrm{diag}(25, 50, 50)$
    is diagonal while $(\mathbf{Q}^{\top}\mathbf{I}\mathbf{Q})_{0,1} = 168/25 \neq 0$.

## Source & Attribution

- **Title**: *Rigid Clumps in the MercuryDPM Particle Dynamics Code*
- **Author(s)**: Igor Ostanin, Vasileios Angelidakis, Timo Plath, Sahar Pourandi, Anthony Thornton, Thomas Weinhart
- **Copyright**: Copyright © 2023 Igor Ostanin, Vasileios Angelidakis, Timo Plath, Sahar Pourandi, Anthony Thornton, Thomas Weinhart (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2310.05027 (`arXiv:2310.05027v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, theorems, convergence bounds, and formalization notes counterexamples in this formalization
are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero
extra axioms or `sorry`s:

- **Formalized mathematical content (`Sections 1.3, 3.2–3.9, 4.1–4.4`)**:
  - Rigid spherical-pebble clumps in $\mathbb{R}^3$, $6$-dimensional rigid motion kinematics,
    $6(N - 1)$ relative-motion constraint codimension, $\mathrm{SO}(3)$ distance invariance,
    overlapping inertia non-additivity, and the three-state `isClump`/`isPebble` particle role
    partition (`Sections 1.3, 3.2`).
  - Exact non-overlapping pebble summation (`(eq1)`–`(eq5)`), Steiner parallel-axis identities,
    continuous Lebesgue-integral equivalence, and pairwise spherical-cap inclusion-exclusion after
    Parteli (2013) (`Section 3.3.1`).
  - Cubic voxel-grid discretization (`(eq6)`–`(eq10)`), binary indicator mask, discrete voxel
    mass, center of mass, and inertia tensor, and unconditional $O(1/N)$ convergence on finite
    pebble clumps and the two-sphere benchmark (`Sections 3.3.2, 4.1`).
  - Tetrahedral mesh summation (`(eq11)`–`(eq23)`), homogeneous $4 \times 4$ determinant sign
    characterization, Tonon's exact vertex-coordinate inertia formulas, $b' \leftrightarrow c'$
    correction verification, apex-origin invariance, nested-cavity subtraction, double-sweep
    cancellation, and the equispaced $N \times 2N$ latitude-longitude sphere triangulation with
    closed-form volume/mass/COM/inertia and $O(1/N)$ convergence (`Sections 3.3.3, 4.1`).
  - Principal-axis diagonalization (`(eq24)`–`(eq27)`), general inertia-tensor Euler equations
    (`(eq28)`–`(eq29)`), the PFC 4.0 leap-frog predictor-corrector iteration (midpoint fixed-point
    equivalence and geometric contraction convergence), and König's kinetic-energy decomposition
    (`Sections 3.4–3.6, 3.9`).
  - Minimum-image periodic boundary displacement and lattice-invariant clump torque accumulation,
    Haar-uniform $\mathrm{SO}(3)$ random orientation sampling via $Z$–$Y$–$Z$ Euler angles,
    non-overlapping clump placement, energy equipartition ratios, T-bar Dzhanibekov
    intermediate-axis instability and homoclinic separatrix flip trajectories, and Gömböc
    static-equilibrium support-height characterization versus spurious local minima in finite
    pebble approximations (`Sections 3.7–3.8, 4.2–4.4`).
- **Out-of-scope empirical/software sections (`Sections 2, 3.1, 4.5–4.8`)**: C++ class hierarchy
  and file layout (`Sections 2, 3.1`) and numerical DEM simulation trajectory/runtime plots
  (domino wave, 600-particle T-bar gas, rotating drum, and hierarchical grid wall-clock timings in
  `Sections 4.5–4.8`, aside from the analytical 3D equipartition ratio in `Section 4.6`) contain
  software descriptions and empirical timing plots rather than mathematical theorem statements.

## Module Map

- [`Papers/arxiv_2310_05027.lean`](Papers/arxiv_2310_05027/): umbrella module re-exporting all
  paper modules below.
- [`Papers/arxiv_2310_05027/ClumpPebbles.lean`](Papers/arxiv_2310_05027/ClumpPebbles.lean): rigid pebble clumps, $6$ DOF
  and $6(N - 1)$ constraint codimension, `isClump`/`isPebble` particle roles, non-overlapping
  pebble summation (`(eq1)`–`(eq5)`), continuous Steiner equivalence, and pairwise spherical-cap
  lens subtraction (`Sections 1.3, 3.2, 3.3.1`).
- [`Papers/arxiv_2310_05027/ClumpVoxels.lean`](Papers/arxiv_2310_05027/ClumpVoxels.lean): cubic voxel-grid mask, discrete
  mass/COM/inertia (`(eq6)`–`(eq10)`), and $O(1/N)$ convergence on finite pebble clumps and the
  two-sphere test benchmark (`Sections 3.3.2, 4.1`).
- [`Papers/arxiv_2310_05027/ClumpTetrahedral.lean`](Papers/arxiv_2310_05027/ClumpTetrahedral.lean): tetrahedral mesh
  summation (`(eq11)`–`(eq23)`), Tonon's exact inertia matrix, $b' \leftrightarrow c'$ bugfix
  witness, apex invariance, double-sweep cancellation, and formalization notes counterexamples for `(eq12)` and
  `(eq13)` (`Section 3.3.3`).
- [`Papers/arxiv_2310_05027/ClumpSphereMesh.lean`](Papers/arxiv_2310_05027/ClumpSphereMesh.lean): equispaced $N \times 2N$
  latitude-longitude sphere triangulation, closedness, positive orientation, and closed-form
  volume and mass (`Section 4.1`).
- [`Papers/arxiv_2310_05027/ClumpSphereConvergence.lean`](Papers/arxiv_2310_05027/ClumpSphereConvergence.lean): $O(1/N)$
  convergence of volume, mass, center of mass, and diagonal inertia for the $N \times 2N$ sphere
  triangulation plus explicit $N = 4$ witness (`Section 4.1`).
- [`Papers/arxiv_2310_05027/ClumpDynamics.lean`](Papers/arxiv_2310_05027/ClumpDynamics.lean): principal-axis alignment
  (`(eq24)`–`(eq27)`), formalization note counterexample for `(eq26)`, general Euler rotational equations
  (`(eq28)`–`(eq29)`), PFC 4.0 predictor-corrector convergence, and König's rigid-clump energy
  decomposition (`Sections 3.4–3.6, 3.9`).
- [`Papers/arxiv_2310_05027/ClumpBoundariesAndExamples.lean`](Papers/arxiv_2310_05027/ClumpBoundariesAndExamples.lean):
  minimum-image periodic boundary invariance, Haar-uniform $\mathrm{SO}(3)$ random clump
  orientations, non-overlapping placement, energy equipartition ratios, T-bar Dzhanibekov
  separatrix flips, and Gömböc static equilibria vs finite-pebble local minima (`Sections 3.7–3.8,
  4.2–4.4`).
- `## Formalization Notes`: detailed documentation of the three source
  statement discrepancies (`(eq12)`, `(eq13)`, `(eq26)`) and their formal counterexamples.

### Reusable `PaperLib` Foundations

- `PaperLib/Dynamics/RigidBody/ContinuousInertia.lean`: continuous rigid-body mass, center of
  mass, inertia tensors, continuous/composite Steiner parallel-axis theorems, and exact solid
  ball moments.
- `PaperLib/Dynamics/RigidBody/VoxelInertia.lean`: cubic voxel-grid discretization, Minkowski
  boundary-tube estimates, and unconditional $O(1/N)$ convergence on finite unions of balls.
- `PaperLib/Dynamics/RigidBody/TetrahedralInertia.lean`: homogeneous $4 \times 4$ determinant
  sign, Tonon's exact vertex inertia formulas, Lebesgue simplex integrals, and closed-surface
  apex-origin invariance.
- `PaperLib/Dynamics/RigidBody/EulerHaar.lean`: proper $Z$–$Y$–$Z$ Euler angles, spherical
  area-preserving parametrization, and Haar pushforward theorems on $\mathrm{SO}(2)$ and
  $\mathrm{SO}(3)$.
