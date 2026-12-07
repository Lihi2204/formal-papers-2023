# Symplectic Model Reduction of Hamiltonian Systems Using Data-Driven Quadratic Manifolds

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical theory, algorithms, time-integration analysis, and PDE
discretization benchmarks of `arXiv:2305.15490` (`arXiv:2305.15490v2`).

## Formalization Notes

- **Canonical carriers**: phase spaces of dimension `2n` and `2r` are represented on
  `EuclideanSpace ℝ (Fin n ⊕ Fin n)` and `EuclideanSpace ℝ (Fin r ⊕ Fin r)` with canonical Poisson
  matrix `canonicalJ n = Matrix.fromBlocks 0 1 (-1) 0` (bridged to `-Matrix.J (Fin n) ℝ` and
  `Matrix.symplecticGroup`), non-redundant quadratic monomials on
  `EuclideanSpace ℝ (TauCeti.upperTriangle m)` of dimension `m(m + 1) / 2`, Moore–Penrose
  pseudoinverses via `Matrix.pinv`, `C¹` immersions bridged to `Manifold.IsImmersion` via
  `isImmersion_iff_manifold`, autonomous ODE Lyapunov stability on local forward solutions via
  `ODE.IsLyapunovStable` (`PaperLib.Analysis.ODE.PlanarEquilibrium`), rectangular sorted
  orthogonal SVDs via `LinearMap.exists_linearIsometryEquiv_eq_comp_toLin_comp`
  (`TauCeti.Analysis.InnerProductSpace.SingularValues`), and 1D Dirichlet / 2D periodic
  finite-difference Laplacians via `Matrix.dirichletLaplacian1D`, `Matrix.diffBidiagMatrix`,
  `Matrix.dstOneMatrix`, `Matrix.periodicDiffX`, `Matrix.periodicDiffY`, and
  `Matrix.periodicLaplacian2D`.
- **Routine typographical and normalization conventions**:
  - In Section 3.3, Definition 3 (`main.tex`, line 708), the prose writes `p_ref ∈ ℝ^r` whereas
    `Γ_{MCL,p}` takes values in `ℝ^n` (matching `p_ref ∈ ℝ^n` in equation (28), line 465, and
    Proposition 3, line 816); `mclMomentum` and `mclMap` type `pRef : EuclideanSpace ℝ (Fin n)`,
    and Theorem 2 is proved for arbitrary `pRef` by retaining `Γ_{MCL,p} - p_ref` in equation (39).
  - In Algorithm 2 (`main.tex`, line 947), `\bHVbarV` (`H̃_{V̄ V}`) appears in the output header
    while Step 4 and equation (34) use `\bHVVbar` (`H̃_{V V̄}`) and its transpose; for symmetric
    `H_q, H_p`, `transpose_qmclHVVbar` proves `(H̃_{V V̄})ᵀ = H̃_{V̄ V}`.
  - In Sections 4.2 and 4.3, space-discretized PDE Hamiltonians carry cell-volume quadrature
    factors `Δx` and `Δx Δy` when viewed with respect to the discrete `L²` inner product; dividing
    out the cell volume matches the Euclidean gradient `∇_y H` used in the FOM ODEs (with the
    quadrature scaling recorded explicitly in `wave2DHamiltonianPaperQuad_eq_mul`), and the 1D
    homogeneous Dirichlet spatial derivative matrix `D_fd` is modeled on the standard interior grid
    via `-Matrix.dirichletLaplacian1D n dx` (`wave1DHamiltonian_pairQP_eq_diffBidiag_sum`).

The notes below record three mathematical discrepancies in the compiled LaTeX source of Harsh Sharma,
Hongliang Mu, Patrick Buchfink, Rudy Geelen, Silke Glas, and Boris Kramer, *Symplectic model
reduction of Hamiltonian systems using data-driven quadratic manifolds*, `arXiv:2305.15490`
(staged revised manuscript `arXiv:2305.15490v2`), together with their Lean 4 counterexamples and
amended statements.

---

### 1. Section 3.3, Proposition 2 — Omitted Strict Local Extremum Hypothesis in Lyapunov Stability Transfer

- **Source location**: `main.tex` (`arXiv:2305.15490v2`),
  Section 3.3, Proposition 2, lines 663–665 (citing P. Buchfink, S. Glas, and B. Haasdonk,
  *Symplectic model reduction of Hamiltonian systems on nonlinear manifolds and approximation with
  weakly symplectic autoencoder*, *SIAM Journal on Scientific Computing*, 45(2):A289–A311, 2023).
- **Note**: Proposition 2 states without an energy-definiteness or strict-extremum
  assumption on the full-order Hamiltonian $H$ that if the canonical Hamiltonian FOM
  $\dot{y} = J_{2n}\nabla_y H(y)$ has Lyapunov-stable states lying in the image of the symplectic
  approximation mapping $\Gamma_{\mathrm{QMCL}}$, then those states are also Lyapunov-stable states
  of the SMG-QMCL-ROM. While equilibrium preservation holds unconditionally whenever
  $\Gamma_{\mathrm{QMCL}}(z_0)$ is a FOM equilibrium, Lyapunov stability transfer requires an
  additional hypothesis such as Dirichlet's strict local extremum condition on $H$. For an
  indefinite separable quadratic Hamiltonian
  $H(q, p) = \frac{1}{2}p^\top H_p p + \frac{1}{2}q^\top H_q q$ whose full-order flow is Lyapunov
  stable at the origin via off-diagonal gyroscopic/Krein coupling, restricting $H$ to a curved
  symplectic QMCL submanifold can eliminate the stabilizing mode and turn the reduced origin into a
  hyperbolic saddle of $\widetilde{H} = H \circ \Gamma_{\mathrm{QMCL}}$.
- **Lean counterexample**:
  `Papers.arxiv_2305_15490.exists_lyapunovStable_fom_not_lyapunovStable_smg_qmcl` in
  `Papers/arxiv_2305_15490/LyapunovStability.lean` constructs an explicit 6D-to-4D (`n = 3`,
  `r = 2`) linear separable canonical Hamiltonian FOM (`Hq.IsSymm`, `Hp.IsSymm`) and a curved QMCL
  embedding (`Vqᵀ * Vq = 1`, `Vqbar ≠ 0`, `Vqᵀ * Vqbar = 0`, `qRef = 0`, `pRef = 0`) such that
  `0 = qmclMap 0 0 Vq Vqbar 0` satisfies `ODE.IsLyapunovStable` for the FOM (certified by an
  explicit positive-definite quadratic conserved quantity), is an equilibrium of the SMG-QMCL-ROM,
  and admits an exponentially growing trajectory $z(t) = c e^t (e_0, e_0)$ refuting
  `ODE.IsLyapunovStable` for the SMG-QMCL-ROM.
- **Amended statements**:
  - `Papers.arxiv_2305_15490.isEquilibrium_smg_qmcl_of_isEquilibrium` (unconditional preservation
    of equilibria),
  - `Papers.arxiv_2305_15490.isLyapunovStable_smg_qmcl_of_strictLocalMin` and
    `Papers.arxiv_2305_15490.isLyapunovStable_smg_qmcl_of_strictLocalMax` (Lyapunov stability
    transfer when $\Gamma_{\mathrm{QMCL}}(z_0)$ is a strict local minimum or strict local maximum
    of $H$), and
  - `Papers.arxiv_2305_15490.isLyapunovStable_smg_qmcl_sepQuad_of_posDef` (instantiation to
    positive-definite separable quadratic Hamiltonians $H_q, H_p \succ 0$).

---

### 2. Section 4.2, Equations (52)–(54) — Right Dirichlet Boundary Condition vs. Unreflected Traveling-Wave Formula

- **Source location**: `main.tex` (`arXiv:2305.15490v2`),
  Section 4.2, equations (52)–(54) (lines 1038–1054) together with Section 4.2.2, line 1114
  ($T = 1$).
- **Note**: Equations (52)–(53) impose homogeneous Dirichlet boundary conditions
  $\varphi(-0.5, t; \mu) = \varphi(0.5, t; \mu) = 0$ on $\Omega = (-0.5, 0.5)$ for $t \in (0, T]$
  ($T = 1$ in Section 4.2.2) and $\mu \in \mathcal{P} = [5/12, 5/7]$, and line 1054 states without
  a pre-reflection time restriction that the exact solution is the unreflected rightward-traveling
  pulse $\varphi(x, t; \mu) = \varphi_0(x - \mu t; \mu)$. Because $\varphi_0(\cdot; \mu)$ is
  supported on $[-0.5, -0.5 + \mu]$, the left boundary condition $\varphi(-0.5, t; \mu) = 0$ holds
  for all $\mu > 0$ and $t \ge 0$, whereas the leading edge $-0.5 + \mu + \mu t$ reaches the right
  boundary $x = 0.5$ at $t = 1/\mu - 1$. For $\mu \in (1/2, 5/7] \subset \mathcal{P}$ and $T = 1$,
  $1/\mu - 1 < 1$, so the unreflected formula takes nonzero values at $x = 0.5$ before $t = 1$.
- **Lean counterexample**:
  `Papers.arxiv_2305_15490.exists_wave1DExactSol_right_bc_ne_zero` in
  `Papers/arxiv_2305_15490/WaveBenchmarks.lean` proves that at $\mu = 5/7 \in [5/12, 5/7]$ and
  $t = 1 \in (0, 1]$, `wave1DExactSol (5 / 7) (1 / 2) 1 = 101 / 125 ≠ 0`.
- **Amended statements**:
  - `Papers.arxiv_2305_15490.wave1DExactSol_satisfies_pde` (satisfaction of
    $\partial_{tt}\varphi = \mu^2\partial_{xx}\varphi$ everywhere on $\mathbb{R} \times \mathbb{R}$
    for $\mu > 0$),
  - `Papers.arxiv_2305_15490.wave1DExactSol_left_dirichlet_bc` (unconditional vanishing at
    $x = -1/2$ for all $\mu > 0, t \ge 0$), and
  - `Papers.arxiv_2305_15490.wave1DExactSol_dirichlet_bc` (vanishing at both $x = -1/2$ and
    $x = 1/2$ throughout the pre-reflection regime $\mu(1 + t) \le 1$).

---

### 3. Section 4.3, Equation (62) — Omitted Factor of `1/2` in the Discrete Kinetic Energy

- **Source location**: `main.tex` (`arXiv:2305.15490v2`),
  Section 4.3.1, equation (62) (lines 1414–1417), compared with the continuous Hamiltonian
  functional equation (61) (lines 1404–1407) and the parametrized 2D nonlinear wave FOM
  equation (63) (lines 1426–1443).
- **Note**: In the continuous Hamiltonian functional (equation (61)),
  the prefactor $\frac{1}{2}$ multiplies $[p^2 + (\partial_x q)^2 + (\partial_y q)^2]$. In the
  space-discretized Hamiltonian (equation (62)), the forward and backward difference terms carry
  denominator $4\Delta x^2$ and $4\Delta y^2$ (summing to $\frac{1}{2\Delta x^2}$ and
  $\frac{1}{2\Delta y^2}$ by periodicity), whereas the kinetic summand is written as
  $p_{i,j}(t;\mu)^2$ without the factor $\frac{1}{2}$. Even after dividing out the cell-area
  quadrature weight $\Delta x\,\Delta y$ (`wave2DHamiltonianPaperQuad_eq_mul`), differentiating the
  verbatim discrete Hamiltonian with respect to $p$ produces $\dot{q} = \nabla_p H = 2p$ rather
  than the FOM equation $\dot{q} = p$ in equation (63).
- **Lean counterexample**:
  `Papers.arxiv_2305_15490.wave2DHamiltonianPaper_grad_p_discrepancy` and
  `Papers.arxiv_2305_15490.exists_wave2DHamiltonianPaper_canonicalHamVec_ne_fom` in
  `Papers/arxiv_2305_15490/WaveBenchmarks.lean` prove on every nonempty periodic grid (`N ≥ 1`)
  that `canonicalHamVec (wave2DHamiltonianPaper N dx dy μ) (pairQP q p)` equals
  `pairQP (2 • p) (D_{fd,2d} q - μ q³)` and therefore differs from the 2D nonlinear wave FOM vector
  field at `(q, p) = (0, 1)`.
- **Amended statements**:
  `Papers.arxiv_2305_15490.wave2DHamiltonian`,
  `Papers.arxiv_2305_15490.wave2DHamiltonian_pairQP_eq_fd_sum`, and
  `Papers.arxiv_2305_15490.canonicalHamVec_wave2DHamiltonian` in
  `Papers/arxiv-2305.15490/WaveBenchmarks.lean` restore the kinetic factor $\frac{1}{2}$ and prove
  that the canonical Hamiltonian vector field equals `(p, D_{fd,2d} q - μ q³)` and conserves
  `wave2DHamiltonian` along smooth trajectories (`hamiltonian_conserved_wave2DHamiltonian`).

## Source & Attribution

- **Title**: *Symplectic model reduction of Hamiltonian systems using data-driven quadratic manifolds*
- **Author(s)**: Harsh Sharma, Hongliang Mu, Patrick Buchfink, Rudy Geelen, Silke Glas, Boris Kramer
- **Copyright**: Copyright © 2023 Harsh Sharma, Hongliang Mu, Patrick Buchfink, Rudy Geelen, Silke Glas, Boris Kramer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.15490 (`arXiv:2305.15490`, staged revised manuscript `arXiv:2305.15490v2`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live in `namespace Papers.arxiv_2305_15490` and are verified under
**standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and
zero open-conjecture or conditional hypotheses.

- **Formalized in full**: every mathematical definition, construction, lemma, proposition, theorem,
  remark, offline basis-generation and representation-learning algorithm (Algorithms 1–3),
  implicit-midpoint conservation/symplecticity property, model-reduction error metric, and
  parametrized 1D linear and 2D cubic nonlinear wave equation PDE/FOM discretization in Sections
  2–4 of `arXiv:2305.15490v2`, together with joint intended-domain non-vacuity at the paper's
  benchmark dimensions `(n, r) = (2048, 8)` and `(N, n, r) = (100, 10000, 24)`.
- **Empirical/computational prose**: floating-point MATLAB trajectory plots, two-dimensional
  regularization grid searches, Newton/quasi-Newton solver heuristics, and informal online
  operation-count summaries (`O(r³)`, `O(r⁴)`, `O(r⁵)`) in Sections 3.1, 3.3, 3.4, and 4 are
  empirical or complexity prose rather than formal theorems; all underlying reduced operators,
  Jacobians, and `n`-independent offline–online separable reduced ODEs are formalized exactly.

## Section-to-Module Mapping

| Source section (`main.tex`) | Module | Key declarations |
|:--- |:--- |:--- |
| Sec. 2.1, 2.2, 3.2 (Remark 1, Alg. 1) | `Papers/arxiv-2305.15490/Defs.lean` | `canonicalJ`, `noncanonicalHamVec`, `canonicalHamVec`, `hamiltonian_conserved_of_canonical`, `isSymplecticMatrix_flow_jacobian`, `exists_congruence_canonicalJ_of_skewSymm_isUnit`, `hasDerivAt_canonical_of_congruence`, `sepQuadHamiltonian`, `morResidual`, `IsSymplecticMatrix`, `symplecticStiefel`, `symplecticInv`, `lslMap`, `lsl_galerkin_iff_rom`, `psdObjective`, `cotangentLiftBasis`, `exists_svd_extendedSnapshotMatrix` |
| Sec. 2.3, 3.1 | `Papers/arxiv-2305.15490/QuadraticManifold.lean` | `nonRedundantKron`, `kronDerivMatrix`, `hasFDerivAt_nonRedundantKron`, `quadApproxMap`, `quadApproxMap_injective`, `regQuadLearningObj`, `quadLearningSol`, `transpose_mul_quadLearningSol_eq_zero`, `quadLearningSol_isUniqueMinimizer`, `galerkinQuadRomVec`, `exists_galerkinQuadRom_not_conserving_energy` |
| Sec. 3.3 (Defs. 2–3, Lemma 1, Thms. 1–2, Prop. 3) | `Papers/arxiv-2305.15490/ManifoldCotangentLift.lean` | `IsImmersion`, `isImmersion_iff_manifold`, `pinv_jacobian_eq_of_isImmersion`, `contDiff_pinv_jacobian_of_contDiff_two`, `mclMomentum`, `mclMap`, `contDiff_mclMap`, `IsSymplecticMap`, `isSymplecticMap_mclMap`, `mclMap_linPosMap_eq_lslMap` |
| Sec. 3.3 (Def. 1, Props. 1 & 4) | `Papers/arxiv-2305.15490/QuadraticCotangentLift.lean` | `qmclPos`, `qmclMetricMatrix`, `posDef_qmclMetricMatrix`, `qmclVRed`, `qmclMomentum`, `qmclMap`, `isImmersion_qmclPos`, `qmclMap_eq_mclMap`, `contDiff_qmclMap`, `isSymplecticMap_qmclMap`, `qmclMap_injective`, `IsSMGProjected`, `smg_projection_iff_canonicalHam`, `smg_qmcl_iff_canonicalHam`, `smg_qmcl_conserves_hamiltonian` |
| Sec. 3.3 (Remark 2, Alg. 2) | `Papers/arxiv-2305.15490/OfflineSeparableROM.lean` | `qmclBlockV`, `qmclBlockVbar`, `qmclCoeffV`, `qmclCoeffVbar`, `qmclMap_eq_offline_decomp`, `contDiff_top_qmclMap`, `jacobianMatrix_qmclMap_eq_offline_decomp`, `qmclHVYref`, `qmclHVV`, `qmclHVVbar`, `qmclHVbarYref`, `qmclHVbarVbar`, `canonicalHamVec_qmclReducedHamiltonian_offline_decomp`, `smg_qmcl_sepQuad_iff_offline_rom`, `exists_cotangentLift_basis_of_snapshots`, `smg_qmcl_offline_learning_and_rom` |
| Sec. 3.3 (Prop. 2) | `Papers/arxiv-2305.15490/LyapunovStability.lean` | `IsEquilibrium`, `ODE.IsLyapunovStable`, `isEquilibrium_smg_qmcl_of_isEquilibrium`, `IsStrictLocalMin`, `IsStrictLocalMax`, `isLyapunovStable_smg_qmcl_of_strictLocalMin`, `isLyapunovStable_smg_qmcl_of_strictLocalMax`, `isLyapunovStable_smg_qmcl_sepQuad_of_posDef`, `exists_lyapunovStable_fom_not_lyapunovStable_smg_qmcl` |
| Sec. 3.4, Alg. 3 | `Papers/arxiv-2305.15490/BlockwiseQuadratic.lean` | `bqMap`, `bq_learning_orthog_and_unique`, `isSymplecticMap_bqMap_iff_transpose_mul_eq_zero`, `exists_not_isSymplecticMap_bqMap`, `galerkinBQRomVec`, `galerkinBQRomVec_sepQuadHamiltonian`, `trace_jacobian_galerkinBQRomVec_sepQuad_eq_zero`, `fderiv_comp_bqMap_galerkinBQRomVec`, `exists_galerkinBQRom_not_conserving_fom_energy` |
| Sec. 4.1 | `Papers/arxiv-2305.15490/MidpointAndErrors.lean` | `IsImplicitMidpointStep`, `implicitMidpoint_conserves_sepQuadHamiltonian`, `implicitMidpointCayley`, `isSymplecticMatrix_implicitMidpoint_cayley_of_posSemidef`, `exists_implicitMidpoint_not_conserving_quartic`, `avgRelProjError`, `avgRelStateError`, `hamErrorLin`, `hamErrorNonlin`, `hamErrorLin_qmclMap_eq_zero`, `avgRelProjError_qmclPos_eq_bqPos` |
| Sec. 4.2, 4.3 | `Papers/arxiv-2305.15490/WaveBenchmarks.lean` | `wave1DSplineEven`, `contDiff_wave1DSplineEven`, `wave1DExactSol`, `wave1DExactSol_satisfies_pde`, `wave1DExactSol_left_dirichlet_bc`, `wave1DExactSol_dirichlet_bc`, `exists_wave1DExactSol_right_bc_ne_zero`, `wave1DHamiltonian`, `canonicalHamVec_wave1DHamiltonian`, `isSymplecticMatrix_implicitMidpoint_wave1D`, `wave2DDfd`, `wave2DHamiltonianPaper`, `wave2DHamiltonianPaper_grad_p_discrepancy`, `wave2DHamiltonian`, `canonicalHamVec_wave2DHamiltonian`, `wave_benchmarks_joint_nonvacuity` |
