# Solver Algorithm for Stabilized Space-Time Formulation of Advection-Dominated Diffusion Problem (`arXiv:2306.16514`)

Lean 4 formalization of the mathematical formulations, functional-analytic well-posedness, Kronecker mass factorization, block matrix identities, Schur-complement Uzawa reduction, GMRES solver properties, and adaptive Dörfler marking in `camwa.tex` (`arXiv:2306.16514`), proved using standard Lean axioms only.

## Formalization Notes

The notes below record six minor typographical and hypothetical discrepancies encountered in the LaTeX source `camwa.tex` (`arXiv:2306.16514`, *Solver algorithm for stabilized space-time formulation of advection-dominated diffusion problem*, Marcin Łoś, Paulina Sepulveda-Salas, Maciej Paszyński) together with the exact formulations and counterexamples formalized in Lean 4.

### 1. Ambient Dimension of `H(div, Ω_T)` in Section 2

- **Source statement**: In Section 2, the first-order system (eq. `eq:first-order`) uses `H(div, Ω_T)` to denote the space of 3-component space-time vector fields `σ_u = (σ_x, σ_y, φ) ∈ L²(Ω_T; ℝ³)` with weak space-time divergence `∂_x σ_x + ∂_y σ_y + ∂_t φ ∈ L²(Ω_T)`. Immediately afterward in the strong variational formulation (eq. `eq:strong`) and its discretization, `H(div, Ω_T)` is also used as the space of 2-component spatial fluxes `σ = (σ_x, σ_y)` and test vector fields `τ = (τ_x, τ_y)`.
- **Formalization note**: [`HDivSpace`](Papers/arxiv_2306_16514/Defs.lean) models the 3-component space-time `H(div, Ω_T)` space (`Fin 3 → ...`) with canonical projections `HDivSpace.spatialX`, `HDivSpace.spatialY`, and `HDivSpace.timeComp`, while the strong first-order formulation (eq. `eq:strong`) and the expanded constrained saddle-point system (eq. `eq:constraint-problem`) quantify over the spatial components `(τ_x, τ_y)` (`SolvesFirstOrderStrong`, `SolvesExpandedConstraintSystem`).

### 2. Index Transpose Convention in the `3 × 3` Discrete Strong System (Sections 2 and 5)

- **Source statement**: In the discrete strong formulation of Section 2, the `3 × 3` matrix system is written with blocks `[A_t, A_x, A_y; L_x, M, 0; L_y, 0, M]` while defining `M_{ij} = (u_i, u_j)_{L²}`, `(A_γ)_{ij} = (∂_γ u_i, u_j)_{L²}`, and `(L_γ)_{ij} = (ℒ_γ u_i, u_j)_{L²}` (trial basis `u_i` in the first slot, test basis `u_j` in the second slot), which corresponds to `[w_h]ᵀ Bᵀ [u_h] = b(u_h, w_h)`. Moreover, the lower-left blocks omit the minus signs from eq. `eq:strong`. Later in Section 5 (during the `K`- and `S`-cancellation derivations), the paper uses the standard Galerkin convention `[w_h]ᵀ B [u_h] = b(u_h, w_h)` (`B_{ij} = b(u_j, u_i)`).
- **Formalization note**: [`Defs.lean`](Papers/arxiv_2306_16514/Defs.lean) standardizes on the Section 5 Galerkin convention `B i j = b(e_j, e_i)` (`massMatrix`, `derivMatrix`, `advDiffMatrix`), under which the `3 × 3` discrete strong system (`solvesFirstOrderStrong_iff_blockMatrix3` in [`Formulation.lean`](Papers/arxiv_2306_16514/Formulation.lean)) has first block row `[A_t, A_x, A_y]` and second/third block rows `[-L_x, M, 0]` and `[-L_y, 0, M]` (matching the variational residual `⟪σ_x^h, τ_x^h⟫ - ⟪ℒ_x φ^h, τ_x^h⟫ = 0`).

### 3. Block Transpose Placement and `K_φ` vs. `K` in the `5 × 5` System (Sections 4 and 5)

- **Source statement**: In the unpermuted `5 × 5` matrix of Section 4, the `(1, 2)` and `(2, 1)` blocks are written `-M_{φσ}ᵀ` and `-M_{φσ}`, and the `(1, 1)` block is written `M_φ + K_φ`. In the permuted `5 × 5` matrix at the start of Section 5 and throughout the block-elimination steps of Section 5, `M_{φσ}` has shape `n × N` (where `n = dim V_0` and `N = dim U_h`), so the coupling block in the `φ`-equation is `-M_{φσ}` (`n × N`) and in the `σ_*`-equation is `-M_{φσ}ᵀ` (`N × n`), while the `(1, 1)` block is `M_φ + K` (`n × n`).
- **Formalization note**: `stabilizedSystemMatrix` in [`DiscreteSaddlePoint.lean`](Papers/arxiv_2306_16514/DiscreteSaddlePoint.lean) (`solvesExpandedConstraintSystem_iff_blockMatrix5`) and `unpermutedFiveBlockMatrix` in [`BlockElimination.lean`](Papers/arxiv_2306_16514/BlockElimination.lean) (`unpermutedFiveBlockSystem_iff_permuted`) use the dimension-consistent block layout from Section 5 (`-M_{φσ}` in `(1, 2)`, `-M_{φσ}ᵀ` in `(2, 1)`, and `M_φ + K` in `(1, 1)`).

### 4. Typographical Omission of `M⁻¹` and Transposes in the Definition of `S` (Section 4, eq. `eq:matrices`, and Section 5)

- **Source statement**: The block-matrix definitions in Section 4 (eq. `eq:matrices`) print `S_{ijk,lmn} := (A_x)_{ijk,lmn} + (A_y)_{ijk,lmn} + (A_t)_{ijk,lmn}`, whereas Section 5 (the stiffness-matrix cancellation step) and Section 8 identify `S` with the space-time stiffness matrix `S_{ijk,lmn} = (∇_{x,y,t}(B_i^x B_j^y B_k^t), ∇_{x,y,t}(B_l^x B_m^y B_n^t))_{L²}` satisfying `S = A_x M⁻¹ A_xᵀ + A_y M⁻¹ A_yᵀ + A_t M⁻¹ A_tᵀ` when each `A_γ` is skew-symmetric and `∂_γ(U_h) ⊆ U_h`.
- **Formalization note**: `spaceTimeStiffMatrix` in [`Defs.lean`](Papers/arxiv_2306_16514/Defs.lean) defines `S` as the space-time `H¹` gradient Gram matrix, `spaceTimeStiffMatrix_eq_sum_deriv_mul_inv_mul_transpose` in [`MatrixIdentities.lean`](Papers/arxiv_2306_16514/MatrixIdentities.lean) proves `A_x M⁻¹ A_xᵀ + A_y M⁻¹ A_yᵀ + A_t M⁻¹ A_tᵀ = S` under skew-symmetry and derivative-invariance, and `exists_stiffMatrix_deriv_factorization_witness` constructs an explicit periodic space where `∑_γ A_γ M⁻¹ A_γᵀ = S` while `A_x + A_y + A_t ≠ S`.

### 5. Missing Subspace-Invariance Hypothesis `ℒ_α(V_h) ⊆ U_h` in the `K`-Cancellation Step (Section 5)

- **Source statement**: In Section 5 (the `K`-cancellation step after the row eliminations), the paper asserts unconditionally that `K = L_xᵀ M⁻¹ L_x + L_yᵀ M⁻¹ L_y`, deducing from `[w_h]ᵀ M [ℒ_α u_h] = (ℒ_α u_h, w_h) = [w_h]ᵀ L_α [u_h]` that `M⁻¹ L_α [u_h] = [ℒ_α u_h]`. That implication implicitly expands `ℒ_α u_h` in the basis of `U_h`, which holds if and only if `ℒ_α(V_h) ⊆ U_h`. For standard finite-dimensional spline or constrained finite-element spaces with `ε > 0`, `ℒ_α = -ε ∂_α + β_α` can leave `U_h`—not from polynomial degree lowering alone (since lower-degree polynomials remain inside an unconstrained single-element polynomial space), but because differentiation reduces inter-element regularity at spline knots (e.g., from `C¹` to `C⁰` for quadratic B-splines) or breaks Dirichlet boundary constraints on `U_h` (as in a bubble-function space), so `ℒ_α(V_h) ⊈ U_h` in general.
- **Formalization note & counterexample**: In [`MatrixIdentities.lean`](Papers/arxiv_2306_16514/MatrixIdentities.lean), `dotProduct_mulVec_kStiffMatrix_sub_proj_eq` establishes the exact Pythagoras residual identity
  `cᵀ (K - L_xᵀ M⁻¹ L_x - L_yᵀ M⁻¹ L_y) c = ‖ℒ_x u_h - P_{U_h}(ℒ_x u_h)‖² + ‖ℒ_y u_h - P_{U_h}(ℒ_y u_h)‖² ≥ 0`,
  `kStiffMatrix_sub_proj_eq_zero_iff` proves that equality holds if and only if `ℒ_x e_j ∈ U_h` and `ℒ_y e_j ∈ U_h` for all basis functions `e_j` of `V_h`, and `exists_kStiffMatrix_sub_proj_ne_zero` provides an explicit counterexample on `(0, 1)³` (`N = n = 1`, polynomial bubble `x(1-x)y(1-y)t(1-t)`, `ε = 1`, `β = 0`) where `K - L_xᵀ M⁻¹ L_x - L_yᵀ M⁻¹ L_y ≠ 0`.

### 6. Transpose Order in the Uzawa Schur Complement `Zᵀ S⁻¹ Z` vs. `Z S⁻¹ Zᵀ` (Sections 5 and 8)

- **Source statement**: Defining `Z = A_t M⁻¹ M_{φσ}ᵀ + A_x M⁻¹ L_x + A_y M⁻¹ L_y` (which has shape `N × n`, mapping `φ ∈ ℝⁿ` to the `N`-dimensional constraint equation `-S λ + Z φ = f`) gives the `2 × 2` Uzawa system `[-S, Z; Zᵀ, 0] [λ; φ] = [f; 0]` in Section 5 (final reduction step) and Section 8. Eliminating `λ = S⁻¹ (Z φ - f)` and substituting into `Zᵀ λ = 0` produces the `n × n` Schur complement `Zᵀ S⁻¹ Z`, whereas the prose in Section 5 (`Z S⁻¹ Zᵀ`) and the expanded product in Section 8 write the `N × N` product `Z S⁻¹ Zᵀ` (and Section 8 also prints the transposed formula for `Z`). When `n < N` (the standard setting where `V_0` enforces homogeneous boundary/initial conditions while `U_h` does not), `Z S⁻¹ Zᵀ` has rank at most `n < N` and is singular rather than positive definite.
- **Formalization note & counterexample**: In [`BlockElimination.lean`](Papers/arxiv_2306_16514/BlockElimination.lean), `solvesUzawaSystem_iff_schur` derives the reduced Schur-complement equation `(Zᵀ S⁻¹ Z) φ = Zᵀ S⁻¹ f`, `posDef_uzawaSchurComplement` proves that `Zᵀ S⁻¹ Z` is symmetric positive definite whenever `S` is positive definite and `Z` has full column rank `n`, and `exists_uzawaCoupling_not_posDef_mul_inv_mul_transpose` constructs an explicit `N = 2, n = 1` witness where `Zᵀ S⁻¹ Z` is positive definite while `Z S⁻¹ Zᵀ` has zero determinant and is not positive definite.

## Source & Attribution

- **Title**: *Solver algorithm for stabilized space-time formulation of advection-dominated diffusion problem*
- **Author(s)**: Marcin Łoś, Paulina Sepulveda-Salas, Maciej Paszyński
- **Copyright**: Copyright © 2023 Marcin Łoś, Paulina Sepulveda-Salas, Maciej Paszyński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2306.16514 (`arXiv:2306.16514`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical scope**: Covers all definitions, variational formulations, continuous and discrete matrix equivalences, Kronecker-product factorizations, Schur-complement reductions, Krylov/GMRES optimality guarantees, and Dörfler adaptive marking criteria across Sections 1–5 and 7 of `camwa.tex`.
- **Empirical experiments**: Numerical simulation outputs, wall-clock execution timings, and solution/mesh plots in Sections 3, 6, and 7 (Tables 1–2 and Figures 1–5) are empirical benchmarks rather than mathematical theorems and are not formalized as numeric tables, whereas the analytical initial profile `u₀` of Section 3 (eq. `eq:init`) and the Dörfler adaptive marking criterion with `θ = 0.5` of Section 7 are formalized in full.
- **Statement discrepancies**: Six minor typographical/hypothetical discrepancies in the TeX source are documented with formal counterexamples and witnesses in `## Formalization Notes`.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2306_16514` and are re-exported by [`Papers/arxiv_2306_16514.lean`](Papers/arxiv_2306_16514/):

1. [`Papers/arxiv_2306_16514/Defs.lean`](Papers/arxiv_2306_16514/Defs.lean) (Sections 2 & 4):
   - Space-time domains `spaceTimeDomain Ω T ⊆ EuclideanSpace ℝ (Fin 3)`, isometric identification `spaceTimeToProdEquiv` with `WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 2))`, lateral boundary `lateralBoundary`, initial slice `initialSlice`, and trace-defined trial/test spaces `InTrialSpace` and `trialZeroSubmodule`.
   - The weak space-time divergence Hilbert space `HDivSpace ΩT` built as a closed subspace of `L²(Ω_T; ℝ³) × L²(Ω_T)` via distributional integration by parts against compactly supported smooth test functions, with spatial/temporal projections and embedding `HDivSpace.ofW1pVec` from `(Fin 3 → W1p volume ΩT 2)`.
   - Spatial advection-diffusion operators (`advDiffCompOp`, `advDiffOpX`, `advDiffOpY`, `classicalAdvDiffSpatial`), least-squares objective `leastSquaresJ`, Lagrangian `lagrangianG`, variational problem predicates (`SolvesFirstOrderStrong`, `SolvesSaddlePointSystem`, `SolvesExpandedConstraintSystem`), and Galerkin matrices (`massMatrix`, `phiMassMatrix`, `phiSigmaMassMatrix`, `derivMatrix`, `advDiffMatrix`, `kStiffMatrix`, `spaceTimeStiffMatrix`).

2. [`Papers/arxiv_2306_16514/Formulation.lean`](Papers/arxiv_2306_16514/Formulation.lean) (Sections 2 & 3):
   - Classical `C²` equivalences between the scalar advection-diffusion PDE (eq. `eq:adv-diff-problem`), the 3-component first-order system (eq. `eq:first-order`), and the 2-component reduced system (eq. `eq:reduced`): `classicalAdvDiff_iff_firstOrder`, `classicalFirstOrder_iff_reduced`, `classicalAdvDiff_iff_reduced`.
   - Weak divergence identity `div_ofW1pVec_eq_sum_partials` and `3 × 3` discrete strong system equivalence `solvesFirstOrderStrong_iff_blockMatrix3` (eq. `eq:strong`).
   - Section 3 radial initial condition `initConditionU0` (eq. `eq:init`): `0 ≤ u₀ ≤ 1`, global `C¹` regularity across `r = 1` (`contDiff_initProfileRadial`), and vanishing on `∂((0, 1)²)` (`initConditionU0_eq_zero_of_mem_frontier_unitSquare`).

3. [`Papers/arxiv_2306_16514/Stabilization.lean`](Papers/arxiv_2306_16514/Stabilization.lean) (Section 4, continuous variational theory):
   - Constrained least-squares saddle-point characterizations (`solvesSaddlePointSystem_iff_saddlePoint`, `solvesSaddlePointSystem_implies_constrained_min`, `constrained_min_iff_exists_multiplier`), equivalence with the expanded four-equation system (`solvesSaddlePointSystem_iff_expanded`), and continuous well-posedness via Brezzi's splitting theorem (`existsUnique_continuous_saddlePoint`).

4. [`Papers/arxiv_2306_16514/DiscreteSaddlePoint.lean`](Papers/arxiv_2306_16514/DiscreteSaddlePoint.lean) (Section 4, discrete `5 × 5` system):
   - Galerkin `5 × 5` block coefficient matrix `stabilizedSystemMatrix`, vector `stabilizedSystemVec`, and equivalence with the expanded constrained least-squares system (`solvesExpandedConstraintSystem_iff_blockMatrix5`).

5. [`Papers/arxiv_2306_16514/TensorKronecker.lean`](Papers/arxiv_2306_16514/TensorKronecker.lean) (Section 5, Step 1):
   - Tensor-product space-time basis `tensorSpaceTimeFun` on rectangular domains `rectSpaceTimeDomain`, volume-preserving coordinate splitting `spaceTimeToProd3Equiv`, and Fubini triple-integral factorization `integral_rectSpaceTimeDomain_tensorSpaceTimeFun_mul`.
   - Kronecker factorization of the space-time mass matrix `massMatrix_submatrix_eq_kronecker` (`M = M_x ⊗ M_y ⊗ M_t`), invertibility and inverse factorization `inv_massMatrix_eq_kronecker` (`M⁻¹ = M_x⁻¹ ⊗ M_y⁻¹ ⊗ M_t⁻¹`), and concrete instantiation on clamped quadratic B-splines (`quadBSpline1D`, `quadBSplineW1pBasis`, `massMatrix_quadBSplineW1pBasis_eq_kronecker`, `inv_massMatrix_quadBSplineW1pBasis_eq_kronecker`).

6. [`Papers/arxiv_2306_16514/MatrixIdentities.lean`](Papers/arxiv_2306_16514/MatrixIdentities.lean) (Section 5, matrix cancellation identities):
   - Unconditional Schur cancellation `phiSigmaMassMatrix_mul_inv_mul_transpose` (`M_{φσ} M⁻¹ M_{φσ}ᵀ = M_φ`) via interior coordinate projection `projInt` and block inverse equations `schur_block_inverse_equations`.
   - Exact orthogonal-projection Pythagoras residual `dotProduct_mulVec_kStiffMatrix_sub_proj_eq` showing `cᵀ (K - L_xᵀ M⁻¹ L_x - L_yᵀ M⁻¹ L_y) c = ‖ℒ_x u_h - P_{U_h}(ℒ_x u_h)‖² + ‖ℒ_y u_h - P_{U_h}(ℒ_y u_h)‖² ≥ 0`, exact vanishing criterion `kStiffMatrix_sub_proj_eq_zero_iff` (`ℒ_x(V_h), ℒ_y(V_h) ⊆ U_h`), and polynomial bubble counterexample `exists_kStiffMatrix_sub_proj_ne_zero`.
   - Stiffness matrix factorization `spaceTimeStiffMatrix_eq_sum_deriv_mul_inv_mul_transpose` (`A_x M⁻¹ A_xᵀ + A_y M⁻¹ A_yᵀ + A_t M⁻¹ A_tᵀ = S`) under skew-symmetry and derivative-invariance, together with a periodic trigonometric witness `exists_stiffMatrix_deriv_factorization_witness`.

7. [`Papers/arxiv_2306_16514/BlockElimination.lean`](Papers/arxiv_2306_16514/BlockElimination.lean) (Section 5, block elimination, Algorithm 1 & Section 7):
   - Permutation equivalence between the unpermuted and permuted `5 × 5` block systems (`unpermutedFiveBlockSystem_iff_permuted`) and block Gaussian elimination reducing the `5 × 5` system to the `2 × 2` Uzawa system `[-S, Z; Zᵀ, 0]` (`solvesPermutedFiveBlockSystem_iff_uzawa`).
   - Schur complement reduction (`solvesUzawaSystem_iff_schur`), proof that `Zᵀ S⁻¹ Z` is symmetric positive definite when `S` is SPD and `Z` has full column rank (`posDef_uzawaSchurComplement`, `existsUnique_solvesUzawaSystem`), and counterexample showing `Z S⁻¹ Zᵀ` need not be positive definite (`exists_uzawaCoupling_not_posDef_mul_inv_mul_transpose`).
   - GMRES iterate optimality over the Krylov subspace (`uzawaGmresIterate_isLeast_residual`) and exact termination in at most the system dimension (`uzawaGmresIterate_exact_of_ge_dim`).
   - Adaptive finite-element residual indicators `elementLeastSquaresIndicator`, sum decomposition `sum_elementLeastSquaresIndicator_sq_eq`, Dörfler marking (`IsPaperDorflerMarked` with `θ = 0.5`), existence of minimal-cardinality marked subsets (`exists_minimal_card_isPaperDorflerMarked`), and strict degree-of-freedom growth (`strictMono_mesh_card_of_adaptiveStep`).
