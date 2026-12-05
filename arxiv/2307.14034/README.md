# Formalization of arXiv:2307.14034v1 — *A superconvergent stencil-adaptive SBP-SAT finite difference scheme*

- **Paper**: Viktor Linders, Mark Carpenter, and Jan Nordström, *A superconvergent stencil-adaptive SBP-SAT finite difference scheme* ([arXiv:2307.14034](https://arxiv.org/abs/2307.14034), `arXiv:2307.14034v1`)
- **Source**: `arXiv_version.tex`
- **Root module**: `Papers/arxiv_2307_14034.lean` (`Papers.arxiv_2307_14034`)
- **Reused shared foundations**:
  - `PaperLib.NumericalAnalysis.SummationByParts.Operator`
  - `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`
- **Axiom & Scope Status**: `0` errors, `0` warnings, `0` `sorry`s, proved strictly under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`). All analytical definitions, stability theorems (conservation, discrete energy estimate, transmission problem, Proposition 1 with non-diagonal sharpness counterexample, piecewise-adaptive constant-norm stability, and Lundquist–Nordström transmission), the sequential Euclidean least-squares solver, and the SBP(4,2) 14-parameter stencil optimization problem are formalized. Section 4's empirical Matlab `ode45` numerical convergence experiments (`Fig. 1`, observed $\mathcal{O}(\Delta x^4)$ rate) are empirical demonstrations outside the paper's theorem statements (as noted in Section 5 of the paper, no theoretical proof of the $\mathcal{O}(\Delta x^4)$ convergence rate is given in the source).

## Formalization Notes

No statement discrepancies were found in the formalized theorems and propositions of Viktor Linders, Mark Carpenter, and Jan Nordström, *A superconvergent stencil-adaptive SBP-SAT finite difference scheme* (`arXiv_version.tex`, `arXiv:2307.14034v1`).

- **Diagonal-norm hypothesis in Proposition 1 (Section 2, lines 127–145)**: In the source preprint, Proposition 1 is introduced immediately after *"Recalling that $P_k$ and $P_k^*$ are diagonal, the following result holds:"*. In `Papers/arxiv_2307_14034/Stability.lean`, `consistent_diag_posSemidef_sub_iff_eq`, `consistent_diag_energy_retained_iff_eq`, and `consistent_diag_totalDiscreteEnergy_retained_iff_eq` state this diagonal-norm hypothesis explicitly, and the two-node non-diagonal sharpness example (`sharpnessP`, `sharpnessPStar`) verifies that $P - P^* \ge 0$ can hold with $P \ne P^*$ when $P$ and $P^*$ are symmetric positive-definite block norms.
- **Node count lower bound for SBP(4,2) boundary stencils (Section 3, lines 158–180)**: The left and right four-point boundary blocks of SBP(4,2) are disjoint when $N + 1 \ge 8$ ($N \ge 7$); polynomial exactness for constants, linear functions, and quadratics (`sbp42ConventionalStiffness_mulVec_one`, `sbp42ConventionalStiffness_mulVec_grid`, `sbp42ConventionalStiffness_mulVec_gridSq`) is formalized under the explicit hypothesis `7 ≤ N`.

## Source & Attribution

- **Title**: *A superconvergent stencil-adaptive SBP-SAT finite difference scheme*
- **Author(s)**: Viktor Linders, Mark Carpenter, Jan Nordström
- **Copyright**: Copyright © 2023 Viktor Linders, Mark Carpenter, Jan Nordström (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.14034 (`arXiv:2307.14034v1`); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview & Highlights

1. **SBP-SAT Stability, Transmission Rigidity, and Piecewise-Adaptive Conservation (`Stability.lean`)**:
   - Formalizes general symmetric positive-definite norm SBP operators (`IsSBPOperator`), diagonal-norm SBP operators (`IsDiagSBPOperator`), and consistent SBP operators (`IsConsistentSBPOperator`), proving equivalence with `NumericalAnalysis.SummationByParts.IsFSBPOperator` on the trivial (`⊥`) and affine (`span {1, id}`) subspaces (`isDiagSBPOperator_iff_isFSBPOperator_bot`, `isConsistentSBPOperator_diagonal_iff_isFSBPOperator_affine`).
   - Formalizes the 1D linear advection equation `u_t + u_x = 0` (`IsAdvectionSolution`), traveling-wave solutions (`isAdvectionSolution_sub`), and the `1`-periodic `C^∞` test wave `u(x, t) = sin(2π(x - t)) + cos(4π(x - t)) / 2` (`advectionTestProfile`, `advectionTestSol`, `isAdvectionSolution_advectionTestSol`).
   - Proves semi-discrete mass conservation (`sum_one_dotProduct_sbpSatRHS`, `hasDerivAt_totalDiscreteMassSBP_sbpSat`), the discrete energy dissipation identity `d/dt ∑_k ‖u^(k)‖_{P_k}^2 = -θ ∑_k (u_0^(k) - u_N^(k-1))^2 ≤ 0` (`hasDerivAt_totalDiscreteEnergy_sbpSat`, `deriv_totalDiscreteEnergy_sbpSat_nonpos`), and integrated energy stability on `[t₀, t₁]` (`totalDiscreteEnergy_le_of_sbpSat`).
   - Proves the transmission-problem PSD equivalence `P_k - P_k^* ≥ 0` (`pNormSq_le_iff_posSemidef_sub`, `totalDiscreteEnergy_le_iff_posSemidef_sub`, `totalDiscreteEnergy_le_of_sbpSat_shift`), **Proposition 1** (`consistent_diag_posSemidef_sub_iff_eq`, `consistent_diag_energy_retained_iff_eq`, `consistent_diag_totalDiscreteEnergy_retained_iff_eq`: for diagonal-norm consistent SBP operators, energy retention across a shift holds iff `P_k = P_k^*`), and a concrete two-node non-diagonal sharpness counterexample (`sharpnessP`, `sharpnessPStar`) demonstrating that diagonal norms are essential in Proposition 1.
   - Proves multi-shift piecewise-adaptive stability when `P_k` is held constant across possibly inconsistent stiffness updates (`totalDiscreteEnergy_le_of_piecewise_sbpSat`) and proves the Lundquist–Nordström transmission identity `‖u*‖_{P*}^2 - ‖u‖_P^2 = -∑_i p_i ((p_i - p_i^*) / (p_i + p_i^*))^2 u_i^2 ≤ 0` (`pNormSq_lundquistTransmission_sub`, `pNormSq_lundquistTransmission_le`).
2. **Sequential Euclidean Least Squares (`SequentialLeastSquares.lean`)**:
   - Formalizes constrained least-squares sets (`leastSquaresOn`) and multi-stage lexicographic sequential least-squares sets (`seqLeastSquaresSet`, `mem_seqLeastSquaresSet_three_iff`).
   - Builds the constructive nullspace-projected Moore–Penrose solver (`seqLeastSquaresStep`, `seqLeastSquaresState`, `seqLeastSquaresVec`, `seqLeastSquaresProj`), proving idempotence and joint-nullspace characterization (`seqLeastSquaresProj_mul_self`, `mem_range_seqLeastSquaresProj_iff`), universal existence (`seqLeastSquaresVec_mem`), affine coset structure (`mem_seqLeastSquaresSet_iff`), exact uniqueness under trivial joint kernel (`existsUnique_mem_seqLeastSquaresSet_iff`), exactness transfer for mutually consistent stages (`mem_seqLeastSquaresSet_iff_forall_toEuclideanLin_eq`), and unique minimum-norm tie-breaking (`seqLeastSquaresMinNorm`, `existsUnique_mem_seqLeastSquaresSet_and_norm_le`).
3. **SBP(4,2) Stencil Geometry, Optimization, and End-to-End Adaptive Stability (`SBP42Stencil.lean`, `StencilOptimization.lean`)**:
   - Defines the SBP(4,2) diagonal norm `P = Δx diag(17/48, 59/48, 43/48, 49/48, 1, ..., 1, 49/48, 43/48, 59/48, 17/48)` (`sbp42DiagWeights`, `sbp42NormMatrix`, `one_dotProduct_sbp42NormMatrix_one`) and the 14-parameter stiffness matrix family `Q(w)` (`sbp42StiffnessMatrix`), proving `Q(w) + Q(w)ᵀ = diag(-1, 0, ..., 0, 1)` and `IsSBPOperator` for every `w : Fin 14 → ℝ` (`sbp42StiffnessMatrix_add_transpose`, `isSBPOperator_sbp42`).
   - Establishes the exact affine rearrangement `Q(w) u - P v = A(u) w - b(u, v)` (`sbp42DesignMatrix`, `sbp42RhsVec`, `sbp42StiffnessMatrix_mulVec_sub_eq`) and proves that `A(u) ∈ ℝ^{(N+1) × 14}` is rank-deficient (`(sbp42DesignMatrix u).rank < 14`) for every `2 ≤ N` and every grid vector `u` (`exists_ne_zero_sbp42DesignMatrix_mulVec_eq_zero`, `rank_sbp42DesignMatrix_lt`).
   - Proves that conventional SBP(4,2) (`sbp42ConventionalParams`) differentiates `1`, `x`, and `x^2` without error (`sbp42ConventionalStiffness_mulVec_one`, `sbp42ConventionalStiffness_mulVec_grid`, `sbp42ConventionalStiffness_mulVec_gridSq`), is a consistent SBP operator (`isConsistentSBPOperator_sbp42Conventional`), and uniquely characterizes exact quadratic accuracy via the three-stage sequential least-squares problem `sbp42ConventionalStages` (`mem_seqLeastSquaresSet_sbp42ConventionalStages_iff`).
   - Defines the three-stage adaptive SBP operator (`sbp42AdaptiveStages`, `sbp42AdaptiveParams`, `sbp42AdaptiveStiffness`), proves quadratic polynomial recovery (`isConsistentSBPOperator_sbp42Adaptive_of_quadratic`), exhibits a concrete non-consistency witness (`not_isConsistentSBPOperator_sbp42Adaptive_witness`), and proves end-to-end piecewise-adaptive energy stability (`totalDiscreteEnergy_le_of_adaptive_sbp42`, `totalDiscreteEnergy_le_of_adaptive_sbp42_reoptSchedule`) at the paper's re-optimization schedule `Δτ = 1 / (2 K (N + 1))`.

## Source-to-Lean Correspondence

| Paper Item (`arXiv_version.tex`, `arXiv:2307.14034v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, SBP operator definition (`Q + Qᵀ = diag(-1,0,...,0,1)`, lines 81–88) | `Stability.lean` | `IsSBPOperator`, `sbpDiffMatrix`, `IsDiagSBPOperator`, `IsConsistentSBPOperator`, `isConsistentSBPOperator_diagonal_iff_isFSBPOperator_affine` |
| Sec. 2, Linear advection PDE (Eq. (1), lines 99–105) | `Stability.lean` | `IsAdvectionSolution`, `isAdvectionSolution_sub`, `periodic_sub_of_periodic` |
| Sec. 2, Multi-block SBP-SAT scheme, conservation & energy estimate (Eq. (2), lines 109–120) | `Stability.lean` | `sbpSatRHS`, `sbpSatRHS_one`, `totalDiscreteMassSBP`, `totalDiscreteEnergy`, `hasDerivAt_totalDiscreteMassSBP_sbpSat`, `hasDerivAt_totalDiscreteEnergy_sbpSat`, `deriv_totalDiscreteEnergy_sbpSat_nonpos`, `totalDiscreteEnergy_le_of_sbpSat` |
| Sec. 2, Transmission problem (Eq. (3), lines 121–127) | `Stability.lean` | `pNormSq_le_iff_posSemidef_sub`, `totalDiscreteEnergy_le_iff_posSemidef_sub`, `totalDiscreteEnergy_le_of_sbpSat_shift` |
| Sec. 2, Proposition 1 (lines 127–134) & non-diagonal sharpness | `Stability.lean` | `consistent_diag_posSemidef_sub_iff_eq`, `consistent_diag_energy_retained_iff_eq`, `consistent_diag_totalDiscreteEnergy_retained_iff_eq`, `sharpnessP`, `sharpnessPStar`, `posSemidef_sharpnessP_sub_sharpnessPStar` |
| Sec. 2, Quadrature sum identity in proof of Proposition 1 (Eq. (4), lines 135–145) | `Stability.lean` | `IsConsistentSBPOperator.one_dotProduct_mulVec_one`, `consistent_sub_one_dotProduct_one_eq_zero` |
| Sec. 2, Constant-`P` adaptive stability (line 147) | `Stability.lean` | `totalDiscreteEnergy_le_of_piecewise_sbpSat` |
| Sec. 2, Lundquist–Nordström transmission remark (line 149) | `Stability.lean` | `lundquistTransmission`, `isUnit_one_add_inv_mul_diagonal`, `lundquistTransmission_diagonal_apply`, `pNormSq_lundquistTransmission_sub`, `pNormSq_lundquistTransmission_le` |
| Sec. 3, SBP(4,2) diagonal norm & 14-parameter stiffness matrix (lines 157–170) | `SBP42Stencil.lean` | `sbp42DiagWeights`, `sbp42NormMatrix`, `one_dotProduct_sbp42NormMatrix_one`, `sbp42UpperEntry`, `sbp42StiffnessMatrix`, `sbp42StiffnessMatrix_add_transpose`, `isSBPOperator_sbp42` |
| Sec. 3, Conventional SBP(4,2) stencil & 3-stage polynomial exactness (lines 171–195) | `StencilOptimization.lean` | `sbp42ConventionalParams`, `sbp42ConventionalStiffness`, `sbp42ConventionalStiffness_mulVec_one`, `sbp42ConventionalStiffness_mulVec_grid`, `sbp42ConventionalStiffness_mulVec_gridSq`, `isConsistentSBPOperator_sbp42Conventional`, `sbp42ConventionalStages`, `mem_seqLeastSquaresSet_sbp42ConventionalStages_iff` |
| Sec. 3, Rank-deficient least squares `A(u) w = b(u, v)` & sequential solver (lines 183–207) | `SequentialLeastSquares.lean`, `SBP42Stencil.lean` | `leastSquaresOn`, `seqLeastSquaresSet`, `mem_seqLeastSquaresSet_three_iff`, `seqLeastSquaresVec`, `seqLeastSquaresProj`, `seqLeastSquaresMinNorm`, `existsUnique_mem_seqLeastSquaresSet_and_norm_le`, `sbp42DesignMatrix`, `sbp42RhsVec`, `sbp42StiffnessMatrix_mulVec_sub_eq`, `exists_ne_zero_sbp42DesignMatrix_mulVec_eq_zero`, `rank_sbp42DesignMatrix_lt` |
| Sec. 3, Adaptive SBP(4,2) operator & non-consistency (lines 197–207) | `StencilOptimization.lean` | `sbp42AdaptiveStages`, `sbp42AdaptiveParams`, `sbp42AdaptiveStiffness`, `sbp42AdaptiveParams_mem_seqLeastSquaresSet`, `isSBPOperator_sbp42Adaptive`, `isConsistentSBPOperator_sbp42Adaptive_of_quadratic`, `not_isConsistentSBPOperator_sbp42Adaptive_witness` |
| Sec. 4, Exact test wave & re-optimization schedule `Δτ = 1 / (2 K (N + 1))` (lines 213, 217) | `Stability.lean`, `StencilOptimization.lean` | `advectionTestProfile`, `advectionTestSol`, `periodic_advectionTestProfile`, `contDiff_advectionTestProfile`, `isAdvectionSolution_advectionTestSol`, `reoptTime`, `totalDiscreteEnergy_le_of_adaptive_sbp42`, `totalDiscreteEnergy_le_of_adaptive_sbp42_reoptSchedule` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2307_14034.lean` | 92 |
| `Papers/arxiv_2307_14034/Stability.lean` | 1,330 |
| `Papers/arxiv_2307_14034/SequentialLeastSquares.lean` | 756 |
| `Papers/arxiv_2307_14034/SBP42Stencil.lean` | 1,227 |
| `Papers/arxiv_2307_14034/StencilOptimization.lean` | 623 |
