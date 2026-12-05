# Geometry-informed dynamic mode decomposition in origami dynamics (`arXiv:2303.04323v1`)

## Formalization Notes

The following statement and typographical discrepancies in the compiled LaTeX source of Shuaifeng Li, Yasuhiro Miyazawa, Koshiro Yamaguchi, Panayotis G. Kevrekidis, and Jinkyu Yang, *"Geometry-informed dynamic mode decomposition in origami dynamics"* (`arXiv:2303.04323v1`), were identified and resolved during formalization:

1. **Extraneous $h_0$ factor in the torsional restoring force and torque (`Appendix A`, Eqs. (14)–(15), `manuscript.tex:320-335`)**:
   - **Compiled source**: In `arXiv:2303.04323v1`, Appendix A (, `manuscript.tex:320-335`), Eqs. (14)–(15), the torsional spring contributions to $F_n(\delta u_n, \delta\phi_n)$ and $T_n(\delta u_n, \delta\phi_n)$ are written with an extra factor of the initial height $h_0$:
     $$2 k_{\Psi n} N R h_0 (\Psi_0 - \Psi_n) \frac{\cos\frac{\pi}{N} - \cos(\delta\phi_n + \theta_0)}{R^2[\cos\frac{\pi}{N} - \cos(\delta\phi_n + \theta_0)]^2 + (h_0 - \delta u_n)^2}$$
     and analogously for $T_n$.
   - **Discrepancy & verification**: Retaining $h_0$ violates dimensional consistency and contradicts the variational potential-gradient relation $(F_n, T_n) = \nabla U(\delta u_n, \delta\phi_n)$ for the elastic energy $U = \frac{1}{2} N k_a (a - a_0)^2 + \frac{1}{2} N k_b (b - b_0)^2 + N k_\Psi (\Psi - \Psi_0)^2$. On the Tables I–II parameter set (`paperTrussCell`), literal Eqs. (14)–(15) disagree with $\nabla U$ (`Papers.arxiv_2303_04323.restoringForceLiteral_ne_deriv_potentialEnergy`, `Papers.arxiv_2303_04323.restoringTorqueLiteral_ne_deriv_potentialEnergy`) and yield an equilibrium axial stiffness $\partial F_{\mathrm{lit}} / \partial(\delta u)|_0 < 26835\,\mathrm{N\cdot m^{-1}}$ (`Papers.arxiv_2303_04323.deriv_restoringForceLiteral_u_zero_lt`), below the paper's reported value $\alpha_{11} = 26850\,\mathrm{N\cdot m^{-1}}$.
   - **Resolution**: Omitting the extraneous $h_0$ factor (`TrussCellParams.restoringForce`, `TrussCellParams.restoringTorque`) restores the exact gradient identity $(F_n, T_n) = \nabla U$ (`hasDerivAt_potentialEnergy_u`, `hasDerivAt_potentialEnergy_phi`) and yields equilibrium Hessian stiffness entries $\alpha_{11} \in (26851, 26854)\,\mathrm{N\cdot m^{-1}}$, $\alpha_{12} \in (-821, -819)\,\mathrm{N\cdot rad^{-1}}$, and $\alpha_{22} \in (26.05, 26.10)\,\mathrm{N\cdot m\cdot rad^{-1}}$ (`stiffnessCoeff11_paperTrussCell_mem`, `stiffnessCoeff12_paperTrussCell_mem`, `stiffnessCoeff22_paperTrussCell_mem`), matching the paper's numerical coefficients (`26850`, `-819.8`, `26.07`).

2. **Discrete Wilson-loop summation bound and top-left diagonal index (`Section III`, Eq. (11), `manuscript.tex:175-184`)**:
   - **Compiled source**: In `arXiv:2303.04323v1`, Section III (, `manuscript.tex:175-184`), Eq. (11), the two-band Wilson-loop Zak phase is written verbatim as
     $$\varphi_{q, q+1} = -\sum_{k=0}^{k-1} \operatorname{Im} \ln \begin{vmatrix} \langle U^q_k | U^q_k \rangle & \langle U^q_k | U^{q+1}_{k+1} \rangle \\ \langle U^{q+1}_k | U^q_{k+1} \rangle & \langle U^{q+1}_k | U^{q+1}_{k+1} \rangle \end{vmatrix},$$
     where the upper summation limit is printed as $k - 1$ instead of $N_k - 1$ and the top-left $(1,1)$ entry evaluates the same-momentum norm $\langle U^q_k | U^q_k \rangle$ instead of the adjacent-momentum overlap $\langle U^q_k | U^q_{k+1} \rangle$ (while the bottom-right $(2,2)$ entry is already $\langle U^{q+1}_k | U^{q+1}_{k+1} \rangle$).
   - **Discrepancy & verification**: Replacing only the $(1,1)$ overlap with $\langle U^q_k | U^q_k \rangle$ (`wilsonLinkMatLiteral`, `zakPhaseTwoBandLiteral`) breaks periodic $U(2)$ gauge invariance (`Papers.arxiv_2303_04323.zakPhaseTwoBandLiteral_not_gauge_inv`) and completely drops the first band's geometric phase on any normalized intra-band-orthogonal frame (`Papers.arxiv_2303_04323.zakPhaseTwoBandLiteral_drops_first_band`), evaluating to $0 \neq \pm\pi$ when band $q$ winds by $\pi$ and band $q+1$ is constant (`Papers.arxiv_2303_04323.zakPhaseTwoBandLiteral_eq_zero_first_band_wind`).
   - **Resolution**: Using the standard non-Abelian Wilson-loop overlap matrix $\mathcal{W}^{(k)}_{a,b} = \langle U^{q+a}_k | U^{q+b}_{k+1} \rangle$ (`wilsonLinkMat`, `wilsonLoopProd`, `zakPhaseTwoBand`, `zakPhaseTwoBandSum`) restores periodic $U(2)$ gauge invariance (`wilsonLoopDet_gauge_inv`, `zakPhaseTwoBand_gauge_inv`) and yields the quantized Zak phases $\varphi_{1,2} = \varphi_{3,4} = \pi \pmod{2\pi}$ (`zakPhaseTwoBand_kresling_eventually_eq_pi`, `zakPhaseTwoBand_paperChain_eq_pi`, `zakPhaseTwoBandSum_kresling_eventually_eq_neg_pi`, `zakPhaseTwoBandSum_paperChain_eq_neg_pi`), further matched in the continuum limit via the parallel-transport Wilson-line ODE (`ContinuumZakPhase`).

3. **Minor symbol typos in prose (`Section II` and `Section V`, `manuscript.tex:149, 261`)**:
   - In `arXiv:2303.04323v1`, Section II (`manuscript.tex:149`, immediately after Eq. (9)) refers to "$m$ control variables" where the matrix dimension is $\mathbf{Y} \in \mathbb{R}^{l \times (T-1)}$ ($l$ control variables), and Section V (, `manuscript.tex:261`) writes $\mathbf{S} = \mathbf{X} - \mathbf{X}'$ in prose instead of $\mathbf{S} = \mathbf{X}' - \mathbf{X}$ as defined in Eqs. (8)–(9). The formalization consistently uses $l$ control variables and $\mathbf{S} = \mathbf{X}' - \mathbf{X}$.

## Source & Attribution

- **Title**: *Geometry-informed dynamic mode decomposition in origami dynamics*
- **Author(s)**: Shuaifeng Li, Yasuhiro Miyazawa, Koshiro Yamaguchi, Panayotis G. Kevrekidis, Jinkyu Yang
- **Copyright**: Copyright © 2023 Shuaifeng Li, Yasuhiro Miyazawa, Koshiro Yamaguchi, Panayotis G. Kevrekidis, Jinkyu Yang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2303.04323 (`arXiv:2303.04323v1`); arXiv math.DS (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (the Lean modules and companion `README.md`) is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all analytical definitions, mathematical models, dynamical-system formulations, Bloch band structures, discrete and continuum non-Abelian Zak phases, finite-chain topological boundary modes, spatial localization theorems, and numerical parameter verifications in `arXiv:2303.04323v1`, proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

Empirical experimental trajectories (digital image correlation camera measurements) and numerical time-stepping simulation plots (Figs. 1(c)–(d), 2(e)–(f), 3–7) are captured via their underlying mathematical operators, least-squares and sequential thresholded least-squares (STLSQ) algorithms, singular-value spectra, distance-correlation statistics, and nonlinear/linearized Kresling truss equations rather than raw experimental datasets, while the band-structure, finite-chain spectral, and boundary-localization results of Figs. 2(b)–(d) are proved analytically.

## Module Structure

All paper-specific declarations reside inside `namespace Papers.arxiv_2303_04323` and are re-exported by `Papers/arxiv_2303_04323.lean`:

- **`Papers.arxiv_2303_04323.Kinematics`** (`Papers/arxiv_2303_04323/Kinematics.lean`):
  - 3D Euclidean embedding of a regular $N$-gonal Kresling origami unit cell in `EuclideanSpace ℝ (Fin 3)` (`KreslingDesign`, `bottomVertex`, `topVertex`, `baseChordMidpoint`, `radialBisector`).
  - Exact derivations of the kinematic variables $(h, a, b, \Psi, \alpha, \beta)$ and 10-component geometric parameter vector $g$ from 3D Euclidean distances and inner products (`topVertex_sub_bottomVertex_coord2`, `dist_topVertex_bottomVertex_succ`, `dist_topVertex_bottomVertex`, `tan_foldingAngle_eq`, `cos_creaseVerticalAngleA`, `sin_creaseVerticalAngleA`, `cos_creaseVerticalAngleB`, `sin_creaseVerticalAngleB`), matching Eqs. (1)–(4).
  - Linear isometry across the $xz$-plane (`reflectXZ`) interchanging opposite chiralities $\theta_0 \mapsto -\theta_0$ and swapping crease branches $a \leftrightarrow b$, plus concrete cell designs for the origami chain (`chainCellDesign`: $N = 6, R = 36\,\mathrm{mm}, h_0 = 30\,\mathrm{mm}, \theta_0 = 70^\circ$) and dual origami structure (`dualCellDesign`: $h_0 = 50\,\mathrm{mm}$).

- **`Papers.arxiv_2303_04323.GiDMD`** (`Papers/arxiv_2303_04323/GiDMD.lean`):
  - Dynamic mode decomposition with control (`ControlTrajectory`, Eq. (5)) and Moore–Penrose minimum-norm Frobenius least-squares operator (`dmdCLsqOp`, `frobenius_norm_sub_dmdCLsqOp_le`).
  - Geometry-informed DMD (`GiDmdTrajectory`, `ofKreslingChain`, Eqs. (6)–(9)) assembling augmented state snapshots $\mathbf{X}, \mathbf{X}'$, forward differences $\mathbf{S} = \mathbf{X}' - \mathbf{X}$, and geometry-augmented control snapshots $\mathbf{Y}$.
  - Exact nonlinear separation between DMDc and giDMD in relative $L^2$ error (`dmdC_pos_relativeL2Error_kresling`, `dmdC_dmdCLsq_pos_relativeL2Error_kresling`, `giDmd_exact_kresling`).
  - $\ell_0$-regularized sparse regression objective (Eq. (10)) and sequential thresholded least squares (`stlsqIter`), proving monotone support shrinking (`stlsqMask_subset`), finite-time termination in at most $m l$ steps (`stlsq_terminates`), and exact sparse support recovery (`stlsq_exact_recovery`).
  - Singular-value spectrum invariance under orthogonal transformations (`giDmdSingularValue_orthogonal_mul`, `giDmdSingularValue_mul_orthogonal`), Frobenius energy identity (`sum_sq_giDmdSingularValue_eq_frobenius_norm_sq`), and rank-sparsity vanishing bounds (`giDmdSingularValue_eq_zero_of_col_support_subset`, `giDmdSingularValue_eq_zero_of_row_support_subset`).
  - Autonomous discrete-time eigenvector blow-up for $|\lambda| > 1$ (`autonomous_eigenvector_blowup`, `giDmd_autonomous_blowup`) vs. exponential contraction for $\|\mathbf{I} + \mathbf{K}\|_{\mathrm{op}} < 1$ (`autonomous_contraction_tendsto_zero`, `giDmd_autonomous_contraction`).
  - Empirical distance correlation `giDmdLogSingularDistCorr` between logarithmic singular values $\log_{10} \sigma_2$ and Lyapunov exponents $\lambda$, proving base invariance (`giDmdLogSingularDistCorr_logb_eq`), scale-shift invariance (`giDmdLogSingularDistCorr_scale_shift`), and unit correlation under exponential scaling laws (`giDmdLogSingularDistCorr_eq_one_of_exp_law`).

- **`Papers.arxiv_2303_04323.TrussMechanics`** (`Papers/arxiv_2303_04323/TrussMechanics.lean`):
  - Elastic potential energy $U(\delta u, \delta\phi)$ of a Kresling truss cell (`TrussCellParams.potentialEnergy`) and exact Fréchet/partial derivative derivation (`hasDerivAt_potentialEnergy_u`, `hasDerivAt_potentialEnergy_phi`) of the restoring force $F_n$ and torque $T_n$.
  - Nonlinear coupled separator equations of motion (`IsTrussChainMotion`, Eqs. (12)–(13)) and conservation of total mechanical energy (`hasDerivAt_totalMechanicalEnergy_eq_zero`, `totalMechanicalEnergy_eq_const`).
  - Equilibrium Hessian stiffness matrix $\mathbf{K} = \nabla^2 U(0, 0)$ (`stiffnessMatrix`), positive definiteness (`stiffnessMatrix_posDef`), chiral mirror stiffness duality ($\alpha_{11} = \beta_{11}$, $\alpha_{12} = -\beta_{12}$, $\alpha_{22} = \beta_{22}$), and linearized unit-cell equations of motion (`linearizedCellPairEOM_iff`, Eqs. (16)–(19)).
  - Numerical interval verification on Tables I–II (`paperTrussCell`) matching the paper's linearized stiffness values $\alpha_{11} = 26850\,\mathrm{N\cdot m^{-1}}$, $\alpha_{12} = -819.8\,\mathrm{N\cdot rad^{-1}}$, and $\alpha_{22} = 26.07\,\mathrm{N\cdot m\cdot rad^{-1}}$, together with disproofs of the literal Eqs. (14)–(15) expressions.

- **`Papers.arxiv_2303_04323.TopologicalChain`** (`Papers/arxiv_2303_04323/TopologicalChain.lean`):
  - Exact Bloch reduction (`bloch_reduction_iff`) of Eqs. (16)–(19) to the $4 \times 4$ Hermitian periodic Bloch dynamical matrix `blochDynamicalMat` (Eq. (20)).
  - Closed-form four-band dispersion relations (`bandFreqSq₁`–`bandFreqSq₄`), acoustic zero-mode stability (`bandFreqSq₁_nonneg`, `bandFreqSq₁_zero`), exact double degeneracy of both band pairs $(1, 2)$ and $(3, 4)$ at the Brillouin zone boundaries $k = \pm \pi / (2 h_0)$ (`bandFreqSq_bzEdge_degenerate`), global stop-band gap on `paperChain` (`globalBandGap_pos_paperChain`), and concrete dynamical equilibrium witnesses (`isTrussChainMotion_equilibrium`, `totalMechanicalEnergy_eq_const_paperTrussCell_witness`).

- **`Papers.arxiv_2303_04323.BlochEigenframes`** (`Papers/arxiv_2303_04323/BlochEigenframes.lean`):
  - Exact analytic orthonormal two-band Bloch eigenframes (`kreslingEvenLowerVec`, `kreslingOddLowerVec`, `kreslingEvenUpperVec`, `kreslingOddUpperVec`, `kreslingLowerBlochFrameCont`, `kreslingUpperBlochFrameCont`), full `4 × 4` orthonormality (`kreslingBlochVecs_orthonormal`), eigenvector verification, and `HasDerivAt` / `DifferentiableAt` regularity across the open Brillouin zone.

- **`Papers.arxiv_2303_04323.ZakPhase`** (`Papers/arxiv_2303_04323/ZakPhase.lean`):
  - Periodic $U(2)$ gauge covariance and determinant invariance of the non-Abelian Wilson loop (`wilsonLoopProd_gauge`, `wilsonLoopDet_gauge_inv`, `zakPhaseTwoBand_gauge_inv`), quantized discrete Zak phases $\varphi_{1,2} = \varphi_{3,4} = \pi \pmod{2\pi}$ (`zakPhaseTwoBand_kresling_eventually_eq_pi`, `zakPhaseTwoBand_paperChain_eq_pi`, `zakPhaseTwoBandSum_kresling_eventually_eq_neg_pi`, `zakPhaseTwoBandSum_paperChain_eq_neg_pi`), and counterexamples for literal Eq. (11) (`zakPhaseTwoBandLiteral_not_gauge_inv`, `zakPhaseTwoBandLiteral_drops_first_band`, `zakPhaseTwoBandLiteral_eq_zero_first_band_wind`).

- **`Papers.arxiv_2303_04323.ContinuumZakPhase`** (`Papers/arxiv_2303_04323/ContinuumZakPhase.lean`):
  - Continuum non-Abelian Berry derivative matrix `berryDerivMat` and Hermitian Berry connection `berryConnMat`, skew-Hermitianness (`berryDerivMat_conjTranspose_eq_neg`) and Hermitianness (`berryConnMat_isHermitian`), exact Kresling connection formula with diagonal $-h_0/2$ and non-vanishing off-diagonal coupling (`kreslingBerryOffDiag_bzEdge_ne_zero`), Brillouin-zone trace integral `intervalIntegral_trace_berryConnMat_kresling`, Picard–Lindelöf existence/uniqueness/unitarity and Jacobi determinant formula for the parallel-transport Wilson-line ODE (`wilsonLine_kreslingLower_existsUnique`, `wilsonLine_kreslingUpper_existsUnique`), closed-loop determinant `-1`, and concrete `paperChain` instantiation (`continuumZakPhase_paperChain`).

- **`Papers.arxiv_2303_04323.BoundaryStates`** (`Papers/arxiv_2303_04323/BoundaryStates.lean`):
  - Finite `L`-unit-cell (`2 L`-separator, `4 L`-DOF) truncated alternating-chirality dynamical matrix `truncatedChainMat`, reflection symmetry (`parityEquiv`), isometric parity embeddings (`evenEmbed`, `oddEmbed`), and exact block-diagonalization into `evenParityMat` and `oddParityMat` (`evenParityMat_lift_eigenvector`, `oddParityMat_lift_eigenvector`), plus single-cell spectral bounds (`paperChain_cell_spectral_bounds`, `truncatedChainMat_posSemidef_paperChain`).

- **`Papers.arxiv_2303_04323.BoundaryBulkGap`** (`Papers/arxiv_2303_04323/BoundaryBulkGap.lean`):
  - `(2 L - 1)`-dimensional lower and upper bulk-band subspaces (`lowerBulkSubspace`, `upperBulkSubspace`), coercive dipole bounds (`interiorBondStiffOp_norm_sq_ge`), Rayleigh upper/lower bounds (`lowerBulkSubspace_quadForm_le_paperChain`, `upperBulkSubspace_quadForm_ge_paperChain`), and two-sided bulk-band separation (`truncatedChainMat_bulk_gap_paperChain`).

- **`Papers.arxiv_2303_04323.BoundarySpectrum`** (`Papers/arxiv_2303_04323/BoundarySpectrum.lean`):
  - Krylov–Bogoliubov residual bounds on `evenParityMat` and `oddParityMat` (`evenParityMat_residual_le_paperChain`, `oddParityMat_residual_le_paperChain`), existence of two orthogonal topological boundary eigenmodes in `[760000, 925000]` (`exists_orthogonal_boundary_modes_paperChain`), complete eigenvalue classification (`truncatedChainMat_spectrum_classification_paperChain`), and the `L = 16` (`64`-mode, Fig. 2(c)) spectral theorem (`truncatedChainMat_spectrum_64_modes_paperChain`).

- **`Papers.arxiv_2303_04323.BoundaryLocalization`** (`Papers/arxiv_2303_04323/BoundaryLocalization.lean`):
  - Compression `perpChainMat` onto the `(4 L - 2)`-dimensional orthogonal complement of `boundarySubspace = span {leftBoundaryVec, rightBoundaryVec}`, proving its spectrum avoids `(19000, 1509000)` (`perpChainMat_eigenvaluesInc_avoid_gap_paperChain`) and every in-gap eigenmode has strictly more than `15/16` of its squared modal energy on the boundary separators `{0, 2 L - 1}` (`boundary_mode_localization_paperChain`, `exists_orthogonal_localized_boundary_modes_paperChain`, Fig. 2(d)).

- **Supporting Library Modules**:
  - `PaperLib.Analysis.Matrix.KrylovBogoliubov`: general Krylov–Bogoliubov residual inclusion, subspace-gap eigenvalue exclusion, Rayleigh-quotient spectral separation (`eigenvaluesInc_in_gap_of_two_subspaces`), and orthogonal-complement localization bounds (`norm_proj_perp_le_of_gap`) for real symmetric and complex Hermitian matrices.
  - `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares`: canonical linear least-squares solution predicate `Matrix.IsLeastSquaresSol`.
  - `PaperLib.Statistics.Dependence.DistanceCorrelation`: general finite-sample double centering, empirical distance covariance, empirical distance correlation, Cauchy–Schwarz bounds, isometry and affine invariance, and one-dimensional cut-metric nonnegativity and non-degeneracy.
