# Multi-Dimensional Collision-Matrix Kinetic Methods (`arXiv:2312.16323`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Gauthier Wissocq and Rémi Abgrall, *"A new local and explicit kinetic
method for linear and non-linear convection-diffusion problems with finite kinetic speeds: II.
Multi-dimensional case"* (`arXiv:2312.16323`).

## Source & Attribution

- **Title**: *A new local and explicit kinetic method for linear and non-linear convection-diffusion problems with finite kinetic speeds: II. Multi-dimensional case*
- **Author(s)**: Gauthier Wissocq, Rémi Abgrall
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2312.16323 (`arXiv:2312.16323v1`); arXiv math.NA (2023-12-26)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Verification Status

- **Axioms and proof status**: All declarations in `Papers.arxiv_2312_16323` and the companion
  prerequisite `PaperLib.NumericalAnalysis.TimeIntegration.LobattoIIIC` compile with zero
  `sorry`s strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Source discrepancies repaired**: Five minor locally repairable typographical or statement
  discrepancies in `main.tex` are logged in [Formalization Notes](#formalization-notes), refuted under
  standard Lean axioms by compiling counterexamples in `Papers/arxiv_2312_16323/Errata.lean`, and
  replaced by the sharp hypotheses/dimensions across the main paper modules.
- **Analytical vs. empirical benchmark boundary**: All theoretical models, propositions, examples,
  Chapman--Enskog expansions, Bouchut symmetrizability results, time/space discretizations, boundary
  reconstructions, and exact Section 5.1--5.2 analytical solutions (`adeGaussianExact`,
  `couetteIsoTemp`, `couetteAdiabTemp`) are proved formally. Empirical simulation tables/plots from
  Fortran runs (`fig:Order_ADE`, `tab:Order_ADE`, `tab:Order_Kn_ADE`, `fig:Couette_isoT`,
  `fig:Couette_adiab`, Section 5.3 shock-boundary layer plots `fig:ShockBoundary_*`), numerical
  CFL critical-value sweeps beyond the first-order forward-Euler analysis (`tab:max_CFL_LobatoIIIC`),
  and Section 6 conclusion prose represent numerical experiments rather than analytical claims; in
  Section 4.3, forward-Euler critical CFL conditions (`λ ≤ 1` for `Φ¹` and `λ = 0` for `Φ²`, `Φ⁴`)
  are proved analytically.

## Module Map

### `PaperLib` Prerequisite

- [`PaperLib.NumericalAnalysis.TimeIntegration.LobattoIIIC`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/TimeIntegration/LobattoIIIC.lean):
  2-stage order-2 (`ButcherTableau.lobattoIIICTwoTableau`) and 3-stage order-4
  (`ButcherTableau.lobattoIIICThreeTableau`) Lobatto IIIC Butcher tableaus, determinants, explicit
  inverses, node consistency, stiff accuracy, sharp quadrature/stage orders, classical orders 2 and 4,
  algebraic stability, $A$-stability, $L$-stability, and nonlinear $B$-stability.

### `Papers.arxiv_2312_16323` Modules

- [`Papers.arxiv_2312_16323`](Papers/arxiv_2312_16323/): umbrella module re-exporting all 12
  submodules.
- [`Defs.lean`](Papers/arxiv_2312_16323/Defs.lean): convection-diffusion PDEs (`ConvectionDiffusionSystem`,
  `IsEntropyCompatibleSystem`, `IsConvectionDiffusionSolution`), BGK projectors/velocities
  (`kineticProjector`, `kineticVelMatrix`, `IsValidMaxwellian`), moments matrices (`momentsMatrix`,
  `IsInvertibleMomentsMatrix`, `momentsInv`), collision blocks (`collisionMatrix`,
  `regCollisionInv`), and Chapman--Enskog Jacobian blocks (`jFluxMatrix`, `jVelMatrix`) (Sections
  2.1, 2.2, 3.1, 3.2).
- [`MomentsAndJinXin.lean`](Papers/arxiv_2312_16323/MomentsAndJinXin.lean): Footnote 2 extension of full-row-rank reduced
  moments (`exists_invertible_momentsMatrix`), Eqs. (21)--(22), Proposition 1 (:
  `proposition_HMzero`), collision conservation (`kineticProjector_mul_collisionMatrix`,
  `macroscopic_conservation_of_kinetic`), and Proposition 2 (:
  `proposition_regularized_jinXin_iff`) (Sections 3.1--3.3).
- [`ChapmanEnskog.lean`](Papers/arxiv_2312_16323/ChapmanEnskog.lean): nondimensionalization and Knudsen number, Appendix A
  (`app:CE_BGK`) BGK Chapman--Enskog expansion (`bgk_chapmanEnskog_exact`, `bgk_chapmanEnskog_isBigO`),
  collision-matrix and regularized Chapman--Enskog expansions (`collisionMatrix_chapmanEnskog_exact`,
  `collisionMatrix_chapmanEnskog_isBigO`), calibration (`collisionCalibration_iff`), Bouchut Theorem
  2.7 symmetrizability and invertibility of `J_Λ - J_f` (`bouchut_posDef`, `bouchut_isUnit`) with
  sharpness counterexamples, Knudsen estimate (Eq. 38), and high-order moment cascade (Eq. 39)
  (Sections 2.2, 3.2, Appendix A).
- [`Systems2D.lean`](Papers/arxiv_2312_16323/Systems2D.lean): 2D isotropic advection-diffusion (Example 1, `ex:ADE_2D`:
  `adeSystem`, `adeSystem_isEntropyCompatibleSystem`) and 2D compressible Navier--Stokes (Example 2,
  `ex:NS_2D`: `nsSystem`, `nsEntropy`, `strictConvexOn_nsEntropy`,
  `nsSystem_isEntropyCompatibleSystem`, `nsSystem_isEntropyCompatibleSystem_stokes`,
  `hartenEntropy_affine_of_diff_compat`).
- [`Models2D.lean`](Papers/arxiv_2312_16323/Models2D.lean): `D2Q4` model for 2D ADE (Example 3, `ex:kinetic_advection_2D`:
  `d2q4Vel`, `d2q4Maxwellian`, `isValidMaxwellian_d2q4`, `isUnit_jVel_sub_jFlux_d2q4_ade`) and
  `D2Q4` moments matrices (Example 5, `ex:moments_matrix_D2Q4`, Remark 1: `d2q4MomentsMatrixStar`,
  `d2q4MomentsMatrix`, `isInvertibleMomentsMatrix_d2q4`).
- [`Models2DJinXin.lean`](Papers/arxiv_2312_16323/Models2DJinXin.lean): `D2Q8` model and Figure 1 (`fig:D2Q8`, Example 6,
  `ex:moments_matrix_D2Q8`: `d2q8Vel`, `d2q8Maxwellian`, `d2q8MomentsMatrix`), four-wave
  `jVelMatrix_d2q4` (Example 7), `D2Q4` and `D2Q8` regularized Jin--Xin systems (Examples 8--9,
  `ex:4waves_2D_JinXin`: `jinXinAdvMatrix_d2q4_zero`, `jinXinAdvMatrix_d2q4_one`,
  `jinXinAdvMatrix_d2q8_zero`, `jinXinAdvMatrix_d2q8_one`), and Remark 2 spectra
  (`spectrum_jinXinAdvMatrix_d2q4`, `spectrum_kineticVelMatrix_d2q4`).
- [`EulerD2Q4.lean`](Papers/arxiv_2312_16323/EulerD2Q4.lean): 2D Euler `D2Q4` model (Example 4, `ex:kinetic_Euler_2D`),
  Euler flux Jacobians, eigenvalues and eigenvectors (`eigenvectors_fluxJacobian_nsFlux_zero`,
  `spectrum_fluxJacobian_nsFlux_zero`), Bouchut positivity (`posDef_bouchut_d2q4_ns`), and
  `isUnit_jVel_sub_jFlux_d2q4_ns` on `nsDomain γ`.
- [`IMEXAndDeC.lean`](Papers/arxiv_2312_16323/IMEXAndDeC.lean): semi-discrete kinetic conservation, first-order explicit
  IMEX equivalence (`isFirstOrderIMEXStep_iff_firstOrderIMEXStep`), Deferred Correction explicit
  iterations (`dec_macros_of_isIteration`, `dec_explicit_of_isIteration`,
  `isIteration_of_decExplicitStep`), and 2-stage / 3-stage Lobatto IIIC stage updates
  (`lobattoIIICTwo_dec_stageOut`, `lobattoIIICThree_dec_stageOut`) (Sections 4, 4.1, 4.2).
- [`IMEXJinXin.lean`](Papers/arxiv_2312_16323/IMEXJinXin.lean): equivalent Jin--Xin first-order IMEX and DeC schemes
  (`firstOrderIMEXStep_reg_eq_jinXinStep`, `decExplicitStep_reg_eq_jinXin`,
  `decJinXin_iterated_equiv`), Remark 4 non-commutation of `Q̄⁺` with upwinding
  (`rk4_upwind_not_in_range_reducedMomentsPinv`), Remark 5 non-simultaneous diagonalizability of
  `A₁, A₂` (`rk5_d2q4_not_simultaneously_diagonalizable`,
  `rk5_d2q8_not_simultaneously_diagonalizable`), and Section 5.1 `α = 0` reduction
  (`firstOrderJinXinStep_zero_diff`, `decJinXinExplicitStep_zero_diff`) (Sections 4.5, 5.1).
- [`SpaceAndBoundary.lean`](Papers/arxiv_2312_16323/SpaceAndBoundary.lean): finite-volume fluxes `Φ^1, Φ^2, Φ^4`
  (Section 4.3, `fvTransport_fvFlux*_poly`, `fvTransport_fvFlux*_isBigO`, `fvFlux1_euler_cfl_iff`,
  `fvFlux2_euler_cfl_iff`, `fvFlux4_euler_cfl_iff`), boundary reconstruction and Figure 2
  (`fig:sketch_bnd`, Section 4.4: `boundaryDist`, `boundaryDiffFluxExtrap_isBigO`), Remark 3 mass
  conservation (`ns_boundaryFlux_mass_conservation`), boundary flux `Φ^{2,*}` and Table 2
  (`fvFlux2Boundary_deriv_isBigO`, `boundaryInterfaceFlux_interior_congr`), and Section 5.2
  second-order Neumann wall extrapolation (`neumannZeroGradExtrap_deriv_isBigO`).
- [`AnalyticalValidations.lean`](Papers/arxiv_2312_16323/AnalyticalValidations.lean): Section 5.1 exact Gaussian ADE
  solution (`isConvectionDiffusionSolution_adeGaussianExact`, `adePaperCases_valid`) and Section 5.2
  exact isothermal and adiabatic Couette 2D Navier--Stokes solutions
  (`isConvectionDiffusionSolution_couetteIso_Icc`,
  `isConvectionDiffusionSolution_couetteAdiab_Icc`, `couette_paper_nonvacuous`).
- [`Errata.lean`](Papers/arxiv_2312_16323/Errata.lean): compiling counterexamples under standard Lean axioms for the four
  numerical/algebraic source discrepancies documented in [Formalization Notes](#formalization-notes).

## Checking

```bash
lake build --no-ansi -q PaperLib.NumericalAnalysis.TimeIntegration.LobattoIIIC 'Papers.arxiv_2312_16323'
lake exe runLinter --no-build PaperLib.NumericalAnalysis.TimeIntegration.LobattoIIIC 'Papers.arxiv_2312_16323'
lake exe module-system PaperLib.NumericalAnalysis.TimeIntegration.LobattoIIIC 'Papers.arxiv_2312_16323'
lake exe axioms --module PaperLib.NumericalAnalysis.TimeIntegration.LobattoIIIC
lake exe axioms --module 'Papers.arxiv_2312_16323'
```

## Formalization Notes

This note records five minor locally repairable typographical and statement discrepancies
identified during the Lean 4 formalization of `main.tex` (`arXiv:2312.16323`). All
discrepancies admit local repairs preserving the paper's intended results; four are accompanied by
compiling counterexamples under standard Lean axioms in [`Errata.lean`](Papers/arxiv_2312_16323/Errata.lean).

### 1. Printed Row 2 in `D2Q4` Moments Matrix (Example 5, `main.tex:507`)

- **Source statement**: In Example 5 (, `main.tex:504-512`), the
  second moments matrix `Q` prints row 2 as `[-a, -a, 0, 0]`, while asserting
  `det(Q) = det(Q_*) ≠ 0`.
- **Discrepancy**: With `[-a, -a, 0, 0]` in row 2, rows 1, 2, and 4 become linearly dependent
  (`2 * row₂ = (-a) * (row₁ + row₄)`), so `det(Q_printed) = 0` for all `a ∈ ℝ` and `p ≥ 1`. The
  first-order block `ℙ Λ₁` requires `[-a, a, 0, 0]`, matching `Q_*` (`main.tex:487`) and Example 8
  (`main.tex:906`).
- **Counterexample & repair**:
  - Refutation: `Papers.arxiv_2312_16323.erratum_ex5_printed_momentsMatrix_singular` (`Errata.lean`)
    shows `momentsDet _ (d2q4PrintedMomentsMatrix a p) = 0` and
    `¬ IsInvertibleMomentsMatrix _ (d2q4PrintedMomentsMatrix a p)` for every `a : ℝ` and `0 < p`.
  - Repair (`Models2D.lean`): `d2q4MomentsMatrix` uses `d2q4Vel` with row 2 equal to `[-a, a, 0, 0]`,
    yielding `momentsDet_d2q4` (`(8 * a ^ 2) ^ p`) and `isInvertibleMomentsMatrix_d2q4` for `a ≠ 0`.

### 2. Factor and Block-Dimension Omissions (Examples 7, 8, 9 & Section 5.1)

- **Source statements**:
  1. Example 7 (`main.tex:748`) states `J_Λ = a² I_p` for the four-wave `D2Q4` model.
  2. Example 8 (, `main.tex:930`) prints `A₂` as a `3 × 3` matrix
     without `⊗ I_p`, and Example 9 (`main.tex:972`) prints `Q̄⁺` as an `8 × 3` matrix without
     `⊗ I_p`.
  3. Section 5.1 (`main.tex:1546`) writes `Ĉ_{(p)}⁻¹ = 0_{dkp × dkp}` in the `α = 0` zero-diffusion
     limit of Eq. (63).
- **Discrepancy**:
  1. In `d = 2` dimensions with `Λ₁ = diag(-a, a, 0, 0) ⊗ I_p` and `Λ₂ = diag(0, 0, -a, a) ⊗ I_p`,
     summing over the four waves gives `J_Λ = (a² / 2) I_{2p}` of order `(2p) × (2p)`.
  2. For a general `p`-equation system, `A₂` acts on `(d + 1)p = 3p` components and `Q̄⁺` maps from
     `3p` reduced moments to `kp = 8p` kinetic variables, requiring the `⊗ I_p` factors.
  3. In Eq. (63) (`main.tex:1298, 1314`), `Ĉ_{(p)}` is a block-diagonal `(sdp) × (sdp)` matrix across
     `s` Runge--Kutta sub-time nodes and `d` directions (independent of `k`).
- **Counterexamples & repairs**:
  - Refutations: `Papers.arxiv_2312_16323.erratum_ex7_d2q4_jVelMatrix_ne_a_sq` and
    `Papers.arxiv_2312_16323.erratum_kronecker_dimension_mismatch` (`Errata.lean`).
  - Repairs: `Models2DJinXin.lean` proves `jVelMatrix_d2q4` (`(a ^ 2 / 2) • 1` on `Fin 2 × Fin p`),
    `jinXinAdvMatrix_d2q4_one`, and `reducedMomentsPinv_d2q8` with explicit Kronecker factors;
    `IMEXJinXin.lean` uses the `(sdp) × (sdp)` block dimension in `decJinXinExplicitStep_zero_diff`
    and `calibratedCtildeInv_adeSystem_zero`.

### 3. Non-Uniqueness of `{1,2}`-Reflexive Inverse Characterization (Proposition 2, `main.tex:823`)

- **Source statement**: Proposition 2 (, `main.tex:823`) characterizes `Q̄⁺` as "the
  only matrix satisfying `Q̄ Q̄⁺ Q̄ = Q̄` and `Q̄⁺ Q̄ Q̄⁺ = Q̄⁺`".
- **Discrepancy**: Because `Q̄` has size `(d + 1)p × kp` with `k = 1 + d + h`, whenever high-order
  moments are nontrivial (`h ≥ 1`) and `p ≥ 1`, any right inverse `Q⁻¹ ([I_{(d+1)p}; 0] + [0; Z])`
  with an arbitrary `hp × (d + 1)p` matrix `Z` satisfies both `{1,2}`-reflexive inverse equations.
  The proof in `main.tex:879-885` selects the canonical inverse `Q̄⁺ := Q⁻¹ [I_{(d+1)p}; 0]`, which is
  uniquely singled out once the regularization constraint `ℍ Q̄⁺ = 0` is included.
- **Counterexample & repair**:
  - Refutations: `Papers.arxiv_2312_16323.erratum_prop2_reflexiveInverse_not_unique` (general
    existence of `QbarPlusAlt ≠ reducedMomentsPinv hk Q` for `0 < h, 0 < p`) and
    `Papers.arxiv_2312_16323.erratum_prop2_d2q4_witness` (`D2Q4` witness at `p = 1, a = 1`) in
    `Errata.lean`.
  - Repair (`MomentsAndJinXin.lean`): `reducedMomentsPinv` uses the proof formula `Q⁻¹ [I_{(d+1)p}; 0]`,
    satisfying `isReflexiveInverse_reducedMomentsPinv`, `reducedMomentsMatrix_mul_reducedMomentsPinv`,
    `highMoment_mul_reducedMomentsPinv`, and `proposition_regularized_jinXin_iff`.

### 4. Omitted Absolute Values in Subcharacteristic Conditions (Ex. 3, Sec. 5.1, Sec. 5.2)

- **Source statements**: Example 3 (`main.tex:279`) and Section 5.1 (`main.tex:1431`) write the 2D
  scalar advection-diffusion subcharacteristic condition as `a > 2 max(f₁'(ℙ F), f₂'(ℙ F))` and
  `a > 2 max(c₁, c₂)`. Section 5.2 (`main.tex:1611`; similarly `main.tex:1631, 1695`) writes
  `max(ρ(f₁'(u)), ρ(f₂'(u))) = max(u + c, v + c)` and `a > 2 max(u + c, v + c)` for 2D Euler.
- **Discrepancy**: All numerical test cases in Section 5 have nonnegative velocities (`c₁ = c₂ = 10`
  or `u, v ≥ 0`), where absolute values are redundant. In general, for negative velocities (such as
  `c₁ = c₂ = -10` with `a = 1`, or `u = -10, v = 0` with `a = 5, γ = 7/5`), the literal inequalities
  hold while Maxwellian monotonicity (`A₀ M'_1 > 0`) and `max(|u| + c, |v| + c)` fail.
- **Counterexamples & repairs**:
  - Refutations: `Papers.arxiv_2312_16323.erratum_ade_subcharacteristic_without_abs` and
    `Papers.arxiv_2312_16323.erratum_ns_subcharacteristic_without_abs` (`Errata.lean`).
  - Repairs: `Models2D.lean` (`isUnit_jVel_sub_jFlux_d2q4_ade`, `deriv_d2q4Maxwellian_ade_pos`) and
    `EulerD2Q4.lean` (`posDef_bouchut_d2q4_ns`, `isUnit_jVel_sub_jFlux_d2q4_ns`) require the sharp
    bounds `2 * max |c₁| |c₂| < a` and `2 * max (|u| + c) (|v| + c) < a`.

### 5. Typographical Note: Blank `(4, 4)` Entries in `D₁₂` and `D₂₁` (Example 2, `main.tex:193, 200`)

- **Source text**: In `main.tex:193` (`D₁₂`) and `main.tex:200` (`D₂₁`), the fourth column of row 4
  leaves out the final `& 0` entry (`-(μ + λ) u v & μ v & λ u` and `-(μ + λ) u v & λ v & μ u &`).
- **Formalization choice**: In [`Systems2D.lean`](Papers/arxiv_2312_16323/Systems2D.lean) (`nsDiff`), those `(4, 4)` entries
  are set to `0`, under which viscous entropy compatibility holds
  (`nsSystem_isEntropyCompatibleSystem`, `nsSystem_isEntropyCompatibleSystem_stokes`).
