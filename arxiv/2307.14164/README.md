# Towards Continuous Time Finite Horizon LQR Control in `SE(3)`

Lean 4 formalization of the mathematical definitions, derivations, and finite-horizon time-varying
LQR trajectory-stabilization framework of Shivesh Kumar, Andreas Mueller, Patrick Wensing, and
Frank Kirchner, *"Towards Continuous Time Finite Horizon LQR Control in SE(3)"*
(`arXiv:2307.14164v1`), proved under standard Lean axioms.

## Formalization Notes

This document records minor typographical discrepancies identified in the compiled LaTeX source
`main.tex` of Shivesh Kumar, Andreas Mueller, Patrick Wensing, and
Frank Kirchner, *"Towards Continuous Time Finite Horizon LQR Control in SE(3)"* (`arXiv:2307.14164v1`),
together with their amended formulations and compiling Lean 4 counterexample witnesses.

### 1. Screw-Pitch Translational Term in the Homogeneous `SE(3)` Exponential Map (`main.tex:165–178`)

- **Source location**: Section II.B, Equation (6), display equation for `\exp(\hat{\mathbf{X}})`
  (`main.tex`, lines 165–178, `arXiv:2307.14164v1`).
- **Printed expression**: For `\mathbf{X} = (\mathbf{x}, \mathbf{y})` with `\mathbf{x} \neq \mathbf{0}`,
  the top-right `3 × 1` translational column of `\exp(\hat{\mathbf{X}})` is printed as
  `(\mathbf{I} - \mathbf{R})\tilde{\mathbf{x}}\mathbf{y} / \|\mathbf{x}\|^2 + h\mathbf{y}`, where
  the scalar pitch symbol `h` is not defined in the surrounding text and multiplies `\mathbf{y}`
  rather than the rotation axis `\mathbf{x}`.
- **Mathematical discrepancy and repair**: In the cited reference A. Mueller (2021), *"Review of
  the exponential and Cayley map on SE(3) as relevant for Lie group integration of the generalized
  Poisson equation and flexible multibody systems"*, Proc. R. Soc. A 477:20210303, the screw pitch
  scalar is `h = (\mathbf{x}^T\mathbf{y}) / \|\mathbf{x}\|^2` and the parallel projection term is
  `h\mathbf{x} = ((\mathbf{x}^T\mathbf{y}) / \|\mathbf{x}\|^2)\mathbf{x}` along the rotation axis
  `\mathbf{x}`. Because `\tilde{\mathbf{x}}^2 = -\|\mathbf{x}\|^2 \mathbf{I} +
  \mathbf{x}\mathbf{x}^T`, the identity
  `\mathbf{dexp}_{\mathbf{x}}\mathbf{y} =
  (\mathbf{I} - \mathbf{R})\tilde{\mathbf{x}}\mathbf{y} / \|\mathbf{x}\|^2 +
  ((\mathbf{x}^T\mathbf{y}) / \|\mathbf{x}\|^2)\mathbf{x}` requires the last term to lie along
  `\mathbf{x}`; when `\mathbf{x}` and `\mathbf{y}` are non-collinear and `h \neq 0`, adding
  `h\mathbf{y}` instead of `h\mathbf{x}` alters the component orthogonal to `\mathbf{x}`.
- **Lean formalization and counterexample**: Both the printed formula
  `Papers.«arxiv-2307.14164».se3ExpTransPaper` and the repaired translational map
  `Papers.«arxiv-2307.14164».se3ExpTrans` (used in `Papers.«arxiv-2307.14164».se3ExpHomog`, with
  exact differential identity `Papers.«arxiv-2307.14164».se3ExpTrans_eq_dexpSO3_mulVec`) are
  formalized in `Papers/arxiv-2307.14164/ExponentialSE3.lean`, together with their agreement on
  zero-pitch screws (`Papers.«arxiv-2307.14164».se3ExpTransPaper_zero_eq_se3ExpTrans_of_orthog`)
  and the compiling counterexample
  `Papers.«arxiv-2307.14164».se3ExpTransPaper_ne_se3ExpTrans_counterexample`.

### 2. Parenthesization in the Directional Derivative `(\mathrm{D}_{\mathbf{X}}\mathbf{Ddexp}^{-1})(\mathbf{U})` (`main.tex:281–314`)

- **Source location**: Section II.C, unnumbered display equation (`diff2dexpInvSO31`) for
  `(\mathrm{D}_{\mathbf{X}}\mathbf{Ddexp}^{-1})(\mathbf{U})`
  (`main.tex`, lines 281–314, `arXiv:2307.14164v1`).
- **Printed expression**: On line 290, the term
  `\tfrac{1}{4}(\mathbf{x}^T\mathbf{u})(\tilde{\mathbf{x}}\tilde{\mathbf{y}} +
  \tilde{\mathbf{y}}\tilde{\mathbf{x}})` is placed inside the outer parentheses multiplied by
  `(1 - \gamma) / \|\mathbf{x}\|^2`, and on lines 302–305 the factor
  `(\mathbf{x}^T\mathbf{v} + \mathbf{y}^T\mathbf{u})` multiplies
  `(2 + \tfrac{1}{4}(\mathbf{x}^T\mathbf{y})(\mathbf{x}^T\mathbf{u}) - \gamma - \tfrac{1}{\beta})
  \tilde{\mathbf{x}}^2`.
- **Mathematical discrepancy and repair**: Because a directional derivative at `\mathbf{X}` in
  direction `\mathbf{U} = (\mathbf{u}, \mathbf{v})` must be linear (and in particular homogeneous
  of degree 1) in `\mathbf{U}`, the product
  `(\mathbf{x}^T\mathbf{v} + \mathbf{y}^T\mathbf{u}) \cdot
  \tfrac{1}{4}(\mathbf{x}^T\mathbf{y})(\mathbf{x}^T\mathbf{u})` on lines 302–305 is quadratic in
  `\mathbf{U}`. Differentiating
  `(\mathrm{D}_{\mathbf{x}}\mathbf{dexp}^{-1})(\mathbf{y})` (`main.tex:210–220`) using
  `\gamma^2 + \|\mathbf{x}\|^2 / 4 = 1 / \beta` (`Papers.«arxiv-2307.14164».gammaSO3_sq_add_quarter_normSq3`)
  places `((\mathbf{x}^T\mathbf{u}) / (4\|\mathbf{x}\|^2))(\tilde{\mathbf{x}}\tilde{\mathbf{y}} +
  \tilde{\mathbf{y}}\tilde{\mathbf{x}})` outside `(1 - \gamma)` and places
  `\tfrac{1}{4}(\mathbf{x}^T\mathbf{y})(\mathbf{x}^T\mathbf{u})` as an additive term alongside
  `(\mathbf{x}^T\mathbf{v} + \mathbf{y}^T\mathbf{u})(2 - \gamma - 1/\beta)` inside the coefficient
  of `-\tilde{\mathbf{x}}^2 / \|\mathbf{x}\|^4` (cf. A. Mueller 2021).
- **Lean formalization and counterexample**: Both the printed expression
  `Papers.«arxiv-2307.14164».dDdexpInvSE3Paper` (`Papers.«arxiv-2307.14164».dDexpInvSE3Paper`) and
  the repaired linear directional derivative `Papers.«arxiv-2307.14164».dDdexpInvSE3`
  (`Papers.«arxiv-2307.14164».dDexpInvSE3`, with linearity theorems
  `Papers.«arxiv-2307.14164».dDexpInvSE3_add_right`,
  `Papers.«arxiv-2307.14164».dDexpInvSE3_smul_right`, and the compiling counterexample
  `Papers.«arxiv-2307.14164».dDdexpInvSE3Paper_not_homogeneous_counterexample`) are formalized in
  `Papers/arxiv-2307.14164/DifferentialDexp.lean`, and the exact `HasDerivAt` directional
  derivative proofs `Papers.«arxiv-2307.14164».hasDerivAt_dDexpInvSO3_line` and
  `Papers.«arxiv-2307.14164».hasDerivAt_dexpInvSE3_line` are formalized in
  `Papers/arxiv-2307.14164/DifferentialDexpAnalytic.lean`.

### 3. Signs in the Top-Left Kinematic and Bottom-Right Coriolis Blocks of the State Jacobian `\mathbf{A}` (`main.tex:382–401`)

- **Source location**: Section III.C, Equation (19) (lines 382–390) and the
  column-assembly display for `\partial(\mathbf{dexp}_{-\mathbf{S}}^{-1}\mathbf{V})/\partial\mathbf{S}`
  (lines 394–401) in `main.tex` (`arXiv:2307.14164v1`).
- **Printed expression**:
  1. Equation (19) writes the bottom-right `6 × 6` block of
     `\mathbf{A} = \partial\mathbf{f}/\partial\mathbf{x}` as
     `+\mathbf{M}^{-1} \frac{\partial(\mathbf{ad}_{\mathbf{V}}^T \mathbf{M} \mathbf{V})}{\partial\mathbf{V}}`.
  2. The top-left column display on lines 394–401 writes the `j`-th column of
     `\partial(\mathbf{dexp}_{-\mathbf{S}}^{-1}\mathbf{V})/\partial\mathbf{S}` as
     `(\mathrm{D}_{-\mathbf{S}}\mathbf{dexp}^{-1})(\mathbf{e}_j)\mathbf{V}`, omitting the inner
     chain-rule minus sign from differentiating `\mathbf{S} \mapsto -\mathbf{S}`.
- **Mathematical discrepancy and repair**:
  1. In Equation (17) (lines 358–372), the twist-acceleration
     component of `\mathbf{f}(\mathbf{x}, \mathbf{W})` is
     `\mathbf{M}^{-1}(\mathbf{W} - \mathbf{ad}_{\mathbf{V}}^T \mathbf{M} \mathbf{V})`, carrying a
     minus sign before `\mathbf{ad}_{\mathbf{V}}^T \mathbf{M} \mathbf{V}`; differentiating with
     respect to `\mathbf{V}` therefore yields
     `-\mathbf{M}^{-1} \frac{\partial(\mathbf{ad}_{\mathbf{V}}^T \mathbf{M} \mathbf{V})}{\partial\mathbf{V}}`
     (`Papers.«arxiv-2307.14164».hasDerivAt_forwardDynamics_twist_line`).
  2. By the chain rule applied to `\mathbf{S} \mapsto \mathbf{dexp}_{-\mathbf{S}}^{-1}\mathbf{V}`,
     the directional derivative in direction `\delta\mathbf{S}` is
     `(\mathrm{D}_{-\mathbf{S}}\mathbf{dexp}^{-1})(-\delta\mathbf{S})\mathbf{V} =
     -(\mathrm{D}_{-\mathbf{S}}\mathbf{dexp}^{-1})(\delta\mathbf{S})\mathbf{V}`
     (`Papers.«arxiv-2307.14164».hasDerivAt_localReconstructionCoordDeriv_line`), combining with
     the bottom-right sign into the exact full state-space Jacobian theorem
     `Papers.«arxiv-2307.14164».hasDerivAt_stateDynamics_state_line`.
- **Lean formalization and counterexamples**: Both the printed matrices
  (`Papers.«arxiv-2307.14164».dexpInvLinearizationBlockPaper`,
  `Papers.«arxiv-2307.14164».stateJacobianMatrixPaper`) and the sign-consistent Jacobian
  (`Papers.«arxiv-2307.14164».dexpInvLinearizationBlock`,
  `Papers.«arxiv-2307.14164».stateJacobianMatrix`) are formalized in
  `Papers/arxiv-2307.14164/DynamicsLinearization.lean`, together with the compiling counterexamples
  `Papers.«arxiv-2307.14164».dexpInvLinearizationBlockPaper_sign_counterexample` and
  `Papers.«arxiv-2307.14164».stateJacobianMatrixPaper_bottomRight_sign_counterexample`.

### 4. Terminal-Time Argument in the Finite-Horizon Quadratic Tracking Cost (`main.tex:450`)

- **Source location**: Section IV, unnumbered display equation for `J`
  (`main.tex`, line 450, `arXiv:2307.14164v1`).
- **Printed expression**: The finite-horizon tracking cost is printed as
  `J = \bar{\mathbf{x}}^T(t)\mathbf{Q}_f\bar{\mathbf{x}}(t) + \int_0^{t_f} (\bar{\mathbf{x}}^T(t)\mathbf{Q}\bar{\mathbf{x}}(t) + \bar{\mathbf{W}}(t)\mathbf{R}\bar{\mathbf{W}}(t))\,dt`,
  evaluating the terminal state penalty `\mathbf{Q}_f` at the integration/free time variable `t`
  rather than at the horizon endpoint `t_f`.
- **Mathematical discrepancy and repair**: For the finite-horizon cost `J` on `[0, t_f]` to match
  the Differential Riccati Equation terminal condition `\mathbf{S}(t_f) = \mathbf{Q}_f`
  (Equation (22), `main.tex:461–463`) and the optimal cost-to-go identity
  `J^*(\bar{\mathbf{x}}(0)) = \bar{\mathbf{x}}^T(0)\mathbf{S}(0)\bar{\mathbf{x}}(0)`
  (Equation (24)), the terminal penalty must be evaluated at `t = t_f`, i.e.,
  `\bar{\mathbf{x}}^T(t_f)\mathbf{Q}_f\bar{\mathbf{x}}(t_f)` (with the standard quadratic form
  `\bar{\mathbf{W}}^T(t)\mathbf{R}\bar{\mathbf{W}}(t)` in the integrand).
- **Lean formalization**: Both the printed expression with free time argument `t`
  (`Papers.«arxiv-2307.14164».finiteHorizonTrackingCostPaper`) and the repaired horizon-endpoint
  cost (`Papers.«arxiv-2307.14164».finiteHorizonTrackingCost`, used in the completion-of-squares
  and optimality theorems) are formalized in
  `Papers/arxiv-2307_14164/TrajectoryStabilization.lean`, together with
  `Papers.«arxiv-2307.14164».finiteHorizonTrackingCostPaper_at_tf` proving their agreement at
  `t = tf`.

### 5. State Error vs. State-Derivative Error in the Full Optimal Wrench Formula (`main.tex:465–467`)

- **Source location**: Section IV, Equation (23) (`main.tex`,
  lines 465–467, `arXiv:2307.14164v1`).
- **Printed expression**: Immediately after stating the linear optimal error control law
  `\bar{\mathbf{W}}^*(t) = -\mathbf{K}(t)\bar{\mathbf{x}}(t)` on line 464, Equation (23) expands
  `\mathbf{W}^*(t)` as `\mathbf{W}^*(t) = \mathbf{W}_0(t) - \mathbf{K}(t)(\dot{\mathbf{x}}(t) -
  \dot{\mathbf{x}}_0(t))` with overdots on `\mathbf{x}(t)` and `\mathbf{x}_0(t)`.
- **Mathematical discrepancy and repair**: By the definition of the tracking errors on lines
  427–428, `\bar{\mathbf{x}}(t) = \mathbf{x}(t) - \mathbf{x}_0(t)` and
  `\bar{\mathbf{W}}(t) = \mathbf{W}(t) - \mathbf{W}_0(t)`. Substituting these definitions into
  `\bar{\mathbf{W}}^*(t) = -\mathbf{K}(t)\bar{\mathbf{x}}(t)` gives
  `\mathbf{W}^*(t) = \mathbf{W}_0(t) - \mathbf{K}(t)(\mathbf{x}(t) - \mathbf{x}_0(t))`
  (`Papers.«arxiv-2307.14164».wrenchTrackingError_optimalTrackingWrench`).
- **Lean formalization and counterexample**: Both the repaired tracking controller
  `Papers.«arxiv-2307.14164».optimalTrackingWrench` and the printed expression
  `Papers.«arxiv-2307.14164».optimalTrackingWrenchPaper` are formalized in
  `Papers/arxiv-2307.14164/TrajectoryStabilization.lean`, together with the compiling
  counterexample
  `Papers.«arxiv-2307.14164».optimalTrackingWrenchPaper_ne_optimalTrackingWrench_counterexample`.

## Source & Attribution

- **Title**: *Towards Continuous Time Finite Horizon LQR Control in SE(3)*
- **Author(s)**: Shivesh Kumar, Andreas Mueller, Patrick Wensing, Frank Kirchner
- **Copyright**: Copyright © 2023 Shivesh Kumar, Andreas Mueller, Patrick Wensing, Frank Kirchner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2307.14164 (`arXiv:2307.14164v1`); arXiv cs.RO (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Summary

All mathematical definitions, algebraic identities, differential formulas, state-space
linearizations, and optimal control theorems in Sections II–IV of `arXiv:2307.14164v1` (Section V,
lines 475–478, is conclusion and outlook prose containing no mathematical claims) are formalized in
`Papers/arxiv-2307.14164/` under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), with zero custom axioms and zero external megatheorems:

1. **Section II (`ExponentialSE3.lean`, `DifferentialDexp.lean`, `DifferentialDexpAnalytic.lean`)**:
   - Right-trivialized differential relation `(D_X exp)(Y) = dexp_X(Y) exp(X)` (Equation (1),
     instantiated analytically on `SO(3)` via `hasDerivAt_rodriguesExp_line` and
     `isRightTrivializedDexp_rodriguesExp`) and the Bernoulli operator and matrix power-series
     partial sums of `dexp` and `dexp⁻¹` (Equations (2)–(5)), together with their intertwining
     under any vector-representation map `hat` and the two-term truncation `I - (1 / 2) ad_X`.
   - `so(3)` skew-symmetric cross-product matrix `skew3`, Lie bracket homomorphism
     `[skew3 x, skew3 y] = skew3 (x × y)`, Cayley–Hamilton identities
     `(skew3 x)^3 = -‖x‖^2 skew3 x` and `(skew3 x)^4 = -‖x‖^2 (skew3 x)^2`, trigonometric
     coefficients `alphaSO3`, `betaSO3`, `gammaSO3` satisfying
     `alphaSO3(x)^2 + (‖x‖^2 / 4) betaSO3(x)^2 = betaSO3(x)`, Rodrigues rotation formula
     `rodriguesExp` (Equation (7)), orthogonality `R(x)ᵀ R(x) = I = R(x) R(x)ᵀ`, unit determinant
     `det R(x) = 1`, canonical `Matrix.specialOrthogonalGroup (Fin 3) ℝ` membership
     `rodriguesExpSO3`, the `SO(3)` differential `dexpSO3`, and the `4 × 4` homogeneous `SE(3)`
     exponential map `se3ExpHomog` (Equation (6)) with `se3ExpTrans_eq_dexpSO3_mulVec`.
   - Closed-form `SO(3)` inverse differential `dexpInvSO3` with mutual inverse proofs
     `dexpSO3_mul_dexpInvSO3` and `dexpInvSO3_mul_dexpSO3`, block `SE(3)` differential `dexpSE3`
     and inverse differential `dexpInvSE3` (Equation (9)) with mutual inverse proofs
     `dexpSE3_mul_dexpInvSE3` and `dexpInvSE3_mul_dexpSE3`, parameter-free local reconstruction
     equation `V = dexp_{-X} X'` (Equation (8)) and its inverse `X' = dexp_{-X}⁻¹ V`
     (`localReconstruction_eq_iff`), little adjoint matrix `adSE3` (Equation (10)) and its reduced
     powers `adSE3_sq` and `adSE3_pow_four`, the Bottasso–Bullo–Murray quartic polynomial
     representation `dexpInvSE3Quartic` (Equation (11)), the exact algebraic equivalence
     `dexpInvSE3Quartic X = dexpInvSE3 X` for all `X ∈ ℝ⁶`, removable-singularity `Filter.Tendsto`
     limits at `x = 0` (`tendsto_dexpInvSE3_rotPart_zero`,
     `tendsto_dexpInvSE3Quartic_rotPart_zero`), closed-form directional derivatives `dDexpInvSO3`
     (Equation (13)), `dDdexpInvSE3`, and `dDexpInvSE3` (Equation (12)), and exact analytic
     `HasDerivAt` directional derivative proofs (`hasDerivAt_dexpInvSO3_line`,
     `hasDerivAt_dDexpInvSO3_line`, `hasDerivAt_dexpInvSE3_line`).
2. **Section III (`DynamicsLinearization.lean`)**:
   - Block-diagonal `6 × 6` mass-inertia matrix `massInertiaMatrix I_b m` (Equation (15)), its
     symmetry and positive definiteness `posDef_massInertiaMatrix` whenever `I_b ≻ 0` and `m > 0`,
     gyroscopic Coriolis wrench `coriolisWrench M V = (ad_V)ᵀ M V` and power-orthogonality
     `V ⬝ᵥ coriolisWrench M V = 0`, Newton–Euler inverse dynamics `rigidBodyEOM` (Equation (14)),
     forward dynamics `forwardDynamics` (Equation (16)), and their equivalence.
   - 12D state-space representation `x = (S, V) ∈ ℝ¹²` (`StateIdx`) and first-order ODE
     `stateDynamics M x W` (Equation (17)).
   - Tensor-free geometric linearization (Equations (18)–(20)): column-assembled kinematic
     Jacobian block `dexpInvLinearizationBlockPaper` (and chain-rule signed
     `dexpInvLinearizationBlock`), tensor-elimination identity
     `dexpInvLinearizationBlockPaper S V *ᵥ δS = dDexpInvSE3 (-S) δS *ᵥ V`, column-assembled
     Coriolis Jacobian `coriolisJacobian M V`, exact quadratic Taylor expansion and `HasDerivAt`
     directional derivatives of `localReconstructionCoordDeriv`, `coriolisWrench`,
     `forwardDynamics`, and `stateDynamics` (`hasDerivAt_localReconstructionCoordDeriv_line`,
     `hasDerivAt_coriolisWrench_line`, `hasDerivAt_forwardDynamics_twist_line`,
     `hasDerivAt_stateDynamics_state_line`, `hasDerivAt_stateDynamics_wrench_line`), and
     linearized state-space matrices `stateJacobianMatrix` (`A`) and `stateInputMatrix` (`B`).
3. **Section IV (`TrajectoryStabilization.lean`)**:
   - Tracking error coordinates `\bar{x}(t) = x(t) - x₀(t) ∈ ℝ¹²` and
     `\bar{W}(t) = W(t) - W₀(t) ∈ ℝ⁶`, exact error dynamics, and first-order Taylor cancellation
     along the nominal trajectory `(x₀(t), W₀(t))`.
   - Quadratic stage cost `trackingStageCost`, finite-horizon tracking cost functional
     `finiteHorizonTrackingCost` on `[0, t_f]`, and Differential Riccati Equation
     `IsDiffRiccatiSolution` (Equations (21)–(22)) bridged to `Matrix.careResidual`.
   - Time-varying LQR feedback gain `tvlqrGain` (`Matrix.careGain`), optimal linear error control
     `optimalErrorWrench`, full tracking wrench `optimalTrackingWrench` (Equation (23)), optimal
     cost-to-go `optimalCostToGo` (Equation (24)), pointwise and integral completion of squares,
     global optimality lower bound and attainment, symmetry and positive semi-definiteness of the
     square-root factorization `S(t) = P(t)ᵀ P(t)`, and joint intended-domain non-vacuity on the
     linearized 12D/6D `SE(3)` rigid-body dynamics with positive-definite weights and decaying
     closed-loop trajectory (`tvlqr_se3_nonvacuity_witness`).

## Section-to-Module Mapping

| Paper Section | Lines in `main.tex` | Lean Module |
|:--- |:--- |:--- |
| Section II.A & II.B (`exp` on `SO(3)` and `SE(3)`) | 101–185 | `Papers/arxiv-2307.14164/ExponentialSE3.lean` |
| Section II.B–II.C (algebraic `dexp`, `dexp⁻¹`, `ad_X`, `D dexp⁻¹`) | 186–323 | `Papers/arxiv-2307.14164/DifferentialDexp.lean` |
| Section II.B–II.C (analytic `Tendsto` limits & `HasDerivAt` of `dexp⁻¹`) | 195–323 | `Papers/arxiv-2307.14164/DifferentialDexpAnalytic.lean` |
| Section III (EOM & Geometric Linearization) | 327–421 | `Papers/arxiv-2307.14164/DynamicsLinearization.lean` |
| Section IV (Trajectory Stabilization via TVLQR) | 423–474 | `Papers/arxiv-2307.14164/TrajectoryStabilization.lean` |
| Umbrella Export | 1–488 | `Papers/arxiv-2307.14164.lean` |

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Eq. (1) (`main.tex:116–124`) | `Papers.«arxiv-2307.14164».IsRightTrivializedDexp`, `Papers.«arxiv-2307.14164».isRightTrivializedDexp_iff_eq_mul_inv`, `Papers.«arxiv-2307.14164».hasDerivAt_rodriguesExp_line`, `Papers.«arxiv-2307.14164».isRightTrivializedDexp_rodriguesExp` | Source assumes `\exp(\hat{\mathbf{X}}) \in G` is an invertible group element; Lean takes `[Fintype ι] [DecidableEq ι]` and `(hexp : IsUnit expX.det)` for the abstract matrix inverse characterization, and proves the analytic `SO(3)` instantiation `hasDerivAt_rodriguesExp_line` and `isRightTrivializedDexp_rodriguesExp` unconditionally for all `x, y : Fin 3 → ℝ`. | Both state `(\mathrm{D}_{\hat{\mathbf{X}}}\exp)(\hat{\mathbf{Y}}) = \mathrm{dexp}_{\hat{\mathbf{X}}}(\hat{\mathbf{Y}})\exp(\hat{\mathbf{X}})` and its equivalent solved form, and Lean proves the exact `HasDerivAt` relation `\frac{d}{dt}\big|_{t=0} R(x + ty) = \widetilde{\mathbf{dexp}_x y}\,R(x)` on `SO(3)`. | Canonical `HasDerivAt`, `Matrix ι ι ℝ` multiplication, `rodriguesExp`, `dexpSO3`, and `skew3`. | Verified `#check @isRightTrivializedDexp_rodriguesExp`, unconditional analytic proof across both `x = 0` and `x ≠ 0`, and invertibility guard `IsUnit expX.det`. | `FAITHFUL` |
| Eqs. (2)–(5) (`main.tex:136–156`) | `Papers.«arxiv-2307.14164».dexpOperatorPartialSum`, `Papers.«arxiv-2307.14164».dexpInvOperatorPartialSum`, `Papers.«arxiv-2307.14164».dexpMatrixPartialSum`, `Papers.«arxiv-2307.14164».dexpInvMatrixPartialSum`, `Papers.«arxiv-2307.14164».hat_dexpMatrixPartialSum_eq`, `Papers.«arxiv-2307.14164».hat_dexpInvMatrixPartialSum_eq`, `Papers.«arxiv-2307.14164».dexpInvMatrixPartialSum_two` | Source assumes a linear Lie-algebra isomorphism `hat` intertwining `\mathrm{ad}_{\hat{\mathbf{X}}}(\hat{\mathbf{Y}}) = \widehat{\mathbf{ad}_{\mathbf{X}}\mathbf{Y}}`; Lean takes `(hat : (ι → ℝ) →ₗ[ℝ] E)`, `(adOp : E →ₗ[ℝ] E)`, `(adX : Matrix ι ι ℝ)`, and `(hinter : ∀ Y, adOp (hat Y) = hat (adX *ᵥ Y))`. | Both equate the operator and matrix Bernoulli/factorial series expansions term-by-term for arbitrary truncation order `N` and evaluate the two-term Bernoulli truncation `I - (1/2)\mathbf{ad}_{\mathbf{X}}`. | Canonical `bernoulli` numbers from `Mathlib.NumberTheory.Bernoulli`, `Nat.factorial`, `LinearMap`, and `Matrix`. | Verified `B_0 = 1` and `B_1 = -1/2` sign convention in `bernoulli` matching Eq. (11) `I - (1/2)ad_X`, with factorial denominators non-zero for all `i : ℕ`. | `FAITHFUL` |
| Eq. (6) Homogeneous `SE(3)` exponential (`main.tex:164–178`) | `Papers.«arxiv-2307.14164».dexpSO3`, `Papers.«arxiv-2307.14164».se3ExpTransPaper`, `Papers.«arxiv-2307.14164».se3ExpTrans`, `Papers.«arxiv-2307.14164».se3ExpTrans_eq_dexpSO3_mulVec`, `Papers.«arxiv-2307.14164».se3ExpHomog`, `Papers.«arxiv-2307.14164».se3ExpHomog_rotPart_zero`, `Papers.«arxiv-2307.14164».se3ExpTransPaper_ne_se3ExpTrans_counterexample` | Unconditional for `\mathbf{X} = (\mathbf{x}, \mathbf{y}) \in \mathbb{R}^6` (`X : ScrewIdx → ℝ`), branching on `\mathbf{x} \neq \mathbf{0}` vs. `\mathbf{x} = \mathbf{0}`. | Formalizes both the printed translational column with `h\mathbf{y}` and the repaired screw-pitch projection `((\mathbf{x}^T\mathbf{y})/\|\mathbf{x}\|^2)\mathbf{x}` along `\mathbf{x}`, proves `se3ExpTrans x y = dexpSO3 x *ᵥ y`, and verifies the `\mathbf{x} = \mathbf{0}` pure-translation block matrix. | Canonical `Matrix.fromBlocks` on `HomogIdx := Fin 3 ⊕ Unit` and `ScrewIdx := Fin 3 ⊕ Fin 3`. | Guarded division by `\|\mathbf{x}\|^2` with `if x = 0 then y else ...`; documented repair and counterexample in `## Formalization Notes` §1. | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Eq. (7) (`main.tex:180–185`) | `Papers.«arxiv-2307.14164».skew3`, `Papers.«arxiv-2307.14164».alphaSO3`, `Papers.«arxiv-2307.14164».betaSO3`, `Papers.«arxiv-2307.14164».rodriguesExp`, `Papers.«arxiv-2307.14164».rodriguesExp_transpose_mul_self`, `Papers.«arxiv-2307.14164».rodriguesExp_mul_transpose_self`, `Papers.«arxiv-2307.14164».rodriguesExp_det`, `Papers.«arxiv-2307.14164».rodriguesExp_mem_specialOrthogonalGroup`, `Papers.«arxiv-2307.14164».rodriguesExpSO3` | Unconditional for all `\mathbf{x} \in \mathbb{R}^3` (`x : Fin 3 → ℝ`) in both source and Lean, using `\alpha = \mathrm{sinc}\|\mathbf{x}\|` and `\beta = \mathrm{sinc}^2(\|\mathbf{x}\|/2)`. | Both define `\mathbf{R} = \mathbf{I} + \alpha\tilde{\mathbf{x}} + \tfrac{1}{2}\beta\tilde{\mathbf{x}}^2` and establish `SO(3)` membership (`\mathbf{R}^T\mathbf{R} = \mathbf{I} = \mathbf{R}\mathbf{R}^T` and `\det \mathbf{R} = 1`, landing in `Matrix.specialOrthogonalGroup (Fin 3) ℝ`). | Canonical `Matrix.specialOrthogonalGroup (Fin 3) ℝ` (`Mathlib.LinearAlgebra.UnitaryGroup`), `Real.sinc`, `crossProduct`, and `Matrix (Fin 3) (Fin 3) ℝ`. | Verified `Real.sinc 0 = 1` so `\alpha(0) = \beta(0) = 1` without division-by-zero junk at `\mathbf{x} = 0`, and checked `rodriguesExp_det` and `skew3_mulVec_eq_crossProduct`. | `FAITHFUL` |
| Eq. (8) (`main.tex:188–194`) | `Papers.«arxiv-2307.14164».dexpSE3`, `Papers.«arxiv-2307.14164».dexpSE3_mul_dexpInvSE3`, `Papers.«arxiv-2307.14164».dexpInvSE3_mul_dexpSE3`, `Papers.«arxiv-2307.14164».localReconstructionTwist`, `Papers.«arxiv-2307.14164».localReconstructionCoordDeriv`, `Papers.«arxiv-2307.14164».localReconstruction_eq_iff` | Source relates `\mathbf{V} = \mathbf{dexp}_{-\mathbf{X}}\dot{\mathbf{X}}` and `\dot{\mathbf{X}} = \mathbf{dexp}_{-\mathbf{X}}^{-1}\mathbf{V}` whenever `\mathbf{dexp}_{-\mathbf{X}}` is invertible (`\|\mathbf{x}\| \notin 2\pi\mathbb{Z}_{>0}`); Lean uses the concrete closed-form block matrix `dexpSE3 (-X)` and requires only `(hβ : betaSO3 (rotPart X) ≠ 0)`. | Both establish the equivalence `\mathbf{V} = \mathbf{dexp}_{-\mathbf{X}}\dot{\mathbf{X}} \leftrightarrow \dot{\mathbf{X}} = \mathbf{dexp}_{-\mathbf{X}}^{-1}\mathbf{V}` via the proved mutual inverse identities `dexpSE3_mul_dexpInvSE3` and `dexpInvSE3_mul_dexpSE3`. | Canonical `Matrix ScrewIdx ScrewIdx ℝ` and `Matrix.mulVec` (`*ᵥ`). | Checked sign `-\mathbf{X}` in both forward and inverse reconstruction definitions, zero free matrix parameters, and non-vacuity at `\mathbf{X} = 0` where `\mathbf{dexp}_0 = \mathbf{dexp}_0^{-1} = \mathbf{I}`. | `FAITHFUL` |
| Eqs. (9)–(11) & removable singularity (`main.tex:195–245`) | `Papers.«arxiv-2307.14164».dexpInvSO3`, `Papers.«arxiv-2307.14164».dexpSO3_mul_dexpInvSO3`, `Papers.«arxiv-2307.14164».dexpInvSO3_mul_dexpSO3`, `Papers.«arxiv-2307.14164».dDexpInvSO3`, `Papers.«arxiv-2307.14164».dexpInvSE3`, `Papers.«arxiv-2307.14164».adSE3`, `Papers.«arxiv-2307.14164».dexpInvSE3Quartic`, `Papers.«arxiv-2307.14164».dexpInvSE3Quartic_eq_dexpInvSE3`, `Papers.«arxiv-2307.14164».dexpInvSE3_rotPart_zero`, `Papers.«arxiv-2307.14164».dexpInvSE3Quartic_rotPart_zero`, `Papers.«arxiv-2307.14164».tendsto_dexpInvSE3_rotPart_zero`, `Papers.«arxiv-2307.14164».tendsto_dexpInvSE3Quartic_rotPart_zero` | `dexpSO3_mul_dexpInvSO3` and `dexpInvSO3_mul_dexpSO3` require `betaSO3 x ≠ 0` (`\|\mathbf{x}\| \notin 2\pi\mathbb{Z}_{>0}`); `dexpInvSE3Quartic_eq_dexpInvSE3` and removable-singularity `Filter.Tendsto` limits hold unconditionally for all `\mathbf{X} = (\mathbf{x}, \mathbf{y}) \in \mathbb{R}^6`. | Proves `dexpSO3 x` and `dexpInvSO3 x` are mutual inverses, proves that the Bottasso–Bullo–Murray quartic polynomial in `\mathbf{ad}_{\mathbf{X}}` (Eq. (11)) equals the `2 × 2` block matrix `\mathbf{dexp}_{\mathbf{X}}^{-1}` (Eq. (9)) for all `\mathbf{X} \in \mathbb{R}^6`, and proves entrywise `Filter.Tendsto` convergence as `\mathbf{x} \to \mathbf{0}` to `\mathbf{I} - \tfrac{1}{2}\mathbf{ad}_{(0,\mathbf{y})}`. | Canonical `Matrix.fromBlocks`, `Filter.Tendsto`, `nhds`, `skew3`, `alphaSO3`, `betaSO3`, `gammaSO3` on `ScrewIdx`. | Explicitly guarded `\mathbf{x} = \mathbf{0}` removable singularities with `if` branches (eliminating `0/0` totalization artifacts) and proved `Filter.Tendsto` continuity across `\mathbf{x} = \mathbf{0}`. | `FAITHFUL` |
| Eqs. (12)–(13) (`main.tex:248–322`) | `Papers.«arxiv-2307.14164».dDdexpInvSE3Paper`, `Papers.«arxiv-2307.14164».dDdexpInvSE3`, `Papers.«arxiv-2307.14164».dDexpInvSE3Paper`, `Papers.«arxiv-2307.14164».dDexpInvSE3`, `Papers.«arxiv-2307.14164».dDexpInvSE3_add_right`, `Papers.«arxiv-2307.14164».dDexpInvSE3_smul_right`, `Papers.«arxiv-2307.14164».dDexpInvSE3_zero_left`, `Papers.«arxiv-2307.14164».dDexpInvSE3_rotPart_zero`, `Papers.«arxiv-2307.14164».hasDerivAt_dexpInvSO3_line`, `Papers.«arxiv-2307.14164».hasDerivAt_dDexpInvSO3_line`, `Papers.«arxiv-2307.14164».hasDerivAt_dexpInvSE3_line`, `Papers.«arxiv-2307.14164».dDdexpInvSE3Paper_not_homogeneous_counterexample` | Linearity holds unconditionally for all `\mathbf{X}, \mathbf{U} \in \mathbb{R}^6`; analytic `HasDerivAt` directional derivative theorems assume `rotPart X ≠ 0` and `betaSO3 (rotPart X) ≠ 0` (exact domain of smoothness of the trigonometric rational coefficients). | Formalizes both the printed formula and the repaired linear directional derivative `(\mathrm{D}_{\mathbf{X}}\mathbf{dexp}^{-1})(\mathbf{U})`, proves additivity, scalar homogeneity, pure-translation limit formulas at `\mathbf{X} = 0` and `\mathbf{x} = 0`, and proves that `dDexpInvSO3`, `dDdexpInvSE3`, and `dDexpInvSE3` are the exact `HasDerivAt` directional derivatives of `dexpInvSO3`, `dDexpInvSO3`, and `dexpInvSE3`. | Canonical `HasDerivAt` (`Mathlib.Analysis.Calculus.Deriv.Basic`), `Matrix ScrewIdx ScrewIdx ℝ`, and `Matrix (Fin 3) (Fin 3) ℝ`. | Documented parenthesization repair on lines 290 and 304 and proved non-homogeneity counterexample in `## Formalization Notes` §2; verified exact `\mathbf{x} = 0` limit including the `(1/12)(\tilde{\mathbf{y}}\tilde{\mathbf{u}} + \tilde{\mathbf{u}}\tilde{\mathbf{y}})` block. | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Eqs. (14)–(16) (`main.tex:331–353`) | `Papers.«arxiv-2307.14164».massInertiaMatrix`, `Papers.«arxiv-2307.14164».posDef_massInertiaMatrix`, `Papers.«arxiv-2307.14164».coriolisWrench`, `Papers.«arxiv-2307.14164».dotProduct_coriolisWrench_self`, `Papers.«arxiv-2307.14164».rigidBodyEOM`, `Papers.«arxiv-2307.14164».forwardDynamics`, `Papers.«arxiv-2307.14164».rigidBodyEOM_eq_iff_forwardDynamics_of_posDef` | Source assumes `\mathbf{I}_b \in \mathcal{P}(3)` and `m \in \mathbb{R}^+` (so `\mathbf{M} \in \mathcal{P}(6)`); Lean takes `(hI : I_b.PosDef)` and `(hm : 0 < m)` for `posDef_massInertiaMatrix` and `(hM : M.PosDef)` (or `IsUnit M.det`) for inverse/forward dynamics equivalence. | Proves `\mathbf{M} = \mathrm{diag}(\mathbf{I}_b, m\mathbf{I}_3) \succ 0`, gyroscopic power-orthogonality `\mathbf{V}^T \mathbf{ad}_{\mathbf{V}}^T \mathbf{M}\mathbf{V} = 0`, and equivalence `\mathbf{W} = \mathbf{M}\dot{\mathbf{V}} + \mathbf{ad}_{\mathbf{V}}^T\mathbf{M}\mathbf{V} \leftrightarrow \dot{\mathbf{V}} = \mathbf{M}^{-1}(\mathbf{W} - \mathbf{ad}_{\mathbf{V}}^T\mathbf{M}\mathbf{V})`. | Canonical `Matrix.PosDef` and `Matrix.IsSymm` from `Mathlib.LinearAlgebra.Matrix.PosDef`. | Verified `M⁻¹` is guarded by `hM : M.PosDef` (`IsUnit M.det`) and instantiated on `massInertiaMatrix 1 1`. | `FAITHFUL` |
| Eq. (17) (`main.tex:355–374`) | `Papers.«arxiv-2307.14164».StateIdx`, `Papers.«arxiv-2307.14164».stateScrew`, `Papers.«arxiv-2307.14164».stateTwist`, `Papers.«arxiv-2307.14164».stateVec`, `Papers.«arxiv-2307.14164».stateDynamics`, `Papers.«arxiv-2307.14164».stateDynamics_eq_iff` | Unconditional for state `\mathbf{x} = (\mathbf{S}, \mathbf{V})^T \in \mathbb{R}^{12}`, state derivative `\dot{\mathbf{x}} \in \mathbb{R}^{12}`, mass-inertia matrix `\mathbf{M}`, and wrench `\mathbf{W} \in \mathbb{R}^6`. | Proves `\dot{\mathbf{x}} = \mathbf{f}(\mathbf{x}, \mathbf{W})` holds if and only if `\dot{\mathbf{S}} = \mathbf{dexp}_{-\mathbf{S}}^{-1}\mathbf{V}` and `\dot{\mathbf{V}} = \mathbf{M}^{-1}(\mathbf{W} - \mathbf{ad}_{\mathbf{V}}^T\mathbf{M}\mathbf{V})`. | Canonical 12D state carrier `StateIdx := ScrewIdx ⊕ ScrewIdx`. | Verified projections `stateScrew` and `stateTwist` form a complete `@[simp]` splitting API with `stateVec`. | `FAITHFUL` |
| Eqs. (18)–(20) & tensor-free columns (`main.tex:376–421`) | `Papers.«arxiv-2307.14164».screwBasis`, `Papers.«arxiv-2307.14164».dexpInvLinearizationBlockPaper`, `Papers.«arxiv-2307.14164».dexpInvLinearizationBlock`, `Papers.«arxiv-2307.14164».dexpInvLinearizationBlockPaper_mulVec`, `Papers.«arxiv-2307.14164».hasDerivAt_localReconstructionCoordDeriv_line`, `Papers.«arxiv-2307.14164».coriolisJacobian`, `Papers.«arxiv-2307.14164».coriolisJacobian_mulVec`, `Papers.«arxiv-2307.14164».hasDerivAt_coriolisWrench_line`, `Papers.«arxiv-2307.14164».hasDerivAt_forwardDynamics_twist_line`, `Papers.«arxiv-2307.14164».stateJacobianMatrixPaper`, `Papers.«arxiv-2307.14164».stateJacobianMatrix`, `Papers.«arxiv-2307.14164».hasDerivAt_stateDynamics_state_line`, `Papers.«arxiv-2307.14164».stateInputMatrix`, `Papers.«arxiv-2307.14164».hasDerivAt_stateDynamics_wrench_line`, `Papers.«arxiv-2307.14164».dexpInvLinearizationBlockPaper_sign_counterexample`, `Papers.«arxiv-2307.14164».stateJacobianMatrixPaper_bottomRight_sign_counterexample` | Algebraic tensor-elimination and Coriolis/wrench `HasDerivAt` identities hold unconditionally; `hasDerivAt_localReconstructionCoordDeriv_line` and `hasDerivAt_stateDynamics_state_line` assume `rotPart S ≠ 0` and `betaSO3 (rotPart S) ≠ 0`. | Proves that multiplying the column-assembled matrices by `\delta\mathbf{S}` and `\delta\mathbf{V}` reproduces the directional derivatives without 3rd-order tensors, proves exact `HasDerivAt` directional derivatives of the kinematic reconstruction map, Coriolis wrench, forward dynamics, full state map `\mathbf{f}(\mathbf{x}, \mathbf{W})`, and wrench input, and formalizes both printed and sign-consistent `\mathbf{A}` and `\mathbf{B}`. | Canonical `HasDerivAt` (`Mathlib.Analysis.Calculus.Deriv.Basic`), `Pi.single`, and block matrices on `StateIdx` and `ScrewIdx`. | Documented both the top-left chain-rule minus sign and the bottom-right `-M⁻¹` sign repair for Eq. (19) with compiling counterexamples in `## Formalization Notes` §3. | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Tracking error & Taylor linearization (`main.tex:425–446`) | `Papers.«arxiv-2307.14164».stateTrackingError`, `Papers.«arxiv-2307.14164».wrenchTrackingError`, `Papers.«arxiv-2307.14164».exactErrorDynamics`, `Papers.«arxiv-2307.14164».hasDerivAt_stateTrackingError`, `Papers.«arxiv-2307.14164».taylorErrorApproximation`, `Papers.«arxiv-2307.14164».taylorErrorApproximation_eq_linearizedStateDynamics`, `Papers.«arxiv-2307.14164».exactErrorDynamics_eq_linearized_of_state_eq` | `hasDerivAt_stateTrackingError` assumes `x` and `x₀` have derivatives `stateDynamics M (x t) (W t)` and `stateDynamics M (x₀ t) (W₀ t)` at `t`; algebraic Taylor cancellation is unconditional. | Proves `\dot{\bar{\mathbf{x}}}(t) = \mathbf{f}(\mathbf{x}(t), \mathbf{W}(t)) - \mathbf{f}(\mathbf{x}_0(t), \mathbf{W}_0(t))` and cancels `\pm\mathbf{f}(\mathbf{x}_0(t), \mathbf{W}_0(t))` in the first-order Taylor expansion to obtain `\mathbf{A}(t)\bar{\mathbf{x}}(t) + \mathbf{B}(t)\bar{\mathbf{W}}(t)`. | Canonical `HasDerivAt` on `ℝ → StateIdx → ℝ`. | Verified exact agreement at `x t = x₀ t` (`exactErrorDynamics_eq_linearized_of_state_eq`). | `FAITHFUL` |
| Quadratic finite-horizon tracking cost `J` (`main.tex:448–451`) | `Papers.«arxiv-2307.14164».trackingStageCost`, `Papers.«arxiv-2307.14164».trackingStageCost_nonneg`, `Papers.«arxiv-2307.14164».finiteHorizonTrackingCostPaper`, `Papers.«arxiv-2307.14164».finiteHorizonTrackingCost`, `Papers.«arxiv-2307.14164».finiteHorizonTrackingCostPaper_at_tf` | Source assumes `\mathbf{Q} \succeq 0`, `\mathbf{Q}_f \succeq 0`, `\mathbf{R} \succ 0`; Lean proves `trackingStageCost_nonneg` under `Q.PosSemidef` and `R.PosDef` and defines the finite-horizon cost on `[0, t_f]`. | Formalizes both the printed cost `finiteHorizonTrackingCostPaper` (terminal term `\bar{\mathbf{x}}^T(t)\mathbf{Q}_f\bar{\mathbf{x}}(t)` at free `t`) and the repaired cost `finiteHorizonTrackingCost` (terminal term `\bar{\mathbf{x}}^T(t_f)\mathbf{Q}_f\bar{\mathbf{x}}(t_f)` at `t_f`), and proves agreement at `t = t_f`. | Canonical `intervalIntegral` (`Mathlib`), `Matrix.PosSemidef`, and `Matrix.PosDef`. | Documented terminal-time repair (`xBar tf` vs. printed `xBar t`) in `## Formalization Notes` §4. | `SOURCE_ERRATA_REPAIRED (documented in `## Formalization Notes`)` |
| DRE Eqs. (21)–(24) & square-root factorization (`main.tex:452–473`) | `Papers.«arxiv-2307.14164».dreRightHandSide`, `Papers.«arxiv-2307.14164».dreRightHandSide_eq_careResidual`, `Papers.«arxiv-2307.14164».IsDiffRiccatiSolution`, `Papers.«arxiv-2307.14164».tvlqrGain`, `Papers.«arxiv-2307.14164».optimalErrorWrench`, `Papers.«arxiv-2307.14164».optimalTrackingWrench`, `Papers.«arxiv-2307.14164».optimalTrackingWrenchPaper`, `Papers.«arxiv-2307.14164».optimalCostToGo`, `Papers.«arxiv-2307.14164».hasDerivAt_optimalCostToGo`, `Papers.«arxiv-2307.14164».finiteHorizonTrackingCost_eq_optimalCostToGo_add_integral`, `Papers.«arxiv-2307.14164».optimalCostToGo_le_finiteHorizonTrackingCost`, `Papers.«arxiv-2307.14164».finiteHorizonTrackingCost_optimalErrorWrench`, `Papers.«arxiv-2307.14164».sqrtFactorization`, `Papers.«arxiv-2307.14164».isSymm_sqrtFactorization`, `Papers.«arxiv-2307.14164».posSemidef_sqrtFactorization`, `Papers.«arxiv-2307.14164».optimalTrackingWrenchPaper_ne_optimalTrackingWrench_counterexample`, `Papers.«arxiv-2307.14164».tvlqr_se3_nonvacuity_witness` | Source assumes `\mathbf{Q} \succeq 0`, `\mathbf{Q}_f \succeq 0`, `\mathbf{R} \succ 0`, `\mathbf{S}(t)` solving the DRE (21) with `\mathbf{S}(t_f) = \mathbf{Q}_f` (22), and `\dot{\bar{\mathbf{x}}}(t) = \mathbf{A}(t)\bar{\mathbf{x}}(t) + \mathbf{B}(t)\bar{\mathbf{W}}(t)`; Lean takes `IsDiffRiccatiSolution`, `hR : R.PosDef`, `htf : 0 ≤ tf`, `HasDerivAt` for `xBar`, and `IntervalIntegrable` on `[0, tf]`. | Bridges DRE (21) to `Matrix.careResidual` and `\mathbf{K}(t)` to `Matrix.careGain`, proves pointwise and integral completion of squares, proves global optimality `J^*(\bar{\mathbf{x}}(0)) \le J(\bar{\mathbf{x}}, \bar{\mathbf{W}})` with equality under `\bar{\mathbf{W}}^*(t) = -\mathbf{K}(t)\bar{\mathbf{x}}(t)`, repairs the `\dot{\mathbf{x}} - \dot{\mathbf{x}}_0` typo in Eq. (23), and proves symmetry and positive semi-definiteness of `\mathbf{S}(t) = \mathbf{P}^T(t)\mathbf{P}(t)`. | Canonical `Matrix.careResidual` and `Matrix.careGain` (`PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic`), `Matrix.PosDef`, `Matrix.PosSemidef`, and `intervalIntegral` (`Mathlib`). | Verified joint satisfiability of all hypotheses on the genuine `SE(3)` rigid-body linearization (`nominalStateJacobian M 0`, `nominalInputMatrix M`) with `PosDef` weights, decaying closed-loop trajectory, non-zero optimal wrench, and strictly positive cost-to-go in `tvlqr_se3_nonvacuity_witness`; documented Eq. (23) repair and counterexample in `## Formalization Notes` §5. | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
