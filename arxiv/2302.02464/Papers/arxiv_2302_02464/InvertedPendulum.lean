module

/- Source paper attribution (adapted work):
   Adapted from: Ashutosh Bijalwan and José J Muñoz,
   "On the numerical stability of discretised Optimal Control Problems",
   arXiv:2302.02464 (v1), https://arxiv.org/abs/2302.02464v1,
   DOI: 10.1007/978-3-031-50000-8_13. Copyright (c) 2023 Ashutosh Bijalwan
   and José J Muñoz, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2302_02464.VariationalStationarity
public import TauCeti.Analysis.SpringSystem.Basic

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Nonlinear Optimal Control of a Planar Elastic Inverted Pendulum

Lean 4 formalization (under standard Lean axioms) of Section 4 ("Nonlinear OCP: Inverted Elastic
Pendulum") of Ashutosh Bijalwan and José J Muñoz, *On the numerical stability of discretised
Optimal Control Problems* (`arXiv:2302.02464v1`).

Modeling the two-mass planar elastic inverted pendulum on `EuclideanSpace ℝ (Fin 2)` and coordinate
state spaces `Fin 4 → ℝ` and `Fin 8 → ℝ`, directly reusing `TauCeti.springPotential` and
`TauCeti.springForce` and instantiating the general continuous and `τ`-discretised indirect method
from `Papers.arxiv_2302_02464.IndirectMethod` and
`Papers.arxiv_2302_02464.VariationalStationarity`, this module develops:

1. **Planar two-mass geometry, Euclidean spring length, elastic potential, and exact gradient**:
   planar position projections (`Papers.arxiv_2302_02464.pendulumPos1`,
   `Papers.arxiv_2302_02464.pendulumPos2`), Euclidean spring length
   (`Papers.arxiv_2302_02464.pendulumLength`, `Papers.arxiv_2302_02464.pendulumLength_sq`,
   `Papers.arxiv_2302_02464.pendulumLength_pos_iff`), Hookean spring potential energy
   (`Papers.arxiv_2302_02464.pendulumPotential`, `Papers.arxiv_2302_02464.pendulumPotential_eq`,
   `Papers.arxiv_2302_02464.pendulumPotential_nonneg`), and Fréchet differentiability together
   with the exact four-coordinate gradient formula in terms of `TauCeti.springForce` away from
   collision (`Papers.arxiv_2302_02464.differentiableAt_pendulumPotential`,
   `Papers.arxiv_2302_02464.coordGrad_pendulumPotential`,
   `Papers.arxiv_2302_02464.differentiableAt_coordGrad_pendulumPotential`).
2. **Mass matrix, gravity vector, acceleration field, and second-order state system**: diagonal
   four-coordinate mass and inverse-mass matrices (`Papers.arxiv_2302_02464.pendulumMassMatrix`,
   `Papers.arxiv_2302_02464.pendulumInvMassMatrix`,
   `Papers.arxiv_2302_02464.pendulumMassMatrix_mul_inv`), gravity vector
   (`Papers.arxiv_2302_02464.pendulumGravityVec`), acceleration vector field
   (`Papers.arxiv_2302_02464.pendulumAccel`, `Papers.arxiv_2302_02464.pendulumAccel_eq_of_ne`),
   differentiability away from collision, and the second-order controlled state system
   (`Papers.arxiv_2302_02464.IsPendulumStateSystem`).
3. **Quadratic objective functional, eight-dimensional first-order embedding, HBVP, midpoint
   discretisation, Hamiltonian conservation, and upright equilibrium**: input and output weight
   matrices (`Papers.arxiv_2302_02464.pendulumWeightQ`,
   `Papers.arxiv_2302_02464.pendulumWeightR`), target position
   (`Papers.arxiv_2302_02464.pendulumTargetPos`), quadratic objective and its scalar integral
   reduction (`Papers.arxiv_2302_02464.pendulumObjective`,
   `Papers.arxiv_2302_02464.pendulumObjective_eq_scalar`,
   `Papers.arxiv_2302_02464.pendulumObjective_self_eq_scalar`), first-order `Fin 8 → ℝ` state
   packaging (`Papers.arxiv_2302_02464.pendulumPackState`,
   `Papers.arxiv_2302_02464.pendulumStateDrift`,
   `Papers.arxiv_2302_02464.isStateIVP_pendulum_iff`,
   `Papers.arxiv_2302_02464.exists_isPendulumStateSystem_and_isStateIVP_equilibrium`,
   `Papers.arxiv_2302_02464.quadraticObjective_pendulumState_eq`), continuous and midpoint
   (`τ = 1 / 2`) discrete HBVP characterisations, autonomous control Hamiltonian conservation along
   smooth non-colliding trajectories (via
   `Papers.arxiv_2302_02464.controlHamiltonian_eq_const_of_isContinuousHBVP` in
   `Papers.arxiv_2302_02464.VariationalStationarity`), rail-constrained velocity-controlled
   upright equilibrium consistency when `l_o = y_t + m₂ * a / k`, and exact linearized control and
   state Jacobians at the upright equilibrium
   (`Papers.arxiv_2302_02464.coordJacobian_pendulumRailStateDrift_control`,
   `Papers.arxiv_2302_02464.coordJacobian_pendulumRailStateDrift_state_upright`).
4. **Benchmark initial configuration and smoothness verification**: the benchmark initial state
   `m₁` at `(0, 0)` and `m₂` at `(3 / 10, 1)` (`Papers.arxiv_2302_02464.pendulumInitPos`), exact
   Euclidean spring length `√109 / 10` (`Papers.arxiv_2302_02464.pendulumLength_initPos`),
   non-collision, and differentiability of the potential and drift vector fields at the initial
   configuration.

## Main declarations

* `Papers.arxiv_2302_02464.pendulumPos1`, `Papers.arxiv_2302_02464.pendulumPos2`,
  `Papers.arxiv_2302_02464.pendulumLength`, `Papers.arxiv_2302_02464.pendulumLength_sq`,
  `Papers.arxiv_2302_02464.pendulumLength_pos_iff`
* `Papers.arxiv_2302_02464.pendulumPotential`,
  `Papers.arxiv_2302_02464.pendulumPotential_eq`,
  `Papers.arxiv_2302_02464.pendulumPotential_nonneg`,
  `Papers.arxiv_2302_02464.differentiableAt_pendulumPotential`,
  `Papers.arxiv_2302_02464.coordGrad_pendulumPotential`,
  `Papers.arxiv_2302_02464.differentiableAt_coordGrad_pendulumPotential`
* `Papers.arxiv_2302_02464.pendulumMassMatrix`,
  `Papers.arxiv_2302_02464.isSymm_pendulumMassMatrix`,
  `Papers.arxiv_2302_02464.pendulumInvMassMatrix`,
  `Papers.arxiv_2302_02464.pendulumMassMatrix_mul_inv`,
  `Papers.arxiv_2302_02464.pendulumGravityVec`, `Papers.arxiv_2302_02464.pendulumAccel`,
  `Papers.arxiv_2302_02464.pendulumAccel_eq_of_ne`,
  `Papers.arxiv_2302_02464.IsPendulumStateSystem`
* `Papers.arxiv_2302_02464.pendulumWeightQ`, `Papers.arxiv_2302_02464.pendulumWeightR`,
  `Papers.arxiv_2302_02464.pendulumTargetPos`, `Papers.arxiv_2302_02464.pendulumObjective`,
  `Papers.arxiv_2302_02464.pendulumObjective_eq_scalar`,
  `Papers.arxiv_2302_02464.pendulumObjective_self_eq_scalar`
* `Papers.arxiv_2302_02464.pendulumPackState`,
  `Papers.arxiv_2302_02464.pendulumUnpackPos`, `Papers.arxiv_2302_02464.pendulumUnpackVel`,
  `Papers.arxiv_2302_02464.pendulumStateDrift`,
  `Papers.arxiv_2302_02464.pendulumStateWeightR`,
  `Papers.arxiv_2302_02464.pendulumStateTarget`,
  `Papers.arxiv_2302_02464.isStateIVP_pendulum_iff`,
  `Papers.arxiv_2302_02464.pendulumAccel_upright_eq_zero`,
  `Papers.arxiv_2302_02464.exists_isPendulumStateSystem_and_isStateIVP_equilibrium`,
  `Papers.arxiv_2302_02464.quadraticObjective_pendulumState_eq`
* `Papers.arxiv_2302_02464.isContinuousHBVP_pendulumStateDrift_iff_explicit`,
  `Papers.arxiv_2302_02464.isTauDiscreteHBVP_pendulumStateDrift_one_half_iff`,
  `Papers.arxiv_2302_02464.controlHamiltonian_pendulumStateDrift_eq_const`
* `Papers.arxiv_2302_02464.pendulumRailAccel`,
  `Papers.arxiv_2302_02464.pendulumRailStateDrift`,
  `Papers.arxiv_2302_02464.isContinuousHBVP_pendulumRailStateDrift_iff_explicit`,
  `Papers.arxiv_2302_02464.isTauDiscreteHBVP_pendulumRailStateDrift_one_half_iff`,
  `Papers.arxiv_2302_02464.controlHamiltonian_pendulumRailStateDrift_eq_const`,
  `Papers.arxiv_2302_02464.isContinuousHBVP_and_isTauDiscreteHBVP_pendulumRail_upright`,
  `Papers.arxiv_2302_02464.coordJacobian_pendulumRailStateDrift_control`,
  `Papers.arxiv_2302_02464.coordJacobian_pendulumRailStateDrift_control_apply`,
  `Papers.arxiv_2302_02464.coordJacobian_pendulumRailStateDrift_state_upright`,
  `Papers.arxiv_2302_02464.coordJacobian_pendulumRailStateDrift_state_upright_entries`
* `Papers.arxiv_2302_02464.pendulumInitPos`,
  `Papers.arxiv_2302_02464.pendulumPos1_initPos_ne_pos2`,
  `Papers.arxiv_2302_02464.pendulumLength_initPos`,
  `Papers.arxiv_2302_02464.differentiableAt_pendulumPotential_initPos`,
  `Papers.arxiv_2302_02464.differentiableAt_pendulumAccel_initPos`

## Source correspondence

Anchored to `BijalwanMunoz_IUTAM.tex` (`arXiv:2302.02464v1`,
Section 4, lines 374–402):

* Planar geometry, spring length `l(x) = ‖x₂ - x₁‖₂`, potential `U(x) = (k / 2)(l(x) - l_o)²`,
  and initial positions `(0, 0)` and `(0.3, 1)` (lines 376, 385):
  `Papers.arxiv_2302_02464.pendulumPos1`, `Papers.arxiv_2302_02464.pendulumPos2`,
  `Papers.arxiv_2302_02464.pendulumLength`, `Papers.arxiv_2302_02464.pendulumPotential`,
  `Papers.arxiv_2302_02464.coordGrad_pendulumPotential`,
  `Papers.arxiv_2302_02464.pendulumInitPos`,
  `Papers.arxiv_2302_02464.pendulumLength_initPos`.
* Momentum balance and state initial-value system (`\label{e:25}`, lines 378–385):
  `Papers.arxiv_2302_02464.pendulumMassMatrix`,
  `Papers.arxiv_2302_02464.pendulumInvMassMatrix`,
  `Papers.arxiv_2302_02464.pendulumGravityVec`, `Papers.arxiv_2302_02464.pendulumAccel`,
  `Papers.arxiv_2302_02464.IsPendulumStateSystem`,
  `Papers.arxiv_2302_02464.pendulumStateDrift`,
  `Papers.arxiv_2302_02464.isStateIVP_pendulum_iff`,
  `Papers.arxiv_2302_02464.exists_isPendulumStateSystem_and_isStateIVP_equilibrium`,
  `Papers.arxiv_2302_02464.pendulumRailAccel`,
  `Papers.arxiv_2302_02464.pendulumRailStateDrift`.
* Quadratic objective functional (`\label{e:26}`, lines 387–392) and midpoint (`τ = 1 / 2`) HBVP
  discretisation (lines 393–394): `Papers.arxiv_2302_02464.pendulumWeightQ`,
  `Papers.arxiv_2302_02464.pendulumWeightR`, `Papers.arxiv_2302_02464.pendulumTargetPos`,
  `Papers.arxiv_2302_02464.pendulumObjective`,
  `Papers.arxiv_2302_02464.pendulumObjective_eq_scalar`,
  `Papers.arxiv_2302_02464.pendulumObjective_self_eq_scalar`,
  `Papers.arxiv_2302_02464.quadraticObjective_pendulumState_eq`,
  `Papers.arxiv_2302_02464.isContinuousHBVP_pendulumStateDrift_iff_explicit`,
  `Papers.arxiv_2302_02464.isTauDiscreteHBVP_pendulumStateDrift_one_half_iff`,
  `Papers.arxiv_2302_02464.controlHamiltonian_pendulumStateDrift_eq_const`,
  `Papers.arxiv_2302_02464.isContinuousHBVP_and_isTauDiscreteHBVP_pendulumRail_upright`,
  `Papers.arxiv_2302_02464.coordJacobian_pendulumRailStateDrift_control`,
  `Papers.arxiv_2302_02464.coordJacobian_pendulumRailStateDrift_state_upright`.

## Formalization notes

In `BijalwanMunoz_IUTAM.tex:376–391` (`arXiv:2302.02464v1`, Section 4), the
physical description constrains mass `m₁` to move along the horizontal `x`-axis under horizontal
control velocity `u = v₁` in a downward gravitational field of acceleration `a`, whereas the
compact vector display `\label{e:25}` writes `f(x, u) = -M⁻¹ (∇_x U + a)` with
`a = {0, a, 0, a}ᵀ` (entering as a force vector—coinciding with mass-weighted gravity `M a` on
the benchmark `m₁ = m₂ = 1` in line 393—and leaving the horizontal rail constraint and velocity
coupling on `m₁` implicit). Without a vertical rail reaction force on `m₁`, internal spring
forces cancel vertically so `m₁ * f₁ + m₂ * f₃ = -2 a` at every non-colliding configuration
(`Papers.arxiv_2302_02464.pendulumAccel_ne_zero_of_ne`), so no static equilibrium exists when
`a ≠ 0` (`Papers.arxiv_2302_02464.pendulumAccel_benchmark_upright_ne_zero`), whereas at zero
gravity (`a = 0`) and natural rest length `l_o = y_t > 0` the upright configuration is a static
equilibrium (`Papers.arxiv_2302_02464.exists_isPendulumStateSystem_and_isStateIVP_equilibrium`).
To cover both readings faithfully, this module formalizes both the literally printed display
`\label{e:25}` (`Papers.arxiv_2302_02464.pendulumAccel`,
`Papers.arxiv_2302_02464.pendulumStateDrift`) and the rail-constrained velocity-controlled
dynamics described in the Section 4 prose (`Papers.arxiv_2302_02464.pendulumRailAccel`,
`Papers.arxiv_2302_02464.pendulumRailStateDrift`), which supports the upright equilibrium at
`l_o = y_t + m₂ * a / k`
(`Papers.arxiv_2302_02464.isContinuousHBVP_and_isTauDiscreteHBVP_pendulumRail_upright`) with
linearized horizontal instability coupling `± a / y_t` and vertical spring restoring stiffness
`± k / m₂` (`Papers.arxiv_2302_02464.coordJacobian_pendulumRailStateDrift_state_upright`).
-/

public section

namespace Papers.arxiv_2302_02464

/-! ### 1. Planar Geometry, Euclidean Spring Length, Potential Energy, and Exact Gradient -/

section PlanarGeometry

/-- Planar position `(x 0, x 1)` of the first point mass `m₁` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pendulumPos1 (x : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0, x 1]

lemma pendulumPos1_def (x : Fin 4 → ℝ) : pendulumPos1 x = !₂[x 0, x 1] := by rfl

@[simp, grind =]
lemma pendulumPos1_apply_zero (x : Fin 4 → ℝ) : pendulumPos1 x 0 = x 0 := by rfl

@[simp, grind =]
lemma pendulumPos1_apply_one (x : Fin 4 → ℝ) : pendulumPos1 x 1 = x 1 := by rfl

/-- Planar position `(x 2, x 3)` of the second point mass `m₂` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pendulumPos2 (x : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 2, x 3]

lemma pendulumPos2_def (x : Fin 4 → ℝ) : pendulumPos2 x = !₂[x 2, x 3] := by rfl

@[simp, grind =]
lemma pendulumPos2_apply_zero (x : Fin 4 → ℝ) : pendulumPos2 x 0 = x 2 := by rfl

@[simp, grind =]
lemma pendulumPos2_apply_one (x : Fin 4 → ℝ) : pendulumPos2 x 1 = x 3 := by rfl

private noncomputable def pos1CLM : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin 2 ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (Fin.castAdd 2 j))

private lemma pos1CLM_apply (x : Fin 4 → ℝ) : pos1CLM x = pendulumPos1 x := by
  rw [pendulumPos1_def]
  ext j
  fin_cases j <;> rfl

private noncomputable def pos2CLM : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun j : Fin 2 ↦
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) (Fin.natAdd 2 j))

private lemma pos2CLM_apply (x : Fin 4 → ℝ) : pos2CLM x = pendulumPos2 x := by
  rw [pendulumPos2_def]
  ext j
  fin_cases j <;> rfl

private noncomputable def relPosCLM : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  pos2CLM - pos1CLM

private lemma relPosCLM_apply (x : Fin 4 → ℝ) :
    relPosCLM x = pendulumPos2 x - pendulumPos1 x := by
  rw [show relPosCLM x = pos2CLM x - pos1CLM x from rfl, pos2CLM_apply, pos1CLM_apply]

/-- Euclidean spring length `l(x) = ‖pendulumPos2 x - pendulumPos1 x‖` between the two masses. -/
noncomputable def pendulumLength (x : Fin 4 → ℝ) : ℝ :=
  ‖pendulumPos2 x - pendulumPos1 x‖

lemma pendulumLength_def (x : Fin 4 → ℝ) :
    pendulumLength x = ‖pendulumPos2 x - pendulumPos1 x‖ := by rfl

/-- The Euclidean spring length `Papers.arxiv_2302_02464.pendulumLength` is always
nonnegative. -/
theorem pendulumLength_nonneg (x : Fin 4 → ℝ) : 0 ≤ pendulumLength x :=
  norm_nonneg _

/-- Squared Euclidean spring length in planar coordinates:
`pendulumLength x ^ 2 = (x 2 - x 0) ^ 2 + (x 3 - x 1) ^ 2`. -/
theorem pendulumLength_sq (x : Fin 4 → ℝ) :
    pendulumLength x ^ 2 = (x 2 - x 0) ^ 2 + (x 3 - x 1) ^ 2 := by
  rw [pendulumLength_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

/-- Coordinate radical formula `pendulumLength x = √((x 2 - x 0) ^ 2 + (x 3 - x 1) ^ 2)`. -/
theorem pendulumLength_eq_sqrt (x : Fin 4 → ℝ) :
    pendulumLength x = √((x 2 - x 0) ^ 2 + (x 3 - x 1) ^ 2) := by
  rw [← Real.sqrt_sq (pendulumLength_nonneg x), pendulumLength_sq]

/-- The Euclidean spring length vanishes if and only if the two planar positions coincide. -/
@[simp, grind =]
theorem pendulumLength_eq_zero_iff {x : Fin 4 → ℝ} :
    pendulumLength x = 0 ↔ pendulumPos1 x = pendulumPos2 x := by
  rw [pendulumLength_def, norm_sub_eq_zero_iff, eq_comm]

/-- The Euclidean spring length is strictly positive if and only if the two planar positions are
distinct. -/
@[simp, grind =]
theorem pendulumLength_pos_iff {x : Fin 4 → ℝ} :
    0 < pendulumLength x ↔ pendulumPos1 x ≠ pendulumPos2 x := by
  rw [pendulumLength_def, norm_sub_pos_iff, ne_comm]

/-- Elastic spring potential energy `U(x) = (k / 2) * (l(x) - l_o) ^ 2` of the two-mass pendulum,
defined via `TauCeti.springPotential` on the relative vector `pendulumPos2 x - pendulumPos1 x`. -/
noncomputable def pendulumPotential (k l_o : ℝ) (x : Fin 4 → ℝ) : ℝ :=
  TauCeti.springPotential k l_o (pendulumPos2 x - pendulumPos1 x)

lemma pendulumPotential_def (k l_o : ℝ) (x : Fin 4 → ℝ) :
    pendulumPotential k l_o x =
      TauCeti.springPotential k l_o (pendulumPos2 x - pendulumPos1 x) := by rfl

/-- Explicit quadratic length-increment formula
`pendulumPotential k l_o x = (k / 2) * (pendulumLength x - l_o) ^ 2`. -/
theorem pendulumPotential_eq (k l_o : ℝ) (x : Fin 4 → ℝ) :
    pendulumPotential k l_o x = (k / 2) * (pendulumLength x - l_o) ^ 2 := by
  rw [pendulumPotential_def, TauCeti.springPotential_def, pendulumLength_def]

/-- For nonnegative spring stiffness `0 ≤ k`, `Papers.arxiv_2302_02464.pendulumPotential` is
nonnegative. -/
theorem pendulumPotential_nonneg {k : ℝ} (hk : 0 ≤ k) (l_o : ℝ) (x : Fin 4 → ℝ) :
    0 ≤ pendulumPotential k l_o x := by
  rw [pendulumPotential_def]
  exact TauCeti.springPotential_nonneg hk l_o (pendulumPos2 x - pendulumPos1 x)

/-- For nonzero stiffness `k ≠ 0`, `Papers.arxiv_2302_02464.pendulumPotential` vanishes if and
only if the Euclidean spring length equals the rest length `l_o`. -/
theorem pendulumPotential_eq_zero_iff {k : ℝ} (hk : k ≠ 0) (l_o : ℝ) (x : Fin 4 → ℝ) :
    pendulumPotential k l_o x = 0 ↔ pendulumLength x = l_o := by
  rw [pendulumPotential_def, TauCeti.springPotential_eq_zero_iff hk, pendulumLength_def]

private lemma hasFDerivAt_pendulumPotential_aux (k l_o : ℝ) {x : Fin 4 → ℝ}
    (hsep : pendulumPos1 x ≠ pendulumPos2 x) :
    HasFDerivAt (pendulumPotential k l_o)
      ((innerSL ℝ (TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x))).comp relPosCLM)
      x := by
  have hw : relPosCLM x ≠ 0 := by
    rw [relPosCLM_apply]
    exact sub_ne_zero.mpr hsep.symm
  have hs := (TauCeti.hasFDerivAt_springPotential k l_o hw).comp x relPosCLM.hasFDerivAt
  rw [relPosCLM_apply] at hs
  exact hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
    simp only [Function.comp_apply, relPosCLM_apply, pendulumPotential_def])

/-- Away from collision (`pendulumPos1 x ≠ pendulumPos2 x`),
`Papers.arxiv_2302_02464.pendulumPotential` is Fréchet differentiable at `x`. -/
theorem differentiableAt_pendulumPotential (k l_o : ℝ) {x : Fin 4 → ℝ}
    (hsep : pendulumPos1 x ≠ pendulumPos2 x) :
    DifferentiableAt ℝ (pendulumPotential k l_o) x :=
  (hasFDerivAt_pendulumPotential_aux k l_o hsep).differentiableAt

/-- Exact four-coordinate gradient of `Papers.arxiv_2302_02464.pendulumPotential` away from
collision: `-TauCeti.springForce` on coordinates `0, 1` (mass `m₁`) and `+TauCeti.springForce` on
coordinates `2, 3` (mass `m₂`). -/
theorem coordGrad_pendulumPotential (k l_o : ℝ) {x : Fin 4 → ℝ}
    (hsep : pendulumPos1 x ≠ pendulumPos2 x) :
    coordGrad (pendulumPotential k l_o) x =
      ![-TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 0,
        -TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 1,
        TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 0,
        TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 1] := by
  have hd := hasFDerivAt_pendulumPotential_aux k l_o hsep
  ext i
  rw [coordGrad_apply, hd.fderiv, ContinuousLinearMap.comp_apply, relPosCLM_apply,
    innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  fin_cases i <;> simp

private noncomputable def springGradPackCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi
    ![-EuclideanSpace.proj (𝕜 := ℝ) 0, -EuclideanSpace.proj (𝕜 := ℝ) 1,
      EuclideanSpace.proj (𝕜 := ℝ) 0, EuclideanSpace.proj (𝕜 := ℝ) 1]

private lemma springGradPackCLM_apply (F : EuclideanSpace ℝ (Fin 2)) :
    springGradPackCLM F = ![-F 0, -F 1, F 0, F 1] := by
  ext i
  fin_cases i <;> rfl

private lemma hasFDerivAt_coordGrad_pendulumPotential (k l_o : ℝ) {x : Fin 4 → ℝ}
    {L : (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hsep : pendulumPos1 x ≠ pendulumPos2 x)
    (hF : HasFDerivAt (fun y : Fin 4 → ℝ ↦ TauCeti.springForce k l_o (relPosCLM y)) L x) :
    HasFDerivAt (coordGrad (pendulumPotential k l_o)) (springGradPackCLM.comp L) x := by
  have hw : relPosCLM x ≠ 0 := by rw [relPosCLM_apply]; exact sub_ne_zero.mpr hsep.symm
  have hmem : {y : Fin 4 → ℝ | relPosCLM y ≠ 0} ∈ nhds x :=
    (isOpen_compl_singleton.preimage relPosCLM.continuous).mem_nhds hw
  refine (springGradPackCLM.hasFDerivAt.comp x hF).congr_of_eventuallyEq ?_
  filter_upwards [hmem] with y hy
  have hsep_y : pendulumPos1 y ≠ pendulumPos2 y := fun heq ↦
    hy (by rw [relPosCLM_apply, heq, sub_self])
  dsimp only [Function.comp_apply]
  rw [coordGrad_pendulumPotential k l_o hsep_y, springGradPackCLM_apply, relPosCLM_apply]

/-- Away from collision (`pendulumPos1 x ≠ pendulumPos2 x`), the coordinate gradient
`coordGrad (pendulumPotential k l_o)` is Fréchet differentiable at `x`. -/
theorem differentiableAt_coordGrad_pendulumPotential (k l_o : ℝ) {x : Fin 4 → ℝ}
    (hsep : pendulumPos1 x ≠ pendulumPos2 x) :
    DifferentiableAt ℝ (coordGrad (pendulumPotential k l_o)) x := by
  have hw : relPosCLM x ≠ 0 := by rw [relPosCLM_apply]; exact sub_ne_zero.mpr hsep.symm
  exact (hasFDerivAt_coordGrad_pendulumPotential k l_o hsep
    ((TauCeti.hasFDerivAt_springForce k l_o hw).comp x relPosCLM.hasFDerivAt)).differentiableAt

end PlanarGeometry

/-! ### 2. Mass Matrix, Gravity Vector, Acceleration Field, and Second-Order State System -/

section Dynamics

/-- Four-coordinate diagonal mass matrix `M = diag(m₁, m₁, m₂, m₂)`. -/
def pendulumMassMatrix (m₁ m₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![m₁, m₁, m₂, m₂]

lemma pendulumMassMatrix_def (m₁ m₂ : ℝ) :
    pendulumMassMatrix m₁ m₂ = Matrix.diagonal ![m₁, m₁, m₂, m₂] := by rfl

/-- The diagonal mass matrix `Papers.arxiv_2302_02464.pendulumMassMatrix` is symmetric. -/
theorem isSymm_pendulumMassMatrix (m₁ m₂ : ℝ) : (pendulumMassMatrix m₁ m₂).IsSymm := by
  rw [pendulumMassMatrix_def]; exact Matrix.isSymm_diagonal _

/-- Four-coordinate diagonal inverse mass matrix `M⁻¹ = diag(m₁⁻¹, m₁⁻¹, m₂⁻¹, m₂⁻¹)`. -/
noncomputable def pendulumInvMassMatrix (m₁ m₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![m₁⁻¹, m₁⁻¹, m₂⁻¹, m₂⁻¹]

lemma pendulumInvMassMatrix_def (m₁ m₂ : ℝ) :
    pendulumInvMassMatrix m₁ m₂ = Matrix.diagonal ![m₁⁻¹, m₁⁻¹, m₂⁻¹, m₂⁻¹] := by rfl

/-- The diagonal inverse mass matrix `Papers.arxiv_2302_02464.pendulumInvMassMatrix` is
symmetric. -/
theorem isSymm_pendulumInvMassMatrix (m₁ m₂ : ℝ) : (pendulumInvMassMatrix m₁ m₂).IsSymm := by
  rw [pendulumInvMassMatrix_def]; exact Matrix.isSymm_diagonal _

/-- Right-inverse identity `M * M⁻¹ = 1` for nonzero point masses `m₁ ≠ 0` and `m₂ ≠ 0`. -/
theorem pendulumMassMatrix_mul_inv {m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    pendulumMassMatrix m₁ m₂ * pendulumInvMassMatrix m₁ m₂ = 1 := by
  rw [pendulumMassMatrix_def, pendulumInvMassMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext i
  fin_cases i <;> simp [hm₁, hm₂]

/-- Left-inverse identity `M⁻¹ * M = 1` for nonzero point masses `m₁ ≠ 0` and `m₂ ≠ 0`. -/
theorem pendulumInvMassMatrix_mul {m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) :
    pendulumInvMassMatrix m₁ m₂ * pendulumMassMatrix m₁ m₂ = 1 := by
  rw [pendulumMassMatrix_def, pendulumInvMassMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one using 2
  ext i
  fin_cases i <;> simp [hm₁, hm₂]

/-- Four-coordinate gravity vector `a = (0, a, 0, a)` along the vertical coordinate axes. -/
def pendulumGravityVec (a : ℝ) : Fin 4 → ℝ := ![0, a, 0, a]

lemma pendulumGravityVec_def (a : ℝ) : pendulumGravityVec a = ![0, a, 0, a] := by rfl

@[simp, grind =] lemma pendulumGravityVec_zero (a : ℝ) : pendulumGravityVec a 0 = 0 := by rfl
@[simp, grind =] lemma pendulumGravityVec_one (a : ℝ) : pendulumGravityVec a 1 = a := by rfl
@[simp, grind =] lemma pendulumGravityVec_two (a : ℝ) : pendulumGravityVec a 2 = 0 := by rfl
@[simp, grind =] lemma pendulumGravityVec_three (a : ℝ) : pendulumGravityVec a 3 = a := by rfl

/-- Printed four-coordinate acceleration field `f(x, u) = -M⁻¹ (∇_x U(x) + a)` of the two-mass
elastic inverted pendulum. -/
noncomputable def pendulumAccel (m₁ m₂ k l_o a : ℝ) (x : Fin 4 → ℝ) :
    (Fin 4 → ℝ) → (Fin 4 → ℝ) :=
  fun _ ↦ -(pendulumInvMassMatrix m₁ m₂).mulVec
    (coordGrad (pendulumPotential k l_o) x + pendulumGravityVec a)

lemma pendulumAccel_def (m₁ m₂ k l_o a : ℝ) (x u : Fin 4 → ℝ) :
    pendulumAccel m₁ m₂ k l_o a x u =
      -(pendulumInvMassMatrix m₁ m₂).mulVec
        (coordGrad (pendulumPotential k l_o) x + pendulumGravityVec a) := by rfl

/-- Explicit coordinate formula for `Papers.arxiv_2302_02464.pendulumAccel` away from collision
in terms of `TauCeti.springForce`. -/
theorem pendulumAccel_eq_of_ne (m₁ m₂ k l_o a : ℝ) {x : Fin 4 → ℝ} (u : Fin 4 → ℝ)
    (hsep : pendulumPos1 x ≠ pendulumPos2 x) :
    pendulumAccel m₁ m₂ k l_o a x u =
      ![m₁⁻¹ * TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 0,
        m₁⁻¹ * (TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 1 - a),
        -(m₂⁻¹ * TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 0),
        -(m₂⁻¹ * (TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 1 + a))] := by
  rw [pendulumAccel_def, coordGrad_pendulumPotential k l_o hsep, pendulumInvMassMatrix_def,
    pendulumGravityVec_def]
  ext i
  fin_cases i
  · simp [Matrix.mulVec_diagonal]
  · simp only [Matrix.mulVec_diagonal, Pi.neg_apply, Pi.add_apply]
    change -(m₁⁻¹ * (-TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 1 + a)) =
      m₁⁻¹ * (TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 1 - a)
    ring
  · simp [Matrix.mulVec_diagonal]
  · simp [Matrix.mulVec_diagonal]

/-- Away from collision (`pendulumPos1 x ≠ pendulumPos2 x`) and for nonzero masses `m₁ ≠ 0`,
`m₂ ≠ 0` and nonzero gravity `a ≠ 0`, the unconstrained acceleration
`Papers.arxiv_2302_02464.pendulumAccel` never vanishes because internal vertical spring forces
cancel (`m₁ * f₁ + m₂ * f₃ = -2 * a`). -/
theorem pendulumAccel_ne_zero_of_ne {m₁ m₂ : ℝ} (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (k l_o : ℝ)
    {a : ℝ} (ha : a ≠ 0) {x : Fin 4 → ℝ} (u : Fin 4 → ℝ)
    (hsep : pendulumPos1 x ≠ pendulumPos2 x) :
    pendulumAccel m₁ m₂ k l_o a x u ≠ 0 := by
  intro hzero
  have h1 := congr_fun hzero 1
  have h3 := congr_fun hzero 3
  rw [pendulumAccel_eq_of_ne m₁ m₂ k l_o a u hsep] at h1 h3
  change m₁⁻¹ * (TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 1 - a) = 0 at h1
  change -(m₂⁻¹ * (TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 1 + a)) = 0 at h3
  have hm1_eq : TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 1 - a = 0 := by
    calc TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 1 - a
        = m₁ * (m₁⁻¹ * (TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 1 - a)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hm₁, one_mul]
      _ = 0 := by rw [h1, mul_zero]
  have hm2_eq : TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 1 + a = 0 := by
    calc TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 1 + a
        = -(m₂ * -(m₂⁻¹ *
            (TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 1 + a))) := by
            rw [mul_neg, neg_neg, ← mul_assoc, mul_inv_cancel₀ hm₂, one_mul]
      _ = 0 := by rw [h3, mul_zero, neg_zero]
  exact ha (by linarith)

/-- Away from collision (`pendulumPos1 x ≠ pendulumPos2 x`), `y ↦ pendulumAccel m₁ m₂ k l_o a y u`
is Fréchet differentiable at `x`. -/
theorem differentiableAt_pendulumAccel_state (m₁ m₂ k l_o a : ℝ) {x : Fin 4 → ℝ} (u : Fin 4 → ℝ)
    (hsep : pendulumPos1 x ≠ pendulumPos2 x) :
    DifferentiableAt ℝ (fun y ↦ pendulumAccel m₁ m₂ k l_o a y u) x := by
  have hg := differentiableAt_coordGrad_pendulumPotential k l_o hsep
  refine differentiableAt_pi.mpr fun i ↦ ?_
  have hgi := differentiableAt_pi.mp hg i
  have hpi : (fun y : Fin 4 → ℝ ↦ pendulumAccel m₁ m₂ k l_o a y u i) =
      fun y ↦ -(![m₁⁻¹, m₁⁻¹, m₂⁻¹, m₂⁻¹] i *
        (coordGrad (pendulumPotential k l_o) y i + pendulumGravityVec a i)) := by
    ext y; simp [pendulumAccel_def, pendulumInvMassMatrix_def, Matrix.mulVec_diagonal]
  rw [hpi]
  exact ((hgi.add_const (pendulumGravityVec a i)).const_mul (![m₁⁻¹, m₁⁻¹, m₂⁻¹, m₂⁻¹] i)).neg

/-- `w ↦ pendulumAccel m₁ m₂ k l_o a x w` is constant in `w`, hence differentiable everywhere. -/
theorem differentiableAt_pendulumAccel_control (m₁ m₂ k l_o a : ℝ) (x u : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun w ↦ pendulumAccel m₁ m₂ k l_o a x w) u := by
  simp_rw [pendulumAccel_def]
  exact differentiableAt_const _

/-- Away from collision (`pendulumPos1 x ≠ pendulumPos2 x`),
`Papers.arxiv_2302_02464.pendulumAccel` is jointly Fréchet differentiable in `(x, u)`. -/
theorem differentiableAt_pendulumAccel_uncurry (m₁ m₂ k l_o a : ℝ) {x : Fin 4 → ℝ}
    (u : Fin 4 → ℝ) (hsep : pendulumPos1 x ≠ pendulumPos2 x) :
    DifferentiableAt ℝ (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) ↦ pendulumAccel m₁ m₂ k l_o a p.1 p.2)
      (x, u) := by
  have hst := differentiableAt_pendulumAccel_state m₁ m₂ k l_o a u hsep
  simp_rw [pendulumAccel_def] at hst ⊢
  refine DifferentiableAt.comp (x, u) (g := fun y ↦ -(pendulumInvMassMatrix m₁ m₂).mulVec
    (coordGrad (pendulumPotential k l_o) y + pendulumGravityVec a)) hst ?_
  exact (ContinuousLinearMap.fst ℝ (Fin 4 → ℝ) (Fin 4 → ℝ)).differentiableAt

/-- Second-order controlled state system of the planar elastic inverted pendulum on `[0, T]`:
`x 0 = x_o`, `v 0 = v_o`, and for every `t ∈ Set.Icc 0 T`,
`v'(t) = pendulumAccel m₁ m₂ k l_o a (x t) (u t)` and `x'(t) = v(t)`. -/
def IsPendulumStateSystem (m₁ m₂ k l_o a : ℝ) (x_o v_o : Fin 4 → ℝ) (T : ℝ)
    (x v u : ℝ → Fin 4 → ℝ) : Prop :=
  x 0 = x_o ∧
    v 0 = v_o ∧
    ∀ t ∈ Set.Icc 0 T,
      HasDerivAt v (pendulumAccel m₁ m₂ k l_o a (x t) (u t)) t ∧
        HasDerivAt x (v t) t

lemma isPendulumStateSystem_def (m₁ m₂ k l_o a : ℝ) (x_o v_o : Fin 4 → ℝ) (T : ℝ)
    (x v u : ℝ → Fin 4 → ℝ) :
    IsPendulumStateSystem m₁ m₂ k l_o a x_o v_o T x v u =
      (x 0 = x_o ∧
        v 0 = v_o ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivAt v (pendulumAccel m₁ m₂ k l_o a (x t) (u t)) t ∧
            HasDerivAt x (v t) t) := by rfl

@[simp, grind =]
lemma isPendulumStateSystem_iff {m₁ m₂ k l_o a : ℝ} {x_o v_o : Fin 4 → ℝ} {T : ℝ}
    {x v u : ℝ → Fin 4 → ℝ} :
    IsPendulumStateSystem m₁ m₂ k l_o a x_o v_o T x v u ↔
      x 0 = x_o ∧
        v 0 = v_o ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivAt v (pendulumAccel m₁ m₂ k l_o a (x t) (u t)) t ∧
            HasDerivAt x (v t) t := by rfl

end Dynamics

/-! ### 3. Objective Functional, First-Order `Fin 8 → ℝ` Embedding, HBVP, and Upright Equilibrium -/

section PendulumEmbedding

/-- Four-coordinate control weight matrix `Q = diag(1, 0, 0, 0)` penalising horizontal control
input on the first point mass. -/
def pendulumWeightQ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 0, 0, 0]

lemma pendulumWeightQ_def : pendulumWeightQ = Matrix.diagonal ![1, 0, 0, 0] := by rfl

/-- `Papers.arxiv_2302_02464.pendulumWeightQ` is symmetric. -/
theorem isSymm_pendulumWeightQ : pendulumWeightQ.IsSymm := by
  rw [pendulumWeightQ_def]; exact Matrix.isSymm_diagonal _

/-- Four-coordinate position tracking weight matrix `R = diag(0, 0, 0, 1)` penalising vertical
deviation of the second point mass from `y_t`. -/
def pendulumWeightR : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![0, 0, 0, 1]

lemma pendulumWeightR_def : pendulumWeightR = Matrix.diagonal ![0, 0, 0, 1] := by rfl

/-- `Papers.arxiv_2302_02464.pendulumWeightR` is symmetric. -/
theorem isSymm_pendulumWeightR : pendulumWeightR.IsSymm := by
  rw [pendulumWeightR_def]; exact Matrix.isSymm_diagonal _

/-- Four-coordinate upright target position vector `x_t = (0, 0, 0, y_t)`. -/
def pendulumTargetPos (y_t : ℝ) : Fin 4 → ℝ := ![0, 0, 0, y_t]

lemma pendulumTargetPos_def (y_t : ℝ) : pendulumTargetPos y_t = ![0, 0, 0, y_t] := by rfl

@[simp, grind =] lemma pendulumTargetPos_zero (y_t : ℝ) : pendulumTargetPos y_t 0 = 0 := by rfl
@[simp, grind =] lemma pendulumTargetPos_one (y_t : ℝ) : pendulumTargetPos y_t 1 = 0 := by rfl
@[simp, grind =] lemma pendulumTargetPos_two (y_t : ℝ) : pendulumTargetPos y_t 2 = 0 := by rfl
@[simp, grind =] lemma pendulumTargetPos_three (y_t : ℝ) : pendulumTargetPos y_t 3 = y_t := by rfl

/-- For `y_t ≠ 0`, the two masses are separated at
`Papers.arxiv_2302_02464.pendulumTargetPos y_t`. -/
theorem pendulumPos1_targetPos_ne_pos2 {y_t : ℝ} (hy : y_t ≠ 0) :
    pendulumPos1 (pendulumTargetPos y_t) ≠ pendulumPos2 (pendulumTargetPos y_t) := by
  intro heq
  have h1 := congr_fun (congr_arg WithLp.ofLp heq) 1
  simp only [pendulumPos1_def, pendulumPos2_def, WithLp.ofLp_toLp, Matrix.cons_val_one,
    Matrix.cons_val_zero, pendulumTargetPos_one, pendulumTargetPos_three] at h1
  exact hy h1.symm

/-- For `0 < y_t`, the Euclidean spring length at `Papers.arxiv_2302_02464.pendulumTargetPos y_t`
equals `y_t`. -/
theorem pendulumLength_targetPos {y_t : ℝ} (hy : 0 < y_t) :
    pendulumLength (pendulumTargetPos y_t) = y_t := by
  rw [pendulumLength_eq_sqrt, pendulumTargetPos_zero, pendulumTargetPos_one,
    pendulumTargetPos_two, pendulumTargetPos_three]
  have hsq : (0 - 0 : ℝ) ^ 2 + (y_t - 0) ^ 2 = y_t ^ 2 := by ring
  rw [hsq, Real.sqrt_sq hy.le]

/-- Quadratic trajectory-tracking and control-effort objective functional of the inverted elastic
pendulum over `[0, T]`, instantiating `Papers.arxiv_2302_02464.quadraticObjective`. -/
noncomputable def pendulumObjective (y_t α T : ℝ) (x u : ℝ → Fin 4 → ℝ) : ℝ :=
  quadraticObjective pendulumWeightR pendulumWeightQ (pendulumTargetPos y_t) α T x u

lemma pendulumObjective_def (y_t α T : ℝ) (x u : ℝ → Fin 4 → ℝ) :
    pendulumObjective y_t α T x u =
      quadraticObjective pendulumWeightR pendulumWeightQ (pendulumTargetPos y_t) α T x u := by rfl

/-- Scalar reduction of the quadratic running cost for `Papers.arxiv_2302_02464.pendulumWeightR`
and `Papers.arxiv_2302_02464.pendulumWeightQ`:
`(1 / 2) * (x 3 - y_t) ^ 2 + (α / 2) * (u 0) ^ 2`. -/
theorem pendulumRunningCost_eq_scalar (y_t α : ℝ) (x u : Fin 4 → ℝ) :
    quadraticRunningCost pendulumWeightR pendulumWeightQ (pendulumTargetPos y_t) α x u =
      (1 / 2 : ℝ) * (x 3 - y_t) ^ 2 + (α / 2) * (u 0) ^ 2 := by
  rw [quadraticRunningCost_apply, pendulumWeightR_def, pendulumWeightQ_def, pendulumTargetPos_def]
  have hx : dotProduct (x - ![0, 0, 0, y_t])
      ((Matrix.diagonal ![0, 0, 0, 1]).mulVec (x - ![0, 0, 0, y_t])) = (x 3 - y_t) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.sub_apply]
    rw [Fin.sum_univ_four]; simp; ring
  have hu : dotProduct u ((Matrix.diagonal ![1, 0, 0, 0]).mulVec u) = u 0 ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal]; rw [Fin.sum_univ_four]; simp; ring
  rw [hx, hu]

/-- Scalar integral formula for `Papers.arxiv_2302_02464.pendulumObjective`:
`pendulumObjective y_t α T x u =`
`∫ t in 0..T, ((1 / 2) * (x t 3 - y_t) ^ 2 + (α / 2) * (u t 0) ^ 2)`. -/
theorem pendulumObjective_eq_scalar (y_t α T : ℝ) (x u : ℝ → Fin 4 → ℝ) :
    pendulumObjective y_t α T x u =
      ∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) * (x t 3 - y_t) ^ 2 + (α / 2) * (u t 0) ^ 2) := by
  rw [pendulumObjective_def, quadraticObjective_apply]
  exact intervalIntegral.integral_congr fun t _ ↦ pendulumRunningCost_eq_scalar y_t α (x t) (u t)

/-- Scalar integral formula for `Papers.arxiv_2302_02464.pendulumObjective` under the
velocity-control substitution `u = v`:
`pendulumObjective y_t α T x v =`
`∫ t in 0..T, ((1 / 2) * (x t 3 - y_t) ^ 2 + (α / 2) * (v t 0) ^ 2)`. -/
theorem pendulumObjective_self_eq_scalar (y_t α T : ℝ) (x v : ℝ → Fin 4 → ℝ) :
    pendulumObjective y_t α T x v =
      ∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) * (x t 3 - y_t) ^ 2 + (α / 2) * (v t 0) ^ 2) :=
  pendulumObjective_eq_scalar y_t α T x v

/-- Packs four-coordinate position `x` and velocity `v` into the eight-dimensional first-order
state vector `Fin.append x v : Fin 8 → ℝ`. -/
def pendulumPackState (x v : Fin 4 → ℝ) : Fin 8 → ℝ :=
  Fin.append x v

lemma pendulumPackState_def (x v : Fin 4 → ℝ) : pendulumPackState x v = Fin.append x v := by rfl

/-- Extracts the four-coordinate position component `x : Fin 4 → ℝ` from `y : Fin 8 → ℝ`. -/
def pendulumUnpackPos (y : Fin 8 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ y (Fin.castAdd 4 i)

lemma pendulumUnpackPos_def (y : Fin 8 → ℝ) :
    pendulumUnpackPos y = fun i ↦ y (Fin.castAdd 4 i) := by rfl

/-- Extracts the four-coordinate velocity component `v : Fin 4 → ℝ` from `y : Fin 8 → ℝ`. -/
def pendulumUnpackVel (y : Fin 8 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ y (Fin.natAdd 4 i)

lemma pendulumUnpackVel_def (y : Fin 8 → ℝ) :
    pendulumUnpackVel y = fun i ↦ y (Fin.natAdd 4 i) := by rfl

@[simp, grind =]
lemma pendulumPackState_castAdd (x v : Fin 4 → ℝ) (i : Fin 4) :
    pendulumPackState x v (Fin.castAdd 4 i) = x i := by
  rw [pendulumPackState_def]
  exact Fin.append_left x v i

lemma pendulumPackState_natAdd (x v : Fin 4 → ℝ) (i : Fin 4) :
    pendulumPackState x v (Fin.natAdd 4 i) = v i := by
  rw [pendulumPackState_def]
  exact Fin.append_right x v i

@[simp, grind =]
lemma pendulumPackState_addNat (x v : Fin 4 → ℝ) (i : Fin 4) :
    pendulumPackState x v (i.addNat 4) = v i := by
  rw [pendulumPackState_def, ← Fin.natAdd_eq_addNat]
  exact Fin.append_right x v i

@[simp, grind =] lemma pendulumUnpackPos_packState (x v : Fin 4 → ℝ) :
    pendulumUnpackPos (pendulumPackState x v) = x := by ext i; simp [pendulumUnpackPos_def]

@[simp, grind =] lemma pendulumUnpackVel_packState (x v : Fin 4 → ℝ) :
    pendulumUnpackVel (pendulumPackState x v) = v := by ext i; simp [pendulumUnpackVel_def]

@[simp, grind =] lemma pendulumPackState_unpack (y : Fin 8 → ℝ) :
    pendulumPackState (pendulumUnpackPos y) (pendulumUnpackVel y) = y := by
  ext k; rw [pendulumPackState_def, pendulumUnpackPos_def,
    pendulumUnpackVel_def]; fin_cases k <;> rfl

/-- Injectivity of `Papers.arxiv_2302_02464.pendulumPackState` in the pair `(x, v)`. -/
@[simp, grind =]
theorem pendulumPackState_inj {x₁ v₁ x₂ v₂ : Fin 4 → ℝ} :
    pendulumPackState x₁ v₁ = pendulumPackState x₂ v₂ ↔ x₁ = x₂ ∧ v₁ = v₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congr_arg pendulumUnpackPos h,
      by simpa using congr_arg pendulumUnpackVel h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma hasDerivAt_pendulumPackState_iff {x v : ℝ → Fin 4 → ℝ} {x' v' : Fin 4 → ℝ}
    {t : ℝ} :
    HasDerivAt (fun s ↦ pendulumPackState (x s) (v s)) (pendulumPackState x' v') t ↔
      HasDerivAt x x' t ∧ HasDerivAt v v' t := by
  rw [hasDerivAt_pi, hasDerivAt_pi, hasDerivAt_pi]
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa using h (Fin.castAdd 4 i)
    · simpa using h (Fin.natAdd 4 i)
  · rintro ⟨hx, hv⟩ k
    fin_cases k <;> first | exact hx _ | exact hv _

/-- Eight-dimensional first-order drift `y' = (v, pendulumAccel m₁ m₂ k l_o a x u)` packaging the
printed second-order inverted pendulum state equations on `Fin 8 → ℝ`. -/
noncomputable def pendulumStateDrift (m₁ m₂ k l_o a : ℝ) (y : Fin 8 → ℝ) (u : Fin 4 → ℝ) :
    Fin 8 → ℝ :=
  pendulumPackState (pendulumUnpackVel y) (pendulumAccel m₁ m₂ k l_o a (pendulumUnpackPos y) u)

lemma pendulumStateDrift_def (m₁ m₂ k l_o a : ℝ) (y : Fin 8 → ℝ) (u : Fin 4 → ℝ) :
    pendulumStateDrift m₁ m₂ k l_o a y u =
      pendulumPackState (pendulumUnpackVel y)
        (pendulumAccel m₁ m₂ k l_o a (pendulumUnpackPos y) u) := by rfl

@[simp, grind =]
lemma pendulumStateDrift_packState (m₁ m₂ k l_o a : ℝ) (x v u : Fin 4 → ℝ) :
    pendulumStateDrift m₁ m₂ k l_o a (pendulumPackState x v) u =
      pendulumPackState v (pendulumAccel m₁ m₂ k l_o a x u) := by
  simp [pendulumStateDrift_def]

/-- Exact equivalence between the first-order initial-value problem
`Papers.arxiv_2302_02464.IsStateIVP` on `Fin 8 → ℝ` and the second-order inverted pendulum system
`Papers.arxiv_2302_02464.IsPendulumStateSystem`. -/
theorem isStateIVP_pendulum_iff (m₁ m₂ k l_o a : ℝ) (x_o v_o : Fin 4 → ℝ) (T : ℝ)
    (x v u : ℝ → Fin 4 → ℝ) :
    IsStateIVP (pendulumStateDrift m₁ m₂ k l_o a) (pendulumPackState x_o v_o) T
        (fun t ↦ pendulumPackState (x t) (v t)) u ↔
      IsPendulumStateSystem m₁ m₂ k l_o a x_o v_o T x v u := by
  rw [isStateIVP_iff, isPendulumStateSystem_iff, pendulumPackState_inj, and_assoc]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hv0, hd⟩ ↦ ⟨hv0, fun t ht ↦ ?_⟩,
    fun ⟨hv0, hd⟩ ↦ ⟨hv0, fun t ht ↦ ?_⟩⟩
  · have h := hd t ht
    rw [pendulumStateDrift_packState, hasDerivAt_pendulumPackState_iff] at h
    exact h.symm
  · rw [pendulumStateDrift_packState, hasDerivAt_pendulumPackState_iff]
    exact (hd t ht).symm

/-- Eight-dimensional state tracking weight matrix `diag(0, 0, 0, 1, 0, 0, 0, 0)`. -/
def pendulumStateWeightR : Matrix (Fin 8) (Fin 8) ℝ := Matrix.diagonal ![0, 0, 0, 1, 0, 0, 0, 0]

lemma pendulumStateWeightR_def :
    pendulumStateWeightR = Matrix.diagonal ![0, 0, 0, 1, 0, 0, 0, 0] := by rfl

/-- `Papers.arxiv_2302_02464.pendulumStateWeightR` is symmetric. -/
theorem isSymm_pendulumStateWeightR : pendulumStateWeightR.IsSymm := by
  rw [pendulumStateWeightR_def]; exact Matrix.isSymm_diagonal _

/-- Eight-dimensional upright target state `(x_t, 0) = (0, 0, 0, y_t, 0, 0, 0, 0)`. -/
def pendulumStateTarget (y_t : ℝ) : Fin 8 → ℝ := pendulumPackState (pendulumTargetPos y_t) 0

lemma pendulumStateTarget_def (y_t : ℝ) :
    pendulumStateTarget y_t = pendulumPackState (pendulumTargetPos y_t) 0 := by rfl

@[simp, grind =] lemma pendulumUnpackPos_stateTarget (y_t : ℝ) :
    pendulumUnpackPos (pendulumStateTarget y_t) = pendulumTargetPos y_t := by
  simp [pendulumStateTarget_def]

@[simp, grind =] lemma pendulumUnpackVel_stateTarget (y_t : ℝ) :
    pendulumUnpackVel (pendulumStateTarget y_t) = 0 := by simp [pendulumStateTarget_def]

/-- At zero gravity (`a = 0`) and natural rest length `l_o = y_t > 0`, the unconstrained pendulum
acceleration `Papers.arxiv_2302_02464.pendulumAccel` vanishes at the upright configuration
`pendulumTargetPos y_t`. -/
theorem pendulumAccel_upright_eq_zero (m₁ m₂ k : ℝ) {y_t : ℝ} (hy : 0 < y_t) (u : Fin 4 → ℝ) :
    pendulumAccel m₁ m₂ k y_t 0 (pendulumTargetPos y_t) u = 0 := by
  have hsep : pendulumPos1 (pendulumTargetPos y_t) ≠ pendulumPos2 (pendulumTargetPos y_t) :=
    pendulumPos1_targetPos_ne_pos2 hy.ne'
  have hnorm :
      ‖pendulumPos2 (pendulumTargetPos y_t) - pendulumPos1 (pendulumTargetPos y_t)‖ = y_t := by
    rw [← pendulumLength_def, pendulumLength_targetPos hy]
  have hforce : TauCeti.springForce k y_t
      (pendulumPos2 (pendulumTargetPos y_t) - pendulumPos1 (pendulumTargetPos y_t)) = 0 := by
    rw [TauCeti.springForce_def, hnorm, sub_self, mul_zero, zero_div, zero_smul]
  rw [pendulumAccel_eq_of_ne m₁ m₂ k y_t 0 u hsep, hforce]
  ext i
  fin_cases i <;> simp

/-- Non-vacuity and static-equilibrium witness for
`Papers.arxiv_2302_02464.IsPendulumStateSystem` and
`Papers.arxiv_2302_02464.IsStateIVP`: at zero gravity (`a = 0`) and natural rest length
`l_o = y_t > 0`, the constant upright trajectory `x ≡ pendulumTargetPos y_t`, `v ≡ 0`, `u ≡ 0`
solves both the second-order pendulum state system and the eight-dimensional first-order IVP on
`[0, T]`. -/
theorem exists_isPendulumStateSystem_and_isStateIVP_equilibrium
    (m₁ m₂ k : ℝ) {y_t : ℝ} (hy : 0 < y_t) (T : ℝ) :
    IsPendulumStateSystem m₁ m₂ k y_t 0 (pendulumTargetPos y_t) 0 T
        (fun _ ↦ pendulumTargetPos y_t) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsStateIVP (pendulumStateDrift m₁ m₂ k y_t 0) (pendulumStateTarget y_t) T
        (fun _ ↦ pendulumStateTarget y_t) (fun _ ↦ 0) := by
  have hsys : IsPendulumStateSystem m₁ m₂ k y_t 0 (pendulumTargetPos y_t) 0 T
      (fun _ ↦ pendulumTargetPos y_t) (fun _ ↦ 0) (fun _ ↦ 0) := by
    rw [isPendulumStateSystem_iff]
    refine ⟨rfl, rfl, fun t _ ↦ ?_⟩
    rw [pendulumAccel_upright_eq_zero m₁ m₂ k hy 0]
    exact ⟨hasDerivAt_const t (0 : Fin 4 → ℝ), hasDerivAt_const t (pendulumTargetPos y_t)⟩
  refine ⟨hsys, ?_⟩
  rw [pendulumStateTarget_def]
  exact (isStateIVP_pendulum_iff m₁ m₂ k y_t 0 (pendulumTargetPos y_t) 0 T
    (fun _ ↦ pendulumTargetPos y_t) (fun _ ↦ 0) (fun _ ↦ 0)).mpr hsys

/-- Equality of quadratic running costs between the `Fin 8 → ℝ` state packaging and the four-coord
position formulation. -/
theorem quadraticRunningCost_pendulumState_eq (y_t α : ℝ) (x v u : Fin 4 → ℝ) :
    quadraticRunningCost pendulumStateWeightR pendulumWeightQ (pendulumStateTarget y_t) α
        (pendulumPackState x v) u =
      quadraticRunningCost pendulumWeightR pendulumWeightQ (pendulumTargetPos y_t) α x u := by
  rw [pendulumRunningCost_eq_scalar, quadraticRunningCost_apply, pendulumStateWeightR_def,
    pendulumWeightQ_def, pendulumStateTarget_def]
  have hp3 : pendulumPackState x v 3 = x 3 := pendulumPackState_castAdd x v 3
  have ht3 : pendulumPackState (pendulumTargetPos y_t) 0 3 = y_t :=
    (pendulumPackState_castAdd (pendulumTargetPos y_t) 0 3).trans (pendulumTargetPos_three y_t)
  have h1 : dotProduct (pendulumPackState x v - pendulumPackState (pendulumTargetPos y_t) 0)
      ((Matrix.diagonal ![0, 0, 0, 1, 0, 0, 0, 0]).mulVec
        (pendulumPackState x v - pendulumPackState (pendulumTargetPos y_t) 0)) =
      (x 3 - y_t) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec_diagonal, Pi.sub_apply]
    rw [Fin.sum_univ_eight]
    simp [hp3, ht3]
    ring
  have h2 : dotProduct u ((Matrix.diagonal ![1, 0, 0, 0]).mulVec u) = u 0 ^ 2 := by
    simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_four]
    ring
  rw [h1, h2]

/-- Equality of quadratic objective functionals between the `Fin 8 → ℝ` state packaging and
`Papers.arxiv_2302_02464.pendulumObjective`. -/
theorem quadraticObjective_pendulumState_eq (y_t α T : ℝ) (x v u : ℝ → Fin 4 → ℝ) :
    quadraticObjective pendulumStateWeightR pendulumWeightQ (pendulumStateTarget y_t) α T
        (fun t ↦ pendulumPackState (x t) (v t)) u =
      pendulumObjective y_t α T x u := by
  rw [quadraticObjective_apply, pendulumObjective_def, quadraticObjective_apply]
  exact intervalIntegral.integral_congr fun t _ ↦
    quadraticRunningCost_pendulumState_eq y_t α (x t) (v t) (u t)

private lemma differentiable_pendulumUnpackPos : Differentiable ℝ pendulumUnpackPos := by
  rw [differentiable_pi]
  intro i
  exact (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin 8 ↦ ℝ) (Fin.castAdd 4 i)).differentiable

/-- Away from collision (`pendulumPos1 (pendulumUnpackPos y) ≠ pendulumPos2 (pendulumUnpackPos y)`),
`z ↦ pendulumStateDrift m₁ m₂ k l_o a z u` is Fréchet differentiable at `y`. -/
theorem differentiableAt_pendulumStateDrift_state (m₁ m₂ k l_o a : ℝ) {y : Fin 8 → ℝ}
    (u : Fin 4 → ℝ)
    (hsep : pendulumPos1 (pendulumUnpackPos y) ≠ pendulumPos2 (pendulumUnpackPos y)) :
    DifferentiableAt ℝ (fun z ↦ pendulumStateDrift m₁ m₂ k l_o a z u) y := by
  have ha := (differentiableAt_pendulumAccel_state m₁ m₂ k l_o a u hsep).comp y
    (differentiable_pendulumUnpackPos y)
  refine differentiableAt_pi.mpr fun idx ↦ ?_
  fin_cases idx <;>
    simp only [pendulumStateDrift_def, pendulumPackState_def, pendulumUnpackVel_def]
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 4).differentiableAt
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 5).differentiableAt
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 6).differentiableAt
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 7).differentiableAt
  · exact differentiableAt_pi.mp ha 0
  · exact differentiableAt_pi.mp ha 1
  · exact differentiableAt_pi.mp ha 2
  · exact differentiableAt_pi.mp ha 3

/-- `w ↦ pendulumStateDrift m₁ m₂ k l_o a y w` is constant in `w`, hence differentiable
everywhere. -/
theorem differentiableAt_pendulumStateDrift_control (m₁ m₂ k l_o a : ℝ) (y : Fin 8 → ℝ)
    (u : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun w ↦ pendulumStateDrift m₁ m₂ k l_o a y w) u := by
  simp_rw [pendulumStateDrift_def, pendulumAccel_def]
  exact differentiableAt_const _

/-- Away from collision, `Papers.arxiv_2302_02464.pendulumStateDrift` is jointly Fréchet
differentiable in `(y, u)`. -/
theorem differentiableAt_pendulumStateDrift_uncurry (m₁ m₂ k l_o a : ℝ) {y : Fin 8 → ℝ}
    (u : Fin 4 → ℝ)
    (hsep : pendulumPos1 (pendulumUnpackPos y) ≠ pendulumPos2 (pendulumUnpackPos y)) :
    DifferentiableAt ℝ
      (fun p : (Fin 8 → ℝ) × (Fin 4 → ℝ) ↦ pendulumStateDrift m₁ m₂ k l_o a p.1 p.2) (y, u) := by
  have hst := differentiableAt_pendulumStateDrift_state m₁ m₂ k l_o a u hsep
  simp_rw [pendulumStateDrift_def, pendulumAccel_def] at hst ⊢
  exact hst.comp (y, u) (ContinuousLinearMap.fst ℝ (Fin 8 → ℝ) (Fin 4 → ℝ)).differentiableAt

/-- Explicit matrix-Jacobian characterisation of `Papers.arxiv_2302_02464.IsContinuousHBVP` for
the `Fin 8 → ℝ` inverted pendulum drift `Papers.arxiv_2302_02464.pendulumStateDrift` along any
non-colliding state trajectory. -/
theorem isContinuousHBVP_pendulumStateDrift_iff_explicit (m₁ m₂ k l_o a y_t α : ℝ)
    (y_o : Fin 8 → ℝ) (T : ℝ) (y lam : ℝ → Fin 8 → ℝ) (u : ℝ → Fin 4 → ℝ)
    (hsep : ∀ t ∈ Set.Icc 0 T,
      pendulumPos1 (pendulumUnpackPos (y t)) ≠ pendulumPos2 (pendulumUnpackPos (y t))) :
    IsContinuousHBVP pendulumStateWeightR pendulumWeightQ (pendulumStateTarget y_t) α
        (pendulumStateDrift m₁ m₂ k l_o a) y_o T y u lam ↔
      y 0 = y_o ∧
        lam T = 0 ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivAt lam
              (-(pendulumStateWeightR.mulVec (y t - pendulumStateTarget y_t) +
                (coordJacobian (fun z ↦ pendulumStateDrift m₁ m₂ k l_o a z (u t))
                  (y t)).transpose.mulVec (lam t))) t ∧
            HasDerivAt y (pendulumStateDrift m₁ m₂ k l_o a (y t) (u t)) t ∧
            α • pendulumWeightQ.mulVec (u t) +
              (coordJacobian (fun w ↦ pendulumStateDrift m₁ m₂ k l_o a (y t) w)
                (u t)).transpose.mulVec (lam t) = 0 :=
  isContinuousHBVP_iff_explicit isSymm_pendulumStateWeightR isSymm_pendulumWeightQ
    (fun t ht ↦ differentiableAt_pendulumStateDrift_state m₁ m₂ k l_o a (u t) (hsep t ht))
    (fun t _ ↦ differentiableAt_pendulumStateDrift_control m₁ m₂ k l_o a (y t) (u t))

/-- Midpoint (`τ = 1 / 2`) discrete HBVP characterisation on `Fin 8 → ℝ` for
`Papers.arxiv_2302_02464.pendulumStateDrift`. -/
theorem isTauDiscreteHBVP_pendulumStateDrift_one_half_iff (m₁ m₂ k l_o a y_t α : ℝ)
    (y_o : Fin 8 → ℝ) (dt : ℝ) (N : ℕ) (y lam : Fin (N + 1) → Fin 8 → ℝ)
    (u : Fin (N + 1) → Fin 4 → ℝ) :
    IsTauDiscreteHBVP pendulumStateWeightR pendulumWeightQ (pendulumStateTarget y_t) α
        (pendulumStateDrift m₁ m₂ k l_o a) y_o dt (1 / 2 : ℝ) N y lam u ↔
      y 0 = y_o ∧
        lam (Fin.last N) = 0 ∧
        ∀ idx : Fin N,
          let y_mid := (1 / 2 : ℝ) • (y idx.castSucc + y idx.succ)
          let u_mid := (1 / 2 : ℝ) • (u idx.castSucc + u idx.succ)
          let lam_mid := (1 / 2 : ℝ) • (lam idx.castSucc + lam idx.succ)
          dt⁻¹ • (lam idx.castSucc - lam idx.succ) =
              pendulumStateWeightR.mulVec (y_mid - pendulumStateTarget y_t) +
                (coordJacobian (fun z ↦ pendulumStateDrift m₁ m₂ k l_o a z u_mid)
                  y_mid).transpose.mulVec lam_mid ∧
            dt⁻¹ • (y idx.succ - y idx.castSucc) =
              pendulumStateDrift m₁ m₂ k l_o a y_mid u_mid ∧
            (0 : Fin 4 → ℝ) =
              α • pendulumWeightQ.mulVec u_mid +
                (coordJacobian (fun w ↦ pendulumStateDrift m₁ m₂ k l_o a y_mid w)
                  u_mid).transpose.mulVec lam_mid :=
  isTauDiscreteHBVP_one_half_iff

/-- Conservation of the autonomous control Hamiltonian along any non-colliding trajectory solving
`Papers.arxiv_2302_02464.IsContinuousHBVP` for `Papers.arxiv_2302_02464.pendulumStateDrift`
with differentiable control `u` (via
`Papers.arxiv_2302_02464.controlHamiltonian_eq_const_of_isContinuousHBVP` from
`Papers.arxiv_2302_02464.VariationalStationarity`). -/
theorem controlHamiltonian_pendulumStateDrift_eq_const {m₁ m₂ k l_o a y_t α : ℝ}
    {y_o : Fin 8 → ℝ} {T : ℝ} {y lam : ℝ → Fin 8 → ℝ} {u u' : ℝ → Fin 4 → ℝ}
    (hHBVP : IsContinuousHBVP pendulumStateWeightR pendulumWeightQ (pendulumStateTarget y_t) α
      (pendulumStateDrift m₁ m₂ k l_o a) y_o T y u lam)
    (hsep : ∀ t ∈ Set.Icc 0 T,
      pendulumPos1 (pendulumUnpackPos (y t)) ≠ pendulumPos2 (pendulumUnpackPos (y t)))
    (hu : ∀ t ∈ Set.Icc 0 T, HasDerivAt u (u' t) t) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    controlHamiltonian pendulumStateWeightR pendulumWeightQ (pendulumStateTarget y_t) α
        (pendulumStateDrift m₁ m₂ k l_o a) (y t) (u t) (lam t) =
      controlHamiltonian pendulumStateWeightR pendulumWeightQ (pendulumStateTarget y_t) α
        (pendulumStateDrift m₁ m₂ k l_o a) (y 0) (u 0) (lam 0) :=
  controlHamiltonian_eq_const_of_isContinuousHBVP hHBVP
    (fun s hs ↦ differentiableAt_pendulumStateDrift_uncurry m₁ m₂ k l_o a (u s) (hsep s hs))
    hu ht

/-! #### Rail-Constrained Velocity-Controlled Inverted Pendulum and Upright Equilibrium -/

/-- Rail-constrained four-coordinate acceleration vector of the inverted elastic pendulum: mass
`m₁` is constrained along the `x`-axis under kinematic velocity control, while mass `m₂` moves in
the `x`–`y` plane under `Papers.arxiv_2302_02464.pendulumPotential` and downward gravitational
acceleration `a` (gravitational force `m₂ * a`). -/
noncomputable def pendulumRailAccel (m₂ k l_o a : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![0, 0,
    -(m₂⁻¹ * coordGrad (pendulumPotential k l_o) x 2),
    -(m₂⁻¹ * (coordGrad (pendulumPotential k l_o) x 3 + m₂ * a))]

lemma pendulumRailAccel_def (m₂ k l_o a : ℝ) (x : Fin 4 → ℝ) :
    pendulumRailAccel m₂ k l_o a x =
      ![0, 0,
        -(m₂⁻¹ * coordGrad (pendulumPotential k l_o) x 2),
        -(m₂⁻¹ * (coordGrad (pendulumPotential k l_o) x 3 + m₂ * a))] := by rfl

/-- Explicit coordinate formula for `Papers.arxiv_2302_02464.pendulumRailAccel` away from
collision in terms of `TauCeti.springForce`. -/
theorem pendulumRailAccel_eq_of_ne (m₂ k l_o a : ℝ) {x : Fin 4 → ℝ}
    (hsep : pendulumPos1 x ≠ pendulumPos2 x) :
    pendulumRailAccel m₂ k l_o a x =
      ![0, 0,
        -(m₂⁻¹ * TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 0),
        -(m₂⁻¹ * (TauCeti.springForce k l_o (pendulumPos2 x - pendulumPos1 x) 1 + m₂ * a))] := by
  rw [pendulumRailAccel_def, coordGrad_pendulumPotential k l_o hsep]
  ext i
  fin_cases i <;> simp

/-- Rail-constrained velocity-controlled eight-dimensional state drift of the inverted elastic
pendulum: mass `m₁` moves horizontally along the `x`-axis at control velocity `u 0`
(`x₀' = u 0`, `x₁' = 0`), while mass `m₂` evolves in the `x`–`y` plane via
`Papers.arxiv_2302_02464.pendulumRailAccel`. -/
noncomputable def pendulumRailStateDrift (m₂ k l_o a : ℝ) (y : Fin 8 → ℝ) (u : Fin 4 → ℝ) :
    Fin 8 → ℝ :=
  pendulumPackState
    ![u 0, 0, pendulumUnpackVel y 2, pendulumUnpackVel y 3]
    (pendulumRailAccel m₂ k l_o a (pendulumUnpackPos y))

lemma pendulumRailStateDrift_def (m₂ k l_o a : ℝ) (y : Fin 8 → ℝ) (u : Fin 4 → ℝ) :
    pendulumRailStateDrift m₂ k l_o a y u =
      pendulumPackState
        ![u 0, 0, pendulumUnpackVel y 2, pendulumUnpackVel y 3]
        (pendulumRailAccel m₂ k l_o a (pendulumUnpackPos y)) := by rfl

private noncomputable def railControlJacobianCLM : (Fin 4 → ℝ) →L[ℝ] (Fin 8 → ℝ) :=
  ContinuousLinearMap.pi
    ![ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0,
      0, 0, 0, 0, 0, 0, 0]

private lemma hasFDerivAt_pendulumRailStateDrift_control (m₂ k l_o a : ℝ) (y : Fin 8 → ℝ)
    (u : Fin 4 → ℝ) :
    HasFDerivAt (fun w ↦ pendulumRailStateDrift m₂ k l_o a y w) railControlJacobianCLM u := by
  refine hasFDerivAt_pi.mpr fun idx ↦ ?_
  fin_cases idx <;>
    simp only [pendulumRailStateDrift_def, pendulumPackState_def, pendulumRailAccel_def]
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).hasFDerivAt
  all_goals exact hasFDerivAt_const _ u

/-- Away from collision, `z ↦ pendulumRailStateDrift m₂ k l_o a z u` is Fréchet differentiable at
`y`. -/
theorem differentiableAt_pendulumRailStateDrift_state (m₂ k l_o a : ℝ) {y : Fin 8 → ℝ}
    (u : Fin 4 → ℝ)
    (hsep : pendulumPos1 (pendulumUnpackPos y) ≠ pendulumPos2 (pendulumUnpackPos y)) :
    DifferentiableAt ℝ (fun z ↦ pendulumRailStateDrift m₂ k l_o a z u) y := by
  have hg := (differentiableAt_coordGrad_pendulumPotential k l_o hsep).comp y
    (differentiable_pendulumUnpackPos y)
  refine differentiableAt_pi.mpr fun idx ↦ ?_
  fin_cases idx <;>
    simp only [pendulumRailStateDrift_def, pendulumPackState_def, pendulumRailAccel_def,
      pendulumUnpackVel_def]
  · exact differentiableAt_const (u 0)
  · exact differentiableAt_const 0
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 6).differentiableAt
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 7).differentiableAt
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0
  · exact ((differentiableAt_pi.mp hg 2).const_mul m₂⁻¹).neg
  · exact (((differentiableAt_pi.mp hg 3).add_const (m₂ * a)).const_mul m₂⁻¹).neg

/-- `w ↦ pendulumRailStateDrift m₂ k l_o a y w` is affine in `w`, hence differentiable
everywhere. -/
theorem differentiableAt_pendulumRailStateDrift_control (m₂ k l_o a : ℝ) (y : Fin 8 → ℝ)
    (u : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun w ↦ pendulumRailStateDrift m₂ k l_o a y w) u :=
  (hasFDerivAt_pendulumRailStateDrift_control m₂ k l_o a y u).differentiableAt

/-- Away from collision, `Papers.arxiv_2302_02464.pendulumRailStateDrift` is jointly Fréchet
differentiable in `(y, u)`. -/
theorem differentiableAt_pendulumRailStateDrift_uncurry (m₂ k l_o a : ℝ) {y : Fin 8 → ℝ}
    (u : Fin 4 → ℝ)
    (hsep : pendulumPos1 (pendulumUnpackPos y) ≠ pendulumPos2 (pendulumUnpackPos y)) :
    DifferentiableAt ℝ
      (fun p : (Fin 8 → ℝ) × (Fin 4 → ℝ) ↦ pendulumRailStateDrift m₂ k l_o a p.1 p.2)
      (y, u) := by
  have hfst := (ContinuousLinearMap.fst ℝ (Fin 8 → ℝ) (Fin 4 → ℝ)).differentiableAt (x := (y, u))
  have hsnd := (ContinuousLinearMap.snd ℝ (Fin 8 → ℝ) (Fin 4 → ℝ)).differentiableAt (x := (y, u))
  have hg := (differentiableAt_coordGrad_pendulumPotential k l_o hsep).comp (y, u)
    ((differentiable_pendulumUnpackPos y).comp (y, u) hfst)
  refine differentiableAt_pi.mpr fun idx ↦ ?_
  fin_cases idx <;>
    simp only [pendulumRailStateDrift_def, pendulumPackState_def, pendulumRailAccel_def,
      pendulumUnpackVel_def]
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).differentiableAt).comp
      (y, u) hsnd
  · exact differentiableAt_const 0
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 6).differentiableAt).comp
      (y, u) hfst
  · exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 7).differentiableAt).comp
      (y, u) hfst
  · exact differentiableAt_const 0
  · exact differentiableAt_const 0
  · exact ((differentiableAt_pi.mp hg 2).const_mul m₂⁻¹).neg
  · exact (((differentiableAt_pi.mp hg 3).add_const (m₂ * a)).const_mul m₂⁻¹).neg

/-- Explicit matrix-Jacobian characterisation of `Papers.arxiv_2302_02464.IsContinuousHBVP` for
`Papers.arxiv_2302_02464.pendulumRailStateDrift` along any non-colliding trajectory. -/
theorem isContinuousHBVP_pendulumRailStateDrift_iff_explicit (m₂ k l_o a y_t α : ℝ)
    (y_o : Fin 8 → ℝ) (T : ℝ) (y lam : ℝ → Fin 8 → ℝ) (u : ℝ → Fin 4 → ℝ)
    (hsep : ∀ t ∈ Set.Icc 0 T,
      pendulumPos1 (pendulumUnpackPos (y t)) ≠ pendulumPos2 (pendulumUnpackPos (y t))) :
    IsContinuousHBVP pendulumStateWeightR pendulumWeightQ (pendulumStateTarget y_t) α
        (pendulumRailStateDrift m₂ k l_o a) y_o T y u lam ↔
      y 0 = y_o ∧
        lam T = 0 ∧
        ∀ t ∈ Set.Icc 0 T,
          HasDerivAt lam
              (-(pendulumStateWeightR.mulVec (y t - pendulumStateTarget y_t) +
                (coordJacobian (fun z ↦ pendulumRailStateDrift m₂ k l_o a z (u t))
                  (y t)).transpose.mulVec (lam t))) t ∧
            HasDerivAt y (pendulumRailStateDrift m₂ k l_o a (y t) (u t)) t ∧
            α • pendulumWeightQ.mulVec (u t) +
              (coordJacobian (fun w ↦ pendulumRailStateDrift m₂ k l_o a (y t) w)
                (u t)).transpose.mulVec (lam t) = 0 :=
  isContinuousHBVP_iff_explicit isSymm_pendulumStateWeightR isSymm_pendulumWeightQ
    (fun t ht ↦ differentiableAt_pendulumRailStateDrift_state m₂ k l_o a (u t) (hsep t ht))
    (fun t _ ↦ differentiableAt_pendulumRailStateDrift_control m₂ k l_o a (y t) (u t))

/-- Midpoint (`τ = 1 / 2`) discrete HBVP characterisation on `Fin 8 → ℝ` for
`Papers.arxiv_2302_02464.pendulumRailStateDrift`. -/
theorem isTauDiscreteHBVP_pendulumRailStateDrift_one_half_iff (m₂ k l_o a y_t α : ℝ)
    (y_o : Fin 8 → ℝ) (dt : ℝ) (N : ℕ) (y lam : Fin (N + 1) → Fin 8 → ℝ)
    (u : Fin (N + 1) → Fin 4 → ℝ) :
    IsTauDiscreteHBVP pendulumStateWeightR pendulumWeightQ (pendulumStateTarget y_t) α
        (pendulumRailStateDrift m₂ k l_o a) y_o dt (1 / 2 : ℝ) N y lam u ↔
      y 0 = y_o ∧
        lam (Fin.last N) = 0 ∧
        ∀ idx : Fin N,
          let y_mid := (1 / 2 : ℝ) • (y idx.castSucc + y idx.succ)
          let u_mid := (1 / 2 : ℝ) • (u idx.castSucc + u idx.succ)
          let lam_mid := (1 / 2 : ℝ) • (lam idx.castSucc + lam idx.succ)
          dt⁻¹ • (lam idx.castSucc - lam idx.succ) =
              pendulumStateWeightR.mulVec (y_mid - pendulumStateTarget y_t) +
                (coordJacobian (fun z ↦ pendulumRailStateDrift m₂ k l_o a z u_mid)
                  y_mid).transpose.mulVec lam_mid ∧
            dt⁻¹ • (y idx.succ - y idx.castSucc) =
              pendulumRailStateDrift m₂ k l_o a y_mid u_mid ∧
            (0 : Fin 4 → ℝ) =
              α • pendulumWeightQ.mulVec u_mid +
                (coordJacobian (fun w ↦ pendulumRailStateDrift m₂ k l_o a y_mid w)
                  u_mid).transpose.mulVec lam_mid :=
  isTauDiscreteHBVP_one_half_iff

/-- Conservation of the autonomous control Hamiltonian along any non-colliding trajectory solving
`Papers.arxiv_2302_02464.IsContinuousHBVP` for
`Papers.arxiv_2302_02464.pendulumRailStateDrift` with differentiable control `u` (via
`Papers.arxiv_2302_02464.controlHamiltonian_eq_const_of_isContinuousHBVP` from
`Papers.arxiv_2302_02464.VariationalStationarity`). -/
theorem controlHamiltonian_pendulumRailStateDrift_eq_const {m₂ k l_o a y_t α : ℝ}
    {y_o : Fin 8 → ℝ} {T : ℝ} {y lam : ℝ → Fin 8 → ℝ} {u u' : ℝ → Fin 4 → ℝ}
    (hHBVP : IsContinuousHBVP pendulumStateWeightR pendulumWeightQ (pendulumStateTarget y_t) α
      (pendulumRailStateDrift m₂ k l_o a) y_o T y u lam)
    (hsep : ∀ t ∈ Set.Icc 0 T,
      pendulumPos1 (pendulumUnpackPos (y t)) ≠ pendulumPos2 (pendulumUnpackPos (y t)))
    (hu : ∀ t ∈ Set.Icc 0 T, HasDerivAt u (u' t) t) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    controlHamiltonian pendulumStateWeightR pendulumWeightQ (pendulumStateTarget y_t) α
        (pendulumRailStateDrift m₂ k l_o a) (y t) (u t) (lam t) =
      controlHamiltonian pendulumStateWeightR pendulumWeightQ (pendulumStateTarget y_t) α
        (pendulumRailStateDrift m₂ k l_o a) (y 0) (u 0) (lam 0) :=
  controlHamiltonian_eq_const_of_isContinuousHBVP hHBVP
    (fun s hs ↦ differentiableAt_pendulumRailStateDrift_uncurry m₂ k l_o a (u s) (hsep s hs))
    hu ht

/-- Upright static-equilibrium balance for `Papers.arxiv_2302_02464.pendulumRailStateDrift`: for
`k ≠ 0` and `0 < y_t`, when the spring rest length satisfies `l_o = y_t + m₂ * a / k`, the
compressed spring balances downward gravity on `m₂` so
`pendulumRailStateDrift m₂ k l_o a (pendulumStateTarget y_t) 0` vanishes. -/
theorem pendulumRailStateDrift_upright_eq_zero {m₂ k l_o a y_t : ℝ} (hk : k ≠ 0)
    (hy : 0 < y_t) (hl : l_o = y_t + m₂ * a / k) :
    pendulumRailStateDrift m₂ k l_o a (pendulumStateTarget y_t) 0 = 0 := by
  have hsep : pendulumPos1 (pendulumTargetPos y_t) ≠ pendulumPos2 (pendulumTargetPos y_t) :=
    pendulumPos1_targetPos_ne_pos2 hy.ne'
  have hnorm : ‖pendulumPos2 (pendulumTargetPos y_t) - pendulumPos1 (pendulumTargetPos y_t)‖ =
      y_t := by
    rw [← pendulumLength_def, pendulumLength_targetPos hy]
  have h0 : (pendulumPos2 (pendulumTargetPos y_t) -
      pendulumPos1 (pendulumTargetPos y_t)) 0 = 0 := by simp
  have h1 : (pendulumPos2 (pendulumTargetPos y_t) -
      pendulumPos1 (pendulumTargetPos y_t)) 1 = y_t := by simp
  have hbal : k * (y_t - l_o) / y_t * y_t + m₂ * a = 0 := by
    rw [hl]
    field_simp [hk, hy.ne']
    ring
  rw [pendulumRailStateDrift_def, pendulumUnpackPos_stateTarget, pendulumUnpackVel_stateTarget,
    pendulumRailAccel_eq_of_ne m₂ k l_o a hsep, TauCeti.springForce_def, hnorm]
  ext idx
  have hidx_lt : (idx : ℕ) < 8 := idx.isLt
  rcases Nat.lt_or_ge (idx : ℕ) 4 with hlt | hge
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 4, idx = Fin.castAdd 4 i := ⟨⟨idx, hlt⟩, Fin.ext rfl⟩
    rw [pendulumPackState_castAdd]
    fin_cases i <;> simp
  · obtain ⟨i, rfl⟩ : ∃ i : Fin 4, idx = i.addNat 4 :=
      ⟨⟨(idx : ℕ) - 4, by omega⟩, Fin.ext (by simp [Fin.addNat]; omega)⟩
    rw [pendulumPackState_addNat]
    fin_cases i <;> simp [h0, h1, hbal]

/-- Upright equilibrium consistency of both the continuous HBVP and the `τ`-family discrete HBVP
(including midpoint `τ = 1 / 2`) for the rail-constrained inverted pendulum when
`l_o = y_t + m₂ * a / k` (`k ≠ 0`, `0 < y_t`). -/
theorem isContinuousHBVP_and_isTauDiscreteHBVP_pendulumRail_upright {m₂ k l_o a y_t : ℝ}
    (hk : k ≠ 0) (hy : 0 < y_t) (hl : l_o = y_t + m₂ * a / k) (α T dt τ : ℝ) (N : ℕ) :
    IsContinuousHBVP pendulumStateWeightR pendulumWeightQ (pendulumStateTarget y_t) α
        (pendulumRailStateDrift m₂ k l_o a) (pendulumStateTarget y_t) T
        (fun _ ↦ pendulumStateTarget y_t) (fun _ ↦ 0) (fun _ ↦ 0) ∧
      IsTauDiscreteHBVP pendulumStateWeightR pendulumWeightQ (pendulumStateTarget y_t) α
        (pendulumRailStateDrift m₂ k l_o a) (pendulumStateTarget y_t) dt τ N
        (fun _ ↦ pendulumStateTarget y_t) (fun _ ↦ 0) (fun _ ↦ 0) := by
  have hsep : pendulumPos1 (pendulumUnpackPos (pendulumStateTarget y_t)) ≠
      pendulumPos2 (pendulumUnpackPos (pendulumStateTarget y_t)) := by
    rw [pendulumUnpackPos_stateTarget]
    exact pendulumPos1_targetPos_ne_pos2 hy.ne'
  exact isContinuousHBVP_and_isTauDiscreteHBVP_const_target isSymm_pendulumStateWeightR
    isSymm_pendulumWeightQ (pendulumStateTarget y_t) α T dt τ N
    (pendulumRailStateDrift_upright_eq_zero hk hy hl)
    (differentiableAt_pendulumRailStateDrift_state m₂ k l_o a 0 hsep)
    (differentiableAt_pendulumRailStateDrift_control m₂ k l_o a (pendulumStateTarget y_t) 0)

private lemma coordJacobian_entry_of_hasFDerivAt {k l : ℕ} {φ : (Fin k → ℝ) → (Fin l → ℝ)}
    {L : (Fin k → ℝ) →L[ℝ] (Fin l → ℝ)} {z : Fin k → ℝ} (hfd : HasFDerivAt φ L z)
    (i : Fin l) (j : Fin k) :
    coordJacobian φ z i j = L (Pi.single j 1) i := by
  rw [coordJacobian_apply_eq_fderiv hfd.differentiableAt i j, hfd.fderiv]

/-- Exact control Jacobian matrix of `Papers.arxiv_2302_02464.pendulumRailStateDrift`: entry
`(0, 0)` equals `1` (horizontal rail velocity control `x₀' = u 0`) and all other entries vanish. -/
theorem coordJacobian_pendulumRailStateDrift_control (m₂ k l_o a : ℝ)
    (y : Fin 8 → ℝ) (u : Fin 4 → ℝ) :
    coordJacobian (fun w ↦ pendulumRailStateDrift m₂ k l_o a y w) u =
      Matrix.of
        ![![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0],
          ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]] := by
  have hfd := hasFDerivAt_pendulumRailStateDrift_control m₂ k l_o a y u
  ext i j
  rw [coordJacobian_entry_of_hasFDerivAt hfd i j]
  fin_cases i <;> fin_cases j <;> simp [railControlJacobianCLM]

/-- Entrywise evaluation of the control Jacobian of
`Papers.arxiv_2302_02464.pendulumRailStateDrift`: `(0, 0)` equals `1` and all other entries
vanish. -/
theorem coordJacobian_pendulumRailStateDrift_control_apply (m₂ k l_o a : ℝ)
    (y : Fin 8 → ℝ) (u : Fin 4 → ℝ) (i : Fin 8) (j : Fin 4) :
    coordJacobian (fun w ↦ pendulumRailStateDrift m₂ k l_o a y w) u i j =
      if i = 0 ∧ j = 0 then 1 else 0 := by
  rw [coordJacobian_pendulumRailStateDrift_control]
  fin_cases i <;> fin_cases j <;> simp

private noncomputable def uprightSpringForceCLM (k l_o y_t : ℝ) :
    (Fin 4 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  let w₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, y_t]
  ((k * (y_t - l_o) / y_t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
    ((k * l_o / y_t ^ 3) • innerSL ℝ w₀).smulRight w₀).comp relPosCLM

private lemma hasFDerivAt_springForce_targetPos (k l_o : ℝ) {y_t : ℝ} (hy : 0 < y_t) :
    HasFDerivAt (fun x : Fin 4 → ℝ ↦ TauCeti.springForce k l_o (relPosCLM x))
      (uprightSpringForceCLM k l_o y_t) (pendulumTargetPos y_t) := by
  have hw : relPosCLM (pendulumTargetPos y_t) ≠ 0 := by
    rw [relPosCLM_apply]
    exact sub_ne_zero.mpr (pendulumPos1_targetPos_ne_pos2 hy.ne').symm
  have hnorm : ‖relPosCLM (pendulumTargetPos y_t)‖ = y_t := by
    rw [relPosCLM_apply, ← pendulumLength_def, pendulumLength_targetPos hy]
  have hrel : relPosCLM (pendulumTargetPos y_t) = !₂[0, y_t] := by
    rw [relPosCLM_apply]; ext j; fin_cases j <;> simp
  have hs := TauCeti.hasFDerivAt_springForce k l_o hw
  have hclm :
      (k * (‖relPosCLM (pendulumTargetPos y_t)‖ - l_o) / ‖relPosCLM (pendulumTargetPos y_t)‖) •
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        ((k * l_o / ‖relPosCLM (pendulumTargetPos y_t)‖ ^ 3) •
          innerSL ℝ (relPosCLM (pendulumTargetPos y_t))).smulRight
          (relPosCLM (pendulumTargetPos y_t)) =
      (k * (y_t - l_o) / y_t) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        ((k * l_o / y_t ^ 3) • innerSL ℝ (!₂[0, y_t] : EuclideanSpace ℝ (Fin 2))).smulRight
          !₂[0, y_t] := by rw [hnorm, hrel]
  rw [hclm] at hs
  exact hs.comp (pendulumTargetPos y_t) relPosCLM.hasFDerivAt

private noncomputable def unpackPosCLM : (Fin 8 → ℝ) →L[ℝ] (Fin 4 → ℝ) :=
  ContinuousLinearMap.pi fun i : Fin 4 ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) (Fin.castAdd 4 i)

private noncomputable def railStateAccelRowCLM (m₂ k l_o y_t : ℝ) (idx : Fin 4) :
    (Fin 8 → ℝ) →L[ℝ] ℝ :=
  -((m₂⁻¹ : ℝ) • ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) idx).comp
    ((springGradPackCLM.comp (uprightSpringForceCLM k l_o y_t)).comp unpackPosCLM)))

private noncomputable def railStateJacobianCLM (m₂ k l_o y_t : ℝ) :
    (Fin 8 → ℝ) →L[ℝ] (Fin 8 → ℝ) :=
  ContinuousLinearMap.pi
    ![0, 0,
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 6,
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 7,
      0, 0, railStateAccelRowCLM m₂ k l_o y_t 2, railStateAccelRowCLM m₂ k l_o y_t 3]

private lemma uprightSpringForceCLM_unpack_apply (k l_o y_t : ℝ) (dz : Fin 8 → ℝ) :
    uprightSpringForceCLM k l_o y_t (unpackPosCLM dz) 0 =
        (k * (y_t - l_o) / y_t) * (dz 2 - dz 0) ∧
      uprightSpringForceCLM k l_o y_t (unpackPosCLM dz) 1 =
        ((k * (y_t - l_o) / y_t) + (k * l_o / y_t ^ 3) * y_t ^ 2) * (dz 3 - dz 1) := by
  have hw0 : relPosCLM (unpackPosCLM dz) 0 = dz 2 - dz 0 := by
    rw [relPosCLM_apply, PiLp.sub_apply, pendulumPos2_apply_zero, pendulumPos1_apply_zero]; rfl
  have hw1 : relPosCLM (unpackPosCLM dz) 1 = dz 3 - dz 1 := by
    rw [relPosCLM_apply, PiLp.sub_apply, pendulumPos2_apply_one, pendulumPos1_apply_one]; rfl
  have hinn : innerSL ℝ (!₂[0, y_t] : EuclideanSpace ℝ (Fin 2))
      (relPosCLM (unpackPosCLM dz)) = y_t * (dz 3 - dz 1) := by
    rw [innerSL_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]; simp [hw0, hw1]; ring
  simp only [uprightSpringForceCLM, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, hinn, smul_eq_mul,
    PiLp.add_apply, PiLp.smul_apply, hw0, hw1, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> ring

private lemma springGradPackCLM_apply_two (F : EuclideanSpace ℝ (Fin 2)) :
    springGradPackCLM F 2 = F 0 := by rfl

private lemma springGradPackCLM_apply_three (F : EuclideanSpace ℝ (Fin 2)) :
    springGradPackCLM F 3 = F 1 := by rfl

private lemma railStateRow6CLM_apply {m₂ k l_o a y_t : ℝ}
    (hk : k ≠ 0) (hm₂ : m₂ ≠ 0) (hy : 0 < y_t) (hl : l_o = y_t + m₂ * a / k)
    (dz : Fin 8 → ℝ) :
    railStateAccelRowCLM m₂ k l_o y_t 2 dz = -(a / y_t) * dz 0 + (a / y_t) * dz 2 := by
  have hy_ne : y_t ≠ 0 := hy.ne'
  simp only [railStateAccelRowCLM, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, springGradPackCLM_apply_two, smul_eq_mul,
    (uprightSpringForceCLM_unpack_apply k l_o y_t dz).1]
  rw [hl]; field_simp; ring

private lemma railStateRow7CLM_apply {m₂ k l_o a y_t : ℝ}
    (hk : k ≠ 0) (hm₂ : m₂ ≠ 0) (hy : 0 < y_t) (hl : l_o = y_t + m₂ * a / k)
    (dz : Fin 8 → ℝ) :
    railStateAccelRowCLM m₂ k l_o y_t 3 dz = (k / m₂) * dz 1 - (k / m₂) * dz 3 := by
  have hy_ne : y_t ≠ 0 := hy.ne'
  simp only [railStateAccelRowCLM, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, springGradPackCLM_apply_three, smul_eq_mul,
    (uprightSpringForceCLM_unpack_apply k l_o y_t dz).2]
  rw [hl]; field_simp; ring

private lemma hasFDerivAt_pendulumRailStateDrift_state_upright
    (m₂ k l_o a : ℝ) {y_t : ℝ} (hy : 0 < y_t) :
    HasFDerivAt (fun z ↦ pendulumRailStateDrift m₂ k l_o a z 0)
      (railStateJacobianCLM m₂ k l_o y_t) (pendulumStateTarget y_t) := by
  have hg_pos : HasFDerivAt (coordGrad (pendulumPotential k l_o))
      (springGradPackCLM.comp (uprightSpringForceCLM k l_o y_t))
      (unpackPosCLM (pendulumStateTarget y_t)) := by
    change HasFDerivAt (coordGrad (pendulumPotential k l_o))
      (springGradPackCLM.comp (uprightSpringForceCLM k l_o y_t))
      (pendulumUnpackPos (pendulumStateTarget y_t))
    rw [pendulumUnpackPos_stateTarget]
    exact hasFDerivAt_coordGrad_pendulumPotential k l_o
      (pendulumPos1_targetPos_ne_pos2 hy.ne') (hasFDerivAt_springForce_targetPos k l_o hy)
  have hg := hg_pos.comp (pendulumStateTarget y_t) unpackPosCLM.hasFDerivAt
  refine hasFDerivAt_pi.mpr fun idx ↦ ?_
  fin_cases idx <;>
    simp only [pendulumRailStateDrift_def, pendulumPackState_def, pendulumRailAccel_def,
      pendulumUnpackVel_def]
  · exact hasFDerivAt_const 0 (pendulumStateTarget y_t)
  · exact hasFDerivAt_const 0 (pendulumStateTarget y_t)
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 6).hasFDerivAt
  · exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 8 ↦ ℝ) 7).hasFDerivAt
  · exact hasFDerivAt_const 0 (pendulumStateTarget y_t)
  · exact hasFDerivAt_const 0 (pendulumStateTarget y_t)
  · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).hasFDerivAt.comp
      (pendulumStateTarget y_t) hg).const_mul m₂⁻¹).neg
  · exact ((((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).hasFDerivAt.comp
      (pendulumStateTarget y_t) hg).add_const (m₂ * a)).const_mul m₂⁻¹).neg

/-- Exact state Jacobian matrix of `Papers.arxiv_2302_02464.pendulumRailStateDrift` at the
upright equilibrium `pendulumStateTarget y_t` when `l_o = y_t + m₂ * a / k` (`k ≠ 0`, `m₂ ≠ 0`,
`0 < y_t`): kinematic velocity couplings `(2, 6) = 1` and `(3, 7) = 1`, destabilizing horizontal
gravity-preload couplings `(6, 0) = -(a / y_t)` and `(6, 2) = a / y_t`, vertical spring restoring
stiffnesses `(7, 1) = k / m₂` and `(7, 3) = -(k / m₂)`, and zeros elsewhere. -/
theorem coordJacobian_pendulumRailStateDrift_state_upright {m₂ k l_o a y_t : ℝ}
    (hk : k ≠ 0) (hm₂ : m₂ ≠ 0) (hy : 0 < y_t) (hl : l_o = y_t + m₂ * a / k) :
    coordJacobian (fun z ↦ pendulumRailStateDrift m₂ k l_o a z 0) (pendulumStateTarget y_t) =
      Matrix.of
        ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0],
          ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1],
          ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0],
          ![-(a / y_t), 0, a / y_t, 0, 0, 0, 0, 0], ![0, k / m₂, 0, -(k / m₂), 0, 0, 0, 0]] := by
  have hfd := hasFDerivAt_pendulumRailStateDrift_state_upright m₂ k l_o a hy
  ext i j
  rw [coordJacobian_entry_of_hasFDerivAt hfd i j]
  fin_cases i
  all_goals try (fin_cases j <;> simp [railStateJacobianCLM]; done)
  · change railStateAccelRowCLM m₂ k l_o y_t 2 (Pi.single j 1) = _
    rw [railStateRow6CLM_apply hk hm₂ hy hl]; fin_cases j <;> simp
  · change railStateAccelRowCLM m₂ k l_o y_t 3 (Pi.single j 1) = _
    rw [railStateRow7CLM_apply hk hm₂ hy hl]; fin_cases j <;> simp

/-- Named nonzero entries of the upright-equilibrium state Jacobian of
`Papers.arxiv_2302_02464.pendulumRailStateDrift` (`k ≠ 0`, `m₂ ≠ 0`, `0 < y_t`,
`l_o = y_t + m₂ * a / k`). -/
theorem coordJacobian_pendulumRailStateDrift_state_upright_entries {m₂ k l_o a y_t : ℝ}
    (hk : k ≠ 0) (hm₂ : m₂ ≠ 0) (hy : 0 < y_t) (hl : l_o = y_t + m₂ * a / k) :
    coordJacobian (fun z ↦ pendulumRailStateDrift m₂ k l_o a z 0)
        (pendulumStateTarget y_t) 2 6 = 1 ∧
      coordJacobian (fun z ↦ pendulumRailStateDrift m₂ k l_o a z 0)
        (pendulumStateTarget y_t) 3 7 = 1 ∧
      coordJacobian (fun z ↦ pendulumRailStateDrift m₂ k l_o a z 0)
        (pendulumStateTarget y_t) 6 0 = -(a / y_t) ∧
      coordJacobian (fun z ↦ pendulumRailStateDrift m₂ k l_o a z 0)
        (pendulumStateTarget y_t) 6 2 = a / y_t ∧
      coordJacobian (fun z ↦ pendulumRailStateDrift m₂ k l_o a z 0)
        (pendulumStateTarget y_t) 7 1 = k / m₂ ∧
      coordJacobian (fun z ↦ pendulumRailStateDrift m₂ k l_o a z 0)
        (pendulumStateTarget y_t) 7 3 = -(k / m₂) := by
  rw [coordJacobian_pendulumRailStateDrift_state_upright hk hm₂ hy hl]; simp

end PendulumEmbedding

/-! ### 4. Benchmark Initial Configuration and Parameter Verification -/

section Benchmark

/-- Benchmark initial four-coordinate position vector `(0, 0, 3 / 10, 1)` placing `m₁` at `(0, 0)`
and `m₂` at `(0.3, 1)`. -/
noncomputable def pendulumInitPos : Fin 4 → ℝ := ![0, 0, 3 / 10, 1]

lemma pendulumInitPos_def : pendulumInitPos = ![0, 0, 3 / 10, 1] := by rfl

@[simp, grind =] lemma pendulumInitPos_zero : pendulumInitPos 0 = 0 := by rfl
@[simp, grind =] lemma pendulumInitPos_one : pendulumInitPos 1 = 0 := by rfl
@[simp, grind =] lemma pendulumInitPos_two : pendulumInitPos 2 = 3 / 10 := by rfl
@[simp, grind =] lemma pendulumInitPos_three : pendulumInitPos 3 = 1 := by rfl

/-- At `Papers.arxiv_2302_02464.pendulumInitPos`, the two point masses occupy distinct planar
positions. -/
theorem pendulumPos1_initPos_ne_pos2 :
    pendulumPos1 pendulumInitPos ≠ pendulumPos2 pendulumInitPos := by
  intro heq
  have h1 := congr_fun (congr_arg WithLp.ofLp heq) 1
  simp at h1

/-- Exact Euclidean spring length `√109 / 10` at `Papers.arxiv_2302_02464.pendulumInitPos`. -/
theorem pendulumLength_initPos : pendulumLength pendulumInitPos = √109 / 10 := by
  rw [pendulumLength_eq_sqrt, pendulumInitPos_zero, pendulumInitPos_one, pendulumInitPos_two,
    pendulumInitPos_three]
  have hrad : ((3 / 10 : ℝ) - 0) ^ 2 + (1 - 0) ^ 2 = 109 / 10 ^ 2 := by norm_num
  rw [hrad, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]

/-- The Euclidean spring length at `Papers.arxiv_2302_02464.pendulumInitPos` is strictly
positive. -/
theorem pendulumLength_initPos_pos : 0 < pendulumLength pendulumInitPos :=
  pendulumLength_pos_iff.mpr pendulumPos1_initPos_ne_pos2

/-- Fréchet differentiability of `Papers.arxiv_2302_02464.pendulumPotential` at the benchmark
initial configuration `Papers.arxiv_2302_02464.pendulumInitPos`. -/
theorem differentiableAt_pendulumPotential_initPos (k l_o : ℝ) :
    DifferentiableAt ℝ (pendulumPotential k l_o) pendulumInitPos :=
  differentiableAt_pendulumPotential k l_o pendulumPos1_initPos_ne_pos2

/-- Fréchet differentiability of `Papers.arxiv_2302_02464.pendulumAccel` with respect to position
at the benchmark initial configuration `Papers.arxiv_2302_02464.pendulumInitPos`. -/
theorem differentiableAt_pendulumAccel_initPos (m₁ m₂ k l_o a : ℝ) (u : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y ↦ pendulumAccel m₁ m₂ k l_o a y u) pendulumInitPos :=
  differentiableAt_pendulumAccel_state m₁ m₂ k l_o a u pendulumPos1_initPos_ne_pos2

/-- Joint Fréchet differentiability of `Papers.arxiv_2302_02464.pendulumStateDrift` at the
benchmark initial state `pendulumPackState pendulumInitPos v_o`. -/
theorem differentiableAt_pendulumStateDrift_initPos (m₁ m₂ k l_o a : ℝ) (v_o u : Fin 4 → ℝ) :
    DifferentiableAt ℝ
      (fun p : (Fin 8 → ℝ) × (Fin 4 → ℝ) ↦ pendulumStateDrift m₁ m₂ k l_o a p.1 p.2)
      (pendulumPackState pendulumInitPos v_o, u) :=
  differentiableAt_pendulumStateDrift_uncurry m₁ m₂ k l_o a u
    (by simpa using pendulumPos1_initPos_ne_pos2)

/-- Joint Fréchet differentiability of `Papers.arxiv_2302_02464.pendulumRailStateDrift` at the
benchmark initial state `pendulumPackState pendulumInitPos v_o`. -/
theorem differentiableAt_pendulumRailStateDrift_initPos (m₂ k l_o a : ℝ) (v_o u : Fin 4 → ℝ) :
    DifferentiableAt ℝ
      (fun p : (Fin 8 → ℝ) × (Fin 4 → ℝ) ↦ pendulumRailStateDrift m₂ k l_o a p.1 p.2)
      (pendulumPackState pendulumInitPos v_o, u) :=
  differentiableAt_pendulumRailStateDrift_uncurry m₂ k l_o a u
    (by simpa using pendulumPos1_initPos_ne_pos2)

/-- On the benchmark parameters `(m₁, m₂, k, a, y_t) = (1, 1, 1, 1, 2)`, the literally printed
unconstrained acceleration `Papers.arxiv_2302_02464.pendulumAccel` is nonzero at the upright
target position for every rest length `l_o` and control `u`. -/
theorem pendulumAccel_benchmark_upright_ne_zero (l_o : ℝ) (u : Fin 4 → ℝ) :
    pendulumAccel 1 1 1 l_o 1 (pendulumTargetPos 2) u ≠ 0 :=
  pendulumAccel_ne_zero_of_ne one_ne_zero one_ne_zero 1 l_o one_ne_zero u
    (pendulumPos1_targetPos_ne_pos2 (by norm_num))

end Benchmark

end Papers.arxiv_2302_02464

end
