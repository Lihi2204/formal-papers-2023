module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Kalosha, Yevgeniia Yevgenieva,
   Alexander Zuyev, "Partial Stabilization of an Orbiting Satellite Model with a Flexible
   Attachment", arXiv:2311.09691, https://arxiv.org/abs/2311.09691v1, DOI:
   https://doi.org/10.1007/s10958-025-07875-1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_09691.AttitudeKinematics

/-!
# Rigid-Carrier Euler Equations, Gravity-Gradient Torque, and Magnetic Actuation

Euler's rigid-carrier rotational dynamics in the principal body coordinate system under
gravity-gradient torque `τ_g = 3 ω₀² (k × Î k)` and thruster or magnetorquer control torques
`u = μ × B`, component-wise solved Euler system on the unit attitude quaternion sphere, and
non-degenerate orbital equilibrium and tilted-attitude witnesses.

## Main declarations

* `Papers.arxiv_2311_09691.gravityGradientTorque`,
  `Papers.arxiv_2311_09691.IsUnitAttitude.gravityGradientTorque_apply_zero`,
  `Papers.arxiv_2311_09691.IsUnitAttitude.gravityGradientTorque_apply_one`,
  `Papers.arxiv_2311_09691.gravityGradientTorque_apply_two`: gravity-gradient torque
  `3 ω₀² (k × Î k)` and its unit-sphere quaternion component reductions.
* `Papers.arxiv_2311_09691.magneticControlTorque`,
  `Papers.arxiv_2311_09691.inner_magneticControlTorque_field`,
  `Papers.arxiv_2311_09691.magneticControlTorque_equatorial`: magnetorquer control torque
  `μ × B`, orthogonality to the geomagnetic field `B`, and equatorial-orbit specialization.
* `Papers.arxiv_2311_09691.IsEulerRigidTrajectory`,
  `Papers.arxiv_2311_09691.eulerSysRHS`,
  `Papers.arxiv_2311_09691.inertiaVec_eulerSysRHS_add_crossVec3`,
  `Papers.arxiv_2311_09691.isEulerRigidTrajectory_iff_hasDerivWithinAt_eulerSysRHS`: Euler's
  vector equations, solved component-wise system, and exact algebraic and ODE equivalence.
* `Papers.arxiv_2311_09691.sampleTiltedQuatVec`,
  `Papers.arxiv_2311_09691.isUnitAttitude_sampleTiltedQuatVec_and_gravityGradientTorque_ne_zero`,
  `Papers.arxiv_2311_09691.stationary_equilibrium_trajectory`: concrete tilted-attitude witness
  and stationary orbital-equilibrium trajectory witness.

## Source correspondence

* `satellite.tex` (`arXiv:2311.09691v1`):
  * Section `\ref{sec_model}`, Dynamics of the carrier body and Truncated
    system:
    `Papers.arxiv_2311_09691.gravityGradientTorque`,
    `Papers.arxiv_2311_09691.magneticControlTorque`,
    `Papers.arxiv_2311_09691.inner_magneticControlTorque_field`,
    `Papers.arxiv_2311_09691.magneticControlTorque_equatorial`,
    `Papers.arxiv_2311_09691.IsEulerRigidTrajectory`,
    `Papers.arxiv_2311_09691.eulerSysRHS`,
    `Papers.arxiv_2311_09691.inertiaVec_eulerSysRHS_add_crossVec3`,
    `Papers.arxiv_2311_09691.isEulerRigidTrajectory_iff_hasDerivWithinAt_eulerSysRHS`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_09691

/-- Gravity-gradient torque `τ_g = 3 ω₀² (k × Î k)` acting on the satellite carrier body in the
body coordinate system. -/
def gravityGradientTorque (P : SatelliteParams) (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (3 * P.ω₀ ^ 2) • crossVec3 (ocsVecK q q4) (P.inertiaVec (ocsVecK q q4))

/-- Explicit definition of `gravityGradientTorque`. -/
theorem gravityGradientTorque_def (P : SatelliteParams) (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    gravityGradientTorque P q q4 =
      (3 * P.ω₀ ^ 2) • crossVec3 (ocsVecK q q4) (P.inertiaVec (ocsVecK q q4)) := by
  rfl

/-- At the identity attitude `(q, q4) = (0, 1)`, the local vertical `k = (0, 0, 1)` is aligned with
the third principal axis of inertia, so the gravity-gradient torque vanishes. -/
@[simp]
theorem gravityGradientTorque_zero_one (P : SatelliteParams) :
    gravityGradientTorque P 0 1 = 0 := by
  rw [gravityGradientTorque_def, ocsVecK_zero_one]
  ext i
  fin_cases i <;> simp

/-- Under `IsUnitAttitude q q4`, the first BCS component of `gravityGradientTorque P q q4` reduces
to `6 ω₀² (I₂ - I₃) (q₁ q₄ + q₂ q₃) (2 q₁² + 2 q₂² - 1)`. -/
theorem IsUnitAttitude.gravityGradientTorque_apply_zero {q : EuclideanSpace ℝ (Fin 3)} {q4 : ℝ}
    (hq : IsUnitAttitude q q4) (P : SatelliteParams) :
    gravityGradientTorque P q q4 0 =
      6 * P.ω₀ ^ 2 * (P.I₂ - P.I₃) * (q 0 * q4 + q 1 * q 2) *
        (2 * q 0 ^ 2 + 2 * q 1 ^ 2 - 1) := by
  have hq4 := hq.q4_sq_eq
  simp only [gravityGradientTorque_def, PiLp.smul_apply, smul_eq_mul, crossVec3_apply_zero,
    SatelliteParams.inertiaVec_apply_one, SatelliteParams.inertiaVec_apply_two,
    ocsVecK_apply_one, ocsVecK_apply_two]
  linear_combination 6 * P.ω₀ ^ 2 * (P.I₃ - P.I₂) * (q 0 * q4 + q 1 * q 2) * hq4

/-- Under `IsUnitAttitude q q4`, the second BCS component of `gravityGradientTorque P q q4` reduces
to `6 ω₀² (I₃ - I₁) (q₁ q₃ - q₂ q₄) (2 q₁² + 2 q₂² - 1)`. -/
theorem IsUnitAttitude.gravityGradientTorque_apply_one {q : EuclideanSpace ℝ (Fin 3)} {q4 : ℝ}
    (hq : IsUnitAttitude q q4) (P : SatelliteParams) :
    gravityGradientTorque P q q4 1 =
      6 * P.ω₀ ^ 2 * (P.I₃ - P.I₁) * (q 0 * q 2 - q 1 * q4) *
        (2 * q 0 ^ 2 + 2 * q 1 ^ 2 - 1) := by
  have hq4 := hq.q4_sq_eq
  simp only [gravityGradientTorque_def, PiLp.smul_apply, smul_eq_mul, crossVec3_apply_one,
    SatelliteParams.inertiaVec_apply_zero, SatelliteParams.inertiaVec_apply_two,
    ocsVecK_apply_zero, ocsVecK_apply_two]
  linear_combination 6 * P.ω₀ ^ 2 * (P.I₁ - P.I₃) * (q 0 * q 2 - q 1 * q4) * hq4

/-- Third BCS component of `gravityGradientTorque P q q4`:
`12 ω₀² (I₁ - I₂) (q₁ q₄ + q₂ q₃) (q₂ q₄ - q₁ q₃)` (holding identically for all `q, q4`). -/
theorem gravityGradientTorque_apply_two (P : SatelliteParams)
    (q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ) :
    gravityGradientTorque P q q4 2 =
      12 * P.ω₀ ^ 2 * (P.I₁ - P.I₂) * (q 0 * q4 + q 1 * q 2) * (q 1 * q4 - q 0 * q 2) := by
  simp only [gravityGradientTorque_def, PiLp.smul_apply, smul_eq_mul, crossVec3_apply_two,
    SatelliteParams.inertiaVec_apply_zero, SatelliteParams.inertiaVec_apply_one,
    ocsVecK_apply_zero, ocsVecK_apply_one]
  ring

/-- Control torque `u = μ × B` generated by magnetorquers with magnetic dipole moment `μ` in a
geomagnetic field vector `B`. -/
def magneticControlTorque (μ B : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  crossVec3 μ B

/-- Explicit definition of `magneticControlTorque`. -/
theorem magneticControlTorque_def (μ B : EuclideanSpace ℝ (Fin 3)) :
    magneticControlTorque μ B = crossVec3 μ B := by
  rfl

/-- Magnetorquer actuation constraint: the generated torque `μ × B` is always orthogonal to the
local geomagnetic field `B`. -/
@[simp]
theorem inner_magneticControlTorque_field (μ B : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (magneticControlTorque μ B) B = 0 := by
  rw [magneticControlTorque_def, inner_crossVec3_right]

/-- The magnetorquer torque `μ × B` is orthogonal to the magnetic dipole moment `μ`. -/
@[simp]
theorem inner_magneticControlTorque_moment (μ B : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (magneticControlTorque μ B) μ = 0 := by
  rw [magneticControlTorque_def, inner_crossVec3_left]

/-- Equatorial-orbit specialization of magnetic actuation: when the geomagnetic field in OCS is
aligned with the orbit normal (`B = β • ocsVecI q q4`), the control torque equals
`β • crossVec3 μ (ocsVecI q q4)`. -/
theorem magneticControlTorque_equatorial (μ q : EuclideanSpace ℝ (Fin 3)) (q4 β : ℝ) :
    magneticControlTorque μ (β • ocsVecI q q4) = β • crossVec3 μ (ocsVecI q q4) := by
  rw [magneticControlTorque_def, crossVec3_smul_right]

/-- Trajectory predicate on `I ⊆ ℝ` for Euler's rigid-carrier rotational equations
`Î ω̇(t) + ω(t) × (Î ω(t)) = u(t) + τ_g(q(t), q₄(t))`. -/
def IsEulerRigidTrajectory (P : SatelliteParams) (I : Set ℝ)
    (ω q : ℝ → EuclideanSpace ℝ (Fin 3)) (q4 : ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ∀ t ∈ I, ∃ ω' : EuclideanSpace ℝ (Fin 3),
    HasDerivWithinAt ω ω' I t ∧
      P.inertiaVec ω' + crossVec3 (ω t) (P.inertiaVec (ω t)) =
        u t + gravityGradientTorque P (q t) (q4 t)

/-- Characterization of `IsEulerRigidTrajectory`. -/
theorem isEulerRigidTrajectory_iff (P : SatelliteParams) (I : Set ℝ)
    (ω q : ℝ → EuclideanSpace ℝ (Fin 3)) (q4 : ℝ → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsEulerRigidTrajectory P I ω q q4 u ↔
      ∀ t ∈ I, ∃ ω' : EuclideanSpace ℝ (Fin 3),
        HasDerivWithinAt ω ω' I t ∧
          P.inertiaVec ω' + crossVec3 (ω t) (P.inertiaVec (ω t)) =
            u t + gravityGradientTorque P (q t) (q4 t) := by
  exact Iff.rfl

/-- Component-wise solved right-hand side of Euler's carrier equations in the principal body axes,
incorporating the unit-sphere normalization `q₄² = 1 - q₁² - q₂² - q₃²` in the gravity-gradient
torque terms. -/
def eulerSysRHS (P : SatelliteParams) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![(P.I₂ - P.I₃) / P.I₁ * (ω 1 * ω 2) +
        6 * P.ω₀ ^ 2 * (P.I₂ - P.I₃) / P.I₁ * (q 0 * q4 + q 1 * q 2) *
          (2 * q 0 ^ 2 + 2 * q 1 ^ 2 - 1) +
        u 0 / P.I₁,
      (P.I₃ - P.I₁) / P.I₂ * (ω 0 * ω 2) +
        6 * P.ω₀ ^ 2 * (P.I₃ - P.I₁) / P.I₂ * (q 0 * q 2 - q 1 * q4) *
          (2 * q 0 ^ 2 + 2 * q 1 ^ 2 - 1) +
        u 1 / P.I₂,
      (P.I₁ - P.I₂) / P.I₃ * (ω 0 * ω 1) +
        12 * P.ω₀ ^ 2 * (P.I₁ - P.I₂) / P.I₃ * (q 0 * q4 + q 1 * q 2) *
          (q 1 * q4 - q 0 * q 2) +
        u 2 / P.I₃]

/-- Explicit definition of `eulerSysRHS`. -/
theorem eulerSysRHS_def (P : SatelliteParams) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    eulerSysRHS P ω q q4 u =
      WithLp.toLp 2
        ![(P.I₂ - P.I₃) / P.I₁ * (ω 1 * ω 2) +
            6 * P.ω₀ ^ 2 * (P.I₂ - P.I₃) / P.I₁ * (q 0 * q4 + q 1 * q 2) *
              (2 * q 0 ^ 2 + 2 * q 1 ^ 2 - 1) +
            u 0 / P.I₁,
          (P.I₃ - P.I₁) / P.I₂ * (ω 0 * ω 2) +
            6 * P.ω₀ ^ 2 * (P.I₃ - P.I₁) / P.I₂ * (q 0 * q 2 - q 1 * q4) *
              (2 * q 0 ^ 2 + 2 * q 1 ^ 2 - 1) +
            u 1 / P.I₂,
          (P.I₁ - P.I₂) / P.I₃ * (ω 0 * ω 1) +
            12 * P.ω₀ ^ 2 * (P.I₁ - P.I₂) / P.I₃ * (q 0 * q4 + q 1 * q 2) *
              (q 1 * q4 - q 0 * q 2) +
            u 2 / P.I₃] := by
  rfl

@[simp]
theorem eulerSysRHS_apply_zero (P : SatelliteParams) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    eulerSysRHS P ω q q4 u 0 =
      (P.I₂ - P.I₃) / P.I₁ * (ω 1 * ω 2) +
        6 * P.ω₀ ^ 2 * (P.I₂ - P.I₃) / P.I₁ * (q 0 * q4 + q 1 * q 2) *
          (2 * q 0 ^ 2 + 2 * q 1 ^ 2 - 1) +
        u 0 / P.I₁ := by
  rfl

@[simp]
theorem eulerSysRHS_apply_one (P : SatelliteParams) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    eulerSysRHS P ω q q4 u 1 =
      (P.I₃ - P.I₁) / P.I₂ * (ω 0 * ω 2) +
        6 * P.ω₀ ^ 2 * (P.I₃ - P.I₁) / P.I₂ * (q 0 * q 2 - q 1 * q4) *
          (2 * q 0 ^ 2 + 2 * q 1 ^ 2 - 1) +
        u 1 / P.I₂ := by
  rfl

@[simp]
theorem eulerSysRHS_apply_two (P : SatelliteParams) (ω q : EuclideanSpace ℝ (Fin 3)) (q4 : ℝ)
    (u : EuclideanSpace ℝ (Fin 3)) :
    eulerSysRHS P ω q q4 u 2 =
      (P.I₁ - P.I₂) / P.I₃ * (ω 0 * ω 1) +
        12 * P.ω₀ ^ 2 * (P.I₁ - P.I₂) / P.I₃ * (q 0 * q4 + q 1 * q 2) *
          (q 1 * q4 - q 0 * q 2) +
        u 2 / P.I₃ := by
  rfl

/-- At the unforced orbital equilibrium `ω = (-ω₀, 0, 0)`, `(q, q4) = (0, 1)`, `u = 0`, the solved
Euler right-hand side vanishes. -/
@[simp]
theorem eulerSysRHS_equilibrium (P : SatelliteParams) :
    eulerSysRHS P (-(P.ω₀ • EuclideanSpace.single 0 1)) 0 1 0 = 0 := by
  ext i
  fin_cases i <;> simp

private lemma inertiaVec_injective {P : SatelliteParams}
    (hI₁ : P.I₁ ≠ 0) (hI₂ : P.I₂ ≠ 0) (hI₃ : P.I₃ ≠ 0) :
    Function.Injective P.inertiaVec := by
  intro x y hxy
  ext i
  fin_cases i
  · exact mul_left_cancel₀ hI₁ (by simpa using congrArg (fun v ↦ v 0) hxy)
  · exact mul_left_cancel₀ hI₂ (by simpa using congrArg (fun v ↦ v 1) hxy)
  · exact mul_left_cancel₀ hI₃ (by simpa using congrArg (fun v ↦ v 2) hxy)

/-- Exact algebraic equivalence between Euler's vector equation and `eulerSysRHS`: under nonzero
principal moments of inertia `P.I₁ ≠ 0`, `P.I₂ ≠ 0`, `P.I₃ ≠ 0` and unit-quaternion normalization
`IsUnitAttitude q q4`,
`Î (eulerSysRHS P ω q q4 u) + ω × (Î ω) = u + gravityGradientTorque P q q4`. -/
theorem inertiaVec_eulerSysRHS_add_crossVec3 {P : SatelliteParams}
    (hI₁ : P.I₁ ≠ 0) (hI₂ : P.I₂ ≠ 0) (hI₃ : P.I₃ ≠ 0)
    {q : EuclideanSpace ℝ (Fin 3)} {q4 : ℝ} (hq : IsUnitAttitude q q4)
    (ω u : EuclideanSpace ℝ (Fin 3)) :
    P.inertiaVec (eulerSysRHS P ω q q4 u) + crossVec3 ω (P.inertiaVec ω) =
      u + gravityGradientTorque P q q4 := by
  ext i
  fin_cases i
  · simp [hq.gravityGradientTorque_apply_zero]
    field_simp [hI₁]
    ring
  · simp [hq.gravityGradientTorque_apply_one]
    field_simp [hI₂]
    ring
  · simp [gravityGradientTorque_apply_two]
    field_simp [hI₃]
    ring

/-- Exact ODE equivalence between Euler's rigid-carrier equation and the component-wise system
`ω̇ = eulerSysRHS`: under `P.I₁ ≠ 0`, `P.I₂ ≠ 0`, `P.I₃ ≠ 0` and
`∀ t ∈ I, IsUnitAttitude (q t) (q4 t)`, `IsEulerRigidTrajectory P I ω q q4 u` holds if and only if
`ω` has derivative `eulerSysRHS` within `I` at every `t ∈ I`. -/
theorem isEulerRigidTrajectory_iff_hasDerivWithinAt_eulerSysRHS {P : SatelliteParams}
    (hI₁ : P.I₁ ≠ 0) (hI₂ : P.I₂ ≠ 0) (hI₃ : P.I₃ ≠ 0) {I : Set ℝ}
    {ω q : ℝ → EuclideanSpace ℝ (Fin 3)} {q4 : ℝ → ℝ}
    (hq : ∀ t ∈ I, IsUnitAttitude (q t) (q4 t))
    (u : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsEulerRigidTrajectory P I ω q q4 u ↔
      ∀ t ∈ I, HasDerivWithinAt ω (eulerSysRHS P (ω t) (q t) (q4 t) (u t)) I t := by
  constructor
  · intro htraj t ht
    rcases htraj t ht with ⟨ω', hderiv, heq⟩
    have hRHS := inertiaVec_eulerSysRHS_add_crossVec3 hI₁ hI₂ hI₃ (hq t ht) (ω t) (u t)
    have hinj : ω' = eulerSysRHS P (ω t) (q t) (q4 t) (u t) :=
      inertiaVec_injective hI₁ hI₂ hI₃ (add_right_cancel (heq.trans hRHS.symm))
    rwa [← hinj]
  · intro hderiv t ht
    exact ⟨eulerSysRHS P (ω t) (q t) (q4 t) (u t), hderiv t ht,
      inertiaVec_eulerSysRHS_add_crossVec3 hI₁ hI₂ hI₃ (hq t ht) (ω t) (u t)⟩

/-- Specialization of `isEulerRigidTrajectory_iff_hasDerivWithinAt_eulerSysRHS` under the standing
physical parameter positivity condition `P.IsPhysical`. -/
theorem SatelliteParams.IsPhysical.isEulerRigidTrajectory_iff_hasDerivWithinAt_eulerSysRHS
    {P : SatelliteParams} (hP : P.IsPhysical) {I : Set ℝ}
    {ω q : ℝ → EuclideanSpace ℝ (Fin 3)} {q4 : ℝ → ℝ}
    (hq : ∀ t ∈ I, IsUnitAttitude (q t) (q4 t))
    (u : ℝ → EuclideanSpace ℝ (Fin 3)) :
    IsEulerRigidTrajectory P I ω q q4 u ↔
      ∀ t ∈ I, HasDerivWithinAt ω (eulerSysRHS P (ω t) (q t) (q4 t) (u t)) I t :=
  Papers.arxiv_2311_09691.isEulerRigidTrajectory_iff_hasDerivWithinAt_eulerSysRHS
    hP.I₁_ne_zero hP.I₂_ne_zero hP.I₃_ne_zero hq u

/-- Concrete non-equilibrium tilted attitude vector `(1/5, 2/5, 2/5)` paired with scalar `4/5` on
the unit quaternion sphere. -/
def sampleTiltedQuatVec : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![1 / 5, 2 / 5, 2 / 5]

/-- Explicit definition of `sampleTiltedQuatVec`. -/
theorem sampleTiltedQuatVec_def :
    sampleTiltedQuatVec = WithLp.toLp 2 ![1 / 5, 2 / 5, 2 / 5] := by
  rfl

/-- Concrete non-equilibrium tilted attitude `(sampleTiltedQuatVec, 4/5)` satisfies `IsUnitAttitude`
and experiences a strictly nonzero gravity-gradient torque on `sampleSatelliteParams`. -/
theorem isUnitAttitude_sampleTiltedQuatVec_and_gravityGradientTorque_ne_zero :
    IsUnitAttitude sampleTiltedQuatVec (4 / 5) ∧
      gravityGradientTorque sampleSatelliteParams sampleTiltedQuatVec (4 / 5) ≠ 0 := by
  have hunit : IsUnitAttitude sampleTiltedQuatVec (4 / 5) := by
    rw [isUnitAttitude_iff, sampleTiltedQuatVec_def]
    norm_num
  refine ⟨hunit, fun hzero ↦ ?_⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hzero
  rw [hunit.gravityGradientTorque_apply_zero, sampleTiltedQuatVec_def] at h0
  simp only [PiLp.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
  have hphys := isPhysical_sampleSatelliteParams
  have hI₂₃ : sampleSatelliteParams.I₂ - sampleSatelliteParams.I₃ ≠ 0 :=
    sub_ne_zero.mpr hphys.2.2.1
  have hω₀ : sampleSatelliteParams.ω₀ ^ 2 ≠ 0 := pow_ne_zero 2 hphys.2.2.2.2
  have hnum :
      (1 / 5 : ℝ) * (4 / 5) + 2 / 5 * (2 / 5) ≠ 0 ∧
        (2 : ℝ) * (1 / 5) ^ 2 + 2 * (2 / 5) ^ 2 - 1 ≠ 0 := by
    norm_num
  have hprod :
      6 * sampleSatelliteParams.ω₀ ^ 2 *
          (sampleSatelliteParams.I₂ - sampleSatelliteParams.I₃) *
          ((1 / 5 : ℝ) * (4 / 5) + 2 / 5 * (2 / 5)) *
          (2 * (1 / 5 : ℝ) ^ 2 + 2 * (2 / 5) ^ 2 - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hω₀) hI₂₃) hnum.1) hnum.2
  exact hprod h0

/-- Joint stationary orbital-equilibrium witness on `Set.Ici 0`: constant angular velocity
`ω(t) = (-ω₀, 0, 0)`, identity unit attitude `(q(t), q₄(t)) = (0, 1)`, and zero control torque
`u(t) = 0` simultaneously satisfy `IsUnitAttitude`, `IsQuatKinematicsTrajectory`,
`IsReducedQuatTrajectory`, and `IsEulerRigidTrajectory`. -/
theorem stationary_equilibrium_trajectory (P : SatelliteParams) :
    (∀ t ∈ Set.Ici (0 : ℝ), IsUnitAttitude (0 : EuclideanSpace ℝ (Fin 3)) 1) ∧
      IsQuatKinematicsTrajectory P.ω₀ (Set.Ici 0)
        (fun _ ↦ -P.ω₀ • EuclideanSpace.single 0 1) (fun _ ↦ 0) (fun _ ↦ 1) ∧
      IsReducedQuatTrajectory P.ω₀ (Set.Ici 0)
        (fun _ ↦ -P.ω₀ • EuclideanSpace.single 0 1) (fun _ ↦ 0) (fun _ ↦ 1) ∧
      IsEulerRigidTrajectory P (Set.Ici 0)
        (fun _ ↦ -P.ω₀ • EuclideanSpace.single 0 1) (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) := by
  simp only [neg_smul]
  refine ⟨fun _ _ ↦ isUnitAttitude_zero_one, ?_, ?_, ?_⟩
  · rw [isQuatKinematicsTrajectory_iff]
    intro t _
    refine ⟨?_, ?_⟩
    · simp only [quatVecRHS_def, relAngVel_equilibrium, smul_zero, crossVec3_zero_right, add_zero]
      exact hasDerivWithinAt_const t (Set.Ici 0) 0
    · simp only [quatScalarRHS_def, relAngVel_equilibrium, inner_zero_right, mul_zero]
      exact hasDerivWithinAt_const t (Set.Ici 0) 1
  · rw [isReducedQuatTrajectory_iff]
    intro t _
    rw [reducedQuatVecRHS_equilibrium, reducedQuatScalarRHS_equilibrium]
    exact ⟨hasDerivWithinAt_const t (Set.Ici 0) 0, hasDerivWithinAt_const t (Set.Ici 0) 1⟩
  · intro t _
    refine ⟨0, hasDerivWithinAt_const t (Set.Ici 0) _, ?_⟩
    ext i
    fin_cases i <;> simp

end Papers.arxiv_2311_09691
