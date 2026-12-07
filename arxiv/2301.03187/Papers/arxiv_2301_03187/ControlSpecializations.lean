module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oussama Sifour, Soulaimane Berkane, and Abdelhamid Tayebi, "Modeling of Four-Winged Micro
Ornithopters Inspired by Dragonflies", arXiv:2301.03187 (v2), https://arxiv.org/abs/2301.03187.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_03187.ControlModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Control Model Specializations and Dragonfly Witness

Formalizes the physical specializations and non-identity dragonfly witness of Sections 6.2 and 7
(`arXiv:2301.03187v2`, lines 601, 667–668) under standard Lean axioms:

- **Rigid-body massless-wing limit**: `rigidBodyReduction_of_zero_wingInertia` showing that
  vanishing wing masses and inertias eliminate $F_B, F_w, \Gamma_B, \Gamma_w$ identically.
- **Harmonic body-pitch specialization**: `bodyPitchAngAccel`,
  `bodyPitchAngVelVec`, `bodyPitchAngAccelVec`, `hasDerivAt_bodyPitchAngVelVec`, and
  `bodyPitchTrajectory_controlModel`.
- **Well-posedness & non-identity witness**: `exists_accel_solving_fullModel_phys` and
  `controlModel_nonidentity_witness`.
-/

public section

namespace Papers.arxiv_2301_03187

open Matrix
open TauCeti (crossProductMatrix)
open scoped Matrix

/-! ### 1. Rigid-Body Limit, Section 7 Pitch Specialization, and Non-Identity Witness -/

section SpecializationsAndWitness

/-- **Rigid-body flying limit (`main.tex`, line 601)**: when wing masses and inertias vanish
($m_i = 0$, $J_i = 0$), all wing and body inertial coupling forces and torques vanish identically
and the control-oriented model reduces to the classical rigid-body Newton–Euler equations. -/
theorem rigidBodyReduction_of_zero_wingInertia (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity)
    (hm : ∀ i, p.wingMass i = 0) (hJ : ∀ i, p.wingInertia i = 0) :
    p.totalMass = p.bodyMass ∧
      controlBodyInertialForce p geom cfg vel vel' = 0 ∧
      controlWingInertialForce p geom cfg vel vel' = 0 ∧
      controlBodyInertialTorque p geom cfg vel vel' = 0 ∧
      controlWingInertialTorque p geom cfg vel vel' = 0 ∧
      physControlBodyInertialTorque p geom cfg vel vel' = 0 ∧
      physControlWingInertialTorque p geom cfg vel vel' = 0 ∧
      ((reducedMassMat p geom cfg *ᵥ vel'.body.toVec +
          reducedDampingMat p geom cfg vel *ᵥ vel.body.toVec +
          reducedWingBiasVec p geom cfg vel.wings vel'.wings =
          reducedAeroVec aero w geom cfg vel) ↔
        (p.bodyMass • vel'.body.linVel = (p.bodyMass * p.gravity) • stdBasis3 2 +
            controlAeroForce aero w geom cfg vel ∧
          p.bodyInertia *ᵥ vel'.body.angVel =
            -(crossProductMatrix ℝ vel.body.angVel *ᵥ (p.bodyInertia *ᵥ vel.body.angVel)) +
            controlAeroTorque aero w geom cfg vel)) := by
  have hm_tot : p.totalMass = p.bodyMass := by simp [hm]
  have hFB : controlBodyInertialForce p geom cfg vel vel' = 0 := by
    simp [controlBodyInertialForce_def, hm]
  have hFw : controlWingInertialForce p geom cfg vel vel' = 0 := by
    simp [controlWingInertialForce_def, hm]
  have hGB : controlBodyInertialTorque p geom cfg vel vel' = 0 := by
    simp [controlBodyInertialTorque_def, hm, hJ]
  have hGw : controlWingInertialTorque p geom cfg vel vel' = 0 := by
    simp [controlWingInertialTorque_def, hm, hJ]
  have hGBP : physControlBodyInertialTorque p geom cfg vel vel' = 0 := by
    simp [physControlBodyInertialTorque_def, hm, hJ]
  have hGwP : physControlWingInertialTorque p geom cfg vel vel' = 0 := by
    simp [physControlWingInertialTorque_def, hm, hJ]
  refine ⟨hm_tot, hFB, hFw, hGB, hGw, hGBP, hGwP, ?_⟩
  rw [reducedModel_iff_controlModel, hm_tot, hFB, hFw, hGB, hGw]
  simp only [add_zero]

/-- Harmonic body-pitch angular acceleration $\ddot{\Phi}_B(t) =
-4\pi^2 f^2 \Phi_{B_m} \cos(2\pi f t + \Phi_{B_a})$ (`\label{sec7}`, lines 667–668). -/
noncomputable def bodyPitchAngAccel (f ΦBm ΦBa t : ℝ) : ℝ :=
  -(4 * Real.pi ^ 2 * f ^ 2 * ΦBm * Real.cos (2 * Real.pi * f * t + ΦBa))
theorem bodyPitchAngAccel_def : bodyPitchAngAccel = fun f ΦBm ΦBa t ↦
    -(4 * Real.pi ^ 2 * f ^ 2 * ΦBm * Real.cos (2 * Real.pi * f * t + ΦBa)) := by rfl
@[simp, grind =] theorem bodyPitchAngAccel_apply (f ΦBm ΦBa t : ℝ) :
    bodyPitchAngAccel f ΦBm ΦBa t =
      -(4 * Real.pi ^ 2 * f ^ 2 * ΦBm * Real.cos (2 * Real.pi * f * t + ΦBa)) := by rfl

/-- Harmonic body-pitch angular velocity vector $\Omega_B(t) = [0, \dot{\Phi}_B(t), 0]^\top$. -/
noncomputable def bodyPitchAngVelVec (f ΦBm ΦBa t : ℝ) : Fin 3 → ℝ :=
  ![0, -(2 * Real.pi * f * ΦBm * Real.sin (2 * Real.pi * f * t + ΦBa)), 0]
theorem bodyPitchAngVelVec_def : bodyPitchAngVelVec = fun f ΦBm ΦBa t ↦
    ![0, -(2 * Real.pi * f * ΦBm * Real.sin (2 * Real.pi * f * t + ΦBa)), 0] := by rfl
@[simp, grind =] theorem bodyPitchAngVelVec_apply (f ΦBm ΦBa t : ℝ) (k : Fin 3) :
    bodyPitchAngVelVec f ΦBm ΦBa t k =
      (![0, -(2 * Real.pi * f * ΦBm * Real.sin (2 * Real.pi * f * t + ΦBa)), 0] : Fin 3 → ℝ) k :=
  by rfl

/-- Harmonic body-pitch angular acceleration vector $\dot{\Omega}_B(t) =
[0, \ddot{\Phi}_B(t), 0]^\top$. -/
noncomputable def bodyPitchAngAccelVec (f ΦBm ΦBa t : ℝ) : Fin 3 → ℝ :=
  ![0, bodyPitchAngAccel f ΦBm ΦBa t, 0]
theorem bodyPitchAngAccelVec_def : bodyPitchAngAccelVec = fun f ΦBm ΦBa t ↦
    ![0, bodyPitchAngAccel f ΦBm ΦBa t, 0] := by rfl
@[simp, grind =] theorem bodyPitchAngAccelVec_apply (f ΦBm ΦBa t : ℝ) (k : Fin 3) :
    bodyPitchAngAccelVec f ΦBm ΦBa t k =
      (![0, bodyPitchAngAccel f ΦBm ΦBa t, 0] : Fin 3 → ℝ) k := by rfl

/-- Exact time derivative $\frac{d}{dt}\Omega_B(t) = \dot{\Omega}_B(t)$ for the harmonic
body-pitch trajectory of Section 7. -/
theorem hasDerivAt_bodyPitchAngVelVec (f ΦBm ΦBa t : ℝ) :
    HasDerivAt (bodyPitchAngVelVec f ΦBm ΦBa) (bodyPitchAngAccelVec f ΦBm ΦBa t) t := by
  rw [hasDerivAt_pi]
  intro k
  fin_cases k
  · simpa [bodyPitchAngVelVec_apply, bodyPitchAngAccelVec_apply] using hasDerivAt_const t (0 : ℝ)
  · have hu : HasDerivAt (fun s ↦ 2 * Real.pi * f * s + ΦBa) (2 * Real.pi * f) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi * f)).add_const ΦBa
    have hs :
        HasDerivAt (fun x ↦ -(2 * Real.pi * f * ΦBm * Real.sin (2 * Real.pi * f * x + ΦBa)))
          (-(4 * Real.pi ^ 2 * f ^ 2 * ΦBm * Real.cos (2 * Real.pi * f * t + ΦBa))) t := by
      simpa [neg_mul] using
        (((Real.hasDerivAt_sin _).comp t hu).const_mul (-(2 * Real.pi * f * ΦBm))).congr_deriv
          (show -(2 * Real.pi * f * ΦBm) *
              (Real.cos (2 * Real.pi * f * t + ΦBa) * (2 * Real.pi * f)) =
              -(4 * Real.pi ^ 2 * f ^ 2 * ΦBm * Real.cos (2 * Real.pi * f * t + ΦBa))
            by ring)
    simpa [bodyPitchAngVelVec_apply, bodyPitchAngAccelVec_apply, bodyPitchAngAccel_apply] using hs
  · simpa [bodyPitchAngVelVec_apply, bodyPitchAngAccelVec_apply] using hasDerivAt_const t (0 : ℝ)

/-- **Section 7 prescribed body-pitch translational acceleration (`main.tex`, line 668)**:
substituting $A_B(t) = \mathrm{rotMatY}(\Phi_B(t))$, $\Omega_B(t) = [0, \dot{\Phi}_B(t), 0]^\top$,
and $\dot{\Omega}_B(t) = [0, \ddot{\Phi}_B(t), 0]^\top$ into the third equation of `\label{eq32}`
expresses $m \dot{v}(t)$ explicitly in terms of gravitational, aerodynamic, body-pitch, and
wing-flapping forces. -/
theorem bodyPitchTrajectory_controlModel (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (pos v : ℝ → Fin 3 → ℝ) (wings : ℝ → WingsAttitude)
    (velW velW' : ℝ → WingsVelocity) (f ΦBm ΦBa ΦB0 : ℝ) (v' : Fin 3 → ℝ) (τ : Fin 12 → ℝ)
    (t : ℝ)
    (hfull :
      let cfg : MultibodyConfig :=
        { body := { position := pos t, attitude := bodyPitchAttitude f ΦBm ΦBa ΦB0 t }
          wings := wings t }
      let vel : MultibodyVelocity :=
        { body := { linVel := v t, angVel := bodyPitchAngVelVec f ΦBm ΦBa t }
          wings := velW t }
      let vel' : MultibodyVelocity :=
        { body := { linVel := v', angVel := bodyPitchAngAccelVec f ΦBm ΦBa t }
          wings := velW' t }
      massMatrix p geom cfg *ᵥ vel'.toVec + dampingMat p geom cfg vel *ᵥ vel.toVec =
        aeroForceVec aero w geom cfg vel + torqueInputMatrix cfg *ᵥ τ +
          gravityForceVec p geom cfg) :
    let cfg : MultibodyConfig :=
      { body := { position := pos t, attitude := bodyPitchAttitude f ΦBm ΦBa ΦB0 t }
        wings := wings t }
    let vel : MultibodyVelocity :=
      { body := { linVel := v t, angVel := bodyPitchAngVelVec f ΦBm ΦBa t }
        wings := velW t }
    let vel' : MultibodyVelocity :=
      { body := { linVel := v', angVel := bodyPitchAngAccelVec f ΦBm ΦBa t }
        wings := velW' t }
    Dynamics.bodyAngularVel (bodyPitchAttitude f ΦBm ΦBa ΦB0 t : Matrix (Fin 3) (Fin 3) ℝ)
        (Dynamics.matrixEntryDeriv
          (fun s ↦ (bodyPitchAttitude f ΦBm ΦBa ΦB0 s : Matrix (Fin 3) (Fin 3) ℝ)) t) =
        bodyPitchAngVelVec f ΦBm ΦBa t ∧
      p.totalMass • v' = (p.totalMass * p.gravity) • stdBasis3 2 +
        controlAeroForce aero w geom cfg vel +
        controlBodyInertialForce p geom cfg vel vel' +
        controlWingInertialForce p geom cfg vel vel' := by
  intro cfg vel vel'
  refine ⟨bodyAngularVel_bodyPitchAttitude_matrixEntryDeriv f ΦBm ΦBa ΦB0 t, ?_⟩
  exact (fullModel_implies_controlModel p geom aero w cfg vel vel' τ hfull).1

/-- **Existence of acceleration solving the physical 18-DOF and control models**: for strictly
positive body and wing masses and positive-definite $J_B$ and $J_i^{\mathrm{COM}}$, any
configuration, velocity, and torque admit a unique acceleration `vel'` solving the physical 18-DOF
model and hence `physControlModel`. -/
theorem exists_accel_solving_fullModel_phys (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (τ : Fin 12 → ℝ)
    (hmB : 0 < p.bodyMass) (hm : ∀ i, 0 < p.wingMass i)
    (hJB : p.bodyInertia.PosDef) (hJ : ∀ i, (wingInertiaCOM p geom i).PosDef) :
    ∃ vel' : MultibodyVelocity,
      (massMatrix p geom cfg *ᵥ vel'.toVec + dampingMat p geom cfg vel *ᵥ vel.toVec =
        aeroForceVecPhys aero w geom cfg vel + torqueInputMatrixPhys cfg *ᵥ τ +
          gravityForceVec p geom cfg) ∧
      (p.totalMass • vel'.body.linVel = (p.totalMass * p.gravity) • stdBasis3 2 +
          controlAeroForce aero w geom cfg vel +
          controlBodyInertialForce p geom cfg vel vel' +
          controlWingInertialForce p geom cfg vel vel' ∧
        p.bodyInertia *ᵥ vel'.body.angVel =
          -(crossProductMatrix ℝ vel.body.angVel *ᵥ (p.bodyInertia *ᵥ vel.body.angVel)) +
          controlAeroTorque aero w geom cfg vel +
          physControlBodyInertialTorque p geom cfg vel vel' +
          physControlWingInertialTorque p geom cfg vel vel') := by
  let M := massMatrix p geom cfg
  have hPD := massMatrix_posDef p geom cfg hmB hm hJB hJ
  have hinj : Function.Injective (Matrix.mulVecLin M) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    by_contra hx0
    have hpos := hPD.dotProduct_mulVec_pos hx0
    change 0 < x ⬝ᵥ (Matrix.mulVecLin M x) at hpos
    rw [hx, dotProduct_zero] at hpos
    exact lt_irrefl 0 hpos
  have hsurj : Function.Surjective (Matrix.mulVecLin M) :=
    LinearMap.injective_iff_surjective.mp hinj
  let rhs : Fin 18 → ℝ :=
    (aeroForceVecPhys aero w geom cfg vel + torqueInputMatrixPhys cfg *ᵥ τ +
      gravityForceVec p geom cfg) - dampingMat p geom cfg vel *ᵥ vel.toVec
  obtain ⟨a, ha⟩ := hsurj rhs
  let vel' : MultibodyVelocity := MultibodyVelocity.equivVec.symm a
  have ha_eq : vel'.toVec = a := MultibodyVelocity.equivVec.apply_symm_apply a
  have hfull : massMatrix p geom cfg *ᵥ vel'.toVec + dampingMat p geom cfg vel *ᵥ vel.toVec =
      aeroForceVecPhys aero w geom cfg vel + torqueInputMatrixPhys cfg *ᵥ τ +
        gravityForceVec p geom cfg := by
    rw [ha_eq]
    change Matrix.mulVecLin M a + _ = _
    rw [ha]
    dsimp only [rhs]
    abel
  exact ⟨vel', hfull, physFullModel_implies_physControlModel p geom aero w cfg vel vel' τ hfull⟩

/-- **Joint non-identity dragonfly witness for `\label{eq32}`**: on `dragonflyInertiaParams`,
`dragonflyGeometry`, `dragonflyAeroLaw`, `dragonflyWingContour`, non-identity body/wing
$\mathrm{SO}(3)$ attitudes, and nonzero angular velocities, there exists a dynamic acceleration
`vel'` solving both the physical 18-DOF system and the physical control-oriented 6-DOF system. -/
theorem controlModel_nonidentity_witness :
    let cfg : MultibodyConfig :=
      { body :=
          { position := ![0, 0, 2]
            attitude := ⟨Dynamics.rotMatZ (Real.pi / 4),
              Dynamics.rotMatZ_mem_specialOrthogonalGroup _⟩ }
        wings :=
          { wing := ![wingAttitude 0 0 (Real.pi / 3) 0 0, wingAttitude 1 0 (Real.pi / 4) 0 0,
                      wingAttitude 2 0 (Real.pi / 6) 0 0, wingAttitude 3 0 (Real.pi / 3) 0 0] } }
    let vel : MultibodyVelocity :=
      { body := { linVel := ![1, 0, 0], angVel := ![0.5, -0.3, 0.7] }
        wings := { wingAngVel := ![![10, 0, 0], ![-10, 0, 0], ![8, 0, 0], ![-8, 0, 0]] } }
    (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧
      (cfg.wings.wing 0 : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧
      ∃ vel' : MultibodyVelocity,
        (massMatrix dragonflyInertiaParams dragonflyGeometry cfg *ᵥ vel'.toVec +
          dampingMat dragonflyInertiaParams dragonflyGeometry cfg vel *ᵥ vel.toVec =
          aeroForceVecPhys dragonflyAeroLaw dragonflyWingContour dragonflyGeometry cfg vel +
            torqueInputMatrixPhys cfg *ᵥ 0 +
            gravityForceVec dragonflyInertiaParams dragonflyGeometry cfg) ∧
        (dragonflyInertiaParams.totalMass • vel'.body.linVel =
            (dragonflyInertiaParams.totalMass * dragonflyInertiaParams.gravity) • stdBasis3 2 +
            controlAeroForce dragonflyAeroLaw dragonflyWingContour dragonflyGeometry cfg vel +
            controlBodyInertialForce dragonflyInertiaParams dragonflyGeometry cfg vel vel' +
            controlWingInertialForce dragonflyInertiaParams dragonflyGeometry cfg vel vel' ∧
          dragonflyInertiaParams.bodyInertia *ᵥ vel'.body.angVel =
            -(crossProductMatrix ℝ vel.body.angVel *ᵥ
              (dragonflyInertiaParams.bodyInertia *ᵥ vel.body.angVel)) +
            controlAeroTorque dragonflyAeroLaw dragonflyWingContour dragonflyGeometry cfg vel +
            physControlBodyInertialTorque dragonflyInertiaParams dragonflyGeometry cfg vel vel' +
            physControlWingInertialTorque
              dragonflyInertiaParams dragonflyGeometry cfg vel vel') := by
  intro cfg vel
  have hAB : (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 := fun h ↦ by
    have h00 := congrFun₂ h 0 0
    simp [cfg, Dynamics.rotMatZ_apply] at h00
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  exact ⟨hAB, wingAttitude_nonidentity_witness, exists_accel_solving_fullModel_phys
    dragonflyInertiaParams dragonflyGeometry dragonflyAeroLaw dragonflyWingContour cfg vel 0
    dragonflyInertiaParams_bodyMass_pos dragonflyInertiaParams_wingMass_pos
    dragonflyInertiaParams_bodyInertia_posDef dragonflyInertiaParams_wingInertiaCOM_posDef⟩

end SpecializationsAndWitness

end Papers.arxiv_2301_03187
