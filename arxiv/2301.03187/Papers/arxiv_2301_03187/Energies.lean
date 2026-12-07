module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oussama Sifour, Soulaimane Berkane, and Abdelhamid Tayebi, "Modeling of Four-Winged Micro
Ornithopters Inspired by Dragonflies", arXiv:2301.03187 (v2), https://arxiv.org/abs/2301.03187.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Data.Matrix.Basis
public import Papers.arxiv_2301_03187.Kinematics

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Kinetic and Potential Energies, Mass Matrix, and Matrix Derivatives

Formalizes Section 5.1, Appendix B, the $18 \times 18$ generalized inertia matrix
$\mathbf{C}(\mathfrak{g})$ from Section 5.3, and the $\mathrm{SO}(3)$ row-gradient
differentiation identity needed for Proposition 3 of `arXiv:2301.03187v2`:

- **Inertia parameters**: `BodyInertiaParams`, `BodyInertiaParams.totalMass`,
  `wingInertiaCOM`, `wingInertiaCOM_transpose`,
  `wingInertia_transpose_of_wingInertiaCOM_transpose`.
- **Rigid-body energies**: `bodyKineticEnergy`, `wingComPosInertial`,
  `wingAngVelInertial`, `wingComVelInertial`, `hasDerivAt_wingComPosInertial`,
  `wingKineticEnergy`, `totalKineticEnergySum`.
- **Proposition 2 & Lagrangian**: `wingInertiaBlock`, `wingInertiaMatrix`,
  `wingInertiaBlock_transpose`, `wingInertiaMatrix_transpose`, `wingVelVec`,
  `totalKineticEnergy`, `prop2_kineticEnergy`, `bodyPotentialEnergy`, `wingPotentialEnergy`,
  `totalPotentialEnergySum`, `totalPotentialEnergy`, `totalPotentialEnergy_eq_totalMass`,
  `prop2_potentialEnergy`, `lagrangian`.
- **System mass matrix & witness**: `massBlock`, `massMatrix`, `massBlock_transpose`,
  `massMatrix_transpose`, `totalKineticEnergy_eq_quadForm`, `massMatrix_posDef`,
  `massMatrix_posDef_witness`.
- **Row-gradient identity**: `matrixRowGrad`, `rowCrossGrad`, `fderiv_eq_sum_matrixRowGrad`,
  `fderiv_mul_crossProductMatrix`, `hasFDerivAt_mul_crossProductMatrix`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_03187

open Matrix
open TauCeti (crossProductMatrix)
open scoped Matrix

/-! ### 1. Rigid-Body Mass and Inertia Parameters -/

section InertiaParameters

/-- Mass, inertia, and gravity parameters of the five-body dragonfly model. -/
@[ext]
structure BodyInertiaParams where
  /-- Main body mass $m_B$. -/
  bodyMass : ℝ
  /-- Wing masses $m_i$ for $i \in \{0,1,2,3\}$. -/
  wingMass : Fin 4 → ℝ
  /-- Constant inertia matrix $J_B$ of the main body about $\mathcal{F}_B$. -/
  bodyInertia : Matrix (Fin 3) (Fin 3) ℝ
  /-- Inertia matrices $J_i$ of the wings about their joint frames $\mathcal{F}_i$. -/
  wingInertia : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ
  /-- Gravitational acceleration constant $g$. -/
  gravity : ℝ

/-- Total system mass $m := m_B + \sum_{i=0}^3 m_i$. -/
def BodyInertiaParams.totalMass (p : BodyInertiaParams) : ℝ :=
  p.bodyMass + ∑ i : Fin 4, p.wingMass i
theorem BodyInertiaParams.totalMass_def (p : BodyInertiaParams) :
    p.totalMass = p.bodyMass + ∑ i : Fin 4, p.wingMass i := by rfl
@[simp, grind =]
theorem BodyInertiaParams.totalMass_apply (p : BodyInertiaParams) :
    p.totalMass = p.bodyMass + ∑ i : Fin 4, p.wingMass i := by rfl

/-- Wing inertia tensor about its center of mass:
$J_i^{\mathrm{COM}} := J_i + m_i \hat{\kappa}_i^2$. -/
noncomputable def wingInertiaCOM (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (i : Fin 4) : Matrix (Fin 3) (Fin 3) ℝ :=
  p.wingInertia i + p.wingMass i • (crossProductMatrix ℝ (geom.kappa i)) ^ 2
theorem wingInertiaCOM_def (p : BodyInertiaParams) (geom : OrnithopterGeometry) (i : Fin 4) :
    wingInertiaCOM p geom i =
      p.wingInertia i + p.wingMass i • (crossProductMatrix ℝ (geom.kappa i)) ^ 2 := by rfl
@[simp, grind =]
theorem wingInertiaCOM_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry) (i : Fin 4)
    (a b : Fin 3) : wingInertiaCOM p geom i a b =
      (p.wingInertia i + p.wingMass i • (crossProductMatrix ℝ (geom.kappa i)) ^ 2) a b := by rfl

private lemma crossProductMatrix_sq_transpose (u : Fin 3 → ℝ) :
    ((crossProductMatrix ℝ u) ^ 2)ᵀ = (crossProductMatrix ℝ u) ^ 2 := by
  rw [pow_two, Matrix.transpose_mul, TauCeti.transpose_crossProductMatrix, neg_mul_neg]

/-- Symmetry of `wingInertiaCOM` whenever `p.wingInertia i` is symmetric. -/
theorem wingInertiaCOM_transpose (p : BodyInertiaParams) (geom : OrnithopterGeometry) (i : Fin 4)
    (hJ : (p.wingInertia i)ᵀ = p.wingInertia i) :
    (wingInertiaCOM p geom i)ᵀ = wingInertiaCOM p geom i := by
  rw [wingInertiaCOM_def, Matrix.transpose_add, Matrix.transpose_smul,
    crossProductMatrix_sq_transpose, hJ]

/-- Symmetry of `p.wingInertia i` deduced from symmetry of `wingInertiaCOM p geom i`. -/
theorem wingInertia_transpose_of_wingInertiaCOM_transpose (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (i : Fin 4)
    (hJ : (wingInertiaCOM p geom i)ᵀ = wingInertiaCOM p geom i) :
    (p.wingInertia i)ᵀ = p.wingInertia i := by
  have hsub := congrArg
    (fun M ↦ M - p.wingMass i • (crossProductMatrix ℝ (geom.kappa i)) ^ 2) hJ
  rw [wingInertiaCOM_def, Matrix.transpose_add, Matrix.transpose_smul,
    crossProductMatrix_sq_transpose] at hsub
  simpa only [add_sub_cancel_right] using hsub

end InertiaParameters

/-! ### 2. Rigid-Body Kinetic Energies -/

section RigidBodyEnergies

/-- Main-body kinetic energy $T_B := \frac{1}{2} m_B \|\dot{p}\|^2 +
\frac{1}{2} \Omega_B^\top J_B \Omega_B$. -/
noncomputable def bodyKineticEnergy (p : BodyInertiaParams) (vel : MultibodyVelocity) : ℝ :=
  (1 / 2 : ℝ) * p.bodyMass * (vel.body.linVel ⬝ᵥ vel.body.linVel) +
    (1 / 2 : ℝ) * (vel.body.angVel ⬝ᵥ (p.bodyInertia *ᵥ vel.body.angVel))
theorem bodyKineticEnergy_def (p : BodyInertiaParams) (vel : MultibodyVelocity) :
    bodyKineticEnergy p vel = (1 / 2 : ℝ) * p.bodyMass * (vel.body.linVel ⬝ᵥ vel.body.linVel) +
      (1 / 2 : ℝ) * (vel.body.angVel ⬝ᵥ (p.bodyInertia *ᵥ vel.body.angVel)) := by rfl
@[simp, grind =]
theorem bodyKineticEnergy_apply (p : BodyInertiaParams) (vel : MultibodyVelocity) :
    bodyKineticEnergy p vel = (1 / 2 : ℝ) * p.bodyMass * (vel.body.linVel ⬝ᵥ vel.body.linVel) +
      (1 / 2 : ℝ) * (vel.body.angVel ⬝ᵥ (p.bodyInertia *ᵥ vel.body.angVel)) := by rfl

/-- Inertial-frame position $\kappa_i^I := p + A_B \mu_i + A_B A_i \kappa_i$ of the `i`-th wing
center of mass. -/
def wingComPosInertial (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (i : Fin 4) :
    Fin 3 → ℝ :=
  cfg.body.position + (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.mu i +
    ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
      (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ geom.kappa i
theorem wingComPosInertial_def (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (i : Fin 4) :
    wingComPosInertial geom cfg i = cfg.body.position +
      (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.mu i +
      ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ geom.kappa i := by rfl
@[simp, grind =]
theorem wingComPosInertial_apply (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (i : Fin 4) (a : Fin 3) : wingComPosInertial geom cfg i a = (cfg.body.position +
      (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.mu i +
      ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ geom.kappa i) a := by rfl

/-- Angular velocity $\Omega_i^I := \Omega_i + A_i^\top \Omega_B$ of the `i`-th wing in
$\mathcal{F}_i$. -/
def wingAngVelInertial (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) :
    Fin 3 → ℝ :=
  vel.wings.wingAngVel i + (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ vel.body.angVel
theorem wingAngVelInertial_def (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) :
    wingAngVelInertial cfg vel i = vel.wings.wingAngVel i +
      (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ vel.body.angVel := by rfl
@[simp, grind =]
theorem wingAngVelInertial_apply (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (a : Fin 3) : wingAngVelInertial cfg vel i a = (vel.wings.wingAngVel i +
      (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ vel.body.angVel) a := by rfl

/-- Inertial velocity $\dot{\kappa}_i^I := \dot{p} + A_B \hat{\Omega}_B (\mu_i + A_i \kappa_i) +
A_B A_i \hat{\Omega}_i \kappa_i$ of the `i`-th wing center of mass. -/
noncomputable def wingComVelInertial (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (i : Fin 4) : Fin 3 → ℝ :=
  vel.body.linVel +
    ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) * crossProductMatrix ℝ vel.body.angVel) *ᵥ
      (geom.mu i + (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i) +
    ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
      (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
      crossProductMatrix ℝ (vel.wings.wingAngVel i)) *ᵥ geom.kappa i
theorem wingComVelInertial_def (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (i : Fin 4) :
    wingComVelInertial geom cfg vel i = vel.body.linVel +
      ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) * crossProductMatrix ℝ vel.body.angVel) *ᵥ
        (geom.mu i + (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i) +
      ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ (vel.wings.wingAngVel i)) *ᵥ geom.kappa i := by rfl
@[simp, grind =]
theorem wingComVelInertial_apply (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (i : Fin 4) (a : Fin 3) :
    wingComVelInertial geom cfg vel i a = (vel.body.linVel +
      ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) * crossProductMatrix ℝ vel.body.angVel) *ᵥ
        (geom.mu i + (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i) +
      ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ (vel.wings.wingAngVel i)) *ᵥ geom.kappa i) a := by rfl

/-- Exact time derivative of `wingComPosInertial` along a differentiable trajectory. -/
theorem hasDerivAt_wingComPosInertial (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) (t : ℝ)
    {AB' Ai' : Matrix (Fin 3) (Fin 3) ℝ}
    (hp : HasDerivAt (fun s ↦ (cfg s).body.position) vel.body.linVel t)
    (hAB : ∀ a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b) (AB' a b) t)
    (hΩB : Dynamics.bodyAngularVel
      ((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) AB' = vel.body.angVel)
    (hAi : ∀ a b, HasDerivAt
      (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b) (Ai' a b) t)
    (hΩi : Dynamics.bodyAngularVel
      ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) Ai' = vel.wings.wingAngVel i) :
    HasDerivAt (fun s ↦ wingComPosInertial geom (cfg s) i)
      (wingComVelInertial geom (cfg t) vel i) t := by
  let AB : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ (cfg s).body.attitude
  let Ai : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ (cfg s).wings.wing i
  have hABO : ∀ᶠ s in nhds t, AB s ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    Filter.Eventually.of_forall fun s ↦ (cfg s).body.attitude.2.1
  have hAiO : ∀ᶠ s in nhds t, Ai s ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    Filter.Eventually.of_forall fun s ↦ ((cfg s).wings.wing i).2.1
  have hμ : HasDerivAt (fun s ↦ AB s *ᵥ geom.mu i)
      ((AB t * crossProductMatrix ℝ vel.body.angVel) *ᵥ geom.mu i) t := by
    refine (Dynamics.hasDerivAt_mulVec_of_bodyAngularVel hABO hAB
      (hasDerivAt_const t (geom.mu i))).congr_deriv ?_
    rw [zero_add, hΩB, ← TauCeti.crossProductMatrix_mulVec, Matrix.mulVec_mulVec]
  have hAiκ : HasDerivAt (fun s ↦ Ai s *ᵥ geom.kappa i)
      ((Ai t * crossProductMatrix ℝ (vel.wings.wingAngVel i)) *ᵥ geom.kappa i) t := by
    refine (Dynamics.hasDerivAt_mulVec_of_bodyAngularVel hAiO hAi
      (hasDerivAt_const t (geom.kappa i))).congr_deriv ?_
    rw [zero_add, hΩi, ← TauCeti.crossProductMatrix_mulVec, Matrix.mulVec_mulVec]
  have hABAiκ : HasDerivAt (fun s ↦ (AB s * Ai s) *ᵥ geom.kappa i)
      ((AB t * crossProductMatrix ℝ vel.body.angVel) *ᵥ (Ai t *ᵥ geom.kappa i) +
        (AB t * Ai t * crossProductMatrix ℝ (vel.wings.wingAngVel i)) *ᵥ geom.kappa i) t := by
    have hcomp : (fun s ↦ (AB s * Ai s) *ᵥ geom.kappa i) =
        (fun s ↦ AB s *ᵥ (Ai s *ᵥ geom.kappa i)) := by ext s a; rw [Matrix.mulVec_mulVec]
    rw [hcomp]
    refine (Dynamics.hasDerivAt_mulVec_of_bodyAngularVel hABO hAB hAiκ).congr_deriv ?_
    rw [hΩB, ← TauCeti.crossProductMatrix_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, add_comm]
  refine (HasDerivAt.add (HasDerivAt.add hp hμ) hABAiκ).congr_deriv ?_
  rw [wingComVelInertial_def, Matrix.mulVec_add]; dsimp only [AB, Ai]; abel

/-- Kinetic energy of the `i`-th wing:
$T_i := \frac{1}{2} m_i \|\dot{\kappa}_i^I\|^2 +
\frac{1}{2} (\Omega_i^I)^\top (J_i + m_i \hat{\kappa}_i^2) \Omega_i^I$. -/
noncomputable def wingKineticEnergy (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) : ℝ :=
  (1 / 2 : ℝ) * p.wingMass i *
      (wingComVelInertial geom cfg vel i ⬝ᵥ wingComVelInertial geom cfg vel i) +
    (1 / 2 : ℝ) * (wingAngVelInertial cfg vel i ⬝ᵥ
      (wingInertiaCOM p geom i *ᵥ wingAngVelInertial cfg vel i))
theorem wingKineticEnergy_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) :
    wingKineticEnergy p geom cfg vel i = (1 / 2 : ℝ) * p.wingMass i *
        (wingComVelInertial geom cfg vel i ⬝ᵥ wingComVelInertial geom cfg vel i) +
      (1 / 2 : ℝ) * (wingAngVelInertial cfg vel i ⬝ᵥ
        (wingInertiaCOM p geom i *ᵥ wingAngVelInertial cfg vel i)) := by rfl
@[simp, grind =]
theorem wingKineticEnergy_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) :
    wingKineticEnergy p geom cfg vel i = (1 / 2 : ℝ) * p.wingMass i *
        (wingComVelInertial geom cfg vel i ⬝ᵥ wingComVelInertial geom cfg vel i) +
      (1 / 2 : ℝ) * (wingAngVelInertial cfg vel i ⬝ᵥ
        (wingInertiaCOM p geom i *ᵥ wingAngVelInertial cfg vel i)) := by rfl

/-- Total kinetic energy summed directly over the five rigid bodies:
$T = T_B + \sum_{i=0}^3 T_i$. -/
noncomputable def totalKineticEnergySum (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : ℝ :=
  bodyKineticEnergy p vel + ∑ i : Fin 4, wingKineticEnergy p geom cfg vel i
theorem totalKineticEnergySum_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    totalKineticEnergySum p geom cfg vel =
      bodyKineticEnergy p vel + ∑ i : Fin 4, wingKineticEnergy p geom cfg vel i := by rfl
@[simp, grind =]
theorem totalKineticEnergySum_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    totalKineticEnergySum p geom cfg vel =
      bodyKineticEnergy p vel + ∑ i : Fin 4, wingKineticEnergy p geom cfg vel i := by rfl

end RigidBodyEnergies

/-! ### 3. Proposition 2: Block Kinetic and Potential Energies -/

section Proposition2

/-- The $3 \times 3$ block `(r, c)` of the wing inertia matrix $\mathbf{J}_i(\mathfrak{g})$
from Proposition 2. -/
noncomputable def wingInertiaBlock (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (i : Fin 4) (r c : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  match r, c with
  | 0, 0 => ((1 / 4 : ℝ) * p.bodyMass + p.wingMass i) • 1
  | 0, 1 => -(p.wingMass i • (↑cfg.body.attitude * (crossProductMatrix ℝ (geom.mu i) +
      crossProductMatrix ℝ (↑(cfg.wings.wing i) *ᵥ geom.kappa i))))
  | 0, 2 => -(p.wingMass i •
      (↑cfg.body.attitude * ↑(cfg.wings.wing i) * crossProductMatrix ℝ (geom.kappa i)))
  | 1, 0 => p.wingMass i • ((crossProductMatrix ℝ (geom.mu i) +
      crossProductMatrix ℝ (↑(cfg.wings.wing i) *ᵥ geom.kappa i)) * (↑cfg.body.attitude)ᵀ)
  | 1, 1 => ↑(cfg.wings.wing i) * p.wingInertia i * (↑(cfg.wings.wing i))ᵀ -
      p.wingMass i • (crossProductMatrix ℝ (geom.mu i) ^ 2) +
      p.wingMass i • ((crossProductMatrix ℝ (geom.mu i))ᵀ *
        crossProductMatrix ℝ (↑(cfg.wings.wing i) *ᵥ geom.kappa i)) +
      p.wingMass i • (crossProductMatrix ℝ (↑(cfg.wings.wing i) *ᵥ geom.kappa i) *
        (crossProductMatrix ℝ (geom.mu i))ᵀ) + (1 / 4 : ℝ) • p.bodyInertia
  | 1, 2 => ↑(cfg.wings.wing i) * p.wingInertia i - p.wingMass i •
      (crossProductMatrix ℝ (geom.mu i) * ↑(cfg.wings.wing i) *
        crossProductMatrix ℝ (geom.kappa i))
  | 2, 0 => p.wingMass i • (crossProductMatrix ℝ (geom.kappa i) *
      (↑(cfg.wings.wing i))ᵀ * (↑cfg.body.attitude)ᵀ)
  | 2, 1 => p.wingInertia i * (↑(cfg.wings.wing i))ᵀ + p.wingMass i •
      ((crossProductMatrix ℝ (geom.kappa i))ᵀ * (↑(cfg.wings.wing i))ᵀ *
        crossProductMatrix ℝ (geom.mu i))
  | 2, 2 => p.wingInertia i
theorem wingInertiaBlock_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (i : Fin 4) :
    wingInertiaBlock p geom cfg i = fun r c ↦ match r, c with
      | 0, 0 => ((1 / 4 : ℝ) * p.bodyMass + p.wingMass i) • 1
      | 0, 1 => -(p.wingMass i • (↑cfg.body.attitude * (crossProductMatrix ℝ (geom.mu i) +
          crossProductMatrix ℝ (↑(cfg.wings.wing i) *ᵥ geom.kappa i))))
      | 0, 2 => -(p.wingMass i •
          (↑cfg.body.attitude * ↑(cfg.wings.wing i) * crossProductMatrix ℝ (geom.kappa i)))
      | 1, 0 => p.wingMass i • ((crossProductMatrix ℝ (geom.mu i) +
          crossProductMatrix ℝ (↑(cfg.wings.wing i) *ᵥ geom.kappa i)) * (↑cfg.body.attitude)ᵀ)
      | 1, 1 => ↑(cfg.wings.wing i) * p.wingInertia i * (↑(cfg.wings.wing i))ᵀ -
          p.wingMass i • (crossProductMatrix ℝ (geom.mu i) ^ 2) +
          p.wingMass i • ((crossProductMatrix ℝ (geom.mu i))ᵀ *
            crossProductMatrix ℝ (↑(cfg.wings.wing i) *ᵥ geom.kappa i)) +
          p.wingMass i • (crossProductMatrix ℝ (↑(cfg.wings.wing i) *ᵥ geom.kappa i) *
            (crossProductMatrix ℝ (geom.mu i))ᵀ) + (1 / 4 : ℝ) • p.bodyInertia
      | 1, 2 => ↑(cfg.wings.wing i) * p.wingInertia i - p.wingMass i •
          (crossProductMatrix ℝ (geom.mu i) * ↑(cfg.wings.wing i) *
            crossProductMatrix ℝ (geom.kappa i))
      | 2, 0 => p.wingMass i • (crossProductMatrix ℝ (geom.kappa i) *
          (↑(cfg.wings.wing i))ᵀ * (↑cfg.body.attitude)ᵀ)
      | 2, 1 => p.wingInertia i * (↑(cfg.wings.wing i))ᵀ + p.wingMass i •
          ((crossProductMatrix ℝ (geom.kappa i))ᵀ * (↑(cfg.wings.wing i))ᵀ *
            crossProductMatrix ℝ (geom.mu i))
      | 2, 2 => p.wingInertia i := by rfl
@[simp, grind =]
theorem wingInertiaBlock_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (i : Fin 4) (r c : Fin 3) :
    wingInertiaBlock p geom cfg i r c = match r, c with
      | 0, 0 => ((1 / 4 : ℝ) * p.bodyMass + p.wingMass i) • 1
      | 0, 1 => -(p.wingMass i • (↑cfg.body.attitude * (crossProductMatrix ℝ (geom.mu i) +
          crossProductMatrix ℝ (↑(cfg.wings.wing i) *ᵥ geom.kappa i))))
      | 0, 2 => -(p.wingMass i •
          (↑cfg.body.attitude * ↑(cfg.wings.wing i) * crossProductMatrix ℝ (geom.kappa i)))
      | 1, 0 => p.wingMass i • ((crossProductMatrix ℝ (geom.mu i) +
          crossProductMatrix ℝ (↑(cfg.wings.wing i) *ᵥ geom.kappa i)) * (↑cfg.body.attitude)ᵀ)
      | 1, 1 => ↑(cfg.wings.wing i) * p.wingInertia i * (↑(cfg.wings.wing i))ᵀ -
          p.wingMass i • (crossProductMatrix ℝ (geom.mu i) ^ 2) +
          p.wingMass i • ((crossProductMatrix ℝ (geom.mu i))ᵀ *
            crossProductMatrix ℝ (↑(cfg.wings.wing i) *ᵥ geom.kappa i)) +
          p.wingMass i • (crossProductMatrix ℝ (↑(cfg.wings.wing i) *ᵥ geom.kappa i) *
            (crossProductMatrix ℝ (geom.mu i))ᵀ) + (1 / 4 : ℝ) • p.bodyInertia
      | 1, 2 => ↑(cfg.wings.wing i) * p.wingInertia i - p.wingMass i •
          (crossProductMatrix ℝ (geom.mu i) * ↑(cfg.wings.wing i) *
            crossProductMatrix ℝ (geom.kappa i))
      | 2, 0 => p.wingMass i • (crossProductMatrix ℝ (geom.kappa i) *
          (↑(cfg.wings.wing i))ᵀ * (↑cfg.body.attitude)ᵀ)
      | 2, 1 => p.wingInertia i * (↑(cfg.wings.wing i))ᵀ + p.wingMass i •
          ((crossProductMatrix ℝ (geom.kappa i))ᵀ * (↑(cfg.wings.wing i))ᵀ *
            crossProductMatrix ℝ (geom.mu i))
      | 2, 2 => p.wingInertia i := by rfl

/-- Assembled $9 \times 9$ wing inertia matrix $\mathbf{J}_i(\mathfrak{g})$. -/
noncomputable def wingInertiaMatrix (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (i : Fin 4) : Matrix (Fin 9) (Fin 9) ℝ :=
  blockMat3 (wingInertiaBlock p geom cfg i)
theorem wingInertiaMatrix_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (i : Fin 4) :
    wingInertiaMatrix p geom cfg i = blockMat3 (wingInertiaBlock p geom cfg i) := by rfl
@[simp, grind =]
theorem wingInertiaMatrix_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (i : Fin 4) (r c : Fin 9) :
    wingInertiaMatrix p geom cfg i r c = blockMat3 (wingInertiaBlock p geom cfg i) r c := by rfl

/-- Block-transpose symmetry of `wingInertiaBlock` when $J_B^\top = J_B$ and $J_i^\top = J_i$. -/
theorem wingInertiaBlock_transpose (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (i : Fin 4) (hJB : p.bodyInertiaᵀ = p.bodyInertia)
    (hJ : (p.wingInertia i)ᵀ = p.wingInertia i) (r c : Fin 3) :
    wingInertiaBlock p geom cfg i c r = (wingInertiaBlock p geom cfg i r c)ᵀ := by
  fin_cases r <;> fin_cases c <;>
    simp only [wingInertiaBlock_apply, Matrix.transpose_smul, Matrix.transpose_one,
      Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_sub,
      Matrix.transpose_transpose, TauCeti.transpose_crossProductMatrix,
      crossProductMatrix_sq_transpose, hJB, hJ, Matrix.mul_assoc, neg_mul, mul_neg, neg_neg,
      smul_neg, ← neg_add, add_assoc] <;>
    abel

/-- Symmetry of the $9 \times 9$ wing inertia matrix $\mathbf{J}_i(\mathfrak{g})$. -/
theorem wingInertiaMatrix_transpose (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (i : Fin 4) (hJB : p.bodyInertiaᵀ = p.bodyInertia)
    (hJ : (p.wingInertia i)ᵀ = p.wingInertia i) :
    (wingInertiaMatrix p geom cfg i)ᵀ = wingInertiaMatrix p geom cfg i := by
  rw [wingInertiaMatrix_def, blockMat3_transpose]
  congr 1; ext r c a b
  exact congrFun₂ (wingInertiaBlock_transpose p geom cfg i hJB hJ c r).symm a b

/-- Nine-dimensional velocity vector $[\dot{p}; \Omega_B; \Omega_i] \in \mathbb{R}^9$ for wing `i`.
-/
def wingVelVec (vel : MultibodyVelocity) (i : Fin 4) : Fin 9 → ℝ :=
  blockVec3 ![vel.body.linVel, vel.body.angVel, vel.wings.wingAngVel i]
theorem wingVelVec_def (vel : MultibodyVelocity) (i : Fin 4) :
    wingVelVec vel i = blockVec3 ![vel.body.linVel, vel.body.angVel, vel.wings.wingAngVel i] := by
  rfl
@[simp, grind =]
theorem wingVelVec_apply (vel : MultibodyVelocity) (i : Fin 4) (k : Fin 9) :
    wingVelVec vel i k =
      blockVec3 ![vel.body.linVel, vel.body.angVel, vel.wings.wingAngVel i] k := by rfl

/-- Total kinetic energy in Proposition 2 block form `\label{eq:T}`:
$T(\mathfrak{g}, \xi) := \frac{1}{2} \sum_{i=0}^3
[\dot{p}; \Omega_B; \Omega_i]^\top \mathbf{J}_i(\mathfrak{g}) [\dot{p}; \Omega_B; \Omega_i]$. -/
noncomputable def totalKineticEnergy (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ i : Fin 4, wingVelVec vel i ⬝ᵥ (wingInertiaMatrix p geom cfg i *ᵥ wingVelVec vel i)
theorem totalKineticEnergy_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    totalKineticEnergy p geom cfg vel = (1 / 2 : ℝ) *
      ∑ i : Fin 4, wingVelVec vel i ⬝ᵥ (wingInertiaMatrix p geom cfg i *ᵥ wingVelVec vel i) :=
  by rfl
@[simp, grind =]
theorem totalKineticEnergy_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    totalKineticEnergy p geom cfg vel = (1 / 2 : ℝ) *
      ∑ i : Fin 4, wingVelVec vel i ⬝ᵥ (wingInertiaMatrix p geom cfg i *ᵥ wingVelVec vel i) :=
  by rfl

private lemma dotProduct_mulVec_eq (u v : Fin 3 → ℝ) (M : Matrix (Fin 3) (Fin 3) ℝ) :
    u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (Mᵀ *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private lemma mulVec_dot_mulVec (M N : Matrix (Fin 3) (Fin 3) ℝ) (u v : Fin 3 → ℝ) :
    (M *ᵥ u) ⬝ᵥ (N *ᵥ v) = u ⬝ᵥ ((Mᵀ * N) *ᵥ v) := by
  rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    dotProduct_comm, ← Matrix.mulVec_mulVec]

private lemma wingVelVec_quadForm (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) :
    wingVelVec vel i ⬝ᵥ (wingInertiaMatrix p geom cfg i *ᵥ wingVelVec vel i) =
      (1 / 4 : ℝ) * p.bodyMass * (vel.body.linVel ⬝ᵥ vel.body.linVel) +
        (1 / 4 : ℝ) * (vel.body.angVel ⬝ᵥ (p.bodyInertia *ᵥ vel.body.angVel)) +
        2 * wingKineticEnergy p geom cfg vel i := by
  set AB : Matrix (Fin 3) (Fin 3) ℝ := (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)
  set Ai : Matrix (Fin 3) (Fin 3) ℝ := (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)
  set μhat := crossProductMatrix ℝ (geom.mu i)
  set κhat := crossProductMatrix ℝ (geom.kappa i)
  set Aκhat := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
  let X := AB * (μhat + Aκhat); let Y := AB * Ai * κhat
  set p' := vel.body.linVel; set ΩB := vel.body.angVel; set Ωi := vel.wings.wingAngVel i
  set m := p.wingMass i; set Ji := p.wingInertia i
  have hAB : ABᵀ * AB = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp cfg.body.attitude.2.1
  have hAi : Aiᵀ * Ai = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp (cfg.wings.wing i).2.1
  have hμT : μhatᵀ = -μhat := TauCeti.transpose_crossProductMatrix _
  have hκT : κhatᵀ = -κhat := TauCeti.transpose_crossProductMatrix _
  have hAκT : Aκhatᵀ = -Aκhat := TauCeti.transpose_crossProductMatrix _
  have hAκ : Aκhat = Ai * κhat * Aiᵀ :=
    (Dynamics.crossProductMatrix_conj_of_mem_specialOrthogonalGroup
      (cfg.wings.wing i).2 (geom.kappa i)).symm
  have hAκsq : Aκhat ^ 2 = Ai * κhat ^ 2 * Aiᵀ := by
    rw [pow_two, hAκ]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Aiᵀ, hAi, Matrix.one_mul, ← Matrix.mul_assoc κhat, ← pow_two,
      ← Matrix.mul_assoc]
  have hXT : Xᵀ = -((μhat + Aκhat) * ABᵀ) := by
    simp only [X, Matrix.transpose_mul, Matrix.transpose_add, hμT, hAκT, ← neg_add, neg_mul]
  have hYT : Yᵀ = -(κhat * Aiᵀ * ABᵀ) := by
    simp only [Y, Matrix.transpose_mul, hκT, neg_mul, Matrix.mul_assoc]
  have hXTX : Xᵀ * X = -(μhat + Aκhat) ^ 2 := by
    rw [hXT, neg_mul, pow_two]; dsimp only [X]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ABᵀ, hAB, Matrix.one_mul]
  have hYTY : Yᵀ * Y = -(κhat ^ 2) := by
    rw [hYT, neg_mul, pow_two]; dsimp only [Y]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ABᵀ, hAB, Matrix.one_mul, ← Matrix.mul_assoc Aiᵀ, hAi, Matrix.one_mul]
  have hXTY : Xᵀ * Y = -(μhat * Ai * κhat + Ai * κhat ^ 2) := by
    rw [hXT, neg_mul]; dsimp only [Y]; simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ABᵀ, hAB, Matrix.one_mul, Matrix.add_mul, hAκ]
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Aiᵀ, hAi, Matrix.one_mul, ← pow_two]
  have hv_eq : wingComVelInertial geom cfg vel i = p' - X *ᵥ ΩB - Y *ᵥ Ωi := by
    rw [wingComVelInertial_def]
    have h1 : (AB * crossProductMatrix ℝ ΩB) *ᵥ (geom.mu i + Ai *ᵥ geom.kappa i) = -(X *ᵥ ΩB) := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec,
        crossProduct_anticomm, ← TauCeti.crossProductMatrix_mulVec, map_add, Matrix.mulVec_neg]
    have h2 : (AB * Ai * crossProductMatrix ℝ Ωi) *ᵥ geom.kappa i = -(Y *ᵥ Ωi) := by
      rw [← Matrix.mulVec_mulVec, TauCeti.crossProductMatrix_mulVec, crossProduct_anticomm,
        ← TauCeti.crossProductMatrix_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    rw [h1, h2, ← sub_eq_add_neg, ← sub_eq_add_neg]
  have hT_trans : m * (wingComVelInertial geom cfg vel i ⬝ᵥ wingComVelInertial geom cfg vel i) =
      m * (p' ⬝ᵥ p') - 2 * m * (p' ⬝ᵥ (X *ᵥ ΩB)) - 2 * m * (p' ⬝ᵥ (Y *ᵥ Ωi)) +
        m * (ΩB ⬝ᵥ ((Xᵀ * X) *ᵥ ΩB)) + m * (Ωi ⬝ᵥ ((Yᵀ * Y) *ᵥ Ωi)) +
        2 * m * (ΩB ⬝ᵥ ((Xᵀ * Y) *ᵥ Ωi)) := by
    rw [hv_eq]
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (X *ᵥ ΩB) p',
      dotProduct_comm (Y *ᵥ Ωi) p', dotProduct_comm (Y *ᵥ Ωi) (X *ᵥ ΩB), mulVec_dot_mulVec]
    ring
  have hT_rot : wingAngVelInertial cfg vel i ⬝ᵥ
        (wingInertiaCOM p geom i *ᵥ wingAngVelInertial cfg vel i) =
      Ωi ⬝ᵥ (Ji *ᵥ Ωi) + Ωi ⬝ᵥ ((Ji * Aiᵀ) *ᵥ ΩB) + ΩB ⬝ᵥ ((Ai * Ji) *ᵥ Ωi) +
        ΩB ⬝ᵥ ((Ai * Ji * Aiᵀ) *ᵥ ΩB) + m * (Ωi ⬝ᵥ ((κhat ^ 2) *ᵥ Ωi)) +
        2 * m * (ΩB ⬝ᵥ ((Ai * κhat ^ 2) *ᵥ Ωi)) + m * (ΩB ⬝ᵥ ((Ai * κhat ^ 2 * Aiᵀ) *ᵥ ΩB)) := by
    rw [wingAngVelInertial_def, wingInertiaCOM_def]
    have h1 : (Aiᵀ *ᵥ ΩB) ⬝ᵥ (Ji *ᵥ Ωi) = ΩB ⬝ᵥ ((Ai * Ji) *ᵥ Ωi) := by
      rw [mulVec_dot_mulVec, Matrix.transpose_transpose]
    have h2 : (Aiᵀ *ᵥ ΩB) ⬝ᵥ (Ji *ᵥ (Aiᵀ *ᵥ ΩB)) = ΩB ⬝ᵥ ((Ai * Ji * Aiᵀ) *ᵥ ΩB) := by
      rw [← Matrix.mulVec_mulVec, mulVec_dot_mulVec, Matrix.transpose_transpose]
    have h3 : Ωi ⬝ᵥ ((κhat ^ 2) *ᵥ (Aiᵀ *ᵥ ΩB)) = ΩB ⬝ᵥ ((Ai * κhat ^ 2) *ᵥ Ωi) := by
      rw [dotProduct_mulVec_eq, crossProductMatrix_sq_transpose, mulVec_dot_mulVec,
        Matrix.transpose_transpose]
    have h4 : (Aiᵀ *ᵥ ΩB) ⬝ᵥ ((κhat ^ 2) *ᵥ Ωi) = ΩB ⬝ᵥ ((Ai * κhat ^ 2) *ᵥ Ωi) := by
      rw [mulVec_dot_mulVec, Matrix.transpose_transpose]
    have h5 : (Aiᵀ *ᵥ ΩB) ⬝ᵥ ((κhat ^ 2) *ᵥ (Aiᵀ *ᵥ ΩB)) =
        ΩB ⬝ᵥ ((Ai * κhat ^ 2 * Aiᵀ) *ᵥ ΩB) := by
      rw [← Matrix.mulVec_mulVec, mulVec_dot_mulVec, Matrix.transpose_transpose]
    simp only [Matrix.add_mulVec, Matrix.mulVec_add, Matrix.smul_mulVec, add_dotProduct,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    rw [h1, h2, h3, h4, h5, ← Matrix.mulVec_mulVec (M := Ji)]; ring
  have hXp : ΩB ⬝ᵥ (((μhat + Aκhat) * ABᵀ) *ᵥ p') = -(p' ⬝ᵥ (X *ᵥ ΩB)) := by
    rw [dotProduct_mulVec_eq, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.transpose_add, hμT, hAκT, ← neg_add, Matrix.mul_neg, Matrix.neg_mulVec,
      dotProduct_neg, dotProduct_comm]
  have hYp : Ωi ⬝ᵥ ((κhat * Aiᵀ * ABᵀ) *ᵥ p') = -(p' ⬝ᵥ (Y *ᵥ Ωi)) := by
    rw [dotProduct_mulVec_eq, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, hκT, Matrix.mul_neg,
      Matrix.mul_neg, Matrix.neg_mulVec, dotProduct_neg, dotProduct_comm, ← Matrix.mul_assoc,
      dotProduct_comm _ p']
  have hB11 : -(ΩB ⬝ᵥ ((μhat ^ 2) *ᵥ ΩB)) + ΩB ⬝ᵥ ((μhatᵀ * Aκhat) *ᵥ ΩB) +
      ΩB ⬝ᵥ ((Aκhat * μhatᵀ) *ᵥ ΩB) =
      ΩB ⬝ᵥ ((Xᵀ * X) *ᵥ ΩB) + ΩB ⬝ᵥ ((Ai * κhat ^ 2 * Aiᵀ) *ᵥ ΩB) := by
    have hexp : -(μhat ^ 2) + μhatᵀ * Aκhat + Aκhat * μhatᵀ =
        -(μhat + Aκhat) ^ 2 + Aκhat ^ 2 := by
      rw [pow_two, pow_two, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hμT, neg_mul, mul_neg,
        ← pow_two, ← pow_two]; abel
    rw [← dotProduct_neg, ← Matrix.neg_mulVec, ← dotProduct_add, ← Matrix.add_mulVec,
      ← dotProduct_add, ← Matrix.add_mulVec, hexp, Matrix.add_mulVec, dotProduct_add, ← hXTX,
      ← hAκsq]
  have h21 : Ωi ⬝ᵥ ((κhatᵀ * Aiᵀ * μhat) *ᵥ ΩB) = -(ΩB ⬝ᵥ ((μhat * Ai * κhat) *ᵥ Ωi)) := by
    rw [dotProduct_mulVec_eq, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_transpose, hμT, neg_mul, Matrix.mul_assoc,
      Matrix.neg_mulVec, dotProduct_neg]
  rw [wingVelVec_def, wingInertiaMatrix_def, blockMat3_mulVec, dotProduct_blockVec3,
    wingKineticEnergy_def]
  simp only [Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, wingInertiaBlock_apply, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_sub,
    dotProduct_smul, dotProduct_neg, smul_eq_mul]
  dsimp only [X, Y] at hXp hYp hT_trans ⊢
  rw [hXp, hYp, h21, show 2 * ((1 / 2 : ℝ) * m * (wingComVelInertial geom cfg vel i ⬝ᵥ
      wingComVelInertial geom cfg vel i) + (1 / 2 : ℝ) * (wingAngVelInertial cfg vel i ⬝ᵥ
      (wingInertiaCOM p geom i *ᵥ wingAngVelInertial cfg vel i))) =
      m * (wingComVelInertial geom cfg vel i ⬝ᵥ wingComVelInertial geom cfg vel i) +
      wingAngVelInertial cfg vel i ⬝ᵥ
        (wingInertiaCOM p geom i *ᵥ wingAngVelInertial cfg vel i) by ring,
    hT_trans, hT_rot, hYTY, hXTY, Matrix.neg_mulVec, dotProduct_neg, Matrix.neg_mulVec,
    Matrix.add_mulVec, dotProduct_neg, dotProduct_add]
  linear_combination m * hB11

/-- **Proposition 2 (Kinetic energy)** `\label{prop2}`, `\label{eq:T}`: the direct rigid-body
kinetic energy sum `totalKineticEnergySum` equals the block quadratic form `totalKineticEnergy`. -/
theorem prop2_kineticEnergy (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    totalKineticEnergySum p geom cfg vel = totalKineticEnergy p geom cfg vel := by
  rw [totalKineticEnergy_def, totalKineticEnergySum_def, bodyKineticEnergy_def]
  simp_rw [wingVelVec_quadForm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- Gravitational potential energy of the main body: $U_B := -m_B g e_3^\top p$. -/
def bodyPotentialEnergy (p : BodyInertiaParams) (cfg : MultibodyConfig) : ℝ :=
  -p.bodyMass * p.gravity * (stdBasis3 2 ⬝ᵥ cfg.body.position)
theorem bodyPotentialEnergy_def (p : BodyInertiaParams) (cfg : MultibodyConfig) :
    bodyPotentialEnergy p cfg = -p.bodyMass * p.gravity * (stdBasis3 2 ⬝ᵥ cfg.body.position) :=
  by rfl
@[simp, grind =]
theorem bodyPotentialEnergy_apply (p : BodyInertiaParams) (cfg : MultibodyConfig) :
    bodyPotentialEnergy p cfg = -p.bodyMass * p.gravity * (stdBasis3 2 ⬝ᵥ cfg.body.position) :=
  by rfl

/-- Gravitational potential energy of the `i`-th wing:
$U_i := -m_i g e_3^\top (p + A_B (\mu_i + A_i \kappa_i))$. -/
def wingPotentialEnergy (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (i : Fin 4) : ℝ :=
  -p.wingMass i * p.gravity * (stdBasis3 2 ⬝ᵥ wingComPosInertial geom cfg i)
theorem wingPotentialEnergy_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (i : Fin 4) :
    wingPotentialEnergy p geom cfg i =
      -p.wingMass i * p.gravity * (stdBasis3 2 ⬝ᵥ wingComPosInertial geom cfg i) := by rfl
@[simp, grind =]
theorem wingPotentialEnergy_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (i : Fin 4) :
    wingPotentialEnergy p geom cfg i =
      -p.wingMass i * p.gravity * (stdBasis3 2 ⬝ᵥ wingComPosInertial geom cfg i) := by rfl

/-- Total potential energy summed over the main body and four wings:
$U = U_B + \sum_{i=0}^3 U_i$. -/
def totalPotentialEnergySum (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) : ℝ :=
  bodyPotentialEnergy p cfg + ∑ i : Fin 4, wingPotentialEnergy p geom cfg i
theorem totalPotentialEnergySum_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) :
    totalPotentialEnergySum p geom cfg =
      bodyPotentialEnergy p cfg + ∑ i : Fin 4, wingPotentialEnergy p geom cfg i := by rfl
@[simp, grind =]
theorem totalPotentialEnergySum_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) :
    totalPotentialEnergySum p geom cfg =
      bodyPotentialEnergy p cfg + ∑ i : Fin 4, wingPotentialEnergy p geom cfg i := by rfl

/-- Total gravitational potential energy in Proposition 2 form `\label{eq:U}`:
$U(\mathfrak{g}) = -\sum_{i \in \{B,0,1,2,3\}} m_i g e_3^\top (p + A_B (\mu_i + A_i \kappa_i))$.
-/
def totalPotentialEnergy (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) : ℝ :=
  -(p.bodyMass * p.gravity * (stdBasis3 2 ⬝ᵥ cfg.body.position) +
    ∑ i : Fin 4, p.wingMass i * p.gravity *
      (stdBasis3 2 ⬝ᵥ (cfg.body.position + (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        (geom.mu i + (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i))))
theorem totalPotentialEnergy_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) :
    totalPotentialEnergy p geom cfg =
      -(p.bodyMass * p.gravity * (stdBasis3 2 ⬝ᵥ cfg.body.position) +
        ∑ i : Fin 4, p.wingMass i * p.gravity *
          (stdBasis3 2 ⬝ᵥ (cfg.body.position + (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            (geom.mu i + (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i)))) :=
  by rfl
@[simp, grind =]
theorem totalPotentialEnergy_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) :
    totalPotentialEnergy p geom cfg =
      -(p.bodyMass * p.gravity * (stdBasis3 2 ⬝ᵥ cfg.body.position) +
        ∑ i : Fin 4, p.wingMass i * p.gravity *
          (stdBasis3 2 ⬝ᵥ (cfg.body.position + (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            (geom.mu i + (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i)))) :=
  by rfl

/-- Grouping the translational potential term by `p.totalMass`. -/
theorem totalPotentialEnergy_eq_totalMass (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) :
    totalPotentialEnergy p geom cfg =
      -p.totalMass * p.gravity * (stdBasis3 2 ⬝ᵥ cfg.body.position) -
        ∑ i : Fin 4, p.wingMass i * p.gravity *
          (stdBasis3 2 ⬝ᵥ ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
            (geom.mu i + (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i))) := by
  rw [totalPotentialEnergy_def, BodyInertiaParams.totalMass_def]
  simp only [dotProduct_add, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]; ring

/-- **Proposition 2 (Potential energy)** `\label{prop2}`, `\label{eq:U}`:
`totalPotentialEnergySum` equals `totalPotentialEnergy`. -/
theorem prop2_potentialEnergy (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) :
    totalPotentialEnergySum p geom cfg = totalPotentialEnergy p geom cfg := by
  rw [totalPotentialEnergySum_def, bodyPotentialEnergy_def, totalPotentialEnergy_def]
  simp only [wingPotentialEnergy_def, wingComPosInertial_def, Matrix.mulVec_add,
    Matrix.mulVec_mulVec, add_assoc, neg_mul, Finset.sum_neg_distrib]; ring

/-- System Lagrangian $L(\mathfrak{g}, \xi) := T(\mathfrak{g}, \xi) - U(\mathfrak{g})$. -/
noncomputable def lagrangian (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : ℝ :=
  totalKineticEnergy p geom cfg vel - totalPotentialEnergy p geom cfg
theorem lagrangian_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    lagrangian p geom cfg vel =
      totalKineticEnergy p geom cfg vel - totalPotentialEnergy p geom cfg := by rfl
@[simp, grind =]
theorem lagrangian_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    lagrangian p geom cfg vel =
      totalKineticEnergy p geom cfg vel - totalPotentialEnergy p geom cfg := by rfl

end Proposition2

/-! ### 4. System Mass Matrix `C(g)` (`18 × 18`) and Positive Definiteness -/

section MassMatrix

/-- The $3 \times 3$ block `(r, c)` of the $18 \times 18$ generalized inertia matrix
$\mathbf{C}(\mathfrak{g})$ (`\label{eq28}`, lines 359–365). -/
noncomputable def massBlock (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (r c : Fin 6) : Matrix (Fin 3) (Fin 3) ℝ :=
  match r, c with
  | 0, 0 => p.totalMass • 1
  | 0, 1 => ∑ i : Fin 4, wingInertiaBlock p geom cfg i 0 1
  | 1, 0 => ∑ i : Fin 4, wingInertiaBlock p geom cfg i 1 0
  | 1, 1 => ∑ i : Fin 4, wingInertiaBlock p geom cfg i 1 1
  | 0, ⟨k + 2, _⟩ => wingInertiaBlock p geom cfg ⟨k, by omega⟩ 0 2
  | 1, ⟨k + 2, _⟩ => wingInertiaBlock p geom cfg ⟨k, by omega⟩ 1 2
  | ⟨k + 2, _⟩, 0 => wingInertiaBlock p geom cfg ⟨k, by omega⟩ 2 0
  | ⟨k + 2, _⟩, 1 => wingInertiaBlock p geom cfg ⟨k, by omega⟩ 2 1
  | ⟨j + 2, _⟩, ⟨k + 2, _⟩ =>
      if j = k then wingInertiaBlock p geom cfg ⟨k, by omega⟩ 2 2 else 0
theorem massBlock_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) :
    massBlock p geom cfg = fun r c ↦ match r, c with
      | 0, 0 => p.totalMass • 1
      | 0, 1 => ∑ i : Fin 4, wingInertiaBlock p geom cfg i 0 1
      | 1, 0 => ∑ i : Fin 4, wingInertiaBlock p geom cfg i 1 0
      | 1, 1 => ∑ i : Fin 4, wingInertiaBlock p geom cfg i 1 1
      | 0, ⟨k + 2, _⟩ => wingInertiaBlock p geom cfg ⟨k, by omega⟩ 0 2
      | 1, ⟨k + 2, _⟩ => wingInertiaBlock p geom cfg ⟨k, by omega⟩ 1 2
      | ⟨k + 2, _⟩, 0 => wingInertiaBlock p geom cfg ⟨k, by omega⟩ 2 0
      | ⟨k + 2, _⟩, 1 => wingInertiaBlock p geom cfg ⟨k, by omega⟩ 2 1
      | ⟨j + 2, _⟩, ⟨k + 2, _⟩ =>
          if j = k then wingInertiaBlock p geom cfg ⟨k, by omega⟩ 2 2 else 0 := by rfl
@[simp, grind =]
theorem massBlock_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (r c : Fin 6) :
    massBlock p geom cfg r c = match r, c with
      | 0, 0 => p.totalMass • 1
      | 0, 1 => ∑ i : Fin 4, wingInertiaBlock p geom cfg i 0 1
      | 1, 0 => ∑ i : Fin 4, wingInertiaBlock p geom cfg i 1 0
      | 1, 1 => ∑ i : Fin 4, wingInertiaBlock p geom cfg i 1 1
      | 0, ⟨k + 2, _⟩ => wingInertiaBlock p geom cfg ⟨k, by omega⟩ 0 2
      | 1, ⟨k + 2, _⟩ => wingInertiaBlock p geom cfg ⟨k, by omega⟩ 1 2
      | ⟨k + 2, _⟩, 0 => wingInertiaBlock p geom cfg ⟨k, by omega⟩ 2 0
      | ⟨k + 2, _⟩, 1 => wingInertiaBlock p geom cfg ⟨k, by omega⟩ 2 1
      | ⟨j + 2, _⟩, ⟨k + 2, _⟩ =>
          if j = k then wingInertiaBlock p geom cfg ⟨k, by omega⟩ 2 2 else 0 := by rfl

/-- Assembled $18 \times 18$ system mass matrix $\mathbf{C}(\mathfrak{g})$. -/
noncomputable def massMatrix (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) : Matrix (Fin 18) (Fin 18) ℝ :=
  blockMat3 (massBlock p geom cfg)
theorem massMatrix_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) :
    massMatrix p geom cfg = blockMat3 (massBlock p geom cfg) := by rfl
@[simp, grind =]
theorem massMatrix_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (r c : Fin 18) :
    massMatrix p geom cfg r c = blockMat3 (massBlock p geom cfg) r c := by rfl

/-- Block-transpose symmetry of `massBlock` when $J_B^\top = J_B$ and $J_i^\top = J_i$. -/
theorem massBlock_transpose (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (hJB : p.bodyInertiaᵀ = p.bodyInertia)
    (hJ : ∀ i, (p.wingInertia i)ᵀ = p.wingInertia i) (r c : Fin 6) :
    massBlock p geom cfg c r = (massBlock p geom cfg r c)ᵀ := by
  fin_cases r <;> fin_cases c <;>
    simp only [massBlock_apply, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.transpose_smul, Matrix.transpose_one, Matrix.transpose_sum, ↓reduceIte]
  all_goals first
    | exact Finset.sum_congr rfl fun i _ ↦ wingInertiaBlock_transpose p geom cfg i hJB (hJ i) _ _
    | exact wingInertiaBlock_transpose p geom cfg _ hJB (hJ _) _ _
    | exact Matrix.transpose_zero.symm

/-- Symmetry of the $18 \times 18$ system mass matrix $\mathbf{C}(\mathfrak{g})$. -/
theorem massMatrix_transpose (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (hJB : p.bodyInertiaᵀ = p.bodyInertia)
    (hJ : ∀ i, (p.wingInertia i)ᵀ = p.wingInertia i) :
    (massMatrix p geom cfg)ᵀ = massMatrix p geom cfg := by
  rw [massMatrix_def, blockMat3_transpose]
  congr 1; ext r c a b
  exact congrFun₂ (massBlock_transpose p geom cfg hJB hJ c r).symm a b

/-- Equivalence between `totalKineticEnergy` and the $18$-dimensional quadratic form
$\frac{1}{2} \xi^\top \mathbf{C}(\mathfrak{g}) \xi$. -/
theorem totalKineticEnergy_eq_quadForm (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    totalKineticEnergy p geom cfg vel =
      (1 / 2 : ℝ) * (vel.toVec ⬝ᵥ (massMatrix p geom cfg *ᵥ vel.toVec)) := by
  have hwing : ∀ i : Fin 4,
      wingVelVec vel i ⬝ᵥ (wingInertiaMatrix p geom cfg i *ᵥ wingVelVec vel i) =
        ∑ r : Fin 3, ![vel.body.linVel, vel.body.angVel, vel.wings.wingAngVel i] r ⬝ᵥ
          (∑ c : Fin 3, wingInertiaBlock p geom cfg i r c *ᵥ
            ![vel.body.linVel, vel.body.angVel, vel.wings.wingAngVel i] c) := fun i ↦ by
    rw [wingVelVec_def, wingInertiaMatrix_def, blockMat3_mulVec, dotProduct_blockVec3]
  rw [totalKineticEnergy_def, vel.toVec_eq_blockVec3, vel.toBlocks_def, massMatrix_def,
    blockMat3_mulVec, dotProduct_blockVec3]
  congr 1
  simp_rw [hwing]
  simp only [Fin.sum_univ_three, Fin.sum_univ_four, Fin.sum_univ_six, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    massBlock_apply, wingInertiaBlock_apply, BodyInertiaParams.totalMass_apply,
    Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec,
    dotProduct_zero, add_zero, dotProduct_add, dotProduct_smul, dotProduct_neg, smul_eq_mul,
    Fin.reduceFinMk, ↓reduceIte, Nat.reduceEqDiff]
  ring

/-- **Positive definiteness of the system mass matrix $\mathbf{C}(\mathfrak{g})$**: for strictly
positive body and wing masses and positive-definite $J_B$ and $J_i^{\mathrm{COM}}$,
$\mathbf{C}(\mathfrak{g})$ is positive definite for every configuration $\mathfrak{g}$. -/
theorem massMatrix_posDef (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (hmB : 0 < p.bodyMass) (hm : ∀ i, 0 < p.wingMass i)
    (hJB : p.bodyInertia.PosDef) (hJ : ∀ i, (wingInertiaCOM p geom i).PosDef) :
    (massMatrix p geom cfg).PosDef := by
  have hJBs : p.bodyInertiaᵀ = p.bodyInertia := hJB.isHermitian.eq
  have hJs : ∀ i, (p.wingInertia i)ᵀ = p.wingInertia i := fun i ↦
    wingInertia_transpose_of_wingInertiaCOM_transpose p geom i (hJ i).isHermitian.eq
  rw [massMatrix_def]
  refine blockMat3_posDef_of_quadForm (massBlock_transpose p geom cfg hJBs hJs) fun v hv ↦ ?_
  let vel : MultibodyVelocity :=
    { body := { linVel := v 0, angVel := v 1 }
      wings := { wingAngVel := fun i ↦ v ⟨i.val + 2, by omega⟩ } }
  have hv_blocks : vel.toBlocks = v := by ext r a; fin_cases r <;> rfl
  have hsum : ∑ r : Fin 6, v r ⬝ᵥ (∑ c : Fin 6, massBlock p geom cfg r c *ᵥ v c) =
      p.bodyMass * (v 0 ⬝ᵥ v 0) + v 1 ⬝ᵥ (p.bodyInertia *ᵥ v 1) +
        ∑ i : Fin 4, (p.wingMass i * (wingComVelInertial geom cfg vel i ⬝ᵥ
          wingComVelInertial geom cfg vel i) + wingAngVelInertial cfg vel i ⬝ᵥ
            (wingInertiaCOM p geom i *ᵥ wingAngVelInertial cfg vel i)) := by
    calc ∑ r : Fin 6, v r ⬝ᵥ (∑ c : Fin 6, massBlock p geom cfg r c *ᵥ v c)
        = vel.toVec ⬝ᵥ (massMatrix p geom cfg *ᵥ vel.toVec) := by
          rw [vel.toVec_eq_blockVec3, hv_blocks, massMatrix_def, blockMat3_mulVec,
            dotProduct_blockVec3]
      _ = 2 * totalKineticEnergy p geom cfg vel := by rw [totalKineticEnergy_eq_quadForm]; ring
      _ = 2 * totalKineticEnergySum p geom cfg vel := by rw [prop2_kineticEnergy]
      _ = _ := by
          rw [totalKineticEnergySum_def, bodyKineticEnergy_def]
          simp only [wingKineticEnergy_def, Finset.mul_sum, mul_add]; ring_nf; abel
  have hlin_nn : 0 ≤ v 0 ⬝ᵥ v 0 := Fintype.sum_nonneg fun a ↦ mul_self_nonneg _
  have hang_nn : 0 ≤ v 1 ⬝ᵥ (p.bodyInertia *ᵥ v 1) := by
    simpa only [star_trivial] using hJB.posSemidef.dotProduct_mulVec_nonneg (v 1)
  have hw_nn : ∀ i : Fin 4, 0 ≤ p.wingMass i * (wingComVelInertial geom cfg vel i ⬝ᵥ
      wingComVelInertial geom cfg vel i) + wingAngVelInertial cfg vel i ⬝ᵥ
        (wingInertiaCOM p geom i *ᵥ wingAngVelInertial cfg vel i) := fun i ↦
    add_nonneg (mul_nonneg (hm i).le (Fintype.sum_nonneg fun a ↦ mul_self_nonneg _))
      (by simpa only [star_trivial] using
        (hJ i).posSemidef.dotProduct_mulVec_nonneg (wingAngVelInertial cfg vel i))
  have htotal_nn : 0 ≤ ∑ i : Fin 4, (p.wingMass i * (wingComVelInertial geom cfg vel i ⬝ᵥ
      wingComVelInertial geom cfg vel i) + wingAngVelInertial cfg vel i ⬝ᵥ
        (wingInertiaCOM p geom i *ᵥ wingAngVelInertial cfg vel i)) :=
    Finset.sum_nonneg fun i _ ↦ hw_nn i
  rw [hsum]
  by_cases hv0 : v 0 = 0
  · by_cases hv1 : v 1 = 0
    · have hex : ∃ i0 : Fin 4, v ⟨i0.val + 2, by omega⟩ ≠ 0 := by
        by_contra! hw
        refine hv (funext fun r ↦ ?_)
        fin_cases r <;> first
          | exact hv0 | exact hv1 | exact hw 0 | exact hw 1 | exact hw 2 | exact hw 3
      rcases hex with ⟨i0, hne⟩
      have hω : wingAngVelInertial cfg vel i0 ≠ 0 := fun h0 ↦ hne <| by
        have h0' : vel.wings.wingAngVel i0 +
            (cfg.wings.wing i0 : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ v 1 = 0 := by
          simpa only [wingAngVelInertial_def, vel] using h0
        rwa [hv1, Matrix.mulVec_zero, add_zero] at h0'
      have hpk : 0 < wingAngVelInertial cfg vel i0 ⬝ᵥ
          (wingInertiaCOM p geom i0 *ᵥ wingAngVelInertial cfg vel i0) := by
        simpa only [star_trivial] using (hJ i0).dotProduct_mulVec_pos hω
      have hterm : 0 < p.wingMass i0 * (wingComVelInertial geom cfg vel i0 ⬝ᵥ
          wingComVelInertial geom cfg vel i0) + wingAngVelInertial cfg vel i0 ⬝ᵥ
            (wingInertiaCOM p geom i0 *ᵥ wingAngVelInertial cfg vel i0) :=
        add_pos_of_nonneg_of_pos
          (mul_nonneg (hm i0).le (Fintype.sum_nonneg fun a ↦ mul_self_nonneg _)) hpk
      have hle : p.wingMass i0 * (wingComVelInertial geom cfg vel i0 ⬝ᵥ
          wingComVelInertial geom cfg vel i0) + wingAngVelInertial cfg vel i0 ⬝ᵥ
            (wingInertiaCOM p geom i0 *ᵥ wingAngVelInertial cfg vel i0) ≤
          ∑ i : Fin 4, (p.wingMass i * (wingComVelInertial geom cfg vel i ⬝ᵥ
            wingComVelInertial geom cfg vel i) + wingAngVelInertial cfg vel i ⬝ᵥ
              (wingInertiaCOM p geom i *ᵥ wingAngVelInertial cfg vel i)) :=
        Finset.single_le_sum (fun i _ ↦ hw_nn i) (Finset.mem_univ i0)
      linarith [mul_nonneg hmB.le hlin_nn]
    · have hp1 : 0 < v 1 ⬝ᵥ (p.bodyInertia *ᵥ v 1) := by
        simpa only [star_trivial] using hJB.dotProduct_mulVec_pos hv1
      linarith [mul_nonneg hmB.le hlin_nn]
  · have h0 : 0 < v 0 ⬝ᵥ v 0 :=
      lt_of_le_of_ne hlin_nn (Ne.symm (dotProduct_self_eq_zero.not.mpr hv0))
    linarith [mul_pos hmB h0]

end MassMatrix

/-! ### 5. Matrix Row-Gradient Cross-Product Identity -/

section MatrixRowGradient

/-- The `j`-th row gradient $\frac{\partial F}{\partial a_j} \in \mathbb{R}^3$ of a scalar
function $F : \mathbb{R}^{3 \times 3} \to \mathbb{R}$ at $A$. -/
noncomputable def matrixRowGrad (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) : Fin 3 → ℝ :=
  fun k ↦ fderiv ℝ F A (Matrix.single j k 1)
theorem matrixRowGrad_def (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    matrixRowGrad F A j = fun k ↦ fderiv ℝ F A (Matrix.single j k 1) := by rfl
@[simp, grind =]
theorem matrixRowGrad_apply (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (j k : Fin 3) :
    matrixRowGrad F A j k = fderiv ℝ F A (Matrix.single j k 1) := by rfl

/-- Sum of cross products of the rows of $A$ with the row gradients of $F$:
$\sum_{j=0}^2 \hat{a}_j \frac{\partial F}{\partial a_j}$, where $a_j = A^\top e_j$. -/
noncomputable def rowCrossGrad (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ :=
  ∑ j : Fin 3, (Aᵀ *ᵥ stdBasis3 j) ⨯₃ matrixRowGrad F A j
theorem rowCrossGrad_def (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    rowCrossGrad F A = ∑ j : Fin 3, (Aᵀ *ᵥ stdBasis3 j) ⨯₃ matrixRowGrad F A j := by rfl
@[simp, grind =]
theorem rowCrossGrad_apply (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (a : Fin 3) :
    rowCrossGrad F A a = (∑ j : Fin 3, (Aᵀ *ᵥ stdBasis3 j) ⨯₃ matrixRowGrad F A j) a := by rfl

/-- Expansion of `fderiv ℝ F A X` in terms of the row gradients `matrixRowGrad F A j`. -/
theorem fderiv_eq_sum_matrixRowGrad (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (A X : Matrix (Fin 3) (Fin 3) ℝ) :
    fderiv ℝ F A X = ∑ j : Fin 3, ∑ k : Fin 3, X j k * matrixRowGrad F A j k := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single X]
  simp_rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hsingle : Matrix.single j k (X j k) = X j k • Matrix.single j k (1 : ℝ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [hsingle, ContinuousLinearMap.map_smul, smul_eq_mul, matrixRowGrad_apply]

/-- **Matrix row-gradient cross-product identity**:
$D_A F(A \hat{\eta}) = -\left(\sum_{j=0}^2 \hat{a}_j \frac{\partial F}{\partial a_j}\right)^\top
\eta$, where $a_j = A^\top e_j$ is the `j`-th row of $A$. -/
theorem fderiv_mul_crossProductMatrix (F : Matrix (Fin 3) (Fin 3) ℝ → ℝ)
    (A : Matrix (Fin 3) (Fin 3) ℝ) (η : Fin 3 → ℝ) :
    fderiv ℝ F A (A * crossProductMatrix ℝ η) = -(rowCrossGrad F A ⬝ᵥ η) := by
  rw [fderiv_eq_sum_matrixRowGrad, rowCrossGrad_def, sum_dotProduct, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrow : ∀ m : Fin 3, (Aᵀ *ᵥ stdBasis3 j) m = A j m := fun m ↦ by
    simp [Matrix.mulVec, dotProduct, stdBasis3_apply, Pi.single_apply]
  simp [Fin.sum_univ_three, Matrix.mul_apply, TauCeti.crossProductMatrix_apply, dotProduct,
    cross_apply, hrow]
  ring

/-- Variant of `fderiv_mul_crossProductMatrix` stated with an explicit `HasFDerivAt F f' A`. -/
theorem hasFDerivAt_mul_crossProductMatrix {F : Matrix (Fin 3) (Fin 3) ℝ → ℝ}
    {f' : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ} {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hF : HasFDerivAt F f' A) (η : Fin 3 → ℝ) :
    f' (A * crossProductMatrix ℝ η) = -(rowCrossGrad F A ⬝ᵥ η) := by
  rw [← hF.fderiv]; exact fderiv_mul_crossProductMatrix F A η

end MatrixRowGradient

/-! ### 6. Non-Triviality Witness -/

section Witnesses

/-- Positive-definiteness witness for the $18 \times 18$ system mass matrix `massMatrix`
instantiated with dragonfly-scale positive masses and inertias and a non-identity multibody
configuration. -/
theorem massMatrix_posDef_witness :
    let geom : OrnithopterGeometry :=
      { mu := ![![0.00271, 0.0038, 0], ![0.00271, -0.0038, 0],
                ![-0.00271, 0.0038, 0], ![-0.00271, -0.0038, 0]]
        kappa := ![![0.007978, 0.004975, 0], ![0.007978, -0.004975, 0],
                   ![0.001175, 0.00589, 0], ![0.001175, -0.00589, 0]]
        wingLength := ![0.0185, 0.0185, 0.025, 0.025] }
    let wingMass : Fin 4 → ℝ := ![1.9069e-6, 1.9069e-6, 2.3126e-6, 2.3126e-6]
    let jCom : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
      ![Matrix.diagonal ![0.2303e-3, 0.1731e-3, 0.4034e-3],
        Matrix.diagonal ![0.2303e-3, 0.1731e-3, 0.4034e-3],
        Matrix.diagonal ![0.4164e-3, 0.0326e-3, 0.4489e-3],
        Matrix.diagonal ![0.4164e-3, 0.0326e-3, 0.4489e-3]]
    let p : BodyInertiaParams :=
      { bodyMass := 5.4483e-5
        wingMass := wingMass
        bodyInertia := Matrix.diagonal ![0.0109e-8, 0.2847e-8, 0.2847e-8]
        wingInertia := fun i ↦ jCom i - wingMass i • (crossProductMatrix ℝ (geom.kappa i)) ^ 2
        gravity := 9.81 }
    let cfg : MultibodyConfig :=
      { body :=
          { position := ![1, -2, 3]
            attitude := ⟨Dynamics.rotMatZ (Real.pi / 4),
              Dynamics.rotMatZ_mem_specialOrthogonalGroup _⟩ }
        wings :=
          { wing := ![wingAttitude 0 0 (Real.pi / 3) 0 0, wingAttitude 1 0 (Real.pi / 4) 0 0,
                      wingAttitude 2 0 (Real.pi / 6) 0 0, wingAttitude 3 0 (Real.pi / 3) 0 0] } }
    (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) ≠ 1 ∧ (massMatrix p geom cfg).PosDef := by
  intro geom wingMass jCom p cfg
  refine ⟨fun h ↦ ?_, massMatrix_posDef p geom cfg (by norm_num [p]) ?_ ?_ ?_⟩
  · have h00 := congrFun₂ h 0 0
    simp [cfg, Dynamics.rotMatZ_apply] at h00
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · intro i; fin_cases i <;> norm_num [p, wingMass]
  · refine Matrix.PosDef.diagonal fun k ↦ ?_; fin_cases k <;> norm_num
  · intro i
    have hcom : wingInertiaCOM p geom i = jCom i := by
      rw [wingInertiaCOM_def]; dsimp only [p]; exact sub_add_cancel _ _
    rw [hcom]
    fin_cases i <;> refine Matrix.PosDef.diagonal fun k ↦ ?_ <;> fin_cases k <;> norm_num

end Witnesses

end Papers.arxiv_2301_03187
