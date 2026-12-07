module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oussama Sifour, Soulaimane Berkane, and Abdelhamid Tayebi, "Modeling of Four-Winged Micro
Ornithopters Inspired by Dragonflies", arXiv:2301.03187 (v2), https://arxiv.org/abs/2301.03187.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2301_03187.ReducedModelPhys

/-!
# Control-Oriented Aerodynamic and Inertial Forces and Torques

Defines the control-oriented aerodynamic and inertial forces and torques from Section 6.2
(`\label{eq32}`, lines 589–602) and Appendix F (`\label{apen5}`, lines 1044–1089) of
`arXiv:2301.03187v2`, together with the physical body/wing torque decomposition arising from
`ReducedModelPhys`:

- **Control forces**: `controlAeroForce` ($F_c$),
  `controlBodyInertialForce` ($F_B$), and `controlWingInertialForce` ($F_w$, restoring the omitted
  body attitude $A_B$ in the second and third summands).
- **$K$-eliminated control torques**: `controlAeroTorque` ($\Gamma_c$),
  `controlBodyInertialTorque` ($\Gamma_B^{\mathrm{elim}}$), and `controlWingInertialTorque`
  ($\Gamma_w^{\mathrm{elim}}$).
- **Physical control torques**: `physControlBodyInertialTorque` ($\Gamma_B^{\mathrm{phys}}$) and
  `physControlWingInertialTorque` ($\Gamma_w^{\mathrm{phys}}$).

See `ControlModel` for the equivalence proofs connecting these operators to `\label{eq31}`, and
`ReducedModelPhys`, and `Errata` for formal counterexamples to the misprinted expressions in
`main.tex` (`\label{eq32}` line 597 and `\label{apen5}` lines 1059–1085).
-/

public section

namespace Papers.arxiv_2301_03187

open Matrix
open TauCeti (crossProductMatrix)
open scoped Matrix

/-! ### 1. Control-Oriented Aerodynamic and Inertial Forces and Torques -/

section ControlForcesAndTorques

/-- Control-input aerodynamic force $F_c = \sum_{i=0}^3 A_B A_i F_i$ in $\mathcal{F}_I$. -/
noncomputable def controlAeroForce (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) : Fin 3 → ℝ :=
  ∑ i : Fin 4, ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
    (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ wingAeroForce aero (w i) geom cfg vel i
theorem controlAeroForce_def (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    controlAeroForce aero w geom cfg vel =
      ∑ i : Fin 4, ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
          wingAeroForce aero (w i) geom cfg vel i := by rfl
@[simp, grind =] theorem controlAeroForce_apply (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (a : Fin 3) :
    controlAeroForce aero w geom cfg vel a =
      (∑ i : Fin 4, ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
          wingAeroForce aero (w i) geom cfg vel i) a := by rfl

/-- Inertial force due to body rotational motion:
$F_B = \sum_i (m_i A_B (\hat{\mu}_i + \widehat{A_i\kappa_i})\dot{\Omega}_B +
m_i A_B \hat{\Omega}_B (\hat{\mu}_i + \widehat{A_i\kappa_i})\Omega_B)$. -/
noncomputable def controlBodyInertialForce (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) : Fin 3 → ℝ :=
  let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
  let ΩBh := crossProductMatrix ℝ vel.body.angVel
  ∑ i : Fin 4,
    let lev := crossProductMatrix ℝ (geom.mu i) +
      crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i)
    p.wingMass i • ((AB * lev) *ᵥ vel'.body.angVel) +
      p.wingMass i • ((AB * ΩBh * lev) *ᵥ vel.body.angVel)
theorem controlBodyInertialForce_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) :
    controlBodyInertialForce p geom cfg vel vel' =
      (let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let ΩBh := crossProductMatrix ℝ vel.body.angVel
      ∑ i : Fin 4,
        let lev := crossProductMatrix ℝ (geom.mu i) +
          crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i)
        p.wingMass i • ((AB * lev) *ᵥ vel'.body.angVel) +
          p.wingMass i • ((AB * ΩBh * lev) *ᵥ vel.body.angVel)) := by rfl
@[simp, grind =] theorem controlBodyInertialForce_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity)
    (a : Fin 3) :
    controlBodyInertialForce p geom cfg vel vel' a =
      (let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let ΩBh := crossProductMatrix ℝ vel.body.angVel
      ∑ i : Fin 4,
        let lev := crossProductMatrix ℝ (geom.mu i) +
          crossProductMatrix ℝ ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ geom.kappa i)
        p.wingMass i • ((AB * lev) *ᵥ vel'.body.angVel) +
          p.wingMass i • ((AB * ΩBh * lev) *ᵥ vel.body.angVel)) a := by rfl

/-- Inertial force due to wing flapping motion (`\label{apen5}`, restoring missing $A_B$):
$F_w = \sum_i (2 m_i A_B \hat{\Omega}_B A_i \hat{\kappa}_i \Omega_i +
m_i A_B A_i \hat{\kappa}_i \dot{\Omega}_i + m_i A_B A_i \hat{\Omega}_i \hat{\kappa}_i \Omega_i)$.
-/
noncomputable def controlWingInertialForce (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) : Fin 3 → ℝ :=
  let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
  let ΩBh := crossProductMatrix ℝ vel.body.angVel
  ∑ i : Fin 4,
    let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
    let κh := crossProductMatrix ℝ (geom.kappa i)
    let Ωih := crossProductMatrix ℝ (vel.wings.wingAngVel i)
    ((2 : ℝ) * p.wingMass i) • ((AB * ΩBh * Ai * κh) *ᵥ vel.wings.wingAngVel i) +
      p.wingMass i • ((AB * Ai * κh) *ᵥ vel'.wings.wingAngVel i) +
      p.wingMass i • ((AB * Ai * Ωih * κh) *ᵥ vel.wings.wingAngVel i)
theorem controlWingInertialForce_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) :
    controlWingInertialForce p geom cfg vel vel' =
      (let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let ΩBh := crossProductMatrix ℝ vel.body.angVel
      ∑ i : Fin 4,
        let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
        let κh := crossProductMatrix ℝ (geom.kappa i)
        let Ωih := crossProductMatrix ℝ (vel.wings.wingAngVel i)
        ((2 : ℝ) * p.wingMass i) • ((AB * ΩBh * Ai * κh) *ᵥ vel.wings.wingAngVel i) +
          p.wingMass i • ((AB * Ai * κh) *ᵥ vel'.wings.wingAngVel i) +
          p.wingMass i • ((AB * Ai * Ωih * κh) *ᵥ vel.wings.wingAngVel i)) := by rfl
@[simp, grind =] theorem controlWingInertialForce_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity)
    (a : Fin 3) :
    controlWingInertialForce p geom cfg vel vel' a =
      (let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let ΩBh := crossProductMatrix ℝ vel.body.angVel
      ∑ i : Fin 4,
        let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
        let κh := crossProductMatrix ℝ (geom.kappa i)
        let Ωih := crossProductMatrix ℝ (vel.wings.wingAngVel i)
        ((2 : ℝ) * p.wingMass i) • ((AB * ΩBh * Ai * κh) *ᵥ vel.wings.wingAngVel i) +
          p.wingMass i • ((AB * Ai * κh) *ᵥ vel'.wings.wingAngVel i) +
          p.wingMass i • ((AB * Ai * Ωih * κh) *ᵥ vel.wings.wingAngVel i)) a := by rfl

/-- Control-input aerodynamic torque $\Gamma_c = \sum_{i=0}^3 (\hat{\mu}_i A_i F_i + A_i M_i)$
in $\mathcal{F}_B$. -/
noncomputable def controlAeroTorque (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) : Fin 3 → ℝ :=
  ∑ i : Fin 4,
    let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
    (crossProductMatrix ℝ (geom.mu i) * Ai) *ᵥ wingAeroForce aero (w i) geom cfg vel i +
      Ai *ᵥ wingAeroTorque aero (w i) geom cfg vel i
theorem controlAeroTorque_def (aero : WingAeroLaw) (w : Fin 4 → WingPolynomialContour)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    controlAeroTorque aero w geom cfg vel =
      ∑ i : Fin 4,
        let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
        (crossProductMatrix ℝ (geom.mu i) * Ai) *ᵥ wingAeroForce aero (w i) geom cfg vel i +
          Ai *ᵥ wingAeroTorque aero (w i) geom cfg vel i := by rfl
@[simp, grind =] theorem controlAeroTorque_apply (aero : WingAeroLaw)
    (w : Fin 4 → WingPolynomialContour) (geom : OrnithopterGeometry) (cfg : MultibodyConfig)
    (vel : MultibodyVelocity) (a : Fin 3) :
    controlAeroTorque aero w geom cfg vel a =
      (∑ i : Fin 4,
        let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
        (crossProductMatrix ℝ (geom.mu i) * Ai) *ᵥ wingAeroForce aero (w i) geom cfg vel i +
          Ai *ᵥ wingAeroTorque aero (w i) geom cfg vel i) a := by rfl

/-- Exact $K$-eliminated body-motion and gravitational inertial torque $\Gamma_B^{\mathrm{elim}}$
corresponding to `\label{eq32}` and Appendix F. -/
noncomputable def controlBodyInertialTorque (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) :
    Fin 3 → ℝ :=
  let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
  let ΩB := vel.body.angVel
  let ΩBh := crossProductMatrix ℝ ΩB
  let e3 := stdBasis3 2;
  -(∑ i : Fin 4,
      let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
      (p.wingMass i • ((μh + (2 : ℝ) • Aκh) * ABᵀ)) *ᵥ vel'.body.linVel) -
    (∑ i : Fin 4,
      let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
      (p.wingMass i • (μhᵀ * μh) + (2 : ℝ) • (Ai * p.wingInertia i * Aiᵀ) +
        p.wingMass i • (μhᵀ * Aκh + (2 : ℝ) • (Aκhᵀ * μh))) *ᵥ vel'.body.angVel) -
    (∑ i : Fin 4,
      let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let Ji := p.wingInertia i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let κh := crossProductMatrix ℝ (geom.kappa i)
      let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
      (ΩBh * (Ai * Ji * Aiᵀ + p.wingMass i • (μhᵀ * μh) +
          p.wingMass i • (μhᵀ * Aκh + Aκh * μhᵀ)) -
        Ai * crossProductMatrix ℝ (Ji *ᵥ (Aiᵀ *ᵥ ΩB)) * Aiᵀ -
        p.wingMass i • (Ai * κh * Aiᵀ * ΩBh * μh)) *ᵥ ΩB) +
    (∑ i : Fin 4,
      let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
      (p.wingMass i * p.gravity) • ((μh + (2 : ℝ) • Aκh) *ᵥ (ABᵀ *ᵥ e3)))
theorem controlBodyInertialTorque_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) :
    controlBodyInertialTorque p geom cfg vel vel' =
      (let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let ΩB := vel.body.angVel
      let ΩBh := crossProductMatrix ℝ ΩB
      let e3 := stdBasis3 2;
      -(∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (p.wingMass i • ((μh + (2 : ℝ) • Aκh) * ABᵀ)) *ᵥ vel'.body.linVel) -
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (p.wingMass i • (μhᵀ * μh) + (2 : ℝ) • (Ai * p.wingInertia i * Aiᵀ) +
            p.wingMass i • (μhᵀ * Aκh + (2 : ℝ) • (Aκhᵀ * μh))) *ᵥ vel'.body.angVel) -
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let Ji := p.wingInertia i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let κh := crossProductMatrix ℝ (geom.kappa i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (ΩBh * (Ai * Ji * Aiᵀ + p.wingMass i • (μhᵀ * μh) +
              p.wingMass i • (μhᵀ * Aκh + Aκh * μhᵀ)) -
            Ai * crossProductMatrix ℝ (Ji *ᵥ (Aiᵀ *ᵥ ΩB)) * Aiᵀ -
            p.wingMass i • (Ai * κh * Aiᵀ * ΩBh * μh)) *ᵥ ΩB) +
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (p.wingMass i * p.gravity) • ((μh + (2 : ℝ) • Aκh) *ᵥ (ABᵀ *ᵥ e3)))) := by rfl
@[simp, grind =] theorem controlBodyInertialTorque_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity)
    (a : Fin 3) :
    controlBodyInertialTorque p geom cfg vel vel' a =
      (let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let ΩB := vel.body.angVel
      let ΩBh := crossProductMatrix ℝ ΩB
      let e3 := stdBasis3 2;
      -(∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (p.wingMass i • ((μh + (2 : ℝ) • Aκh) * ABᵀ)) *ᵥ vel'.body.linVel) -
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (p.wingMass i • (μhᵀ * μh) + (2 : ℝ) • (Ai * p.wingInertia i * Aiᵀ) +
            p.wingMass i • (μhᵀ * Aκh + (2 : ℝ) • (Aκhᵀ * μh))) *ᵥ vel'.body.angVel) -
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let Ji := p.wingInertia i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let κh := crossProductMatrix ℝ (geom.kappa i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (ΩBh * (Ai * Ji * Aiᵀ + p.wingMass i • (μhᵀ * μh) +
              p.wingMass i • (μhᵀ * Aκh + Aκh * μhᵀ)) -
            Ai * crossProductMatrix ℝ (Ji *ᵥ (Aiᵀ *ᵥ ΩB)) * Aiᵀ -
            p.wingMass i • (Ai * κh * Aiᵀ * ΩBh * μh)) *ᵥ ΩB) +
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (p.wingMass i * p.gravity) • ((μh + (2 : ℝ) • Aκh) *ᵥ (ABᵀ *ᵥ e3)))) a := by rfl

/-- Exact $K$-eliminated wing-flapping inertial torque $\Gamma_w^{\mathrm{elim}}$ corresponding to
`\label{eq32}` and Appendix F. -/
noncomputable def controlWingInertialTorque (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) :
    Fin 3 → ℝ :=
  let ΩB := vel.body.angVel
  let ΩBh := crossProductMatrix ℝ ΩB;
  -(∑ i : Fin 4,
      let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let Ji := p.wingInertia i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let κh := crossProductMatrix ℝ (geom.kappa i)
      let Ωi := vel.wings.wingAngVel i
      let Ωih := crossProductMatrix ℝ Ωi
      let AΩκh := crossProductMatrix ℝ (Ai *ᵥ (Ωi ⨯₃ geom.kappa i))
      ((2 : ℝ) • (Ai * Ωih * Ji * Aiᵀ) + (2 : ℝ) • (Ai * Ji * Ωihᵀ * Aiᵀ) +
        p.wingMass i • (μhᵀ * AΩκh + AΩκhᵀ * μh) +
        p.wingMass i • (Ai * (Ωih * κhᵀ + κh * Ωih) * Aiᵀ * μh)) *ᵥ ΩB) -
    (∑ i : Fin 4,
      let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let Ji := p.wingInertia i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let κh := crossProductMatrix ℝ (geom.kappa i)
      let Ωi := vel.wings.wingAngVel i
      let Ωih := crossProductMatrix ℝ Ωi
      (ΩBh * Ai * Ji - p.wingMass i • (ΩBh * μh * Ai * κh) +
        (2 : ℝ) • (Ai * Ωih * Ji) - p.wingMass i • (μh * Ai * Ωih * κh) +
        Ai * crossProductMatrix ℝ (Aiᵀ *ᵥ ΩB) * Ji +
        p.wingMass i • (Ai * crossProductMatrix ℝ (Aiᵀ *ᵥ (geom.mu i ⨯₃ ΩB)) * κh)) *ᵥ Ωi) -
    (∑ i : Fin 4,
      let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let κh := crossProductMatrix ℝ (geom.kappa i)
      ((2 : ℝ) • (Ai * p.wingInertia i) - p.wingMass i • (μh * Ai * κh)) *ᵥ
        vel'.wings.wingAngVel i)
theorem controlWingInertialTorque_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) :
    controlWingInertialTorque p geom cfg vel vel' =
      (let ΩB := vel.body.angVel
      let ΩBh := crossProductMatrix ℝ ΩB;
      -(∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let Ji := p.wingInertia i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let κh := crossProductMatrix ℝ (geom.kappa i)
          let Ωi := vel.wings.wingAngVel i
          let Ωih := crossProductMatrix ℝ Ωi
          let AΩκh := crossProductMatrix ℝ (Ai *ᵥ (Ωi ⨯₃ geom.kappa i))
          ((2 : ℝ) • (Ai * Ωih * Ji * Aiᵀ) + (2 : ℝ) • (Ai * Ji * Ωihᵀ * Aiᵀ) +
            p.wingMass i • (μhᵀ * AΩκh + AΩκhᵀ * μh) +
            p.wingMass i • (Ai * (Ωih * κhᵀ + κh * Ωih) * Aiᵀ * μh)) *ᵥ ΩB) -
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let Ji := p.wingInertia i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let κh := crossProductMatrix ℝ (geom.kappa i)
          let Ωi := vel.wings.wingAngVel i
          let Ωih := crossProductMatrix ℝ Ωi
          (ΩBh * Ai * Ji - p.wingMass i • (ΩBh * μh * Ai * κh) +
            (2 : ℝ) • (Ai * Ωih * Ji) - p.wingMass i • (μh * Ai * Ωih * κh) +
            Ai * crossProductMatrix ℝ (Aiᵀ *ᵥ ΩB) * Ji +
            p.wingMass i • (Ai * crossProductMatrix ℝ (Aiᵀ *ᵥ (geom.mu i ⨯₃ ΩB)) * κh)) *ᵥ Ωi) -
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let κh := crossProductMatrix ℝ (geom.kappa i)
          ((2 : ℝ) • (Ai * p.wingInertia i) - p.wingMass i • (μh * Ai * κh)) *ᵥ
            vel'.wings.wingAngVel i)) := by rfl
@[simp, grind =] theorem controlWingInertialTorque_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity)
    (a : Fin 3) :
    controlWingInertialTorque p geom cfg vel vel' a =
      (let ΩB := vel.body.angVel
      let ΩBh := crossProductMatrix ℝ ΩB;
      -(∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let Ji := p.wingInertia i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let κh := crossProductMatrix ℝ (geom.kappa i)
          let Ωi := vel.wings.wingAngVel i
          let Ωih := crossProductMatrix ℝ Ωi
          let AΩκh := crossProductMatrix ℝ (Ai *ᵥ (Ωi ⨯₃ geom.kappa i))
          ((2 : ℝ) • (Ai * Ωih * Ji * Aiᵀ) + (2 : ℝ) • (Ai * Ji * Ωihᵀ * Aiᵀ) +
            p.wingMass i • (μhᵀ * AΩκh + AΩκhᵀ * μh) +
            p.wingMass i • (Ai * (Ωih * κhᵀ + κh * Ωih) * Aiᵀ * μh)) *ᵥ ΩB) -
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let Ji := p.wingInertia i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let κh := crossProductMatrix ℝ (geom.kappa i)
          let Ωi := vel.wings.wingAngVel i
          let Ωih := crossProductMatrix ℝ Ωi
          (ΩBh * Ai * Ji - p.wingMass i • (ΩBh * μh * Ai * κh) +
            (2 : ℝ) • (Ai * Ωih * Ji) - p.wingMass i • (μh * Ai * Ωih * κh) +
            Ai * crossProductMatrix ℝ (Aiᵀ *ᵥ ΩB) * Ji +
            p.wingMass i • (Ai * crossProductMatrix ℝ (Aiᵀ *ᵥ (geom.mu i ⨯₃ ΩB)) * κh)) *ᵥ Ωi) -
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let κh := crossProductMatrix ℝ (geom.kappa i)
          ((2 : ℝ) • (Ai * p.wingInertia i) - p.wingMass i • (μh * Ai * κh)) *ᵥ
            vel'.wings.wingAngVel i)) a := by rfl

/-- Physical body-motion and gravitational inertial torque $\Gamma_B^{\mathrm{phys}}$ arising from
the symmetric positive-definite reduced model (`ReducedModelPhys`). -/
noncomputable def physControlBodyInertialTorque (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) :
    Fin 3 → ℝ :=
  let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
  let ΩB := vel.body.angVel
  let ΩBh := crossProductMatrix ℝ ΩB
  let e3 := stdBasis3 2;
  -(∑ i : Fin 4,
      let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
      (p.wingMass i • ((μh + Aκh) * ABᵀ)) *ᵥ vel'.body.linVel) -
    (∑ i : Fin 4,
      let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
      (p.wingMass i • (μhᵀ * μh) + Ai * p.wingInertia i * Aiᵀ +
        p.wingMass i • (μhᵀ * Aκh + Aκh * μhᵀ)) *ᵥ vel'.body.angVel) -
    (∑ i : Fin 4,
      let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
      (ΩBh * (Ai * p.wingInertia i * Aiᵀ + p.wingMass i • (μhᵀ * μh) +
        p.wingMass i • (μhᵀ * Aκh + Aκh * μhᵀ))) *ᵥ ΩB) +
    (∑ i : Fin 4,
      let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
      (p.wingMass i * p.gravity) • ((μh + Aκh) *ᵥ (ABᵀ *ᵥ e3)))
theorem physControlBodyInertialTorque_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) :
    physControlBodyInertialTorque p geom cfg vel vel' =
      (let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let ΩB := vel.body.angVel
      let ΩBh := crossProductMatrix ℝ ΩB
      let e3 := stdBasis3 2;
      -(∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (p.wingMass i • ((μh + Aκh) * ABᵀ)) *ᵥ vel'.body.linVel) -
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (p.wingMass i • (μhᵀ * μh) + Ai * p.wingInertia i * Aiᵀ +
            p.wingMass i • (μhᵀ * Aκh + Aκh * μhᵀ)) *ᵥ vel'.body.angVel) -
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (ΩBh * (Ai * p.wingInertia i * Aiᵀ + p.wingMass i • (μhᵀ * μh) +
            p.wingMass i • (μhᵀ * Aκh + Aκh * μhᵀ))) *ᵥ ΩB) +
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (p.wingMass i * p.gravity) • ((μh + Aκh) *ᵥ (ABᵀ *ᵥ e3)))) := by rfl
@[simp, grind =] theorem physControlBodyInertialTorque_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity)
    (a : Fin 3) :
    physControlBodyInertialTorque p geom cfg vel vel' a =
      (let AB : Matrix (Fin 3) (Fin 3) ℝ := cfg.body.attitude
      let ΩB := vel.body.angVel
      let ΩBh := crossProductMatrix ℝ ΩB
      let e3 := stdBasis3 2;
      -(∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (p.wingMass i • ((μh + Aκh) * ABᵀ)) *ᵥ vel'.body.linVel) -
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (p.wingMass i • (μhᵀ * μh) + Ai * p.wingInertia i * Aiᵀ +
            p.wingMass i • (μhᵀ * Aκh + Aκh * μhᵀ)) *ᵥ vel'.body.angVel) -
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (ΩBh * (Ai * p.wingInertia i * Aiᵀ + p.wingMass i • (μhᵀ * μh) +
            p.wingMass i • (μhᵀ * Aκh + Aκh * μhᵀ))) *ᵥ ΩB) +
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let Aκh := crossProductMatrix ℝ (Ai *ᵥ geom.kappa i)
          (p.wingMass i * p.gravity) • ((μh + Aκh) *ᵥ (ABᵀ *ᵥ e3)))) a := by rfl

/-- Physical wing-flapping inertial torque $\Gamma_w^{\mathrm{phys}}$ arising from
`ReducedModelPhys`. -/
noncomputable def physControlWingInertialTorque (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) :
    Fin 3 → ℝ :=
  let ΩB := vel.body.angVel
  let ΩBh := crossProductMatrix ℝ ΩB;
  -(∑ i : Fin 4,
      let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let Ji := p.wingInertia i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let Ωi := vel.wings.wingAngVel i
      let Ωih := crossProductMatrix ℝ Ωi
      let AΩκh := crossProductMatrix ℝ (Ai *ᵥ (Ωi ⨯₃ geom.kappa i))
      (Ai * Ωih * Ji * Aiᵀ + Ai * Ji * Ωihᵀ * Aiᵀ +
        p.wingMass i • (μhᵀ * AΩκh + AΩκhᵀ * μh)) *ᵥ ΩB) -
    (∑ i : Fin 4,
      let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let Ji := p.wingInertia i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let κh := crossProductMatrix ℝ (geom.kappa i)
      let Ωi := vel.wings.wingAngVel i
      let Ωih := crossProductMatrix ℝ Ωi
      (ΩBh * Ai * Ji - p.wingMass i • (ΩBh * μh * Ai * κh) +
        Ai * Ωih * Ji - p.wingMass i • (μh * Ai * Ωih * κh)) *ᵥ Ωi) -
    (∑ i : Fin 4,
      let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
      let μh := crossProductMatrix ℝ (geom.mu i)
      let κh := crossProductMatrix ℝ (geom.kappa i)
      (Ai * p.wingInertia i - p.wingMass i • (μh * Ai * κh)) *ᵥ vel'.wings.wingAngVel i)
theorem physControlWingInertialTorque_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity) :
    physControlWingInertialTorque p geom cfg vel vel' =
      (let ΩB := vel.body.angVel
      let ΩBh := crossProductMatrix ℝ ΩB;
      -(∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let Ji := p.wingInertia i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let Ωi := vel.wings.wingAngVel i
          let Ωih := crossProductMatrix ℝ Ωi
          let AΩκh := crossProductMatrix ℝ (Ai *ᵥ (Ωi ⨯₃ geom.kappa i))
          (Ai * Ωih * Ji * Aiᵀ + Ai * Ji * Ωihᵀ * Aiᵀ +
            p.wingMass i • (μhᵀ * AΩκh + AΩκhᵀ * μh)) *ᵥ ΩB) -
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let Ji := p.wingInertia i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let κh := crossProductMatrix ℝ (geom.kappa i)
          let Ωi := vel.wings.wingAngVel i
          let Ωih := crossProductMatrix ℝ Ωi
          (ΩBh * Ai * Ji - p.wingMass i • (ΩBh * μh * Ai * κh) +
            Ai * Ωih * Ji - p.wingMass i • (μh * Ai * Ωih * κh)) *ᵥ Ωi) -
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let κh := crossProductMatrix ℝ (geom.kappa i)
          (Ai * p.wingInertia i - p.wingMass i • (μh * Ai * κh)) *ᵥ vel'.wings.wingAngVel i)) :=
  by rfl
@[simp, grind =] theorem physControlWingInertialTorque_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel vel' : MultibodyVelocity)
    (a : Fin 3) :
    physControlWingInertialTorque p geom cfg vel vel' a =
      (let ΩB := vel.body.angVel
      let ΩBh := crossProductMatrix ℝ ΩB;
      -(∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let Ji := p.wingInertia i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let Ωi := vel.wings.wingAngVel i
          let Ωih := crossProductMatrix ℝ Ωi
          let AΩκh := crossProductMatrix ℝ (Ai *ᵥ (Ωi ⨯₃ geom.kappa i))
          (Ai * Ωih * Ji * Aiᵀ + Ai * Ji * Ωihᵀ * Aiᵀ +
            p.wingMass i • (μhᵀ * AΩκh + AΩκhᵀ * μh)) *ᵥ ΩB) -
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let Ji := p.wingInertia i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let κh := crossProductMatrix ℝ (geom.kappa i)
          let Ωi := vel.wings.wingAngVel i
          let Ωih := crossProductMatrix ℝ Ωi
          (ΩBh * Ai * Ji - p.wingMass i • (ΩBh * μh * Ai * κh) +
            Ai * Ωih * Ji - p.wingMass i • (μh * Ai * Ωih * κh)) *ᵥ Ωi) -
        (∑ i : Fin 4,
          let Ai : Matrix (Fin 3) (Fin 3) ℝ := cfg.wings.wing i
          let μh := crossProductMatrix ℝ (geom.mu i)
          let κh := crossProductMatrix ℝ (geom.kappa i)
          (Ai * p.wingInertia i - p.wingMass i • (μh * Ai * κh)) *ᵥ vel'.wings.wingAngVel i)) a :=
  by rfl

end ControlForcesAndTorques

end Papers.arxiv_2301_03187
