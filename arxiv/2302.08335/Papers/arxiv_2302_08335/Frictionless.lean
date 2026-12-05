module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. W. Collins, C. L. Hall, S. J. Hogan,
   "The rocking can: a reduced equation of motion and a matched asymptotic solution",
   arXiv:2302.08335v1, https://arxiv.org/abs/2302.08335v1, DOI: https://doi.org/10.1137/23m1551031.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2302_08335.Kinematics

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Frictionless Lagrangian Limit and Angular-Momentum Asymptotics

Formalizes the frictionless (slipping) Lagrangian formulation, cyclic angular-momentum
conservation laws, planar slipping reduction, small-$\phi$ singular expansion, and tangential
friction force in the intermediate frame for `arXiv:2302.08335v1` (Collins, Hall, and Hogan).

## Main declarations

* `Papers.arxiv_2302_08335.RockingCan.frictionlessLagrangian`,
  `hasDerivAt_frictionlessLagrangian`, `frictionless_el_theta_iff`, `frictionless_el_psi_iff`,
  `frictionless_el_phi_iff`.
* `Papers.arxiv_2302_08335.RockingCan.angMomB`, `angMomG`, `angMom_constraints_solve_iff`,
  `frictionlessReducedRHS`, `frictionless_phi_eq_reducedRHS`, `frictionlessReducedRHS_isBigO`.
* `Papers.arxiv_2302_08335.RockingCan.tangentialFrictionI`,
  `rotGI_contactForceG_one_eq_tangentialFrictionI`, `angMom_asymptotics`,
  `tangentialFrictionI_isBigO`.

## Source correspondence

* , ,
  , , ,
   (`appendix.tex`, lines 14–85).

## Formalization Notes

* Statement discrepancies witnessed on `RockingCan.benchmarkCan`:
  `printed_frictionless_el_phi_ne_zero_benchmark` ($\dot{\psi}^2$ vs $\dot{\psi}$ in the
  centrifugal term of the frictionless $\phi$-equation, `appendix.tex` line 37),
  `printed_angMomB_approx_not_isBigO_benchmark` ($c(\Theta + \Psi)$ vs $c(\Theta + \Phi)$ in
  , `appendix.tex` line 57), and
  `printed_tangentialFriction_sign_ne_benchmark` (overall minus sign in $F_y^{\mathcal{I}}$,
  , `appendix.tex` line 82).
-/

public section
noncomputable section

open scoped Matrix Asymptotics Topology

namespace Papers.arxiv_2302_08335

namespace RockingCan

section FrictionlessLimit

variable (can : RockingCan)
/-- Frictionless center-of-mass velocity $(0, 0, \dot{\phi}(R \cos\phi - H \sin\phi))^{\mathsf{T}}$.
-/
def frictionlessComVel (φ dφ : ℝ) : Fin 3 → ℝ :=
  ![0, 0, dφ * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ)]
theorem frictionlessComVel_def (φ dφ : ℝ) : can.frictionlessComVel φ dφ =
    ![0, 0, dφ * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ)] := by rfl
/-- Center-of-mass height $z_G(\phi) = R \sin\phi + H \cos\phi$. -/
def comHeight (φ : ℝ) : ℝ := can.radius * Real.sin φ + can.halfHeight * Real.cos φ
theorem comHeight_def (φ : ℝ) :
    can.comHeight φ = can.radius * Real.sin φ + can.halfHeight * Real.cos φ := by rfl
/-- Differentiating `comHeight` recovers the vertical component of `frictionlessComVel`. -/
theorem hasDerivAt_comHeight {φ : ℝ → ℝ} {t : ℝ} (hφ : DifferentiableAt ℝ φ t) :
    HasDerivAt (fun s ↦ can.comHeight (φ s))
      (deriv φ t * (can.radius * Real.cos (φ t) - can.halfHeight * Real.sin (φ t))) t := by
  convert (((Real.hasDerivAt_sin (φ t)).comp t hφ.hasDerivAt).const_mul can.radius).add
    (((Real.hasDerivAt_cos (φ t)).comp t hφ.hasDerivAt).const_mul can.halfHeight) using 1
  · ext s; simp [comHeight_def, Function.comp_apply]
  · ring
/-- Frictionless kinetic energy $T$. -/
def frictionlessKinetic (φ dψ dφ dθ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * can.mass * dφ ^ 2 * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) ^ 2 +
    (1 / 2 : ℝ) * can.transverseInertia * (dψ ^ 2 * Real.sin φ ^ 2 + dφ ^ 2) +
    (1 / 2 : ℝ) * can.axialInertia * (dψ * Real.cos φ + dθ) ^ 2
theorem frictionlessKinetic_def (φ dψ dφ dθ : ℝ) : can.frictionlessKinetic φ dψ dφ dθ =
    (1 / 2 : ℝ) * can.mass * dφ ^ 2 *
        (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) ^ 2 +
      (1 / 2 : ℝ) * can.transverseInertia * (dψ ^ 2 * Real.sin φ ^ 2 + dφ ^ 2) +
      (1 / 2 : ℝ) * can.axialInertia * (dψ * Real.cos φ + dθ) ^ 2 := by rfl
/-- Gravitational potential energy $V = m g (R \sin\phi + H \cos\phi)$. -/
def potentialEnergy (φ : ℝ) : ℝ := can.mass * can.gravity * can.comHeight φ
theorem potentialEnergy_def (φ : ℝ) :
    can.potentialEnergy φ = can.mass * can.gravity * can.comHeight φ := by rfl
/-- Frictionless Lagrangian $\mathcal{L} = T - V$. -/
def frictionlessLagrangian (φ dψ dφ dθ : ℝ) : ℝ :=
  can.frictionlessKinetic φ dψ dφ dθ - can.potentialEnergy φ
theorem frictionlessLagrangian_def (φ dψ dφ dθ : ℝ) : can.frictionlessLagrangian φ dψ dφ dθ =
    can.frictionlessKinetic φ dψ dφ dθ - can.potentialEnergy φ := by rfl
/-- Generalized $\theta$-momentum $\partial \mathcal{L} / \partial \dot{\theta}$. -/
def frictionlessThetaMom (φ dψ dθ : ℝ) : ℝ := can.axialInertia * (dψ * Real.cos φ + dθ)
theorem frictionlessThetaMom_def (φ dψ dθ : ℝ) :
    can.frictionlessThetaMom φ dψ dθ = can.axialInertia * (dψ * Real.cos φ + dθ) := by rfl
/-- Generalized $\psi$-momentum $\partial \mathcal{L} / \partial \dot{\psi}$. -/
def frictionlessPsiMom (φ dψ dθ : ℝ) : ℝ := can.transverseInertia * dψ * Real.sin φ ^ 2 +
  can.axialInertia * Real.cos φ * (dψ * Real.cos φ + dθ)
theorem frictionlessPsiMom_def (φ dψ dθ : ℝ) : can.frictionlessPsiMom φ dψ dθ =
    can.transverseInertia * dψ * Real.sin φ ^ 2 +
      can.axialInertia * Real.cos φ * (dψ * Real.cos φ + dθ) := by rfl
/-- Generalized $\phi$-momentum $\partial \mathcal{L} / \partial \dot{\phi}$. -/
def frictionlessPhiMom (φ dφ : ℝ) : ℝ := (can.transverseInertia +
  can.mass * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) ^ 2) * dφ
theorem frictionlessPhiMom_def (φ dφ : ℝ) : can.frictionlessPhiMom φ dφ =
    (can.transverseInertia +
      can.mass * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) ^ 2) * dφ := by rfl
/-- Generalized $\phi$-force $\partial \mathcal{L} / \partial \phi$. -/
def frictionlessPhiForce (φ dψ dφ dθ : ℝ) : ℝ :=
  -can.mass * dφ ^ 2 * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) *
      (can.radius * Real.sin φ + can.halfHeight * Real.cos φ) +
    can.transverseInertia * dψ ^ 2 * Real.sin φ * Real.cos φ -
    can.axialInertia * dψ * Real.sin φ * (dψ * Real.cos φ + dθ) -
    can.mass * can.gravity * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ)
theorem frictionlessPhiForce_def (φ dψ dφ dθ : ℝ) : can.frictionlessPhiForce φ dψ dφ dθ =
    -can.mass * dφ ^ 2 * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) *
        (can.radius * Real.sin φ + can.halfHeight * Real.cos φ) +
      can.transverseInertia * dψ ^ 2 * Real.sin φ * Real.cos φ -
      can.axialInertia * dψ * Real.sin φ * (dψ * Real.cos φ + dθ) -
      can.mass * can.gravity * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) := by rfl
/-- Partial derivatives of `frictionlessLagrangian` with respect to $(\dot{\theta}, \dot{\psi},
\dot{\phi}, \phi)$. -/
theorem hasDerivAt_frictionlessLagrangian (φ dψ dφ dθ : ℝ) :
    HasDerivAt (fun x ↦ can.frictionlessLagrangian φ dψ dφ x)
        (can.frictionlessThetaMom φ dψ dθ) dθ ∧
      HasDerivAt (fun x ↦ can.frictionlessLagrangian φ x dφ dθ)
        (can.frictionlessPsiMom φ dψ dθ) dψ ∧
      HasDerivAt (fun x ↦ can.frictionlessLagrangian φ dψ x dθ)
        (can.frictionlessPhiMom φ dφ) dφ ∧
      HasDerivAt (fun x ↦ can.frictionlessLagrangian x dψ dφ dθ)
        (can.frictionlessPhiForce φ dψ dφ dθ) φ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · let c1 := (1 / 2 : ℝ) * can.mass * dφ ^ 2 *
      (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) ^ 2
    let c2 := (1 / 2 : ℝ) * can.transverseInertia * (dψ ^ 2 * Real.sin φ ^ 2 + dφ ^ 2)
    convert (((hasDerivAt_const dθ c1).add (hasDerivAt_const dθ c2)).add ((((hasDerivAt_id
      dθ).const_add (dψ * Real.cos φ)).pow 2).const_mul ((1 / 2 : ℝ) * can.axialInertia))).sub
      (hasDerivAt_const dθ (can.potentialEnergy φ)) using 1
    · ext x; simp [frictionlessLagrangian_def, frictionlessKinetic_def, c1, c2]
    · simp only [frictionlessThetaMom_def, id_eq]; ring
  · let c1 := (1 / 2 : ℝ) * can.mass * dφ ^ 2 *
      (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) ^ 2
    convert (((hasDerivAt_const dψ c1).add (((((hasDerivAt_id dψ).pow 2).mul_const (Real.sin φ ^
      2)).add (hasDerivAt_const dψ (dφ ^ 2))).const_mul ((1 / 2 : ℝ) * can.transverseInertia))).add
      (((((hasDerivAt_id dψ).mul_const (Real.cos φ)).add_const dθ).pow 2).const_mul ((1 / 2 : ℝ) *
      can.axialInertia))).sub (hasDerivAt_const dψ (can.potentialEnergy φ)) using 1
    · ext x; simp [frictionlessLagrangian_def, frictionlessKinetic_def, c1]
    · simp only [frictionlessPsiMom_def, id_eq]; ring
  · let c3 := (1 / 2 : ℝ) * can.axialInertia * (dψ * Real.cos φ + dθ) ^ 2
    convert ((((((hasDerivAt_id dφ).pow 2).const_mul ((1 / 2 : ℝ) * can.mass)).mul_const
      ((can.radius * Real.cos φ - can.halfHeight * Real.sin φ) ^ 2)).add (((hasDerivAt_const dφ
      (dψ ^ 2 * Real.sin φ ^ 2)).add ((hasDerivAt_id dφ).pow 2)).const_mul ((1 / 2 : ℝ) *
      can.transverseInertia))).add (hasDerivAt_const dφ c3)).sub (hasDerivAt_const dφ
      (can.potentialEnergy φ)) using 1
    · ext x; simp [frictionlessLagrangian_def, frictionlessKinetic_def, c3]
    · simp only [frictionlessPhiMom_def, id_eq]; ring
  · have hc := Real.hasDerivAt_cos φ; have hs := Real.hasDerivAt_sin φ
    convert ((((((hc.const_mul can.radius).sub (hs.const_mul can.halfHeight)).pow 2).const_mul
      ((1 / 2 : ℝ) * can.mass * dφ ^ 2)).add ((((hs.pow 2).const_mul (dψ ^ 2)).add_const
      (dφ ^ 2)).const_mul ((1 / 2 : ℝ) * can.transverseInertia))).add ((((hc.const_mul
      dψ).add_const dθ).pow 2).const_mul ((1 / 2 : ℝ) * can.axialInertia))).sub (((hs.const_mul
      can.radius).add (hc.const_mul can.halfHeight)).const_mul (can.mass * can.gravity)) using 1
    · ext x; simp [frictionlessLagrangian_def, frictionlessKinetic_def, potentialEnergy_def,
        comHeight_def]
    · simp only [frictionlessPhiForce_def, Pi.sub_apply]; ring
/-- Frictionless $\theta$ Euler–Lagrange equation. -/
theorem frictionless_el_theta_iff {ψ φ θ : ℝ → ℝ} {t ddψ ddθ : ℝ}
    (hφ : DifferentiableAt ℝ φ t) (hdψ : HasDerivAt (deriv ψ) ddψ t)
    (hdθ : HasDerivAt (deriv θ) ddθ t) :
    HasDerivAt (fun s ↦ can.frictionlessThetaMom (φ s) (deriv ψ s) (deriv θ s)) 0 t ↔
      can.axialInertia * (ddψ * Real.cos (φ t) - deriv ψ t * deriv φ t * Real.sin (φ t) + ddθ) =
        0 := by
  have hmom : HasDerivAt (fun s ↦ can.frictionlessThetaMom (φ s) (deriv ψ s) (deriv θ s))
      (can.axialInertia *
        (ddψ * Real.cos (φ t) - deriv ψ t * deriv φ t * Real.sin (φ t) + ddθ)) t := by
    convert ((hdψ.mul ((Real.hasDerivAt_cos (φ t)).comp t hφ.hasDerivAt)).add hdθ).const_mul
      can.axialInertia using 1
    · ext s; simp [frictionlessThetaMom_def]
    · simp only [Function.comp_apply]; ring
  exact ⟨fun h ↦ hmom.unique h, fun h ↦ h ▸ hmom⟩
/-- Frictionless $\psi$ Euler–Lagrange equation. -/
theorem frictionless_el_psi_iff {ψ φ θ : ℝ → ℝ} {t ddψ ddθ : ℝ}
    (hφ : DifferentiableAt ℝ φ t) (hdψ : HasDerivAt (deriv ψ) ddψ t)
    (hdθ : HasDerivAt (deriv θ) ddθ t) :
    HasDerivAt (fun s ↦ can.frictionlessPsiMom (φ s) (deriv ψ s) (deriv θ s)) 0 t ↔
      can.transverseInertia * (ddψ * Real.sin (φ t) ^ 2 +
          2 * deriv ψ t * deriv φ t * Real.sin (φ t) * Real.cos (φ t)) +
        can.axialInertia * (-deriv φ t * Real.sin (φ t) * (deriv ψ t * Real.cos (φ t) + deriv θ t) +
          Real.cos (φ t) * (ddψ * Real.cos (φ t) -
            deriv ψ t * deriv φ t * Real.sin (φ t) + ddθ)) = 0 := by
  have hs := (Real.hasDerivAt_sin (φ t)).comp t hφ.hasDerivAt
  have hc := (Real.hasDerivAt_cos (φ t)).comp t hφ.hasDerivAt
  have hmom : HasDerivAt (fun s ↦ can.frictionlessPsiMom (φ s) (deriv ψ s) (deriv θ s))
      (can.transverseInertia * (ddψ * Real.sin (φ t) ^ 2 +
          2 * deriv ψ t * deriv φ t * Real.sin (φ t) * Real.cos (φ t)) +
        can.axialInertia * (-deriv φ t * Real.sin (φ t) * (deriv ψ t * Real.cos (φ t) + deriv θ t) +
          Real.cos (φ t) * (ddψ * Real.cos (φ t) -
            deriv ψ t * deriv φ t * Real.sin (φ t) + ddθ))) t := by
    convert ((hdψ.const_mul can.transverseInertia).mul (hs.pow 2)).add
      ((hc.const_mul can.axialInertia).mul ((hdψ.mul hc).add hdθ)) using 1
    · ext s; simp [frictionlessPsiMom_def]
    · simp only [Function.comp_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply]; ring
  exact ⟨fun h ↦ hmom.unique h, fun h ↦ h ▸ hmom⟩
/-- Frictionless $\phi$ Euler–Lagrange equation. -/
theorem frictionless_el_phi_iff {ψ φ θ : ℝ → ℝ} {t ddφ : ℝ}
    (hφ : DifferentiableAt ℝ φ t) (hdφ : HasDerivAt (deriv φ) ddφ t) :
    HasDerivAt (fun s ↦ can.frictionlessPhiMom (φ s) (deriv φ s))
        (can.frictionlessPhiForce (φ t) (deriv ψ t) (deriv φ t) (deriv θ t)) t ↔
      (can.transverseInertia +
          can.mass * (can.radius * Real.cos (φ t) - can.halfHeight * Real.sin (φ t)) ^ 2) * ddφ =
        can.mass * deriv φ t ^ 2 * (can.radius * Real.sin (φ t) + can.halfHeight * Real.cos (φ t)) *
            (can.radius * Real.cos (φ t) - can.halfHeight * Real.sin (φ t)) +
          deriv ψ t ^ 2 * (can.transverseInertia - can.axialInertia) *
            Real.sin (φ t) * Real.cos (φ t) -
          can.axialInertia * deriv θ t * deriv ψ t * Real.sin (φ t) -
          can.mass * can.gravity *
            (can.radius * Real.cos (φ t) - can.halfHeight * Real.sin (φ t)) := by
  have hB := (((Real.hasDerivAt_cos (φ t)).comp t hφ.hasDerivAt).const_mul can.radius).sub
    (((Real.hasDerivAt_sin (φ t)).comp t hφ.hasDerivAt).const_mul can.halfHeight)
  have hmom := (((hB.pow 2).const_mul can.mass).const_add can.transverseInertia).mul hdφ
  constructor
  · intro h; have heq := hmom.unique h; rw [frictionlessPhiForce_def] at heq
    simp only [Function.comp_apply, Pi.sub_apply, Pi.pow_apply] at heq; linear_combination heq
  · intro h; convert hmom using 1
    · ext s; simp [frictionlessPhiMom_def]
    · rw [frictionlessPhiForce_def]; simp only [Function.comp_apply, Pi.sub_apply, Pi.pow_apply]
      linear_combination -h
/-- Non-dimensional body-axis angular momentum $H_z^{\mathcal{B}} = c (\Theta + \Psi \cos\phi)$. -/
def angMomB (Ψ Θ φ : ℝ) : ℝ := can.c * (Θ + Ψ * Real.cos φ)
theorem angMomB_def (Ψ Θ φ : ℝ) : can.angMomB Ψ Θ φ = can.c * (Θ + Ψ * Real.cos φ) := by rfl
/-- Non-dimensional vertical angular momentum $H_z^{\mathcal{G}}$. -/
def angMomG (Ψ Θ φ : ℝ) : ℝ :=
  can.a * Ψ * Real.sin φ ^ 2 + can.c * Real.cos φ * (Ψ * Real.cos φ + Θ)
theorem angMomG_def (Ψ Θ φ : ℝ) : can.angMomG Ψ Θ φ =
    can.a * Ψ * Real.sin φ ^ 2 + can.c * Real.cos φ * (Ψ * Real.cos φ + Θ) := by rfl
/-- Scaling between dimensional generalized momenta and `(angMomB, angMomG)`. -/
theorem frictionlessMom_eq_dim_angMom (Ψ Θ φ : ℝ) :
    can.frictionlessThetaMom φ (Ψ / can.timeScale) (Θ / can.timeScale) =
        can.mass * can.radius ^ 2 / can.timeScale * can.angMomB Ψ Θ φ ∧
      can.frictionlessPsiMom φ (Ψ / can.timeScale) (Θ / can.timeScale) =
        can.mass * can.radius ^ 2 / can.timeScale * can.angMomG Ψ Θ φ := by
  have hm := can.mass_pos.ne'; have hR := can.radius_pos.ne'; have hT := can.timeScale_pos.ne'
  rw [frictionlessThetaMom_def, frictionlessPsiMom_def, angMomB_def, angMomG_def,
    can.transverseInertia_eq_a_dim, can.axialInertia_eq_c_dim]
  constructor <;> [ (field_simp; ring); field_simp ]
/-- Solving $H_z^{\mathcal{B}} = \sqrt{\varepsilon}$ and
$H_z^{\mathcal{G}} = \zeta \sqrt{\varepsilon}$ uniquely determines $\Psi$ and $\Theta$ when
$\sin\phi \ne 0$. -/
theorem angMom_constraints_solve_iff {ε ζ Ψ Θ φ : ℝ} (hsin : Real.sin φ ≠ 0) :
    (can.angMomB Ψ Θ φ = Real.sqrt ε ∧ can.angMomG Ψ Θ φ = ζ * Real.sqrt ε) ↔
      (Ψ = Real.sqrt ε * (ζ - Real.cos φ) / (can.a * Real.sin φ ^ 2) ∧
        Θ = Real.sqrt ε / can.c -
          Real.sqrt ε * (ζ - Real.cos φ) * Real.cos φ / (can.a * Real.sin φ ^ 2)) := by
  have ha := can.a_pos.ne'; have hc := can.c_pos.ne'
  have hden : can.a * Real.sin φ ^ 2 ≠ 0 := mul_ne_zero ha (pow_ne_zero 2 hsin)
  rw [angMomB_def, angMomG_def]; constructor
  · rintro ⟨hB, hG⟩
    have hPsi : Ψ = Real.sqrt ε * (ζ - Real.cos φ) / (can.a * Real.sin φ ^ 2) := by
      rw [eq_div_iff hden]; linear_combination hG - Real.cos φ * hB
    refine ⟨hPsi, ?_⟩
    have hB' := hB; rw [hPsi] at hB'; field_simp [hc, hden] at hB' ⊢; linear_combination hB'
  · rintro ⟨rfl, rfl⟩; constructor <;> · field_simp [hc, hden]; ring
/-- Closed-form reduced frictionless planar acceleration $\ddot{\phi}$. -/
def frictionlessReducedRHS (ε ζ φ Φ : ℝ) : ℝ :=
  (Φ ^ 2 * (Real.sin φ + can.h * Real.cos φ) * (Real.cos φ - can.h * Real.sin φ) +
      ε * (ζ - Real.cos φ) * (ζ * Real.cos φ - 1) / (can.a * Real.sin φ ^ 3) -
      (Real.cos φ - can.h * Real.sin φ)) /
    (can.a + (Real.cos φ - can.h * Real.sin φ) ^ 2)
theorem frictionlessReducedRHS_def (ε ζ φ Φ : ℝ) : can.frictionlessReducedRHS ε ζ φ Φ =
    (Φ ^ 2 * (Real.sin φ + can.h * Real.cos φ) * (Real.cos φ - can.h * Real.sin φ) +
        ε * (ζ - Real.cos φ) * (ζ * Real.cos φ - 1) / (can.a * Real.sin φ ^ 3) -
        (Real.cos φ - can.h * Real.sin φ)) /
      (can.a + (Real.cos φ - can.h * Real.sin φ) ^ 2) := by rfl
/-- Reduction of the frictionless $\phi$-equation to `frictionlessReducedRHS`. -/
theorem frictionless_phi_eq_reducedRHS {ε ζ Ψ Θ Φ dΦ φ : ℝ} (hε : 0 ≤ ε)
    (hsin : Real.sin φ ≠ 0) (hB : can.angMomB Ψ Θ φ = Real.sqrt ε)
    (hG : can.angMomG Ψ Θ φ = ζ * Real.sqrt ε) :
    let dψ := Ψ / can.timeScale; let dφ := Φ / can.timeScale; let dθ := Θ / can.timeScale
    let ddφ := dΦ / can.timeScale ^ 2
    ((can.transverseInertia +
          can.mass * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) ^ 2) * ddφ =
        can.mass * dφ ^ 2 * (can.radius * Real.sin φ + can.halfHeight * Real.cos φ) *
            (can.radius * Real.cos φ - can.halfHeight * Real.sin φ) +
          dψ ^ 2 * (can.transverseInertia - can.axialInertia) * Real.sin φ * Real.cos φ -
          can.axialInertia * dθ * dψ * Real.sin φ -
          can.mass * can.gravity * (can.radius * Real.cos φ - can.halfHeight * Real.sin φ)) ↔
      dΦ = can.frictionlessReducedRHS ε ζ φ Φ := by
  intro dψ dφ dθ ddφ; obtain ⟨hPsi, hTheta⟩ := (can.angMom_constraints_solve_iff hsin).mp ⟨hB, hG⟩
  have hm := can.mass_pos.ne'; have hR := can.radius_pos.ne'; have hg := can.gravity_pos.ne'
  have hT := can.timeScale_pos.ne'; have hT2 := can.timeScale_sq
  have hD : can.a + (Real.cos φ - can.h * Real.sin φ) ^ 2 ≠ 0 :=
    (add_pos_of_pos_of_nonneg can.a_pos (sq_nonneg _)).ne'
  have ha := can.a_pos.ne'; have hc := can.c_pos.ne'
  have hang : Ψ ^ 2 * (can.a - can.c) * Real.sin φ * Real.cos φ - can.c * Θ * Ψ * Real.sin φ =
      ε * (ζ - Real.cos φ) * (ζ * Real.cos φ - 1) / (can.a * Real.sin φ ^ 3) := by
    rw [hPsi, hTheta]; have hsqε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε
    have hsc := Real.sin_sq_add_cos_sq φ; field_simp [ha, hc, hsin]; ring_nf; simp only [hsqε]
    linear_combination -can.a * ε * (ζ - Real.cos φ) * hsc
  dsimp only [dψ, dφ, dθ, ddφ]; rw [frictionlessReducedRHS_def, eq_div_iff hD,
    can.transverseInertia_eq_a_dim, can.axialInertia_eq_c_dim, can.halfHeight_eq_h_dim]
  constructor <;> intro h
  · field_simp [hT] at h; rw [hT2] at h; field_simp at h; linear_combination h + hang
  · field_simp [hT]; rw [hT2]; field_simp; linear_combination h - hang
/-- Coefficient $\alpha_3(\zeta) = (\zeta - 1)^2 / (a (a + 1))$. -/
def alpha3 (ζ : ℝ) : ℝ := (ζ - 1) ^ 2 / (can.a * (can.a + 1))
theorem alpha3_def (ζ : ℝ) : can.alpha3 ζ = (ζ - 1) ^ 2 / (can.a * (can.a + 1)) := by rfl
/-- Coefficient $\alpha_2(\zeta) = 2 h (\zeta - 1)^2 / (a (a + 1)^2)$. -/
def alpha2 (ζ : ℝ) : ℝ := 2 * can.h * (ζ - 1) ^ 2 / (can.a * (can.a + 1) ^ 2)
theorem alpha2_def (ζ : ℝ) :
    can.alpha2 ζ = 2 * can.h * (ζ - 1) ^ 2 / (can.a * (can.a + 1) ^ 2) := by rfl
/-- Coefficient $\alpha_1(\zeta)$ in the singular $\phi^{-1}$ expansion. -/
def alpha1 (ζ : ℝ) : ℝ :=
  (ζ - 1) ^ 2 * ((1 - can.h ^ 2) * (can.a + 1) + 4 * can.h ^ 2) / (can.a * (can.a + 1) ^ 3)
theorem alpha1_def (ζ : ℝ) : can.alpha1 ζ = (ζ - 1) ^ 2 *
    ((1 - can.h ^ 2) * (can.a + 1) + 4 * can.h ^ 2) / (can.a * (can.a + 1) ^ 3) := by rfl
/-- Constant-in-$\phi$ coefficient $\alpha_0(\zeta)$ in the singular expansion. -/
def alpha0 (ζ : ℝ) : ℝ := (ζ - 1) ^ 2 * (-(4 * can.h / 3) * (can.a + 1) ^ 2 -
  4 * can.h * (can.h ^ 2 - 1) * (can.a + 1) + 8 * can.h ^ 3) / (can.a * (can.a + 1) ^ 4)
theorem alpha0_def (ζ : ℝ) : can.alpha0 ζ = (ζ - 1) ^ 2 * (-(4 * can.h / 3) * (can.a + 1) ^ 2 -
    4 * can.h * (can.h ^ 2 - 1) * (can.a + 1) + 8 * can.h ^ 3) / (can.a * (can.a + 1) ^ 4) := by rfl

end FrictionlessLimit

end RockingCan

/-! ### Trigonometric Taylor Remainder Helpers and Asymptotic Results -/
private lemma abs_add_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a + b| ≤ A + B := by
  linarith [abs_add_le a b]
private lemma abs_sub_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a - b| ≤ A + B := by
  rw [sub_eq_add_neg]; linarith [abs_add_le a (-b), abs_neg b]
private lemma abs_mul_bound {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) (by linarith [abs_nonneg a])
private lemma abs_cos_sub_one_add_sq_div_two_le (x : ℝ) :
    |Real.cos x - (1 - x ^ 2 / 2)| ≤ x ^ 4 / 24 := by
  suffices h : ∀ y : ℝ, 0 ≤ y → |Real.cos y - (1 - y ^ 2 / 2)| ≤ y ^ 4 / 24 by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · simpa [Real.cos_neg, show (-x) ^ 4 = x ^ 4 by ring] using h (-x) (neg_nonneg.mpr hx)
  intro y hy; let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop)
    · intro t _
      have hd : HasDerivAt f (-t + t ^ 3 / 6 + Real.sin t) t := by
        convert (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const (2 : ℝ))).add
          ((hasDerivAt_pow 4 t).div_const (24 : ℝ))).sub (Real.hasDerivAt_cos t) using 1
        simp; ring
      exact hd.hasDerivWithinAt
    · intro t ht; linarith [Real.sin_ge_sub_cube (interior_subset ht : 0 ≤ t)]
  have := hf_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hy hy; simp only [f] at this
  rw [abs_le]; constructor <;>
    linarith [Real.one_sub_sq_div_two_le_cos (x := y), Real.cos_zero, pow_nonneg hy 4]
private lemma abs_sin_sub_id_add_cube_div_six_le (x : ℝ) :
    |Real.sin x - (x - x ^ 3 / 6)| ≤ |x| ^ 5 / 120 := by
  suffices h : ∀ y : ℝ, 0 ≤ y → |Real.sin y - (y - y ^ 3 / 6)| ≤ y ^ 5 / 120 by
    rcases le_total 0 x with hx | hx
    · simpa [abs_of_nonneg hx] using h x hx
    · have hnx := h (-x) (neg_nonneg.mpr hx); rw [Real.sin_neg, abs_le] at hnx
      rw [abs_of_nonpos hx, abs_le]; constructor <;> linarith
  intro y hy; let g : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hg_mono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (by fun_prop)
    · intro t _
      have hd : HasDerivAt g (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := by
        convert (((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const (6 : ℝ))).add
          ((hasDerivAt_pow 5 t).div_const (120 : ℝ))).sub (Real.hasDerivAt_sin t) using 1
        · ext u; simp [g]
        · norm_num; ring
      exact hd.hasDerivWithinAt
    · intro t ht; linarith [(abs_le.mp (abs_cos_sub_one_add_sq_div_two_le t)).2]
  have := hg_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hy hy; simp only [g] at this
  rw [abs_le]; constructor <;> linarith [Real.sin_ge_sub_cube hy, Real.sin_zero, pow_nonneg hy 5]
private def reducedD (can : RockingCan) (φ : ℝ) : ℝ :=
  can.a + (Real.cos φ - can.h * Real.sin φ) ^ 2
private def reducedQ (can : RockingCan) (φ : ℝ) : ℝ :=
  can.a * (can.alpha3 0 + can.alpha2 0 * φ + can.alpha1 0 * φ ^ 2 + can.alpha0 0 * φ ^ 3)
private lemma poly3_abs_le {c₀ c₁ c₂ c₃ φ : ℝ} (hφ : φ ∈ Set.Ioo (0 : ℝ) 1) :
    |c₀ + c₁ * φ + c₂ * φ ^ 2 + c₃ * φ ^ 3| ≤ |c₀| + |c₁| + |c₂| + |c₃| := by
  have hp : ∀ (c : ℝ) (n : ℕ), |c * φ ^ n| ≤ |c| := fun c n ↦ by
    rw [abs_mul, abs_of_pos (pow_pos hφ.1 n)]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ hφ.1.le hφ.2.le)
  simpa using abs_add_bound (abs_add_bound (abs_add_bound le_rfl (hp c₁ 1)) (hp c₂ 2)) (hp c₃ 3)
private lemma inv_D_sub_Q_bound (can : RockingCan) :
    ∃ C ≥ 0, ∀ φ ∈ Set.Ioo (0 : ℝ) 1, |1 - reducedD can φ * reducedQ can φ| ≤ C * φ ^ 4 := by
  have ha := can.a_pos.ne'; have ha1_ne : can.a + 1 ≠ 0 := by linarith [can.a_pos]
  have hh := can.h_pos.le; let q0 := can.a * can.alpha3 0; let q1 := can.a * can.alpha2 0
  let q2 := can.a * can.alpha1 0; let q3 := can.a * can.alpha0 0
  let c4 := -(-2 * can.h * q3 + (can.h ^ 2 - 1) * q2 + 4 * can.h / 3 * q1)
  let c5 := -((can.h ^ 2 - 1) * q3 + 4 * can.h / 3 * q2); let c6 := -(4 * can.h / 3 * q3)
  let C_D := (1 / 24 + can.h / 120) * (1 + can.h + (1 + can.h + 1 / 2 + can.h / 6)) +
    (|1 / 4 - can.h ^ 2 / 3| + |-(can.h / 6)| + |can.h ^ 2 / 36|)
  refine ⟨|c4| + |c5| + |c6| + C_D * (|q0| + |q1| + |q2| + |q3|), by positivity, fun φ hφ ↦ ?_⟩
  have hφ4 := pow_pos hφ.1 4; have h4pos : |φ ^ 4| ≤ φ ^ 4 := (abs_of_pos hφ4).le
  have hrs : |Real.sin φ - (φ - φ ^ 3 / 6)| ≤ φ ^ 4 / 120 := by
    have hs := abs_sin_sub_id_add_cube_div_six_le φ; rw [abs_of_pos hφ.1] at hs
    linarith [show φ ^ 5 ≤ φ ^ 4 by nlinarith [hφ4, hφ.2]]
  let B0 := 1 - can.h * φ - φ ^ 2 / 2 + can.h * φ ^ 3 / 6
  let Dp := (can.a + 1) - 2 * can.h * φ + (can.h ^ 2 - 1) * φ ^ 2 + (4 * can.h / 3) * φ ^ 3
  have hrB : |(Real.cos φ - can.h * Real.sin φ) - B0| ≤ (1 / 24 + can.h / 120) * φ ^ 4 := by
    rw [show (Real.cos φ - can.h * Real.sin φ) - B0 = (Real.cos φ - (1 - φ ^ 2 / 2)) -
      can.h * (Real.sin φ - (φ - φ ^ 3 / 6)) by simp [B0]; ring]
    linarith [abs_sub_bound (abs_cos_sub_one_add_sq_div_two_le φ)
      (abs_mul_bound (abs_of_nonneg hh).le hrs)]
  have hB0 : |B0| ≤ 1 + can.h + 1 / 2 + can.h / 6 := by
    have hb := poly3_abs_le (c₀ := 1) (c₁ := -can.h) (c₂ := -1 / 2) (c₃ := can.h / 6) hφ
    rw [show |(-can.h)| = can.h by rw [abs_neg, abs_of_nonneg hh],
      show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num,
      show |can.h / 6| = can.h / 6 by rw [abs_of_nonneg (by linarith)], abs_one] at hb
    rw [show B0 = 1 + -can.h * φ + -1 / 2 * φ ^ 2 + can.h / 6 * φ ^ 3 by simp [B0]; ring]; exact hb
  have hB_sum : |(Real.cos φ - can.h * Real.sin φ) + B0| ≤
      1 + can.h + (1 + can.h + 1 / 2 + can.h / 6) := by
    have h1 := abs_mul_bound (abs_of_nonneg hh).le (Real.abs_sin_le_one φ); rw [mul_one] at h1
    exact abs_add_bound (abs_sub_bound (Real.abs_cos_le_one φ) h1) hB0
  have hDp_diff : |can.a + B0 ^ 2 - Dp| ≤
      (|1 / 4 - can.h ^ 2 / 3| + |-(can.h / 6)| + |can.h ^ 2 / 36|) * φ ^ 4 := by
    have hp := poly3_abs_le (c₀ := 1 / 4 - can.h ^ 2 / 3) (c₁ := -(can.h / 6))
      (c₂ := can.h ^ 2 / 36) (c₃ := 0) hφ; rw [abs_zero, add_zero] at hp
    rw [show can.a + B0 ^ 2 - Dp = φ ^ 4 * (1 / 4 - can.h ^ 2 / 3 + -(can.h / 6) * φ +
      can.h ^ 2 / 36 * φ ^ 2 + 0 * φ ^ 3) by simp [B0, Dp]; ring]
    simpa [mul_comm] using abs_mul_bound h4pos hp
  have hD_diff : |reducedD can φ - Dp| ≤ C_D * φ ^ 4 := by
    rw [show reducedD can φ - Dp = ((Real.cos φ - can.h * Real.sin φ) - B0) *
      ((Real.cos φ - can.h * Real.sin φ) + B0) + (can.a + B0 ^ 2 - Dp) by simp [reducedD]; ring]
    dsimp only [C_D]; linarith [abs_add_bound (abs_mul_bound hrB hB_sum) hDp_diff]
  have h1_DpQ : |1 - Dp * reducedQ can φ| ≤ (|c4| + |c5| + |c6|) * φ ^ 4 := by
    have hp := poly3_abs_le (c₀ := c4) (c₁ := c5) (c₂ := c6) (c₃ := 0) hφ
    rw [abs_zero, add_zero] at hp
    rw [show 1 - Dp * reducedQ can φ = φ ^ 4 * (c4 + c5 * φ + c6 * φ ^ 2 + 0 * φ ^ 3) by
      simp [Dp, reducedQ, c4, c5, c6, q1, q2, q3, RockingCan.alpha3_def, RockingCan.alpha2_def,
        RockingCan.alpha1_def, RockingCan.alpha0_def]; field_simp [ha, ha1_ne]; ring]
    simpa [mul_comm] using abs_mul_bound h4pos hp
  have hQ : |reducedQ can φ| ≤ |q0| + |q1| + |q2| + |q3| := by
    rw [show reducedQ can φ = q0 + q1 * φ + q2 * φ ^ 2 + q3 * φ ^ 3 by
      simp [reducedQ, q0, q1, q2, q3]; ring]; exact poly3_abs_le hφ
  rw [show 1 - reducedD can φ * reducedQ can φ =
    (1 - Dp * reducedQ can φ) - (reducedD can φ - Dp) * reducedQ can φ by ring]
  linarith [abs_sub_bound h1_DpQ (abs_mul_bound hD_diff hQ)]
private lemma eps_numer_bound (can : RockingCan) (ζ : ℝ) :
    ∃ C ≥ 0, ∀ φ ∈ Set.Ioo (0 : ℝ) 1,
      |((ζ - Real.cos φ) * (ζ * Real.cos φ - 1) -
          (ζ - 1) ^ 2 * (Real.sin φ / φ) ^ 3 * reducedD can φ * reducedQ can φ) / φ ^ 3| ≤
        C * φ := by
  obtain ⟨C_DQ, hCDQ, hDQ⟩ := inv_D_sub_Q_bound can
  let C := |ζ / 4| + (ζ ^ 2 + 1 + 2 * |ζ|) / 24 + (ζ - 1) ^ 2 * (1 / 12 + 3 / 120 + C_DQ)
  refine ⟨C, by positivity, fun φ hφ ↦ ?_⟩
  have hφ3 := pow_pos hφ.1 3; have hφ4 := pow_pos hφ.1 4
  have h4pos : |φ ^ 4| ≤ φ ^ 4 := (abs_of_pos hφ4).le
  have hrsp : |Real.sin φ / φ - (1 - φ ^ 2 / 6)| ≤ φ ^ 4 / 120 := by
    have hs := abs_sin_sub_id_add_cube_div_six_le φ; rw [abs_of_pos hφ.1] at hs
    rw [show Real.sin φ / φ - (1 - φ ^ 2 / 6) = (Real.sin φ - (φ - φ ^ 3 / 6)) / φ by
      field_simp [hφ.1.ne'], abs_div, abs_of_pos hφ.1, div_le_iff₀ hφ.1]
    linarith [show φ ^ 4 / 120 * φ = φ ^ 5 / 120 by ring]
  have hsp1 : |Real.sin φ / φ| ≤ 1 := by
    rw [abs_div, abs_of_pos hφ.1, div_le_one hφ.1]
    simpa [abs_of_pos hφ.1] using Real.abs_sin_le_abs (x := φ)
  have hsp01 : |1 - φ ^ 2 / 6| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [hφ.1, hφ.2]
  have h1_sp3 : |(1 - φ ^ 2 / 2) - (Real.sin φ / φ) ^ 3| ≤ (1 / 12 + 3 / 120) * φ ^ 4 := by
    let sp0 := 1 - φ ^ 2 / 6
    have hp1 : |(1 - φ ^ 2 / 2) - sp0 ^ 3| ≤ (1 / 12) * φ ^ 4 := by
      have hbd : |-1 / 12 + φ ^ 2 / 216| ≤ 1 / 12 := by
        rw [abs_le]; constructor <;> nlinarith [hφ.1, hφ.2]
      rw [show (1 - φ ^ 2 / 2) - sp0 ^ 3 = φ ^ 4 * (-1 / 12 + φ ^ 2 / 216) by simp [sp0]; ring]
      simpa [mul_comm] using abs_mul_bound h4pos hbd
    have hp2 : |sp0 ^ 3 - (Real.sin φ / φ) ^ 3| ≤ (3 / 120) * φ ^ 4 := by
      rw [show sp0 ^ 3 - (Real.sin φ / φ) ^ 3 = -(Real.sin φ / φ - sp0) *
        (sp0 ^ 2 + sp0 * (Real.sin φ / φ) + (Real.sin φ / φ) ^ 2) by ring]
      have hs02 : |sp0 ^ 2| ≤ 1 := by rw [sq]; simpa using abs_mul_bound hsp01 hsp01
      have hs2 : |(Real.sin φ / φ) ^ 2| ≤ 1 := by rw [sq]; simpa using abs_mul_bound hsp1 hsp1
      have hsum : |sp0 ^ 2 + sp0 * (Real.sin φ / φ) + (Real.sin φ / φ) ^ 2| ≤ 3 := by
        linarith [abs_add_bound (abs_add_bound hs02 (abs_mul_bound hsp01 hsp1)) hs2]
      linarith [abs_mul_bound (show |-(Real.sin φ / φ - sp0)| ≤ φ ^ 4 / 120 by
        rw [abs_neg]; exact hrsp) hsum]
    rw [show (1 - φ ^ 2 / 2) - (Real.sin φ / φ) ^ 3 =
      ((1 - φ ^ 2 / 2) - sp0 ^ 3) + (sp0 ^ 3 - (Real.sin φ / φ) ^ 3) by ring]
    linarith [abs_add_bound hp1 hp2]
  have hzc : |(ζ - Real.cos φ) * (ζ * Real.cos φ - 1) - (ζ - 1) ^ 2 * (1 - φ ^ 2 / 2)| ≤
      (|ζ / 4| + (ζ ^ 2 + 1 + 2 * |ζ|) / 24) * φ ^ 4 := by
    have h12 : |1 - φ ^ 2 / 2| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [hφ.1, hφ.2]
    have hfac : |ζ ^ 2 + 1 - ζ * (Real.cos φ + (1 - φ ^ 2 / 2))| ≤ ζ ^ 2 + 1 + 2 * |ζ| := by
      linarith [abs_sub_bound (show |ζ ^ 2 + 1| ≤ ζ ^ 2 + 1 by rw [abs_of_nonneg (by positivity)])
        (abs_mul_bound (le_refl |ζ|) (abs_add_bound (Real.abs_cos_le_one φ) h12))]
    rw [show (ζ - Real.cos φ) * (ζ * Real.cos φ - 1) - (ζ - 1) ^ 2 * (1 - φ ^ 2 / 2) =
      -(ζ / 4) * φ ^ 4 + (Real.cos φ - (1 - φ ^ 2 / 2)) *
        (ζ ^ 2 + 1 - ζ * (Real.cos φ + (1 - φ ^ 2 / 2))) by ring]
    have ht1 : |-(ζ / 4) * φ ^ 4| ≤ |ζ / 4| * φ ^ 4 := by rw [abs_mul, abs_neg, abs_of_pos hφ4]
    linarith [abs_add_bound ht1 (abs_mul_bound (abs_cos_sub_one_add_sq_div_two_le φ) hfac)]
  have hsp3 : |(Real.sin φ / φ) ^ 3| ≤ 1 := by
    rw [pow_succ, pow_succ, pow_one]
    simpa [mul_one] using abs_mul_bound (abs_mul_bound hsp1 hsp1) hsp1
  have hFt : |(ζ - Real.cos φ) * (ζ * Real.cos φ - 1) -
      (ζ - 1) ^ 2 * (Real.sin φ / φ) ^ 3 * reducedD can φ * reducedQ can φ| ≤ C * φ ^ 4 := by
    rw [show (ζ - Real.cos φ) * (ζ * Real.cos φ - 1) -
      (ζ - 1) ^ 2 * (Real.sin φ / φ) ^ 3 * reducedD can φ * reducedQ can φ =
      ((ζ - Real.cos φ) * (ζ * Real.cos φ - 1) - (ζ - 1) ^ 2 * (1 - φ ^ 2 / 2)) +
        (ζ - 1) ^ 2 * ((1 - φ ^ 2 / 2) - (Real.sin φ / φ) ^ 3) +
        (ζ - 1) ^ 2 * ((Real.sin φ / φ) ^ 3 * (1 - reducedD can φ * reducedQ can φ)) by ring]
    have hz : |(ζ - 1) ^ 2| ≤ (ζ - 1) ^ 2 := (abs_of_nonneg (sq_nonneg _)).le
    have h3 : |(ζ - 1) ^ 2 * ((Real.sin φ / φ) ^ 3 * (1 - reducedD can φ * reducedQ can φ))| ≤
        (ζ - 1) ^ 2 * (C_DQ * φ ^ 4) :=
      abs_mul_bound hz (by simpa [one_mul] using abs_mul_bound hsp3 (hDQ φ hφ))
    dsimp only [C]; linarith [abs_add_bound (abs_add_bound hzc (abs_mul_bound hz h1_sp3)) h3]
  rw [abs_div, abs_of_pos hφ3, div_le_iff₀ hφ3]; linarith [show C * φ * φ ^ 3 = C * φ ^ 4 by ring]

namespace RockingCan

section AsymptoticsAndFriction

variable (can : RockingCan)
/-- Small-$\phi$ angular-momentum asymptotics:
$H_z^{\mathcal{B}} - c (\Theta + \Psi) = O(\phi^2)$ and
$H_z^{\mathcal{G}} - c (\Theta + \Psi) = O(\phi^2)$ as $\phi \to 0$. -/
theorem angMom_asymptotics {Ψ Θ : ℝ → ℝ}
    (hΨ : Ψ =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ))) (hΘ : Θ =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ))) :
    (fun φ ↦ can.angMomB (Ψ φ) (Θ φ) φ - can.c * (Θ φ + Ψ φ)) =O[𝓝 (0 : ℝ)]
        (fun φ ↦ φ ^ 2) ∧
      (fun φ ↦ can.angMomG (Ψ φ) (Θ φ) φ - can.c * (Θ φ + Ψ φ)) =O[𝓝 (0 : ℝ)]
        (fun φ ↦ φ ^ 2) := by
  have hcos_sub : (fun φ : ℝ ↦ Real.cos φ - 1) =O[𝓝 0] (fun φ ↦ φ ^ 2) :=
    Asymptotics.IsBigO.of_bound (1 / 2) (Filter.Eventually.of_forall fun φ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg φ), abs_le]
      constructor <;> linarith [Real.one_sub_sq_div_two_le_cos (x := φ), Real.cos_le_one φ,
        sq_nonneg φ])
  have hsin_sq : (fun φ : ℝ ↦ Real.sin φ ^ 2) =O[𝓝 0] (fun φ ↦ φ ^ 2) :=
    Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun φ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg φ), one_mul]; exact Real.sin_sq_le_sq)
  have hcos_sq : (fun φ : ℝ ↦ Real.cos φ ^ 2 - 1) =O[𝓝 0] (fun φ ↦ φ ^ 2) :=
    Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun φ ↦ by
      rw [show Real.cos φ ^ 2 - 1 = -Real.sin φ ^ 2 by linarith [Real.sin_sq_add_cos_sq φ],
        Real.norm_eq_abs, abs_neg, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _),
        abs_of_nonneg (sq_nonneg φ), one_mul]; exact Real.sin_sq_le_sq)
  constructor
  · rw [show (fun φ ↦ can.angMomB (Ψ φ) (Θ φ) φ - can.c * (Θ φ + Ψ φ)) =
      fun φ ↦ can.c * Ψ φ * (Real.cos φ - 1) by ext φ; rw [angMomB_def]; ring]
    simpa using (hΨ.const_mul_left can.c).mul hcos_sub
  · rw [show (fun φ ↦ can.angMomG (Ψ φ) (Θ φ) φ - can.c * (Θ φ + Ψ φ)) = fun φ ↦
      can.a * Ψ φ * Real.sin φ ^ 2 + can.c * Ψ φ * (Real.cos φ ^ 2 - 1) +
        can.c * Θ φ * (Real.cos φ - 1) by ext φ; rw [angMomG_def]; ring]
    simpa using (((hΨ.const_mul_left can.a).mul hsin_sq).add
      ((hΨ.const_mul_left can.c).mul hcos_sq)).add ((hΘ.const_mul_left can.c).mul hcos_sub)
/-- Fourth-order small-$\phi$ Taylor expansion of $H_z^{\mathcal{B}}$ and $H_z^{\mathcal{G}}$:
$H_z^{\mathcal{B}} - (c(\Theta + \Psi) - \frac{c \Psi}{2} \phi^2) = O(\phi^4)$ and
$H_z^{\mathcal{G}} - (c(\Theta + \Psi) + (-\frac{c}{2}(\Theta + 2 \Psi) + a \Psi)\phi^2) =
O(\phi^4)$ as $\phi \to 0$. -/
theorem angMom_fourth_order_asymptotics {Ψ Θ : ℝ → ℝ}
    (hΨ : Ψ =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ))) (hΘ : Θ =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ))) :
    (fun φ ↦ can.angMomB (Ψ φ) (Θ φ) φ -
        (can.c * (Θ φ + Ψ φ) - can.c * Ψ φ * φ ^ 2 / 2)) =O[𝓝 (0 : ℝ)] (fun φ ↦ φ ^ 4) ∧
      (fun φ ↦ can.angMomG (Ψ φ) (Θ φ) φ -
        (can.c * (Θ φ + Ψ φ) + (-can.c / 2 * (Θ φ + 2 * Ψ φ) + can.a * Ψ φ) * φ ^ 2))
        =O[𝓝 (0 : ℝ)] (fun φ ↦ φ ^ 4) := by
  have hcos4 : (fun φ : ℝ ↦ Real.cos φ - (1 - φ ^ 2 / 2)) =O[𝓝 0] (fun φ ↦ φ ^ 4) :=
    Asymptotics.IsBigO.of_bound (1 / 24) (Filter.Eventually.of_forall fun φ ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ φ ^ 4)]
      linarith [abs_cos_sub_one_add_sq_div_two_le φ])
  have hsin_sq4 : (fun φ : ℝ ↦ Real.sin φ ^ 2 - φ ^ 2) =O[𝓝 0] (fun φ ↦ φ ^ 4) := by
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun φ ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ φ ^ 4), one_mul]
    have hcos2 : |Real.cos (2 * φ) - (1 - (2 * φ) ^ 2 / 2)| ≤ (2 / 3 : ℝ) * φ ^ 4 := by
      linarith [abs_cos_sub_one_add_sq_div_two_le (2 * φ),
        show (2 * φ) ^ 4 / 24 = (2 / 3 : ℝ) * φ ^ 4 by ring]
    have hid : Real.sin φ ^ 2 - φ ^ 2 = -(Real.cos (2 * φ) - (1 - (2 * φ) ^ 2 / 2)) / 2 := by
      rw [Real.cos_two_mul']; linear_combination (1 / 2 : ℝ) * Real.sin_sq_add_cos_sq φ
    rw [hid, abs_div, abs_neg, show |(2 : ℝ)| = 2 by norm_num,
      div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact hcos2.trans (by linarith [show (0 : ℝ) ≤ φ ^ 4 by positivity])
  constructor
  · rw [show (fun φ ↦ can.angMomB (Ψ φ) (Θ φ) φ -
        (can.c * (Θ φ + Ψ φ) - can.c * Ψ φ * φ ^ 2 / 2)) =
      fun φ ↦ can.c * Ψ φ * (Real.cos φ - (1 - φ ^ 2 / 2)) by ext φ; rw [angMomB_def]; ring]
    simpa using (hΨ.const_mul_left can.c).mul hcos4
  · rw [show (fun φ ↦ can.angMomG (Ψ φ) (Θ φ) φ -
        (can.c * (Θ φ + Ψ φ) + (-can.c / 2 * (Θ φ + 2 * Ψ φ) + can.a * Ψ φ) * φ ^ 2)) =
      fun φ ↦ (can.a - can.c) * Ψ φ * (Real.sin φ ^ 2 - φ ^ 2) +
        can.c * Θ φ * (Real.cos φ - (1 - φ ^ 2 / 2)) by
      ext φ; rw [angMomG_def]; linear_combination can.c * Ψ φ * Real.sin_sq_add_cos_sq φ]
    simpa using ((hΨ.const_mul_left (can.a - can.c)).mul hsin_sq4).add
      ((hΘ.const_mul_left can.c).mul hcos4)
/-- Small-$\phi$ singular asymptotic expansion of `frictionlessReducedRHS` as $\phi \to 0^+$. -/
theorem frictionlessReducedRHS_isBigO (ε ζ Φ : ℝ) :
    (fun φ ↦ can.frictionlessReducedRHS ε ζ φ Φ -
        (ε * (can.alpha3 ζ / φ ^ 3 + can.alpha2 ζ / φ ^ 2 + can.alpha1 ζ / φ + can.alpha0 ζ) +
          (can.h * Φ ^ 2 - 1) / (can.a + 1))) =O[𝓝[>] (0 : ℝ)] (fun φ ↦ φ) := by
  obtain ⟨C_N, hCN, hN⟩ := eps_numer_bound can ζ
  have ha := can.a_pos; have ha1 : 0 < can.a + 1 := by linarith
  have ha_ne := ha.ne'; have ha1_ne := ha1.ne'; let C_uv := 1 + can.h
  let C_0 := (can.a + 1) * (Φ ^ 2 * C_uv + Φ ^ 2 * can.h * C_uv + Φ ^ 2 * C_uv ^ 2 + C_uv) +
    |can.h * Φ ^ 2 - 1| * (2 * C_uv + C_uv ^ 2)
  let C_tot := |ε| / (can.a * (5 / 6) ^ 3 * can.a) * C_N + C_0 / ((can.a + 1) * can.a)
  refine Asymptotics.IsBigO.of_bound C_tot
    (Filter.mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun φ hφ ↦ ?_)
  have hφ0 := hφ.1.ne'; have hφ2 : φ ^ 2 ≤ 1 := by nlinarith [hφ.1, hφ.2]
  have hs_ge : (5 / 6 : ℝ) * φ ≤ Real.sin φ := by nlinarith [Real.sin_ge_sub_cube hφ.1.le, hφ.1]
  have hsin0 : Real.sin φ ≠ 0 := by linarith [hφ.1]
  have hD_ge : can.a ≤ reducedD can φ := le_add_of_nonneg_right (sq_nonneg _)
  have hD0 : reducedD can φ ≠ 0 := (lt_of_lt_of_le ha hD_ge).ne'
  have hsp_ge : (5 / 6 : ℝ) ≤ Real.sin φ / φ := (le_div_iff₀ hφ.1).mpr hs_ge
  have hden_pos : 0 < can.a * (5 / 6) ^ 3 * can.a := by positivity
  have hden_ge : can.a * (5 / 6) ^ 3 * can.a ≤ can.a * (Real.sin φ / φ) ^ 3 * reducedD can φ :=
    mul_le_mul (mul_le_mul_of_nonneg_left (by gcongr) ha.le) hD_ge (by positivity) (by positivity)
  have hsp_inv : |1 / (can.a * (Real.sin φ / φ) ^ 3 * reducedD can φ)| ≤
      1 / (can.a * (5 / 6) ^ 3 * can.a) := by
    rw [abs_div, abs_one, abs_of_pos (lt_of_lt_of_le hden_pos hden_ge)]
    exact one_div_le_one_div_of_le hden_pos hden_ge
  have h1D_inv : |1 / ((can.a + 1) * reducedD can φ)| ≤ 1 / ((can.a + 1) * can.a) := by
    rw [abs_div, abs_one, abs_of_pos (mul_pos ha1 (lt_of_lt_of_le ha hD_ge))]
    exact one_div_le_one_div_of_le (mul_pos ha1 ha) (mul_le_mul_of_nonneg_left hD_ge ha1.le)
  have hsin_le : |Real.sin φ| ≤ φ := by simpa [abs_of_pos hφ.1] using Real.abs_sin_le_abs (x := φ)
  have hcos_le : |Real.cos φ - 1| ≤ φ := by
    rw [abs_le]; constructor <;> linarith [Real.one_sub_sq_div_two_le_cos (x := φ),
      Real.cos_le_one φ, sq_nonneg φ, show φ ^ 2 ≤ φ by nlinarith [hφ.1, hφ.2]]
  let u := Real.sin φ + can.h * (Real.cos φ - 1); let v := (Real.cos φ - 1) - can.h * Real.sin φ
  have hh0 : |can.h| ≤ can.h := (abs_of_nonneg can.h_pos.le).le
  have hu : |u| ≤ C_uv * φ := by linarith [abs_add_bound hsin_le (abs_mul_bound hh0 hcos_le)]
  have hv : |v| ≤ C_uv * φ := by linarith [abs_sub_bound hcos_le (abs_mul_bound hh0 hsin_le)]
  have hv1 : |v| ≤ C_uv := by nlinarith [hφ.2, can.h_pos]
  have hu1 : |u| ≤ C_uv := by nlinarith [hφ.2, can.h_pos]
  have hN0 : |((Real.sin φ + can.h * Real.cos φ) * (Real.cos φ - can.h * Real.sin φ) * Φ ^ 2 -
      (Real.cos φ - can.h * Real.sin φ)) * (can.a + 1) - (can.h * Φ ^ 2 - 1) * reducedD can φ| ≤
      C_0 * φ := by
    rw [show ((Real.sin φ + can.h * Real.cos φ) * (Real.cos φ - can.h * Real.sin φ) * Φ ^ 2 -
        (Real.cos φ - can.h * Real.sin φ)) * (can.a + 1) - (can.h * Φ ^ 2 - 1) * reducedD can φ =
      (can.a + 1) * (Φ ^ 2 * u + Φ ^ 2 * can.h * v + Φ ^ 2 * (u * v) - v) -
        (can.h * Φ ^ 2 - 1) * (2 * v + v * v) by simp [reducedD, u, v]; ring]
    have hP2 : |Φ ^ 2| ≤ Φ ^ 2 := (abs_of_nonneg (sq_nonneg Φ)).le
    have hP2h : |Φ ^ 2 * can.h| ≤ Φ ^ 2 * can.h :=
      (abs_of_nonneg (mul_nonneg (sq_nonneg Φ) can.h_pos.le)).le
    have hA1 : |Φ ^ 2 * u + Φ ^ 2 * can.h * v + Φ ^ 2 * (u * v) - v| ≤
        (Φ ^ 2 * C_uv + Φ ^ 2 * can.h * C_uv + Φ ^ 2 * C_uv ^ 2 + C_uv) * φ := by
      linarith [abs_sub_bound (abs_add_bound (abs_add_bound (abs_mul_bound hP2 hu)
        (abs_mul_bound hP2h hv)) (abs_mul_bound hP2 (abs_mul_bound hu1 hv))) hv]
    have hA2 : |2 * v + v * v| ≤ (2 * C_uv + C_uv ^ 2) * φ := by
      linarith [abs_add_bound (abs_mul_bound (show |(2 : ℝ)| ≤ 2 by norm_num) hv)
        (abs_mul_bound hv1 hv)]
    dsimp only [C_0]; linarith [abs_sub_bound (abs_mul_bound (abs_of_pos ha1).le hA1)
      (abs_mul_bound (le_refl |can.h * Φ ^ 2 - 1|) hA2)]
  have hQ_eq : can.alpha3 ζ / φ ^ 3 + can.alpha2 ζ / φ ^ 2 + can.alpha1 ζ / φ + can.alpha0 ζ =
      (ζ - 1) ^ 2 * reducedQ can φ / (can.a * φ ^ 3) := by
    rw [alpha3_def, alpha2_def, alpha1_def, alpha0_def]; dsimp only [reducedQ]
    rw [alpha3_def, alpha2_def, alpha1_def, alpha0_def]; field_simp [ha_ne, ha1_ne, hφ0]; ring
  have hSplit : can.frictionlessReducedRHS ε ζ φ Φ -
      (ε * (can.alpha3 ζ / φ ^ 3 + can.alpha2 ζ / φ ^ 2 + can.alpha1 ζ / φ + can.alpha0 ζ) +
        (can.h * Φ ^ 2 - 1) / (can.a + 1)) =
      ε * (1 / (can.a * (Real.sin φ / φ) ^ 3 * reducedD can φ)) *
        (((ζ - Real.cos φ) * (ζ * Real.cos φ - 1) -
          (ζ - 1) ^ 2 * (Real.sin φ / φ) ^ 3 * reducedD can φ * reducedQ can φ) / φ ^ 3) +
      (1 / ((can.a + 1) * reducedD can φ)) *
        (((Real.sin φ + can.h * Real.cos φ) * (Real.cos φ - can.h * Real.sin φ) * Φ ^ 2 -
          (Real.cos φ - can.h * Real.sin φ)) * (can.a + 1) -
          (can.h * Φ ^ 2 - 1) * reducedD can φ) := by
    rw [hQ_eq, frictionlessReducedRHS_def, show can.a +
      (Real.cos φ - can.h * Real.sin φ) ^ 2 = reducedD can φ by rfl]
    field_simp [ha_ne, ha1_ne, hφ0, hsin0, hD0]; ring
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_of_pos hφ.1]; rw [hSplit]
  have hfin := abs_add_bound (abs_mul_bound (abs_mul_bound (le_refl |ε|) hsp_inv) (hN φ hφ))
    (abs_mul_bound h1D_inv hN0)
  dsimp only [C_tot]; rw [div_eq_mul_inv (C_0 : ℝ) _, div_eq_mul_inv |ε| _] at *
  linarith [show |ε| * (1 / (can.a * (5 / 6) ^ 3 * can.a)) * (C_N * φ) =
      |ε| * (can.a * (5 / 6) ^ 3 * can.a)⁻¹ * C_N * φ by ring,
    show (1 / ((can.a + 1) * can.a)) * (C_0 * φ) = C_0 * ((can.a + 1) * can.a)⁻¹ * φ by ring]
/-- Tangential horizontal friction force $F_y^{\mathcal{I}}$ in the intermediate frame. -/
def tangentialFrictionI (Ψ Θ Φ φ : ℝ) : ℝ :=
  -can.mass * can.gravity * can.k * Φ *
    (can.a * Ψ * Real.sin φ + can.c * can.h * (Ψ * Real.cos φ + Θ))
theorem tangentialFrictionI_def (Ψ Θ Φ φ : ℝ) : can.tangentialFrictionI Ψ Θ Φ φ =
    -can.mass * can.gravity * can.k * Φ *
      (can.a * Ψ * Real.sin φ + can.c * can.h * (Ψ * Real.cos φ + Θ)) := by rfl
/-- Along any non-dimensional solution, `(rotGI ψ *ᵥ contactForceG) 1` equals
`tangentialFrictionI Ψ Θ Φ φ`. -/
theorem rotGI_contactForceG_one_eq_tangentialFrictionI {ψ φ Ψ Θ Φ dΨ dΘ dΦ : ℝ}
    (hn1 : dΨ * Real.sin φ = can.nondimPsiRHS Ψ Θ Φ φ)
    (hn2 : dΘ * Real.sin φ = can.nondimThetaRHS Ψ Θ Φ φ) (hsin : Real.sin φ ≠ 0) :
    (rotGI ψ).mulVec (can.contactForceG ψ φ (Ψ / can.timeScale) (Φ / can.timeScale)
        (Θ / can.timeScale) (dΨ / can.timeScale ^ 2) (dΦ / can.timeScale ^ 2)
        (dΘ / can.timeScale ^ 2)) 1 = can.tangentialFrictionI Ψ Θ Φ φ := by
  rw [rotGI_mulVec_contactForceG, Matrix.cons_val_one, Matrix.cons_val_zero,
    accelCoeffM_eq_gravity_mul_nondimAccelM, tangentialFrictionI_def,
    show -can.mass * can.gravity * can.k * Φ *
      (can.a * Ψ * Real.sin φ + can.c * can.h * (Ψ * Real.cos φ + Θ)) =
      can.mass * (can.gravity * (-can.k * Φ *
        (can.a * Ψ * Real.sin φ + can.c * can.h * (Ψ * Real.cos φ + Θ)))) by ring]
  congr 2; apply mul_left_cancel₀ hsin
  rw [nondimAccelM_def]; rw [nondimPsiRHS_def, cP_def] at hn1
  rw [nondimThetaRHS_def, aP_def, cP_def] at hn2
  have hsc := Real.sin_sq_add_cos_sq φ; rw [Real.sin_two_mul] at hn2
  linear_combination (Real.cos φ - can.h * Real.sin φ) * hn1 + hn2 - 2 * Φ * Ψ * hsc
/-- Small-$\phi$ leading-order asymptotic $F_y^{\mathcal{I}} - (-m g k c h \Phi (\Psi + \Theta))
= O(\phi)$ as $\phi \to 0$. -/
theorem tangentialFrictionI_isBigO {Ψ Θ Φ : ℝ → ℝ}
    (hΨ : Ψ =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ))) (hΦ : Φ =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ))) :
    (fun φ ↦ can.tangentialFrictionI (Ψ φ) (Θ φ) (Φ φ) φ -
        (-can.mass * can.gravity * can.k * Φ φ * can.c * can.h * (Ψ φ + Θ φ))) =O[𝓝 (0 : ℝ)]
      (fun φ ↦ φ) := by
  have hsin : (fun φ : ℝ ↦ Real.sin φ) =O[𝓝 0] (fun φ ↦ φ) := Asymptotics.IsBigO.of_bound 1
    (Filter.Eventually.of_forall fun φ ↦ by simpa using Real.abs_sin_le_abs)
  have hcos : (fun φ : ℝ ↦ Real.cos φ - 1) =O[𝓝 0] (fun φ ↦ φ) := by
    refine Asymptotics.IsBigO.of_bound (1 / 2) (Filter.mem_of_superset (Ioo_mem_nhds
      (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)) fun φ hφ ↦ ?_)
    simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, abs_le]
    have hsq : φ ^ 2 ≤ |φ| := by rw [← sq_abs]; nlinarith [abs_nonneg φ, abs_lt.mpr hφ]
    constructor <;> linarith [Real.one_sub_sq_div_two_le_cos (x := φ), Real.cos_le_one φ]
  rw [show (fun φ ↦ can.tangentialFrictionI (Ψ φ) (Θ φ) (Φ φ) φ -
      (-can.mass * can.gravity * can.k * Φ φ * can.c * can.h * (Ψ φ + Θ φ))) =
      fun φ ↦ (-can.mass * can.gravity * can.k) * (Φ φ * Ψ φ) *
        (can.a * Real.sin φ + can.c * can.h * (Real.cos φ - 1)) by
    ext φ; rw [tangentialFrictionI_def]; ring]
  have hΦΨ : (fun φ ↦ Φ φ * Ψ φ) =O[𝓝 0] (fun _ ↦ (1 : ℝ)) := by simpa using hΦ.mul hΨ
  simpa using (hΦΨ.const_mul_left (-can.mass * can.gravity * can.k)).mul
    ((hsin.const_mul_left can.a).add (hcos.const_mul_left (can.c * can.h)))

end AsymptoticsAndFriction

end RockingCan

/-! ### Discrepancy Counterexamples on `benchmarkCan` -/
/-- Along an exact solution of all three frictionless Euler–Lagrange equations on
`RockingCan.benchmarkCan`, replacing $\dot{\psi}^2$ by $\dot{\psi}$ violates the
$\phi$-equation. -/
theorem printed_frictionless_el_phi_ne_zero_benchmark :
    let can := RockingCan.benchmarkCan
    let φ : ℝ → ℝ := fun _ ↦ Real.pi / 4; let ψ : ℝ → ℝ := fun t ↦ 2 * t
    let dθ₀ : ℝ := (4 * (can.transverseInertia - can.axialInertia) * Real.sin (Real.pi / 4) *
        Real.cos (Real.pi / 4) - can.mass * can.gravity *
        (can.radius * Real.cos (Real.pi / 4) - can.halfHeight * Real.sin (Real.pi / 4))) /
      (2 * can.axialInertia * Real.sin (Real.pi / 4))
    let θ : ℝ → ℝ := fun t ↦ dθ₀ * t
    (∀ t, HasDerivAt (fun s ↦ can.frictionlessThetaMom (φ s) (deriv ψ s) (deriv θ s)) 0 t ∧
      HasDerivAt (fun s ↦ can.frictionlessPsiMom (φ s) (deriv ψ s) (deriv θ s)) 0 t ∧
      HasDerivAt (fun s ↦ can.frictionlessPhiMom (φ s) (deriv φ s))
        (can.frictionlessPhiForce (φ t) (deriv ψ t) (deriv φ t) (deriv θ t)) t) ∧
    ((can.transverseInertia +
        can.mass * (can.radius * Real.cos (φ 0) - can.halfHeight * Real.sin (φ 0)) ^ 2) * 0 -
      can.mass * deriv φ 0 ^ 2 * (can.radius * Real.sin (φ 0) + can.halfHeight * Real.cos (φ 0)) *
        (can.radius * Real.cos (φ 0) - can.halfHeight * Real.sin (φ 0)) -
      deriv ψ 0 * (can.transverseInertia - can.axialInertia) * Real.sin (φ 0) * Real.cos (φ 0) +
      can.axialInertia * deriv θ 0 * deriv ψ 0 * Real.sin (φ 0) +
      can.mass * can.gravity *
        (can.radius * Real.cos (φ 0) - can.halfHeight * Real.sin (φ 0)) ≠ 0) := by
  intro can φ ψ dθ₀ θ
  have hdφ : ∀ s, deriv φ s = 0 := fun s ↦ (hasDerivAt_const s (Real.pi / 4)).deriv
  have hdψ : ∀ s, deriv ψ s = 2 := fun s ↦ by simp [ψ]
  have hdθ : ∀ s, deriv θ s = dθ₀ := fun s ↦ by simp [θ]
  have hs4 := Real.sin_pi_div_four; have hc4 := Real.cos_pi_div_four
  have hsin_ne : Real.sin (Real.pi / 4) ≠ 0 := by rw [hs4]; positivity
  have hC_ne : can.axialInertia ≠ 0 := can.axialInertia_pos.ne'
  refine ⟨fun t ↦ ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [show (fun s ↦ can.frictionlessThetaMom (φ s) (deriv ψ s) (deriv θ s)) =
      fun _ ↦ can.axialInertia * (2 * Real.cos (Real.pi / 4) + dθ₀) by
        ext s; rw [RockingCan.frictionlessThetaMom_def, hdψ, hdθ]]
    exact hasDerivAt_const t _
  · rw [show (fun s ↦ can.frictionlessPsiMom (φ s) (deriv ψ s) (deriv θ s)) =
      fun _ ↦ can.transverseInertia * 2 * Real.sin (Real.pi / 4) ^ 2 +
        can.axialInertia * Real.cos (Real.pi / 4) * (2 * Real.cos (Real.pi / 4) + dθ₀) by
          ext s; rw [RockingCan.frictionlessPsiMom_def, hdψ, hdθ]]
    exact hasDerivAt_const t _
  · rw [show (fun s ↦ can.frictionlessPhiMom (φ s) (deriv φ s)) = fun _ ↦ 0 by
        ext s; rw [RockingCan.frictionlessPhiMom_def, hdφ, mul_zero],
      RockingCan.frictionlessPhiForce_def, hdφ, hdψ, hdθ, ← show (0 : ℝ) = -can.mass * 0 ^ 2 *
        (can.radius * Real.cos (Real.pi / 4) - can.halfHeight * Real.sin (Real.pi / 4)) *
        (can.radius * Real.sin (Real.pi / 4) + can.halfHeight * Real.cos (Real.pi / 4)) +
      can.transverseInertia * 2 ^ 2 * Real.sin (Real.pi / 4) * Real.cos (Real.pi / 4) -
      can.axialInertia * 2 * Real.sin (Real.pi / 4) * (2 * Real.cos (Real.pi / 4) + dθ₀) -
      can.mass * can.gravity *
        (can.radius * Real.cos (Real.pi / 4) - can.halfHeight * Real.sin (Real.pi / 4)) by
      dsimp only [dθ₀]; field_simp [hC_ne, hsin_ne]; ring]
    exact hasDerivAt_const t 0
  · rw [hdφ, hdψ, hdθ, show (can.transverseInertia + can.mass * (can.radius * Real.cos (Real.pi /
        4) - can.halfHeight * Real.sin (Real.pi / 4)) ^ 2) * 0 - can.mass * 0 ^ 2 *
        (can.radius * Real.sin (Real.pi / 4) + can.halfHeight * Real.cos (Real.pi / 4)) *
        (can.radius * Real.cos (Real.pi / 4) - can.halfHeight * Real.sin (Real.pi / 4)) -
      2 * (can.transverseInertia - can.axialInertia) * Real.sin (Real.pi / 4) *
        Real.cos (Real.pi / 4) + can.axialInertia * dθ₀ * 2 * Real.sin (Real.pi / 4) +
      can.mass * can.gravity *
        (can.radius * Real.cos (Real.pi / 4) - can.halfHeight * Real.sin (Real.pi / 4)) =
      can.transverseInertia - can.axialInertia by
      dsimp only [dθ₀]; field_simp [hC_ne, hsin_ne]; rw [hs4, hc4]; ring_nf
      rw [Real.sq_sqrt (by norm_num)]; ring]
    simp only [can, RockingCan.benchmarkCan_transverseInertia,
      RockingCan.benchmarkCan_axialInertia]; norm_num
/-- Replacing $c (\Theta + \Psi)$ by $c (\Theta + \Phi)$ fails to match $H_z^{\mathcal{B}}$ to
$O(\phi^2)$ on `RockingCan.benchmarkCan`. -/
theorem printed_angMomB_approx_not_isBigO_benchmark :
    ¬ ((fun φ ↦ RockingCan.benchmarkCan.angMomB 1 0 φ -
          RockingCan.benchmarkCan.c * (0 + 0)) =O[𝓝 (0 : ℝ)] (fun φ ↦ φ ^ 2)) := by
  intro h; have h0 : ContinuousAt (fun φ : ℝ ↦ φ ^ 2) 0 := by fun_prop
  have hlim : Filter.Tendsto (fun φ ↦ RockingCan.benchmarkCan.angMomB 1 0 φ -
      RockingCan.benchmarkCan.c * (0 + 0)) (𝓝 (0 : ℝ)) (𝓝 0) :=
    h.trans_tendsto (by simpa using h0.tendsto)
  have hc : ContinuousAt (fun φ : ℝ ↦ RockingCan.benchmarkCan.c * Real.cos φ) 0 := by fun_prop
  have hval : Filter.Tendsto (fun φ ↦ RockingCan.benchmarkCan.angMomB 1 0 φ -
      RockingCan.benchmarkCan.c * (0 + 0)) (𝓝 (0 : ℝ)) (𝓝 RockingCan.benchmarkCan.c) := by
    simpa [RockingCan.angMomB_def] using hc.tendsto
  exact RockingCan.benchmarkCan.c_pos.ne' (tendsto_nhds_unique hval hlim)
/-- At $\phi = \pi / 2$, $\Psi = 1$, $\Theta = 0$, $\Phi = 1$ on `RockingCan.benchmarkCan`,
`(rotGI 0 *ᵥ contactForceG) 1 < 0` while the unsigned expression is strictly positive. -/
theorem printed_tangentialFriction_sign_ne_benchmark :
    let can := RockingCan.benchmarkCan; let φ : ℝ := Real.pi / 2
    let Ψ : ℝ := 1; let Θ : ℝ := 0; let Φ : ℝ := 1
    let dΨ : ℝ := can.nondimPsiRHS Ψ Θ Φ φ; let dΘ : ℝ := can.nondimThetaRHS Ψ Θ Φ φ
    let FyI := (rotGI 0).mulVec (can.contactForceG 0 φ (Ψ / can.timeScale) (Φ / can.timeScale)
      (Θ / can.timeScale) (dΨ / can.timeScale ^ 2) (0 / can.timeScale ^ 2)
      (dΘ / can.timeScale ^ 2)) 1
    let FyI_printed := can.mass * can.gravity * can.k * Φ *
      (can.a * Ψ * Real.sin φ + can.c * can.h * (Ψ * Real.cos φ + Θ))
    FyI ≠ FyI_printed ∧ FyI < 0 ∧ 0 < FyI_printed := by
  intro can φ Ψ Θ Φ dΨ dΘ FyI FyI_printed
  have hFyI : FyI = can.tangentialFrictionI Ψ Θ Φ φ :=
    can.rotGI_contactForceG_one_eq_tangentialFrictionI (by simp [dΨ, φ]) (by simp [dΘ, φ])
      (by simp [φ])
  have hval_true : FyI = -can.mass * can.gravity * can.k * can.a := by
    rw [hFyI, RockingCan.tangentialFrictionI_def]; simp [Ψ, Θ, Φ, φ]
  have hval_pr : FyI_printed = can.mass * can.gravity * can.k * can.a := by
    simp [FyI_printed, Ψ, Θ, Φ, φ]
  have hpos : 0 < can.mass * can.gravity * can.k * can.a :=
    mul_pos (mul_pos (mul_pos can.mass_pos can.gravity_pos) can.k_pos) can.a_pos
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end Papers.arxiv_2302_08335
