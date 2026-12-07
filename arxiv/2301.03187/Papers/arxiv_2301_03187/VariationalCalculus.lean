module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Oussama Sifour, Soulaimane Berkane, and Abdelhamid Tayebi, "Modeling of Four-Winged Micro
Ornithopters Inspired by Dragonflies", arXiv:2301.03187 (v2), https://arxiv.org/abs/2301.03187.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2301_03187.Energies

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Euler–Lagrange Operators and $\mathrm{SO}(3)$ Variational Families

Formalizes the Euler–Lagrange left-hand side operators and the one-parameter $\mathrm{SO}(3)$
exponential variation family (`\label{eqc1}`, Appendix C) for `arXiv:2301.03187v2`, proved under
standard Lean axioms:

- **Euler–Lagrange partial gradients & LHS operators**: `lagrangianMat`,
  `lagrangian_eq_lagrangianMat`, `lagrangianPosGrad`, `lagrangianLinVelGrad`,
  `lagrangianBodyAngVelGrad`, `lagrangianWingAngVelGrad`, `lagrangianBodyAttRowCrossGrad`,
  `lagrangianWingAttRowCrossGrad`, `elTransLHS`, `elBodyRotLHS`, `elWingRotLHS`.
- **$\mathrm{SO}(3)$ exponential variation family**: `variedConfig`,
  `variedConfig_zero`, `variedBodyAngVel`, `variedWingAngVel`, `variedVelocity`,
  `hasDerivAt_variedBodyAtt_eps`, `hasDerivAt_variedWingAtt_eps`,
  `hasDerivAt_variedBodyAngVel_eps`, `hasDerivAt_variedWingAngVel_eps`.
- **Shared smooth-calculus helpers**: `dotProduct_cross_swap`, `intervalIntegral_sum`,
  `continuous_dot3`, `dotCLM3`, `dotCLM3_apply`, `StateVel`, `lagrangianOnStateVel`, `stateVelOf`,
  `contDiff_expSkewEntry`, `contDiff_mat_iff`, `hasDerivAt_mat_iff`, `contDiff_matMul3`,
  `contDiff_hat3`, `contDiff_lagrangianMat_comp`, `contDiff_lagrangianOnStateVel`,
  `fderiv_lagrangianOnStateVel_apply`, `contDiff_curve_stateVel`,
  `contDiff_momentum_and_continuous_el`, `bodyAngularVel_mul_exp_eq`, `expSkewTimeDerivMat`,
  `hasDerivAt_matrix_mul_entry`.
-/

public section

namespace Papers.arxiv_2301_03187

open Matrix MeasureTheory PaperLib
open TauCeti (crossProductMatrix)
open scoped Matrix intervalIntegral Matrix.Norms.Elementwise

/-! ### 1. Euler–Lagrange Partial Gradients and Left-Hand Side Operators -/

section EulerLagrangeOperators

/-- Ambient-matrix Lagrangian $L = T - U$ on arbitrary $3 \times 3$ matrices `AB`, `Aw i`. -/
noncomputable def lagrangianMat (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (pos : Fin 3 → ℝ) (AB : Matrix (Fin 3) (Fin 3) ℝ)
    (Aw : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) (vel : MultibodyVelocity) : ℝ :=
  bodyKineticEnergy p vel + (∑ i : Fin 4,
    let vi := vel.body.linVel + (AB * crossProductMatrix ℝ vel.body.angVel) *ᵥ
        (geom.mu i + Aw i *ᵥ geom.kappa i) +
      (AB * Aw i * crossProductMatrix ℝ (vel.wings.wingAngVel i)) *ᵥ geom.kappa i
    let ωi := vel.wings.wingAngVel i + (Aw i)ᵀ *ᵥ vel.body.angVel
    (1 / 2 : ℝ) * p.wingMass i * (vi ⬝ᵥ vi) +
      (1 / 2 : ℝ) * (ωi ⬝ᵥ (wingInertiaCOM p geom i *ᵥ ωi))) +
    (p.bodyMass * p.gravity * (stdBasis3 2 ⬝ᵥ pos) + ∑ i : Fin 4, p.wingMass i * p.gravity *
      (stdBasis3 2 ⬝ᵥ (pos + AB *ᵥ (geom.mu i + Aw i *ᵥ geom.kappa i))))
theorem lagrangianMat_def (p : BodyInertiaParams) (geom : OrnithopterGeometry) :
    lagrangianMat p geom = fun pos AB Aw vel ↦ bodyKineticEnergy p vel + (∑ i : Fin 4,
      let vi := vel.body.linVel + (AB * crossProductMatrix ℝ vel.body.angVel) *ᵥ
          (geom.mu i + Aw i *ᵥ geom.kappa i) +
        (AB * Aw i * crossProductMatrix ℝ (vel.wings.wingAngVel i)) *ᵥ geom.kappa i
      let ωi := vel.wings.wingAngVel i + (Aw i)ᵀ *ᵥ vel.body.angVel
      (1 / 2 : ℝ) * p.wingMass i * (vi ⬝ᵥ vi) +
        (1 / 2 : ℝ) * (ωi ⬝ᵥ (wingInertiaCOM p geom i *ᵥ ωi))) +
      (p.bodyMass * p.gravity * (stdBasis3 2 ⬝ᵥ pos) + ∑ i : Fin 4, p.wingMass i * p.gravity *
        (stdBasis3 2 ⬝ᵥ (pos + AB *ᵥ (geom.mu i + Aw i *ᵥ geom.kappa i)))) := by rfl
@[simp, grind =] theorem lagrangianMat_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (pos : Fin 3 → ℝ) (AB : Matrix (Fin 3) (Fin 3) ℝ) (Aw : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ)
    (vel : MultibodyVelocity) : lagrangianMat p geom pos AB Aw vel =
      bodyKineticEnergy p vel + (∑ i : Fin 4,
        let vi := vel.body.linVel + (AB * crossProductMatrix ℝ vel.body.angVel) *ᵥ
            (geom.mu i + Aw i *ᵥ geom.kappa i) +
          (AB * Aw i * crossProductMatrix ℝ (vel.wings.wingAngVel i)) *ᵥ geom.kappa i
        let ωi := vel.wings.wingAngVel i + (Aw i)ᵀ *ᵥ vel.body.angVel
        (1 / 2 : ℝ) * p.wingMass i * (vi ⬝ᵥ vi) +
          (1 / 2 : ℝ) * (ωi ⬝ᵥ (wingInertiaCOM p geom i *ᵥ ωi))) +
      (p.bodyMass * p.gravity * (stdBasis3 2 ⬝ᵥ pos) + ∑ i : Fin 4, p.wingMass i * p.gravity *
        (stdBasis3 2 ⬝ᵥ (pos + AB *ᵥ (geom.mu i + Aw i *ᵥ geom.kappa i)))) := by rfl

/-- On any $\mathrm{SO}(3)$ configuration `cfg`, `lagrangian` coincides with `lagrangianMat`. -/
theorem lagrangian_eq_lagrangianMat (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : lagrangian p geom cfg vel =
      lagrangianMat p geom cfg.body.position (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)
        (fun i ↦ (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) vel := by
  rw [lagrangian_def, ← prop2_kineticEnergy, totalKineticEnergySum_def, totalPotentialEnergy_def,
    lagrangianMat_apply, sub_neg_eq_add]
  simp only [wingKineticEnergy_def, wingComVelInertial_def, wingAngVelInertial_def]

/-- Translational position gradient $\frac{\partial L}{\partial p}(\mathfrak{g}, \xi)$. -/
noncomputable def lagrangianPosGrad (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Fin 3 → ℝ := fun k ↦ fderiv ℝ
  (fun q ↦ lagrangian p geom { cfg with body := { cfg.body with position := q } } vel)
  cfg.body.position (stdBasis3 k)
theorem lagrangianPosGrad_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : lagrangianPosGrad p geom cfg vel =
      fun k ↦ fderiv ℝ (fun q ↦ lagrangian p geom
        { cfg with body := { cfg.body with position := q } } vel) cfg.body.position
        (stdBasis3 k) := by rfl
@[simp, grind =] theorem lagrangianPosGrad_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity) (k : Fin 3) :
    lagrangianPosGrad p geom cfg vel k = fderiv ℝ (fun q ↦ lagrangian p geom
      { cfg with body := { cfg.body with position := q } } vel) cfg.body.position
      (stdBasis3 k) := by rfl

/-- Linear momentum $\frac{\partial L}{\partial \dot{p}}(\mathfrak{g}, \xi)$. -/
noncomputable def lagrangianLinVelGrad (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Fin 3 → ℝ := fun k ↦ fderiv ℝ
  (fun v ↦ lagrangian p geom cfg { vel with body := { vel.body with linVel := v } })
  vel.body.linVel (stdBasis3 k)
theorem lagrangianLinVelGrad_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : lagrangianLinVelGrad p geom cfg vel =
      fun k ↦ fderiv ℝ (fun v ↦ lagrangian p geom cfg
        { vel with body := { vel.body with linVel := v } }) vel.body.linVel
        (stdBasis3 k) := by rfl
@[simp, grind =] theorem lagrangianLinVelGrad_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity) (k : Fin 3) :
    lagrangianLinVelGrad p geom cfg vel k = fderiv ℝ (fun v ↦ lagrangian p geom cfg
      { vel with body := { vel.body with linVel := v } }) vel.body.linVel
      (stdBasis3 k) := by rfl

/-- Main-body angular momentum $\frac{\partial L}{\partial \Omega_B}(\mathfrak{g}, \xi)$. -/
noncomputable def lagrangianBodyAngVelGrad (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Fin 3 → ℝ := fun k ↦ fderiv ℝ
  (fun ω ↦ lagrangian p geom cfg { vel with body := { vel.body with angVel := ω } })
  vel.body.angVel (stdBasis3 k)
theorem lagrangianBodyAngVelGrad_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) : lagrangianBodyAngVelGrad p geom cfg vel =
      fun k ↦ fderiv ℝ (fun ω ↦ lagrangian p geom cfg
        { vel with body := { vel.body with angVel := ω } }) vel.body.angVel
        (stdBasis3 k) := by rfl
@[simp, grind =] theorem lagrangianBodyAngVelGrad_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity) (k : Fin 3) :
    lagrangianBodyAngVelGrad p geom cfg vel k = fderiv ℝ (fun ω ↦ lagrangian p geom cfg
      { vel with body := { vel.body with angVel := ω } }) vel.body.angVel
      (stdBasis3 k) := by rfl

/-- Wing angular momentum $\frac{\partial L}{\partial \Omega_i}(\mathfrak{g}, \xi)$. -/
noncomputable def lagrangianWingAngVelGrad (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) : Fin 3 → ℝ := fun k ↦ fderiv ℝ
  (fun ω ↦ lagrangian p geom cfg
    { vel with wings := { wingAngVel := Function.update vel.wings.wingAngVel i ω } })
  (vel.wings.wingAngVel i) (stdBasis3 k)
theorem lagrangianWingAngVelGrad_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) :
    lagrangianWingAngVelGrad p geom cfg vel i = fun k ↦ fderiv ℝ (fun ω ↦ lagrangian p geom cfg
        { vel with wings := { wingAngVel := Function.update vel.wings.wingAngVel i ω } })
      (vel.wings.wingAngVel i) (stdBasis3 k) := by rfl
@[simp, grind =] theorem lagrangianWingAngVelGrad_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (k : Fin 3) :
    lagrangianWingAngVelGrad p geom cfg vel i k = fderiv ℝ (fun ω ↦ lagrangian p geom cfg
        { vel with wings := { wingAngVel := Function.update vel.wings.wingAngVel i ω } })
      (vel.wings.wingAngVel i) (stdBasis3 k) := by rfl

/-- Body attitude row-cross-gradient $\sum_{j=0}^2 \hat{a}_{bj}\frac{\partial L}{\partial a_{bj}}$
with rows $a_{bj} = A_B^\top e_j$. -/
noncomputable def lagrangianBodyAttRowCrossGrad (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity) : Fin 3 → ℝ :=
  rowCrossGrad (fun M ↦ lagrangianMat p geom cfg.body.position M
    (fun i ↦ (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) vel)
    (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)
theorem lagrangianBodyAttRowCrossGrad_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    lagrangianBodyAttRowCrossGrad p geom cfg vel = rowCrossGrad (fun M ↦ lagrangianMat p geom
      cfg.body.position M (fun i ↦ (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) vel)
      (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
@[simp, grind =] theorem lagrangianBodyAttRowCrossGrad_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity) (k : Fin 3) :
    lagrangianBodyAttRowCrossGrad p geom cfg vel k = (∑ j : Fin 3,
      ((cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ stdBasis3 j) ⨯₃ matrixRowGrad
        (fun M ↦ lagrangianMat p geom cfg.body.position M
          (fun i ↦ (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) vel)
        (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) j) k := by
  rw [lagrangianBodyAttRowCrossGrad_def, rowCrossGrad_apply]

/-- Wing attitude row-cross-gradient $\sum_{j=0}^2 \hat{a}_{ij}\frac{\partial L}{\partial a_{ij}}$
with rows $a_{ij} = A_i^\top e_j$. -/
noncomputable def lagrangianWingAttRowCrossGrad (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) : Fin 3 → ℝ := rowCrossGrad (fun M ↦ lagrangianMat p geom cfg.body.position
  (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)
  (Function.update (fun j ↦ (cfg.wings.wing j : Matrix (Fin 3) (Fin 3) ℝ)) i M) vel)
  (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)
theorem lagrangianWingAttRowCrossGrad_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : MultibodyConfig) (vel : MultibodyVelocity) (i : Fin 4) :
    lagrangianWingAttRowCrossGrad p geom cfg vel i = rowCrossGrad (fun M ↦ lagrangianMat p geom
      cfg.body.position (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)
      (Function.update (fun j ↦ (cfg.wings.wing j : Matrix (Fin 3) (Fin 3) ℝ)) i M) vel)
      (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) := by rfl
@[simp, grind =] theorem lagrangianWingAttRowCrossGrad_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (i : Fin 4) (k : Fin 3) :
    lagrangianWingAttRowCrossGrad p geom cfg vel i k = (∑ j : Fin 3,
      ((cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *ᵥ stdBasis3 j) ⨯₃ matrixRowGrad
        (fun M ↦ lagrangianMat p geom cfg.body.position
          (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ)
          (Function.update (fun l ↦ (cfg.wings.wing l : Matrix (Fin 3) (Fin 3) ℝ)) i M) vel)
        (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) j) k := by
  rw [lagrangianWingAttRowCrossGrad_def, rowCrossGrad_apply]

/-- Translational Euler–Lagrange left-hand side `\label{eq17}`. -/
noncomputable def elTransLHS (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) (t : ℝ) : Fin 3 → ℝ :=
  deriv (fun s ↦ lagrangianLinVelGrad p geom (cfg s) (vel s)) t -
    lagrangianPosGrad p geom (cfg t) (vel t)
theorem elTransLHS_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) : elTransLHS p geom cfg vel =
      fun t ↦ deriv (fun s ↦ lagrangianLinVelGrad p geom (cfg s) (vel s)) t -
        lagrangianPosGrad p geom (cfg t) (vel t) := by rfl
@[simp, grind =] theorem elTransLHS_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) (t : ℝ) (k : Fin 3) :
    elTransLHS p geom cfg vel t k = (deriv (fun s ↦ lagrangianLinVelGrad p geom (cfg s) (vel s)) t
      - lagrangianPosGrad p geom (cfg t) (vel t)) k := by rfl

/-- Body rotational Euler–Lagrange left-hand side (Proposition 3, second equation). -/
noncomputable def elBodyRotLHS (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) (t : ℝ) : Fin 3 → ℝ :=
  deriv (fun s ↦ lagrangianBodyAngVelGrad p geom (cfg s) (vel s)) t +
    (vel t).body.angVel ⨯₃ lagrangianBodyAngVelGrad p geom (cfg t) (vel t) +
    lagrangianBodyAttRowCrossGrad p geom (cfg t) (vel t)
theorem elBodyRotLHS_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) : elBodyRotLHS p geom cfg vel =
      fun t ↦ deriv (fun s ↦ lagrangianBodyAngVelGrad p geom (cfg s) (vel s)) t +
        (vel t).body.angVel ⨯₃ lagrangianBodyAngVelGrad p geom (cfg t) (vel t) +
        lagrangianBodyAttRowCrossGrad p geom (cfg t) (vel t) := by rfl
@[simp, grind =] theorem elBodyRotLHS_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) (t : ℝ) (k : Fin 3) :
    elBodyRotLHS p geom cfg vel t k =
      (deriv (fun s ↦ lagrangianBodyAngVelGrad p geom (cfg s) (vel s)) t +
        (vel t).body.angVel ⨯₃ lagrangianBodyAngVelGrad p geom (cfg t) (vel t) +
        lagrangianBodyAttRowCrossGrad p geom (cfg t) (vel t)) k := by rfl

/-- Wing rotational Euler–Lagrange left-hand side `\label{eq19}`. -/
noncomputable def elWingRotLHS (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) (i : Fin 4) (t : ℝ) : Fin 3 → ℝ :=
  deriv (fun s ↦ lagrangianWingAngVelGrad p geom (cfg s) (vel s) i) t +
    (vel t).wings.wingAngVel i ⨯₃ lagrangianWingAngVelGrad p geom (cfg t) (vel t) i +
    lagrangianWingAttRowCrossGrad p geom (cfg t) (vel t) i
theorem elWingRotLHS_def (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) (i : Fin 4) :
    elWingRotLHS p geom cfg vel i = fun t ↦
      deriv (fun s ↦ lagrangianWingAngVelGrad p geom (cfg s) (vel s) i) t +
        (vel t).wings.wingAngVel i ⨯₃ lagrangianWingAngVelGrad p geom (cfg t) (vel t) i +
        lagrangianWingAttRowCrossGrad p geom (cfg t) (vel t) i := by rfl
@[simp, grind =] theorem elWingRotLHS_apply (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    (cfg : ℝ → MultibodyConfig) (vel : ℝ → MultibodyVelocity) (i : Fin 4) (t : ℝ) (k : Fin 3) :
    elWingRotLHS p geom cfg vel i t k =
      (deriv (fun s ↦ lagrangianWingAngVelGrad p geom (cfg s) (vel s) i) t +
        (vel t).wings.wingAngVel i ⨯₃ lagrangianWingAngVelGrad p geom (cfg t) (vel t) i +
        lagrangianWingAttRowCrossGrad p geom (cfg t) (vel t) i) k := by rfl

end EulerLagrangeOperators

/-! ### 2. $\mathrm{SO}(3)$ Exponential Variation Family -/

section ExponentialVariations

theorem contDiff_expSkewEntry (r c : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u : Fin 3 → ℝ ↦ NormedSpace.exp (crossProductMatrix ℝ u) r c) := by
  open scoped Matrix.Norms.Operator in
  let entry : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
    { toLinearMap := Matrix.entryLinearMap ℝ ℝ r c, cont := continuous_id.matrix_elem r c }
  exact entry.contDiff.comp (((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := (⊤ : WithTop ℕ∞))).of_le
    (by simp)).comp (LinearMap.toContinuousLinearMap (crossProductMatrix ℝ)).contDiff)

private lemma fderiv_expSkewEntry_zero (r c : Fin 3) (v : Fin 3 → ℝ) :
    (fderiv ℝ (fun u : Fin 3 → ℝ ↦ NormedSpace.exp (crossProductMatrix ℝ u) r c) 0) v =
      crossProductMatrix ℝ v r c := by
  have hd1 : HasDerivAt (fun ε : ℝ ↦ NormedSpace.exp (crossProductMatrix ℝ (ε • v)) r c)
      (crossProductMatrix ℝ v r c) 0 := by
    simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul, LinearMap.map_smul] using
      Dynamics.hasDerivAt_exp_smul_entry (crossProductMatrix ℝ v) 0 r c
  have hline : HasDerivAt (fun ε : ℝ ↦ ε • v) v 0 := hasDerivAt_pi.mpr fun k ↦ by
    simpa only [Pi.smul_apply, smul_eq_mul, one_mul, id_eq] using
      (hasDerivAt_id (0 : ℝ)).mul_const (v k)
  have hd2 := ((contDiff_expSkewEntry r c).differentiable (by simp)
    ((0 : ℝ) • v)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hline
  rw [zero_smul] at hd2; exact hd2.unique hd1

theorem hasDerivAt_matrix_mul_entry {F G : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {F' G' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hF : ∀ r c, HasDerivAt (fun s ↦ F s r c) (F' r c) t)
    (hG : ∀ r c, HasDerivAt (fun s ↦ G s r c) (G' r c) t) (r c : Fin 3) :
    HasDerivAt (fun s ↦ (F s * G s) r c) ((F' * G t + F t * G') r c) t := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun m _ ↦ (hF r m).mul (hG m c)

private lemma hasDerivAt_skewAxialVec_entry {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {F' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ}
    (hF : ∀ r c, HasDerivAt (fun s ↦ F s r c) (F' r c) t) :
    HasDerivAt (fun s ↦ PaperLib.Dynamics.skewAxialVec (F s))
      (PaperLib.Dynamics.skewAxialVec F') t := by
  rw [hasDerivAt_pi]; intro k; fin_cases k <;> dsimp only
  · exact (hF 1 2).neg
  · exact hF 0 2
  · exact (hF 0 1).neg

/-- One-parameter $\mathrm{SO}(3)$ exponential variation family `\label{eqc1}`. -/
noncomputable def variedConfig (cfg : ℝ → MultibodyConfig) (δp η : ℝ → Fin 3 → ℝ)
    (ηw : Fin 4 → ℝ → Fin 3 → ℝ) (ε t : ℝ) : MultibodyConfig where
  body := { position := (cfg t).body.position + ε • δp t
            attitude := (cfg t).body.attitude * ⟨NormedSpace.exp (ε • crossProductMatrix ℝ (η t)),
              Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup ε (η t)⟩ }
  wings := { wing := fun i ↦ (cfg t).wings.wing i *
    ⟨NormedSpace.exp (ε • crossProductMatrix ℝ (ηw i t)),
      Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup ε (ηw i t)⟩ }
theorem variedConfig_def (cfg : ℝ → MultibodyConfig) (δp η : ℝ → Fin 3 → ℝ)
    (ηw : Fin 4 → ℝ → Fin 3 → ℝ) : variedConfig cfg δp η ηw = fun ε t ↦
      { body := { position := (cfg t).body.position + ε • δp t
                  attitude := (cfg t).body.attitude *
                    ⟨NormedSpace.exp (ε • crossProductMatrix ℝ (η t)),
                      Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup ε (η t)⟩ }
        wings := { wing := fun i ↦ (cfg t).wings.wing i *
          ⟨NormedSpace.exp (ε • crossProductMatrix ℝ (ηw i t)),
            Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup ε (ηw i t)⟩ } } := by rfl
@[grind =] theorem variedConfig_apply (cfg : ℝ → MultibodyConfig) (δp η : ℝ → Fin 3 → ℝ)
    (ηw : Fin 4 → ℝ → Fin 3 → ℝ) (ε t : ℝ) : variedConfig cfg δp η ηw ε t =
      { body := { position := (cfg t).body.position + ε • δp t
                  attitude := (cfg t).body.attitude *
                    ⟨NormedSpace.exp (ε • crossProductMatrix ℝ (η t)),
                      Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup ε (η t)⟩ }
        wings := { wing := fun i ↦ (cfg t).wings.wing i *
          ⟨NormedSpace.exp (ε • crossProductMatrix ℝ (ηw i t)),
            Dynamics.exp_crossProductMatrix_mem_specialOrthogonalGroup ε (ηw i t)⟩ } } := by rfl

@[simp] theorem variedConfig_body_position (cfg : ℝ → MultibodyConfig) (δp η : ℝ → Fin 3 → ℝ)
    (ηw : Fin 4 → ℝ → Fin 3 → ℝ) (ε t : ℝ) :
    (variedConfig cfg δp η ηw ε t).body.position = (cfg t).body.position + ε • δp t := by rfl
@[simp] theorem variedConfig_body_attitude (cfg : ℝ → MultibodyConfig) (δp η : ℝ → Fin 3 → ℝ)
    (ηw : Fin 4 → ℝ → Fin 3 → ℝ) (ε t : ℝ) :
    ((variedConfig cfg δp η ηw ε t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) =
      (cfg t).body.attitude * NormedSpace.exp (ε • crossProductMatrix ℝ (η t)) := by rfl
@[simp] theorem variedConfig_wings_wing (cfg : ℝ → MultibodyConfig) (δp η : ℝ → Fin 3 → ℝ)
    (ηw : Fin 4 → ℝ → Fin 3 → ℝ) (ε t : ℝ) (i : Fin 4) :
    ((variedConfig cfg δp η ηw ε t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) =
      (cfg t).wings.wing i * NormedSpace.exp (ε • crossProductMatrix ℝ (ηw i t)) := by rfl

/-- At `ε = 0`, `variedConfig` recovers `cfg t`. -/
@[simp] theorem variedConfig_zero (cfg : ℝ → MultibodyConfig) (δp η : ℝ → Fin 3 → ℝ)
    (ηw : Fin 4 → ℝ → Fin 3 → ℝ) (t : ℝ) : variedConfig cfg δp η ηw 0 t = cfg t := by
  ext a b <;> simp

/-- Body angular velocity $\Omega_{B,\varepsilon}(t)$ of the varied body attitude curve. -/
noncomputable def variedBodyAngVel (cfg : ℝ → MultibodyConfig) (η : ℝ → Fin 3 → ℝ)
    (ε t : ℝ) : Fin 3 → ℝ :=
  Dynamics.bodyAngularVel (((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
      NormedSpace.exp (ε • crossProductMatrix ℝ (η t)))
    (Dynamics.matrixEntryDeriv (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
      NormedSpace.exp (ε • crossProductMatrix ℝ (η s))) t)
theorem variedBodyAngVel_def (cfg : ℝ → MultibodyConfig) (η : ℝ → Fin 3 → ℝ) :
    variedBodyAngVel cfg η = fun ε t ↦ Dynamics.bodyAngularVel
      (((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        NormedSpace.exp (ε • crossProductMatrix ℝ (η t)))
      (Dynamics.matrixEntryDeriv (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        NormedSpace.exp (ε • crossProductMatrix ℝ (η s))) t) := by rfl
@[simp, grind =] theorem variedBodyAngVel_apply (cfg : ℝ → MultibodyConfig) (η : ℝ → Fin 3 → ℝ)
    (ε t : ℝ) (k : Fin 3) : variedBodyAngVel cfg η ε t k = Dynamics.bodyAngularVel
      (((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        NormedSpace.exp (ε • crossProductMatrix ℝ (η t)))
      (Dynamics.matrixEntryDeriv (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        NormedSpace.exp (ε • crossProductMatrix ℝ (η s))) t) k := by rfl

/-- Wing angular velocity $\Omega_{i,\varepsilon}(t)$ of the varied wing attitude curve. -/
noncomputable def variedWingAngVel (cfg : ℝ → MultibodyConfig) (ηw : Fin 4 → ℝ → Fin 3 → ℝ)
    (i : Fin 4) (ε t : ℝ) : Fin 3 → ℝ :=
  Dynamics.bodyAngularVel (((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
      NormedSpace.exp (ε • crossProductMatrix ℝ (ηw i t)))
    (Dynamics.matrixEntryDeriv (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
      NormedSpace.exp (ε • crossProductMatrix ℝ (ηw i s))) t)
theorem variedWingAngVel_def (cfg : ℝ → MultibodyConfig) (ηw : Fin 4 → ℝ → Fin 3 → ℝ)
    (i : Fin 4) : variedWingAngVel cfg ηw i = fun ε t ↦ Dynamics.bodyAngularVel
      (((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
        NormedSpace.exp (ε • crossProductMatrix ℝ (ηw i t)))
      (Dynamics.matrixEntryDeriv (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
        NormedSpace.exp (ε • crossProductMatrix ℝ (ηw i s))) t) := by rfl
@[simp, grind =] theorem variedWingAngVel_apply (cfg : ℝ → MultibodyConfig)
    (ηw : Fin 4 → ℝ → Fin 3 → ℝ) (i : Fin 4) (ε t : ℝ) (k : Fin 3) :
    variedWingAngVel cfg ηw i ε t k = Dynamics.bodyAngularVel
      (((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
        NormedSpace.exp (ε • crossProductMatrix ℝ (ηw i t)))
      (Dynamics.matrixEntryDeriv (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
        NormedSpace.exp (ε • crossProductMatrix ℝ (ηw i s))) t) k := by rfl

/-- Full kinematic multibody velocity $\xi_\varepsilon(t)$ of `variedConfig cfg δp η ηw ε`. -/
noncomputable def variedVelocity (cfg : ℝ → MultibodyConfig) (δp η : ℝ → Fin 3 → ℝ)
    (ηw : Fin 4 → ℝ → Fin 3 → ℝ) (ε t : ℝ) : MultibodyVelocity where
  body := { linVel := deriv (fun s ↦ (variedConfig cfg δp η ηw ε s).body.position) t
            angVel := variedBodyAngVel cfg η ε t }
  wings := { wingAngVel := fun i ↦ variedWingAngVel cfg ηw i ε t }
theorem variedVelocity_def (cfg : ℝ → MultibodyConfig) (δp η : ℝ → Fin 3 → ℝ)
    (ηw : Fin 4 → ℝ → Fin 3 → ℝ) : variedVelocity cfg δp η ηw = fun ε t ↦
      { body := { linVel := deriv (fun s ↦ (variedConfig cfg δp η ηw ε s).body.position) t
                  angVel := variedBodyAngVel cfg η ε t }
        wings := { wingAngVel := fun i ↦ variedWingAngVel cfg ηw i ε t } } := by rfl
@[simp, grind =] theorem variedVelocity_apply (cfg : ℝ → MultibodyConfig) (δp η : ℝ → Fin 3 → ℝ)
    (ηw : Fin 4 → ℝ → Fin 3 → ℝ) (ε t : ℝ) : variedVelocity cfg δp η ηw ε t =
      { body := { linVel := deriv (fun s ↦ (variedConfig cfg δp η ηw ε s).body.position) t
                  angVel := variedBodyAngVel cfg η ε t }
        wings := { wingAngVel := fun i ↦ variedWingAngVel cfg ηw i ε t } } := by rfl

private lemma hasDerivAt_mul_exp_eps_zero (R : Matrix (Fin 3) (Fin 3) ℝ) (ξ : Fin 3 → ℝ)
    (a b : Fin 3) :
    HasDerivAt (fun ε : ℝ ↦ (R * NormedSpace.exp (ε • crossProductMatrix ℝ ξ)) a b)
      ((R * crossProductMatrix ℝ ξ) a b) 0 := by
  refine (hasDerivAt_matrix_mul_entry (F' := 0) (fun r c ↦ hasDerivAt_const (0 : ℝ) (R r c))
    (fun r c ↦ by simpa only [zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using
      Dynamics.hasDerivAt_exp_smul_entry (crossProductMatrix ℝ ξ) 0 r c) a b).congr_deriv ?_
  rw [Matrix.zero_mul, zero_add]

/-- Variational derivative of body attitude (`\label{eqc1}`, first equation). -/
theorem hasDerivAt_variedBodyAtt_eps (cfg : ℝ → MultibodyConfig) (δp η : ℝ → Fin 3 → ℝ)
    (ηw : Fin 4 → ℝ → Fin 3 → ℝ) (t : ℝ) (a b : Fin 3) : HasDerivAt
      (fun ε ↦ ((variedConfig cfg δp η ηw ε t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) * crossProductMatrix ℝ (η t)) a b) 0 :=
  hasDerivAt_mul_exp_eps_zero ((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) (η t) a b

/-- Variational derivative of wing attitude (`\label{eqc1}`, third equation). -/
theorem hasDerivAt_variedWingAtt_eps (cfg : ℝ → MultibodyConfig) (δp η : ℝ → Fin 3 → ℝ)
    (ηw : Fin 4 → ℝ → Fin 3 → ℝ) (i : Fin 4) (t : ℝ) (a b : Fin 3) : HasDerivAt
      (fun ε ↦ ((variedConfig cfg δp η ηw ε t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ (ηw i t)) a b) 0 :=
  hasDerivAt_mul_exp_eps_zero ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) (ηw i t) a b

/-- Time-derivative matrix of $\exp(\hat{u})$ in direction `u'`. -/
noncomputable def expSkewTimeDerivMat (u u' : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun r c ↦
    (fderiv ℝ (fun v : Fin 3 → ℝ ↦ NormedSpace.exp (crossProductMatrix ℝ v) r c) u) u'
theorem expSkewTimeDerivMat_def (u u' : Fin 3 → ℝ) : expSkewTimeDerivMat u u' =
    Matrix.of fun r c ↦
      (fderiv ℝ (fun v : Fin 3 → ℝ ↦ NormedSpace.exp (crossProductMatrix ℝ v) r c) u) u' :=
  by rfl
@[simp, grind =] theorem expSkewTimeDerivMat_apply (u u' : Fin 3 → ℝ) (r c : Fin 3) :
    expSkewTimeDerivMat u u' r c =
      (fderiv ℝ (fun v : Fin 3 → ℝ ↦ NormedSpace.exp (crossProductMatrix ℝ v) r c) u) u' :=
  by rfl

theorem bodyAngularVel_mul_exp_eq {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {Ω ξ' : Fin 3 → ℝ} {ξ : ℝ → Fin 3 → ℝ} {ε t : ℝ}
    (hO : ∀ s, R s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hR : ∀ a b, HasDerivAt (fun s ↦ R s a b) (R' a b) t)
    (hΩ : Dynamics.bodyAngularVel (R t) R' = Ω) (hξ : HasDerivAt ξ ξ' t) :
    Dynamics.bodyAngularVel (R t * NormedSpace.exp (ε • crossProductMatrix ℝ (ξ t)))
        (Dynamics.matrixEntryDeriv
          (fun s ↦ R s * NormedSpace.exp (ε • crossProductMatrix ℝ (ξ s))) t) =
      Dynamics.skewAxialVec ((NormedSpace.exp (ε • crossProductMatrix ℝ (ξ t)))ᵀ *
          crossProductMatrix ℝ Ω * NormedSpace.exp (ε • crossProductMatrix ℝ (ξ t)) +
        ε • ((NormedSpace.exp (ε • crossProductMatrix ℝ (ξ t)))ᵀ *
          expSkewTimeDerivMat (ε • ξ t) ξ')) := by
  let E : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun s ↦ NormedSpace.exp (ε • crossProductMatrix ℝ (ξ s))
  let Et' : Matrix (Fin 3) (Fin 3) ℝ := ε • expSkewTimeDerivMat (ε • ξ t) ξ'
  have hR'_eq : R' = R t * crossProductMatrix ℝ Ω :=
    hΩ ▸ Dynamics.eq_mul_crossProductMatrix_bodyAngularVel (Filter.Eventually.of_forall hO) hR
  have hE : ∀ r c, HasDerivAt (fun s ↦ E s r c) (Et' r c) t := fun r c ↦ by
    rw [show (fun s ↦ E s r c) = fun s ↦ NormedSpace.exp (crossProductMatrix ℝ (ε • ξ s)) r c
      from funext fun s ↦ by dsimp only [E]; rw [LinearMap.map_smul]]
    refine (((contDiff_expSkewEntry r c).differentiable (by simp)
      (ε • ξ t)).hasFDerivAt.comp_hasDerivAt t (hξ.const_smul ε)).congr_deriv ?_
    rw [ContinuousLinearMap.map_smul]; rfl
  have hRtR : (R t)ᵀ * R t = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp (hO t)
  rw [Dynamics.matrixEntryDeriv_eq (hasDerivAt_matrix_mul_entry hR hE),
    Dynamics.bodyAngularVel_def, Dynamics.bodySkewMat_def, hR'_eq]
  congr 1; simp only [Matrix.transpose_mul, Matrix.mul_add, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (R t)ᵀ, hRtR, Matrix.one_mul, ← Matrix.mul_assoc (R t)ᵀ, hRtR,
    Matrix.one_mul]; dsimp only [Et']; rw [Matrix.mul_smul, ← Matrix.mul_assoc]

private lemma hasDerivAt_bodyAngularVel_mul_exp_zero {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {R' : Matrix (Fin 3) (Fin 3) ℝ} {Ω ξ' : Fin 3 → ℝ} {ξ : ℝ → Fin 3 → ℝ} {t : ℝ}
    (hO : ∀ s, R s ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (hR : ∀ a b, HasDerivAt (fun s ↦ R s a b) (R' a b) t)
    (hΩ : Dynamics.bodyAngularVel (R t) R' = Ω) (hξ : HasDerivAt ξ ξ' t) :
    HasDerivAt (fun ε : ℝ ↦ Dynamics.bodyAngularVel
      (R t * NormedSpace.exp (ε • crossProductMatrix ℝ (ξ t)))
      (Dynamics.matrixEntryDeriv
        (fun s ↦ R s * NormedSpace.exp (ε • crossProductMatrix ℝ (ξ s))) t))
      (ξ' + Ω ⨯₃ ξ t) 0 := by
  simp_rw [fun ε ↦ bodyAngularVel_mul_exp_eq (ε := ε) hO hR hΩ hξ]
  let A := crossProductMatrix ℝ (ξ t); let B := crossProductMatrix ℝ ξ'
  let E : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun ε ↦ NormedSpace.exp (ε • A)
  have hE0 : E 0 = 1 := by simp [E]
  have hE : ∀ r c, HasDerivAt (fun ε ↦ E ε r c) (A r c) 0 := fun r c ↦ by
    simpa only [E, zero_smul, NormedSpace.exp_zero, Matrix.one_mul] using
      Dynamics.hasDerivAt_exp_smul_entry A 0 r c
  have h1a : ∀ r c, HasDerivAt (fun ε ↦ ((E ε)ᵀ * crossProductMatrix ℝ Ω) r c)
      ((Aᵀ * crossProductMatrix ℝ Ω) r c) 0 := fun r c ↦
    (hasDerivAt_matrix_mul_entry (F := fun ε ↦ (E ε)ᵀ) (F' := Aᵀ)
      (G := fun _ ↦ crossProductMatrix ℝ Ω) (G' := (0 : Matrix (Fin 3) (Fin 3) ℝ))
      (fun m k ↦ hE k m) (fun m k ↦ hasDerivAt_const (0 : ℝ) (crossProductMatrix ℝ Ω m k))
      r c).congr_deriv (by rw [Matrix.mul_zero, add_zero])
  have h1 : ∀ r c, HasDerivAt (fun ε ↦ ((E ε)ᵀ * crossProductMatrix ℝ Ω * E ε) r c)
      (crossProductMatrix ℝ (Ω ⨯₃ ξ t) r c) 0 := fun r c ↦
    (hasDerivAt_matrix_mul_entry h1a hE r c).congr_deriv <| congrFun₂ (by
      rw [hE0, Matrix.mul_one, Matrix.transpose_one, Matrix.one_mul,
        show Aᵀ = -A from TauCeti.transpose_crossProductMatrix (ξ t), neg_mul, ← sub_eq_neg_add,
        crossProductMatrix_mul_sub_mul] : Aᵀ * crossProductMatrix ℝ Ω * E 0 +
      (E 0)ᵀ * crossProductMatrix ℝ Ω * A = crossProductMatrix ℝ (Ω ⨯₃ ξ t)) r c
  let Ψ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun ε ↦ (E ε)ᵀ * expSkewTimeDerivMat (ε • ξ t) ξ'
  have hΨ_cd : ∀ r c, ContDiff ℝ (1 : WithTop ℕ∞) (fun ε ↦ Ψ ε r c) := fun r c ↦ by
    have hE_cd : ∀ m k, ContDiff ℝ (1 : WithTop ℕ∞) (fun ε : ℝ ↦ E ε m k) := fun m k ↦ by
      rw [show (fun ε : ℝ ↦ E ε m k) = fun ε ↦ NormedSpace.exp (crossProductMatrix ℝ (ε • ξ t)) m k
        from funext fun ε ↦ by dsimp only [E, A]; rw [LinearMap.map_smul]]
      exact ((contDiff_expSkewEntry m k).of_le (by norm_num)).comp (contDiff_id.smul contDiff_const)
    simp only [Ψ, Matrix.mul_apply, Matrix.transpose_apply]
    exact ContDiff.sum fun m _ ↦ (hE_cd m r).mul
      (((contDiff_expSkewEntry m c).contDiff_fderiv_apply (m := (1 : WithTop ℕ∞))
        (by norm_num)).comp ((contDiff_id.smul contDiff_const).prodMk contDiff_const))
  have hΨ0 : Ψ 0 = B := by
    ext r c; simp only [Ψ, hE0, Matrix.transpose_one, Matrix.one_mul, zero_smul]
    exact fderiv_expSkewEntry_zero r c ξ'
  have h2 : ∀ r c, HasDerivAt (fun ε ↦ (ε • Ψ ε) r c) (B r c) 0 := fun r c ↦
    ((hasDerivAt_id (0 : ℝ)).mul
      (((hΨ_cd r c).differentiable one_ne_zero 0).hasDerivAt)).congr_deriv
      (by simp only [id_eq, zero_mul, one_mul, add_zero, congrFun₂ hΨ0 r c])
  refine (hasDerivAt_skewAxialVec_entry fun r c ↦ (h1 r c).add (h2 r c)).congr_deriv ?_
  rw [show (fun r c ↦ crossProductMatrix ℝ (Ω ⨯₃ ξ t) r c + B r c) =
      crossProductMatrix ℝ (Ω ⨯₃ ξ t) + B from rfl, PaperLib.Dynamics.skewAxialVec_add,
    PaperLib.Dynamics.skewAxialVec_crossProductMatrix,
    PaperLib.Dynamics.skewAxialVec_crossProductMatrix, add_comm]

/-- Variational derivative of body angular velocity (`\label{eqc1}`, second equation). -/
theorem hasDerivAt_variedBodyAngVel_eps (cfg : ℝ → MultibodyConfig) (η : ℝ → Fin 3 → ℝ)
    {AB' : Matrix (Fin 3) (Fin 3) ℝ} {ΩB η' : Fin 3 → ℝ} {t : ℝ}
    (hAB : ∀ a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b) (AB' a b) t)
    (hΩB : Dynamics.bodyAngularVel
      ((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) AB' = ΩB)
    (hη : HasDerivAt η η' t) :
    HasDerivAt (fun ε ↦ variedBodyAngVel cfg η ε t) (η' + ΩB ⨯₃ η t) 0 := by
  simpa only [variedBodyAngVel_def] using
    hasDerivAt_bodyAngularVel_mul_exp_zero (fun s ↦ (cfg s).body.attitude.2.1) hAB hΩB hη

/-- Variational derivative of wing angular velocity (`\label{eqc1}`, fourth equation). -/
theorem hasDerivAt_variedWingAngVel_eps (cfg : ℝ → MultibodyConfig) (ηw : Fin 4 → ℝ → Fin 3 → ℝ)
    (i : Fin 4) {Ai' : Matrix (Fin 3) (Fin 3) ℝ} {Ωi ηi' : Fin 3 → ℝ} {t : ℝ}
    (hAi : ∀ a b, HasDerivAt
      (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b) (Ai' a b) t)
    (hΩi : Dynamics.bodyAngularVel
      ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) Ai' = Ωi)
    (hηi : HasDerivAt (ηw i) ηi' t) :
    HasDerivAt (fun ε ↦ variedWingAngVel cfg ηw i ε t) (ηi' + Ωi ⨯₃ ηw i t) 0 := by
  simpa only [variedWingAngVel_def] using
    hasDerivAt_bodyAngularVel_mul_exp_zero (fun s ↦ ((cfg s).wings.wing i).2.1) hAi hΩi hηi

end ExponentialVariations

/-! ### 3. Shared Smooth-Calculus Helpers for Variational Euler–Lagrange Proofs -/

section SmoothCalculusHelpers

private lemma clm_fin3_apply (φ : (Fin 3 → ℝ) →L[ℝ] ℝ) (v : Fin 3 → ℝ) :
    φ v = (fun k ↦ φ (stdBasis3 k)) ⬝ᵥ v := by
  conv_lhs => rw [show v = ∑ k : Fin 3, v k • stdBasis3 k from
    funext fun m ↦ by simp [stdBasis3_apply, Pi.single_apply]]
  rw [map_sum, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm]

theorem dotProduct_cross_swap (u Ω ξ : Fin 3 → ℝ) :
    u ⬝ᵥ (Ω ⨯₃ ξ) = -((Ω ⨯₃ u) ⬝ᵥ ξ) := by
  simp [dotProduct, Fin.sum_univ_three, PaperLib.Dynamics.crossProduct_apply_zero,
    PaperLib.Dynamics.crossProduct_apply_one, PaperLib.Dynamics.crossProduct_apply_two]; ring

theorem intervalIntegral_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) MeasureTheory.volume a b ∧
      ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [intervalIntegrable_const]
  | @insert i s hi ih =>
    obtain ⟨his, hsum⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfi := hf i (Finset.mem_insert_self i s)
    simp_rw [Finset.sum_insert hi]
    exact ⟨hfi.add his, by rw [intervalIntegral.integral_add hfi his, hsum]⟩

private lemma continuous_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    have hadd : Continuous (fun x ↦ f i x + ∑ j ∈ s, f j x) :=
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    simpa only [Finset.sum_insert hi] using hadd

theorem continuous_dot3 {u v : ℝ → Fin 3 → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun t ↦ u t ⬝ᵥ v t) :=
  continuous_sum Finset.univ _ fun k _ ↦
    ((continuous_apply k).comp hu).mul ((continuous_apply k).comp hv)

/-- Continuous linear functional `v ↦ w ⬝ᵥ v` on `Fin 3 → ℝ`. -/
def dotCLM3 (w : Fin 3 → ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  ∑ k : Fin 3, w k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k

theorem dotCLM3_apply (w v : Fin 3 → ℝ) : dotCLM3 w v = w ⬝ᵥ v := by
  simp [dotCLM3, dotProduct]

/-- Product state-velocity ambient carrier for multivariable differentiation of `lagrangianMat`. -/
abbrev StateVel :=
  (Fin 3 → ℝ) × Matrix (Fin 3) (Fin 3) ℝ × (Fin 4 → Matrix (Fin 3) (Fin 3) ℝ) ×
    (Fin 3 → ℝ) × (Fin 3 → ℝ) × (Fin 4 → Fin 3 → ℝ)

/-- Ambient-matrix Lagrangian `lagrangianMat` evaluated on a `StateVel` tuple. -/
noncomputable def lagrangianOnStateVel (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (z : StateVel) : ℝ :=
  lagrangianMat p geom z.1 z.2.1 z.2.2.1
    { body := { linVel := z.2.2.2.1, angVel := z.2.2.2.2.1 }
      wings := { wingAngVel := z.2.2.2.2.2 } }
theorem lagrangianOnStateVel_def (p : BodyInertiaParams) (geom : OrnithopterGeometry) :
    lagrangianOnStateVel p geom = fun z ↦ lagrangianMat p geom z.1 z.2.1 z.2.2.1
      { body := { linVel := z.2.2.2.1, angVel := z.2.2.2.2.1 }
        wings := { wingAngVel := z.2.2.2.2.2 } } := by rfl
@[simp, grind =] theorem lagrangianOnStateVel_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (z : StateVel) :
    lagrangianOnStateVel p geom z = lagrangianMat p geom z.1 z.2.1 z.2.2.1
      { body := { linVel := z.2.2.2.1, angVel := z.2.2.2.2.1 }
        wings := { wingAngVel := z.2.2.2.2.2 } } := by rfl

/-- Embed `(cfg, vel)` into the ambient differentiation space `StateVel`. -/
noncomputable def stateVelOf (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    StateVel :=
  (cfg.body.position, (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ),
    fun i ↦ (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ),
    vel.body.linVel, vel.body.angVel, vel.wings.wingAngVel)
theorem stateVelOf_def : stateVelOf = fun cfg vel ↦
    (cfg.body.position, (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ),
      fun i ↦ (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ),
      vel.body.linVel, vel.body.angVel, vel.wings.wingAngVel) := by rfl
@[simp, grind =] theorem stateVelOf_apply (cfg : MultibodyConfig) (vel : MultibodyVelocity) :
    stateVelOf cfg vel = (cfg.body.position, (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ),
      fun i ↦ (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ),
      vel.body.linVel, vel.body.angVel, vel.wings.wingAngVel) := by rfl

section ElementwiseCalc

private def elemCLM (r c : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  { toLinearMap := Matrix.entryLinearMap ℝ ℝ r c, cont := continuous_id.matrix_elem r c }

private lemma mat_eq_sum_single (M : Matrix (Fin 3) (Fin 3) ℝ) :
    M = ∑ r : Fin 3, ∑ c : Fin 3, M r c • Matrix.single r c (1 : ℝ) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]

theorem contDiff_mat_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {F : X → Matrix (Fin 3) (Fin 3) ℝ} :
    ContDiff ℝ n F ↔ ∀ r c, ContDiff ℝ n (fun x ↦ F x r c) := by
  refine ⟨fun hF r c ↦ (elemCLM r c).contDiff.comp hF, fun h ↦ ?_⟩
  rw [show F = fun x ↦ ∑ r : Fin 3, ∑ c : Fin 3, F x r c • Matrix.single r c (1 : ℝ) from
    funext fun x ↦ mat_eq_sum_single (F x)]
  exact ContDiff.sum fun r _ ↦ ContDiff.sum fun c _ ↦ (h r c).smul contDiff_const

theorem hasDerivAt_mat_iff {F : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {F' : Matrix (Fin 3) (Fin 3) ℝ} {t : ℝ} :
    HasDerivAt F F' t ↔ ∀ r c, HasDerivAt (fun s ↦ F s r c) (F' r c) t := by
  refine ⟨fun hF r c ↦ (elemCLM r c).hasFDerivAt.comp_hasDerivAt t hF, fun h ↦ ?_⟩
  rw [show F = fun s ↦ ∑ r : Fin 3, ∑ c : Fin 3, F s r c • Matrix.single r c (1 : ℝ) from
    funext fun s ↦ mat_eq_sum_single (F s), mat_eq_sum_single F']
  exact HasDerivAt.fun_sum fun r _ ↦ HasDerivAt.fun_sum fun c _ ↦ (h r c).smul_const _

private lemma contDiff_dot3 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {u v : X → Fin 3 → ℝ} (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v) :
    ContDiff ℝ n (fun x ↦ u x ⬝ᵥ v x) :=
  ContDiff.sum fun k _ ↦ (contDiff_pi.mp hu k).mul (contDiff_pi.mp hv k)

private lemma contDiff_mulVec3 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {M : X → Matrix (Fin 3) (Fin 3) ℝ} {v : X → Fin 3 → ℝ}
    (hM : ContDiff ℝ n M) (hv : ContDiff ℝ n v) : ContDiff ℝ n (fun x ↦ M x *ᵥ v x) :=
  contDiff_pi.mpr fun r ↦ by
    simp only [Matrix.mulVec, dotProduct]
    exact ContDiff.sum fun c _ ↦ (contDiff_mat_iff.mp hM r c).mul (contDiff_pi.mp hv c)

theorem contDiff_matMul3 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {M N : X → Matrix (Fin 3) (Fin 3) ℝ}
    (hM : ContDiff ℝ n M) (hN : ContDiff ℝ n N) : ContDiff ℝ n (fun x ↦ M x * N x) :=
  contDiff_mat_iff.mpr fun r c ↦ by
    simp only [Matrix.mul_apply]
    exact ContDiff.sum fun m _ ↦ (contDiff_mat_iff.mp hM r m).mul (contDiff_mat_iff.mp hN m c)

theorem contDiff_hat3 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {u : X → Fin 3 → ℝ} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (fun x ↦ crossProductMatrix ℝ (u x)) := by
  rw [contDiff_mat_iff]; intro r c
  fin_cases r <;> fin_cases c <;> simp only [TauCeti.crossProductMatrix_apply,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  all_goals
    first | exact contDiff_const | exact contDiff_pi.mp hu _ | exact (contDiff_pi.mp hu _).neg

theorem contDiff_lagrangianMat_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} (p : BodyInertiaParams) (geom : OrnithopterGeometry)
    {pos v ΩB : X → Fin 3 → ℝ} {AB : X → Matrix (Fin 3) (Fin 3) ℝ}
    {Aw : X → Fin 4 → Matrix (Fin 3) (Fin 3) ℝ} {Ωw : X → Fin 4 → Fin 3 → ℝ}
    (hpos : ContDiff ℝ n pos) (hAB : ContDiff ℝ n AB) (hAw : ∀ i, ContDiff ℝ n (fun x ↦ Aw x i))
    (hv : ContDiff ℝ n v) (hΩB : ContDiff ℝ n ΩB) (hΩw : ∀ i, ContDiff ℝ n (fun x ↦ Ωw x i)) :
    ContDiff ℝ n (fun x ↦ lagrangianMat p geom (pos x) (AB x) (Aw x)
      { body := { linVel := v x, angVel := ΩB x }, wings := { wingAngVel := Ωw x } }) := by
  simp only [lagrangianMat_apply, bodyKineticEnergy_apply]
  refine (((contDiff_const.mul (contDiff_dot3 hv hv)).add
    (contDiff_const.mul (contDiff_dot3 hΩB (contDiff_mulVec3 contDiff_const hΩB)))).add
    (ContDiff.sum fun i _ ↦ ?_)).add ((contDiff_const.mul (contDiff_dot3 contDiff_const hpos)).add
      (ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_dot3 contDiff_const
        (hpos.add (contDiff_mulVec3 hAB ((contDiff_const (c := geom.mu i)).add
          (contDiff_mulVec3 (hAw i) (contDiff_const (c := geom.kappa i)))))))))
  have hvi := (hv.add (contDiff_mulVec3 (contDiff_matMul3 hAB (contDiff_hat3 hΩB))
    ((contDiff_const (c := geom.mu i)).add
      (contDiff_mulVec3 (hAw i) (contDiff_const (c := geom.kappa i)))))).add
    (contDiff_mulVec3 (contDiff_matMul3 (contDiff_matMul3 hAB (hAw i))
      (contDiff_hat3 (hΩw i))) (contDiff_const (c := geom.kappa i)))
  have hωi := (hΩw i).add (contDiff_mulVec3
    (contDiff_mat_iff.mpr fun r c ↦ contDiff_mat_iff.mp (hAw i) c r) hΩB)
  exact (contDiff_const.mul (contDiff_dot3 hvi hvi)).add
    (contDiff_const.mul (contDiff_dot3 hωi (contDiff_mulVec3 contDiff_const hωi)))

theorem contDiff_lagrangianOnStateVel (p : BodyInertiaParams) (geom : OrnithopterGeometry) :
    ContDiff ℝ (⊤ : ℕ∞) (lagrangianOnStateVel p geom) :=
  contDiff_lagrangianMat_comp p geom contDiff_fst (contDiff_fst.comp contDiff_snd)
    (fun i ↦ contDiff_pi.mp (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)) i)
    (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)))
    (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_snd))))
    (fun i ↦ contDiff_pi.mp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp
      (contDiff_snd.comp contDiff_snd)))) i)

private lemma hasFDerivAt_update_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Fin 4 → E) (i : Fin 4) :
    HasFDerivAt (fun x ↦ Function.update f i x)
      (ContinuousLinearMap.single ℝ (fun _ : Fin 4 ↦ E) i) (f i) := by
  rw [show (fun x ↦ Function.update f i x) = fun x ↦ (f - Pi.single i (f i)) +
      ContinuousLinearMap.single ℝ (fun _ : Fin 4 ↦ E) i x from funext fun x ↦ funext fun j ↦ by
    by_cases hji : j = i <;> simp [hji]]
  exact (ContinuousLinearMap.single ℝ (fun _ : Fin 4 ↦ E) i).hasFDerivAt.const_add _

theorem fderiv_lagrangianOnStateVel_apply (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) (cfg : MultibodyConfig) (vel : MultibodyVelocity)
    (δp η δv δΩB : Fin 3 → ℝ) (ηw δΩw : Fin 4 → Fin 3 → ℝ) :
    (fderiv ℝ (lagrangianOnStateVel p geom) (stateVelOf cfg vel))
      (δp, (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) * crossProductMatrix ℝ η,
        (fun i ↦ (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * crossProductMatrix ℝ (ηw i)),
        δv, δΩB, δΩw) =
      lagrangianPosGrad p geom cfg vel ⬝ᵥ δp -
        lagrangianBodyAttRowCrossGrad p geom cfg vel ⬝ᵥ η -
        (∑ i : Fin 4, lagrangianWingAttRowCrossGrad p geom cfg vel i ⬝ᵥ ηw i) +
        lagrangianLinVelGrad p geom cfg vel ⬝ᵥ δv +
        lagrangianBodyAngVelGrad p geom cfg vel ⬝ᵥ δΩB +
        ∑ i : Fin 4, lagrangianWingAngVelGrad p geom cfg vel i ⬝ᵥ δΩw i := by
  let z₀ := stateVelOf cfg vel; let L' := fderiv ℝ (lagrangianOnStateVel p geom) z₀
  have hL : HasFDerivAt (lagrangianOnStateVel p geom) L' z₀ :=
    ((contDiff_lagrangianOnStateVel p geom).differentiable (by simp) z₀).hasFDerivAt
  let dAB := (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) * crossProductMatrix ℝ η
  let dAw : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
    fun i ↦ (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) * crossProductMatrix ℝ (ηw i)
  have hsplit : (δp, dAB, dAw, δv, δΩB, δΩw) = (δp, 0, 0, 0, 0, 0) + (0, dAB, 0, 0, 0, 0) +
      (0, 0, dAw, 0, 0, 0) + (0, 0, 0, δv, 0, 0) + (0, 0, 0, 0, δΩB, 0) + (0, 0, 0, 0, 0, δΩw) :=
    by ext <;> simp
  have h1 : L' (δp, 0, 0, 0, 0, 0) = lagrangianPosGrad p geom cfg vel ⬝ᵥ δp := by
    let φ1 : (Fin 3 → ℝ) →L[ℝ] StateVel := (ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).prod 0
    have hc : HasFDerivAt
        (fun q ↦ lagrangian p geom { cfg with body := { cfg.body with position := q } } vel)
        (L'.comp φ1) cfg.body.position := (hL.comp cfg.body.position
      ((hasFDerivAt_id _).prodMk (hasFDerivAt_const z₀.2 _))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q ↦ by dsimp only; rw [lagrangian_eq_lagrangianMat]; rfl)
    rw [show (δp, (0 : _), (0 : _), (0 : _), (0 : _), (0 : _)) = φ1 δp from rfl,
      ← ContinuousLinearMap.comp_apply, ← hc.fderiv, clm_fin3_apply]; rfl
  have h2 : L' (0, dAB, 0, 0, 0, 0) = -(lagrangianBodyAttRowCrossGrad p geom cfg vel ⬝ᵥ η) := by
    let φ2 : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] StateVel :=
      (0 : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] _).prod ((ContinuousLinearMap.id ℝ _).prod 0)
    have hc : HasFDerivAt (fun M ↦ lagrangianMat p geom cfg.body.position M
        (fun i ↦ (cfg.wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) vel) (L'.comp φ2)
        (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) :=
      (hL.comp (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) ((hasFDerivAt_const z₀.1 _).prodMk
        ((hasFDerivAt_id _).prodMk (hasFDerivAt_const z₀.2.2 _)))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [show ((0 : _), dAB, (0 : _), (0 : _), (0 : _), (0 : _)) = φ2 dAB from rfl,
      ← ContinuousLinearMap.comp_apply, hasFDerivAt_mul_crossProductMatrix hc η,
      ← lagrangianBodyAttRowCrossGrad_def]
  have h3 : L' (0, 0, dAw, 0, 0, 0) =
      -∑ i : Fin 4, lagrangianWingAttRowCrossGrad p geom cfg vel i ⬝ᵥ ηw i := by
    have hAw_sum : (0, 0, dAw, 0, 0, 0) = ∑ i : Fin 4,
        ((0, 0, Pi.single i (dAw i), 0, 0, 0) : StateVel) := by
      refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext (funext fun _ ↦ ?_)
        (Prod.ext ?_ (Prod.ext ?_ ?_)))) <;>
        simp [Finset.sum_apply, Prod.fst_sum, Prod.snd_sum, Pi.single_apply]
    rw [hAw_sum, map_sum, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    let Aw₀ : Fin 4 → Matrix (Fin 3) (Fin 3) ℝ :=
      fun j ↦ (cfg.wings.wing j : Matrix (Fin 3) (Fin 3) ℝ)
    let σ := ContinuousLinearMap.single ℝ (fun _ : Fin 4 ↦ Matrix (Fin 3) (Fin 3) ℝ) i
    let φ3 : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] StateVel :=
      (0 : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] _).prod ((0 : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] _).prod
        (σ.prod 0))
    have hL' : HasFDerivAt (lagrangianOnStateVel p geom) L'
        (z₀.1, z₀.2.1, Function.update Aw₀ i (Aw₀ i), z₀.2.2.2) := by
      rw [Function.update_eq_self]; exact hL
    have hc : HasFDerivAt (fun M ↦ lagrangianMat p geom cfg.body.position
        (cfg.body.attitude : Matrix (Fin 3) (Fin 3) ℝ) (Function.update Aw₀ i M) vel)
        (L'.comp φ3) (Aw₀ i) :=
      (hL'.comp (Aw₀ i) ((hasFDerivAt_const z₀.1 _).prodMk ((hasFDerivAt_const z₀.2.1 _).prodMk
        ((hasFDerivAt_update_single Aw₀ i).prodMk
          (hasFDerivAt_const z₀.2.2.2 _))))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun _ ↦ rfl)
    rw [show ((0 : _), (0 : _), Pi.single i (dAw i), (0 : _), (0 : _), (0 : _)) = φ3 (dAw i)
      from rfl, ← ContinuousLinearMap.comp_apply, hasFDerivAt_mul_crossProductMatrix hc (ηw i),
      ← lagrangianWingAttRowCrossGrad_def]
  have h4 : L' (0, 0, 0, δv, 0, 0) = lagrangianLinVelGrad p geom cfg vel ⬝ᵥ δv := by
    let φ4 : (Fin 3 → ℝ) →L[ℝ] StateVel := (0 : (Fin 3 → ℝ) →L[ℝ] _).prod
      ((0 : (Fin 3 → ℝ) →L[ℝ] _).prod ((0 : (Fin 3 → ℝ) →L[ℝ] _).prod
        ((ContinuousLinearMap.id ℝ _).prod 0)))
    have hc : HasFDerivAt
        (fun v ↦ lagrangian p geom cfg { vel with body := { vel.body with linVel := v } })
        (L'.comp φ4) vel.body.linVel :=
      (hL.comp vel.body.linVel ((hasFDerivAt_const z₀.1 _).prodMk
        ((hasFDerivAt_const z₀.2.1 _).prodMk ((hasFDerivAt_const z₀.2.2.1 _).prodMk
          ((hasFDerivAt_id _).prodMk (hasFDerivAt_const z₀.2.2.2.2 _)))))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ by dsimp only; rw [lagrangian_eq_lagrangianMat]; rfl)
    rw [show ((0 : _), (0 : _), (0 : _), δv, (0 : _), (0 : _)) = φ4 δv from rfl,
      ← ContinuousLinearMap.comp_apply, ← hc.fderiv, clm_fin3_apply]; rfl
  have h5 : L' (0, 0, 0, 0, δΩB, 0) = lagrangianBodyAngVelGrad p geom cfg vel ⬝ᵥ δΩB := by
    let φ5 : (Fin 3 → ℝ) →L[ℝ] StateVel := (0 : (Fin 3 → ℝ) →L[ℝ] _).prod
      ((0 : (Fin 3 → ℝ) →L[ℝ] _).prod ((0 : (Fin 3 → ℝ) →L[ℝ] _).prod
        ((0 : (Fin 3 → ℝ) →L[ℝ] _).prod ((ContinuousLinearMap.id ℝ _).prod 0))))
    have hc : HasFDerivAt
        (fun ω ↦ lagrangian p geom cfg { vel with body := { vel.body with angVel := ω } })
        (L'.comp φ5) vel.body.angVel :=
      (hL.comp vel.body.angVel ((hasFDerivAt_const z₀.1 _).prodMk
        ((hasFDerivAt_const z₀.2.1 _).prodMk ((hasFDerivAt_const z₀.2.2.1 _).prodMk
          ((hasFDerivAt_const z₀.2.2.2.1 _).prodMk ((hasFDerivAt_id _).prodMk
            (hasFDerivAt_const z₀.2.2.2.2.2 _))))))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [lagrangian_eq_lagrangianMat]; rfl)
    rw [show ((0 : _), (0 : _), (0 : _), (0 : _), δΩB, (0 : _)) = φ5 δΩB from rfl,
      ← ContinuousLinearMap.comp_apply, ← hc.fderiv, clm_fin3_apply]; rfl
  have h6 : L' (0, 0, 0, 0, 0, δΩw) =
      ∑ i : Fin 4, lagrangianWingAngVelGrad p geom cfg vel i ⬝ᵥ δΩw i := by
    have hΩw_sum : (0, 0, 0, 0, 0, δΩw) = ∑ i : Fin 4,
        ((0, 0, 0, 0, 0, Pi.single i (δΩw i)) : StateVel) := by
      refine Prod.ext (by simp [Prod.fst_sum]) (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
        (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
        (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum])
        (Prod.ext (by simp [Prod.fst_sum, Prod.snd_sum]) ?_))))
      ext j k; simp only [Fin.sum_univ_four]; fin_cases j <;> simp
    rw [hΩw_sum, map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    let σ := ContinuousLinearMap.single ℝ (fun _ : Fin 4 ↦ Fin 3 → ℝ) i
    let φ6 : (Fin 3 → ℝ) →L[ℝ] StateVel := (0 : (Fin 3 → ℝ) →L[ℝ] _).prod
      ((0 : (Fin 3 → ℝ) →L[ℝ] _).prod ((0 : (Fin 3 → ℝ) →L[ℝ] _).prod
        ((0 : (Fin 3 → ℝ) →L[ℝ] _).prod ((0 : (Fin 3 → ℝ) →L[ℝ] _).prod σ))))
    have hL' : HasFDerivAt (lagrangianOnStateVel p geom) L'
        (z₀.1, z₀.2.1, z₀.2.2.1, z₀.2.2.2.1, z₀.2.2.2.2.1,
          Function.update vel.wings.wingAngVel i (vel.wings.wingAngVel i)) := by
      rw [Function.update_eq_self]; exact hL
    have hc : HasFDerivAt (fun ω ↦ lagrangian p geom cfg
          { vel with wings := { wingAngVel := Function.update vel.wings.wingAngVel i ω } })
        (L'.comp φ6) (vel.wings.wingAngVel i) :=
      (hL'.comp (vel.wings.wingAngVel i)
        ((hasFDerivAt_const z₀.1 _).prodMk ((hasFDerivAt_const z₀.2.1 _).prodMk
          ((hasFDerivAt_const z₀.2.2.1 _).prodMk ((hasFDerivAt_const z₀.2.2.2.1 _).prodMk
            ((hasFDerivAt_const z₀.2.2.2.2.1 _).prodMk
              (hasFDerivAt_update_single vel.wings.wingAngVel i))))))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [lagrangian_eq_lagrangianMat]; rfl)
    rw [show ((0 : _), (0 : _), (0 : _), (0 : _), (0 : _), Pi.single i (δΩw i)) = φ6 (δΩw i)
      from rfl, ← ContinuousLinearMap.comp_apply, ← hc.fderiv, clm_fin3_apply]; rfl
  change L' (δp, dAB, dAw, δv, δΩB, δΩw) = _
  rw [hsplit]; simp only [map_add, h1, h2, h3, h4, h5, h6]; ring

private lemma contDiff_rot_of_hasDerivAt {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ} {Ω : ℝ → Fin 3 → ℝ}
    (hR : ∀ t a b, HasDerivAt (fun s ↦ R s a b) ((R t * crossProductMatrix ℝ (Ω t)) a b) t)
    (hΩ : ContDiff ℝ 1 Ω) : ContDiff ℝ 1 R := by
  rw [contDiff_mat_iff]; intro r c
  have hRc : ∀ m k, Continuous (fun t ↦ R t m k) :=
    fun m k ↦ continuous_iff_continuousAt.mpr fun t ↦ (hR t m k).continuousAt
  have hd : Continuous (fun t ↦ (R t * crossProductMatrix ℝ (Ω t)) r c) := by
    simp only [Matrix.mul_apply]; exact continuous_sum Finset.univ _ fun m _ ↦
      (hRc r m).mul (contDiff_mat_iff.mp (contDiff_hat3 hΩ) m c).continuous
  exact contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hR t r c).differentiableAt,
    by simpa only [funext fun t ↦ (hR t r c).deriv] using hd⟩

theorem contDiff_curve_stateVel {cfg : ℝ → MultibodyConfig} {vel : ℝ → MultibodyVelocity}
    (hp : ∀ t, HasDerivAt (fun s ↦ (cfg s).body.position) (vel t).body.linVel t)
    (hAB : ∀ t a b, HasDerivAt
      (fun s ↦ ((cfg s).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).body.attitude : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ (vel t).body.angVel) a b) t)
    (hAi : ∀ i t a b, HasDerivAt
      (fun s ↦ ((cfg s).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) a b)
      ((((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
        crossProductMatrix ℝ ((vel t).wings.wingAngVel i)) a b) t)
    (hlin : ContDiff ℝ 1 (fun t ↦ (vel t).body.linVel))
    (hangB : ContDiff ℝ 1 (fun t ↦ (vel t).body.angVel))
    (hangW : ∀ i, ContDiff ℝ 1 (fun t ↦ (vel t).wings.wingAngVel i)) :
    ContDiff ℝ 1 (fun t ↦ stateVelOf (cfg t) (vel t)) :=
  (contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hp t).differentiableAt,
    by simpa only [funext fun t ↦ (hp t).deriv] using hlin.continuous⟩).prodMk
    ((contDiff_rot_of_hasDerivAt hAB hangB).prodMk
      ((contDiff_pi.mpr fun i ↦ contDiff_rot_of_hasDerivAt (hAi i) (hangW i)).prodMk
        (hlin.prodMk (hangB.prodMk (contDiff_pi.mpr hangW)))))

theorem contDiff_momentum_and_continuous_el (p : BodyInertiaParams)
    (geom : OrnithopterGeometry) {cfg : ℝ → MultibodyConfig} {vel : ℝ → MultibodyVelocity}
    (hz : ContDiff ℝ 1 (fun t ↦ stateVelOf (cfg t) (vel t))) :
    ContDiff ℝ 1 (fun t ↦ lagrangianLinVelGrad p geom (cfg t) (vel t)) ∧
    ContDiff ℝ 1 (fun t ↦ lagrangianBodyAngVelGrad p geom (cfg t) (vel t)) ∧
    (∀ i, ContDiff ℝ 1 (fun t ↦ lagrangianWingAngVelGrad p geom (cfg t) (vel t) i)) ∧
    Continuous (elTransLHS p geom cfg vel) ∧ Continuous (elBodyRotLHS p geom cfg vel) ∧
    (∀ i, Continuous (elWingRotLHS p geom cfg vel i)) := by
  have hfd : ∀ {d : ℝ → StateVel}, ContDiff ℝ 1 d → ContDiff ℝ 1 (fun t ↦
      (fderiv ℝ (lagrangianOnStateVel p geom) (stateVelOf (cfg t) (vel t))) (d t)) :=
    fun hd ↦ ((contDiff_lagrangianOnStateVel p geom).contDiff_fderiv_apply (m := 1)
      (by norm_num)).comp (hz.prodMk hd)
  have hdot_e : ∀ (v : Fin 3 → ℝ) (k : Fin 3), v ⬝ᵥ stdBasis3 k = v k := fun v k ↦ by
    simp [dotProduct, stdBasis3_apply, Pi.single_apply]
  have hfd_const : ∀ (f : MultibodyConfig → MultibodyVelocity → Fin 3 → ℝ) (v : Fin 3 → StateVel),
      (∀ t k, f (cfg t) (vel t) k =
        (fderiv ℝ (lagrangianOnStateVel p geom) (stateVelOf (cfg t) (vel t))) (v k)) →
      ContDiff ℝ 1 (fun t ↦ f (cfg t) (vel t)) := fun f v hv ↦ contDiff_pi.mpr fun k ↦ by
    rw [show (fun t ↦ f (cfg t) (vel t) k) = _ from funext fun t ↦ hv t k]
    exact hfd contDiff_const
  have hPos_cd : ContDiff ℝ 1 (fun t ↦ lagrangianPosGrad p geom (cfg t) (vel t)) :=
    hfd_const _ (fun k ↦ (stdBasis3 k, 0, (fun _ ↦ 0), 0, 0, 0)) fun t k ↦ by
      have h := fderiv_lagrangianOnStateVel_apply p geom (cfg t) (vel t) (stdBasis3 k) 0 0 0 0 0
      simp only [Pi.zero_apply, map_zero, Matrix.mul_zero, dotProduct_zero, sub_zero, add_zero,
        Finset.sum_const_zero, hdot_e] at h; exact h.symm
  have hLin_cd : ContDiff ℝ 1 (fun t ↦ lagrangianLinVelGrad p geom (cfg t) (vel t)) :=
    hfd_const _ (fun k ↦ (0, 0, (fun _ ↦ 0), stdBasis3 k, 0, 0)) fun t k ↦ by
      have h := fderiv_lagrangianOnStateVel_apply p geom (cfg t) (vel t) 0 0 (stdBasis3 k) 0 0 0
      simp only [Pi.zero_apply, map_zero, Matrix.mul_zero, dotProduct_zero, sub_zero, add_zero,
        zero_add, Finset.sum_const_zero, hdot_e] at h; exact h.symm
  have hBody_cd : ContDiff ℝ 1 (fun t ↦ lagrangianBodyAngVelGrad p geom (cfg t) (vel t)) :=
    hfd_const _ (fun k ↦ (0, 0, (fun _ ↦ 0), 0, stdBasis3 k, 0)) fun t k ↦ by
      have h := fderiv_lagrangianOnStateVel_apply p geom (cfg t) (vel t) 0 0 0 (stdBasis3 k) 0 0
      simp only [Pi.zero_apply, map_zero, Matrix.mul_zero, dotProduct_zero, sub_zero, add_zero,
        zero_add, Finset.sum_const_zero, hdot_e] at h; exact h.symm
  have hWing_cd : ∀ i, ContDiff ℝ 1 (fun t ↦ lagrangianWingAngVelGrad p geom (cfg t) (vel t) i) :=
    fun i ↦ hfd_const (fun c w ↦ lagrangianWingAngVelGrad p geom c w i)
      (fun k ↦ (0, 0, (fun _ ↦ 0), 0, 0, Pi.single i (stdBasis3 k))) fun t k ↦ by
      have h := fderiv_lagrangianOnStateVel_apply p geom (cfg t) (vel t) 0 0 0 0 0
        (Pi.single i (stdBasis3 k))
      simp only [Pi.zero_apply, map_zero, Matrix.mul_zero, dotProduct_zero, sub_zero, zero_add,
        Finset.sum_const_zero] at h
      rw [h, Finset.sum_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim), Pi.single_eq_same, hdot_e]
  have hAttB_c : Continuous (fun t ↦ lagrangianBodyAttRowCrossGrad p geom (cfg t) (vel t)) :=
    continuous_pi_iff.mpr fun k ↦
      (hfd (contDiff_const.prodMk (((contDiff_matMul3 (contDiff_fst.comp (contDiff_snd.comp hz))
        contDiff_const).neg).prodMk contDiff_const))).continuous.congr fun t ↦ by
        have h :=
          fderiv_lagrangianOnStateVel_apply p geom (cfg t) (vel t) 0 (-stdBasis3 k) 0 0 0 0
        simp only [Pi.zero_apply, map_neg, Matrix.mul_neg, map_zero, Matrix.mul_zero,
          dotProduct_zero, dotProduct_neg, sub_neg_eq_add, zero_add, add_zero, sub_zero,
          Finset.sum_const_zero, hdot_e] at h; exact h
  have hAttW_c : ∀ i,
      Continuous (fun t ↦ lagrangianWingAttRowCrossGrad p geom (cfg t) (vel t) i) :=
    fun i ↦ continuous_pi_iff.mpr fun k ↦ by
      let σ := ContinuousLinearMap.single ℝ (fun _ : Fin 4 ↦ Matrix (Fin 3) (Fin 3) ℝ) i
      have hAi_cd : ContDiff ℝ 1 (fun t ↦ ((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ)) :=
        contDiff_pi.mp (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp hz))) i
      have hdw : ContDiff ℝ 1 (fun t ↦ ((0, 0,
          σ (-(((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (stdBasis3 k))), 0, 0, 0) : StateVel)) :=
        contDiff_const.prodMk (contDiff_const.prodMk ((σ.contDiff.comp (contDiff_matMul3 hAi_cd
          contDiff_const).neg).prodMk contDiff_const))
      refine (hfd hdw).continuous.congr fun t ↦ ?_
      let eNeg : Fin 4 → Fin 3 → ℝ := Pi.single i (-stdBasis3 k)
      have h := fderiv_lagrangianOnStateVel_apply p geom (cfg t) (vel t) 0 0 0 0 eNeg 0
      have hpi : (fun j ↦ ((cfg t).wings.wing j : Matrix (Fin 3) (Fin 3) ℝ) *
          crossProductMatrix ℝ (eNeg j)) =
          σ (-(((cfg t).wings.wing i : Matrix (Fin 3) (Fin 3) ℝ) *
            crossProductMatrix ℝ (stdBasis3 k))) := by
        ext j r c; by_cases hji : j = i <;> simp [hji, eNeg, σ]
      rw [hpi] at h; simp only [Pi.zero_apply, dotProduct_zero, zero_sub, add_zero, sub_zero,
        map_zero, Matrix.mul_zero, Finset.sum_const_zero] at h
      rw [h, Finset.sum_eq_single i (fun j _ hji ↦ by simp [eNeg, Pi.single_eq_of_ne hji])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp [eNeg, hdot_e]
  have hcross_c : ∀ {u v : ℝ → Fin 3 → ℝ}, Continuous u → Continuous v →
      Continuous (fun t ↦ u t ⨯₃ v t) := fun {u v} hu hv ↦ continuous_pi_iff.mpr fun k ↦ by
    fin_cases k
    · change Continuous (fun t ↦ (u t ⨯₃ v t) 0)
      simp_rw [PaperLib.Dynamics.crossProduct_apply_zero]
      exact (((continuous_apply 1).comp hu).mul ((continuous_apply 2).comp hv)).sub
        (((continuous_apply 2).comp hu).mul ((continuous_apply 1).comp hv))
    · change Continuous (fun t ↦ (u t ⨯₃ v t) 1)
      simp_rw [PaperLib.Dynamics.crossProduct_apply_one]
      exact (((continuous_apply 2).comp hu).mul ((continuous_apply 0).comp hv)).sub
        (((continuous_apply 0).comp hu).mul ((continuous_apply 2).comp hv))
    · change Continuous (fun t ↦ (u t ⨯₃ v t) 2)
      simp_rw [PaperLib.Dynamics.crossProduct_apply_two]
      exact (((continuous_apply 0).comp hu).mul ((continuous_apply 1).comp hv)).sub
        (((continuous_apply 1).comp hu).mul ((continuous_apply 0).comp hv))
  have hΩB_c := (contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp
    (contDiff_snd.comp (contDiff_snd.comp hz))))).continuous
  have hΩw_c : ∀ i, Continuous (fun t ↦ (vel t).wings.wingAngVel i) := fun i ↦
    (contDiff_pi.mp (contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp
      (contDiff_snd.comp (contDiff_snd.comp hz))))) i).continuous
  refine ⟨hLin_cd, hBody_cd, hWing_cd, ?_, ?_, fun i ↦ ?_⟩
  · rw [elTransLHS_def]; exact (hLin_cd.continuous_deriv le_rfl).sub hPos_cd.continuous
  · rw [elBodyRotLHS_def]
    exact ((hBody_cd.continuous_deriv le_rfl).add
      (hcross_c hΩB_c hBody_cd.continuous)).add hAttB_c
  · rw [elWingRotLHS_def]
    exact (((hWing_cd i).continuous_deriv le_rfl).add
      (hcross_c (hΩw_c i) (hWing_cd i).continuous)).add (hAttW_c i)

end ElementwiseCalc

end SmoothCalculusHelpers

end Papers.arxiv_2301_03187
