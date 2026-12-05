module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ruo Li, Yixiao Lu, Yanli Wang,
"A highly efficient asymptotic preserving IMEX method for the quantum BGK equation",
arXiv:2312.16585 (v1), https://arxiv.org/abs/2312.16585v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.NonlinearKineticDecoupling.BoltzmannCollision
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-!
# Quantum Boltzmann and Quantum BGK Preliminaries

Elastic $\sigma$-representation collision geometry on $\mathbb{R}^D$, the cubic Uehling–Uhlenbeck
quantum Boltzmann collision operator and its classical limit, Pauli exclusion bounds, macroscopic
fluid moments (density, bulk velocity, internal energy, pressure tensor, deviatoric stress tensor,
and heat flux), Bose–Einstein, Fermi–Dirac, and classical Maxwellian equilibria, stationary
collision and moment-symmetry properties, the quantum BGK relaxation operator, moment-matching
conditions, collisional conservation of mass, momentum, and kinetic energy, and the quantum
$H$-theorem with equilibrium equality characterizations.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2312_16585`:

- Collision geometry: `sigmaPostVel`, `sigmaPostVelStar`, `sigmaPostVel_add_sigmaPostVelStar`,
  `sigmaPostVel_sub_sigmaPostVelStar`, `norm_sigmaPostVel_sub_sigmaPostVelStar`,
  `norm_sq_sigmaPostVel_add_norm_sq`, `norm_sq_sigmaPostVel_sub_add_norm_sq`.
- Boltzmann operators & Pauli bound: `quantumCollisionBracket`, `quantumBoltzmannOp`,
  `classicalBoltzmannOp`, `quantumBoltzmannOp_zero`, `IsPauliBounded`.
- Macroscopic variables: `macroDensity`, `macroVelocity`, `macroInternalEnergy`,
  `macroPressureTensor`, `macroStressTensor`, `macroHeatFlux`,
  `integral_smul_sub_macroVelocity_eq_zero`, `trace_macroPressureTensor`, `trace_macroStressTensor`,
  `trace_macroStressTensor_three`.
- Quantum & classical Maxwellians: `quantumMaxwellian`, `quantumMaxwellian_eq_fugacity_sign_form`,
  `MeasureTheory.globalMaxwellian`, `quantumMaxwellian_zero_eq_globalMaxwellian`,
  `quantumMaxwellian_pos_of_bose_subcritical`, `quantumMaxwellian_pos_of_bose_critical`,
  `exists_quantumMaxwellian_neg_of_bose_supercritical`,
  `quantumMaxwellian_pos_and_lt_inv_of_fermi`, `isPauliBounded_quantumMaxwellian`,
  `quantumBoltzmannOp_quantumMaxwellian`, `integrable_quantumMaxwellian`,
  `macroDensity_quantumMaxwellian_pos`, `macroVelocity_quantumMaxwellian`,
  `macroHeatFlux_quantumMaxwellian`, `macroStressTensor_quantumMaxwellian_three`.
- Quantum BGK conservation & $H$-theorem: `quantumBGKOp`, `MatchesMacroMoments`,
  `matchesMacroMoments_quantumMaxwellian_iff`, `integral_quantumBGKOp_eq_zero`,
  `integral_quantumBGKOp_smul_eq_zero`, `integral_quantumBGKOp_mul_norm_sq_eq_zero`,
  `quantumEntropyVarphi`, `quantumEntropyVarphi_quantumMaxwellian`,
  `integral_quantumBGKOp_mul_quantumEntropyVarphi_nonpos`,
  `integral_quantumBGKOp_mul_quantumEntropyVarphi_eq_zero_iff`,
  `integral_quantumBGKOp_mul_quantumEntropyVarphi_eq_zero_iff_eq`,
  `quantumCollisionBracket_mul_quantumEntropyVarphi_fourTerm_nonpos`,
  `quantumCollisionBracket_mul_quantumEntropyVarphi_fourTerm_eq_zero_iff`.

## Source correspondence

- `\label{sec:QBGK}` (`article_ansatz.tex`, Section 2): `\label{eq:Boltz}`,
  `\label{eq:z_T}`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace Papers.arxiv_2312_16585

/-! ### Section 1: Elastic $\sigma$-Representation Collision Geometry -/

section SigmaCollisionGeometry

variable {D : ℕ}

/-- First post-collision velocity
$v' = \frac{1}{2}(v + v_*) + \frac{1}{2}\lVert v - v_* \rVert \sigma \in \mathbb{R}^D$ in the
elastic $\sigma$-representation. -/
noncomputable def sigmaPostVel (v vStar σ : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  (1 / 2 : ℝ) • (v + vStar) + (‖v - vStar‖ / 2) • σ
/-- Unfolding identity for `sigmaPostVel`. -/
theorem sigmaPostVel_def (v vStar σ : EuclideanSpace ℝ (Fin D)) :
    sigmaPostVel v vStar σ = (1 / 2 : ℝ) • (v + vStar) + (‖v - vStar‖ / 2) • σ := rfl
@[simp, grind =]
lemma sigmaPostVel_apply (v vStar σ : EuclideanSpace ℝ (Fin D)) :
    sigmaPostVel v vStar σ = (1 / 2 : ℝ) • (v + vStar) + (‖v - vStar‖ / 2) • σ := rfl

/-- Second post-collision velocity
$v_*' = \frac{1}{2}(v + v_*) - \frac{1}{2}\lVert v - v_* \rVert \sigma \in \mathbb{R}^D$ in the
elastic $\sigma$-representation. -/
noncomputable def sigmaPostVelStar (v vStar σ : EuclideanSpace ℝ (Fin D)) :
    EuclideanSpace ℝ (Fin D) :=
  (1 / 2 : ℝ) • (v + vStar) - (‖v - vStar‖ / 2) • σ
/-- Unfolding identity for `sigmaPostVelStar`. -/
theorem sigmaPostVelStar_def (v vStar σ : EuclideanSpace ℝ (Fin D)) :
    sigmaPostVelStar v vStar σ = (1 / 2 : ℝ) • (v + vStar) - (‖v - vStar‖ / 2) • σ := rfl
@[simp, grind =]
lemma sigmaPostVelStar_apply (v vStar σ : EuclideanSpace ℝ (Fin D)) :
    sigmaPostVelStar v vStar σ = (1 / 2 : ℝ) • (v + vStar) - (‖v - vStar‖ / 2) • σ := rfl

/-- Conservation of total momentum $v' + v_*' = v + v_*$ in the $\sigma$-representation. -/
theorem sigmaPostVel_add_sigmaPostVelStar (v vStar σ : EuclideanSpace ℝ (Fin D)) :
    sigmaPostVel v vStar σ + sigmaPostVelStar v vStar σ = v + vStar := by
  ext i; simp [sigmaPostVel, sigmaPostVelStar]; ring

/-- Relative post-collision velocity vector $v' - v_*' = \lVert v - v_* \rVert \sigma$. -/
theorem sigmaPostVel_sub_sigmaPostVelStar (v vStar σ : EuclideanSpace ℝ (Fin D)) :
    sigmaPostVel v vStar σ - sigmaPostVelStar v vStar σ = ‖v - vStar‖ • σ := by
  ext i; simp [sigmaPostVel, sigmaPostVelStar]; ring

private lemma sigmaPostVel_sub_const (v vStar σ u : EuclideanSpace ℝ (Fin D)) :
    sigmaPostVel v vStar σ - u = sigmaPostVel (v - u) (vStar - u) σ := by
  rw [sigmaPostVel_def, sigmaPostVel_def, sub_sub_sub_cancel_right]; ext i; simp; ring

private lemma sigmaPostVelStar_sub_const (v vStar σ u : EuclideanSpace ℝ (Fin D)) :
    sigmaPostVelStar v vStar σ - u = sigmaPostVelStar (v - u) (vStar - u) σ := by
  rw [sigmaPostVelStar_def, sigmaPostVelStar_def, sub_sub_sub_cancel_right]; ext i; simp; ring

/-- Preservation of relative speed $\lVert v' - v_*' \rVert = \lVert v - v_* \rVert$ for unit
direction $\lVert \sigma \rVert = 1$. -/
theorem norm_sigmaPostVel_sub_sigmaPostVelStar (v vStar : EuclideanSpace ℝ (Fin D))
    {σ : EuclideanSpace ℝ (Fin D)} (hσ : ‖σ‖ = 1) :
    ‖sigmaPostVel v vStar σ - sigmaPostVelStar v vStar σ‖ = ‖v - vStar‖ := by
  rw [sigmaPostVel_sub_sigmaPostVelStar, norm_smul, Real.norm_of_nonneg (norm_nonneg _), hσ,
    mul_one]

/-- Conservation of total kinetic energy $\lVert v' \rVert^2 + \lVert v_*' \rVert^2 =
\lVert v \rVert^2 + \lVert v_* \rVert^2$ for every unit direction $\lVert \sigma \rVert = 1$. -/
theorem norm_sq_sigmaPostVel_add_norm_sq (v vStar : EuclideanSpace ℝ (Fin D))
    {σ : EuclideanSpace ℝ (Fin D)} (hσ : ‖σ‖ = 1) :
    ‖sigmaPostVel v vStar σ‖ ^ 2 + ‖sigmaPostVelStar v vStar σ‖ ^ 2 = ‖v‖ ^ 2 + ‖vStar‖ ^ 2 := by
  have hpara : ∀ x y : EuclideanSpace ℝ (Fin D),
      2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) = ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 := fun x y ↦ by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hpost := hpara (sigmaPostVel v vStar σ) (sigmaPostVelStar v vStar σ)
  rw [sigmaPostVel_add_sigmaPostVelStar, norm_sigmaPostVel_sub_sigmaPostVelStar v vStar hσ] at hpost
  linarith [hpara v vStar]

/-- Conservation of shifted kinetic energy $\lVert v' - u \rVert^2 + \lVert v_*' - u \rVert^2 =
\lVert v - u \rVert^2 + \lVert v_* - u \rVert^2$ around any $u \in \mathbb{R}^D$ for unit
$\lVert \sigma \rVert = 1$. -/
theorem norm_sq_sigmaPostVel_sub_add_norm_sq (v vStar u : EuclideanSpace ℝ (Fin D))
    {σ : EuclideanSpace ℝ (Fin D)} (hσ : ‖σ‖ = 1) :
    ‖sigmaPostVel v vStar σ - u‖ ^ 2 + ‖sigmaPostVelStar v vStar σ - u‖ ^ 2 =
      ‖v - u‖ ^ 2 + ‖vStar - u‖ ^ 2 := by
  rw [sigmaPostVel_sub_const, sigmaPostVelStar_sub_const]
  exact norm_sq_sigmaPostVel_add_norm_sq (v - u) (vStar - u) hσ

end SigmaCollisionGeometry

/-! ### Section 2: Quantum and Classical Boltzmann Collision Operators -/

section CollisionOperators

variable {D : ℕ}

/-- Cubic Uehling–Uhlenbeck quantum collision bracket
$f(v') f(v_*') (1 - \theta_0 f(v)) (1 - \theta_0 f(v_*)) -
f(v) f(v_*) (1 - \theta_0 f(v')) (1 - \theta_0 f(v_*'))$. -/
noncomputable def quantumCollisionBracket (θ₀ : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (v vStar σ : EuclideanSpace ℝ (Fin D)) : ℝ :=
  f (sigmaPostVel v vStar σ) * f (sigmaPostVelStar v vStar σ) * (1 - θ₀ * f v) *
      (1 - θ₀ * f vStar) -
    f v * f vStar * (1 - θ₀ * f (sigmaPostVel v vStar σ)) *
      (1 - θ₀ * f (sigmaPostVelStar v vStar σ))
/-- Unfolding identity for `quantumCollisionBracket`. -/
theorem quantumCollisionBracket_def (θ₀ : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (v vStar σ : EuclideanSpace ℝ (Fin D)) :
    quantumCollisionBracket θ₀ f v vStar σ =
      f (sigmaPostVel v vStar σ) * f (sigmaPostVelStar v vStar σ) * (1 - θ₀ * f v) *
          (1 - θ₀ * f vStar) -
        f v * f vStar * (1 - θ₀ * f (sigmaPostVel v vStar σ)) *
          (1 - θ₀ * f (sigmaPostVelStar v vStar σ)) := rfl
@[simp, grind =]
lemma quantumCollisionBracket_zero (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (v vStar σ : EuclideanSpace ℝ (Fin D)) :
    quantumCollisionBracket 0 f v vStar σ =
      f (sigmaPostVel v vStar σ) * f (sigmaPostVelStar v vStar σ) - f v * f vStar := by
  simp [quantumCollisionBracket]

/-- Quantum Boltzmann collision operator
$\mathcal{Q}_{\mathrm{q}}[f](v) = \int_{\mathbb{R}^D} \int_{\mathbb{S}^{D-1}}
B(v - v_*, \sigma) \mathcal{C}_{\theta_0}[f](v, v_*, \sigma) \,
\mathrm{d}\sigma \, \mathrm{d}v_*$. -/
noncomputable def quantumBoltzmannOp (θ₀ : ℝ)
    (B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∫ vStar, ∫ σ, B (v - vStar) σ * quantumCollisionBracket θ₀ f v vStar σ
    ∂MeasureTheory.sphereSurfaceMeasure D
/-- Unfolding identity for `quantumBoltzmannOp`. -/
theorem quantumBoltzmannOp_def (θ₀ : ℝ)
    (B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    quantumBoltzmannOp θ₀ B f v = ∫ vStar, ∫ σ,
      B (v - vStar) σ * quantumCollisionBracket θ₀ f v vStar σ
      ∂MeasureTheory.sphereSurfaceMeasure D := rfl

/-- Classical Boltzmann collision operator in $\sigma$-representation:
$\mathcal{Q}_c[f](v) = \int_{\mathbb{R}^D} \int_{\mathbb{S}^{D-1}}
B(v - v_*, \sigma) (f(v') f(v_*') - f(v) f(v_*)) \,
\mathrm{d}\sigma \, \mathrm{d}v_*$. -/
noncomputable def classicalBoltzmannOp
    (B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∫ vStar, ∫ σ, B (v - vStar) σ *
    (f (sigmaPostVel v vStar σ) * f (sigmaPostVelStar v vStar σ) - f v * f vStar)
    ∂MeasureTheory.sphereSurfaceMeasure D
/-- Unfolding identity for `classicalBoltzmannOp`. -/
theorem classicalBoltzmannOp_def
    (B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    classicalBoltzmannOp B f v = ∫ vStar, ∫ σ, B (v - vStar) σ *
      (f (sigmaPostVel v vStar σ) * f (sigmaPostVelStar v vStar σ) - f v * f vStar)
      ∂MeasureTheory.sphereSurfaceMeasure D := rfl

/-- At $\theta_0 = 0$, the quantum Boltzmann operator reduces identically to the classical
Boltzmann operator. -/
@[simp, grind =]
theorem quantumBoltzmannOp_zero
    (B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (f : EuclideanSpace ℝ (Fin D) → ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    quantumBoltzmannOp 0 B f v = classicalBoltzmannOp B f v := by
  simp [quantumBoltzmannOp_def, classicalBoltzmannOp_def]

/-- Pointwise Fermi–Dirac Pauli exclusion bound $0 \le f(v) \le 1 / \theta_0$ for all velocities
$v \in \mathbb{R}^D$. -/
def IsPauliBounded (θ₀ : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  ∀ v, 0 ≤ f v ∧ f v ≤ 1 / θ₀
/-- Unfolding equivalence for `IsPauliBounded`. -/
theorem isPauliBounded_def (θ₀ : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    IsPauliBounded θ₀ f ↔ ∀ v, 0 ≤ f v ∧ f v ≤ 1 / θ₀ := Iff.rfl
@[simp, grind =]
lemma isPauliBounded_iff {θ₀ : ℝ} {f : EuclideanSpace ℝ (Fin D) → ℝ} :
    IsPauliBounded θ₀ f ↔ ∀ v, 0 ≤ f v ∧ f v ≤ 1 / θ₀ := Iff.rfl

/-- Under `IsPauliBounded θ₀ f` with $\theta_0 > 0$, the Pauli blocking factor $1 - \theta_0 f(v)$
is pointwise non-negative. -/
theorem one_sub_mul_nonneg_of_isPauliBounded {θ₀ : ℝ} (hθ : 0 < θ₀)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} (hf : IsPauliBounded θ₀ f) (v : EuclideanSpace ℝ (Fin D)) :
    0 ≤ 1 - θ₀ * f v := by linarith [(le_div_iff₀ hθ).mp (hf v).2]

end CollisionOperators

/-! ### Section 3: Macroscopic Variables, Stress Tensor, and Heat Flux -/

section MacroscopicMoments

variable {D : ℕ}

/-- Macroscopic mass density $\rho = \int_{\mathbb{R}^D} f(v) \, \mathrm{d}v$. -/
noncomputable def macroDensity (f : EuclideanSpace ℝ (Fin D) → ℝ) : ℝ := ∫ v, f v
/-- Unfolding identity for `macroDensity`. -/
theorem macroDensity_def (f : EuclideanSpace ℝ (Fin D) → ℝ) : macroDensity f = ∫ v, f v := rfl

/-- Macroscopic bulk velocity $u = \rho^{-1} \int_{\mathbb{R}^D} v f(v) \, \mathrm{d}v$. -/
noncomputable def macroVelocity (f : EuclideanSpace ℝ (Fin D) → ℝ) : EuclideanSpace ℝ (Fin D) :=
  (macroDensity f)⁻¹ • ∫ v, f v • v
/-- Unfolding identity for `macroVelocity`. -/
theorem macroVelocity_def (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    macroVelocity f = (macroDensity f)⁻¹ • ∫ v, f v • v := rfl

/-- Macroscopic specific internal energy
$e_0 = (2 \rho)^{-1} \int_{\mathbb{R}^D} \lVert v - u \rVert^2 f(v) \, \mathrm{d}v$. -/
noncomputable def macroInternalEnergy (f : EuclideanSpace ℝ (Fin D) → ℝ) : ℝ :=
  (2 * macroDensity f)⁻¹ * ∫ v, ‖v - macroVelocity f‖ ^ 2 * f v
/-- Unfolding identity for `macroInternalEnergy`. -/
theorem macroInternalEnergy_def (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    macroInternalEnergy f = (2 * macroDensity f)⁻¹ * ∫ v, ‖v - macroVelocity f‖ ^ 2 * f v := rfl

/-- Full second-order centered pressure tensor
$P_{kl} = \int_{\mathbb{R}^D} (v_k - u_k)(v_l - u_l) f(v) \, \mathrm{d}v$. -/
noncomputable def macroPressureTensor (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun k l ↦ ∫ v, (v k - macroVelocity f k) * (v l - macroVelocity f l) * f v
/-- Unfolding identity for `macroPressureTensor`. -/
theorem macroPressureTensor_def (f : EuclideanSpace ℝ (Fin D) → ℝ) : macroPressureTensor f =
    Matrix.of fun k l ↦ ∫ v, (v k - macroVelocity f k) * (v l - macroVelocity f l) * f v := rfl
@[simp, grind =]
lemma macroPressureTensor_apply (f : EuclideanSpace ℝ (Fin D) → ℝ) (k l : Fin D) :
    macroPressureTensor f k l =
      ∫ v, (v k - macroVelocity f k) * (v l - macroVelocity f l) * f v := rfl

/-- Deviatoric stress tensor $\mathbb{P}_{kl} = \int_{\mathbb{R}^D} \big((v_k - u_k)(v_l - u_l) -
\frac{1}{3} \lVert v - u \rVert^2 \delta_{kl}\big) f(v) \, \mathrm{d}v$. -/
noncomputable def macroStressTensor (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun k l ↦ ∫ v, ((v k - macroVelocity f k) * (v l - macroVelocity f l) -
    (1 / 3 : ℝ) * ‖v - macroVelocity f‖ ^ 2 * (if k = l then 1 else 0)) * f v
/-- Unfolding identity for `macroStressTensor`. -/
theorem macroStressTensor_def (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    macroStressTensor f = Matrix.of fun k l ↦ ∫ v,
      ((v k - macroVelocity f k) * (v l - macroVelocity f l) -
        (1 / 3 : ℝ) * ‖v - macroVelocity f‖ ^ 2 * (if k = l then 1 else 0)) * f v := rfl
@[simp, grind =]
lemma macroStressTensor_apply (f : EuclideanSpace ℝ (Fin D) → ℝ) (k l : Fin D) :
    macroStressTensor f k l = ∫ v, ((v k - macroVelocity f k) * (v l - macroVelocity f l) -
      (1 / 3 : ℝ) * ‖v - macroVelocity f‖ ^ 2 * (if k = l then 1 else 0)) * f v := rfl

/-- Macroscopic heat flux vector
$q = \frac{1}{2} \int_{\mathbb{R}^D} (v - u) \lVert v - u \rVert^2 f(v) \, \mathrm{d}v$. -/
noncomputable def macroHeatFlux (f : EuclideanSpace ℝ (Fin D) → ℝ) : EuclideanSpace ℝ (Fin D) :=
  (1 / 2 : ℝ) • ∫ v, (‖v - macroVelocity f‖ ^ 2 * f v) • (v - macroVelocity f)
/-- Unfolding identity for `macroHeatFlux`. -/
theorem macroHeatFlux_def (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    macroHeatFlux f =
      (1 / 2 : ℝ) • ∫ v, (‖v - macroVelocity f‖ ^ 2 * f v) • (v - macroVelocity f) := rfl

private lemma macroDensity_smul_macroVelocity {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ : macroDensity f ≠ 0) : macroDensity f • macroVelocity f = ∫ v, f v • v := by
  rw [macroVelocity_def, smul_smul, mul_inv_cancel₀ hρ, one_smul]

/-- The first centered velocity moment $\int_{\mathbb{R}^D} f(v) (v - u) \, \mathrm{d}v$ vanishes
whenever $f$ and $v f(v)$ are integrable and $\rho \ne 0$. -/
theorem integral_smul_sub_macroVelocity_eq_zero {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hρ : macroDensity f ≠ 0) (hf : Integrable f) (hfv : Integrable (fun v ↦ f v • v)) :
    (∫ v, f v • (v - macroVelocity f)) = 0 := by
  have heq : (fun v ↦ f v • (v - macroVelocity f)) = fun v ↦ f v • v - f v • macroVelocity f := by
    ext v i; simp [smul_sub]
  rw [heq, integral_sub hfv (hf.smul_const (macroVelocity f)), integral_smul_const,
    ← macroDensity_def, macroDensity_smul_macroVelocity hρ, sub_self]

/-- Symmetry $P^\top = P$ of the macroscopic pressure tensor. -/
theorem macroPressureTensor_transpose (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    (macroPressureTensor f).transpose = macroPressureTensor f := by
  ext k l; simp only [Matrix.transpose_apply, macroPressureTensor_apply]; congr 1; ext v; ring

/-- Symmetry $\mathbb{P}^\top = \mathbb{P}$ of the macroscopic stress tensor. -/
theorem macroStressTensor_transpose (f : EuclideanSpace ℝ (Fin D) → ℝ) :
    (macroStressTensor f).transpose = macroStressTensor f := by
  ext k l; simp only [Matrix.transpose_apply, macroStressTensor_apply]; congr 1; ext v
  by_cases hkl : k = l
  · subst hkl; ring
  · simp [hkl, Ne.symm hkl, mul_comm]

private lemma integral_finset_sum_aux {ι : Type*} (s : Finset ι)
    {g : ι → EuclideanSpace ℝ (Fin D) → ℝ} (hg : ∀ i ∈ s, Integrable (g i)) :
    (∫ v, ∑ i ∈ s, g i v) = ∑ i ∈ s, ∫ v, g i v := by
  classical
  have hall : ∀ t : Finset ι, (∀ i ∈ t, Integrable (g i)) →
      Integrable (fun v ↦ ∑ i ∈ t, g i v) ∧ (∫ v, ∑ i ∈ t, g i v) = ∑ i ∈ t, ∫ v, g i v := by
    intro t; induction t using Finset.induction_on with
    | empty => intro _; simp
    | insert a t ha ih =>
      intro ht
      obtain ⟨hint_t, heq_t⟩ := ih fun i hi ↦ ht i (Finset.mem_insert_of_mem hi)
      have ha_int := ht a (Finset.mem_insert_self a t)
      simp_rw [Finset.sum_insert ha]
      exact ⟨ha_int.add hint_t, by rw [integral_add ha_int hint_t, heq_t]⟩
  exact (hall s hg).2

private lemma integrable_coord_sub_mul_of_norm_sq {f : EuclideanSpace ℝ (Fin D) → ℝ}
    {u : EuclideanSpace ℝ (Fin D)} (hf2 : Integrable (fun v ↦ ‖v - u‖ ^ 2 * f v)) (k l : Fin D) :
    Integrable (fun v ↦ (v k - u k) * (v l - u l) * f v) := by
  let ratio : EuclideanSpace ℝ (Fin D) → ℝ := fun v ↦ (v k - u k) * (v l - u l) / ‖v - u‖ ^ 2
  have hmk : Measurable (fun v : EuclideanSpace ℝ (Fin D) ↦ v k - u k) :=
    (EuclideanSpace.proj k).continuous.measurable.sub measurable_const
  have hml : Measurable (fun v : EuclideanSpace ℝ (Fin D) ↦ v l - u l) :=
    (EuclideanSpace.proj l).continuous.measurable.sub measurable_const
  have hmn : Measurable (fun v : EuclideanSpace ℝ (Fin D) ↦ ‖v - u‖ ^ 2) :=
    ((continuous_id.sub continuous_const).norm.pow 2).measurable
  have hrm : AEStronglyMeasurable ratio volume :=
    (show Measurable ratio from (hmk.mul hml).div hmn).aestronglyMeasurable
  have hb : ∀ᵐ v ∂volume, ‖ratio v‖ ≤ 1 := Filter.Eventually.of_forall fun v ↦ by
    dsimp only [ratio]; rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (sq_nonneg ‖v - u‖)]
    by_cases hv : v - u = 0
    · have hvk : v k - u k = 0 := by
        simpa using congr_arg (fun w : EuclideanSpace ℝ (Fin D) ↦ w k) hv
      simp [hv, hvk]
    · rw [div_le_one (sq_pos_of_pos (norm_pos_iff.mpr hv)), sq]
      exact mul_le_mul (by simpa using PiLp.norm_apply_le (v - u) k)
        (by simpa using PiLp.norm_apply_le (v - u) l) (abs_nonneg _) (norm_nonneg _)
  refine (hf2.bdd_mul hrm hb).congr (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only [ratio]
  by_cases hv : v - u = 0
  · have hvk : v k - u k = 0 := by simpa using congr_arg (fun w : EuclideanSpace ℝ (Fin D) ↦ w k) hv
    simp [hv, hvk]
  · rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))]

/-- The trace of the pressure tensor equals $\int_{\mathbb{R}^D} \lVert v - u \rVert^2 f(v) \,
\mathrm{d}v$. -/
theorem trace_macroPressureTensor {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf2 : Integrable (fun v ↦ ‖v - macroVelocity f‖ ^ 2 * f v)) :
    Matrix.trace (macroPressureTensor f) = ∫ v, ‖v - macroVelocity f‖ ^ 2 * f v := by
  rw [Matrix.trace, Finset.sum_congr rfl fun k _ ↦ by
      rw [Matrix.diag_apply, macroPressureTensor_apply],
    ← integral_finset_sum_aux Finset.univ fun k _ ↦ integrable_coord_sub_mul_of_norm_sq hf2 k k]
  refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
  dsimp only; rw [← Finset.sum_mul, EuclideanSpace.norm_sq_eq]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp [Real.norm_eq_abs, sq]

/-- General-$D$ trace identity $\mathrm{tr}(\mathbb{P}) = \big(1 - \frac{D}{3}\big)
\int_{\mathbb{R}^D} \lVert v - u \rVert^2 f(v) \, \mathrm{d}v$. -/
theorem trace_macroStressTensor {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf2 : Integrable (fun v ↦ ‖v - macroVelocity f‖ ^ 2 * f v)) :
    Matrix.trace (macroStressTensor f) =
      (1 - (D : ℝ) / 3) * ∫ v, ‖v - macroVelocity f‖ ^ 2 * f v := by
  have hdiag : ∀ k : Fin D, macroStressTensor f k k =
      macroPressureTensor f k k - (1 / 3 : ℝ) * ∫ v, ‖v - macroVelocity f‖ ^ 2 * f v := fun k ↦ by
    rw [macroStressTensor_apply, macroPressureTensor_apply]; simp only [↓reduceIte, mul_one]
    have hsub : (fun v ↦ ((v k - macroVelocity f k) * (v k - macroVelocity f k) -
          (1 / 3 : ℝ) * ‖v - macroVelocity f‖ ^ 2) * f v) =
        fun v ↦ (v k - macroVelocity f k) * (v k - macroVelocity f k) * f v -
          (1 / 3 : ℝ) * (‖v - macroVelocity f‖ ^ 2 * f v) := by ext v; ring
    rw [hsub, integral_sub (integrable_coord_sub_mul_of_norm_sq hf2 k k)
      (hf2.const_mul (1 / 3 : ℝ)), integral_const_mul]
  calc Matrix.trace (macroStressTensor f) = ∑ k : Fin D, macroStressTensor f k k := rfl
    _ = Matrix.trace (macroPressureTensor f) -
          (D : ℝ) * ((1 / 3 : ℝ) * ∫ v, ‖v - macroVelocity f‖ ^ 2 * f v) := by
        simp_rw [hdiag, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; rfl
    _ = (1 - (D : ℝ) / 3) * ∫ v, ‖v - macroVelocity f‖ ^ 2 * f v := by
        rw [trace_macroPressureTensor hf2]; ring

/-- In three velocity dimensions ($D = 3$), the stress tensor $\mathbb{P}$ is traceless. -/
theorem trace_macroStressTensor_three {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf2 : Integrable (fun v ↦ ‖v - macroVelocity f‖ ^ 2 * f v)) :
    Matrix.trace (macroStressTensor f) = 0 := by rw [trace_macroStressTensor hf2]; norm_num

end MacroscopicMoments

/-! ### Section 4: Quantum and Classical Maxwellians and Equilibrium Properties -/

section QuantumMaxwellian

variable {D : ℕ}

/-- Local quantum Maxwellian equilibrium
$\mathcal{M}_q(v) = \big(z^{-1} \exp(\lVert v - u \rVert^2 / (2 T)) + \theta_0\big)^{-1}$. -/
noncomputable def quantumMaxwellian (z : ℝ) (u : EuclideanSpace ℝ (Fin D)) (T θ₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (z⁻¹ * Real.exp (‖v - u‖ ^ 2 / (2 * T)) + θ₀)⁻¹
/-- Unfolding identity for `quantumMaxwellian`. -/
theorem quantumMaxwellian_def (z : ℝ) (u : EuclideanSpace ℝ (Fin D)) (T θ₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    quantumMaxwellian z u T θ₀ v = (z⁻¹ * Real.exp (‖v - u‖ ^ 2 / (2 * T)) + θ₀)⁻¹ := rfl

/-- Equivalence of `quantumMaxwellian` with the fugacity-sign representation
$\lvert \theta_0 \rvert^{-1} \big((z \lvert \theta_0 \rvert)^{-1}
\exp(\lVert v - u \rVert^2 / (2 T)) + \mathrm{sign}(\theta_0)\big)^{-1}$ for $\theta_0 \ne 0$. -/
theorem quantumMaxwellian_eq_fugacity_sign_form (z : ℝ) (u : EuclideanSpace ℝ (Fin D)) (T : ℝ)
    {θ₀ : ℝ} (hθ : θ₀ ≠ 0) (v : EuclideanSpace ℝ (Fin D)) :
    quantumMaxwellian z u T θ₀ v =
      |θ₀|⁻¹ * ((z * |θ₀|)⁻¹ * Real.exp (‖v - u‖ ^ 2 / (2 * T)) + Real.sign θ₀)⁻¹ := by
  have hsign : |θ₀| * Real.sign θ₀ = θ₀ := by
    rcases lt_or_gt_of_ne hθ with hlt | hgt
    · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
    · rw [Real.sign_of_pos hgt, abs_of_pos hgt]; ring
  have hfac : z⁻¹ * Real.exp (‖v - u‖ ^ 2 / (2 * T)) + θ₀ =
      |θ₀| * ((z * |θ₀|)⁻¹ * Real.exp (‖v - u‖ ^ 2 / (2 * T)) + Real.sign θ₀) := by
    rw [mul_add, mul_inv, ← mul_assoc, ← mul_assoc, mul_comm |θ₀| z⁻¹,
      mul_assoc z⁻¹ |θ₀| |θ₀|⁻¹, mul_inv_cancel₀ (abs_ne_zero.mpr hθ), mul_one, hsign]
  rw [quantumMaxwellian_def, hfac, mul_inv]

/-- At $\theta_0 = 0$, the quantum Maxwellian with $z = \rho (2 \pi T)^{-D / 2}$ reduces to
`MeasureTheory.globalMaxwellian ρ u T` (`\eqref{eq:c_Maxwellian}`). -/
theorem quantumMaxwellian_zero_eq_globalMaxwellian (ρ : ℝ) (u : EuclideanSpace ℝ (Fin D))
    (T : ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    quantumMaxwellian (ρ * (2 * Real.pi * T) ^ (-(D : ℝ) / 2)) u T 0 v =
      MeasureTheory.globalMaxwellian ρ u T v := by
  rw [quantumMaxwellian_def, globalMaxwellian_apply, add_zero, mul_inv, inv_inv, ← Real.exp_neg]
  congr 2; ring

private lemma quantumMaxwellian_denom_pos {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T)
    (hθz : 0 < z⁻¹ + θ₀) (u v : EuclideanSpace ℝ (Fin D)) :
    0 < z⁻¹ * Real.exp (‖v - u‖ ^ 2 / (2 * T)) + θ₀ := by
  have hexp := Real.one_le_exp (div_nonneg (sq_nonneg ‖v - u‖) (by positivity : (0 : ℝ) ≤ 2 * T))
  nlinarith [mul_le_mul_of_nonneg_left hexp (inv_pos.mpr hz).le]

/-- Strict positivity of `quantumMaxwellian` whenever $z > 0$, $T > 0$, and $z^{-1} + \theta_0 >
0$. -/
theorem quantumMaxwellian_pos {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T) (hθz : 0 < z⁻¹ + θ₀)
    (u v : EuclideanSpace ℝ (Fin D)) : 0 < quantumMaxwellian z u T θ₀ v :=
  inv_pos.mpr (quantumMaxwellian_denom_pos hz hT hθz u v)

/-- Subcritical Bose–Einstein positivity: for $z > 0$, $T > 0$, and $z \theta_0 \in (-1, 0)$,
$\mathcal{M}_q(v) > 0$ for all $v \in \mathbb{R}^D$. -/
theorem quantumMaxwellian_pos_of_bose_subcritical {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T)
    (hbose : z * θ₀ ∈ Set.Ioo (-1 : ℝ) 0) (u v : EuclideanSpace ℝ (Fin D)) :
    0 < quantumMaxwellian z u T θ₀ v := by
  have h2 : z * (z⁻¹ + θ₀) = 1 + z * θ₀ := by rw [mul_add, mul_inv_cancel₀ hz.ne']
  exact quantumMaxwellian_pos hz hT (by nlinarith [hbose.1]) u v

/-- Critical Bose–Einstein positivity off the drift velocity: when $z > 0$, $T > 0$, and
$z \theta_0 = -1$, $\mathcal{M}_q(v) > 0$ for every $v \ne u$. -/
theorem quantumMaxwellian_pos_of_bose_critical {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T)
    (hcrit : z * θ₀ = -1) (u : EuclideanSpace ℝ (Fin D)) {v : EuclideanSpace ℝ (Fin D)}
    (hvu : v ≠ u) : 0 < quantumMaxwellian z u T θ₀ v := by
  rw [quantumMaxwellian_def, inv_pos]
  have hexp : 1 < Real.exp (‖v - u‖ ^ 2 / (2 * T)) := Real.one_lt_exp_iff.mpr
    (div_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hvu))) (by positivity))
  have hθ : θ₀ = -z⁻¹ := by
    have hmul := congr_arg (z⁻¹ * ·) hcrit
    rwa [← mul_assoc, inv_mul_cancel₀ hz.ne', one_mul, mul_neg, mul_one] at hmul
  rw [hθ]; nlinarith [inv_pos.mpr hz]

/-- Supercritical Bose–Einstein negativity witness: if $D > 0$, $z > 0$, $T > 0$, and
$z \theta_0 < -1$, there exists $v \ne u$ where $\mathcal{M}_q(v) < 0$. -/
theorem exists_quantumMaxwellian_neg_of_bose_supercritical (hD : 0 < D) {z T θ₀ : ℝ}
    (hz : 0 < z) (hT : 0 < T) (hsup : z * θ₀ < -1) (u : EuclideanSpace ℝ (Fin D)) :
    ∃ v : EuclideanSpace ℝ (Fin D), v ≠ u ∧ quantumMaxwellian z u T θ₀ v < 0 := by
  have hlog_pos : 0 < Real.log (-(z * θ₀)) := Real.log_pos (by linarith)
  let r : ℝ := Real.sqrt (T * Real.log (-(z * θ₀)))
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos hT hlog_pos)
  let e₀ : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single ⟨0, hD⟩ 1
  let v : EuclideanSpace ℝ (Fin D) := u + r • e₀
  have hnorm_vu : ‖v - u‖ = r := by
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr_pos.le, he₀, mul_one]
  refine ⟨v, fun heq ↦ by rw [heq, sub_self, norm_zero] at hnorm_vu; linarith, ?_⟩
  rw [quantumMaxwellian_def, inv_lt_zero]
  have harg_lt : ‖v - u‖ ^ 2 / (2 * T) < Real.log (-(z * θ₀)) := by
    rw [hnorm_vu, Real.sq_sqrt (mul_pos hT hlog_pos).le,
      show T * Real.log (-(z * θ₀)) / (2 * T) = (T / T) * (Real.log (-(z * θ₀)) / 2) by ring,
      div_self hT.ne', one_mul]; linarith
  have hexp_lt : Real.exp (‖v - u‖ ^ 2 / (2 * T)) < -(z * θ₀) :=
    (Real.exp_lt_exp.mpr harg_lt).trans_eq (Real.exp_log (by linarith))
  have hmul_lt : z⁻¹ * Real.exp (‖v - u‖ ^ 2 / (2 * T)) < -θ₀ :=
    (mul_lt_mul_of_pos_left hexp_lt (inv_pos.mpr hz)).trans_eq
      (by rw [mul_neg, ← mul_assoc, inv_mul_cancel₀ hz.ne', one_mul])
  linarith

/-- Strict positivity and strict Pauli upper bound $0 < \mathcal{M}_q(v) < 1 / \theta_0$ for any
Fermi–Dirac quantum Maxwellian ($\theta_0 > 0$, $z > 0$, $T > 0$). -/
theorem quantumMaxwellian_pos_and_lt_inv_of_fermi {z T θ₀ : ℝ} (hθ : 0 < θ₀) (hz : 0 < z)
    (hT : 0 < T) (u v : EuclideanSpace ℝ (Fin D)) :
    0 < quantumMaxwellian z u T θ₀ v ∧ quantumMaxwellian z u T θ₀ v < 1 / θ₀ := by
  have hpos_term := mul_pos (inv_pos.mpr hz) (Real.exp_pos (‖v - u‖ ^ 2 / (2 * T)))
  refine ⟨quantumMaxwellian_pos hz hT (by positivity) u v, ?_⟩
  rw [quantumMaxwellian_def, one_div]; exact inv_strictAnti₀ hθ (by linarith)

/-- Every Fermi–Dirac quantum Maxwellian ($\theta_0 > 0$, $z > 0$, $T > 0$) satisfies
`IsPauliBounded θ₀`. -/
theorem isPauliBounded_quantumMaxwellian {z T θ₀ : ℝ} (hθ : 0 < θ₀) (hz : 0 < z) (hT : 0 < T)
    (u : EuclideanSpace ℝ (Fin D)) : IsPauliBounded θ₀ (quantumMaxwellian z u T θ₀) :=
  fun v ↦ ⟨(quantumMaxwellian_pos_and_lt_inv_of_fermi hθ hz hT u v).1.le,
    (quantumMaxwellian_pos_and_lt_inv_of_fermi hθ hz hT u v).2.le⟩

private lemma one_sub_mul_quantumMaxwellian {z : ℝ} (u : EuclideanSpace ℝ (Fin D)) (T θ₀ : ℝ)
    {v : EuclideanSpace ℝ (Fin D)} (hden : z⁻¹ * Real.exp (‖v - u‖ ^ 2 / (2 * T)) + θ₀ ≠ 0) :
    1 - θ₀ * quantumMaxwellian z u T θ₀ v =
      z⁻¹ * Real.exp (‖v - u‖ ^ 2 / (2 * T)) * quantumMaxwellian z u T θ₀ v := by
  rw [quantumMaxwellian_def, ← mul_inv_cancel₀ hden]; ring

/-- Pointwise detailed balance: for $z > 0$, $T > 0$, $z^{-1} + \theta_0 > 0$, and unit
$\lVert \sigma \rVert = 1$, `quantumCollisionBracket` vanishes on `quantumMaxwellian z u T θ₀`. -/
theorem quantumCollisionBracket_quantumMaxwellian_eq_zero {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T)
    (hθz : 0 < z⁻¹ + θ₀) (u v vStar : EuclideanSpace ℝ (Fin D))
    {σ : EuclideanSpace ℝ (Fin D)} (hσ : ‖σ‖ = 1) :
    quantumCollisionBracket θ₀ (quantumMaxwellian z u T θ₀) v vStar σ = 0 := by
  rw [quantumCollisionBracket_def,
    one_sub_mul_quantumMaxwellian u T θ₀ (quantumMaxwellian_denom_pos hz hT hθz u v).ne',
    one_sub_mul_quantumMaxwellian u T θ₀ (quantumMaxwellian_denom_pos hz hT hθz u vStar).ne',
    one_sub_mul_quantumMaxwellian u T θ₀
      (quantumMaxwellian_denom_pos hz hT hθz u (sigmaPostVel v vStar σ)).ne',
    one_sub_mul_quantumMaxwellian u T θ₀
      (quantumMaxwellian_denom_pos hz hT hθz u (sigmaPostVelStar v vStar σ)).ne']
  have hexp : Real.exp (‖v - u‖ ^ 2 / (2 * T)) * Real.exp (‖vStar - u‖ ^ 2 / (2 * T)) =
      Real.exp (‖sigmaPostVel v vStar σ - u‖ ^ 2 / (2 * T)) *
        Real.exp (‖sigmaPostVelStar v vStar σ - u‖ ^ 2 / (2 * T)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← add_div, ← add_div,
      norm_sq_sigmaPostVel_sub_add_norm_sq v vStar u hσ]
  linear_combination quantumMaxwellian z u T θ₀ (sigmaPostVel v vStar σ) *
    quantumMaxwellian z u T θ₀ (sigmaPostVelStar v vStar σ) *
    quantumMaxwellian z u T θ₀ v * quantumMaxwellian z u T θ₀ vStar * z⁻¹ ^ 2 * hexp

/-- Stationary equilibrium property $\mathcal{Q}_{\mathrm{q}}[\mathcal{M}_q](v) = 0$ of the
quantum Boltzmann collision operator for $z > 0$, $T > 0$, and $z^{-1} + \theta_0 > 0$. -/
theorem quantumBoltzmannOp_quantumMaxwellian {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T)
    (hθz : 0 < z⁻¹ + θ₀) (B : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (u v : EuclideanSpace ℝ (Fin D)) :
    quantumBoltzmannOp θ₀ B (quantumMaxwellian z u T θ₀) v = 0 := by
  rw [quantumBoltzmannOp_def]
  have hinner : ∀ vStar : EuclideanSpace ℝ (Fin D),
      (∫ σ, B (v - vStar) σ * quantumCollisionBracket θ₀ (quantumMaxwellian z u T θ₀) v vStar σ
        ∂MeasureTheory.sphereSurfaceMeasure D) = 0 := fun vStar ↦ by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [MeasureTheory.ae_norm_eq_one_sphereSurfaceMeasure (d := D)] with σ hσ
    rw [quantumCollisionBracket_quantumMaxwellian_eq_zero hz hT hθz u v vStar hσ, mul_zero]; rfl
  simp_rw [hinner, integral_zero]

private lemma quantumMaxwellian_exp_bounds {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T)
    (hθz : 0 < z⁻¹ + θ₀) (u v : EuclideanSpace ℝ (Fin D)) :
    (z⁻¹ + max θ₀ 0)⁻¹ * Real.exp (-‖v - u‖ ^ 2 / (2 * T)) ≤ quantumMaxwellian z u T θ₀ v ∧
      quantumMaxwellian z u T θ₀ v ≤
        (min z⁻¹ (z⁻¹ + θ₀))⁻¹ * Real.exp (-‖v - u‖ ^ 2 / (2 * T)) := by
  have hexp_ge := Real.one_le_exp (div_nonneg (sq_nonneg ‖v - u‖) (by positivity : (0 : ℝ) ≤ 2 * T))
  have hinv_eq : ∀ a : ℝ, a⁻¹ * Real.exp (-‖v - u‖ ^ 2 / (2 * T)) =
      (a * Real.exp (‖v - u‖ ^ 2 / (2 * T)))⁻¹ := fun a ↦ by
    rw [mul_inv, ← Real.exp_neg]; congr 2; ring
  rw [hinv_eq, hinv_eq]
  refine ⟨inv_anti₀ (quantumMaxwellian_denom_pos hz hT hθz u v)
    (by nlinarith [le_max_left θ₀ 0, le_max_right θ₀ 0]),
    inv_anti₀ (mul_pos (lt_min (inv_pos.mpr hz) hθz) (Real.exp_pos _)) ?_⟩
  rcases le_or_gt 0 θ₀ with hθ0 | hθ0
  · nlinarith [min_le_left z⁻¹ (z⁻¹ + θ₀), Real.exp_pos (‖v - u‖ ^ 2 / (2 * T))]
  · nlinarith [min_le_right z⁻¹ (z⁻¹ + θ₀)]

private lemma integrable_exp_neg_mul_norm_sub_sq {b : ℝ} (hb : 0 < b)
    (u : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦ Real.exp (-b * ‖v - u‖ ^ 2)) volume := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin D)) (b := (b : ℂ)) (by simpa using hb) 0 0
  have h0 : Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦ Real.exp (-b * ‖v‖ ^ 2)) volume :=
    hc.norm.congr (Filter.Eventually.of_forall fun v ↦ by
      dsimp only; rw [zero_mul, add_zero, Complex.norm_exp]; congr 1
      simp only [sq, Complex.mul_re, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_mul, neg_zero, sub_zero])
  exact h0.comp_sub_right u

private lemma pow_mul_exp_neg_le {b : ℝ} (hb : 0 < b) (m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    x ^ m * Real.exp (-b * x ^ 2) ≤
      Real.exp (-b * x ^ 2) + (2 * (m + 1 : ℝ) / b) ^ (m + 1) * Real.exp (-(b / 2) * x ^ 2) := by
  have hexp_pos : 0 < Real.exp (-b * x ^ 2) := Real.exp_pos _
  have hterm2_nn : 0 ≤ (2 * (m + 1 : ℝ) / b) ^ (m + 1) * Real.exp (-(b / 2) * x ^ 2) := by
    positivity
  rcases le_or_gt x 1 with hx1 | hx1
  · nlinarith [pow_le_one₀ (n := m) hx hx1]
  · have hstep2 : x ^ 2 ≤ (2 * (m + 1 : ℝ) / b) *
        Real.exp ((b / (2 * (m + 1 : ℝ))) * x ^ 2) := by
      have h1 := (le_add_of_nonneg_right zero_le_one).trans
        (Real.add_one_le_exp ((b / (2 * (m + 1 : ℝ))) * x ^ 2))
      calc x ^ 2 = (2 * (m + 1 : ℝ) / b) * ((b / (2 * (m + 1 : ℝ))) * x ^ 2) := by
            field_simp [hb.ne']
        _ ≤ (2 * (m + 1 : ℝ) / b) * Real.exp ((b / (2 * (m + 1 : ℝ))) * x ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
    have hpow_le : x ^ m ≤ (2 * (m + 1 : ℝ) / b) ^ (m + 1) * Real.exp ((b / 2) * x ^ 2) := by
      calc x ^ m ≤ (x ^ 2) ^ (m + 1) := by rw [← pow_mul]; exact pow_le_pow_right₀ hx1.le (by omega)
        _ ≤ ((2 * (m + 1 : ℝ) / b) *
              Real.exp ((b / (2 * (m + 1 : ℝ))) * x ^ 2)) ^ (m + 1) :=
            pow_le_pow_left₀ (sq_nonneg x) hstep2 (m + 1)
        _ = (2 * (m + 1 : ℝ) / b) ^ (m + 1) * Real.exp ((b / 2) * x ^ 2) := by
            rw [mul_pow, ← Real.exp_nat_mul]; congr 2; push_cast; field_simp
    have hprod : x ^ m * Real.exp (-b * x ^ 2) ≤
        (2 * (m + 1 : ℝ) / b) ^ (m + 1) * Real.exp (-(b / 2) * x ^ 2) :=
      (mul_le_mul_of_nonneg_right hpow_le hexp_pos.le).trans_eq
        (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
    linarith

/-- Continuity of `quantumMaxwellian z u T θ₀` for $z > 0$, $T > 0$, and $z^{-1} + \theta_0 >
0$. -/
theorem continuous_quantumMaxwellian {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T)
    (hθz : 0 < z⁻¹ + θ₀) (u : EuclideanSpace ℝ (Fin D)) :
    Continuous (quantumMaxwellian z u T θ₀) :=
  (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin D) ↦
    z⁻¹ * Real.exp (‖v - u‖ ^ 2 / (2 * T)) + θ₀).inv₀
    fun v ↦ (quantumMaxwellian_denom_pos hz hT hθz u v).ne'

/-- Polynomial-moment integrability of `quantumMaxwellian`: for every $m \in \mathbb{N}$,
$z > 0$, $T > 0$, and $z^{-1} + \theta_0 > 0$, $v \mapsto \lVert v - u \rVert^m \mathcal{M}_q(v)$
is Bochner integrable on $\mathbb{R}^D$. -/
theorem integrable_norm_sub_pow_mul_quantumMaxwellian {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T)
    (hθz : 0 < z⁻¹ + θ₀) (u : EuclideanSpace ℝ (Fin D)) (m : ℕ) :
    Integrable (fun v ↦ ‖v - u‖ ^ m * quantumMaxwellian z u T θ₀ v) volume := by
  let b : ℝ := (2 * T)⁻¹
  have hb : 0 < b := inv_pos.mpr (by positivity)
  let K : ℝ := (min z⁻¹ (z⁻¹ + θ₀))⁻¹
  have hK_pos : 0 < K := inv_pos.mpr (lt_min (inv_pos.mpr hz) hθz)
  have hdom : Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦ K * (Real.exp (-b * ‖v - u‖ ^ 2) +
      (2 * (m + 1 : ℝ) / b) ^ (m + 1) * Real.exp (-(b / 2) * ‖v - u‖ ^ 2))) volume :=
    ((integrable_exp_neg_mul_norm_sub_sq hb u).add
      ((integrable_exp_neg_mul_norm_sub_sq (half_pos hb) u).const_mul _)).const_mul K
  refine hdom.mono' ((((continuous_id.sub continuous_const).norm.pow m).mul
    (continuous_quantumMaxwellian hz hT hθz u)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [Real.norm_of_nonneg
    (mul_nonneg (pow_nonneg (norm_nonneg _) m) (quantumMaxwellian_pos hz hT hθz u v).le)]
  calc ‖v - u‖ ^ m * quantumMaxwellian z u T θ₀ v
      ≤ ‖v - u‖ ^ m * (K * Real.exp (-‖v - u‖ ^ 2 / (2 * T))) :=
        mul_le_mul_of_nonneg_left (quantumMaxwellian_exp_bounds hz hT hθz u v).2
          (pow_nonneg (norm_nonneg _) m)
    _ = K * (‖v - u‖ ^ m * Real.exp (-b * ‖v - u‖ ^ 2)) := by
        dsimp only [b]; rw [neg_div, div_eq_inv_mul, neg_mul]; ring
    _ ≤ K * (Real.exp (-b * ‖v - u‖ ^ 2) +
          (2 * (m + 1 : ℝ) / b) ^ (m + 1) * Real.exp (-(b / 2) * ‖v - u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le hb m ‖v - u‖ (norm_nonneg _)) hK_pos.le

/-- Bochner integrability of `quantumMaxwellian z u T θ₀` on $\mathbb{R}^D$ whenever $z > 0$,
$T > 0$, and $z^{-1} + \theta_0 > 0$. -/
theorem integrable_quantumMaxwellian {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T)
    (hθz : 0 < z⁻¹ + θ₀) (u : EuclideanSpace ℝ (Fin D)) :
    Integrable (quantumMaxwellian z u T θ₀) volume := by
  simpa using integrable_norm_sub_pow_mul_quantumMaxwellian hz hT hθz u 0

private lemma integrable_smul_quantumMaxwellian {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T)
    (hθz : 0 < z⁻¹ + θ₀) (u : EuclideanSpace ℝ (Fin D)) :
    Integrable (fun v ↦ quantumMaxwellian z u T θ₀ v • v) volume := by
  have hdom : Integrable (fun v ↦ ‖v - u‖ ^ 1 * quantumMaxwellian z u T θ₀ v +
      ‖u‖ * quantumMaxwellian z u T θ₀ v) volume :=
    (integrable_norm_sub_pow_mul_quantumMaxwellian hz hT hθz u 1).add
      ((integrable_quantumMaxwellian hz hT hθz u).const_mul ‖u‖)
  refine hdom.mono'
    (((continuous_quantumMaxwellian hz hT hθz u).smul continuous_id).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun v ↦ ?_)
  have hMq := (quantumMaxwellian_pos hz hT hθz u v).le
  rw [norm_smul, Real.norm_of_nonneg hMq]
  nlinarith [norm_le_norm_sub_add v u, pow_one ‖v - u‖]

/-- Strict positivity $\rho(\mathcal{M}_q) > 0$ of the macroscopic density of
`quantumMaxwellian z u T θ₀` for $z > 0$, $T > 0$, and $z^{-1} + \theta_0 > 0$. -/
theorem macroDensity_quantumMaxwellian_pos {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T)
    (hθz : 0 < z⁻¹ + θ₀) (u : EuclideanSpace ℝ (Fin D)) :
    0 < macroDensity (quantumMaxwellian z u T θ₀) := by
  let b : ℝ := (2 * T)⁻¹
  have hb : 0 < b := inv_pos.mpr (by positivity)
  have heq : (fun v : EuclideanSpace ℝ (Fin D) ↦
        (z⁻¹ + max θ₀ 0)⁻¹ * Real.exp (-‖v - u‖ ^ 2 / (2 * T))) =
      fun v ↦ (z⁻¹ + max θ₀ 0)⁻¹ * Real.exp (-b * ‖v - u‖ ^ 2) := by
    ext v; dsimp only [b]; rw [neg_div, div_eq_inv_mul, neg_mul]
  have hlow_int : Integrable (fun v : EuclideanSpace ℝ (Fin D) ↦
      (z⁻¹ + max θ₀ 0)⁻¹ * Real.exp (-‖v - u‖ ^ 2 / (2 * T))) volume := by
    rw [heq]; exact (integrable_exp_neg_mul_norm_sub_sq hb u).const_mul _
  have hle : (z⁻¹ + max θ₀ 0)⁻¹ * (Real.pi / b) ^ ((D : ℝ) / 2) ≤
      macroDensity (quantumMaxwellian z u T θ₀) := by
    calc (z⁻¹ + max θ₀ 0)⁻¹ * (Real.pi / b) ^ ((D : ℝ) / 2)
        = ∫ v : EuclideanSpace ℝ (Fin D),
            (z⁻¹ + max θ₀ 0)⁻¹ * Real.exp (-‖v - u‖ ^ 2 / (2 * T)) := by
          rw [heq, integral_const_mul, integral_sub_right_eq_self
            (fun v : EuclideanSpace ℝ (Fin D) ↦ Real.exp (-b * ‖v‖ ^ 2)) u,
            GaussianFourier.integral_rexp_neg_mul_sq_norm hb, finrank_euclideanSpace_fin]
      _ ≤ macroDensity (quantumMaxwellian z u T θ₀) :=
          integral_mono hlow_int (integrable_quantumMaxwellian hz hT hθz u)
            fun v ↦ (quantumMaxwellian_exp_bounds hz hT hθz u v).1
  exact lt_of_lt_of_le
    (mul_pos (inv_pos.mpr (add_pos_of_pos_of_nonneg (inv_pos.mpr hz) (le_max_right θ₀ 0)))
      (Real.rpow_pos_of_pos (div_pos Real.pi_pos hb) _)) hle

private lemma quantumMaxwellian_two_smul_sub (z : ℝ) (u : EuclideanSpace ℝ (Fin D)) (T θ₀ : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    quantumMaxwellian z u T θ₀ ((2 : ℝ) • u - v) = quantumMaxwellian z u T θ₀ v := by
  have hsub : (2 : ℝ) • u - v - u = -(v - u) := by ext i; simp; ring
  rw [quantumMaxwellian_def, quantumMaxwellian_def, hsub, norm_neg]

private lemma integral_odd_around_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : EuclideanSpace ℝ (Fin D)) (G : EuclideanSpace ℝ (Fin D) → E)
    (hodd : ∀ v, G ((2 : ℝ) • u - v) = -G v) : (∫ v, G v) = 0 := by
  have hrefl : (∫ v, G v) = -(∫ v, G v) := by
    calc (∫ v, G v) = ∫ v, G ((2 : ℝ) • u - v) :=
          (integral_sub_left_eq_self G volume ((2 : ℝ) • u)).symm
      _ = ∫ v, -G v := by simp_rw [hodd]
      _ = -(∫ v, G v) := integral_neg G
  calc (∫ v, G v) = (1 / 2 : ℝ) • ((∫ v, G v) + ∫ v, G v) := by
        rw [← two_smul ℝ, smul_smul]; norm_num
    _ = (1 / 2 : ℝ) • ((∫ v, G v) + -(∫ v, G v)) := by nth_rw 2 [hrefl]
    _ = 0 := by rw [add_neg_cancel, smul_zero]

private lemma integral_smul_quantumMaxwellian_of_integrable {z T θ₀ : ℝ}
    {u : EuclideanSpace ℝ (Fin D)} (hM : Integrable (quantumMaxwellian z u T θ₀))
    (hMv : Integrable (fun v ↦ quantumMaxwellian z u T θ₀ v • v)) :
    (∫ v, quantumMaxwellian z u T θ₀ v • v) = macroDensity (quantumMaxwellian z u T θ₀) • u := by
  have hodd0 : (∫ v, quantumMaxwellian z u T θ₀ v • (v - u)) = 0 := by
    refine integral_odd_around_eq_zero u _ fun v ↦ ?_
    have hsub : (2 : ℝ) • u - v - u = -(v - u) := by ext i; simp; ring
    rw [quantumMaxwellian_two_smul_sub, hsub, smul_neg]
  have hsub_int : Integrable (fun v ↦ quantumMaxwellian z u T θ₀ v • (v - u)) := by
    have heq : (fun v ↦ quantumMaxwellian z u T θ₀ v • (v - u)) =
        fun v ↦ quantumMaxwellian z u T θ₀ v • v - quantumMaxwellian z u T θ₀ v • u := by
      ext v i; simp [smul_sub]
    rw [heq]; exact hMv.sub (hM.smul_const u)
  have hdecomp : (fun v ↦ quantumMaxwellian z u T θ₀ v • v) =
      fun v ↦ quantumMaxwellian z u T θ₀ v • (v - u) + quantumMaxwellian z u T θ₀ v • u := by
    ext v i; simp [smul_sub]
  rw [hdecomp, integral_add hsub_int (hM.smul_const u), hodd0, zero_add, integral_smul_const,
    macroDensity_def]

/-- Macroscopic velocity recovery $\mathrm{macroVelocity}(\mathcal{M}_q) = u$ whenever
$\mathcal{M}_q$ and $v \mathcal{M}_q(v)$ are integrable with non-zero density. -/
theorem macroVelocity_quantumMaxwellian_of_integrable {z T θ₀ : ℝ} {u : EuclideanSpace ℝ (Fin D)}
    (hM : Integrable (quantumMaxwellian z u T θ₀))
    (hMv : Integrable (fun v ↦ quantumMaxwellian z u T θ₀ v • v))
    (hρ : macroDensity (quantumMaxwellian z u T θ₀) ≠ 0) :
    macroVelocity (quantumMaxwellian z u T θ₀) = u := by
  rw [macroVelocity_def, integral_smul_quantumMaxwellian_of_integrable hM hMv, smul_smul,
    inv_mul_cancel₀ hρ, one_smul]

/-- Macroscopic velocity recovery $\mathrm{macroVelocity}(\mathcal{M}_q) = u$ for every quantum
Maxwellian with $z > 0$, $T > 0$, and $z^{-1} + \theta_0 > 0$. -/
theorem macroVelocity_quantumMaxwellian {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T)
    (hθz : 0 < z⁻¹ + θ₀) (u : EuclideanSpace ℝ (Fin D)) :
    macroVelocity (quantumMaxwellian z u T θ₀) = u :=
  macroVelocity_quantumMaxwellian_of_integrable (integrable_quantumMaxwellian hz hT hθz u)
    (integrable_smul_quantumMaxwellian hz hT hθz u)
    (macroDensity_quantumMaxwellian_pos hz hT hθz u).ne'

/-- Vanishing heat flux $q(\mathcal{M}_q) = 0$ of the quantum Maxwellian equilibrium for $z > 0$,
$T > 0$, and $z^{-1} + \theta_0 > 0$. -/
theorem macroHeatFlux_quantumMaxwellian {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T)
    (hθz : 0 < z⁻¹ + θ₀) (u : EuclideanSpace ℝ (Fin D)) :
    macroHeatFlux (quantumMaxwellian z u T θ₀) = 0 := by
  rw [macroHeatFlux_def, macroVelocity_quantumMaxwellian hz hT hθz u]
  have hint0 : (∫ v, (‖v - u‖ ^ 2 * quantumMaxwellian z u T θ₀ v) • (v - u)) = 0 := by
    refine integral_odd_around_eq_zero u _ fun v ↦ ?_
    have hsub : (2 : ℝ) • u - v - u = -(v - u) := by ext i; simp; ring
    rw [quantumMaxwellian_two_smul_sub, hsub, norm_neg, smul_neg]
  rw [hint0, smul_zero]

private lemma integral_radial_coord_mul_eq_zero_of_ne (g : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin D))
    {k l : Fin D} (hkl : k ≠ l) :
    (∫ v : EuclideanSpace ℝ (Fin D), (v k - u k) * (v l - u l) * g ‖v - u‖) = 0 := by
  simp_rw [← PiLp.sub_apply]
  rw [integral_sub_right_eq_self (fun w : EuclideanSpace ℝ (Fin D) ↦ w k * w l * g ‖w‖) u]
  let e : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) :=
    LinearIsometryEquiv.piLpCongrRight 2 fun i : Fin D ↦
      if i = k then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ
  let F : EuclideanSpace ℝ (Fin D) → ℝ := fun w ↦ w k * w l * g ‖w‖
  have hpres := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding F
  have hneg : ∀ w, F (e w) = -F w := fun w ↦ by
    have hk : (e w) k = -w k := by simp [e, LinearIsometryEquiv.piLpCongrRight_apply]
    have hl : (e w) l = w l := by simp [e, LinearIsometryEquiv.piLpCongrRight_apply, hkl.symm]
    dsimp only [F]; rw [e.norm_map w, hk, hl]; ring
  have heq : (∫ w, F w) = -(∫ w, F w) := by
    calc (∫ w, F w) = ∫ w, F (e w) := hpres.symm
      _ = ∫ w, -F w := by simp_rw [hneg]
      _ = -(∫ w, F w) := integral_neg F
  linarith

private lemma integral_radial_coord_sq_eq (g : ℝ → ℝ) (u : EuclideanSpace ℝ (Fin D))
    (k j : Fin D) : (∫ v : EuclideanSpace ℝ (Fin D), (v k - u k) ^ 2 * g ‖v - u‖) =
      ∫ v : EuclideanSpace ℝ (Fin D), (v j - u j) ^ 2 * g ‖v - u‖ := by
  simp_rw [← PiLp.sub_apply]
  rw [integral_sub_right_eq_self (fun w : EuclideanSpace ℝ (Fin D) ↦ (w k) ^ 2 * g ‖w‖) u,
    integral_sub_right_eq_self (fun w : EuclideanSpace ℝ (Fin D) ↦ (w j) ^ 2 * g ‖w‖) u]
  let e : EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap k j)
  let F : EuclideanSpace ℝ (Fin D) → ℝ := fun w ↦ (w k) ^ 2 * g ‖w‖
  rw [← e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding F]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
  have hcoord : (e w) k = w j := by
    simp [e, LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft']
  dsimp only [F]; rw [e.norm_map w, hcoord]

/-- Isotropic diagonal entry formula for the equilibrium pressure tensor of `quantumMaxwellian`
in dimension $D > 0$. -/
theorem macroPressureTensor_quantumMaxwellian (hD : 0 < D) {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T)
    (hθz : 0 < z⁻¹ + θ₀) (u : EuclideanSpace ℝ (Fin D)) (k l : Fin D) :
    macroPressureTensor (quantumMaxwellian z u T θ₀) k l =
      (if k = l then (1 / (D : ℝ)) else 0) * ∫ v, ‖v - u‖ ^ 2 * quantumMaxwellian z u T θ₀ v := by
  have hu := macroVelocity_quantumMaxwellian hz hT hθz u
  rw [macroPressureTensor_apply, hu]
  let g : ℝ → ℝ := fun r ↦ (z⁻¹ * Real.exp (r ^ 2 / (2 * T)) + θ₀)⁻¹
  have hg_eq : ∀ v : EuclideanSpace ℝ (Fin D), quantumMaxwellian z u T θ₀ v = g ‖v - u‖ :=
    fun _ ↦ rfl
  by_cases hkl : k = l
  · subst hkl; simp only [↓reduceIte]
    have hf2_u : Integrable (fun v ↦
        ‖v - macroVelocity (quantumMaxwellian z u T θ₀)‖ ^ 2 * quantumMaxwellian z u T θ₀ v) := by
      rw [hu]; exact integrable_norm_sub_pow_mul_quantumMaxwellian hz hT hθz u 2
    have htr := trace_macroPressureTensor hf2_u; rw [hu] at htr
    have hall : ∀ j : Fin D, macroPressureTensor (quantumMaxwellian z u T θ₀) j j =
        ∫ v, (v k - u k) * (v k - u k) * quantumMaxwellian z u T θ₀ v := fun j ↦ by
      rw [macroPressureTensor_apply, hu]
      simpa only [sq, hg_eq] using integral_radial_coord_sq_eq g u j k
    have hsum : (D : ℝ) * (∫ v, (v k - u k) * (v k - u k) * quantumMaxwellian z u T θ₀ v) =
        ∫ v, ‖v - u‖ ^ 2 * quantumMaxwellian z u T θ₀ v := by
      rw [← htr, Matrix.trace]
      simp_rw [Matrix.diag_apply, hall, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    rw [← hsum]; field_simp [Nat.cast_ne_zero.mpr hD.ne']
  · simp only [hkl, ↓reduceIte, zero_mul]
    simpa only [hg_eq] using integral_radial_coord_mul_eq_zero_of_ne g u hkl

/-- In three velocity dimensions ($D = 3$), the deviatoric stress tensor $\mathbb{P}$ of
`quantumMaxwellian z u T θ₀` vanishes identically for $z > 0$, $T > 0$, and
$z^{-1} + \theta_0 > 0$. -/
theorem macroStressTensor_quantumMaxwellian_three {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T)
    (hθz : 0 < z⁻¹ + θ₀) (u : EuclideanSpace ℝ (Fin 3)) :
    macroStressTensor (quantumMaxwellian z u T θ₀) = 0 := by
  have hu := macroVelocity_quantumMaxwellian hz hT hθz u
  have hf2 := integrable_norm_sub_pow_mul_quantumMaxwellian hz hT hθz u 2
  ext k l; rw [Matrix.zero_apply, macroStressTensor_apply, hu]
  have hsplit : (fun v : EuclideanSpace ℝ (Fin 3) ↦
        ((v k - u k) * (v l - u l) - (1 / 3 : ℝ) * ‖v - u‖ ^ 2 * (if k = l then 1 else 0)) *
          quantumMaxwellian z u T θ₀ v) =
      fun v ↦ (v k - u k) * (v l - u l) * quantumMaxwellian z u T θ₀ v -
        ((1 / 3 : ℝ) * (if k = l then 1 else 0)) *
          (‖v - u‖ ^ 2 * quantumMaxwellian z u T θ₀ v) := by ext v; ring
  rw [hsplit, integral_sub (integrable_coord_sub_mul_of_norm_sq hf2 k l) (hf2.const_mul _),
    integral_const_mul]
  have hP := macroPressureTensor_quantumMaxwellian (by norm_num : 0 < 3) hz hT hθz u k l
  rw [macroPressureTensor_apply, hu] at hP; rw [hP]
  by_cases hkl : k = l <;> simp [hkl]

end QuantumMaxwellian

/-! ### Section 5: Quantum BGK Operator, Conservation Laws, and $H$-Theorem -/

section QuantumBGKAndHTheorem

variable {D : ℕ}

/-- Quantum BGK relaxation collision operator $\mathcal{Q}_{\mathrm{qBGK}}[f](v) =
\mathcal{M}_q(v) - f(v)$. -/
def quantumBGKOp (M_q f : EuclideanSpace ℝ (Fin D) → ℝ) (v : EuclideanSpace ℝ (Fin D)) : ℝ :=
  M_q v - f v
/-- Unfolding identity for `quantumBGKOp`. -/
theorem quantumBGKOp_def (M_q f : EuclideanSpace ℝ (Fin D) → ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    quantumBGKOp M_q f v = M_q v - f v := rfl
@[simp, grind =]
lemma quantumBGKOp_apply (M_q f : EuclideanSpace ℝ (Fin D) → ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    quantumBGKOp M_q f v = M_q v - f v := rfl

/-- Moment-matching relation between a local equilibrium $\mathcal{M}_q$ and a distribution $f$:
equal mass, momentum, and centered kinetic energy around $\mathrm{macroVelocity}(f)$. -/
def MatchesMacroMoments (M_q f : EuclideanSpace ℝ (Fin D) → ℝ) : Prop :=
  (∫ v, M_q v) = ∫ v, f v ∧ (∫ v, M_q v • v) = ∫ v, f v • v ∧
    (∫ v, ‖v - macroVelocity f‖ ^ 2 * M_q v) = ∫ v, ‖v - macroVelocity f‖ ^ 2 * f v
/-- Unfolding equivalence for `MatchesMacroMoments`. -/
theorem matchesMacroMoments_def (M_q f : EuclideanSpace ℝ (Fin D) → ℝ) :
    MatchesMacroMoments M_q f ↔ (∫ v, M_q v) = ∫ v, f v ∧ (∫ v, M_q v • v) = ∫ v, f v • v ∧
      (∫ v, ‖v - macroVelocity f‖ ^ 2 * M_q v) = ∫ v, ‖v - macroVelocity f‖ ^ 2 * f v := Iff.rfl
@[simp, grind =]
lemma matchesMacroMoments_iff {M_q f : EuclideanSpace ℝ (Fin D) → ℝ} :
    MatchesMacroMoments M_q f ↔ (∫ v, M_q v) = ∫ v, f v ∧ (∫ v, M_q v • v) = ∫ v, f v • v ∧
      (∫ v, ‖v - macroVelocity f‖ ^ 2 * M_q v) = ∫ v, ‖v - macroVelocity f‖ ^ 2 * f v := Iff.rfl

/-- For $\mathcal{M}_q = \mathrm{quantumMaxwellian}\, z\, (\mathrm{macroVelocity}\, f)\, T\,
\theta_0$ with $z > 0$, $T > 0$, $z^{-1} + \theta_0 > 0$, and $\rho(f) \ne 0$,
`MatchesMacroMoments M_q f` is equivalent to the two scalar equations for mass and centered
kinetic energy, as momentum matching follows automatically by odd reflection symmetry. -/
theorem matchesMacroMoments_quantumMaxwellian_iff {z T θ₀ : ℝ} (hz : 0 < z) (hT : 0 < T)
    (hθz : 0 < z⁻¹ + θ₀) {f : EuclideanSpace ℝ (Fin D) → ℝ} (hρ : macroDensity f ≠ 0) :
    MatchesMacroMoments (quantumMaxwellian z (macroVelocity f) T θ₀) f ↔
      (∫ v, quantumMaxwellian z (macroVelocity f) T θ₀ v) = ∫ v, f v ∧
        (∫ v, ‖v - macroVelocity f‖ ^ 2 * quantumMaxwellian z (macroVelocity f) T θ₀ v) =
          ∫ v, ‖v - macroVelocity f‖ ^ 2 * f v := by
  rw [matchesMacroMoments_iff]
  refine ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, ?_, h3⟩⟩
  rw [integral_smul_quantumMaxwellian_of_integrable
    (integrable_quantumMaxwellian hz hT hθz (macroVelocity f))
    (integrable_smul_quantumMaxwellian hz hT hθz (macroVelocity f)),
    macroDensity_def, h1, ← macroDensity_def, macroDensity_smul_macroVelocity hρ]

/-- Conservation of total mass $\int_{\mathbb{R}^D} \mathcal{Q}_{\mathrm{qBGK}}[f](v) \,
\mathrm{d}v = 0$ under `MatchesMacroMoments M_q f`. -/
theorem integral_quantumBGKOp_eq_zero {M_q f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hmom : MatchesMacroMoments M_q f) (hMi : Integrable M_q) (hfi : Integrable f) :
    (∫ v, quantumBGKOp M_q f v) = 0 := by
  simp_rw [quantumBGKOp_apply]; rw [integral_sub hMi hfi, hmom.1, sub_self]

/-- Conservation of total momentum $\int_{\mathbb{R}^D} v \mathcal{Q}_{\mathrm{qBGK}}[f](v) \,
\mathrm{d}v = 0$ under `MatchesMacroMoments M_q f`. -/
theorem integral_quantumBGKOp_smul_eq_zero {M_q f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hmom : MatchesMacroMoments M_q f) (hMvi : Integrable (fun v ↦ M_q v • v))
    (hfvi : Integrable (fun v ↦ f v • v)) : (∫ v, quantumBGKOp M_q f v • v) = 0 := by
  have heq : (fun v ↦ quantumBGKOp M_q f v • v) = fun v ↦ M_q v • v - f v • v := by
    ext v i; simp [sub_smul]
  rw [heq, integral_sub hMvi hfvi, hmom.2.1, sub_self]

private lemma integrable_centered_sq_of_moments {g : EuclideanSpace ℝ (Fin D) → ℝ}
    (u : EuclideanSpace ℝ (Fin D)) (hgi : Integrable g) (hgvi : Integrable (fun v ↦ g v • v))
    (hg2i : Integrable (fun v ↦ g v * ‖v‖ ^ 2)) :
    Integrable (fun v ↦ ‖v - u‖ ^ 2 * g v) ∧ (∫ v, g v * ‖v‖ ^ 2) =
      (∫ v, ‖v - u‖ ^ 2 * g v) + 2 * inner ℝ u (∫ v, g v • v) - ‖u‖ ^ 2 * ∫ v, g v := by
  have h1_int : Integrable (fun v ↦ g v * inner ℝ u v) :=
    ((innerSL ℝ u).integrable_comp hgvi).congr
      (Filter.Eventually.of_forall fun v ↦ by simp [innerSL_apply_apply])
  have hinner_int : Integrable (fun v ↦ 2 * (g v * inner ℝ u v)) := h1_int.const_mul 2
  have hsub_eq : (fun v ↦ ‖v - u‖ ^ 2 * g v) =
      fun v ↦ (g v * ‖v‖ ^ 2 - 2 * (g v * inner ℝ u v)) + ‖u‖ ^ 2 * g v := by
    ext v; rw [norm_sub_sq_real, real_inner_comm]; ring
  have hcent_int : Integrable (fun v ↦ ‖v - u‖ ^ 2 * g v) := by
    rw [hsub_eq]; exact (hg2i.sub hinner_int).add (hgi.const_mul (‖u‖ ^ 2))
  refine ⟨hcent_int, ?_⟩
  have hsum_int : Integrable (fun v ↦ ‖v - u‖ ^ 2 * g v + 2 * (g v * inner ℝ u v)) :=
    hcent_int.add hinner_int
  have hnorm_eq : (fun v ↦ g v * ‖v‖ ^ 2) =
      fun v ↦ (‖v - u‖ ^ 2 * g v + 2 * (g v * inner ℝ u v)) - ‖u‖ ^ 2 * g v := by
    ext v; rw [norm_sub_sq_real, real_inner_comm]; ring
  have hinner_val : (∫ v, g v * inner ℝ u v) = inner ℝ u (∫ v, g v • v) := by
    simpa [innerSL_apply_apply] using (innerSL ℝ u).integral_comp_comm hgvi
  rw [hnorm_eq, integral_sub hsum_int (hgi.const_mul (‖u‖ ^ 2)),
    integral_add hcent_int hinner_int, integral_const_mul, integral_const_mul, hinner_val]

/-- Conservation of total kinetic energy
$\int_{\mathbb{R}^D} \mathcal{Q}_{\mathrm{qBGK}}[f](v) \lVert v \rVert^2 \, \mathrm{d}v = 0$
under `MatchesMacroMoments M_q f`. -/
theorem integral_quantumBGKOp_mul_norm_sq_eq_zero {M_q f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hmom : MatchesMacroMoments M_q f) (hMi : Integrable M_q) (hfi : Integrable f)
    (hMvi : Integrable (fun v ↦ M_q v • v)) (hfvi : Integrable (fun v ↦ f v • v))
    (hM2i : Integrable (fun v ↦ M_q v * ‖v‖ ^ 2)) (hf2i : Integrable (fun v ↦ f v * ‖v‖ ^ 2)) :
    (∫ v, quantumBGKOp M_q f v * ‖v‖ ^ 2) = 0 := by
  have heq : (fun v ↦ quantumBGKOp M_q f v * ‖v‖ ^ 2) =
      fun v ↦ M_q v * ‖v‖ ^ 2 - f v * ‖v‖ ^ 2 := by ext v; simp [sub_mul]
  rw [heq, integral_sub hM2i hf2i,
    (integrable_centered_sq_of_moments (macroVelocity f) hMi hMvi hM2i).2,
    (integrable_centered_sq_of_moments (macroVelocity f) hfi hfvi hf2i).2,
    hmom.1, hmom.2.1, hmom.2.2, sub_self]

/-- Quantum Boltzmann / BGK entropy test function
$\varphi(v) = \ln\big(\frac{f(v)}{1 - \theta_0 f(v)}\big)$. -/
noncomputable def quantumEntropyVarphi (θ₀ : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (v : EuclideanSpace ℝ (Fin D)) : ℝ := Real.log (f v / (1 - θ₀ * f v))
/-- Unfolding identity for `quantumEntropyVarphi`. -/
theorem quantumEntropyVarphi_def (θ₀ : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    quantumEntropyVarphi θ₀ f v = Real.log (f v / (1 - θ₀ * f v)) := rfl
@[simp, grind =]
lemma quantumEntropyVarphi_apply (θ₀ : ℝ) (f : EuclideanSpace ℝ (Fin D) → ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    quantumEntropyVarphi θ₀ f v = Real.log (f v / (1 - θ₀ * f v)) := rfl

/-- Collisional-invariant evaluation of `quantumEntropyVarphi` on `quantumMaxwellian`:
whenever $z > 0$ and $z^{-1} \exp(\lVert v - u \rVert^2 / (2 T)) + \theta_0 > 0$,
$\varphi_{\mathcal{M}_q}(v) = \ln z - \lVert v - u \rVert^2 / (2 T)$. -/
theorem quantumEntropyVarphi_quantumMaxwellian {z : ℝ} (hz : 0 < z)
    (u : EuclideanSpace ℝ (Fin D)) (T θ₀ : ℝ) {v : EuclideanSpace ℝ (Fin D)}
    (hden : 0 < z⁻¹ * Real.exp (‖v - u‖ ^ 2 / (2 * T)) + θ₀) :
    quantumEntropyVarphi θ₀ (quantumMaxwellian z u T θ₀) v =
      Real.log z - ‖v - u‖ ^ 2 / (2 * T) := by
  have hMq_pos : 0 < quantumMaxwellian z u T θ₀ v := inv_pos.mpr hden
  rw [quantumEntropyVarphi_def, one_sub_mul_quantumMaxwellian u T θ₀ hden.ne']
  have hquot : quantumMaxwellian z u T θ₀ v /
        (z⁻¹ * Real.exp (‖v - u‖ ^ 2 / (2 * T)) * quantumMaxwellian z u T θ₀ v) =
      z * Real.exp (-(‖v - u‖ ^ 2 / (2 * T))) := by
    rw [div_mul_eq_div_div_swap, div_self hMq_pos.ne', one_div, mul_inv, inv_inv, ← Real.exp_neg]
  rw [hquot, Real.log_mul hz.ne' (Real.exp_ne_zero _), Real.log_exp]; ring

private lemma sub_mul_sub_log_nonpos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a - b) * (Real.log b - Real.log a) ≤ 0 ∧
      ((a - b) * (Real.log b - Real.log a) = 0 ↔ b = a) := by
  refine ⟨?_, ⟨fun h0 ↦ ?_, fun h ↦ by rw [h]; simp⟩⟩
  · rcases lt_trichotomy a b with hlt | rfl | hgt
    · nlinarith [Real.log_lt_log ha hlt]
    · simp
    · nlinarith [Real.log_lt_log hb hgt]
  · rcases lt_trichotomy a b with hlt | rfl | hgt
    · exfalso; nlinarith [Real.log_lt_log ha hlt]
    · rfl
    · exfalso; nlinarith [Real.log_lt_log hb hgt]

private lemma sub_mul_log_quantumRatio_nonpos {θ₀ a b : ℝ} (ha : 0 < a) (haθ : 0 < 1 - θ₀ * a)
    (hb : 0 < b) (hbθ : 0 < 1 - θ₀ * b) :
    (a - b) * (Real.log (b / (1 - θ₀ * b)) - Real.log (a / (1 - θ₀ * a))) ≤ 0 ∧
      ((a - b) * (Real.log (b / (1 - θ₀ * b)) - Real.log (a / (1 - θ₀ * a))) = 0 ↔ b = a) := by
  let qa := a / (1 - θ₀ * a); let qb := b / (1 - θ₀ * b)
  have hden_pos : 0 < (1 - θ₀ * a) * (1 - θ₀ * b) := mul_pos haθ hbθ
  have hrel : qa - qb = (a - b) / ((1 - θ₀ * a) * (1 - θ₀ * b)) := by
    dsimp only [qa, qb]; rw [div_sub_div a b haθ.ne' hbθ.ne']; congr 1; ring
  obtain ⟨hle, heq⟩ := sub_mul_sub_log_nonpos (div_pos ha haθ) (div_pos hb hbθ)
  have hprod : (qa - qb) * (Real.log qb - Real.log qa) =
      ((a - b) * (Real.log qb - Real.log qa)) / ((1 - θ₀ * a) * (1 - θ₀ * b)) := by
    rw [hrel, div_mul_eq_mul_div]
  rw [hprod] at hle heq; rw [div_eq_zero_iff] at heq
  refine ⟨by by_contra hpos; push Not at hpos; linarith [div_pos hpos hden_pos],
    ⟨fun h0 ↦ ?_, fun h ↦ by subst h; simp⟩⟩
  have hba_div : (a - b) / ((1 - θ₀ * a) * (1 - θ₀ * b)) = 0 := by linarith [heq.mp (Or.inl h0)]
  exact (div_eq_zero_iff.mp hba_div).elim (fun hab ↦ by linarith) fun hd ↦ (hden_pos.ne' hd).elim

private lemma integral_quantumBGKOp_mul_quantumEntropyVarphi_decomp {z T θ₀ : ℝ}
    (hz : 0 < z) (hT : 0 < T) (hθz : 0 < z⁻¹ + θ₀) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hmom : MatchesMacroMoments (quantumMaxwellian z (macroVelocity f) T θ₀) f)
    (hadm : ∀ᵐ v ∂volume, 0 < f v ∧ 0 < 1 - θ₀ * f v)
    (hfi : Integrable f) (hf2i : Integrable (fun v ↦ ‖v - macroVelocity f‖ ^ 2 * f v))
    (hφi : Integrable (fun v ↦ quantumBGKOp (quantumMaxwellian z (macroVelocity f) T θ₀) f v *
      quantumEntropyVarphi θ₀ f v)) :
    let M_q := quantumMaxwellian z (macroVelocity f) T θ₀
    let W := fun v ↦
      -(quantumBGKOp M_q f v * (quantumEntropyVarphi θ₀ f v - quantumEntropyVarphi θ₀ M_q v))
    Integrable W ∧ (∀ᵐ v ∂volume, 0 ≤ W v ∧ (W v = 0 ↔ f v = M_q v)) ∧
      (∫ v, quantumBGKOp M_q f v * quantumEntropyVarphi θ₀ f v) = -∫ v, W v := by
  let M_q := quantumMaxwellian z (macroVelocity f) T θ₀
  have hMi := integrable_quantumMaxwellian hz hT hθz (macroVelocity f)
  have hM2i := integrable_norm_sub_pow_mul_quantumMaxwellian hz hT hθz (macroVelocity f) 2
  have h1_int : Integrable (fun v ↦ Real.log z * (M_q v - f v)) :=
    (hMi.sub hfi).const_mul (Real.log z)
  have h2_int : Integrable (fun v ↦ (2 * T)⁻¹ *
      (‖v - macroVelocity f‖ ^ 2 * M_q v - ‖v - macroVelocity f‖ ^ 2 * f v)) :=
    (hM2i.sub hf2i).const_mul (2 * T)⁻¹
  have hbgk_phiM_eq : (fun v ↦ quantumBGKOp M_q f v * quantumEntropyVarphi θ₀ M_q v) =
      fun v ↦ Real.log z * (M_q v - f v) -
        (2 * T)⁻¹ * (‖v - macroVelocity f‖ ^ 2 * M_q v - ‖v - macroVelocity f‖ ^ 2 * f v) := by
    ext v
    rw [quantumBGKOp_apply, quantumEntropyVarphi_quantumMaxwellian hz (macroVelocity f) T θ₀
      (quantumMaxwellian_denom_pos hz hT hθz (macroVelocity f) v)]; ring
  have hbgk_phiM_int :
      Integrable (fun v ↦ quantumBGKOp M_q f v * quantumEntropyVarphi θ₀ M_q v) := by
    rw [hbgk_phiM_eq]; exact h1_int.sub h2_int
  have hbgk_phiM_zero : (∫ v, quantumBGKOp M_q f v * quantumEntropyVarphi θ₀ M_q v) = 0 := by
    rw [hbgk_phiM_eq, integral_sub h1_int h2_int, integral_const_mul, integral_const_mul,
      integral_sub hMi hfi, integral_sub hM2i hf2i, hmom.1, hmom.2.2,
      sub_self, sub_self, mul_zero, mul_zero, sub_self]
  have hdiff_eq : (fun v ↦ quantumBGKOp M_q f v *
        (quantumEntropyVarphi θ₀ f v - quantumEntropyVarphi θ₀ M_q v)) =
      fun v ↦ quantumBGKOp M_q f v * quantumEntropyVarphi θ₀ f v -
        quantumBGKOp M_q f v * quantumEntropyVarphi θ₀ M_q v := by ext v; ring
  have hdiff_int : Integrable (fun v ↦ quantumBGKOp M_q f v *
      (quantumEntropyVarphi θ₀ f v - quantumEntropyVarphi θ₀ M_q v)) := by
    rw [hdiff_eq]; exact hφi.sub hbgk_phiM_int
  refine ⟨hdiff_int.neg, ?_, ?_⟩
  · filter_upwards [hadm] with v ⟨hf_pos, hfθ_pos⟩
    have hden := quantumMaxwellian_denom_pos hz hT hθz (macroVelocity f) v
    have hM_pos : 0 < M_q v := inv_pos.mpr hden
    have hMθ_pos : 0 < 1 - θ₀ * M_q v := by
      dsimp only [M_q]; rw [one_sub_mul_quantumMaxwellian (macroVelocity f) T θ₀ hden.ne']
      exact mul_pos (mul_pos (inv_pos.mpr hz) (Real.exp_pos _)) hM_pos
    obtain ⟨hnonpos, heq_iff⟩ := sub_mul_log_quantumRatio_nonpos hM_pos hMθ_pos hf_pos hfθ_pos
    simp only [quantumBGKOp_apply, quantumEntropyVarphi_apply, neg_nonneg, neg_eq_zero]
    exact ⟨hnonpos, heq_iff⟩
  · rw [integral_neg, neg_neg, hdiff_eq, integral_sub hφi hbgk_phiM_int, hbgk_phiM_zero, sub_zero]

/-- Quantum BGK $H$-theorem: for $z > 0$, $T > 0$, $z^{-1} + \theta_0 > 0$, and
$\mathcal{M}_q = \mathrm{quantumMaxwellian}\, z\, (\mathrm{macroVelocity}\, f)\, T\, \theta_0$,
if $\mathcal{M}_q$ matches the macroscopic moments of $f$ and $f$ is almost everywhere strictly
admissible ($f(v) > 0$ and $1 - \theta_0 f(v) > 0$), then
$\int_{\mathbb{R}^D} \mathcal{Q}_{\mathrm{qBGK}}[f](v) \varphi(v) \, \mathrm{d}v \le 0$. -/
theorem integral_quantumBGKOp_mul_quantumEntropyVarphi_nonpos {z T θ₀ : ℝ}
    (hz : 0 < z) (hT : 0 < T) (hθz : 0 < z⁻¹ + θ₀) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hmom : MatchesMacroMoments (quantumMaxwellian z (macroVelocity f) T θ₀) f)
    (hadm : ∀ᵐ v ∂volume, 0 < f v ∧ 0 < 1 - θ₀ * f v)
    (hfi : Integrable f) (hf2i : Integrable (fun v ↦ ‖v - macroVelocity f‖ ^ 2 * f v))
    (hφi : Integrable (fun v ↦ quantumBGKOp (quantumMaxwellian z (macroVelocity f) T θ₀) f v *
      quantumEntropyVarphi θ₀ f v)) :
    (∫ v, quantumBGKOp (quantumMaxwellian z (macroVelocity f) T θ₀) f v *
      quantumEntropyVarphi θ₀ f v) ≤ 0 := by
  obtain ⟨_, hW_ae, hdecomp⟩ :=
    integral_quantumBGKOp_mul_quantumEntropyVarphi_decomp hz hT hθz hmom hadm hfi hf2i hφi
  rw [hdecomp, neg_nonpos]
  exact integral_nonneg_of_ae (hW_ae.mono fun _ hv ↦ hv.1)

/-- Almost-everywhere equilibrium characterization for the quantum BGK $H$-theorem: entropy
dissipation vanishes if and only if $f = \mathcal{M}_q$ almost everywhere. -/
theorem integral_quantumBGKOp_mul_quantumEntropyVarphi_eq_zero_iff {z T θ₀ : ℝ}
    (hz : 0 < z) (hT : 0 < T) (hθz : 0 < z⁻¹ + θ₀) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hmom : MatchesMacroMoments (quantumMaxwellian z (macroVelocity f) T θ₀) f)
    (hadm : ∀ᵐ v ∂volume, 0 < f v ∧ 0 < 1 - θ₀ * f v)
    (hfi : Integrable f) (hf2i : Integrable (fun v ↦ ‖v - macroVelocity f‖ ^ 2 * f v))
    (hφi : Integrable (fun v ↦ quantumBGKOp (quantumMaxwellian z (macroVelocity f) T θ₀) f v *
      quantumEntropyVarphi θ₀ f v)) :
    (∫ v, quantumBGKOp (quantumMaxwellian z (macroVelocity f) T θ₀) f v *
        quantumEntropyVarphi θ₀ f v) = 0 ↔
      f =ᵐ[volume] quantumMaxwellian z (macroVelocity f) T θ₀ := by
  refine ⟨fun hzero ↦ ?_, fun hae ↦ integral_eq_zero_of_ae
    (hae.mono fun v hv ↦ by simp [quantumBGKOp_apply, hv])⟩
  obtain ⟨hW_int, hW_ae, hdecomp⟩ :=
    integral_quantumBGKOp_mul_quantumEntropyVarphi_decomp hz hT hθz hmom hadm hfi hf2i hφi
  rw [hdecomp, neg_eq_zero] at hzero
  have hW_eq0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hW_ae.mono fun _ hv ↦ hv.1) hW_int).mp hzero
  filter_upwards [hW_ae, hW_eq0] with v hv hv0 using hv.2.mp hv0

/-- Pointwise equilibrium characterization for continuous everywhere-admissible distributions:
entropy dissipation vanishes if and only if $f = \mathcal{M}_q$ everywhere on $\mathbb{R}^D$. -/
theorem integral_quantumBGKOp_mul_quantumEntropyVarphi_eq_zero_iff_eq {z T θ₀ : ℝ}
    (hz : 0 < z) (hT : 0 < T) (hθz : 0 < z⁻¹ + θ₀) {f : EuclideanSpace ℝ (Fin D) → ℝ}
    (hf_cont : Continuous f)
    (hmom : MatchesMacroMoments (quantumMaxwellian z (macroVelocity f) T θ₀) f)
    (hadm : ∀ v, 0 < f v ∧ 0 < 1 - θ₀ * f v)
    (hfi : Integrable f) (hf2i : Integrable (fun v ↦ ‖v - macroVelocity f‖ ^ 2 * f v))
    (hφi : Integrable (fun v ↦ quantumBGKOp (quantumMaxwellian z (macroVelocity f) T θ₀) f v *
      quantumEntropyVarphi θ₀ f v)) :
    (∫ v, quantumBGKOp (quantumMaxwellian z (macroVelocity f) T θ₀) f v *
        quantumEntropyVarphi θ₀ f v) = 0 ↔
      f = quantumMaxwellian z (macroVelocity f) T θ₀ := by
  rw [integral_quantumBGKOp_mul_quantumEntropyVarphi_eq_zero_iff hz hT hθz hmom
    (Filter.Eventually.of_forall hadm) hfi hf2i hφi]
  exact hf_cont.ae_eq_iff_eq volume (continuous_quantumMaxwellian hz hT hθz (macroVelocity f))

private lemma quantumBracketScalar_fourTerm {θ₀ a b c d : ℝ}
    (ha : 0 < a) (haθ : 0 < 1 - θ₀ * a) (hb : 0 < b) (hbθ : 0 < 1 - θ₀ * b)
    (hc : 0 < c) (hcθ : 0 < 1 - θ₀ * c) (hd : 0 < d) (hdθ : 0 < 1 - θ₀ * d) :
    let P := (1 - θ₀ * a) * (1 - θ₀ * b) * (1 - θ₀ * c) * (1 - θ₀ * d)
    let A := (c / (1 - θ₀ * c)) * (d / (1 - θ₀ * d))
    let B₀ := (a / (1 - θ₀ * a)) * (b / (1 - θ₀ * b))
    0 < P ∧ 0 < A ∧ 0 < B₀ ∧
      c * d * (1 - θ₀ * a) * (1 - θ₀ * b) - a * b * (1 - θ₀ * c) * (1 - θ₀ * d) = P * (A - B₀) ∧
      Real.log (a / (1 - θ₀ * a)) + Real.log (b / (1 - θ₀ * b)) -
        Real.log (c / (1 - θ₀ * c)) - Real.log (d / (1 - θ₀ * d)) = Real.log B₀ - Real.log A := by
  refine ⟨mul_pos (mul_pos (mul_pos haθ hbθ) hcθ) hdθ,
    mul_pos (div_pos hc hcθ) (div_pos hd hdθ), mul_pos (div_pos ha haθ) (div_pos hb hbθ), ?_, ?_⟩
  · calc c * d * (1 - θ₀ * a) * (1 - θ₀ * b) - a * b * (1 - θ₀ * c) * (1 - θ₀ * d)
        = (1 - θ₀ * a) * (1 - θ₀ * b) * ((1 - θ₀ * c) * (c / (1 - θ₀ * c))) *
            ((1 - θ₀ * d) * (d / (1 - θ₀ * d))) -
          ((1 - θ₀ * a) * (a / (1 - θ₀ * a))) * ((1 - θ₀ * b) * (b / (1 - θ₀ * b))) *
            (1 - θ₀ * c) * (1 - θ₀ * d) := by
          rw [mul_div_cancel₀ _ hcθ.ne', mul_div_cancel₀ _ hdθ.ne',
            mul_div_cancel₀ _ haθ.ne', mul_div_cancel₀ _ hbθ.ne']; ring
      _ = (1 - θ₀ * a) * (1 - θ₀ * b) * (1 - θ₀ * c) * (1 - θ₀ * d) *
            ((c / (1 - θ₀ * c)) * (d / (1 - θ₀ * d)) -
              (a / (1 - θ₀ * a)) * (b / (1 - θ₀ * b))) := by ring
  · rw [Real.log_mul (div_pos ha haθ).ne' (div_pos hb hbθ).ne',
      Real.log_mul (div_pos hc hcθ).ne' (div_pos hd hdθ).ne']; ring

/-- Pointwise four-term Darrozès–Guiraud entropy production inequality for the cubic quantum
collision bracket: for any strictly admissible four-state collision tuple $(v, v_*, v', v_*')$,
$\mathcal{C}_{\theta_0}[f](v, v_*, \sigma) (\varphi(v) + \varphi(v_*) - \varphi(v') -
\varphi(v_*')) \le 0$. -/
theorem quantumCollisionBracket_mul_quantumEntropyVarphi_fourTerm_nonpos (θ₀ : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {v vStar σ : EuclideanSpace ℝ (Fin D)}
    (hfv : 0 < f v) (hfvθ : 0 < 1 - θ₀ * f v) (hfvs : 0 < f vStar) (hfvsθ : 0 < 1 - θ₀ * f vStar)
    (hfvp : 0 < f (sigmaPostVel v vStar σ)) (hfvpθ : 0 < 1 - θ₀ * f (sigmaPostVel v vStar σ))
    (hfvsp : 0 < f (sigmaPostVelStar v vStar σ))
    (hfvspθ : 0 < 1 - θ₀ * f (sigmaPostVelStar v vStar σ)) :
    quantumCollisionBracket θ₀ f v vStar σ *
      (quantumEntropyVarphi θ₀ f v + quantumEntropyVarphi θ₀ f vStar -
        quantumEntropyVarphi θ₀ f (sigmaPostVel v vStar σ) -
        quantumEntropyVarphi θ₀ f (sigmaPostVelStar v vStar σ)) ≤ 0 := by
  obtain ⟨hP, hA, hB₀, hbr, hlog⟩ :=
    quantumBracketScalar_fourTerm hfv hfvθ hfvs hfvsθ hfvp hfvpθ hfvsp hfvspθ
  rw [quantumCollisionBracket_def, quantumEntropyVarphi_def, quantumEntropyVarphi_def,
    quantumEntropyVarphi_def, quantumEntropyVarphi_def, hbr, hlog, mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos hP.le (sub_mul_sub_log_nonpos hA hB₀).1

/-- Pointwise detailed-balance characterization for the four-term quantum collision entropy
inequality: the four-term entropy dissipation product vanishes if and only if
`quantumCollisionBracket θ₀ f v vStar σ = 0`. -/
theorem quantumCollisionBracket_mul_quantumEntropyVarphi_fourTerm_eq_zero_iff (θ₀ : ℝ)
    {f : EuclideanSpace ℝ (Fin D) → ℝ} {v vStar σ : EuclideanSpace ℝ (Fin D)}
    (hfv : 0 < f v) (hfvθ : 0 < 1 - θ₀ * f v) (hfvs : 0 < f vStar) (hfvsθ : 0 < 1 - θ₀ * f vStar)
    (hfvp : 0 < f (sigmaPostVel v vStar σ)) (hfvpθ : 0 < 1 - θ₀ * f (sigmaPostVel v vStar σ))
    (hfvsp : 0 < f (sigmaPostVelStar v vStar σ))
    (hfvspθ : 0 < 1 - θ₀ * f (sigmaPostVelStar v vStar σ)) :
    quantumCollisionBracket θ₀ f v vStar σ *
        (quantumEntropyVarphi θ₀ f v + quantumEntropyVarphi θ₀ f vStar -
          quantumEntropyVarphi θ₀ f (sigmaPostVel v vStar σ) -
          quantumEntropyVarphi θ₀ f (sigmaPostVelStar v vStar σ)) = 0 ↔
      quantumCollisionBracket θ₀ f v vStar σ = 0 := by
  obtain ⟨hP, hA, hB₀, hbr, hlog⟩ :=
    quantumBracketScalar_fourTerm hfv hfvθ hfvs hfvsθ hfvp hfvpθ hfvsp hfvspθ
  rw [quantumCollisionBracket_def, quantumEntropyVarphi_def, quantumEntropyVarphi_def,
    quantumEntropyVarphi_def, quantumEntropyVarphi_def, hbr, hlog, mul_assoc,
    mul_eq_zero, or_iff_right hP.ne', (sub_mul_sub_log_nonpos hA hB₀).2,
    mul_eq_zero, or_iff_right hP.ne', sub_eq_zero, eq_comm]

end QuantumBGKAndHTheorem

end Papers.arxiv_2312_16585
