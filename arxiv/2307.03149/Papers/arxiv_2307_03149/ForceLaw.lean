module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lawrence Frolov, Samuel Leigh, Shadi
   Tahvildar-Zadeh, "Joint evolution of a Lorentz-covariant massless scalar field and its
   point-charge source in one space dimension", arXiv:2307.03149,
   https://arxiv.org/abs/2307.03149, DOI: https://doi.org/10.1063/5.0166527. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Scalar-Charge Force Law from Total Energy-Momentum Conservation in 1+1 Dimensions

Formalizes Section 2 and Section 3.1 of Frolov, Leigh, and Tahvildar-Zadeh,
*Joint evolution of a Lorentz-covariant massless scalar field and its point-charge source
in one space dimension* (arXiv:2307.03149):

1. **(1+1)-dimensional Minkowski geometry**: `minkowski11`, `minkowskiPair11`,
   `minkowskiQuad11`, `partialTime`, `partialSpace`, `gradCov11`,
   `gradContra11`, `waveOp11`.
2. **Proper-time worldlines and dynamical mass/momentum**: `IsProperTimeWorldline`,
   `fourVelocity`, `properTimeOfCoord`, `worldlineSpace`, `normalCovector`,
   `dynamicalMassProper`, `dynamicalMass`, `dynamicalMomentum`.
3. **Stress-energy tensor**: `scalarEnergyTensorFromGrad`, `scalarEnergyTensor`,
   `div_scalarEnergyTensor_eq`.
4. **World-tube conservation and force law**: `normalScalarFluxFromGrad`,
   `normalScalarFlux`, `scalarTubeFlux`, `particleTubeFlux`,
   `totalEnergyMomentumPairing`, `totalEnergyMomentumPairing_ibp`,
   `HasTubularEnergyMomentumConservation`,
   `stripBoundaryFlux_eq_zero_of_div_eq_zero`, `scalarTubeFlux_eq_of_waveOp_zero`,
   `integral_neg_jump_eq_sub_of_tubularConservation`, `forceLaw_of_tubularConservation`,
   `forceLaw_unique_of_integral`.
5. **Self-force jump algebra, kinematics, and non-vacuity witness**:
   `neg_normalScalarFluxJump_one`, `neg_normalScalarFluxJump_zero`,
   `selfForce_one_eq_of_avg`, `fourVelocity_one_div_zero_eq`, `coordForce_one_eq`,
   `hasDerivWithinAt_worldlineSpace_eq_momentum`, `hasDerivAt_momentum_coord_eq`,
   `inertial_constantField_forceLaw_witness`.

## Main declarations

* `minkowski11`, `minkowskiPair11`, `minkowskiQuad11`, `partialTime`,
  `partialSpace`, `gradCov11`, `gradContra11`, `waveOp11`.
* `IsProperTimeWorldline`, `fourVelocity`, `properTimeOfCoord`, `worldlineSpace`,
  `normalCovector`, `dynamicalMassProper`, `dynamicalMass`, `dynamicalMomentum`.
* `scalarEnergyTensorFromGrad`, `scalarEnergyTensor`, `div_scalarEnergyTensor_eq`.
* `normalScalarFluxFromGrad`, `normalScalarFlux`, `scalarTubeFlux`,
  `particleTubeFlux`, `totalEnergyMomentumPairing`,
  `totalEnergyMomentumPairing_ibp`, `HasTubularEnergyMomentumConservation`,
  `stripBoundaryFlux_eq_zero_of_div_eq_zero`, `scalarTubeFlux_eq_of_waveOp_zero`,
  `integral_neg_jump_eq_sub_of_tubularConservation`, `forceLaw_of_tubularConservation`,
  `forceLaw_unique_of_integral`.
* `neg_normalScalarFluxJump_one`, `neg_normalScalarFluxJump_zero`,
  `selfForce_one_eq_of_avg`, `fourVelocity_one_div_zero_eq`, `coordForce_one_eq`,
  `hasDerivWithinAt_worldlineSpace_eq_momentum`, `hasDerivAt_momentum_coord_eq`,
  `inertial_constantField_forceLaw_witness`.

## Source correspondence

* `FLTZ_joint_evol_final.tex`:
  * Section 2.1.
  * Section 2.2.
  * Section 3.1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_03149

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Interval

/-! ### 1. (1+1)-Dimensional Minkowski Geometry and Scalar Derivatives -/

section Minkowski11

/-- The (1+1)-dimensional Minkowski metric `η_{μν} = η^{μν}` with signature `diag(1, -1)`. -/
def minkowski11 (μ ν : Fin 2) : ℝ :=
  if μ = 0 ∧ ν = 0 then 1 else if μ = 1 ∧ ν = 1 then -1 else 0

/-- Definitional unfolding of `minkowski11`. -/
theorem minkowski11_def (μ ν : Fin 2) :
    minkowski11 μ ν = if μ = 0 ∧ ν = 0 then 1 else if μ = 1 ∧ ν = 1 then -1 else 0 := rfl

@[simp, grind =] theorem minkowski11_zero_zero : minkowski11 0 0 = 1 := by simp [minkowski11]
@[simp, grind =] theorem minkowski11_one_one : minkowski11 1 1 = -1 := by simp [minkowski11]
@[simp, grind =] theorem minkowski11_zero_one : minkowski11 0 1 = 0 := by simp [minkowski11]
@[simp, grind =] theorem minkowski11_one_zero : minkowski11 1 0 = 0 := by simp [minkowski11]

/-- Symmetry of `minkowski11`. -/
theorem minkowski11_symm (μ ν : Fin 2) : minkowski11 μ ν = minkowski11 ν μ := by
  simp [minkowski11, and_comm]

/-- The (1+1)-dimensional Minkowski bilinear pairing `u 0 * v 0 - u 1 * v 1`. -/
def minkowskiPair11 (u v : Fin 2 → ℝ) : ℝ := u 0 * v 0 - u 1 * v 1

/-- Definitional unfolding of `minkowskiPair11`. -/
theorem minkowskiPair11_def (u v : Fin 2 → ℝ) : minkowskiPair11 u v = u 0 * v 0 - u 1 * v 1 := rfl

/-- Sum expansion of `minkowskiPair11` against `minkowski11`. -/
theorem minkowskiPair11_eq_sum (u v : Fin 2 → ℝ) :
    minkowskiPair11 u v = ∑ μ : Fin 2, ∑ ν : Fin 2, minkowski11 μ ν * u μ * v ν := by
  simp [minkowskiPair11, Fin.sum_univ_two]; ring

/-- The (1+1)-dimensional Minkowski quadratic form `u 0 ^ 2 - u 1 ^ 2`. -/
def minkowskiQuad11 (u : Fin 2 → ℝ) : ℝ := u 0 ^ 2 - u 1 ^ 2

/-- Definitional unfolding of `minkowskiQuad11`. -/
theorem minkowskiQuad11_def (u : Fin 2 → ℝ) : minkowskiQuad11 u = u 0 ^ 2 - u 1 ^ 2 := rfl

/-- Diagonal equality between `minkowskiQuad11` and `minkowskiPair11`. -/
theorem minkowskiQuad11_eq_pair (u : Fin 2 → ℝ) : minkowskiQuad11 u = minkowskiPair11 u u := by
  simp [minkowskiQuad11, minkowskiPair11, sq]

/-- Coordinate time partial derivative `∂₀ U(x) = ∂_{x⁰} U(x⁰, x¹)` on `ℝ × ℝ`. -/
def partialTime (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := deriv (fun t ↦ U (t, x.2)) x.1

/-- Definitional unfolding of `partialTime`. -/
theorem partialTime_def (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialTime U x = deriv (fun t ↦ U (t, x.2)) x.1 := rfl

/-- Spatial partial derivative `∂₁ U(x) = ∂_{x¹} U(x⁰, x¹)` on `ℝ × ℝ`. -/
def partialSpace (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := deriv (fun y ↦ U (x.1, y)) x.2

/-- Definitional unfolding of `partialSpace`. -/
theorem partialSpace_def (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    partialSpace U x = deriv (fun y ↦ U (x.1, y)) x.2 := rfl

/-- Covariant gradient `∂_μ U = (∂₀ U, ∂₁ U)` on `ℝ × ℝ`. -/
def gradCov11 (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Fin 2 → ℝ := ![partialTime U x, partialSpace U x]

/-- Definitional unfolding of `gradCov11`. -/
theorem gradCov11_def (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    gradCov11 U x = ![partialTime U x, partialSpace U x] := rfl

@[simp, grind =] theorem gradCov11_zero (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    gradCov11 U x 0 = partialTime U x := rfl
@[simp, grind =] theorem gradCov11_one (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    gradCov11 U x 1 = partialSpace U x := rfl

/-- Contravariant gradient `∂^μ U = (∂₀ U, -∂₁ U)` on `ℝ × ℝ`. -/
def gradContra11 (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : Fin 2 → ℝ :=
  ![partialTime U x, -partialSpace U x]

/-- Definitional unfolding of `gradContra11`. -/
theorem gradContra11_def (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    gradContra11 U x = ![partialTime U x, -partialSpace U x] := rfl

@[simp, grind =] theorem gradContra11_zero (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    gradContra11 U x 0 = partialTime U x := rfl
@[simp, grind =] theorem gradContra11_one (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    gradContra11 U x 1 = -partialSpace U x := rfl

/-- Index contraction identity `∂^μ U = ∑ ν, η^{μν} ∂_ν U`. -/
theorem gradContra11_eq_sum (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) (μ : Fin 2) :
    gradContra11 U x μ = ∑ ν : Fin 2, minkowski11 μ ν * gradCov11 U x ν := by
  fin_cases μ <;> simp [Fin.sum_univ_two]

/-- The (1+1)-dimensional wave operator `□ U = η^{μν} ∂_μ ∂_ν U = ∂₀² U - ∂₁² U`. -/
def waveOp11 (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  deriv (fun t ↦ partialTime U (t, x.2)) x.1 - deriv (fun y ↦ partialSpace U (x.1, y)) x.2

/-- Definitional unfolding of `waveOp11`. -/
theorem waveOp11_def (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    waveOp11 U x =
      deriv (fun t ↦ partialTime U (t, x.2)) x.1 -
        deriv (fun y ↦ partialSpace U (x.1, y)) x.2 := rfl

/-- Expression of `waveOp11` in terms of `partialTime` and `partialSpace`. -/
theorem waveOp11_eq_partial (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    waveOp11 U x = partialTime (partialTime U) x - partialSpace (partialSpace U) x := rfl

end Minkowski11

/-! ### 2. Proper-Time Worldline, Coordinate Trajectory, Normal, and Dynamical Mass/Momentum -/

section Worldline

/-- A `C^1` worldline `z : ℝ → ℝ × ℝ` parameterized by proper time `τ ≥ 0` starting at
`(z 0).1 = 0` and satisfying `u⁰ > 0` and `(u⁰)^2 - (u¹)^2 = 1` for all `τ ≥ 0`. -/
def IsProperTimeWorldline (z : ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ 1 z ∧ (z 0).1 = 0 ∧
    ∀ τ : ℝ, 0 ≤ τ → 0 < (deriv z τ).1 ∧ (deriv z τ).1 ^ 2 - (deriv z τ).2 ^ 2 = 1

/-- Definitional unfolding of `IsProperTimeWorldline`. -/
theorem isProperTimeWorldline_iff (z : ℝ → ℝ × ℝ) :
    IsProperTimeWorldline z ↔
      ContDiff ℝ 1 z ∧ (z 0).1 = 0 ∧
        ∀ τ : ℝ, 0 ≤ τ → 0 < (deriv z τ).1 ∧ (deriv z τ).1 ^ 2 - (deriv z τ).2 ^ 2 = 1 :=
  Iff.rfl

/-- Two-velocity `u^μ(τ) = dz^μ / dτ` of a worldline `z`. -/
def fourVelocity (z : ℝ → ℝ × ℝ) (τ : ℝ) : Fin 2 → ℝ := ![(deriv z τ).1, (deriv z τ).2]

/-- Definitional unfolding of `fourVelocity`. -/
theorem fourVelocity_def (z : ℝ → ℝ × ℝ) (τ : ℝ) :
    fourVelocity z τ = ![(deriv z τ).1, (deriv z τ).2] := rfl

@[simp, grind =] theorem fourVelocity_zero (z : ℝ → ℝ × ℝ) (τ : ℝ) :
    fourVelocity z τ 0 = (deriv z τ).1 := rfl
@[simp, grind =] theorem fourVelocity_one (z : ℝ → ℝ × ℝ) (τ : ℝ) :
    fourVelocity z τ 1 = (deriv z τ).2 := rfl

private lemma hasDerivAt_worldline_fst {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (τ : ℝ) :
    HasDerivAt (fun s ↦ (z s).1) (deriv z τ).1 τ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ
    (hz.1.differentiable one_ne_zero τ).hasDerivAt

private lemma hasDerivAt_worldline_snd {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) (τ : ℝ) :
    HasDerivAt (fun s ↦ (z s).2) (deriv z τ).2 τ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt τ
    (hz.1.differentiable one_ne_zero τ).hasDerivAt

/-- Along a proper-time worldline, `u⁰(τ) ≥ 1` for all `τ ≥ 0`. -/
theorem one_le_fourVelocity_zero {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {τ : ℝ} (hτ : 0 ≤ τ) : 1 ≤ fourVelocity z τ 0 := by
  obtain ⟨_, hnorm⟩ := hz.2.2 τ hτ; change 1 ≤ (deriv z τ).1; nlinarith [sq_nonneg (deriv z τ).2]

/-- Along a proper-time worldline, `|u¹(τ)| < u⁰(τ)` for all `τ ≥ 0`. -/
theorem abs_fourVelocity_one_lt_zero {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {τ : ℝ} (hτ : 0 ≤ τ) : |fourVelocity z τ 1| < fourVelocity z τ 0 := by
  obtain ⟨_, hnorm⟩ := hz.2.2 τ hτ; change |(deriv z τ).2| < (deriv z τ).1
  nlinarith [sq_abs (deriv z τ).2]

/-- Subluminal coordinate velocity `|dz¹/dτ / (dz⁰/dτ)| < 1` for all `τ ≥ 0`. -/
theorem abs_deriv_space_div_time_lt_one {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {τ : ℝ} (hτ : 0 ≤ τ) : |(deriv z τ).2 / (deriv z τ).1| < 1 := by
  obtain ⟨hpos, _⟩ := hz.2.2 τ hτ
  rw [abs_div, abs_of_pos hpos, div_lt_one hpos]
  exact abs_fourVelocity_one_lt_zero hz hτ

private lemma worldline_fst_sub_le {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hle : τ₁ ≤ τ₂) : τ₂ - τ₁ ≤ (z τ₂).1 - (z τ₁).1 := by
  let g : ℝ → ℝ := fun s ↦ (z s).1 - s
  have hg : ∀ s, HasDerivAt g ((deriv z s).1 - 1) s := fun s ↦
    (hasDerivAt_worldline_fst hz s).sub (hasDerivAt_id s)
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun s _ ↦ (hg s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg s).differentiableAt.differentiableWithinAt) fun s hs ↦ by
        rw [(hg s).deriv]
        have hs0 : 0 ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
        have h1 : 1 ≤ (deriv z s).1 := one_le_fourVelocity_zero hz hs0
        linarith
  have hdiff := hmono hτ₁ (hτ₁.trans hle) hle; dsimp [g] at hdiff; linarith

/-- Coordinate time dominates proper time for `τ ≥ 0`: `τ ≤ z⁰(τ)`. -/
theorem le_worldline_fst {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {τ : ℝ} (hτ : 0 ≤ τ) : τ ≤ (z τ).1 := by
  have h := worldline_fst_sub_le hz le_rfl hτ; rw [hz.2.1] at h; linarith

/-- Coordinate time `τ ↦ z⁰(τ)` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_worldline_fst {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) :
    StrictMonoOn (fun τ ↦ (z τ).1) (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun s _ ↦ (hasDerivAt_worldline_fst hz s).continuousAt.continuousWithinAt) fun s hs ↦ by
      rw [(hasDerivAt_worldline_fst hz s).deriv]; exact (hz.2.2 s (interior_subset hs)).1

/-- Coordinate time `τ ↦ z⁰(τ)` maps `[0, ∞)` bijectively onto `[0, ∞)`. -/
theorem bijOn_worldline_fst {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) :
    BijOn (fun τ ↦ (z τ).1) (Ici 0) (Ici 0) := by
  refine ⟨fun τ hτ ↦ hτ.trans (le_worldline_fst hz hτ),
    (strictMonoOn_worldline_fst hz).injOn, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨τ, hτ, hτeq⟩ := intermediate_value_Icc hx₀
    (fun s _ ↦ (hasDerivAt_worldline_fst hz s).continuousAt.continuousWithinAt)
    ⟨by simpa [hz.2.1] using hx₀, le_worldline_fst hz hx₀⟩
  exact ⟨τ, hτ.1, hτeq⟩

/-- Coordinate-time inverse `τ⁻¹(x⁰)` selecting the forward proper time `τ ≥ 0` with
`z⁰(τ) = x⁰` (defaulting to `0` when no such `τ ≥ 0` exists). -/
def properTimeOfCoord (z : ℝ → ℝ × ℝ) (x₀ : ℝ) : ℝ := by
  classical exact if h : ∃ τ : ℝ, 0 ≤ τ ∧ (z τ).1 = x₀ then Classical.choose h else 0

/-- Definitional unfolding of `properTimeOfCoord`. -/
theorem properTimeOfCoord_def (z : ℝ → ℝ × ℝ) (x₀ : ℝ) :
    properTimeOfCoord z x₀ = by
      classical exact if h : ∃ τ : ℝ, 0 ≤ τ ∧ (z τ).1 = x₀ then Classical.choose h else 0 := rfl

private lemma properTimeOfCoord_spec {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    0 ≤ properTimeOfCoord z x₀ ∧ (z (properTimeOfCoord z x₀)).1 = x₀ := by
  classical
  obtain ⟨τ, hτ, hτeq⟩ := (bijOn_worldline_fst hz).surjOn hx₀
  have hex : ∃ τ : ℝ, 0 ≤ τ ∧ (z τ).1 = x₀ := ⟨τ, hτ, hτeq⟩
  simp only [properTimeOfCoord, hex, ↓reduceDIte]; exact Classical.choose_spec hex

/-- Nonnegativity of `properTimeOfCoord` for `x₀ ≥ 0`. -/
theorem properTimeOfCoord_nonneg {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) : 0 ≤ properTimeOfCoord z x₀ :=
  (properTimeOfCoord_spec hz hx₀).1

/-- Right-inverse property `z⁰(τ⁻¹(x⁰)) = x⁰` for `x₀ ≥ 0`. -/
theorem worldline_fst_properTimeOfCoord {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) : (z (properTimeOfCoord z x₀)).1 = x₀ :=
  (properTimeOfCoord_spec hz hx₀).2

/-- Uniqueness equivalence `z⁰(τ) = x⁰ ↔ τ = τ⁻¹(x⁰)` for `τ ≥ 0` and `x₀ ≥ 0`. -/
theorem worldline_fst_eq_iff {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {τ x₀ : ℝ} (hτ : 0 ≤ τ) (hx₀ : 0 ≤ x₀) :
    (z τ).1 = x₀ ↔ τ = properTimeOfCoord z x₀ :=
  ⟨fun h ↦ (strictMonoOn_worldline_fst hz).injOn hτ (properTimeOfCoord_nonneg hz hx₀)
      (h.trans (worldline_fst_properTimeOfCoord hz hx₀).symm),
    by rintro rfl; exact worldline_fst_properTimeOfCoord hz hx₀⟩

/-- Left-inverse property `τ⁻¹(z⁰(τ)) = τ` for `τ ≥ 0`. -/
theorem properTimeOfCoord_worldline_fst {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {τ : ℝ} (hτ : 0 ≤ τ) : properTimeOfCoord z (z τ).1 = τ :=
  ((worldline_fst_eq_iff hz hτ (hτ.trans (le_worldline_fst hz hτ))).mp rfl).symm

private lemma properTimeOfCoord_sub_le_of_le {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {x₀ y₀ : ℝ} (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀) (hxy : x₀ ≤ y₀) :
    |properTimeOfCoord z y₀ - properTimeOfCoord z x₀| ≤ |y₀ - x₀| := by
  have hτ : properTimeOfCoord z x₀ ≤ properTimeOfCoord z y₀ := by
    by_contra hlt
    have h1 := (strictMonoOn_worldline_fst hz)
      (properTimeOfCoord_nonneg hz hy₀) (properTimeOfCoord_nonneg hz hx₀) (lt_of_not_ge hlt)
    dsimp only at h1
    rw [worldline_fst_properTimeOfCoord hz hx₀, worldline_fst_properTimeOfCoord hz hy₀] at h1
    linarith
  have hdiff := worldline_fst_sub_le hz (properTimeOfCoord_nonneg hz hx₀) hτ
  rw [worldline_fst_properTimeOfCoord hz hx₀, worldline_fst_properTimeOfCoord hz hy₀] at hdiff
  rw [abs_of_nonneg (sub_nonneg.mpr hτ), abs_of_nonneg (sub_nonneg.mpr hxy)]; exact hdiff

/-- `properTimeOfCoord` is `1`-Lipschitz on `[0, ∞)`. -/
theorem abs_properTimeOfCoord_sub_le {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {x₀ y₀ : ℝ} (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀) :
    |properTimeOfCoord z y₀ - properTimeOfCoord z x₀| ≤ |y₀ - x₀| := by
  rcases le_total x₀ y₀ with hxy | hyx
  · exact properTimeOfCoord_sub_le_of_le hz hx₀ hy₀ hxy
  · rw [abs_sub_comm, abs_sub_comm y₀ x₀]; exact properTimeOfCoord_sub_le_of_le hz hy₀ hx₀ hyx

/-- Derivative of `τ⁻¹` within `[0, ∞)` at `z⁰(τ)` equals `1 / u⁰(τ)` for every `τ ≥ 0`. -/
theorem hasDerivWithinAt_properTimeOfCoord {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivWithinAt (properTimeOfCoord z) ((deriv z τ).1)⁻¹ (Ici 0) (z τ).1 := by
  have hx₀ : (z τ).1 ∈ Ici 0 := hτ.trans (le_worldline_fst hz hτ)
  let e : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ (hz.2.2 τ hτ).1.ne')
  have hf : HasFDerivWithinAt (fun s ↦ (z s).1) (e : ℝ →L[ℝ] ℝ)
      (Ici 0) (properTimeOfCoord z (z τ).1) := by
    rw [properTimeOfCoord_worldline_fst hz hτ]
    exact ((hasDerivAt_worldline_fst hz τ).hasFDerivAt_equiv (hz.2.2 τ hτ).1.ne').hasFDerivWithinAt
  have hcont : ContinuousOn (properTimeOfCoord z) (Ici 0) :=
    Metric.continuousOn_iff.mpr fun x hx ε hε ↦ ⟨ε, hε, fun y hy h ↦ by
      rw [Real.dist_eq] at h ⊢; exact (abs_properTimeOfCoord_sub_le hz hx hy).trans_lt h⟩
  have hg_tend : Tendsto (properTimeOfCoord z) (𝓝[Ici 0] (z τ).1)
      (𝓝[Ici 0] (properTimeOfCoord z (z τ).1)) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hcont (z τ).1 hx₀).tendsto,
      eventually_mem_nhdsWithin.mono fun x hx ↦ properTimeOfCoord_nonneg hz hx⟩
  have hinv := HasFDerivWithinAt.of_local_left_inverse hg_tend hf hx₀
    (eventually_mem_nhdsWithin.mono fun x hx ↦ worldline_fst_properTimeOfCoord hz hx)
  simpa [e] using hinv.hasDerivWithinAt

/-- Two-sided derivative of `τ⁻¹` at `z⁰(τ)` equals `1 / u⁰(τ)` for every `τ > 0`. -/
theorem hasDerivAt_properTimeOfCoord {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (properTimeOfCoord z) ((deriv z τ).1)⁻¹ (z τ).1 :=
  (hasDerivWithinAt_properTimeOfCoord hz hτ.le).hasDerivAt
    (Ici_mem_nhds (hτ.trans_le (le_worldline_fst hz hτ.le)))

/-- Spatial position `z¹(x⁰) := z¹(τ⁻¹(x⁰))` parameterized by coordinate time `x⁰`. -/
def worldlineSpace (z : ℝ → ℝ × ℝ) (x₀ : ℝ) : ℝ := (z (properTimeOfCoord z x₀)).2

/-- Definitional unfolding of `worldlineSpace`. -/
theorem worldlineSpace_def (z : ℝ → ℝ × ℝ) (x₀ : ℝ) :
    worldlineSpace z x₀ = (z (properTimeOfCoord z x₀)).2 := rfl

/-- Evaluation along proper time: `z¹(z⁰(τ)) = z¹(τ)` for `τ ≥ 0`. -/
theorem worldlineSpace_worldline_fst {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {τ : ℝ} (hτ : 0 ≤ τ) : worldlineSpace z (z τ).1 = (z τ).2 := by
  rw [worldlineSpace, properTimeOfCoord_worldline_fst hz hτ]

/-- Coordinate-time velocity within `[0, ∞)`: `dz¹ / dx⁰ = u¹(τ) / u⁰(τ)` for `τ ≥ 0`. -/
theorem hasDerivWithinAt_worldlineSpace {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    HasDerivWithinAt (worldlineSpace z) ((deriv z τ).2 / (deriv z τ).1) (Ici 0) (z τ).1 := by
  have hsnd : HasDerivAt (fun s ↦ (z s).2) (deriv z τ).2 (properTimeOfCoord z (z τ).1) := by
    rw [properTimeOfCoord_worldline_fst hz hτ]; exact hasDerivAt_worldline_snd hz τ
  exact (hsnd.comp_hasDerivWithinAt (z τ).1
    (hasDerivWithinAt_properTimeOfCoord hz hτ)).congr_deriv (div_eq_mul_inv _ _).symm

/-- Coordinate-time velocity `dz¹ / dx⁰ = u¹(τ) / u⁰(τ)` for `τ > 0`. -/
theorem hasDerivAt_worldlineSpace {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {τ : ℝ} (hτ : 0 < τ) :
    HasDerivAt (worldlineSpace z) ((deriv z τ).2 / (deriv z τ).1) (z τ).1 :=
  (hasDerivWithinAt_worldlineSpace hz hτ.le).hasDerivAt
    (Ici_mem_nhds (hτ.trans_le (le_worldline_fst hz hτ.le)))

/-- The space-like unit covector `n_μ = (-u¹, u⁰)` annihilated by `u^μ`. -/
def normalCovector (u : Fin 2 → ℝ) : Fin 2 → ℝ := ![-u 1, u 0]

/-- Definitional unfolding of `normalCovector`. -/
theorem normalCovector_def (u : Fin 2 → ℝ) : normalCovector u = ![-u 1, u 0] := rfl

@[simp, grind =] theorem normalCovector_zero (u : Fin 2 → ℝ) : normalCovector u 0 = -u 1 := rfl
@[simp, grind =] theorem normalCovector_one (u : Fin 2 → ℝ) : normalCovector u 1 = u 0 := rfl

/-- Orthogonality identity `∑ μ, n_μ u^μ = 0`. -/
theorem sum_normalCovector_mul_eq_zero (u : Fin 2 → ℝ) :
    ∑ μ : Fin 2, normalCovector u μ * u μ = 0 := by simp [Fin.sum_univ_two]; ring

/-- Normalization `∑ μ ν, η^{μν} n_μ n_ν = -1` when `u⁰² - u¹² = 1` (space-like unit covector). -/
theorem minkowskiPair_normalCovector_eq_neg_one {u : Fin 2 → ℝ} (hu : u 0 ^ 2 - u 1 ^ 2 = 1) :
    ∑ μ : Fin 2, ∑ ν : Fin 2, minkowski11 μ ν * normalCovector u μ * normalCovector u ν = -1 := by
  simp [Fin.sum_univ_two]; linarith

/-- Proper-time dynamical mass `m_bare - a * U (z τ)` along a worldline `z`. -/
def dynamicalMassProper (m_bare a : ℝ) (U : ℝ × ℝ → ℝ) (z : ℝ → ℝ × ℝ) (τ : ℝ) : ℝ :=
  m_bare - a * U (z τ)

/-- Definitional unfolding of `dynamicalMassProper`. -/
theorem dynamicalMassProper_def (m_bare a : ℝ) (U : ℝ × ℝ → ℝ) (z : ℝ → ℝ × ℝ) (τ : ℝ) :
    dynamicalMassProper m_bare a U z τ = m_bare - a * U (z τ) := rfl

/-- Coordinate-time dynamical mass `m(x⁰) := m_bare - a * U (x⁰, q x⁰)`. -/
def dynamicalMass (m_bare a : ℝ) (U : ℝ × ℝ → ℝ) (q : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  m_bare - a * U (x₀, q x₀)

/-- Definitional unfolding of `dynamicalMass`. -/
theorem dynamicalMass_def (m_bare a : ℝ) (U : ℝ × ℝ → ℝ) (q : ℝ → ℝ) (x₀ : ℝ) :
    dynamicalMass m_bare a U q x₀ = m_bare - a * U (x₀, q x₀) := rfl

/-- Bridge between coordinate-time and proper-time dynamical mass along `worldlineSpace z`. -/
theorem dynamicalMass_worldlineSpace {m_bare a : ℝ} {U : ℝ × ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (hz : IsProperTimeWorldline z) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    dynamicalMass m_bare a U (worldlineSpace z) x₀ =
      dynamicalMassProper m_bare a U z (properTimeOfCoord z x₀) := by
  have heq : (x₀, (z (properTimeOfCoord z x₀)).2) = z (properTimeOfCoord z x₀) :=
    Prod.ext (worldline_fst_properTimeOfCoord hz hx₀).symm rfl
  simp only [dynamicalMass, dynamicalMassProper, worldlineSpace, heq]

/-- Proper-time dynamical mass evaluated as `dynamicalMass` at `(z τ).1` for `τ ≥ 0`. -/
theorem dynamicalMassProper_eq_dynamicalMass {m_bare a : ℝ} {U : ℝ × ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    (hz : IsProperTimeWorldline z) {τ : ℝ} (hτ : 0 ≤ τ) :
    dynamicalMassProper m_bare a U z τ =
      dynamicalMass m_bare a U (worldlineSpace z) (z τ).1 := by
  simp only [dynamicalMass, dynamicalMassProper, worldlineSpace_worldline_fst hz hτ, Prod.mk.eta]

/-- Dynamical two-momentum `p^μ(τ) = (m_bare - a * U (z τ)) * u^μ(τ)`. -/
def dynamicalMomentum (m_bare a : ℝ) (U : ℝ × ℝ → ℝ) (z : ℝ → ℝ × ℝ)
    (τ : ℝ) (μ : Fin 2) : ℝ :=
  dynamicalMassProper m_bare a U z τ * fourVelocity z τ μ

/-- Definitional unfolding of `dynamicalMomentum`. -/
theorem dynamicalMomentum_def (m_bare a : ℝ) (U : ℝ × ℝ → ℝ) (z : ℝ → ℝ × ℝ)
    (τ : ℝ) (μ : Fin 2) :
    dynamicalMomentum m_bare a U z τ μ =
      dynamicalMassProper m_bare a U z τ * fourVelocity z τ μ := rfl

/-- Ratio identity `p^μ / u^μ = m` whenever `u^μ ≠ 0`. -/
theorem dynamicalMomentum_div_fourVelocity {m_bare a : ℝ} {U : ℝ × ℝ → ℝ} {z : ℝ → ℝ × ℝ}
    {τ : ℝ} {μ : Fin 2} (hμ : fourVelocity z τ μ ≠ 0) :
    dynamicalMomentum m_bare a U z τ μ / fourVelocity z τ μ =
      dynamicalMassProper m_bare a U z τ :=
  mul_div_cancel_right₀ _ hμ

/-- Unconditional `μ = 0` ratio `p⁰ / u⁰ = m` along a proper-time worldline for `τ ≥ 0`. -/
theorem dynamicalMomentum_zero_div_fourVelocity {m_bare a : ℝ} {U : ℝ × ℝ → ℝ}
    {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z) {τ : ℝ} (hτ : 0 ≤ τ) :
    dynamicalMomentum m_bare a U z τ 0 / fourVelocity z τ 0 =
      dynamicalMassProper m_bare a U z τ :=
  dynamicalMomentum_div_fourVelocity (hz.2.2 τ hτ).1.ne'

end Worldline

/-! ### 3. Scalar Field Stress-Energy Tensor and Smooth Divergence Identity -/

section StressEnergy

/-- Algebraic stress-energy tensor `T_S^{μν}` computed from `(d0, d1) = (∂₀ U, ∂₁ U)`. -/
def scalarEnergyTensorFromGrad (d0 d1 : ℝ) (μ ν : Fin 2) : ℝ :=
  let dContra : Fin 2 → ℝ := ![d0, -d1]
  dContra μ * dContra ν - (1 / 2 : ℝ) * minkowski11 μ ν * (d0 ^ 2 - d1 ^ 2)

/-- Definitional unfolding of `scalarEnergyTensorFromGrad`. -/
theorem scalarEnergyTensorFromGrad_def (d0 d1 : ℝ) (μ ν : Fin 2) :
    scalarEnergyTensorFromGrad d0 d1 μ ν =
      let dContra : Fin 2 → ℝ := ![d0, -d1]
      dContra μ * dContra ν - (1 / 2 : ℝ) * minkowski11 μ ν * (d0 ^ 2 - d1 ^ 2) := rfl

@[simp, grind =] theorem scalarEnergyTensorFromGrad_zero_zero (d0 d1 : ℝ) :
    scalarEnergyTensorFromGrad d0 d1 0 0 = (d0 ^ 2 + d1 ^ 2) / 2 := by
  simp [scalarEnergyTensorFromGrad]; ring
@[simp, grind =] theorem scalarEnergyTensorFromGrad_one_one (d0 d1 : ℝ) :
    scalarEnergyTensorFromGrad d0 d1 1 1 = (d0 ^ 2 + d1 ^ 2) / 2 := by
  simp [scalarEnergyTensorFromGrad]; ring
@[simp, grind =] theorem scalarEnergyTensorFromGrad_zero_one (d0 d1 : ℝ) :
    scalarEnergyTensorFromGrad d0 d1 0 1 = -(d0 * d1) := by simp [scalarEnergyTensorFromGrad]
@[simp, grind =] theorem scalarEnergyTensorFromGrad_one_zero (d0 d1 : ℝ) :
    scalarEnergyTensorFromGrad d0 d1 1 0 = -(d0 * d1) := by
  simp [scalarEnergyTensorFromGrad]; ring

/-- Symmetry of `scalarEnergyTensorFromGrad`. -/
theorem scalarEnergyTensorFromGrad_symm (d0 d1 : ℝ) (μ ν : Fin 2) :
    scalarEnergyTensorFromGrad d0 d1 μ ν = scalarEnergyTensorFromGrad d0 d1 ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp

/-- Scalar field stress-energy tensor `T_S^{μν}(x)` at `x : ℝ × ℝ`. -/
def scalarEnergyTensor (U : ℝ × ℝ → ℝ) (μ ν : Fin 2) (x : ℝ × ℝ) : ℝ :=
  scalarEnergyTensorFromGrad (partialTime U x) (partialSpace U x) μ ν

/-- Definitional unfolding of `scalarEnergyTensor`. -/
theorem scalarEnergyTensor_def (U : ℝ × ℝ → ℝ) (μ ν : Fin 2) (x : ℝ × ℝ) :
    scalarEnergyTensor U μ ν x =
      scalarEnergyTensorFromGrad (partialTime U x) (partialSpace U x) μ ν := rfl

@[simp, grind =] theorem scalarEnergyTensor_zero_zero (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    scalarEnergyTensor U 0 0 x = ((partialTime U x) ^ 2 + (partialSpace U x) ^ 2) / 2 :=
  scalarEnergyTensorFromGrad_zero_zero _ _
@[simp, grind =] theorem scalarEnergyTensor_one_one (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    scalarEnergyTensor U 1 1 x = ((partialTime U x) ^ 2 + (partialSpace U x) ^ 2) / 2 :=
  scalarEnergyTensorFromGrad_one_one _ _
@[simp, grind =] theorem scalarEnergyTensor_zero_one (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    scalarEnergyTensor U 0 1 x = -(partialTime U x * partialSpace U x) :=
  scalarEnergyTensorFromGrad_zero_one _ _
@[simp, grind =] theorem scalarEnergyTensor_one_zero (U : ℝ × ℝ → ℝ) (x : ℝ × ℝ) :
    scalarEnergyTensor U 1 0 x = -(partialTime U x * partialSpace U x) :=
  scalarEnergyTensorFromGrad_one_zero _ _

/-- Symmetry of the scalar stress-energy tensor `T_S^{μν} = T_S^{νμ}`. -/
theorem scalarEnergyTensor_symm (U : ℝ × ℝ → ℝ) (μ ν : Fin 2) (x : ℝ × ℝ) :
    scalarEnergyTensor U μ ν x = scalarEnergyTensor U ν μ x :=
  scalarEnergyTensorFromGrad_symm _ _ μ ν

private lemma partialTime_eventuallyEq_fderiv {U : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hU : ContDiffAt ℝ 1 U x) : partialTime U =ᶠ[𝓝 x] fun z ↦ fderiv ℝ U z (1, 0) :=
  (hU.eventually (by simp)).mono fun z hz ↦
    ((hz.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt z.1
      ((hasDerivAt_id z.1).prodMk (hasDerivAt_const z.1 z.2))).deriv

private lemma partialSpace_eventuallyEq_fderiv {U : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hU : ContDiffAt ℝ 1 U x) : partialSpace U =ᶠ[𝓝 x] fun z ↦ fderiv ℝ U z (0, 1) :=
  (hU.eventually (by simp)).mono fun z hz ↦
    ((hz.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt z.2
      ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv

private lemma hasDerivAt_fderiv_eval {U : ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ} {x v : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 U x) (hev : g =ᶠ[𝓝 x] fun z ↦ fderiv ℝ U z v) :
    HasDerivAt (fun t ↦ g (t, x.2)) (fderiv ℝ (fderiv ℝ U) x (1, 0) v) x.1 ∧
      HasDerivAt (fun y ↦ g (x.1, y)) (fderiv ℝ (fderiv ℝ U) x (0, 1) v) x.2 := by
  have hfd : HasFDerivAt (fderiv ℝ U) (fderiv ℝ (fderiv ℝ U) x) x :=
    ((hU.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  have hg : HasFDerivAt g ((fderiv ℝ (fderiv ℝ U) x).flip v) x :=
    ((hfd.clm_apply (hasFDerivAt_const v x)).congr_of_eventuallyEq hev).congr_fderiv
      (ContinuousLinearMap.ext fun w ↦ by simp)
  have h1 := hg.comp_hasDerivAt x.1 ((hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2))
  have h2 := hg.comp_hasDerivAt x.2 ((hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2))
  exact ⟨by convert h1 using 1 <;> rfl, by convert h2 using 1 <;> rfl⟩

/-- Stress-energy divergence identity `∂_μ T_S^{μν} = (∂^ν U) □ U` at any `C^2` point. -/
theorem div_scalarEnergyTensor_eq {U : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 U x) (ν : Fin 2) :
    partialTime (scalarEnergyTensor U 0 ν) x + partialSpace (scalarEnergyTensor U 1 ν) x =
      gradContra11 U x ν * waveOp11 U x := by
  obtain ⟨h00, h10⟩ := hasDerivAt_fderiv_eval hU
    (partialTime_eventuallyEq_fderiv (hU.of_le (by norm_num)))
  obtain ⟨h01, h11⟩ := hasDerivAt_fderiv_eval hU
    (partialSpace_eventuallyEq_fderiv (hU.of_le (by norm_num)))
  have hsymm : fderiv ℝ (fderiv ℝ U) x (1, 0) (0, 1) = fderiv ℝ (fderiv ℝ U) x (0, 1) (1, 0) :=
    (hU.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)
  have hwave : waveOp11 U x =
      fderiv ℝ (fderiv ℝ U) x (1, 0) (1, 0) - fderiv ℝ (fderiv ℝ U) x (0, 1) (0, 1) := by
    rw [waveOp11_def, h00.deriv, h11.deriv]
  rcases (by omega : ν = 0 ∨ ν = 1) with rfl | rfl
  · have ht : HasDerivAt (fun t ↦ scalarEnergyTensor U 0 0 (t, x.2))
        ((2 * partialTime U x * fderiv ℝ (fderiv ℝ U) x (1, 0) (1, 0) +
          2 * partialSpace U x * fderiv ℝ (fderiv ℝ U) x (1, 0) (0, 1)) / 2) x.1 := by
      simp_rw [scalarEnergyTensor_zero_zero]
      exact (((h00.pow 2).add (h01.pow 2)).div_const 2).congr_deriv (by ring)
    have hs : HasDerivAt (fun y ↦ scalarEnergyTensor U 1 0 (x.1, y))
        (-(fderiv ℝ (fderiv ℝ U) x (0, 1) (1, 0) * partialSpace U x +
          partialTime U x * fderiv ℝ (fderiv ℝ U) x (0, 1) (0, 1))) x.2 := by
      simp_rw [scalarEnergyTensor_one_zero]; exact (h10.mul h11).neg
    rw [partialTime_def, partialSpace_def, ht.deriv, hs.deriv, hwave, gradContra11_zero, hsymm]
    ring
  · have ht : HasDerivAt (fun t ↦ scalarEnergyTensor U 0 1 (t, x.2))
        (-(fderiv ℝ (fderiv ℝ U) x (1, 0) (1, 0) * partialSpace U x +
          partialTime U x * fderiv ℝ (fderiv ℝ U) x (1, 0) (0, 1))) x.1 := by
      simp_rw [scalarEnergyTensor_zero_one]; exact (h00.mul h01).neg
    have hs : HasDerivAt (fun y ↦ scalarEnergyTensor U 1 1 (x.1, y))
        ((2 * partialTime U x * fderiv ℝ (fderiv ℝ U) x (0, 1) (1, 0) +
          2 * partialSpace U x * fderiv ℝ (fderiv ℝ U) x (0, 1) (0, 1)) / 2) x.2 := by
      simp_rw [scalarEnergyTensor_one_one]
      exact (((h10.pow 2).add (h11.pow 2)).div_const 2).congr_deriv (by ring)
    rw [partialTime_def, partialSpace_def, ht.deriv, hs.deriv, hwave, gradContra11_one, hsymm]
    ring

/-- Divergence-free scalar stress-energy tensor `∂_μ T_S^{μν} = 0` wherever `U` is `C^2` and
`□ U = 0`. -/
theorem div_scalarEnergyTensor_eq_zero_of_waveOp_zero {U : ℝ × ℝ → ℝ} {x : ℝ × ℝ}
    (hU : ContDiffAt ℝ 2 U x) (hw : waveOp11 U x = 0) (ν : Fin 2) :
    partialTime (scalarEnergyTensor U 0 ν) x + partialSpace (scalarEnergyTensor U 1 ν) x = 0 := by
  rw [div_scalarEnergyTensor_eq hU ν, hw, mul_zero]

end StressEnergy

/-! ### 4. World-Tube Flux, Distributional Conservation, Gauss–Green, and Force Law -/

section WorldTube

/-- Algebraic normal flux `∑ μ, n_μ T_S^{μν}` computed from gradient values `(d0, d1)`. -/
def normalScalarFluxFromGrad (u : Fin 2 → ℝ) (d0 d1 : ℝ) (ν : Fin 2) : ℝ :=
  ∑ μ : Fin 2, normalCovector u μ * scalarEnergyTensorFromGrad d0 d1 μ ν

/-- Definitional unfolding of `normalScalarFluxFromGrad`. -/
theorem normalScalarFluxFromGrad_def (u : Fin 2 → ℝ) (d0 d1 : ℝ) (ν : Fin 2) :
    normalScalarFluxFromGrad u d0 d1 ν =
      ∑ μ : Fin 2, normalCovector u μ * scalarEnergyTensorFromGrad d0 d1 μ ν := rfl

/-- Normal flux `n_μ(τ) T_S^{μν}(z⁰(τ), z¹(τ) + δ)` of `T_S` along an offset curve. -/
def normalScalarFlux (U : ℝ × ℝ → ℝ) (z : ℝ → ℝ × ℝ) (ν : Fin 2) (τ δ : ℝ) : ℝ :=
  ∑ μ : Fin 2,
    normalCovector (fourVelocity z τ) μ * scalarEnergyTensor U μ ν ((z τ).1, (z τ).2 + δ)

/-- Definitional unfolding of `normalScalarFlux`. -/
theorem normalScalarFlux_def (U : ℝ × ℝ → ℝ) (z : ℝ → ℝ × ℝ) (ν : Fin 2) (τ δ : ℝ) :
    normalScalarFlux U z ν τ δ =
      ∑ μ : Fin 2,
        normalCovector (fourVelocity z τ) μ * scalarEnergyTensor U μ ν ((z τ).1, (z τ).2 + δ) :=
  rfl

/-- Evaluation of `normalScalarFlux` via `normalScalarFluxFromGrad`. -/
theorem normalScalarFlux_eq_fromGrad (U : ℝ × ℝ → ℝ) (z : ℝ → ℝ × ℝ) (ν : Fin 2) (τ δ : ℝ) :
    normalScalarFlux U z ν τ δ =
      normalScalarFluxFromGrad (fourVelocity z τ)
        (partialTime U ((z τ).1, (z τ).2 + δ))
        (partialSpace U ((z τ).1, (z τ).2 + δ)) ν := rfl

/-- Total boundary flux `∫_{∂Ω} T_S^{μν} N_μ dS` of the scalar field on `Ω(τ₁, τ₂, ε)`. -/
def scalarTubeFlux (U : ℝ × ℝ → ℝ) (z : ℝ → ℝ × ℝ) (ν : Fin 2) (τ₁ τ₂ ε : ℝ) : ℝ :=
  (∫ x₁ in ((z τ₂).2 - ε)..((z τ₂).2 + ε), scalarEnergyTensor U 0 ν ((z τ₂).1, x₁)) -
    (∫ x₁ in ((z τ₁).2 - ε)..((z τ₁).2 + ε), scalarEnergyTensor U 0 ν ((z τ₁).1, x₁)) +
    ∫ τ in τ₁..τ₂, (normalScalarFlux U z ν τ ε - normalScalarFlux U z ν τ (-ε))

/-- Definitional unfolding of `scalarTubeFlux`. -/
theorem scalarTubeFlux_def (U : ℝ × ℝ → ℝ) (z : ℝ → ℝ × ℝ) (ν : Fin 2) (τ₁ τ₂ ε : ℝ) :
    scalarTubeFlux U z ν τ₁ τ₂ ε =
      (∫ x₁ in ((z τ₂).2 - ε)..((z τ₂).2 + ε), scalarEnergyTensor U 0 ν ((z τ₂).1, x₁)) -
        (∫ x₁ in ((z τ₁).2 - ε)..((z τ₁).2 + ε), scalarEnergyTensor U 0 ν ((z τ₁).1, x₁)) +
        ∫ τ in τ₁..τ₂, (normalScalarFlux U z ν τ ε - normalScalarFlux U z ν τ (-ε)) := rfl

/-- Net particle boundary flux `∫_{∂Ω} T_p^{μν} N_μ dS = p^ν(τ₂) - p^ν(τ₁)`. -/
def particleTubeFlux (p : ℝ → Fin 2 → ℝ) (ν : Fin 2) (τ₁ τ₂ : ℝ) : ℝ := p τ₂ ν - p τ₁ ν

/-- Definitional unfolding of `particleTubeFlux`. -/
theorem particleTubeFlux_def (p : ℝ → Fin 2 → ℝ) (ν : Fin 2) (τ₁ τ₂ : ℝ) :
    particleTubeFlux p ν τ₁ τ₂ = p τ₂ ν - p τ₁ ν := rfl

/-- Distributional pairing `-⟨∂_μ(T_S^{μν} + T_p^{μν}), φ⟩` against `φ : ℝ × ℝ → ℝ` on
`(0, ∞) × ℝ`. -/
def totalEnergyMomentumPairing (U : ℝ × ℝ → ℝ) (z : ℝ → ℝ × ℝ) (p : ℝ → Fin 2 → ℝ)
    (ν : Fin 2) (φ : ℝ × ℝ → ℝ) : ℝ :=
  (∫ x₀ in Ioi (0 : ℝ), ∫ x₁ : ℝ,
      (scalarEnergyTensor U 0 ν (x₀, x₁) * partialTime φ (x₀, x₁) +
        scalarEnergyTensor U 1 ν (x₀, x₁) * partialSpace φ (x₀, x₁))) +
    ∫ τ in Ioi (0 : ℝ), p τ ν * deriv (fun s ↦ φ (z s)) τ

/-- Definitional unfolding of `totalEnergyMomentumPairing`. -/
theorem totalEnergyMomentumPairing_def (U : ℝ × ℝ → ℝ) (z : ℝ → ℝ × ℝ) (p : ℝ → Fin 2 → ℝ)
    (ν : Fin 2) (φ : ℝ × ℝ → ℝ) :
    totalEnergyMomentumPairing U z p ν φ =
      (∫ x₀ in Ioi (0 : ℝ), ∫ x₁ : ℝ,
          (scalarEnergyTensor U 0 ν (x₀, x₁) * partialTime φ (x₀, x₁) +
            scalarEnergyTensor U 1 ν (x₀, x₁) * partialSpace φ (x₀, x₁))) +
        ∫ τ in Ioi (0 : ℝ), p τ ν * deriv (fun s ↦ φ (z s)) τ := rfl

/-- Integration by parts along the worldline in the particle distributional pairing for
`φ ∈ C_c^1((0, ∞) × ℝ)` and `p · ν ∈ C^1((0, ∞))`. -/
theorem totalEnergyMomentumPairing_ibp {z : ℝ → ℝ × ℝ} {p : ℝ → Fin 2 → ℝ} {ν : Fin 2}
    {φ : ℝ × ℝ → ℝ} (hz : IsProperTimeWorldline z)
    (hp : ContDiffOn ℝ 1 (fun s ↦ p s ν) (Ioi 0))
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ)
    (hpos : tsupport φ ⊆ Ioi 0 ×ˢ univ) :
    ∫ τ in Ioi (0 : ℝ), p τ ν * deriv (fun s ↦ φ (z s)) τ =
      -∫ τ in Ioi (0 : ℝ), deriv (fun s ↦ p s ν) τ * φ (z τ) := by
  by_cases hne : (tsupport φ).Nonempty
  · have hcomp1 : IsCompact (Prod.fst '' tsupport φ) := hsupp.image continuous_fst
    obtain ⟨c, ⟨xc, hxc, rfl⟩, hcmin⟩ :=
      hcomp1.exists_isMinOn (hne.image Prod.fst) continuousOn_id
    obtain ⟨d, _, hdmax⟩ := hcomp1.exists_isMaxOn (hne.image Prod.fst) continuousOn_id
    have hc : 0 < xc.1 := (hpos hxc).1
    obtain ⟨a, ha, ha_lt⟩ := Metric.continuousAt_iff.mp
      (hz.1.continuous.fst.continuousAt (x := 0)) (xc.1 / 2) (half_pos hc)
    let A : ℝ := a / 2
    let B : ℝ := max a d + 1
    have hA : 0 < A := half_pos ha
    have hAB : A ≤ B := by dsimp [A, B]; linarith [le_max_left a d]
    have hvanish : ∀ τ ∈ Ioi (0 : ℝ) \ Ioo A B, (fun s ↦ φ (z s)) =ᶠ[𝓝 τ] 0 := fun τ hτ ↦ by
      have hnot : z τ ∉ tsupport φ := fun hmem ↦ by
        have hz_ge : (z τ).1 ≤ d := hdmax (mem_image_of_mem Prod.fst hmem)
        have hz_le : xc.1 ≤ (z τ).1 := hcmin (mem_image_of_mem Prod.fst hmem)
        rcases (by by_contra h; push Not at h; exact hτ.2 h : τ ≤ A ∨ B ≤ τ) with hle | hge
        · have hz_lt := ha_lt (by
            rw [Real.dist_eq, sub_zero, abs_of_pos hτ.1]; dsimp [A] at hle; linarith)
          rw [Real.dist_eq, hz.2.1, sub_zero] at hz_lt; linarith [le_abs_self (z τ).1]
        · have hzt := le_worldline_fst hz hτ.1.le
          have hdB : d < B := lt_of_le_of_lt (le_max_right a d) (lt_add_one _)
          linarith
      exact Filter.eventually_of_mem
        ((isClosed_tsupport φ).isOpen_compl.preimage hz.1.continuous |>.mem_nhds hnot)
        fun s hs ↦ image_eq_zero_of_notMem_tsupport hs
    have hzero_val : ∀ τ ∈ Ioi (0 : ℝ) \ Icc A B,
        φ (z τ) = 0 ∧ deriv (fun s ↦ φ (z s)) τ = 0 := fun τ hτ ↦ by
      have hev := hvanish τ ⟨hτ.1, fun h ↦ hτ.2 (Ioo_subset_Icc_self h)⟩
      exact ⟨hev.eq_of_nhds, by simpa using hev.deriv_eq⟩
    have hsub : Icc A B ⊆ Ioi (0 : ℝ) := fun τ hτ ↦ hA.trans_le hτ.1
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub
          (fun τ hτ ↦ by rw [(hzero_val τ hτ).2, mul_zero]),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAB,
        setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi hsub
          (fun τ hτ ↦ by rw [(hzero_val τ hτ).1, mul_zero]),
        integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hAB]
    have hφz : ContDiff ℝ 1 (fun s ↦ φ (z s)) := hφ.comp hz.1
    have hp'_int : IntervalIntegrable (deriv (fun s ↦ p s ν)) volume A B :=
      ((((hp.continuousOn_fderiv_of_isOpen isOpen_Ioi le_rfl).clm_apply continuousOn_const).mono
        hsub).congr fun s _ ↦ (fderiv_apply_one_eq_deriv).symm).intervalIntegrable_of_Icc hAB
    have hφz'_int : IntervalIntegrable (deriv (fun s ↦ φ (z s))) volume A B :=
      (((hφz.continuous_fderiv one_ne_zero).clm_apply continuous_const).congr fun s ↦
        fderiv_apply_one_eq_deriv).intervalIntegrable A B
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun τ hτ ↦ ((hp.differentiableOn one_ne_zero τ (hsub (uIcc_of_le hAB ▸ hτ))).differentiableAt
        (isOpen_Ioi.mem_nhds (hsub (uIcc_of_le hAB ▸ hτ)))).hasDerivAt)
      (fun τ _ ↦ (hφz.differentiable one_ne_zero τ).hasDerivAt) hp'_int hφz'_int,
      (hvanish A ⟨hA, fun h ↦ h.1.false⟩).eq_of_nhds,
      (hvanish B ⟨hA.trans_le hAB, fun h ↦ h.2.false⟩).eq_of_nhds]
    simp
  · have hzero : ∀ x, φ x = 0 := fun x ↦ by
      by_contra hx; exact hne ⟨x, subset_tsupport φ hx⟩
    simp [hzero]

/-- Weak tubular energy-momentum conservation: the net particle and scalar boundary fluxes vanish
around every world-tube `Ω(τ₁, τ₂, ε)`. -/
def HasTubularEnergyMomentumConservation (U : ℝ × ℝ → ℝ) (z : ℝ → ℝ × ℝ)
    (p : ℝ → Fin 2 → ℝ) (ν : Fin 2) : Prop :=
  ∀ τ₁ τ₂ ε : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → 0 < ε →
    (p τ₂ ν - p τ₁ ν) + scalarTubeFlux U z ν τ₁ τ₂ ε = 0

/-- Definitional unfolding of `HasTubularEnergyMomentumConservation`. -/
theorem hasTubularEnergyMomentumConservation_iff (U : ℝ × ℝ → ℝ) (z : ℝ → ℝ × ℝ)
    (p : ℝ → Fin 2 → ℝ) (ν : Fin 2) :
    HasTubularEnergyMomentumConservation U z p ν ↔
      ∀ τ₁ τ₂ ε : ℝ, 0 ≤ τ₁ → τ₁ ≤ τ₂ → 0 < ε →
        (p τ₂ ν - p τ₁ ν) + scalarTubeFlux U z ν τ₁ τ₂ ε = 0 :=
  Iff.rfl

private lemma hasDerivAt_endpoint_intervalIntegral {G : ℝ → ℝ → ℝ} {c : ℝ → ℝ}
    {τ₀ c' A B : ℝ} (hGc : ContinuousAt (Function.uncurry G) (τ₀, c τ₀)) (hc0 : c τ₀ ∈ Ioo A B)
    (hG_int : ∀ᶠ τ in 𝓝 τ₀, ContinuousOn (G τ) (Icc A B)) (hc : HasDerivAt c c' τ₀) :
    HasDerivAt (fun τ ↦ ∫ x in (c τ₀)..(c τ), G τ x) (c' * G τ₀ (c τ₀)) τ₀ := by
  rw [hasDerivAt_iff_isLittleO]
  have hdiff : (fun τ ↦ (∫ x in (c τ₀)..(c τ), G τ x) - (∫ x in (c τ₀)..(c τ₀), G τ₀ x) -
      (τ - τ₀) • (c' * G τ₀ (c τ₀))) =ᶠ[𝓝 τ₀]
      fun τ ↦ (c τ - c τ₀ - (τ - τ₀) • c') * G τ₀ (c τ₀) +
        ∫ x in (c τ₀)..(c τ), (G τ x - G τ₀ (c τ₀)) := by
    filter_upwards [hG_int, hc.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hc0)] with τ hGτ hcτ
    have hint1 : IntervalIntegrable (G τ) volume (c τ₀) (c τ) :=
      (hGτ.mono (uIcc_subset_Icc (Ioo_subset_Icc_self hc0)
        (Ioo_subset_Icc_self hcτ))).intervalIntegrable
    rw [intervalIntegral.integral_same, sub_zero, intervalIntegral.integral_sub hint1
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]; ring
  have hterm1 : (fun τ ↦ (c τ - c τ₀ - (τ - τ₀) • c') * G τ₀ (c τ₀)) =o[𝓝 τ₀] fun τ ↦ τ - τ₀ :=
    ((hasDerivAt_iff_isLittleO.mp hc).const_mul_left (G τ₀ (c τ₀))).congr_left fun _ ↦ mul_comm _ _
  have hterm2 : (fun τ ↦ ∫ x in (c τ₀)..(c τ), (G τ x - G τ₀ (c τ₀))) =o[𝓝 τ₀] fun τ ↦ τ - τ₀ := by
    rw [Asymptotics.isLittleO_iff]
    intro ε hε
    let K : ℝ := |c'| + 1
    have hK : 0 < K := by positivity
    obtain ⟨δ, hδ, hGδ⟩ := Metric.continuousAt_iff.mp hGc (ε / K) (div_pos hε hK)
    have hτδ : ∀ᶠ τ in 𝓝 τ₀, |τ - τ₀| < δ :=
      Filter.Eventually.mono (Metric.ball_mem_nhds τ₀ hδ) fun τ hτ ↦ by
        simpa [Real.dist_eq] using hτ
    have hcδ : ∀ᶠ τ in 𝓝 τ₀, |c τ - c τ₀| < δ :=
      Filter.Eventually.mono (hc.continuousAt (Metric.ball_mem_nhds (c τ₀) hδ)) fun τ hτ ↦ by
        simpa [Real.dist_eq] using hτ
    have hc_lip : ∀ᶠ τ in 𝓝 τ₀, |c τ - c τ₀| ≤ K * |τ - τ₀| := by
      filter_upwards [Asymptotics.isLittleO_iff.mp (hasDerivAt_iff_isLittleO.mp hc) one_pos]
        with τ hτ
      rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, one_mul] at hτ
      have htri := abs_add_le (c τ - c τ₀ - (τ - τ₀) * c') ((τ - τ₀) * c')
      rw [sub_add_cancel, abs_mul, mul_comm |τ - τ₀| |c'|] at htri; dsimp [K]; linarith
    filter_upwards [hτδ, hcδ, hc_lip] with τ h1 h2 h3
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    have hbd : ∀ x ∈ uIoc (c τ₀) (c τ), ‖G τ x - G τ₀ (c τ₀)‖ ≤ ε / K := fun x hx ↦ by
      have hx' := uIoc_subset_uIcc hx
      have hx_dist : |x - c τ₀| ≤ |c τ - c τ₀| := by
        rcases le_total (c τ₀) (c τ) with hle | hle
        · rw [uIcc_of_le hle] at hx'
          rw [abs_of_nonneg (sub_nonneg.mpr hx'.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hx'.2]
        · rw [uIcc_comm, uIcc_of_le hle] at hx'
          rw [abs_sub_comm, abs_sub_comm (c τ), abs_of_nonneg (sub_nonneg.mpr hx'.2),
            abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hx'.1]
      have hdist : dist (τ, x) (τ₀, c τ₀) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by simpa [Real.dist_eq] using h1,
          by simpa [Real.dist_eq] using hx_dist.trans_lt h2⟩
      simpa [Real.dist_eq] using (hGδ hdist).le
    calc |∫ x in (c τ₀)..(c τ), (G τ x - G τ₀ (c τ₀))|
        ≤ (ε / K) * |c τ - c τ₀| := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ ≤ (ε / K) * (K * |τ - τ₀|) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = ε * |τ - τ₀| := by field_simp [hK.ne']
  exact (hterm1.add hterm2).congr' hdiff.symm EventuallyEq.rfl

private lemma hasDerivAt_moving_intervalIntegral {G : ℝ → ℝ → ℝ} {a b : ℝ → ℝ}
    {τ₀ a' b' r : ℝ} (hr : 0 < r)
    (hG_cont : ContinuousOn (Function.uncurry G) (closedBall τ₀ r ×ˢ Icc (a τ₀ - r) (b τ₀ + r)))
    (hGt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ G τ p.2) p.1)
      (closedBall τ₀ r ×ˢ Icc (a τ₀ - r) (b τ₀ + r)))
    (hG_deriv : ∀ τ ∈ closedBall τ₀ r, ∀ x ∈ Icc (a τ₀ - r) (b τ₀ + r),
      DifferentiableAt ℝ (fun s ↦ G s x) τ)
    (hab0 : a τ₀ ≤ b τ₀) (ha : HasDerivAt a a' τ₀) (hb : HasDerivAt b b' τ₀) :
    HasDerivAt (fun τ ↦ ∫ x in (a τ)..(b τ), G τ x)
      (b' * G τ₀ (b τ₀) - a' * G τ₀ (a τ₀) +
        ∫ x in (a τ₀)..(b τ₀), deriv (fun τ ↦ G τ x) τ₀) τ₀ := by
  let A : ℝ := a τ₀ - r
  let B : ℝ := b τ₀ + r
  have ha0 : a τ₀ ∈ Ioo A B := ⟨by linarith, by linarith⟩
  have hb0 : b τ₀ ∈ Ioo A B := ⟨by linarith, by linarith⟩
  have hsub_open : ball τ₀ r ×ˢ Ioo A B ⊆ closedBall τ₀ r ×ˢ Icc A B :=
    prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  have hG_slice : ∀ᶠ τ in 𝓝 τ₀, ContinuousOn (G τ) (Icc A B) :=
    Filter.Eventually.mono (closedBall_mem_nhds τ₀ hr) fun τ hτ ↦
      hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦ ⟨hτ, hx⟩
  have h1 : HasDerivAt (fun τ ↦ ∫ x in (a τ₀)..(b τ₀), G τ x)
      (∫ x in (a τ₀)..(b τ₀), deriv (fun s ↦ G s x) τ₀) τ₀ := by
    have hsub_ab : Icc (a τ₀) (b τ₀) ⊆ Icc A B := Icc_subset_Icc (by linarith) (by linarith)
    obtain ⟨p₀, _, hp₀⟩ := ((isCompact_closedBall τ₀ r).prod isCompact_Icc).exists_isMaxOn
      ⟨(τ₀, a τ₀), mem_closedBall_self hr.le, ⟨le_rfl, hab0⟩⟩
      (continuous_norm.comp_continuousOn (hGt_cont.mono (prod_mono Subset.rfl hsub_ab)))
    set M : ℝ := ‖deriv (fun s ↦ G s p₀.2) p₀.1‖
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := G) (F' := fun τ x ↦ deriv (fun s ↦ G s x) τ) (bound := fun _ ↦ M)
      (closedBall_mem_nhds τ₀ hr) ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
    · filter_upwards [closedBall_mem_nhds τ₀ hr] with τ hτ
      exact ((hG_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun x hx ↦ ⟨hτ, hsub_ab hx⟩).mono
        (uIoc_subset_uIcc.trans (uIcc_of_le hab0).subset)).aestronglyMeasurable measurableSet_uIoc
    · exact (hG_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦
        ⟨mem_closedBall_self hr.le, hsub_ab hx⟩).intervalIntegrable_of_Icc hab0
    · exact ((hGt_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦
        ⟨mem_closedBall_self hr.le, hsub_ab hx⟩).mono
        (uIoc_subset_uIcc.trans (uIcc_of_le hab0).subset)).aestronglyMeasurable measurableSet_uIoc
    · exact Eventually.of_forall fun x hx τ hτ ↦
        isMaxOn_iff.mp hp₀ (τ, x) ⟨hτ, uIcc_of_le hab0 ▸ uIoc_subset_uIcc hx⟩
    · exact Eventually.of_forall fun x hx τ hτ ↦
        (hG_deriv τ hτ x (hsub_ab (uIcc_of_le hab0 ▸ uIoc_subset_uIcc hx))).hasDerivAt
  have h2 := hasDerivAt_endpoint_intervalIntegral ((hG_cont.mono hsub_open).continuousAt
    ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨mem_ball_self hr, hb0⟩)) hb0 hG_slice hb
  have h3 := hasDerivAt_endpoint_intervalIntegral ((hG_cont.mono hsub_open).continuousAt
    ((isOpen_ball.prod isOpen_Ioo).mem_nhds ⟨mem_ball_self hr, ha0⟩)) ha0 hG_slice ha
  have heq : (fun τ ↦ ∫ x in (a τ)..(b τ), G τ x) =ᶠ[𝓝 τ₀]
      fun τ ↦ (∫ x in (a τ₀)..(b τ₀), G τ x) + (∫ x in (b τ₀)..(b τ), G τ x) -
        ∫ x in (a τ₀)..(a τ), G τ x := by
    filter_upwards [hG_slice, ha.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ha0),
      hb.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds hb0)] with τ hGτ haτ hbτ
    have hint : ∀ u v, u ∈ Icc A B → v ∈ Icc A B → IntervalIntegrable (G τ) volume u v :=
      fun u v hu hv ↦ (hGτ.mono (uIcc_subset_Icc hu hv)).intervalIntegrable
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hint _ _ (Ioo_subset_Icc_self haτ) (Ioo_subset_Icc_self ha0))
      (hint _ _ (Ioo_subset_Icc_self ha0) (Ioo_subset_Icc_self hb0))
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hint _ _ (Ioo_subset_Icc_self haτ) (Ioo_subset_Icc_self hb0))
      (hint _ _ (Ioo_subset_Icc_self hb0) (Ioo_subset_Icc_self hbτ))
    rw [intervalIntegral.integral_symm (a τ₀) (a τ)] at hadd1; linarith
  exact ((h1.add h2).sub h3).congr_of_eventuallyEq heq |>.congr_deriv (by ring)

/-- 1+1 Gauss–Green divergence balance on a one-sided strip bounded by `x¹ = z¹(τ) + δ₁` and
`x¹ = z¹(τ) + δ₂` (`δ₁ ≤ δ₂`) for any `C^1` flux `(F0, F1)` with `∂₀ F0 + ∂₁ F1 = 0`. -/
theorem stripBoundaryFlux_eq_zero_of_div_eq_zero {z : ℝ → ℝ × ℝ} {F0 F1 : ℝ × ℝ → ℝ}
    {W : Set (ℝ × ℝ)} {τ₁ τ₂ δ₁ δ₂ : ℝ} (hz : IsProperTimeWorldline z)
    (hτ₁₂ : τ₁ ≤ τ₂) (hδ : δ₁ ≤ δ₂) (hW : IsOpen W)
    (hstrip : ∀ τ ∈ Icc τ₁ τ₂, ∀ x ∈ Icc ((z τ).2 + δ₁) ((z τ).2 + δ₂), ((z τ).1, x) ∈ W)
    (hF0 : ContDiffOn ℝ 1 F0 W) (hF1 : ContDiffOn ℝ 1 F1 W)
    (hdiv : ∀ τ ∈ Icc τ₁ τ₂, ∀ x ∈ Icc ((z τ).2 + δ₁) ((z τ).2 + δ₂),
      partialTime F0 ((z τ).1, x) + partialSpace F1 ((z τ).1, x) = 0) :
    (∫ x₁ in ((z τ₂).2 + δ₁)..((z τ₂).2 + δ₂), F0 ((z τ₂).1, x₁)) -
      (∫ x₁ in ((z τ₁).2 + δ₁)..((z τ₁).2 + δ₂), F0 ((z τ₁).1, x₁)) +
      ∫ τ in τ₁..τ₂,
        ((normalCovector (fourVelocity z τ) 0 * F0 ((z τ).1, (z τ).2 + δ₂) +
            normalCovector (fourVelocity z τ) 1 * F1 ((z τ).1, (z τ).2 + δ₂)) -
          (normalCovector (fourVelocity z τ) 0 * F0 ((z τ).1, (z τ).2 + δ₁) +
            normalCovector (fourVelocity z τ) 1 * F1 ((z τ).1, (z τ).2 + δ₁))) = 0 := by
  let a : ℝ → ℝ := fun τ ↦ (z τ).2 + δ₁
  let b : ℝ → ℝ := fun τ ↦ (z τ).2 + δ₂
  let G : ℝ → ℝ → ℝ := fun τ x ↦ F0 ((z τ).1, x)
  let g : ℝ → ℝ := fun τ ↦
    -((normalCovector (fourVelocity z τ) 0 * F0 ((z τ).1, (z τ).2 + δ₂) +
        normalCovector (fourVelocity z τ) 1 * F1 ((z τ).1, (z τ).2 + δ₂)) -
      (normalCovector (fourVelocity z τ) 0 * F0 ((z τ).1, (z τ).2 + δ₁) +
        normalCovector (fourVelocity z τ) 1 * F1 ((z τ).1, (z τ).2 + δ₁)))
  have hF0_pt : ContinuousOn (partialTime F0) W := by
    have hfd : ContinuousOn (fun p : ℝ × ℝ ↦ fderiv ℝ F0 p ((1 : ℝ), (0 : ℝ))) W :=
      (hF0.continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const
    refine hfd.congr fun p hp ↦ ?_
    have hd := (hF0.differentiableOn one_ne_zero p hp).differentiableAt (hW.mem_nhds hp)
    exact (hd.hasFDerivAt.comp_hasDerivAt p.1
      ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  have hdz0 : Continuous fun τ ↦ (deriv z τ).1 :=
    ((hz.1.continuous_fderiv one_ne_zero).clm_apply continuous_const).fst.congr fun τ ↦
      congrArg Prod.fst fderiv_apply_one_eq_deriv
  have hdz1 : Continuous fun τ ↦ (deriv z τ).2 :=
    ((hz.1.continuous_fderiv one_ne_zero).clm_apply continuous_const).snd.congr fun τ ↦
      congrArg Prod.snd fderiv_apply_one_eq_deriv
  have hM_deriv : ∀ τ₀ ∈ Icc τ₁ τ₂, HasDerivAt (fun τ ↦ ∫ x in (a τ)..(b τ), G τ x) (g τ₀) τ₀ :=
    fun τ₀ hτ₀ ↦ by
      have hK : ({(z τ₀).1} : Set ℝ) ×ˢ Icc (a τ₀) (b τ₀) ⊆ W := by
        rintro ⟨t, x⟩ ⟨ht, hx⟩; dsimp only at ht hx
        rw [mem_singleton_iff.mp ht]; exact hstrip τ₀ hτ₀ x hx
      obtain ⟨u, v, huo, hvo, hu, hv, huv⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_Icc hW hK
      obtain ⟨r₁, hr₁, hball_u⟩ := Metric.isOpen_iff.mp
        (huo.preimage hz.1.continuous.fst) τ₀ (hu rfl)
      obtain ⟨r₂, hr₂, hv_thick⟩ := isCompact_Icc.exists_cthickening_subset_open hvo hv
      let r : ℝ := min (r₁ / 2) r₂
      have hr : 0 < r := lt_min (half_pos hr₁) hr₂
      have hab₀ : a τ₀ ≤ b τ₀ := by dsimp [a, b]; linarith
      have hmap : MapsTo (fun p : ℝ × ℝ ↦ ((z p.1).1, p.2))
          (closedBall τ₀ r ×ˢ Icc (a τ₀ - r) (b τ₀ + r)) W := by
        rintro ⟨τ, x⟩ ⟨hτ, hx⟩; dsimp only
        refine huv ⟨hball_u (lt_of_le_of_lt (mem_closedBall.mp hτ)
          (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr₁))), hv_thick ?_⟩
        change x ∈ cthickening r₂ (Icc (a τ₀) (b τ₀))
        let x₀ : ℝ := max (a τ₀) (min (b τ₀) x)
        refine Metric.mem_cthickening_of_dist_le x x₀ r₂ (Icc (a τ₀) (b τ₀))
          ⟨le_max_left _ _, max_le hab₀ (min_le_left _ _)⟩
          (le_trans ?_ (min_le_right (r₁ / 2) r₂))
        rw [Real.dist_eq]
        rcases le_total x (a τ₀) with hxa | hax
        · simp [x₀, min_eq_right (hxa.trans hab₀), max_eq_left hxa,
            abs_of_nonpos (sub_nonpos.mpr hxa)]
          linarith [hx.1]
        · rcases le_total x (b τ₀) with hxb | hbx
          · simp only [x₀, min_eq_right hxb, max_eq_right hax, sub_self, abs_zero]; exact hr.le
          · simp [x₀, min_eq_left hbx, max_eq_right hab₀, abs_of_nonneg (sub_nonneg.mpr hbx)]
            linarith [hx.2]
      have hG_cont : ContinuousOn (Function.uncurry G)
          (closedBall τ₀ r ×ˢ Icc (a τ₀ - r) (b τ₀ + r)) :=
        hF0.continuousOn.comp
          ((hz.1.continuous.fst.comp continuous_fst).prodMk continuous_snd).continuousOn hmap
      have hG_deriv_eq : ∀ p ∈ closedBall τ₀ r ×ˢ Icc (a τ₀ - r) (b τ₀ + r),
          HasDerivAt (fun s ↦ G s p.2)
            ((deriv z p.1).1 * partialTime F0 ((z p.1).1, p.2)) p.1 := by
        rintro ⟨τ, x⟩ hp; dsimp only
        have hpW : ((z τ).1, x) ∈ W := hmap hp
        have ht := ((hF0.differentiableOn one_ne_zero _ hpW).differentiableAt
          (hW.mem_nhds hpW)).hasFDerivAt.comp_hasDerivAt (z τ).1
          ((hasDerivAt_id (z τ).1).prodMk (hasDerivAt_const (z τ).1 x))
        have hpt_eq : partialTime F0 ((z τ).1, x) = fderiv ℝ F0 ((z τ).1, x) (1, 0) := ht.deriv
        have hstep := (ht.comp τ (hasDerivAt_worldline_fst hz τ)).congr_deriv
          (show (fderiv ℝ F0 ((z τ).1, x)) (1, 0) * (deriv z τ).1 =
            (deriv z τ).1 * partialTime F0 ((z τ).1, x) by rw [hpt_eq, mul_comm])
        exact hstep
      have hGt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ G τ p.2) p.1)
          (closedBall τ₀ r ×ˢ Icc (a τ₀ - r) (b τ₀ + r)) :=
        ((hdz0.comp continuous_fst).continuousOn.mul (hF0_pt.comp
          ((hz.1.continuous.fst.comp continuous_fst).prodMk continuous_snd).continuousOn
            hmap)).congr fun p hp ↦ (hG_deriv_eq p hp).deriv
      have hmov := hasDerivAt_moving_intervalIntegral hr hG_cont hGt_cont
        (fun τ hτ x hx ↦ (hG_deriv_eq (τ, x) ⟨hτ, hx⟩).differentiableAt) hab₀
        ((hasDerivAt_worldline_snd hz τ₀).add_const δ₁)
        ((hasDerivAt_worldline_snd hz τ₀).add_const δ₂)
      have hftc : (∫ x in (a τ₀)..(b τ₀), deriv (fun τ ↦ G τ x) τ₀) =
          -((deriv z τ₀).1 * (F1 ((z τ₀).1, b τ₀) - F1 ((z τ₀).1, a τ₀))) := by
        have hderiv_F1 : ∀ x ∈ [[a τ₀, b τ₀]],
            HasDerivAt (fun y ↦ -(deriv z τ₀).1 * F1 ((z τ₀).1, y))
              (deriv (fun τ ↦ G τ x) τ₀) x := fun x hx ↦ by
          have hx' : x ∈ Icc (a τ₀) (b τ₀) := uIcc_of_le hab₀ ▸ hx
          have hF1_x := ((hF1.differentiableOn one_ne_zero _ (hstrip τ₀ hτ₀ x hx')).differentiableAt
            (hW.mem_nhds (hstrip τ₀ hτ₀ x hx'))).hasFDerivAt.comp_hasDerivAt x
            ((hasDerivAt_const x (z τ₀).1).prodMk (hasDerivAt_id x))
          have hps_eq : partialSpace F1 ((z τ₀).1, x) = fderiv ℝ F1 ((z τ₀).1, x) (0, 1) :=
            hF1_x.deriv
          have hG_x : deriv (fun τ ↦ G τ x) τ₀ = (deriv z τ₀).1 * partialTime F0 ((z τ₀).1, x) :=
            (hG_deriv_eq (τ₀, x) ⟨mem_closedBall_self hr.le,
              (Icc_subset_Icc (by linarith) (by linarith)) hx'⟩).deriv
          refine (hF1_x.const_mul (-(deriv z τ₀).1)).congr_deriv ?_
          rw [hG_x, ← hps_eq]; linear_combination -(deriv z τ₀).1 * hdiv τ₀ hτ₀ x hx'
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_F1
          ((hGt_cont.comp (continuousOn_const.prodMk continuousOn_id) fun x hx ↦
            ⟨mem_closedBall_self hr.le, (Icc_subset_Icc (by linarith) (by linarith)) hx⟩
            ).intervalIntegrable_of_Icc hab₀)]; ring
      refine hmov.congr_deriv ?_; rw [hftc]; dsimp [g, G, a, b, normalCovector, fourVelocity]; ring
  have hg_cont : ContinuousOn g (Icc τ₁ τ₂) := by
    have hz_add : ∀ δ, Continuous fun τ : ℝ ↦ ((z τ).1, (z τ).2 + δ) := fun _ ↦
      hz.1.continuous.fst.prodMk (hz.1.continuous.snd.add continuous_const)
    dsimp [g, normalCovector, fourVelocity]
    exact (((hdz1.neg.continuousOn.mul (hF0.continuousOn.comp (hz_add δ₂).continuousOn
        fun τ hτ ↦ hstrip τ hτ _ ⟨by linarith, le_rfl⟩)).add
      (hdz0.continuousOn.mul (hF1.continuousOn.comp (hz_add δ₂).continuousOn
        fun τ hτ ↦ hstrip τ hτ _ ⟨by linarith, le_rfl⟩))).sub
      ((hdz1.neg.continuousOn.mul (hF0.continuousOn.comp (hz_add δ₁).continuousOn
        fun τ hτ ↦ hstrip τ hτ _ ⟨le_rfl, by linarith⟩)).add
      (hdz0.continuousOn.mul (hF1.continuousOn.comp (hz_add δ₁).continuousOn
        fun τ hτ ↦ hstrip τ hτ _ ⟨le_rfl, by linarith⟩)))).neg
  have hftc_M := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ hτ ↦ hM_deriv τ (uIcc_of_le hτ₁₂ ▸ hτ)) (hg_cont.intervalIntegrable_of_Icc hτ₁₂)
  have hneg : ∫ τ in τ₁..τ₂, g τ = -∫ τ in τ₁..τ₂, (-g τ) := by
    rw [← intervalIntegral.integral_neg]; congr 1; ext τ; ring
  have hM_diff : (∫ x in (a τ₂)..(b τ₂), G τ₂ x) - (∫ x in (a τ₁)..(b τ₁), G τ₁ x) +
      ∫ τ in τ₁..τ₂, (-g τ) = 0 := by rw [← hftc_M, hneg]; ring
  simpa [G, a, b, g] using hM_diff

/-- Independence of `scalarTubeFlux` on the tube radius `ε` when `U` is `C^2` and satisfies
`□ U = 0` on `{ε₁ ≤ |x¹ - z¹(τ)| ≤ ε₂}`, assuming inner cap integrability at `τ₁` and `τ₂`. -/
theorem scalarTubeFlux_eq_of_waveOp_zero {U : ℝ × ℝ → ℝ} {z : ℝ → ℝ × ℝ} {W : Set (ℝ × ℝ)}
    {ν : Fin 2} {τ₁ τ₂ ε₁ ε₂ : ℝ} (hz : IsProperTimeWorldline z)
    (hτ₁₂ : τ₁ ≤ τ₂) (hε₁ : 0 < ε₁) (hε₁₂ : ε₁ ≤ ε₂) (hW : IsOpen W)
    (hsub : ∀ τ ∈ Icc τ₁ τ₂, ∀ x₁ : ℝ,
      ε₁ ≤ |x₁ - (z τ).2| → |x₁ - (z τ).2| ≤ ε₂ → ((z τ).1, x₁) ∈ W)
    (hU : ContDiffOn ℝ 2 U W)
    (hw : ∀ τ ∈ Icc τ₁ τ₂, ∀ x₁ : ℝ,
      ε₁ ≤ |x₁ - (z τ).2| → |x₁ - (z τ).2| ≤ ε₂ → waveOp11 U ((z τ).1, x₁) = 0)
    (hcap₁ : IntervalIntegrable (fun x₁ ↦ scalarEnergyTensor U 0 ν ((z τ₁).1, x₁)) volume
      ((z τ₁).2 - ε₁) ((z τ₁).2 + ε₁))
    (hcap₂ : IntervalIntegrable (fun x₁ ↦ scalarEnergyTensor U 0 ν ((z τ₂).1, x₁)) volume
      ((z τ₂).2 - ε₁) ((z τ₂).2 + ε₁)) :
    scalarTubeFlux U z ν τ₁ τ₂ ε₁ = scalarTubeFlux U z ν τ₁ τ₂ ε₂ := by
  have hpt : ContDiffOn ℝ 1 (partialTime U) W := fun x hx ↦
    ((hU.contDiffAt (hW.mem_nhds hx) |>.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
      |>.congr_of_eventuallyEq (partialTime_eventuallyEq_fderiv
        ((hU.contDiffAt (hW.mem_nhds hx)).of_le (by norm_num)))).contDiffWithinAt
  have hps : ContDiffOn ℝ 1 (partialSpace U) W := fun x hx ↦
    ((hU.contDiffAt (hW.mem_nhds hx) |>.fderiv_right (m := 1) le_rfl).clm_apply contDiffAt_const
      |>.congr_of_eventuallyEq (partialSpace_eventuallyEq_fderiv
        ((hU.contDiffAt (hW.mem_nhds hx)).of_le (by norm_num)))).contDiffWithinAt
  have hT : ∀ μ : Fin 2, ContDiffOn ℝ 1 (scalarEnergyTensor U μ ν) W := fun μ ↦ by
    rcases (by omega : μ = 0 ∨ μ = 1) with rfl | rfl <;>
      rcases (by omega : ν = 0 ∨ ν = 1) with rfl | rfl
    · rw [show scalarEnergyTensor U 0 0 =
          fun x ↦ ((partialTime U x) ^ 2 + (partialSpace U x) ^ 2) / 2
        from funext (scalarEnergyTensor_zero_zero U)]
      exact ((hpt.pow 2).add (hps.pow 2)).div_const 2
    · rw [show scalarEnergyTensor U 0 1 = fun x ↦ -(partialTime U x * partialSpace U x) from
        funext (scalarEnergyTensor_zero_one U)]
      exact (hpt.mul hps).neg
    · rw [show scalarEnergyTensor U 1 0 = fun x ↦ -(partialTime U x * partialSpace U x) from
        funext (scalarEnergyTensor_one_zero U)]
      exact (hpt.mul hps).neg
    · rw [show scalarEnergyTensor U 1 1 =
          fun x ↦ ((partialTime U x) ^ 2 + (partialSpace U x) ^ 2) / 2
        from funext (scalarEnergyTensor_one_one U)]
      exact ((hpt.pow 2).add (hps.pow 2)).div_const 2
  have hstripR : ∀ τ ∈ Icc τ₁ τ₂, ∀ x ∈ Icc ((z τ).2 + ε₁) ((z τ).2 + ε₂), ((z τ).1, x) ∈ W :=
    fun τ hτ x hx ↦ hsub τ hτ x
      (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1])
      (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])
  have hstripL : ∀ τ ∈ Icc τ₁ τ₂, ∀ x ∈ Icc ((z τ).2 + (-ε₂)) ((z τ).2 + (-ε₁)),
      ((z τ).1, x) ∈ W := fun τ hτ x hx ↦ hsub τ hτ x
    (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]; linarith [hx.2])
    (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]; linarith [hx.1])
  have hGR := stripBoundaryFlux_eq_zero_of_div_eq_zero hz hτ₁₂ hε₁₂ hW hstripR
    (hT 0) (hT 1) fun τ hτ x hx ↦ div_scalarEnergyTensor_eq_zero_of_waveOp_zero
      (hU.contDiffAt (hW.mem_nhds (hstripR τ hτ x hx))) (hw τ hτ x
        (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.1])
        (by rw [abs_of_nonneg (by linarith [hx.1])]; linarith [hx.2])) ν
  have hGL := stripBoundaryFlux_eq_zero_of_div_eq_zero hz hτ₁₂ (neg_le_neg hε₁₂) hW hstripL
    (hT 0) (hT 1) fun τ hτ x hx ↦ div_scalarEnergyTensor_eq_zero_of_waveOp_zero
      (hU.contDiffAt (hW.mem_nhds (hstripL τ hτ x hx))) (hw τ hτ x
        (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]; linarith [hx.2])
        (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hx.2])]; linarith [hx.1])) ν
  have hcap_split : ∀ {τ : ℝ} (hτ : τ ∈ Icc τ₁ τ₂),
      IntervalIntegrable (fun x₁ ↦ scalarEnergyTensor U 0 ν ((z τ).1, x₁)) volume
        ((z τ).2 - ε₁) ((z τ).2 + ε₁) →
      (∫ x₁ in ((z τ).2 - ε₂)..((z τ).2 + ε₂), scalarEnergyTensor U 0 ν ((z τ).1, x₁)) -
        (∫ x₁ in ((z τ).2 - ε₁)..((z τ).2 + ε₁), scalarEnergyTensor U 0 ν ((z τ).1, x₁)) =
      (∫ x₁ in ((z τ).2 + ε₁)..((z τ).2 + ε₂), scalarEnergyTensor U 0 ν ((z τ).1, x₁)) +
        ∫ x₁ in ((z τ).2 + (-ε₂))..((z τ).2 + (-ε₁)), scalarEnergyTensor U 0 ν ((z τ).1, x₁) := by
    intro τ hτ hinner
    have hintR : IntervalIntegrable (fun x₁ ↦ scalarEnergyTensor U 0 ν ((z τ).1, x₁)) volume
        ((z τ).2 + ε₁) ((z τ).2 + ε₂) :=
      ((hT 0).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x hx ↦ hstripR τ hτ x hx)).intervalIntegrable_of_Icc (by linarith)
    have hintL : IntervalIntegrable (fun x₁ ↦ scalarEnergyTensor U 0 ν ((z τ).1, x₁)) volume
        ((z τ).2 - ε₂) ((z τ).2 - ε₁) :=
      ((hT 0).continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        (fun x hx ↦ hstripL τ hτ x ⟨by linarith [hx.1],
          by linarith [hx.2]⟩)).intervalIntegrable_of_Icc (by linarith)
    have h1 := intervalIntegral.integral_add_adjacent_intervals hintL hinner
    have h2 := intervalIntegral.integral_add_adjacent_intervals (hintL.trans hinner) hintR
    rw [show (z τ).2 + (-ε₂) = (z τ).2 - ε₂ by ring, show (z τ).2 + (-ε₁) = (z τ).2 - ε₁ by ring]
    linarith
  have hflux_int : ∀ δ : ℝ, ε₁ ≤ |δ| → |δ| ≤ ε₂ →
      IntervalIntegrable (fun τ ↦ normalScalarFlux U z ν τ δ) volume τ₁ τ₂ := fun δ hδ1 hδ2 ↦ by
    have hdz0 : Continuous fun τ ↦ (deriv z τ).1 :=
      ((hz.1.continuous_fderiv one_ne_zero).clm_apply continuous_const).fst.congr fun τ ↦
        congrArg Prod.fst fderiv_apply_one_eq_deriv
    have hdz1 : Continuous fun τ ↦ (deriv z τ).2 :=
      ((hz.1.continuous_fderiv one_ne_zero).clm_apply continuous_const).snd.congr fun τ ↦
        congrArg Prod.snd fderiv_apply_one_eq_deriv
    have hz_add : Continuous fun τ : ℝ ↦ ((z τ).1, (z τ).2 + δ) :=
      hz.1.continuous.fst.prodMk (hz.1.continuous.snd.add continuous_const)
    have hmap : MapsTo (fun τ ↦ ((z τ).1, (z τ).2 + δ)) (Icc τ₁ τ₂) W :=
      fun τ hτ ↦ hsub τ hτ _ (by simpa using hδ1) (by simpa using hδ2)
    have hc : ContinuousOn (fun τ ↦ normalScalarFlux U z ν τ δ) (Icc τ₁ τ₂) := by
      simp only [normalScalarFlux_def, Fin.sum_univ_two, normalCovector_zero, normalCovector_one]
      exact (hdz1.neg.continuousOn.mul ((hT 0).continuousOn.comp hz_add.continuousOn hmap)).add
        (hdz0.continuousOn.mul ((hT 1).continuousOn.comp hz_add.continuousOn hmap))
    exact hc.intervalIntegrable_of_Icc hτ₁₂
  have hlatR := hflux_int ε₂ (by rw [abs_of_pos (hε₁.trans_le hε₁₂)]; exact hε₁₂)
    (by rw [abs_of_pos (hε₁.trans_le hε₁₂)])
  have hlatR1 := hflux_int ε₁ (by rw [abs_of_pos hε₁]) (by rw [abs_of_pos hε₁]; exact hε₁₂)
  have hlatL := hflux_int (-ε₂) (by rw [abs_neg, abs_of_pos (hε₁.trans_le hε₁₂)]; exact hε₁₂)
    (by rw [abs_neg, abs_of_pos (hε₁.trans_le hε₁₂)])
  have hlatL1 := hflux_int (-ε₁) (by rw [abs_neg, abs_of_pos hε₁])
    (by rw [abs_neg, abs_of_pos hε₁]; exact hε₁₂)
  have hlat_eq :
      (∫ τ in τ₁..τ₂, (normalScalarFlux U z ν τ ε₂ - normalScalarFlux U z ν τ (-ε₂))) -
        (∫ τ in τ₁..τ₂, (normalScalarFlux U z ν τ ε₁ - normalScalarFlux U z ν τ (-ε₁))) =
      (∫ τ in τ₁..τ₂, (normalScalarFlux U z ν τ ε₂ - normalScalarFlux U z ν τ ε₁)) +
        ∫ τ in τ₁..τ₂, (normalScalarFlux U z ν τ (-ε₁) - normalScalarFlux U z ν τ (-ε₂)) := by
    rw [intervalIntegral.integral_sub hlatR hlatL, intervalIntegral.integral_sub hlatR1 hlatL1,
      intervalIntegral.integral_sub hlatR hlatR1, intervalIntegral.integral_sub hlatL1 hlatL]; ring
  have hGR' : (∫ x₁ in ((z τ₂).2 + ε₁)..((z τ₂).2 + ε₂), scalarEnergyTensor U 0 ν ((z τ₂).1, x₁)) -
      (∫ x₁ in ((z τ₁).2 + ε₁)..((z τ₁).2 + ε₂), scalarEnergyTensor U 0 ν ((z τ₁).1, x₁)) +
      ∫ τ in τ₁..τ₂, (normalScalarFlux U z ν τ ε₂ - normalScalarFlux U z ν τ ε₁) = 0 := by
    simpa only [normalScalarFlux_def, Fin.sum_univ_two] using hGR
  have hGL' :
      (∫ x₁ in ((z τ₂).2 + (-ε₂))..((z τ₂).2 + (-ε₁)), scalarEnergyTensor U 0 ν ((z τ₂).1, x₁)) -
      (∫ x₁ in ((z τ₁).2 + (-ε₂))..((z τ₁).2 + (-ε₁)), scalarEnergyTensor U 0 ν ((z τ₁).1, x₁)) +
      ∫ τ in τ₁..τ₂, (normalScalarFlux U z ν τ (-ε₁) - normalScalarFlux U z ν τ (-ε₂)) = 0 := by
    simpa only [normalScalarFlux_def, Fin.sum_univ_two] using hGL
  have hc₁ := hcap_split (left_mem_Icc.mpr hτ₁₂) hcap₁
  have hc₂ := hcap_split (right_mem_Icc.mpr hτ₁₂) hcap₂
  rw [scalarTubeFlux_def, scalarTubeFlux_def]; linarith

/-- Integrated momentum balance `p^ν(τ₂) - p^ν(τ₁) = ∫_{τ₁}^{τ₂} (-jump τ) dτ` derived from
tubular conservation, cap vanishing, and dominated convergence of the flux jump. -/
theorem integral_neg_jump_eq_sub_of_tubularConservation
    {U : ℝ × ℝ → ℝ} {z : ℝ → ℝ × ℝ} {p : ℝ → Fin 2 → ℝ} {jump : ℝ → ℝ} {ν : Fin 2}
    (hz : IsProperTimeWorldline z)
    (hcap : ∀ x₀ ≥ 0, Tendsto (fun ε ↦ ∫ x₁ in (worldlineSpace z x₀ - ε)..(worldlineSpace z x₀ + ε),
      scalarEnergyTensor U 0 ν (x₀, x₁)) (𝓝[>] 0) (𝓝 0))
    (hcons : HasTubularEnergyMomentumConservation U z p ν)
    (hjump_lim : ∀ τ > 0, Tendsto
      (fun ε ↦ normalScalarFlux U z ν τ ε - normalScalarFlux U z ν τ (-ε))
      (𝓝[>] 0) (𝓝 (jump τ)))
    (hflux_int : ∀ T > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
      IntervalIntegrable
        (fun τ ↦ normalScalarFlux U z ν τ ε - normalScalarFlux U z ν τ (-ε)) volume 0 T)
    (hflux_bdd : ∀ T > 0, ∃ ε₀ > 0, ∃ M : ℝ, ∀ τ ∈ Icc 0 T, ∀ ε ∈ Ioc 0 ε₀,
      |normalScalarFlux U z ν τ ε - normalScalarFlux U z ν τ (-ε)| ≤ M)
    {τ₁ τ₂ : ℝ} (hτ₁ : 0 ≤ τ₁) (hτ₁₂ : τ₁ ≤ τ₂) :
    p τ₂ ν - p τ₁ ν = ∫ τ in τ₁..τ₂, (-jump τ) := by
  let T : ℝ := τ₂ + 1
  have hT : 0 < T := by dsimp [T]; linarith
  obtain ⟨ε₁, hε₁, hint⟩ := hflux_int T hT
  obtain ⟨ε₂, hε₂, M, hbdd⟩ := hflux_bdd T hT
  let F : ℝ → ℝ → ℝ := fun ε τ ↦ normalScalarFlux U z ν τ ε - normalScalarFlux U z ν τ (-ε)
  have hF_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F ε) (volume.restrict (Ι τ₁ τ₂)) := by
    filter_upwards [Ioc_mem_nhdsGT (lt_min hε₁ hε₂)] with ε hε
    have hsub : [[τ₁, τ₂]] ⊆ [[0, T]] := by
      rw [uIcc_of_le hτ₁₂, uIcc_of_le hT.le]; exact Icc_subset_Icc hτ₁ (by dsimp [T]; linarith)
    rw [uIoc_of_le hτ₁₂]
    exact ((hint ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩).mono_set hsub).1.aestronglyMeasurable
  have hF_bd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ τ ∂volume, τ ∈ Ι τ₁ τ₂ → ‖F ε τ‖ ≤ M := by
    filter_upwards [Ioc_mem_nhdsGT (lt_min hε₁ hε₂)] with ε hε
    refine Eventually.of_forall fun τ hτ ↦ ?_
    rw [uIoc_of_le hτ₁₂] at hτ; rw [Real.norm_eq_abs]
    exact hbdd τ ⟨hτ₁.trans hτ.1.le, hτ.2.trans (by dsimp [T]; linarith)⟩ ε
      ⟨hε.1, hε.2.trans (min_le_right _ _)⟩
  have htend_int : Tendsto (fun ε ↦ ∫ τ in τ₁..τ₂, F ε τ) (𝓝[>] 0) (𝓝 (∫ τ in τ₁..τ₂, jump τ)) :=
    intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ M)
      hF_meas hF_bd intervalIntegrable_const (Eventually.of_forall fun τ hτ ↦
        hjump_lim τ (hτ₁.trans_lt (uIoc_of_le hτ₁₂ ▸ hτ).1))
  have hcap1 : Tendsto (fun ε ↦ ∫ x₁ in ((z τ₁).2 - ε)..((z τ₁).2 + ε),
      scalarEnergyTensor U 0 ν ((z τ₁).1, x₁)) (𝓝[>] 0) (𝓝 0) := by
    simpa [worldlineSpace_worldline_fst hz hτ₁] using
      hcap (z τ₁).1 (hτ₁.trans (le_worldline_fst hz hτ₁))
  have hcap2 : Tendsto (fun ε ↦ ∫ x₁ in ((z τ₂).2 - ε)..((z τ₂).2 + ε),
      scalarEnergyTensor U 0 ν ((z τ₂).1, x₁)) (𝓝[>] 0) (𝓝 0) := by
    simpa [worldlineSpace_worldline_fst hz (hτ₁.trans hτ₁₂)] using
      hcap (z τ₂).1 ((hτ₁.trans hτ₁₂).trans (le_worldline_fst hz (hτ₁.trans hτ₁₂)))
  have htend_cons : Tendsto (fun ε ↦ ∫ τ in τ₁..τ₂, F ε τ) (𝓝[>] 0) (𝓝 (-(p τ₂ ν - p τ₁ ν))) := by
    have hlim := ((tendsto_const_nhds (x := -(p τ₂ ν - p τ₁ ν))).sub hcap2).add hcap1
    rw [sub_zero, add_zero] at hlim
    refine hlim.congr' (eventually_mem_nhdsWithin.mono fun ε hε ↦ ?_)
    have h0 := hcons τ₁ τ₂ ε hτ₁ hτ₁₂ hε; rw [scalarTubeFlux_def] at h0; dsimp [F]; linarith
  rw [intervalIntegral.integral_neg, tendsto_nhds_unique htend_int htend_cons, neg_neg]

private lemma hasDerivWithinAt_of_eq_add_integral {g f : ℝ → ℝ} (hg : ContinuousOn g (Ici 0))
    (hf : ∀ τ ≥ 0, f τ = f 0 + ∫ s in (0 : ℝ)..τ, g s) :
    (∀ τ ≥ 0, HasDerivWithinAt f (g τ) (Ici 0) τ) ∧ (∀ τ > 0, HasDerivAt f (g τ) τ) := by
  have hpos : ∀ τ > 0, HasDerivAt f (g τ) τ := fun τ hτ ↦
    ((intervalIntegral.integral_hasDerivAt_right
      ((hg.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hτ.le)
      ((hg.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi τ hτ)
      ((hg.mono Ioi_subset_Ici_self).continuousAt (isOpen_Ioi.mem_nhds hτ))).const_add
        (f 0)).congr_of_eventuallyEq (Filter.eventually_of_mem (Ici_mem_nhds hτ) fun s hs ↦ hf s hs)
  refine ⟨fun τ hτ ↦ ?_, hpos⟩
  rcases eq_or_lt_of_le hτ with rfl | hτ_pos
  · exact ((intervalIntegral.integral_hasDerivWithinAt_right (s := Ici 0) (t := Ioi 0)
      IntervalIntegrable.refl
      ((hg.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Ioi 0)
      ((hg 0 self_mem_Ici).mono Ioi_subset_Ici_self)).const_add (f 0)).congr_of_eventuallyEq
      (eventually_mem_nhdsWithin.mono fun s hs ↦ hf s hs) (hf 0 le_rfl)
  · exact (hpos τ hτ_pos).hasDerivWithinAt

/-- Kiessling force law (`dp^ν / dτ = -[n_μ T_S^{μν}]_{x¹=z¹}`): from cap vanishing, tubular
energy-momentum conservation, and continuous jump convergence, `p^ν` is differentiable with
derivative `-jump` on `(0, ∞)` and within `[0, ∞)` at every `τ ≥ 0`. -/
theorem forceLaw_of_tubularConservation
    {U : ℝ × ℝ → ℝ} {z : ℝ → ℝ × ℝ} {p : ℝ → Fin 2 → ℝ} {jump : ℝ → ℝ} {ν : Fin 2}
    (hz : IsProperTimeWorldline z)
    (hcap : ∀ x₀ ≥ 0, Tendsto (fun ε ↦ ∫ x₁ in (worldlineSpace z x₀ - ε)..(worldlineSpace z x₀ + ε),
      scalarEnergyTensor U 0 ν (x₀, x₁)) (𝓝[>] 0) (𝓝 0))
    (hcons : HasTubularEnergyMomentumConservation U z p ν)
    (hjump_cont : ContinuousOn jump (Ici 0))
    (hjump_lim : ∀ τ > 0, Tendsto
      (fun ε ↦ normalScalarFlux U z ν τ ε - normalScalarFlux U z ν τ (-ε))
      (𝓝[>] 0) (𝓝 (jump τ)))
    (hflux_int : ∀ T > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
      IntervalIntegrable
        (fun τ ↦ normalScalarFlux U z ν τ ε - normalScalarFlux U z ν τ (-ε)) volume 0 T)
    (hflux_bdd : ∀ T > 0, ∃ ε₀ > 0, ∃ M : ℝ, ∀ τ ∈ Icc 0 T, ∀ ε ∈ Ioc 0 ε₀,
      |normalScalarFlux U z ν τ ε - normalScalarFlux U z ν τ (-ε)| ≤ M) :
    (∀ τ ≥ 0, HasDerivWithinAt (fun s ↦ p s ν) (-jump τ) (Ici 0) τ) ∧
      (∀ τ > 0, HasDerivAt (fun s ↦ p s ν) (-jump τ) τ) :=
  hasDerivWithinAt_of_eq_add_integral hjump_cont.neg fun τ hτ ↦ by
    linarith [integral_neg_jump_eq_sub_of_tubularConservation hz hcap hcons hjump_lim hflux_int
      hflux_bdd le_rfl hτ]

/-- Uniqueness of the force law: any continuous function `F` on `[0, ∞)` whose integral equals
`p^ν(τ₂) - p^ν(τ₁)` agrees with `-jump` everywhere on `[0, ∞)`. -/
theorem forceLaw_unique_of_integral
    {U : ℝ × ℝ → ℝ} {z : ℝ → ℝ × ℝ} {p : ℝ → Fin 2 → ℝ} {jump F : ℝ → ℝ} {ν : Fin 2}
    (hz : IsProperTimeWorldline z)
    (hcap : ∀ x₀ ≥ 0, Tendsto (fun ε ↦ ∫ x₁ in (worldlineSpace z x₀ - ε)..(worldlineSpace z x₀ + ε),
      scalarEnergyTensor U 0 ν (x₀, x₁)) (𝓝[>] 0) (𝓝 0))
    (hcons : HasTubularEnergyMomentumConservation U z p ν)
    (hjump_cont : ContinuousOn jump (Ici 0))
    (hjump_lim : ∀ τ > 0, Tendsto
      (fun ε ↦ normalScalarFlux U z ν τ ε - normalScalarFlux U z ν τ (-ε))
      (𝓝[>] 0) (𝓝 (jump τ)))
    (hflux_int : ∀ T > 0, ∃ ε₀ > 0, ∀ ε ∈ Ioc 0 ε₀,
      IntervalIntegrable
        (fun τ ↦ normalScalarFlux U z ν τ ε - normalScalarFlux U z ν τ (-ε)) volume 0 T)
    (hflux_bdd : ∀ T > 0, ∃ ε₀ > 0, ∃ M : ℝ, ∀ τ ∈ Icc 0 T, ∀ ε ∈ Ioc 0 ε₀,
      |normalScalarFlux U z ν τ ε - normalScalarFlux U z ν τ (-ε)| ≤ M)
    (hF_cont : ContinuousOn F (Ici 0))
    (hF_int : ∀ τ₁ ≥ 0, ∀ τ₂ ≥ τ₁, p τ₂ ν - p τ₁ ν = ∫ τ in τ₁..τ₂, F τ) :
    ∀ τ ≥ 0, F τ = -jump τ := by
  have hlaw := (forceLaw_of_tubularConservation hz hcap hcons hjump_cont hjump_lim
    hflux_int hflux_bdd).1
  have hF_deriv := (hasDerivWithinAt_of_eq_add_integral (f := fun s ↦ p s ν) hF_cont fun s hs ↦ by
    linarith [hF_int 0 le_rfl s hs]).1
  intro τ hτ
  exact (uniqueDiffOn_Ici 0 τ hτ).eq_deriv (Ici 0) (hF_deriv τ hτ) (hlaw τ hτ)

end WorldTube

/-! ### 5. Algebraic Self-Force Reduction and Coordinate-Time Kinematics -/

section SelfForce

/-- Spatial (`ν = 1`) algebraic jump identity: under `u⁰² - u¹² = 1`, `[∂₀ U] = a u¹`, and
`[∂₁ U] = -a u⁰`, the negative jump of `n_μ T_S^{μ 1}` equals `a * ((∂₁ U₊ + ∂₁ U₋) / 2)`. -/
theorem neg_normalScalarFluxJump_one {u : Fin 2 → ℝ}
    {a d0_minus d1_minus d0_plus d1_plus : ℝ} (hu : u 0 ^ 2 - u 1 ^ 2 = 1)
    (hd0 : d0_plus - d0_minus = a * u 1) (hd1 : d1_plus - d1_minus = -a * u 0) :
    -(normalScalarFluxFromGrad u d0_plus d1_plus 1 -
        normalScalarFluxFromGrad u d0_minus d1_minus 1) =
      a * ((d1_plus + d1_minus) / 2) := by
  simp only [normalScalarFluxFromGrad, Fin.sum_univ_two, normalCovector_zero, normalCovector_one,
    scalarEnergyTensorFromGrad_zero_one, scalarEnergyTensorFromGrad_one_one]
  rw [show d0_plus = d0_minus + a * u 1 by linarith, show d1_plus = d1_minus - a * u 0 by linarith]
  have h : -(-u 1 * -((d0_minus + a * u 1) * (d1_minus - a * u 0)) +
        u 0 * (((d0_minus + a * u 1) ^ 2 + (d1_minus - a * u 0) ^ 2) / 2) -
      (-u 1 * -(d0_minus * d1_minus) + u 0 * ((d0_minus ^ 2 + d1_minus ^ 2) / 2))) =
      a * (u 0 ^ 2 - u 1 ^ 2) * ((2 * d1_minus - a * u 0) / 2) := by ring
  rw [h, hu]; ring

/-- Temporal (`ν = 0`) algebraic jump identity: under `u⁰² - u¹² = 1`, `[∂₀ U] = a u¹`, and
`[∂₁ U] = -a u⁰`, the negative jump of `n_μ T_S^{μ 0}` equals `-a * ((∂₀ U₊ + ∂₀ U₋) / 2)`. -/
theorem neg_normalScalarFluxJump_zero {u : Fin 2 → ℝ}
    {a d0_minus d1_minus d0_plus d1_plus : ℝ} (hu : u 0 ^ 2 - u 1 ^ 2 = 1)
    (hd0 : d0_plus - d0_minus = a * u 1) (hd1 : d1_plus - d1_minus = -a * u 0) :
    -(normalScalarFluxFromGrad u d0_plus d1_plus 0 -
        normalScalarFluxFromGrad u d0_minus d1_minus 0) =
      -a * ((d0_plus + d0_minus) / 2) := by
  simp only [normalScalarFluxFromGrad, Fin.sum_univ_two, normalCovector_zero, normalCovector_one,
    scalarEnergyTensorFromGrad_zero_zero, scalarEnergyTensorFromGrad_one_zero]
  rw [show d0_plus = d0_minus + a * u 1 by linarith, show d1_plus = d1_minus - a * u 0 by linarith]
  have h : -(-u 1 * (((d0_minus + a * u 1) ^ 2 + (d1_minus - a * u 0) ^ 2) / 2) +
        u 0 * -((d0_minus + a * u 1) * (d1_minus - a * u 0)) -
      (-u 1 * ((d0_minus ^ 2 + d1_minus ^ 2) / 2) + u 0 * -(d0_minus * d1_minus))) =
      -a * (u 0 ^ 2 - u 1 ^ 2) * ((2 * d0_minus + a * u 1) / 2) := by ring
  rw [h, hu]; ring

/-- Closed-form self-force reduction: when `(∂₁ U₊ + ∂₁ U₋) / 2 = ∂₁ V - (a / 2) u¹`, the
spatial force equals `-(a^2 / 2) u¹ + a ∂₁ V`. -/
theorem selfForce_one_eq_of_avg {u : Fin 2 → ℝ}
    {a d0_minus d1_minus d0_plus d1_plus d1_V : ℝ} (hu : u 0 ^ 2 - u 1 ^ 2 = 1)
    (hd0 : d0_plus - d0_minus = a * u 1) (hd1 : d1_plus - d1_minus = -a * u 0)
    (havg : (d1_plus + d1_minus) / 2 = d1_V - (a / 2) * u 1) :
    -(normalScalarFluxFromGrad u d0_plus d1_plus 1 -
        normalScalarFluxFromGrad u d0_minus d1_minus 1) = -(a ^ 2 / 2) * u 1 + a * d1_V := by
  rw [neg_normalScalarFluxJump_one hu hd0 hd1, havg]; ring

private lemma mul_sqrt_one_add_sq {m u1 p1 : ℝ} (hm : 0 < m) (hp1 : p1 = m * u1) :
    m * Real.sqrt (1 + u1 ^ 2) = Real.sqrt (m ^ 2 + p1 ^ 2) := by
  nth_rw 1 [← Real.sqrt_sq hm.le]; rw [← Real.sqrt_mul (sq_nonneg m), hp1]; congr 1; ring

/-- Kinematic velocity conversion `u¹ / u⁰ = p¹ / √(m² + (p¹)²)` for `m > 0`, `p¹ = m u¹`, and
`u⁰ = √(1 + (u¹)²)`. -/
theorem fourVelocity_one_div_zero_eq {m u0 u1 p1 : ℝ}
    (hm : 0 < m) (hp1 : p1 = m * u1) (hu0 : u0 = Real.sqrt (1 + u1 ^ 2)) :
    u1 / u0 = p1 / Real.sqrt (m ^ 2 + p1 ^ 2) := by
  rw [show Real.sqrt (m ^ 2 + p1 ^ 2) = m * u0 by rw [hu0, mul_sqrt_one_add_sq hm hp1],
    hp1, mul_div_mul_left u1 u0 hm.ne']

/-- Coordinate-time force conversion
`(-(a²/2) u¹ + a ∂₁ V) / u⁰ = -(a²/2) (p¹ / √(m² + (p¹)²)) + a (m / √(m² + (p¹)²)) ∂₁ V`. -/
theorem coordForce_one_eq {a m u0 u1 p1 d1_V : ℝ}
    (hm : 0 < m) (hp1 : p1 = m * u1) (hu0 : u0 = Real.sqrt (1 + u1 ^ 2)) :
    (-(a ^ 2 / 2) * u1 + a * d1_V) / u0 =
      -(a ^ 2 / 2) * (p1 / Real.sqrt (m ^ 2 + p1 ^ 2)) +
        a * (m / Real.sqrt (m ^ 2 + p1 ^ 2)) * d1_V := by
  have hm_ne : m ≠ 0 := hm.ne'
  have hu0_ne : u0 ≠ 0 := (hu0 ▸ Real.sqrt_pos.mpr (by positivity)).ne'
  rw [show Real.sqrt (m ^ 2 + p1 ^ 2) = m * u0 by rw [hu0, mul_sqrt_one_add_sq hm hp1], hp1]
  field_simp

/-- Worldline coordinate-time velocity in terms of dynamical mass and momentum for `τ ≥ 0`. -/
theorem hasDerivWithinAt_worldlineSpace_eq_momentum
    {m_bare a : ℝ} {U : ℝ × ℝ → ℝ} {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {τ : ℝ} (hτ : 0 ≤ τ) (hm : 0 < dynamicalMassProper m_bare a U z τ) :
    HasDerivWithinAt (worldlineSpace z)
      (dynamicalMomentum m_bare a U z τ 1 /
        Real.sqrt (dynamicalMassProper m_bare a U z τ ^ 2 +
          dynamicalMomentum m_bare a U z τ 1 ^ 2))
      (Ici 0) (z τ).1 := by
  obtain ⟨hpos, hnorm⟩ := hz.2.2 τ hτ
  have hu0 : (deriv z τ).1 = Real.sqrt (1 + (deriv z τ).2 ^ 2) :=
    ((Real.sqrt_eq_iff_mul_self_eq (by positivity) hpos.le).mpr (by linarith)).symm
  exact (hasDerivWithinAt_worldlineSpace hz hτ).congr_deriv
    (fourVelocity_one_div_zero_eq hm rfl hu0)

/-- Coordinate-time momentum ODE along `τ⁻¹(x⁰)` when `dp¹ / dτ = -(a²/2) u¹ + a d1_V`
at `τ > 0`. -/
theorem hasDerivAt_momentum_coord_eq
    {m_bare a d1_V : ℝ} {U : ℝ × ℝ → ℝ} {z : ℝ → ℝ × ℝ} (hz : IsProperTimeWorldline z)
    {τ : ℝ} (hτ : 0 < τ) (hm : 0 < dynamicalMassProper m_bare a U z τ)
    (hp : HasDerivAt (fun s ↦ dynamicalMomentum m_bare a U z s 1)
      (-(a ^ 2 / 2) * fourVelocity z τ 1 + a * d1_V) τ) :
    HasDerivAt (fun x₀ ↦ dynamicalMomentum m_bare a U z (properTimeOfCoord z x₀) 1)
      (-(a ^ 2 / 2) *
          (dynamicalMomentum m_bare a U z τ 1 /
            Real.sqrt (dynamicalMassProper m_bare a U z τ ^ 2 +
              dynamicalMomentum m_bare a U z τ 1 ^ 2)) +
        a * (dynamicalMassProper m_bare a U z τ /
            Real.sqrt (dynamicalMassProper m_bare a U z τ ^ 2 +
              dynamicalMomentum m_bare a U z τ 1 ^ 2)) * d1_V)
      (z τ).1 := by
  obtain ⟨hpos, hnorm⟩ := hz.2.2 τ hτ.le
  have hu0 : (deriv z τ).1 = Real.sqrt (1 + (deriv z τ).2 ^ 2) :=
    ((Real.sqrt_eq_iff_mul_self_eq (by positivity) hpos.le).mpr (by linarith)).symm
  have hp' : HasDerivAt (fun s ↦ dynamicalMomentum m_bare a U z s 1)
      (-(a ^ 2 / 2) * fourVelocity z τ 1 + a * d1_V) (properTimeOfCoord z (z τ).1) := by
    rw [properTimeOfCoord_worldline_fst hz hτ.le]; exact hp
  have hcomp := hp'.comp (z τ).1 (hasDerivAt_properTimeOfCoord hz hτ)
  have hforce : (-(a ^ 2 / 2) * fourVelocity z τ 1 + a * d1_V) * ((deriv z τ).1)⁻¹ =
      (-(a ^ 2 / 2) * (deriv z τ).2 + a * d1_V) / (deriv z τ).1 := by
    rw [fourVelocity_one, ← div_eq_mul_inv]
  rw [hforce, coordForce_one_eq hm rfl hu0] at hcomp
  exact hcomp

/-- Non-vacuity witness: a boosted inertial worldline `z(τ) = (√(1 + u₁²) τ, u₁ τ)` in a
constant scalar field `U ≡ 0` satisfies `IsProperTimeWorldline`,
`HasTubularEnergyMomentumConservation` with constant momentum `p(τ) = m₀ u`, zero
`scalarTubeFlux`, and vanishing force `dp/dτ = 0`. -/
theorem inertial_constantField_forceLaw_witness (m0 u1 : ℝ) (ν : Fin 2) :
    let u0 : ℝ := Real.sqrt (1 + u1 ^ 2)
    let z : ℝ → ℝ × ℝ := fun τ ↦ (u0 * τ, u1 * τ)
    let p : ℝ → Fin 2 → ℝ := fun _ μ ↦ m0 * ![u0, u1] μ
    IsProperTimeWorldline z ∧
      HasTubularEnergyMomentumConservation (fun _ ↦ 0) z p ν ∧
      (∀ τ ≥ 0, HasDerivWithinAt (fun s ↦ p s ν) 0 (Ici 0) τ) := by
  intro u0 z p
  have hu0_pos : 0 < u0 := Real.sqrt_pos.mpr (by positivity)
  have hu0_sq : u0 ^ 2 - u1 ^ 2 = 1 := by
    have h := Real.sq_sqrt (by positivity : 0 ≤ 1 + u1 ^ 2)
    change u0 ^ 2 = 1 + u1 ^ 2 at h; linarith
  have hdz : ∀ τ : ℝ, deriv z τ = (u0, u1) := fun τ ↦
    (by simpa using ((hasDerivAt_id τ).const_mul u0).prodMk ((hasDerivAt_id τ).const_mul u1) :
      HasDerivAt z (u0, u1) τ).deriv
  have hz : IsProperTimeWorldline z :=
    ⟨(contDiff_const.mul contDiff_id).prodMk (contDiff_const.mul contDiff_id), by simp [z],
      fun τ _ ↦ by rw [hdz τ]; exact ⟨hu0_pos, hu0_sq⟩⟩
  have hU_zero : ∀ μ ν x, scalarEnergyTensor (fun _ : ℝ × ℝ ↦ (0 : ℝ)) μ ν x = 0 := fun μ ν x ↦ by
    have hpt : partialTime (fun _ : ℝ × ℝ ↦ (0 : ℝ)) x = 0 := by simp [partialTime]
    have hps : partialSpace (fun _ : ℝ × ℝ ↦ (0 : ℝ)) x = 0 := by simp [partialSpace]
    rcases (by omega : μ = 0 ∨ μ = 1) with rfl | rfl <;>
      rcases (by omega : ν = 0 ∨ ν = 1) with rfl | rfl <;>
      simp [scalarEnergyTensor_zero_zero, scalarEnergyTensor_zero_one,
        scalarEnergyTensor_one_zero, scalarEnergyTensor_one_one, hpt, hps]
  exact ⟨hz, fun τ₁ τ₂ ε _ _ _ ↦ by simp [p, scalarTubeFlux, normalScalarFlux, hU_zero],
    fun τ _ ↦ hasDerivWithinAt_const τ (Ici 0) (p τ ν)⟩

end SelfForce

end Papers.arxiv_2307_03149

