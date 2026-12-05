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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2307_03149.WellPosedness

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Self-Force Cancellation, Coordinate Acceleration Law, and Power-Law Decay

Formalizes Section 4.1 of Frolov, Leigh, and Tahvildar-Zadeh, *Joint evolution of a
Lorentz-covariant massless scalar field and its point-charge source in one space dimension*
(arXiv:2307.03149): coordinate four-velocity and force carriers (`coordFourVelZero`,
`coordFourVelOne`, `selfForce`, `extForce`), proper-time product rule
(`proper_acceleration_product_rule`) and radiation-reaction cancellation
(`radiation_reaction_cancellation`), coordinate acceleration law, genuine-carrier errata
witnesses, post-radiation self-force ODE, power-law decay, and asymptotic rest.

## Source correspondence

* `FLTZ_joint_evol_final.tex`:
  * Section 1.2, Section 4.1 (`\label{product rule}`, Theorem `\label{Rest}`).

## Formalization Notes

* In Section 4.1, the inhomogeneous external-force term is printed
  without the charge factor `a` as `+\partial_1 V` rather than `+a\partial_1 V`, failing
  whenever `a \neq 1` (witnessed by `exists_moving_solution_and_productRule_counterexample`).
* In Section 4.1, the d'Alembert gradient formulas along the trajectory are
  printed with `V_0` in place of `V_0'` (repaired in `partialSpace_freeWave_along_traj` and
  `partialTime_freeWave_along_traj`, refuted by `exists_vanish_printed_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_03149

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Interval NNReal

/-! ### 1. Coordinate Four-Velocity, Self-Force, and External Force Carriers -/

section Carriers

/-- Coordinate-time temporal four-velocity component `u⁰(x⁰) = √(m(x⁰)² + p(x⁰)²) / m(x⁰)`. -/
def coordFourVelZero (m_bare a : ℝ) (V₀ V₁ Q p W : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  Real.sqrt (coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀) ^ 2 + p x₀ ^ 2) /
    coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀)

/-- Definitional unfolding of `coordFourVelZero`. -/
theorem coordFourVelZero_def (m_bare a : ℝ) (V₀ V₁ Q p W : ℝ → ℝ) (x₀ : ℝ) :
    coordFourVelZero m_bare a V₀ V₁ Q p W x₀ =
      Real.sqrt (coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀) ^ 2 + p x₀ ^ 2) /
        coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀) := by rfl

/-- Coordinate-time spatial four-velocity component `u¹(x⁰) = p(x⁰) / m(x⁰)`. -/
def coordFourVelOne (m_bare a : ℝ) (V₀ V₁ Q p W : ℝ → ℝ) (x₀ : ℝ) : ℝ :=
  p x₀ / coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀)

/-- Definitional unfolding of `coordFourVelOne`. -/
theorem coordFourVelOne_def (m_bare a : ℝ) (V₀ V₁ Q p W : ℝ → ℝ) (x₀ : ℝ) :
    coordFourVelOne m_bare a V₀ V₁ Q p W x₀ =
      p x₀ / coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀) := by rfl

/-- Coordinate-time scalar radiation-reaction self-force `F_self = -(a² / 2) u¹`. -/
def selfForce (a u₁ : ℝ) : ℝ := -(a ^ 2 / 2) * u₁

/-- Definitional unfolding of `selfForce`. -/
theorem selfForce_def (a u₁ : ℝ) : selfForce a u₁ = -(a ^ 2 / 2) * u₁ := by rfl

/-- Vanishing self-force at zero spatial four-velocity. -/
@[simp] theorem selfForce_zero (a : ℝ) : selfForce a 0 = 0 := by simp [selfForce_def]

/-- Coordinate-time external radiation force
`F_ext = a u¹ (d/dx⁰) V(x⁰, Q(x⁰)) + (a / u⁰) ∂₁ V(x⁰, Q(x⁰))`. -/
def extForce (a : ℝ) (V₀ V₁ Q : ℝ → ℝ) (u₀ u₁ x₀ : ℝ) : ℝ :=
  a * u₁ * derivWithin (fun t ↦ freeWave V₀ V₁ (t, Q t)) (Set.Ici 0) x₀ +
    (a / u₀) * partialSpace (freeWave V₀ V₁) (x₀, Q x₀)

/-- Definitional unfolding of `extForce`. -/
theorem extForce_def (a : ℝ) (V₀ V₁ Q : ℝ → ℝ) (u₀ u₁ x₀ : ℝ) :
    extForce a V₀ V₁ Q u₀ u₁ x₀ =
      a * u₁ * derivWithin (fun t ↦ freeWave V₀ V₁ (t, Q t)) (Set.Ici 0) x₀ +
        (a / u₀) * partialSpace (freeWave V₀ V₁) (x₀, Q x₀) := by rfl

/-- For `x₀ > 0`, the one-sided trajectory derivative in `extForce` agrees with `deriv`. -/
theorem extForce_eq_deriv_of_pos (a : ℝ) (V₀ V₁ Q : ℝ → ℝ) (u₀ u₁ : ℝ) {x₀ : ℝ}
    (hx₀ : 0 < x₀) :
    extForce a V₀ V₁ Q u₀ u₁ x₀ =
      a * u₁ * deriv (fun t ↦ freeWave V₀ V₁ (t, Q t)) x₀ +
        (a / u₀) * partialSpace (freeWave V₀ V₁) (x₀, Q x₀) := by
  rw [extForce_def, derivWithin_of_mem_nhds (Ici_mem_nhds hx₀)]

private lemma contDiff_freeWave_one {V₀ V₁ : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) : ContDiff ℝ 1 (freeWave V₀ V₁) := by
  have hF : ContDiff ℝ 1 (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, V₁ s) := by
    have hd := fun u : ℝ ↦ (hV₁.integral_hasStrictDerivAt 0 u).hasDerivAt
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ∞) : WithTop ℕ∞) + 1 by simp, contDiff_succ_iff_deriv]
    refine ⟨fun u ↦ (hd u).differentiableAt, fun hω ↦ absurd hω WithTop.coe_ne_top, ?_⟩
    rw [funext fun u ↦ (hd u).deriv]; exact contDiff_zero.mpr hV₁
  have h_eq : freeWave V₀ V₁ = fun x : ℝ × ℝ ↦ (1 / 2) * (V₀ (x.2 + x.1) + V₀ (x.2 - x.1)) +
      (1 / 2) * ((∫ s in (0 : ℝ)..(x.2 + x.1), V₁ s) - ∫ s in (0 : ℝ)..(x.2 - x.1), V₁ s) := by
    ext x
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hV₁.intervalIntegrable (μ := volume) 0 (x.2 - x.1))
      (hV₁.intervalIntegrable (μ := volume) (x.2 - x.1) (x.2 + x.1))
    rw [freeWave_def]; linarith
  rw [h_eq]
  have hp : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ x.2 + x.1) := contDiff_snd.add contDiff_fst
  have hm : ContDiff ℝ 1 (fun x : ℝ × ℝ ↦ x.2 - x.1) := contDiff_snd.sub contDiff_fst
  exact (contDiff_const.mul ((hV₀.comp hp).add (hV₀.comp hm))).add
    (contDiff_const.mul ((hF.comp hp).sub (hF.comp hm)))

private lemma hasDerivWithinAt_freeWave_along_traj {V₀ V₁ Q : ℝ → ℝ}
    (hV₀ : ContDiff ℝ 1 V₀) (hV₁ : Continuous V₁) {s : Set ℝ} {x₀ q' : ℝ}
    (hQ : HasDerivWithinAt Q q' s x₀) :
    HasDerivWithinAt (fun t ↦ freeWave V₀ V₁ (t, Q t))
      (partialTime (freeWave V₀ V₁) (x₀, Q x₀) +
        q' * partialSpace (freeWave V₀ V₁) (x₀, Q x₀)) s x₀ := by
  have hfd := ((contDiff_freeWave_one hV₀ hV₁).differentiable one_ne_zero (x₀, Q x₀)).hasFDerivAt
  have ht : partialTime (freeWave V₀ V₁) (x₀, Q x₀) =
      fderiv ℝ (freeWave V₀ V₁) (x₀, Q x₀) (1, 0) :=
    (hfd.comp_hasDerivAt x₀ ((hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ (Q x₀)))).deriv
  have hs : partialSpace (freeWave V₀ V₁) (x₀, Q x₀) =
      fderiv ℝ (freeWave V₀ V₁) (x₀, Q x₀) (0, 1) :=
    (hfd.comp_hasDerivAt (Q x₀)
      ((hasDerivAt_const (Q x₀) x₀).prodMk (hasDerivAt_id (Q x₀)))).deriv
  refine (hfd.comp_hasDerivWithinAt x₀ ((hasDerivWithinAt_id x₀ s).prodMk hQ)).congr_deriv ?_
  have hvec : ((1 : ℝ), q') = (1 : ℝ) • ((1 : ℝ), (0 : ℝ)) + q' • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, one_mul, ht, hs]

/-- Chain-rule expansion of `extForce` along any right-differentiable trajectory `Q` on
`Set.Ici 0`. -/
theorem extForce_eq_along_traj (a : ℝ) {V₀ V₁ Q : ℝ → ℝ} (hV₀ : ContDiff ℝ 1 V₀)
    (hV₁ : Continuous V₁) (u₀ u₁ : ℝ) {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    (hQ : DifferentiableWithinAt ℝ Q (Set.Ici 0) x₀) :
    extForce a V₀ V₁ Q u₀ u₁ x₀ =
      a * u₁ * (partialTime (freeWave V₀ V₁) (x₀, Q x₀) +
        derivWithin Q (Set.Ici 0) x₀ * partialSpace (freeWave V₀ V₁) (x₀, Q x₀)) +
        (a / u₀) * partialSpace (freeWave V₀ V₁) (x₀, Q x₀) := by
  rw [extForce_def, (hasDerivWithinAt_freeWave_along_traj hV₀ hV₁ hQ.hasDerivWithinAt).derivWithin
    (uniqueDiffOn_Ici 0 x₀ hx₀)]

end Carriers

/-! ### 2. Proper-Time Product Rule, Cancellation, and Coordinate Acceleration Law -/

section AccelerationLaw

/-- Repaired proper-time product rule identity: from `p¹(τ) = m(τ) u¹(τ)` and
`dp¹ / dτ = -(a² / 2) u¹ + a d1_V` for `τ ≥ 0`, differentiating within `Set.Ici 0` yields
`m(τ) du¹/dτ = a u¹(τ) dU/dτ - (a² / 2) u¹(τ) + a d1_V`. -/
theorem proper_acceleration_product_rule {m_bare a : ℝ} {U : ℝ × ℝ → ℝ}
    {z : ℝ → ℝ × ℝ} {τ dU d1_V du₁ : ℝ} (hτ : 0 ≤ τ)
    (hdU : HasDerivWithinAt (fun s ↦ U (z s)) dU (Set.Ici 0) τ)
    (hdu₁ : HasDerivWithinAt (fun s ↦ fourVelocity z s 1) du₁ (Set.Ici 0) τ)
    (hforce : HasDerivWithinAt (fun s ↦ dynamicalMomentum m_bare a U z s 1)
      (-(a ^ 2 / 2) * fourVelocity z τ 1 + a * d1_V) (Set.Ici 0) τ) :
    dynamicalMassProper m_bare a U z τ * du₁ =
      a * fourVelocity z τ 1 * dU - (a ^ 2 / 2) * fourVelocity z τ 1 + a * d1_V := by
  have hdm : HasDerivWithinAt (fun s ↦ dynamicalMassProper m_bare a U z s) (-a * dU)
      (Set.Ici 0) τ := by
    rw [show (fun s ↦ dynamicalMassProper m_bare a U z s) = fun s ↦ m_bare - a * U (z s) from
      funext fun s ↦ dynamicalMassProper_def m_bare a U z s]
    exact ((hasDerivWithinAt_const τ (Set.Ici 0) m_bare).sub (hdU.const_mul a)).congr_deriv
      (by ring)
  have hprod : HasDerivWithinAt (fun s ↦ dynamicalMomentum m_bare a U z s 1)
      ((-a * dU) * fourVelocity z τ 1 + dynamicalMassProper m_bare a U z τ * du₁)
      (Set.Ici 0) τ := by
    rw [show (fun s ↦ dynamicalMomentum m_bare a U z s 1) =
        fun s ↦ dynamicalMassProper m_bare a U z s * fourVelocity z s 1 from
      funext fun s ↦ dynamicalMomentum_def m_bare a U z s 1]
    exact hdm.mul hdu₁
  linarith [(uniqueDiffOn_Ici 0 τ hτ).eq_deriv (Set.Ici 0) hprod hforce]

/-- Radiation-reaction cancellation identity: substituting `dU/dτ = dV/dτ - (a / 2) u⁰ + a / 2`
cancels the mass-loss contribution `+(a² / 2) u¹` from `W_source` against `-(a² / 2) u¹`, leaving
the restoring self-force term `-(a² / 2) u⁰ u¹` from `U_stat`. -/
theorem radiation_reaction_cancellation (a u₀ u₁ dV_tau d1_V : ℝ) :
    a * u₁ * (dV_tau - (a / 2) * u₀ + a / 2) - (a ^ 2 / 2) * u₁ + a * d1_V =
      -(a ^ 2 / 2) * u₀ * u₁ + a * u₁ * dV_tau + a * d1_V := by ring

private lemma coordMass_pos_of_sol {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : lpNorm V₀ ∞ volume + (1 / 2) * lpNorm V₁ 1 volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    0 < coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀) :=
  (scaledMassLowerBound_pos ha hsmall).trans_le
    (hsol.scaledMassLowerBound_le hV₀ hsupp₀ hV₁ hsupp₁ hx₀).2.2.2

/-- Coordinate-time acceleration law (`HasDerivWithinAt` on `Set.Ici 0`) along any global
integral solution `(Q, p, W)` for all `x₀ ≥ 0`. -/
theorem hasDerivWithinAt_coordFourVelOne {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    HasDerivWithinAt (coordFourVelOne m_bare a V₀ V₁ Q p W)
      ((selfForce a (coordFourVelOne m_bare a V₀ V₁ Q p W x₀) +
        extForce a V₀ V₁ Q (coordFourVelZero m_bare a V₀ V₁ Q p W x₀)
          (coordFourVelOne m_bare a V₀ V₁ Q p W x₀) x₀) /
        coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀))
      (Set.Ici 0) x₀ := by
  have hm_pos := coordMass_pos_of_sol ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol hx₀
  obtain ⟨hdQ, hdp, hdW⟩ := hsol.hasDerivWithinAt ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hx₀
  set dV := derivWithin (fun t ↦ freeWave V₀ V₁ (t, Q t)) (Set.Ici 0) x₀
  have hdV_raw := hasDerivWithinAt_freeWave_along_traj hV₀ hV₁ hdQ
  have hdV : HasDerivWithinAt (fun t ↦ freeWave V₀ V₁ (t, Q t)) dV (Set.Ici 0) x₀ :=
    hdV_raw.congr_deriv (hdV_raw.derivWithin (uniqueDiffOn_Ici 0 x₀ hx₀)).symm
  let m : ℝ → ℝ := fun t ↦ coordMass m_bare a V₀ V₁ t (Q t) (W t)
  set denom := Real.sqrt (m x₀ ^ 2 + p x₀ ^ 2)
  have hdm : HasDerivWithinAt m (-a * dV + a ^ 2 / 2 - a * ((a / 2) * (m x₀ / denom)))
      (Set.Ici 0) x₀ :=
    ((((hasDerivWithinAt_const x₀ (Set.Ici 0) m_bare).sub (hdV.const_mul a)).add
      ((hasDerivWithinAt_id x₀ (Set.Ici 0)).const_mul (a ^ 2 / 2))).sub
      (hdW.const_mul a) |>.congr_deriv (by ring)).congr
      (fun t ht ↦ (hsol.scaledMassLowerBound_le hV₀ hsupp₀ hV₁ hsupp₁ ht).2.2.1)
      (hsol.scaledMassLowerBound_le hV₀ hsupp₀ hV₁ hsupp₁ hx₀).2.2.1
  refine ((hdp.div hdm hm_pos.ne').congr
    (fun t _ ↦ (coordFourVelOne_def m_bare a V₀ V₁ Q p W t).symm)
    (coordFourVelOne_def m_bare a V₀ V₁ Q p W x₀).symm).congr_deriv ?_
  have hm_ne : m x₀ ≠ 0 := hm_pos.ne'
  have hr_ne : denom ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [selfForce_def, extForce_def, coordFourVelOne_def, coordFourVelZero_def]
  change ((-(a ^ 2 / 2) * (p x₀ / denom) + a * (m x₀ / denom) *
      partialSpace (freeWave V₀ V₁) (x₀, Q x₀)) * m x₀ -
      p x₀ * (-a * dV + a ^ 2 / 2 - a * (a / 2 * (m x₀ / denom)))) / m x₀ ^ 2 =
    (-(a ^ 2 / 2) * (p x₀ / m x₀) + (a * (p x₀ / m x₀) * dV +
      a / (denom / m x₀) * partialSpace (freeWave V₀ V₁) (x₀, Q x₀))) / m x₀
  field_simp; ring

/-- Multiplied coordinate-time acceleration law on `[0, ∞)`:
`m(x₀) (du¹ / dx⁰) = F_self + F_ext`. -/
theorem coordMass_mul_derivWithin_coordFourVelOne {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀) *
        derivWithin (coordFourVelOne m_bare a V₀ V₁ Q p W) (Set.Ici 0) x₀ =
      selfForce a (coordFourVelOne m_bare a V₀ V₁ Q p W x₀) +
        extForce a V₀ V₁ Q (coordFourVelZero m_bare a V₀ V₁ Q p W x₀)
          (coordFourVelOne m_bare a V₀ V₁ Q p W x₀) x₀ := by
  have hm_pos := coordMass_pos_of_sol ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol hx₀
  rw [(hasDerivWithinAt_coordFourVelOne ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol hx₀).derivWithin
    (uniqueDiffOn_Ici 0 x₀ hx₀)]
  exact mul_div_cancel₀ _ hm_pos.ne'

/-- Two-sided coordinate-time acceleration law (`HasDerivAt`) for `x₀ > 0`. -/
theorem hasDerivAt_coordFourVelOne {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    HasDerivAt (coordFourVelOne m_bare a V₀ V₁ Q p W)
      ((selfForce a (coordFourVelOne m_bare a V₀ V₁ Q p W x₀) +
        extForce a V₀ V₁ Q (coordFourVelZero m_bare a V₀ V₁ Q p W x₀)
          (coordFourVelOne m_bare a V₀ V₁ Q p W x₀) x₀) /
        coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀)) x₀ :=
  (hasDerivWithinAt_coordFourVelOne ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol hx₀.le).hasDerivAt
    (Ici_mem_nhds hx₀)

/-- Two-sided multiplied coordinate-time acceleration law `m(x₀) du¹/dx⁰ = F_self + F_ext`
for `x₀ > 0`. -/
theorem coordMass_mul_deriv_coordFourVelOne {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) {x₀ : ℝ} (hx₀ : 0 < x₀) :
    coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀) *
        deriv (coordFourVelOne m_bare a V₀ V₁ Q p W) x₀ =
      selfForce a (coordFourVelOne m_bare a V₀ V₁ Q p W x₀) +
        extForce a V₀ V₁ Q (coordFourVelZero m_bare a V₀ V₁ Q p W x₀)
          (coordFourVelOne m_bare a V₀ V₁ Q p W x₀) x₀ := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx₀)]
  exact coordMass_mul_derivWithin_coordFourVelOne ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol hx₀.le

end AccelerationLaw

/-! ### 3. Moving-Particle Witness, Repaired `\label{Vanish}`, and Errata Counterexamples -/

section Counterexamples

private lemma exists_moving_data_and_solution {m_bare a : ℝ} (hm : 0 < m_bare) (ha : a ≠ 0) :
    ∃ V₀ Q p W : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) V₀ ∧ HasCompactSupport V₀ ∧ V₀ 0 = 0 ∧
      lpNorm V₀ ∞ volume + (1 / 2) * lpNorm (0 : ℝ → ℝ) 1 volume < m_bare / |a| ∧
      IsJointIntegralSolution m_bare a V₀ 0 Q p W ∧ ContDiffOn ℝ (⊤ : ℕ∞) Q (Set.Ici 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) p (Set.Ici 0) ∧ ContDiffOn ℝ (⊤ : ℕ∞) W (Set.Ici 0) ∧
      partialSpace (freeWave V₀ 0) (0, Q 0) = m_bare / (4 * a) ∧
      derivWithin (coordFourVelOne m_bare a V₀ 0 Q p W) (Set.Ici 0) 0 = 1 / 4 ∧
      (∃ t₁ > 0, 0 < coordFourVelOne m_bare a V₀ 0 Q p W t₁ ∧ 0 < Q t₁) := by
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let c : ℝ := m_bare / (4 * a)
  let V₀ : ℝ → ℝ := fun x ↦ c * x * b x
  have hV₀_cd : ContDiff ℝ (⊤ : ℕ∞) V₀ := (contDiff_const.mul contDiff_id).mul b.contDiff
  have hV₀_supp : HasCompactSupport V₀ := b.hasCompactSupport.mul_left
  have hV₀_zero : V₀ 0 = 0 := by simp [V₀]
  have hdV₀_zero : deriv V₀ 0 = c := by
    have hloc : ∀ᶠ x in 𝓝 (0 : ℝ), V₀ x = c * x := by
      filter_upwards [closedBall_mem_nhds (0 : ℝ) zero_lt_one] with x hx
      simp [V₀, b.one_of_mem_closedBall hx]
    rw [Filter.EventuallyEq.deriv_eq hloc]
    exact (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul c :
      HasDerivAt (fun x : ℝ ↦ c * x) c 0).deriv
  have hV₀_bound : ∀ x : ℝ, |V₀ x| ≤ m_bare / (2 * |a|) := fun x ↦ by
    by_cases hx : x ∈ ball (0 : ℝ) 2
    · have hx_lt : |x| < 2 := by simpa [Metric.mem_ball] using hx
      have hc_eq : |c| = m_bare / (4 * |a|) := by
        simp only [c, abs_div, abs_mul, abs_of_pos hm, abs_of_pos (by positivity : (0 : ℝ) < 4)]
      calc |V₀ x| = |c| * |x| * |b x| := by simp [V₀, abs_mul]
        _ = (m_bare / (4 * |a|)) * |x| * b x := by rw [hc_eq, abs_of_nonneg b.nonneg]
        _ ≤ (m_bare / (4 * |a|)) * 2 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hx_lt.le (by positivity))
            b.le_one b.nonneg (by positivity)
        _ = m_bare / (2 * |a|) := by ring
    · have hb0 : b x = 0 := by
        by_contra hne; exact hx (b.support_eq ▸ Function.mem_support.mpr hne)
      simp only [V₀, hb0, mul_zero, abs_zero]; positivity
  have hsmall : lpNorm V₀ ∞ volume + (1 / 2) * lpNorm (0 : ℝ → ℝ) 1 volume < m_bare / |a| := by
    have htop := lpNorm_top_le_of_forall_le hV₀_cd.continuous hV₀_supp (by positivity) hV₀_bound
    rw [lpNorm_zero, mul_zero, add_zero]
    exact htop.trans_lt (by
      rw [show m_bare / (2 * |a|) = (m_bare / |a|) / 2 by ring]
      exact half_lt_self (div_pos hm (abs_pos.mpr ha)))
  obtain ⟨Q, p, W, hsol, _⟩ := existsUnique_global_integral_solution ha (hV₀_cd.of_le (by simp))
    hV₀_supp contDiff_const HasCompactSupport.zero hsmall
  obtain ⟨hQ_cd, hp_cd, hW_cd⟩ :=
    hsol.contDiffOn_top ha hV₀_cd hV₀_supp contDiff_const HasCompactSupport.zero hsmall
  obtain ⟨hQ0, hp0, hW0⟩ := hsol.zero_eval
  have hdV_zero : partialSpace (freeWave V₀ 0) (0, Q 0) = m_bare / (4 * a) := by
    have hps := partialSpace_freeWave (hV₀_cd.differentiable (by simp))
      (continuous_const : Continuous (0 : ℝ → ℝ)) (0, Q 0)
    change partialSpace (freeWave V₀ 0) (0, Q 0) = _ at hps
    rw [hps, hQ0]; simp only [add_zero, sub_zero, hdV₀_zero]; dsimp [c]; ring
  have hm0 : coordMass m_bare a V₀ (0 : ℝ → ℝ) 0 (Q 0) (W 0) = m_bare := by
    rw [hQ0, hW0, coordMass_zero, hV₀_zero, mul_zero, sub_zero]
  have hu₁_0 : coordFourVelOne m_bare a V₀ (0 : ℝ → ℝ) Q p W 0 = 0 := by
    rw [coordFourVelOne_def, hp0, zero_div]
  have hu₀_0 : coordFourVelZero m_bare a V₀ (0 : ℝ → ℝ) Q p W 0 = 1 := by
    rw [coordFourVelZero_def, hm0, hp0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hm.le,
      div_self hm.ne']
  have hdu₁_0_deriv : HasDerivWithinAt (coordFourVelOne m_bare a V₀ 0 Q p W)
      (1 / 4) (Set.Ici 0) 0 := by
    refine (hasDerivWithinAt_coordFourVelOne ha (hV₀_cd.of_le (by simp)) hV₀_supp
      continuous_const HasCompactSupport.zero hsmall hsol le_rfl).congr_deriv ?_
    change (selfForce a (coordFourVelOne m_bare a V₀ (0 : ℝ → ℝ) Q p W 0) +
        extForce a V₀ (0 : ℝ → ℝ) Q (coordFourVelZero m_bare a V₀ (0 : ℝ → ℝ) Q p W 0)
          (coordFourVelOne m_bare a V₀ (0 : ℝ → ℝ) Q p W 0) 0) /
      coordMass m_bare a V₀ (0 : ℝ → ℝ) 0 (Q 0) (W 0) = 1 / 4
    rw [hm0, selfForce_def, extForce_def, hu₁_0, hu₀_0, hdV_zero]
    simp only [mul_zero, zero_mul, zero_add, div_one]; field_simp [ha, hm.ne']
  have hex_t₁ : ∃ t₁ > 0, 0 < coordFourVelOne m_bare a V₀ 0 Q p W t₁ ∧ 0 < Q t₁ := by
    have htend : Tendsto (fun t ↦ (t - 0)⁻¹ * (coordFourVelOne m_bare a V₀ 0 Q p W t - 0))
        (𝓝[Ioi 0] 0) (𝓝 (1 / 4)) := by
      have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hdu₁_0_deriv
      rw [slope_fun_def] at hslope
      exact (hslope.congr (fun t ↦ by simp [hu₁_0, smul_eq_mul])).mono_left
        (nhdsWithin_mono 0 (fun t ht ↦ ⟨ht.le, ht.ne'⟩))
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend (1 / 8) (by norm_num)
    have h_pos_on : ∀ t ∈ Ioc 0 (δ / 2), 0 < coordFourVelOne m_bare a V₀ 0 Q p W t := fun t ht ↦ by
      have hval := hδ ht.1 (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2])
      rw [Real.dist_eq, abs_lt] at hval
      exact pos_of_mul_pos_right (by simpa only [sub_zero] using (by linarith [hval.1] :
        (0 : ℝ) < (t - 0)⁻¹ * (coordFourVelOne m_bare a V₀ 0 Q p W t - 0))) (inv_nonneg.mpr ht.1.le)
    have hQ_mono : StrictMonoOn Q (Icc 0 (δ / 2)) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc 0 (δ / 2))
        (fun t ht ↦ (hQ_cd.continuousOn t ht.1).mono fun s hs ↦ hs.1) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hsol.hasDerivAt ha (hV₀_cd.of_le (by simp)) hV₀_supp
        continuous_const HasCompactSupport.zero hsmall ht.1).1.deriv]
      have hm_t := coordMass_pos_of_sol ha (hV₀_cd.of_le (by simp)) hV₀_supp continuous_const
        HasCompactSupport.zero hsmall hsol ht.1.le
      have hp_t : 0 < p t := by
        have hp_eq : p t = coordMass m_bare a V₀ (0 : ℝ → ℝ) t (Q t) (W t) *
            coordFourVelOne m_bare a V₀ (0 : ℝ → ℝ) Q p W t := by
          rw [coordFourVelOne_def]; exact (mul_div_cancel₀ _ hm_t.ne').symm
        rw [hp_eq]; exact mul_pos hm_t (h_pos_on t ⟨ht.1, ht.2.le⟩)
      exact div_pos hp_t (Real.sqrt_pos.mpr (by positivity))
    refine ⟨δ / 2, half_pos hδ_pos, h_pos_on (δ / 2) ⟨half_pos hδ_pos, le_rfl⟩, ?_⟩
    rw [← hQ0]; exact hQ_mono (left_mem_Icc.mpr (half_pos hδ_pos).le)
      (right_mem_Icc.mpr (half_pos hδ_pos).le) (half_pos hδ_pos)
  exact ⟨V₀, Q, p, W, hV₀_cd, hV₀_supp, hV₀_zero, hsmall, hsol, hQ_cd, hp_cd, hW_cd, hdV_zero,
    hdu₁_0_deriv.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl), hex_t₁⟩

/-- Moving-particle witness and `\label{product rule}` erratum counterexample: for every
`m_bare > 0` and `a ≠ 0`, there exist `C^∞` compactly supported radiation data `(V₀, 0)` with
`V₀ 0 = 0` and strict smallness yielding a global `C^∞` integral solution `(Q, p, W)` that
accelerates from rest (`(du¹/dx⁰)(0) = 1 / 4`, `u¹(t₁) > 0`, `Q(t₁) > 0`), and when `a ≠ 1`
violates the printed unscaled RHS of `\label{product rule}` at `x₀ = 0`. -/
theorem exists_moving_solution_and_productRule_counterexample {m_bare a : ℝ}
    (hm : 0 < m_bare) (ha : a ≠ 0) :
    ∃ V₀ V₁ Q p W : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) V₀ ∧ HasCompactSupport V₀ ∧ V₀ 0 = 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) V₁ ∧ HasCompactSupport V₁ ∧
      MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
        (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a| ∧
      IsJointIntegralSolution m_bare a V₀ V₁ Q p W ∧
      ContDiffOn ℝ (⊤ : ℕ∞) Q (Set.Ici 0) ∧ ContDiffOn ℝ (⊤ : ℕ∞) p (Set.Ici 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) W (Set.Ici 0) ∧
      derivWithin (coordFourVelOne m_bare a V₀ V₁ Q p W) (Set.Ici 0) 0 = 1 / 4 ∧
      (∃ t₁ > 0, 0 < coordFourVelOne m_bare a V₀ V₁ Q p W t₁ ∧ 0 < Q t₁) ∧
      (a ≠ 1 →
        coordMass m_bare a V₀ V₁ 0 (Q 0) (W 0) *
            derivWithin (coordFourVelOne m_bare a V₀ V₁ Q p W) (Set.Ici 0) 0 ≠
          a * coordFourVelOne m_bare a V₀ V₁ Q p W 0 *
              derivWithin (fun t ↦ jointField a V₀ V₁ Q (t, Q t)) (Set.Ici 0) 0 -
            (a ^ 2 / 2) * coordFourVelOne m_bare a V₀ V₁ Q p W 0 +
            partialSpace (freeWave V₀ V₁) (0, Q 0)) := by
  obtain ⟨V₀, Q, p, W, hV₀, hsupp₀, hV₀0, hsmall, hsol, hQ_cd, hp_cd, hW_cd, hdV, hdu₁, hex⟩ :=
    exists_moving_data_and_solution hm ha
  refine ⟨V₀, 0, Q, p, W, hV₀, hsupp₀, hV₀0, contDiff_const, HasCompactSupport.zero, hsmall,
    hsol, hQ_cd, hp_cd, hW_cd, hdu₁, hex, fun ha1 heq ↦ ?_⟩
  obtain ⟨hQ0, hp0, hW0⟩ := hsol.zero_eval
  have hm0 : coordMass m_bare a V₀ (0 : ℝ → ℝ) 0 (Q 0) (W 0) = m_bare := by
    rw [hQ0, hW0, coordMass_zero, hV₀0, mul_zero, sub_zero]
  have hu₁_0 : coordFourVelOne m_bare a V₀ (0 : ℝ → ℝ) Q p W 0 = 0 := by
    rw [coordFourVelOne_def, hp0, zero_div]
  rw [hm0, hdu₁, hu₁_0, hdV, mul_zero, zero_mul, mul_zero, sub_zero, zero_add] at heq
  have h1 : (4 * a)⁻¹ = (4 : ℝ)⁻¹ := mul_left_cancel₀ hm.ne' (by
    simpa [div_eq_mul_inv] using (by linarith : m_bare / (4 * a) = m_bare / 4))
  exact ha1 (by linarith [inv_injective h1])

/-- Repaired spatial d'Alembert formula `\label{Vanish}` along a trajectory `Q`, using
`deriv V₀ (Q x₀ ± x₀)` rather than `V₀ (Q x₀ ± x₀)`. -/
theorem partialSpace_freeWave_along_traj {V₀ V₁ Q : ℝ → ℝ}
    (hV₀ : Differentiable ℝ V₀) (hV₁ : Continuous V₁) (x₀ : ℝ) :
    partialSpace (freeWave V₀ V₁) (x₀, Q x₀) =
      (1 / 2) * (deriv V₀ (Q x₀ + x₀) + deriv V₀ (Q x₀ - x₀) +
        V₁ (Q x₀ + x₀) - V₁ (Q x₀ - x₀)) :=
  partialSpace_freeWave hV₀ hV₁ (x₀, Q x₀)

/-- Repaired time-derivative d'Alembert formula `\label{Vanish}` along a trajectory `Q`, using
`deriv V₀ (Q x₀ ± x₀)` rather than `V₀ (Q x₀ ± x₀)`. -/
theorem partialTime_freeWave_along_traj {V₀ V₁ Q : ℝ → ℝ}
    (hV₀ : Differentiable ℝ V₀) (hV₁ : Continuous V₁) (x₀ : ℝ) :
    partialTime (freeWave V₀ V₁) (x₀, Q x₀) =
      (1 / 2) * (deriv V₀ (Q x₀ + x₀) - deriv V₀ (Q x₀ - x₀) +
        V₁ (Q x₀ + x₀) + V₁ (Q x₀ - x₀)) :=
  partialTime_freeWave hV₀ hV₁ (x₀, Q x₀)

/-- Counterexample to the printed `\label{Vanish}` formula: for every `m_bare > 0` and `a ≠ 0`,
there exist `C^∞` compactly supported small data `(V₀, V₁)` and a global solution `(Q, p, W)`
such that `∂₁ V(0, Q(0))` differs from the undifferentiated `V₀` expression printed in
`\label{Vanish}`. -/
theorem exists_vanish_printed_counterexample {m_bare a : ℝ} (hm : 0 < m_bare) (ha : a ≠ 0) :
    ∃ V₀ V₁ Q p W : ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) V₀ ∧ HasCompactSupport V₀ ∧
      ContDiff ℝ (⊤ : ℕ∞) V₁ ∧ HasCompactSupport V₁ ∧
      MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
        (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a| ∧
      IsJointIntegralSolution m_bare a V₀ V₁ Q p W ∧
      partialSpace (freeWave V₀ V₁) (0, Q 0) ≠
        (1 / 2) * (V₀ (Q 0 + 0) + V₀ (Q 0 - 0) + V₁ (Q 0 + 0) - V₁ (Q 0 - 0)) := by
  obtain ⟨V₀, Q, p, W, hV₀, hsupp₀, hV₀0, hsmall, hsol, _, _, _, hdV, _, _⟩ :=
    exists_moving_data_and_solution hm ha
  refine ⟨V₀, 0, Q, p, W, hV₀, hsupp₀, contDiff_const, HasCompactSupport.zero, hsmall, hsol, ?_⟩
  rw [hdV, hsol.zero_eval.1]
  simp only [add_zero, sub_zero, hV₀0, Pi.zero_apply, mul_zero]
  exact div_ne_zero hm.ne' (mul_ne_zero (by norm_num) ha)

end Counterexamples

/-! ### 4. Post-Radiation Self-Force ODE, Power-Law Decay, and Asymptotic Rest -/

section SelfForceDecay

/-- Once both `∂₁ V` and `∂₀ V` vanish along the trajectory for `x₀ ≥ T`, `extForce` vanishes
for all `x₀ ≥ T`. -/
theorem extForce_eq_zero_of_vanish {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) {T : ℝ} (hT : 0 ≤ T)
    (hvanish : ∀ x₀ : ℝ, T ≤ x₀ →
      partialSpace (freeWave V₀ V₁) (x₀, Q x₀) = 0 ∧
        partialTime (freeWave V₀ V₁) (x₀, Q x₀) = 0)
    {x₀ : ℝ} (hx₀ : T ≤ x₀) :
    extForce a V₀ V₁ Q (coordFourVelZero m_bare a V₀ V₁ Q p W x₀)
      (coordFourVelOne m_bare a V₀ V₁ Q p W x₀) x₀ = 0 := by
  have hdQ := (hsol.hasDerivWithinAt ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall (hT.trans hx₀)).1
  rw [extForce_eq_along_traj a hV₀ hV₁ _ _ (hT.trans hx₀) hdQ.differentiableWithinAt,
    (hvanish x₀ hx₀).1, (hvanish x₀ hx₀).2]
  ring

/-- Post-radiation self-force ODE `\label{Self ODE}`: for all `x₀ ≥ T` (`T > 0`),
`du¹/dx⁰ = -(a² u¹) / (2 m)`. -/
theorem hasDerivAt_coordFourVelOne_selfODE {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) {T : ℝ} (hT : 0 < T)
    (hvanish : ∀ x₀ : ℝ, T ≤ x₀ →
      partialSpace (freeWave V₀ V₁) (x₀, Q x₀) = 0 ∧
        partialTime (freeWave V₀ V₁) (x₀, Q x₀) = 0)
    {x₀ : ℝ} (hx₀ : T ≤ x₀) :
    HasDerivAt (coordFourVelOne m_bare a V₀ V₁ Q p W)
      (-(a ^ 2 * coordFourVelOne m_bare a V₀ V₁ Q p W x₀) /
        (2 * coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀))) x₀ := by
  refine (hasDerivAt_coordFourVelOne ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol
    (hT.trans_le hx₀)).congr_deriv ?_
  rw [extForce_eq_zero_of_vanish ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol hT.le hvanish hx₀,
    add_zero, selfForce_def]
  ring

private lemma continuousOn_inv_coordMass {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : lpNorm V₀ ∞ volume + (1 / 2) * lpNorm V₁ 1 volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) :
    ContinuousOn (fun t ↦ (coordMass m_bare a V₀ V₁ t (Q t) (W t))⁻¹) (Set.Ici 0) := by
  obtain ⟨hQ_cont, _, hW_cont, _⟩ := (isJointIntegralSolution_iff m_bare a V₀ V₁ Q p W).mp hsol
  have hfree : ContinuousOn (fun t ↦ freeWave V₀ V₁ (t, Q t)) (Set.Ici 0) :=
    (contDiff_freeWave_one hV₀ hV₁).continuous.comp_continuousOn (continuousOn_id.prodMk hQ_cont)
  exact ((((continuousOn_const.sub (continuousOn_const.mul hfree)).add
    (continuousOn_const.mul continuousOn_id)).sub (continuousOn_const.mul hW_cont)).congr
      fun t ht ↦ (hsol.scaledMassLowerBound_le hV₀ hsupp₀ hV₁ hsupp₁ ht).2.2.1).inv₀
    fun t ht ↦ (coordMass_pos_of_sol ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol ht).ne'

/-- Exact integrating-factor representation on `[T, ∞)` (`T > 0`):
`u¹(x₀) = u¹(T) exp(-(a² / 2) ∫_T^{x₀} m(t)⁻¹ dt)`. -/
theorem coordFourVelOne_eq_mul_exp {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) {T : ℝ} (hT : 0 < T)
    (hvanish : ∀ x₀ : ℝ, T ≤ x₀ →
      partialSpace (freeWave V₀ V₁) (x₀, Q x₀) = 0 ∧
        partialTime (freeWave V₀ V₁) (x₀, Q x₀) = 0)
    {x₀ : ℝ} (hx₀ : T ≤ x₀) :
    coordFourVelOne m_bare a V₀ V₁ Q p W x₀ =
      coordFourVelOne m_bare a V₀ V₁ Q p W T *
        Real.exp (-(a ^ 2 / 2) * ∫ t in T..x₀, (coordMass m_bare a V₀ V₁ t (Q t) (W t))⁻¹) := by
  let invm : ℝ → ℝ := fun t ↦ (coordMass m_bare a V₀ V₁ t (Q t) (W t))⁻¹
  have hcont := continuousOn_inv_coordMass ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol
  let E : ℝ → ℝ := fun s ↦ Real.exp ((a ^ 2 / 2) * ∫ t in T..s, invm t)
  let F : ℝ → ℝ := fun s ↦ coordFourVelOne m_bare a V₀ V₁ Q p W s * E s
  have hE_deriv : ∀ s ∈ Icc T x₀, HasDerivAt E (E s * ((a ^ 2 / 2) * invm s)) s := fun s hs ↦
    ((intervalIntegral.integral_hasDerivAt_right
      ((hcont.mono fun t ht ↦ hT.le.trans (uIcc_of_le hs.1 ▸ ht).1).intervalIntegrable)
      ((hcont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s (hT.trans_le hs.1))
      ((hcont.mono Ioi_subset_Ici_self).continuousAt
        (isOpen_Ioi.mem_nhds (hT.trans_le hs.1)))).const_mul (a ^ 2 / 2)).exp
  have hF_deriv : ∀ s ∈ Icc T x₀, HasDerivAt F 0 s := fun s hs ↦ by
    have hu :=
      hasDerivAt_coordFourVelOne_selfODE ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol hT hvanish hs.1
    refine (hu.mul (hE_deriv s hs)).congr_deriv ?_
    have hm_ne := (coordMass_pos_of_sol ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol (hT.le.trans hs.1)).ne'
    dsimp [invm]; field_simp; ring
  have hF_const : F x₀ = F T := by
    have hdiff := intervalIntegral.integral_eq_sub_of_hasDerivAt (f' := fun _ ↦ (0 : ℝ))
      (fun s hs ↦ hF_deriv s (uIcc_of_le hx₀ ▸ hs)) intervalIntegrable_const
    rw [intervalIntegral.integral_zero] at hdiff; linarith
  have hmul := congrArg (fun r ↦ r * Real.exp (-(a ^ 2 / 2) * ∫ t in T..x₀, invm t))
    (hF_const.trans (by simp [F, E] : F T = coordFourVelOne m_bare a V₀ V₁ Q p W T))
  dsimp [F, E] at hmul
  rw [mul_assoc, ← Real.exp_add, show (a ^ 2 / 2) * (∫ t in T..x₀, invm t) +
      -(a ^ 2 / 2) * (∫ t in T..x₀, invm t) = 0 by ring, Real.exp_zero, mul_one] at hmul
  exact hmul

/-- Once `u¹(T') = 0` at some `T' ≥ T > 0`, `u¹` remains zero for all `x₀ ≥ T'`. -/
theorem coordFourVelOne_eq_zero_of_eq_zero {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) {T T' : ℝ} (hT : 0 < T)
    (hvanish : ∀ x₀ : ℝ, T ≤ x₀ →
      partialSpace (freeWave V₀ V₁) (x₀, Q x₀) = 0 ∧
        partialTime (freeWave V₀ V₁) (x₀, Q x₀) = 0)
    (hTT' : T ≤ T') (hu0 : coordFourVelOne m_bare a V₀ V₁ Q p W T' = 0)
    {x₀ : ℝ} (hx₀ : T' ≤ x₀) : coordFourVelOne m_bare a V₀ V₁ Q p W x₀ = 0 := by
  rw [coordFourVelOne_eq_mul_exp ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol (hT.trans_le hTT')
    (fun t ht ↦ hvanish t (hTT'.trans ht)) hx₀, hu0, zero_mul]

/-- Logarithmic decay identity on `[T, ∞)`: when `u¹(T) ≠ 0`, `u¹(x₀) ≠ 0` and
`log |u¹(x₀)| = log |u¹(T)| - (a² / 2) ∫_T^{x₀} m(t)⁻¹ dt`. -/
theorem log_abs_coordFourVelOne_eq {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) {T : ℝ} (hT : 0 < T)
    (hvanish : ∀ x₀ : ℝ, T ≤ x₀ →
      partialSpace (freeWave V₀ V₁) (x₀, Q x₀) = 0 ∧
        partialTime (freeWave V₀ V₁) (x₀, Q x₀) = 0)
    (huT : coordFourVelOne m_bare a V₀ V₁ Q p W T ≠ 0) {x₀ : ℝ} (hx₀ : T ≤ x₀) :
    coordFourVelOne m_bare a V₀ V₁ Q p W x₀ ≠ 0 ∧
      Real.log |coordFourVelOne m_bare a V₀ V₁ Q p W x₀| =
        Real.log |coordFourVelOne m_bare a V₀ V₁ Q p W T| -
          (a ^ 2 / 2) * ∫ t in T..x₀, (coordMass m_bare a V₀ V₁ t (Q t) (W t))⁻¹ := by
  have heq := coordFourVelOne_eq_mul_exp ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol hT hvanish hx₀
  have hexp_pos := Real.exp_pos
    (-(a ^ 2 / 2) * ∫ t in T..x₀, (coordMass m_bare a V₀ V₁ t (Q t) (W t))⁻¹)
  refine ⟨by rw [heq]; exact mul_ne_zero huT hexp_pos.ne', ?_⟩
  rw [heq, abs_mul, abs_of_pos hexp_pos, Real.log_mul (abs_ne_zero.mpr huT) hexp_pos.ne',
    Real.log_exp]; ring

private lemma coordMass_lt_linear_of_ge {m_bare a : ℝ} {V₀ V₁ Q p W : ℝ → ℝ}
    (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : lpNorm V₀ ∞ volume + (1 / 2) * lpNorm V₁ 1 volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) {T t : ℝ} (hT : 0 < T) (ht : T ≤ t) :
    let B : ℝ := m_bare + |a| * (lpNorm V₀ ∞ volume + (1 / 2) * lpNorm V₁ 1 volume)
    coordMass m_bare a V₀ V₁ t (Q t) (W t) < (B / T + a ^ 2 + 1) * t := by
  intro B
  have hnn : 0 ≤ |a| * (lpNorm V₀ ∞ volume + (1 / 2) * lpNorm V₁ 1 volume) :=
    mul_nonneg (abs_nonneg a) (add_nonneg lpNorm_nonneg (mul_nonneg (by norm_num) lpNorm_nonneg))
  have hB_pos : 0 < B := (m_bare_pos_of_small ha hsmall).trans_le (le_add_of_nonneg_right hnn)
  have ht_pos : 0 < t := hT.trans_le ht
  have hdata := hsol.scaledMassLowerBound_le hV₀ hsupp₀ hV₁ hsupp₁ ht_pos.le
  have haV : -a * freeWave V₀ V₁ (t, Q t) ≤
      |a| * (lpNorm V₀ ∞ volume + (1 / 2) * lpNorm V₁ 1 volume) :=
    calc -a * freeWave V₀ V₁ (t, Q t)
        ≤ |-a * freeWave V₀ V₁ (t, Q t)| := le_abs_self _
      _ = |a| * |freeWave V₀ V₁ (t, Q t)| := by rw [abs_mul, abs_neg]
      _ ≤ |a| * (lpNorm V₀ ∞ volume + (1 / 2) * lpNorm V₁ 1 volume) :=
        mul_le_mul_of_nonneg_left (abs_freeWave_le_lpNorm hV₀.continuous hsupp₀ hV₁ hsupp₁ (t, Q t))
          (abs_nonneg a)
  have haW : -a * W t ≤ (a ^ 2 / 2) * t := by
    calc -a * W t ≤ |a| * |W t| := by simpa [abs_mul] using le_abs_self (-a * W t)
      _ ≤ |a| * ((|a| / 2) * t) := mul_le_mul_of_nonneg_left hdata.2.1 (abs_nonneg a)
      _ = (a ^ 2 / 2) * t := by rw [← sq_abs a]; ring
  have hBT : B ≤ (B / T) * t := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hT]; exact mul_le_mul_of_nonneg_left ht hB_pos.le
  calc coordMass m_bare a V₀ V₁ t (Q t) (W t)
      = m_bare - a * freeWave V₀ V₁ (t, Q t) + (a ^ 2 / 2) * t - a * W t := hdata.2.2.1
    _ ≤ B + a ^ 2 * t := by dsimp [B]; linarith
    _ ≤ (B / T) * t + a ^ 2 * t := add_le_add_left hBT (a ^ 2 * t)
    _ < (B / T) * t + a ^ 2 * t + t := lt_add_of_pos_right _ ht_pos
    _ = (B / T + a ^ 2 + 1) * t := by ring

/-- Linear upper bound on `coordMass` and power-law decay of `u¹` for `x₀ ≥ T > 0`:
there exists `A > 0` such that `m(x₀) < A x₀` and
`|u¹(x₀)| ≤ |u¹(T)| (x₀ / T)^(-a² / (2A))`, with strict `<` when `u¹(T) ≠ 0` and `T < x₀`. -/
theorem exists_linear_upper_bound_coordMass_and_power_decay {m_bare a : ℝ}
    {V₀ V₁ Q p W : ℝ → ℝ} (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) {T : ℝ} (hT : 0 < T)
    (hvanish : ∀ x₀ : ℝ, T ≤ x₀ →
      partialSpace (freeWave V₀ V₁) (x₀, Q x₀) = 0 ∧
        partialTime (freeWave V₀ V₁) (x₀, Q x₀) = 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ x₀ : ℝ, T ≤ x₀ →
      coordMass m_bare a V₀ V₁ x₀ (Q x₀) (W x₀) < A * x₀ ∧
        |coordFourVelOne m_bare a V₀ V₁ Q p W x₀| ≤
          |coordFourVelOne m_bare a V₀ V₁ Q p W T| * (x₀ / T) ^ (-(a ^ 2 / (2 * A))) ∧
        (coordFourVelOne m_bare a V₀ V₁ Q p W T ≠ 0 → T < x₀ →
          |coordFourVelOne m_bare a V₀ V₁ Q p W x₀| <
            |coordFourVelOne m_bare a V₀ V₁ Q p W T| * (x₀ / T) ^ (-(a ^ 2 / (2 * A)))) := by
  let B : ℝ := m_bare + |a| * (lpNorm V₀ ∞ volume + (1 / 2) * lpNorm V₁ 1 volume)
  let A : ℝ := B / T + a ^ 2 + 1
  have hA_pos : 0 < A := by
    have hnn : 0 ≤ |a| * (lpNorm V₀ ∞ volume + (1 / 2) * lpNorm V₁ 1 volume) :=
      mul_nonneg (abs_nonneg a) (add_nonneg lpNorm_nonneg (mul_nonneg (by norm_num) lpNorm_nonneg))
    have hB : 0 < B := (m_bare_pos_of_small ha hsmall).trans_le (le_add_of_nonneg_right hnn)
    positivity
  refine ⟨A, hA_pos, fun x₀ hx₀ ↦ ?_⟩
  have hrpow_eq : (x₀ / T) ^ (-(a ^ 2 / (2 * A))) =
      Real.exp (-(a ^ 2 / 2) * ∫ t in T..x₀, (A * t)⁻¹) := by
    rw [Real.rpow_def_of_pos (div_pos (hT.trans_le hx₀) hT),
      show (fun t ↦ (A * t)⁻¹) = fun t ↦ A⁻¹ * t⁻¹ from funext fun t ↦ by ring_nf,
      intervalIntegral.integral_const_mul, integral_inv_of_pos hT (hT.trans_le hx₀)]; congr 1; ring
  have hinv_lt : ∀ t ∈ Set.Icc T x₀, (A * t)⁻¹ < (coordMass m_bare a V₀ V₁ t (Q t) (W t))⁻¹ :=
    fun t ht ↦ inv_strictAnti₀
      (coordMass_pos_of_sol ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol (hT.trans_le ht.1).le)
      (coordMass_lt_linear_of_ge ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol hT ht.1)
  have hcont1 : ContinuousOn (fun t ↦ (A * t)⁻¹) (Set.Icc T x₀) :=
    (continuousOn_const.mul continuousOn_id).inv₀ fun t ht ↦ (mul_pos hA_pos (hT.trans_le ht.1)).ne'
  have hcont2 : ContinuousOn
      (fun t ↦ (coordMass m_bare a V₀ V₁ t (Q t) (W t))⁻¹) (Set.Icc T x₀) :=
    (continuousOn_inv_coordMass ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol).mono
      fun _ ht ↦ hT.le.trans ht.1
  have h_abs_eq : |coordFourVelOne m_bare a V₀ V₁ Q p W x₀| =
      |coordFourVelOne m_bare a V₀ V₁ Q p W T| *
        Real.exp (-(a ^ 2 / 2) * ∫ t in T..x₀, (coordMass m_bare a V₀ V₁ t (Q t) (W t))⁻¹) := by
    rw [coordFourVelOne_eq_mul_exp ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol hT hvanish hx₀,
      abs_mul, abs_of_pos (Real.exp_pos _)]
  refine ⟨coordMass_lt_linear_of_ge ha hV₀ hsupp₀ hV₁ hsupp₁ hsmall hsol hT hx₀, ?_, ?_⟩
  · rw [h_abs_eq]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [hrpow_eq, Real.exp_le_exp]
    exact mul_le_mul_of_nonpos_left (intervalIntegral.integral_mono_on hx₀
      (hcont1.intervalIntegrable_of_Icc hx₀) (hcont2.intervalIntegrable_of_Icc hx₀)
      fun t ht ↦ (hinv_lt t ht).le) (neg_nonpos.mpr (by positivity))
  · intro huT hTx₀
    have hlt_int := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hTx₀
      hcont1 hcont2 (fun t ht ↦ (hinv_lt t (Ioc_subset_Icc_self ht)).le)
      ⟨T, left_mem_Icc.mpr hTx₀.le, hinv_lt T (left_mem_Icc.mpr hTx₀.le)⟩
    rw [h_abs_eq]; refine mul_lt_mul_of_pos_left ?_ (abs_pos.mpr huT)
    rw [hrpow_eq, Real.exp_lt_exp]
    exact mul_lt_mul_of_neg_left hlt_int (neg_neg_of_pos (by positivity))

/-- Asymptotic rest under post-radiation gradient vanishing:
`coordFourVelOne m_bare a V₀ V₁ Q p W → 0` as `x₀ → ∞`, and equivalently for every `ε > 0`
there exists `T_ε > 0` such that `|u¹(x₀)| < ε` for all `x₀ > T_ε`. -/
theorem tendsto_coordFourVelOne_atTop_zero_of_vanish {m_bare a : ℝ}
    {V₀ V₁ Q p W : ℝ → ℝ} (ha : a ≠ 0) (hV₀ : ContDiff ℝ 1 V₀) (hsupp₀ : HasCompactSupport V₀)
    (hV₁ : Continuous V₁) (hsupp₁ : HasCompactSupport V₁)
    (hsmall : MeasureTheory.lpNorm V₀ ∞ MeasureTheory.volume +
      (1 / 2) * MeasureTheory.lpNorm V₁ 1 MeasureTheory.volume < m_bare / |a|)
    (hsol : IsJointIntegralSolution m_bare a V₀ V₁ Q p W) {T : ℝ} (hT : 0 < T)
    (hvanish : ∀ x₀ : ℝ, T ≤ x₀ →
      partialSpace (freeWave V₀ V₁) (x₀, Q x₀) = 0 ∧
        partialTime (freeWave V₀ V₁) (x₀, Q x₀) = 0) :
    Tendsto (coordFourVelOne m_bare a V₀ V₁ Q p W) atTop (𝓝 0) ∧
      ∀ ε : ℝ, 0 < ε → ∃ T_ε : ℝ, 0 < T_ε ∧
        ∀ x₀ : ℝ, T_ε < x₀ → |coordFourVelOne m_bare a V₀ V₁ Q p W x₀| < ε := by
  obtain ⟨A, hA_pos, hdecay⟩ := exists_linear_upper_bound_coordMass_and_power_decay ha hV₀ hsupp₀
    hV₁ hsupp₁ hsmall hsol hT hvanish
  have hrpow_tend : Tendsto (fun x₀ : ℝ ↦ (x₀ / T) ^ (-(a ^ 2 / (2 * A)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (div_pos (sq_pos_of_ne_zero ha) (by positivity))).comp
      (tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 (b * T), fun x hx ↦ by
        rw [le_div_iff₀ hT]; exact (le_max_right 0 (b * T)).trans hx⟩)
  have hbound_tend : Tendsto (fun x₀ : ℝ ↦
      |coordFourVelOne m_bare a V₀ V₁ Q p W T| * (x₀ / T) ^ (-(a ^ 2 / (2 * A)))) atTop (𝓝 0) :=
    by simpa only [mul_zero] using hrpow_tend.const_mul |coordFourVelOne m_bare a V₀ V₁ Q p W T|
  have htend : Tendsto (coordFourVelOne m_bare a V₀ V₁ Q p W) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa only [neg_zero] using hbound_tend.neg) hbound_tend ?_ ?_
    · filter_upwards [eventually_ge_atTop T] with x₀ hx₀
      linarith [(hdecay x₀ hx₀).2.1, neg_abs_le (coordFourVelOne m_bare a V₀ V₁ Q p W x₀)]
    · filter_upwards [eventually_ge_atTop T] with x₀ hx₀
      exact (le_abs_self _).trans (hdecay x₀ hx₀).2.1
  refine ⟨htend, fun ε hε ↦ ?_⟩
  obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp htend ε hε
  exact ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right R 1), fun x₀ hx₀ ↦ by
    simpa only [Real.dist_eq, sub_zero] using hR x₀ ((le_max_left R 1).trans hx₀.le)⟩

end SelfForceDecay

end Papers.arxiv_2307_03149

end

end
