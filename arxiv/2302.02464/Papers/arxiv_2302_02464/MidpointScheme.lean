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

public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Papers.arxiv_2302_02464.IndirectMethod
public import Papers.arxiv_2302_02464.LinearContinuous

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Mid-Point Time Discretisation and Numerical Oscillations of the Linear OCP

Lean 4 formalization (under standard Lean axioms) of Section 3.1 ("Mid-Point (MP) scheme") of
Ashutosh Bijalwan and José J Muñoz, *On the numerical stability of discretised Optimal Control
Problems* (`arXiv:2302.02464v1`), together with the scalar specialization bridge connecting the
propelled-body linear optimal control problem of Section 3 to the general indirect-method
framework of Section 2.

This module develops four main components:

1. **Scalar specialization bridge to the indirect method**: lifting the scalar propelled-body drift
   to `Fin 1 → ℝ` (`Papers.arxiv_2302_02464.propelledDriftVec`), identifying the vector-valued
   quadratic objective with `Papers.arxiv_2302_02464.propelledCost`
   (`Papers.arxiv_2302_02464.quadraticObjective_propelled_eq_propelledCost`), identifying
   `Papers.arxiv_2302_02464.IsStateIVP` with `Papers.arxiv_2302_02464.IsPropelledStateIVP`
   (`Papers.arxiv_2302_02464.isStateIVP_propelledDriftVec_iff`), verifying that the
   closed-form optimal triple `(propelledOptState, propelledOptControl, propelledOptAdjoint)` solves
   `Papers.arxiv_2302_02464.IsContinuousHBVP`
   (`Papers.arxiv_2302_02464.isContinuousHBVP_propelledOpt`), and proving that the literally
   printed control sign `propelledPrintedControl` does not solve `IsContinuousHBVP` on the
   benchmark tuple
   (`Papers.arxiv_2302_02464.not_isContinuousHBVP_propelledPrintedControl_benchmark`).
2. **Mid-point discrete HBVP and reduced two-variable system**: single-step and `N`-step mid-point
   discretised HBVP predicates (`Papers.arxiv_2302_02464.IsMidpointStep`,
   `Papers.arxiv_2302_02464.IsMidpointHBVP`), exact equivalence with the `τ = 1 / 2`
   specialization of `Papers.arxiv_2302_02464.IsTauDiscreteHBVP`
   (`Papers.arxiv_2302_02464.isTauDiscreteHBVP_one_half_propelled_iff`), the auxiliary parameters
   `p, q, s` (`Papers.arxiv_2302_02464.mpParamP`, `Papers.arxiv_2302_02464.mpParamQ`,
   `Papers.arxiv_2302_02464.propelledParamS`), the singularity identity
   `s + p * q = γ ^ 2 - 4 / Δt ^ 2`
   (`Papers.arxiv_2302_02464.propelledParamS_add_mpParamP_mul_mpParamQ`,
   `Papers.arxiv_2302_02464.propelledParamS_add_mpParamP_mul_mpParamQ_eq_zero_iff`),
   elimination of the midpoint control variable (`Papers.arxiv_2302_02464.IsMidpointReducedStep`,
   `Papers.arxiv_2302_02464.isMidpointStep_iff_reduced`,
   `Papers.arxiv_2302_02464.isMidpointHBVP_iff_reduced`), and a non-degenerate `N = 1` benchmark
   witness (`Papers.arxiv_2302_02464.exists_isMidpointHBVP_benchmark_one`).
3. **Affine matrix recurrence, symplecticity, eigenvalues, and spectral radius**: the `2 × 2`
   amplification matrix `A` (`Papers.arxiv_2302_02464.mpMatrix`) and forcing vector `a`
   (`Papers.arxiv_2302_02464.mpForcingVec`), equivalence with `z_n = A z_{n - 1} + a` whenever
   `γ * Δt ≠ 2` (`Papers.arxiv_2302_02464.isMidpointReducedStep_iff_mulVec`,
   `Papers.arxiv_2302_02464.isMidpointHBVP_iff_mulVec`), equilibrium fixed-point preservation
   (`Papers.arxiv_2302_02464.mpMatrix_mulVec_particular_add_mpForcingVec`), unit determinant and
   planar symplecticity (`Papers.arxiv_2302_02464.det_mpMatrix`,
   `Papers.arxiv_2302_02464.isSymplecticLinear_mpMatrix`,
   `Papers.arxiv_2302_02464.stdSymplecticForm_mpMatrix`), distinct real eigenvalues
   (`Papers.arxiv_2302_02464.mpEigFirst`, `Papers.arxiv_2302_02464.mpEigSecond`,
   `Papers.arxiv_2302_02464.mpEigFirst_ne_mpEigSecond`,
   `Papers.arxiv_2302_02464.charpoly_mpMatrix`,
   `Papers.arxiv_2302_02464.spectrum_real_mpMatrix`,
   `Papers.arxiv_2302_02464.spectrum_complex_mpMatrix`), exact spectral radius strictly exceeding
   `1` for all positive `(m, α, Δt)` with `γ * Δt ≠ 2`
   (`Papers.arxiv_2302_02464.spectralRadius_real_mpMatrix`,
   `Papers.arxiv_2302_02464.spectralRadius_complex_mpMatrix`,
   `Papers.arxiv_2302_02464.one_lt_mpSpectralRadiusVal`,
   `Papers.arxiv_2302_02464.one_lt_spectralRadius_mpMatrix`), and the quantitative
   far-from-singularity spectral-radius upper bound
   (`Papers.arxiv_2302_02464.spectralRadius_mpMatrix_lt_of_far`).
4. **Eigenvalue sign-switching and oscillation threshold `α_{th,MP}`**: unconditional
   characterizations of negative and positive eigenvalue regimes in terms of `γ` and `2 / Δt`
   (`Papers.arxiv_2302_02464.mpEig_neg_iff_gamma`,
   `Papers.arxiv_2302_02464.mpEig_neg_iff_gamma_sq`,
   `Papers.arxiv_2302_02464.mpEig_pos_iff_gamma`,
   `Papers.arxiv_2302_02464.mpEig_pos_iff_gamma_sq`), the mid-point regularization threshold
   `Papers.arxiv_2302_02464.mpAlphaThreshold`, sharp subcritical (`b * Δt < 2 * m`) equivalence
   with `α < α_{th,MP}` and `α > α_{th,MP}` (`Papers.arxiv_2302_02464.mpAlphaThreshold_pos`,
   `Papers.arxiv_2302_02464.propelledGamma_eq_two_div_dt_iff`,
   `Papers.arxiv_2302_02464.mpEig_neg_iff_lt_mpAlphaThreshold`,
   `Papers.arxiv_2302_02464.mpEig_pos_iff_gt_mpAlphaThreshold`), unconditional eigenvalue
   negativity in the supercritical step-size regime `2 * m ≤ b * Δt`
   (`Papers.arxiv_2302_02464.mpEig_neg_of_two_mul_m_le_b_mul_dt`), and a concrete supercritical
   witness (`Papers.arxiv_2302_02464.mpEig_counterexample_supercritical_step`).
5. **Modal coordinate propagation and multi-step oscillation dichotomy**: equilibrium-centered
   modal coordinates (`Papers.arxiv_2302_02464.mpModalPlus`,
   `Papers.arxiv_2302_02464.mpModalMinus`), exact step propagation (`mpModalPlus_step`,
   `mpModalMinus_step`), step-by-step sign alternation vs sign preservation
   (`Papers.arxiv_2302_02464.mpModal_alternates_of_lt_mpAlphaThreshold`,
   `Papers.arxiv_2302_02464.mpModal_preserves_sign_of_gt_mpAlphaThreshold`), and a two-step
   benchmark oscillation vs monotone witness
   (`Papers.arxiv_2302_02464.exists_isMidpointHBVP_benchmark_two_oscillatory_and_monotone`).

## Main declarations

* `Papers.arxiv_2302_02464.propelledDriftVec`,
  `Papers.arxiv_2302_02464.quadraticObjective_propelled_eq_propelledCost`,
  `Papers.arxiv_2302_02464.isStateIVP_propelledDriftVec_iff`,
  `Papers.arxiv_2302_02464.isContinuousHBVP_propelledOpt`,
  `Papers.arxiv_2302_02464.not_isContinuousHBVP_propelledPrintedControl_benchmark`
* `Papers.arxiv_2302_02464.IsMidpointStep`, `Papers.arxiv_2302_02464.IsMidpointHBVP`,
  `Papers.arxiv_2302_02464.isTauDiscreteHBVP_one_half_propelled_iff`,
  `Papers.arxiv_2302_02464.exists_isMidpointHBVP_benchmark_one`
* `Papers.arxiv_2302_02464.mpParamP`, `Papers.arxiv_2302_02464.mpParamQ`,
  `Papers.arxiv_2302_02464.propelledParamS`,
  `Papers.arxiv_2302_02464.propelledParamS_add_mpParamP_mul_mpParamQ`,
  `Papers.arxiv_2302_02464.propelledParamS_add_mpParamP_mul_mpParamQ_eq_zero_iff`,
  `Papers.arxiv_2302_02464.IsMidpointReducedStep`,
  `Papers.arxiv_2302_02464.isMidpointStep_iff_reduced`,
  `Papers.arxiv_2302_02464.isMidpointHBVP_iff_reduced`
* `Papers.arxiv_2302_02464.mpMatrix`, `Papers.arxiv_2302_02464.mpForcingVec`,
  `Papers.arxiv_2302_02464.isMidpointReducedStep_iff_mulVec`,
  `Papers.arxiv_2302_02464.isMidpointHBVP_iff_mulVec`,
  `Papers.arxiv_2302_02464.mpMatrix_mulVec_particular_add_mpForcingVec`,
  `Papers.arxiv_2302_02464.det_mpMatrix`,
  `Papers.arxiv_2302_02464.isSymplecticLinear_mpMatrix`,
  `Papers.arxiv_2302_02464.stdSymplecticForm_mpMatrix`
* `Papers.arxiv_2302_02464.mpEigFirst`, `Papers.arxiv_2302_02464.mpEigSecond`,
  `Papers.arxiv_2302_02464.mpEigFirst_mul_mpEigSecond`,
  `Papers.arxiv_2302_02464.mpEigFirst_ne_mpEigSecond`,
  `Papers.arxiv_2302_02464.charpoly_mpMatrix`,
  `Papers.arxiv_2302_02464.spectrum_real_mpMatrix`,
  `Papers.arxiv_2302_02464.spectrum_complex_mpMatrix`,
  `Papers.arxiv_2302_02464.spectralRadius_real_mpMatrix`,
  `Papers.arxiv_2302_02464.spectralRadius_complex_mpMatrix`,
  `Papers.arxiv_2302_02464.one_lt_mpSpectralRadiusVal`,
  `Papers.arxiv_2302_02464.one_lt_spectralRadius_mpMatrix`,
  `Papers.arxiv_2302_02464.not_spectralRadius_mpMatrix_le_one`,
  `Papers.arxiv_2302_02464.spectralRadius_mpMatrix_lt_of_far`
* `Papers.arxiv_2302_02464.mpEig_neg_iff_gamma`,
  `Papers.arxiv_2302_02464.mpEig_neg_iff_gamma_sq`,
  `Papers.arxiv_2302_02464.mpEig_pos_iff_gamma`,
  `Papers.arxiv_2302_02464.mpEig_pos_iff_gamma_sq`,
  `Papers.arxiv_2302_02464.mpAlphaThreshold`,
  `Papers.arxiv_2302_02464.mpAlphaThreshold_pos`,
  `Papers.arxiv_2302_02464.propelledGamma_eq_two_div_dt_iff`,
  `Papers.arxiv_2302_02464.mpEig_neg_iff_lt_mpAlphaThreshold`,
  `Papers.arxiv_2302_02464.mpEig_pos_iff_gt_mpAlphaThreshold`,
  `Papers.arxiv_2302_02464.mpEig_neg_of_two_mul_m_le_b_mul_dt`,
  `Papers.arxiv_2302_02464.mpEig_counterexample_supercritical_step`,
  `Papers.arxiv_2302_02464.mpModalPlus`, `Papers.arxiv_2302_02464.mpModalMinus`,
  `Papers.arxiv_2302_02464.mpModalPlus_step`, `Papers.arxiv_2302_02464.mpModalMinus_step`,
  `Papers.arxiv_2302_02464.mpModal_alternates_of_lt_mpAlphaThreshold`,
  `Papers.arxiv_2302_02464.mpModal_preserves_sign_of_gt_mpAlphaThreshold`,
  `Papers.arxiv_2302_02464.exists_isMidpointHBVP_benchmark_two_oscillatory_and_monotone`

## Source correspondence

Anchored to `BijalwanMunoz_IUTAM.tex` (`arXiv:2302.02464v1`,
Section 3.1, lines 192–270):

* Scalar specialization of `\label{e:2}` and `\label{e:5}` to `\label{e:8}`–`\label{e:10}`:
  `Papers.arxiv_2302_02464.propelledDriftVec`,
  `Papers.arxiv_2302_02464.quadraticObjective_propelled_eq_propelledCost`,
  `Papers.arxiv_2302_02464.isStateIVP_propelledDriftVec_iff`,
  `Papers.arxiv_2302_02464.isContinuousHBVP_propelledOpt`,
  `Papers.arxiv_2302_02464.not_isContinuousHBVP_propelledPrintedControl_benchmark`.
* Mid-point discrete HBVP (`\label{e:12}`,
  lines 194–204) from `\label{e:6}` at `τ = 1 / 2`: `Papers.arxiv_2302_02464.IsMidpointStep`,
  `Papers.arxiv_2302_02464.IsMidpointHBVP`,
  `Papers.arxiv_2302_02464.isTauDiscreteHBVP_one_half_propelled_iff`,
  `Papers.arxiv_2302_02464.exists_isMidpointHBVP_benchmark_one`.
* Auxiliary parameters `p, q, s` (line 209) and reduced `v`-`λ` system (`\label{e:13}`, lines
  206–219): `Papers.arxiv_2302_02464.mpParamP`, `Papers.arxiv_2302_02464.mpParamQ`,
  `Papers.arxiv_2302_02464.propelledParamS`, `Papers.arxiv_2302_02464.IsMidpointReducedStep`,
  `Papers.arxiv_2302_02464.isMidpointStep_iff_reduced`,
  `Papers.arxiv_2302_02464.isMidpointHBVP_iff_reduced`.
* Matrix recurrence `z_n = A z_{n - 1} + a` (`\label{e:14}`, lines 221–237), equilibrium fixed
  point, and symplectic determinant property (lines 84, 134):
  `Papers.arxiv_2302_02464.mpMatrix`, `Papers.arxiv_2302_02464.mpForcingVec`,
  `Papers.arxiv_2302_02464.isMidpointReducedStep_iff_mulVec`,
  `Papers.arxiv_2302_02464.isMidpointHBVP_iff_mulVec`,
  `Papers.arxiv_2302_02464.mpMatrix_mulVec_particular_add_mpForcingVec`,
  `Papers.arxiv_2302_02464.det_mpMatrix`,
  `Papers.arxiv_2302_02464.isSymplecticLinear_mpMatrix`,
  `Papers.arxiv_2302_02464.stdSymplecticForm_mpMatrix`.
* Distinct real eigenvalues (`\label{e:15}`, lines 239–246) and spectral radius (`\label{e:16}`,
  lines 248–255): `Papers.arxiv_2302_02464.mpEigFirst`, `Papers.arxiv_2302_02464.mpEigSecond`,
  `Papers.arxiv_2302_02464.mpEigFirst_ne_mpEigSecond`,
  `Papers.arxiv_2302_02464.charpoly_mpMatrix`,
  `Papers.arxiv_2302_02464.spectrum_real_mpMatrix`,
  `Papers.arxiv_2302_02464.spectrum_complex_mpMatrix`,
  `Papers.arxiv_2302_02464.spectralRadius_real_mpMatrix`,
  `Papers.arxiv_2302_02464.spectralRadius_complex_mpMatrix`,
  `Papers.arxiv_2302_02464.one_lt_mpSpectralRadiusVal`,
  `Papers.arxiv_2302_02464.one_lt_spectralRadius_mpMatrix`,
  `Papers.arxiv_2302_02464.spectralRadius_mpMatrix_lt_of_far`.
* Eigenvalue sign-switching at `γ ^ 2 - 4 / Δt ^ 2 = 0` (line 257) and oscillation threshold
  `\alpha_{th,MP}` (`\label{e:17}`, lines 256–270):
  `Papers.arxiv_2302_02464.propelledParamS_add_mpParamP_mul_mpParamQ`,
  `Papers.arxiv_2302_02464.propelledParamS_add_mpParamP_mul_mpParamQ_eq_zero_iff`,
  `Papers.arxiv_2302_02464.mpEig_neg_iff_gamma`, `Papers.arxiv_2302_02464.mpEig_pos_iff_gamma`,
  `Papers.arxiv_2302_02464.mpAlphaThreshold`, `Papers.arxiv_2302_02464.mpAlphaThreshold_pos`,
  `Papers.arxiv_2302_02464.mpEig_neg_iff_lt_mpAlphaThreshold`,
  `Papers.arxiv_2302_02464.mpEig_pos_iff_gt_mpAlphaThreshold`.

## Formalization notes

In `BijalwanMunoz_IUTAM.tex` (`arXiv:2302.02464v1`, Section 3.1, lines 259–270, `\label{e:17}` and
`\label{e:aMP}`), the threshold condition `γ ^ 2 - 4 / Δt ^ 2 < 0`—equivalently
`1 / (α m ^ 2) < (4 m ^ 2 - b ^ 2 Δt ^ 2) / (m ^ 2 Δt ^ 2)`—is rearranged in terms of
`\alpha_{th,MP} := \Delta t ^ 2 / (4 m ^ 2 - b ^ 2 \Delta t ^ 2)`. Because dividing by
`4 m ^ 2 - b ^ 2 \Delta t ^ 2` preserves the inequality sign precisely when
`4 m ^ 2 - b ^ 2 \Delta t ^ 2 > 0`, the sharp equivalences with `\alpha < \alpha_{th,MP}` and
`\alpha > \alpha_{th,MP}` are stated here in the subcritical step-size regime `b \Delta t < 2 m`
(`Papers.arxiv_2302_02464.mpEig_neg_iff_lt_mpAlphaThreshold`,
`Papers.arxiv_2302_02464.mpEig_pos_iff_gt_mpAlphaThreshold`). In the complementary supercritical
step-size regime `2 m \le b \Delta t` (with `m, b, α, Δt > 0`), `γ > b / m \ge 2 / \Delta t` holds
for every `α > 0`, so both eigenvalues of `A` are strictly negative for all `α > 0`
(`Papers.arxiv_2302_02464.mpEig_neg_of_two_mul_m_le_b_mul_dt`), including when
`4 m ^ 2 - b ^ 2 \Delta t ^ 2 < 0` gives `\alpha_{th,MP} < 0 < \alpha`. On the parameter tuple
`(m, b, α, Δt) = (1, 1, 1, 3)`, `Papers.arxiv_2302_02464.mpEig_counterexample_supercritical_step`
verifies that all denominators are nonzero and `\alpha_{th,MP} = -9 / 5 < 1 = \alpha`, while both
eigenvalues in `spectrum ℝ (mpMatrix 1 1 1 3)` are strictly negative.
-/

public section

namespace Papers.arxiv_2302_02464

/-! ### 1. Scalar Specialization Bridge to the Indirect Method -/

section ScalarBridge

/-- One-dimensional vector lift `(Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)` of
`Papers.arxiv_2302_02464.propelledDrift` connecting the propelled-body state ODE to Section 2's
coordinate-space formulation. -/
noncomputable def propelledDriftVec (m b a : ℝ) (x u : Fin 1 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ propelledDrift m b a (x 0) (u 0)
lemma propelledDriftVec_def (m b a : ℝ) (x u : Fin 1 → ℝ) :
    propelledDriftVec m b a x u = fun _ ↦ propelledDrift m b a (x 0) (u 0) := by rfl
@[simp, grind =] lemma propelledDriftVec_apply (m b a : ℝ) (x u : Fin 1 → ℝ) (i : Fin 1) :
    propelledDriftVec m b a x u i = propelledDrift m b a (x 0) (u 0) := by rfl

private lemma hasFDerivAt_propelledDriftVec_state (m b a : ℝ) (x u : Fin 1 → ℝ) :
    HasFDerivAt (fun y : Fin 1 → ℝ ↦ propelledDriftVec m b a y u)
      (ContinuousLinearMap.pi fun _ ↦
        (-(b / m)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x := by
  rw [hasFDerivAt_pi]; intro _
  have hproj : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  convert ((hproj.const_mul (-(b / m))).add_const (u 0 / m)).sub_const a using 1
  ext y; rw [propelledDriftVec_apply, propelledDrift_apply]

private lemma hasFDerivAt_propelledDriftVec_control (m b a : ℝ) (x u : Fin 1 → ℝ) :
    HasFDerivAt (fun w : Fin 1 → ℝ ↦ propelledDriftVec m b a x w)
      (ContinuousLinearMap.pi fun _ ↦
        (1 / m) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) u := by
  rw [hasFDerivAt_pi]; intro _
  have hproj : HasFDerivAt (fun w : Fin 1 → ℝ ↦ w 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  convert ((hproj.const_mul (1 / m)).const_add (-(b / m) * x 0)).sub_const a using 1
  ext w; rw [propelledDriftVec_apply, propelledDrift_apply]; ring

private lemma differentiableAt_propelledDriftVec_state (m b a : ℝ) (x u : Fin 1 → ℝ) :
    DifferentiableAt ℝ (fun y ↦ propelledDriftVec m b a y u) x :=
  (hasFDerivAt_propelledDriftVec_state m b a x u).differentiableAt
private lemma differentiableAt_propelledDriftVec_control (m b a : ℝ) (x u : Fin 1 → ℝ) :
    DifferentiableAt ℝ (fun w ↦ propelledDriftVec m b a x w) u :=
  (hasFDerivAt_propelledDriftVec_control m b a x u).differentiableAt

/-- State Jacobian entry of `Papers.arxiv_2302_02464.propelledDriftVec` equals `-(b / m)`. -/
lemma coordJacobian_propelledDriftVec_state_apply
    (m b a : ℝ) (x u : Fin 1 → ℝ) (i j : Fin 1) :
    coordJacobian (fun y ↦ propelledDriftVec m b a y u) x i j = -(b / m) := by
  have hdiff := differentiableAt_propelledDriftVec_state m b a x u
  have hbridge : coordJacobian (fun y ↦ propelledDriftVec m b a y u) x i j =
      AdjointSensitivity.coordJacobian (fun y ↦ propelledDriftVec m b a y u) x i j :=
    congrFun (congrFun (coordJacobian_eq_adjointSensitivity _ _) i) j
  rw [hbridge, AdjointSensitivity.coordJacobian_apply_eq_fderiv hdiff i j,
    (hasFDerivAt_propelledDriftVec_state m b a x u).fderiv]
  fin_cases i; fin_cases j; simp

/-- Control Jacobian entry of `Papers.arxiv_2302_02464.propelledDriftVec` equals `1 / m`. -/
lemma coordJacobian_propelledDriftVec_control_apply
    (m b a : ℝ) (x u : Fin 1 → ℝ) (i j : Fin 1) :
    coordJacobian (fun w ↦ propelledDriftVec m b a x w) u i j = 1 / m := by
  have hdiff := differentiableAt_propelledDriftVec_control m b a x u
  have hbridge : coordJacobian (fun w ↦ propelledDriftVec m b a x w) u i j =
      AdjointSensitivity.coordJacobian (fun w ↦ propelledDriftVec m b a x w) u i j :=
    congrFun (congrFun (coordJacobian_eq_adjointSensitivity _ _) i) j
  rw [hbridge, AdjointSensitivity.coordJacobian_apply_eq_fderiv hdiff i j,
    (hasFDerivAt_propelledDriftVec_control m b a x u).fderiv]
  fin_cases i; fin_cases j; simp

/-- One-dimensional specialization of `Papers.arxiv_2302_02464.quadraticRunningCost` with unit
`1 × 1` weight matrices recovers `(1 / 2) * (v - v_t) ^ 2 + (α / 2) * u ^ 2`. -/
theorem quadraticRunningCost_propelled_eq (v_t α v u : ℝ) :
    quadraticRunningCost (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ ↦ v_t) α (fun _ ↦ v) (fun _ ↦ u) =
      (1 / 2 : ℝ) * (v - v_t) ^ 2 + (α / 2) * u ^ 2 := by
  rw [quadraticRunningCost_apply]
  simp only [Matrix.one_mulVec, dotProduct, Fin.sum_univ_one, Pi.sub_apply]
  ring

/-- One-dimensional specialization of `Papers.arxiv_2302_02464.quadraticObjective` with unit
`1 × 1` weight matrices equals `Papers.arxiv_2302_02464.propelledCost`. -/
theorem quadraticObjective_propelled_eq_propelledCost (v_t α T : ℝ) (v u : ℝ → ℝ) :
    quadraticObjective (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ ↦ v_t) α T (fun t _ ↦ v t) (fun t _ ↦ u t) =
      propelledCost v_t α T v u := by
  rw [quadraticObjective_apply, propelledCost_apply]
  simp_rw [quadraticRunningCost_propelled_eq]

/-- Equivalence between the lifted vector initial-value problem
`Papers.arxiv_2302_02464.IsStateIVP` on `Fin 1 → ℝ` and the scalar
`Papers.arxiv_2302_02464.IsPropelledStateIVP`. -/
theorem isStateIVP_propelledDriftVec_iff (m b a v_o T : ℝ) (v u : ℝ → ℝ) :
    IsStateIVP (propelledDriftVec m b a) (fun _ ↦ v_o) T (fun t _ ↦ v t) (fun t _ ↦ u t) ↔
      IsPropelledStateIVP m b a v_o T v u := by
  rw [isStateIVP_iff, isPropelledStateIVP_iff]
  refine and_congr ?_ (forall₂_congr fun t _ ↦ ?_)
  · exact ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun _ ↦ h⟩
  · rw [hasDerivAt_pi]
    exact ⟨fun h ↦ by simpa only [propelledDriftVec_apply] using h 0,
      fun h i ↦ by simpa only [propelledDriftVec_apply] using h⟩

/-- For `0 < m` and `0 < α`, the closed-form optimal state, control, and adjoint trajectories
`(propelledOptState, propelledOptControl, propelledOptAdjoint)` lifted to `Fin 1 → ℝ` solve
`Papers.arxiv_2302_02464.IsContinuousHBVP` with unit `1 × 1` weight matrices and drift
`Papers.arxiv_2302_02464.propelledDriftVec`. -/
theorem isContinuousHBVP_propelledOpt {m b a v_o v_t α T : ℝ} (hm : 0 < m) (hα : 0 < α) :
    IsContinuousHBVP (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (fun _ ↦ v_t) α (propelledDriftVec m b a) (fun _ ↦ v_o) T
      (fun t _ ↦ propelledOptState m b a v_o v_t α T t)
      (fun t _ ↦ propelledOptControl m b a v_o v_t α T t)
      (fun t _ ↦ propelledOptAdjoint m b a v_o v_t α T t) := by
  rw [isContinuousHBVP_iff_explicit Matrix.isSymm_one Matrix.isSymm_one
    (fun t _ ↦ differentiableAt_propelledDriftVec_state m b a _ _)
    (fun t _ ↦ differentiableAt_propelledDriftVec_control m b a _ _)]
  refine ⟨funext fun _ ↦ propelledOptState_zero hm hα,
    funext fun _ ↦ propelledOptAdjoint_terminal hm hα, fun t _ ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    refine (hasDerivAt_propelledOptAdjoint (a := a) (v_o := v_o) (v_t := v_t) (T := T)
      hm hα t).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.add_apply, Matrix.one_mulVec, Pi.sub_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_one, Matrix.transpose_apply,
      coordJacobian_propelledDriftVec_state_apply]
    ring
  · rw [hasDerivAt_pi]
    intro _
    simpa only [propelledDriftVec_apply] using
      hasDerivAt_propelledOptState (a := a) (v_o := v_o) (v_t := v_t) (T := T) hm hα t
  · ext i
    fin_cases i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_mulVec, Matrix.mulVec,
      dotProduct, Fin.sum_univ_one, Matrix.transpose_apply,
      coordJacobian_propelledDriftVec_control_apply, Pi.zero_apply]
    rw [propelledOptControl_def]
    have hα_ne : α ≠ 0 := hα.ne'
    field_simp
    ring

/-- For `(m, b, a, v_o, v_t, α, T) = (1, 1, 1, 0, 20, 1, 10)`, the lifted triple
`(propelledOptState, propelledPrintedControl, propelledOptAdjoint)` does **not** solve
`Papers.arxiv_2302_02464.IsContinuousHBVP` with `Papers.arxiv_2302_02464.propelledDriftVec`.
-/
theorem not_isContinuousHBVP_propelledPrintedControl_benchmark :
    ¬ IsContinuousHBVP (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (fun _ ↦ 20) 1 (propelledDriftVec 1 1 1) (fun _ ↦ 0) 10
      (fun t _ ↦ propelledOptState 1 1 1 0 20 1 10 t)
      (fun t _ ↦ propelledPrintedControl 1 1 1 0 20 1 10 t)
      (fun t _ ↦ propelledOptAdjoint 1 1 1 0 20 1 10 t) := by
  intro hhbvp
  exact not_isPropelledStateIVP_propelledPrintedControl_benchmark
    ((isStateIVP_propelledDriftVec_iff 1 1 1 0 10 _ _).mp hhbvp.isStateIVP)

end ScalarBridge

/-! ### 2. Mid-Point Discrete HBVP and Reduced Two-Variable System -/

section MidpointDiscrete

/-- Single time-step equations of the mid-point (MP) discretised Hamiltonian boundary-value problem
for the linear propelled-body OCP with step size `dt` and midpoint thrust control `u_mid`. -/
def IsMidpointStep (m b a v_t α dt : ℝ) (v_prev v_curr lam_prev lam_curr u_mid : ℝ) : Prop :=
  (lam_curr - lam_prev) / dt - (b / m) * ((lam_prev + lam_curr) / 2) +
      (v_prev + v_curr) / 2 - v_t = 0 ∧
    (v_curr - v_prev) / dt + (b / m) * ((v_prev + v_curr) / 2) - (1 / m) * u_mid + a = 0 ∧
    u_mid + (1 / (α * m)) * ((lam_prev + lam_curr) / 2) = 0
lemma isMidpointStep_def (m b a v_t α dt : ℝ) (v_prev v_curr lam_prev lam_curr u_mid : ℝ) :
    IsMidpointStep m b a v_t α dt v_prev v_curr lam_prev lam_curr u_mid =
      ((lam_curr - lam_prev) / dt - (b / m) * ((lam_prev + lam_curr) / 2) +
          (v_prev + v_curr) / 2 - v_t = 0 ∧
        (v_curr - v_prev) / dt + (b / m) * ((v_prev + v_curr) / 2) - (1 / m) * u_mid + a = 0 ∧
        u_mid + (1 / (α * m)) * ((lam_prev + lam_curr) / 2) = 0) := by rfl
@[simp, grind =]
lemma isMidpointStep_iff {m b a v_t α dt v_prev v_curr lam_prev lam_curr u_mid : ℝ} :
    IsMidpointStep m b a v_t α dt v_prev v_curr lam_prev lam_curr u_mid ↔
      (lam_curr - lam_prev) / dt - (b / m) * ((lam_prev + lam_curr) / 2) +
          (v_prev + v_curr) / 2 - v_t = 0 ∧
        (v_curr - v_prev) / dt + (b / m) * ((v_prev + v_curr) / 2) - (1 / m) * u_mid + a = 0 ∧
        u_mid + (1 / (α * m)) * ((lam_prev + lam_curr) / 2) = 0 := by exact Iff.rfl

/-- Full `N`-step mid-point discretised Hamiltonian boundary-value problem with initial velocity
`v 0 = v_o`, terminal adjoint condition `lam (Fin.last N) = 0`, and
`Papers.arxiv_2302_02464.IsMidpointStep` on every panel `k : Fin N`. -/
def IsMidpointHBVP (m b a v_o v_t α dt : ℝ) (N : ℕ)
    (v lam : Fin (N + 1) → ℝ) (u_mid : Fin N → ℝ) : Prop :=
  v 0 = v_o ∧ lam (Fin.last N) = 0 ∧
    ∀ k : Fin N,
      IsMidpointStep m b a v_t α dt
        (v k.castSucc) (v k.succ) (lam k.castSucc) (lam k.succ) (u_mid k)
lemma isMidpointHBVP_def (m b a v_o v_t α dt : ℝ) (N : ℕ)
    (v lam : Fin (N + 1) → ℝ) (u_mid : Fin N → ℝ) :
    IsMidpointHBVP m b a v_o v_t α dt N v lam u_mid =
      (v 0 = v_o ∧ lam (Fin.last N) = 0 ∧
        ∀ k : Fin N,
          IsMidpointStep m b a v_t α dt
            (v k.castSucc) (v k.succ) (lam k.castSucc) (lam k.succ) (u_mid k)) := by rfl
@[simp, grind =]
lemma isMidpointHBVP_iff {m b a v_o v_t α dt : ℝ} {N : ℕ}
    {v lam : Fin (N + 1) → ℝ} {u_mid : Fin N → ℝ} :
    IsMidpointHBVP m b a v_o v_t α dt N v lam u_mid ↔
      v 0 = v_o ∧ lam (Fin.last N) = 0 ∧
        ∀ k : Fin N,
          IsMidpointStep m b a v_t α dt
            (v k.castSucc) (v k.succ) (lam k.castSucc) (lam k.succ) (u_mid k) := by exact Iff.rfl

/-- Initial velocity condition `v 0 = v_o` extracted from
`Papers.arxiv_2302_02464.IsMidpointHBVP`. -/
lemma IsMidpointHBVP.init_eq {m b a v_o v_t α dt : ℝ} {N : ℕ}
    {v lam : Fin (N + 1) → ℝ} {u_mid : Fin N → ℝ}
    (h : IsMidpointHBVP m b a v_o v_t α dt N v lam u_mid) : v 0 = v_o := h.1

/-- Terminal costate condition `lam (Fin.last N) = 0` extracted from
`Papers.arxiv_2302_02464.IsMidpointHBVP`. -/
lemma IsMidpointHBVP.terminal_adjoint_eq_zero {m b a v_o v_t α dt : ℝ} {N : ℕ}
    {v lam : Fin (N + 1) → ℝ} {u_mid : Fin N → ℝ}
    (h : IsMidpointHBVP m b a v_o v_t α dt N v lam u_mid) : lam (Fin.last N) = 0 := h.2.1

/-- Panel `k` mid-point equations extracted from `Papers.arxiv_2302_02464.IsMidpointHBVP`. -/
lemma IsMidpointHBVP.step {m b a v_o v_t α dt : ℝ} {N : ℕ}
    {v lam : Fin (N + 1) → ℝ} {u_mid : Fin N → ℝ}
    (h : IsMidpointHBVP m b a v_o v_t α dt N v lam u_mid) (k : Fin N) :
    IsMidpointStep m b a v_t α dt
      (v k.castSucc) (v k.succ) (lam k.castSucc) (lam k.succ) (u_mid k) := h.2.2 k

private lemma fin_one_fun_eq_iff (f g : Fin 1 → ℝ) : f = g ↔ f 0 = g 0 :=
  ⟨fun h ↦ congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩

/-- For nonzero `m`, `α`, and `dt`, the `τ = 1 / 2` specialization of
`Papers.arxiv_2302_02464.IsTauDiscreteHBVP` on `Fin 1 → ℝ` with unit weight matrices and
`Papers.arxiv_2302_02464.propelledDriftVec` is equivalent to
`Papers.arxiv_2302_02464.IsMidpointHBVP` with midpoint control
`(u k.castSucc + u k.succ) / 2`. -/
theorem isTauDiscreteHBVP_one_half_propelled_iff {m b a v_o v_t α dt : ℝ}
    (hm : m ≠ 0) (hα : α ≠ 0) (hdt : dt ≠ 0) (N : ℕ) (v lam u : Fin (N + 1) → ℝ) :
    IsTauDiscreteHBVP (1 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
        (fun _ ↦ v_t) α (propelledDriftVec m b a) (fun _ ↦ v_o) dt (1 / 2 : ℝ) N
        (fun k _ ↦ v k) (fun k _ ↦ lam k) (fun k _ ↦ u k) ↔
      IsMidpointHBVP m b a v_o v_t α dt N v lam (fun k ↦ (u k.castSucc + u k.succ) / 2) := by
  rw [isTauDiscreteHBVP_one_half_iff, isMidpointHBVP_iff, fin_one_fun_eq_iff, fin_one_fun_eq_iff]
  refine and_congr Iff.rfl (and_congr Iff.rfl (forall_congr' fun k ↦ ?_))
  rw [isMidpointStep_iff]; dsimp only
  rw [fin_one_fun_eq_iff, fin_one_fun_eq_iff, fin_one_fun_eq_iff]
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.zero_apply, smul_eq_mul,
    Matrix.one_mulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.transpose_apply,
    coordJacobian_propelledDriftVec_state_apply, coordJacobian_propelledDriftVec_control_apply,
    propelledDriftVec_apply, propelledDrift_apply]
  refine and_congr ?_ (and_congr ?_ ?_) <;>
    exact ⟨fun h ↦ by field_simp at h ⊢; linarith, fun h ↦ by field_simp at h ⊢; linarith⟩

/-- Auxiliary mid-point rate parameter `p = b / m + 2 / dt`. -/
noncomputable def mpParamP (m b dt : ℝ) : ℝ := b / m + 2 / dt
lemma mpParamP_def (m b dt : ℝ) : mpParamP m b dt = b / m + 2 / dt := by rfl

/-- Auxiliary mid-point rate parameter `q = b / m - 2 / dt`. -/
noncomputable def mpParamQ (m b dt : ℝ) : ℝ := b / m - 2 / dt
lemma mpParamQ_def (m b dt : ℝ) : mpParamQ m b dt = b / m - 2 / dt := by rfl

/-- Auxiliary inverse control-mass coupling parameter `s = 1 / (α * m ^ 2)`. -/
noncomputable def propelledParamS (m α : ℝ) : ℝ := 1 / (α * m ^ 2)
lemma propelledParamS_def (m α : ℝ) : propelledParamS m α = 1 / (α * m ^ 2) := by rfl

/-- For `0 < m` and `0 < α`, the denominator combination `s + p * q` of the mid-point recurrence
equals `propelledGamma m b α ^ 2 - 4 / dt ^ 2`. -/
theorem propelledParamS_add_mpParamP_mul_mpParamQ {m b α dt : ℝ} (hm : 0 < m) (hα : 0 < α) :
    propelledParamS m α + mpParamP m b dt * mpParamQ m b dt =
      propelledGamma m b α ^ 2 - 4 / dt ^ 2 := by
  rw [propelledParamS_def, mpParamP_def, mpParamQ_def, propelledGamma_sq hm hα]; ring

/-- For `0 < m`, `0 < α`, and `0 < dt`, the mid-point recurrence denominator `s + p * q` vanishes
if and only if `propelledGamma m b α = 2 / dt`. -/
theorem propelledParamS_add_mpParamP_mul_mpParamQ_eq_zero_iff {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) :
    propelledParamS m α + mpParamP m b dt * mpParamQ m b dt = 0 ↔
      propelledGamma m b α = 2 / dt := by
  rw [propelledParamS_add_mpParamP_mul_mpParamQ hm hα, sub_eq_zero]
  have hγ : 0 < propelledGamma m b α := propelledGamma_pos hm hα
  have h2dt : 0 < 2 / dt := div_pos zero_lt_two hdt
  have hsq : (2 / dt) ^ 2 = 4 / dt ^ 2 := by ring
  rw [← hsq, sq_eq_sq₀ hγ.le h2dt.le]

private lemma mpDenom_ne_zero {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2) :
    propelledParamS m α + mpParamP m b dt * mpParamQ m b dt ≠ 0 := fun hzero ↦
  hreg (by
    rw [(propelledParamS_add_mpParamP_mul_mpParamQ_eq_zero_iff hm hα hdt).mp hzero,
      div_mul_cancel₀ _ hdt.ne'])

/-- Reduced two-variable mid-point step relation in `(v, λ)` after eliminating the midpoint control
`u_{n - 1 / 2}`. -/
def IsMidpointReducedStep (m b a v_t α dt v_prev v_curr lam_prev lam_curr : ℝ) : Prop :=
  mpParamQ m b dt * lam_curr + mpParamP m b dt * lam_prev - v_prev - v_curr + 2 * v_t = 0 ∧
    mpParamP m b dt * v_curr + mpParamQ m b dt * v_prev +
      propelledParamS m α * lam_prev + propelledParamS m α * lam_curr + 2 * a = 0
lemma isMidpointReducedStep_def (m b a v_t α dt v_prev v_curr lam_prev lam_curr : ℝ) :
    IsMidpointReducedStep m b a v_t α dt v_prev v_curr lam_prev lam_curr =
      (mpParamQ m b dt * lam_curr + mpParamP m b dt * lam_prev - v_prev - v_curr + 2 * v_t = 0 ∧
        mpParamP m b dt * v_curr + mpParamQ m b dt * v_prev +
          propelledParamS m α * lam_prev + propelledParamS m α * lam_curr + 2 * a = 0) := by rfl
@[simp, grind =]
lemma isMidpointReducedStep_iff {m b a v_t α dt v_prev v_curr lam_prev lam_curr : ℝ} :
    IsMidpointReducedStep m b a v_t α dt v_prev v_curr lam_prev lam_curr ↔
      mpParamQ m b dt * lam_curr + mpParamP m b dt * lam_prev - v_prev - v_curr + 2 * v_t = 0 ∧
        mpParamP m b dt * v_curr + mpParamQ m b dt * v_prev +
          propelledParamS m α * lam_prev + propelledParamS m α * lam_curr + 2 * a = 0 := by
  exact Iff.rfl

/-- For nonzero `m` and `α`, `Papers.arxiv_2302_02464.IsMidpointStep` is equivalent to
`Papers.arxiv_2302_02464.IsMidpointReducedStep` together with the explicit midpoint control law
`u_mid = -((lam_prev + lam_curr) / 2) / (α * m)`. -/
theorem isMidpointStep_iff_reduced {m b a v_t α dt v_prev v_curr lam_prev lam_curr u_mid : ℝ}
    (hm : m ≠ 0) (hα : α ≠ 0) :
    IsMidpointStep m b a v_t α dt v_prev v_curr lam_prev lam_curr u_mid ↔
      IsMidpointReducedStep m b a v_t α dt v_prev v_curr lam_prev lam_curr ∧
        u_mid = -((lam_prev + lam_curr) / 2) / (α * m) := by
  rw [isMidpointStep_iff, isMidpointReducedStep_iff, mpParamP_def, mpParamQ_def,
    propelledParamS_def]
  have hlam : -2 * (1 / m * (-((lam_prev + lam_curr) / 2) / (α * m))) =
      1 / (α * m ^ 2) * lam_prev + 1 / (α * m ^ 2) * lam_curr := by field_simp
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hu : u_mid = -((lam_prev + lam_curr) / 2) / (α * m) := by
      rw [one_div_mul_eq_div] at h3; linear_combination h3
    refine ⟨⟨by linear_combination -2 * h1, ?_⟩, hu⟩
    rw [hu] at h2
    linear_combination 2 * h2 + hlam
  · rintro ⟨⟨hr1, hr2⟩, hu⟩
    refine ⟨by linear_combination -(1 / 2) * hr1, ?_, ?_⟩
    · rw [hu]; linear_combination (1 / 2) * hr2 - (1 / 2) * hlam
    · rw [hu]; field_simp; ring

/-- Grid-level equivalence between `Papers.arxiv_2302_02464.IsMidpointHBVP` and the reduced
`(v, λ)` boundary value problem paired with the midpoint control law on every panel
(`m ≠ 0`, `α ≠ 0`). -/
theorem isMidpointHBVP_iff_reduced {m b a v_o v_t α dt : ℝ} (hm : m ≠ 0) (hα : α ≠ 0) (N : ℕ)
    (v lam : Fin (N + 1) → ℝ) (u_mid : Fin N → ℝ) :
    IsMidpointHBVP m b a v_o v_t α dt N v lam u_mid ↔
      v 0 = v_o ∧
        lam (Fin.last N) = 0 ∧
        (∀ k : Fin N,
          IsMidpointReducedStep m b a v_t α dt
            (v k.castSucc) (v k.succ) (lam k.castSucc) (lam k.succ)) ∧
        ∀ k : Fin N, u_mid k = -((lam k.castSucc + lam k.succ) / 2) / (α * m) := by
  rw [isMidpointHBVP_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  simp_rw [isMidpointStep_iff_reduced hm hα, forall_and]

/-- Non-degenerate `N = 1` benchmark witness for `Papers.arxiv_2302_02464.IsMidpointHBVP` on
`(m, b, a, v_o, v_t, α, dt) = (1, 1, 1, 0, 20, 1 / 50, 1 / 10)`, demonstrating that the discrete
mid-point boundary-value problem admits an explicit non-constant trajectory (`v 1 ≠ v 0` and
`lam 0 ≠ 0`). -/
theorem exists_isMidpointHBVP_benchmark_one :
    ∃ (v lam : Fin 2 → ℝ) (u_mid : Fin 1 → ℝ),
      IsMidpointHBVP 1 1 1 0 20 (1 / 50) (1 / 10) 1 v lam u_mid ∧ v 1 ≠ v 0 ∧ lam 0 ≠ 0 := by
  refine ⟨![0, 1958 / 491], ![-842 / 491, 0], ![21050 / 491], ?_, ?_, ?_⟩
  · rw [isMidpointHBVP_iff, Fin.forall_fin_one, isMidpointStep_iff]
    simp only [Fin.last, Fin.castSucc_zero, Matrix.cons_val_zero, Matrix.cons_val_fin_one]
    norm_num
  · norm_num
  · norm_num

end MidpointDiscrete

/-! ### 3. Matrix Recurrence, Symplecticity, Eigenvalues, and Spectral Radius -/

section MatrixAndSpectrum

/-- The `2 × 2` amplification matrix `A` governing the mid-point step recurrence
`z_n = A z_{n - 1} + a` on state-costate pairs `z_n = (v_n, λ_n)`. -/
noncomputable def mpMatrix (m b α dt : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let p := mpParamP m b dt
  let q := mpParamQ m b dt
  let s := propelledParamS m α
  (-1 / (s + p * q)) •
    Matrix.of ![![s + q ^ 2, -s * (p - q)], ![-(p - q), s + p ^ 2]]
lemma mpMatrix_def (m b α dt : ℝ) :
    mpMatrix m b α dt =
      (-1 / (propelledParamS m α + mpParamP m b dt * mpParamQ m b dt)) •
        Matrix.of ![![propelledParamS m α + mpParamQ m b dt ^ 2,
            -propelledParamS m α * (mpParamP m b dt - mpParamQ m b dt)],
          ![-(mpParamP m b dt - mpParamQ m b dt),
            propelledParamS m α + mpParamP m b dt ^ 2]] := by rfl
@[simp, grind =] lemma mpMatrix_apply_zero_zero (m b α dt : ℝ) :
    mpMatrix m b α dt 0 0 =
      (-1 / (propelledParamS m α + mpParamP m b dt * mpParamQ m b dt)) *
        (propelledParamS m α + mpParamQ m b dt ^ 2) := by rfl
@[simp, grind =] lemma mpMatrix_apply_zero_one (m b α dt : ℝ) :
    mpMatrix m b α dt 0 1 =
      (-1 / (propelledParamS m α + mpParamP m b dt * mpParamQ m b dt)) *
        (-propelledParamS m α * (mpParamP m b dt - mpParamQ m b dt)) := by rfl
@[simp, grind =] lemma mpMatrix_apply_one_zero (m b α dt : ℝ) :
    mpMatrix m b α dt 1 0 =
      (-1 / (propelledParamS m α + mpParamP m b dt * mpParamQ m b dt)) *
        (-(mpParamP m b dt - mpParamQ m b dt)) := by rfl
@[simp, grind =] lemma mpMatrix_apply_one_one (m b α dt : ℝ) :
    mpMatrix m b α dt 1 1 =
      (-1 / (propelledParamS m α + mpParamP m b dt * mpParamQ m b dt)) *
        (propelledParamS m α + mpParamP m b dt ^ 2) := by rfl

/-- Affine forcing vector `a : Fin 2 → ℝ` in the mid-point recurrence `z_n = A z_{n - 1} + a`. -/
noncomputable def mpForcingVec (m b a v_t α dt : ℝ) : Fin 2 → ℝ :=
  let p := mpParamP m b dt
  let q := mpParamQ m b dt
  let s := propelledParamS m α
  (-2 / (s + p * q)) • ![q * a - s * v_t, a + p * v_t]
lemma mpForcingVec_def (m b a v_t α dt : ℝ) :
    mpForcingVec m b a v_t α dt =
      (-2 / (propelledParamS m α + mpParamP m b dt * mpParamQ m b dt)) •
        ![mpParamQ m b dt * a - propelledParamS m α * v_t, a + mpParamP m b dt * v_t] := by rfl
@[simp, grind =] lemma mpForcingVec_apply_zero (m b a v_t α dt : ℝ) :
    mpForcingVec m b a v_t α dt 0 =
      (-2 / (propelledParamS m α + mpParamP m b dt * mpParamQ m b dt)) *
        (mpParamQ m b dt * a - propelledParamS m α * v_t) := by rfl
@[simp, grind =] lemma mpForcingVec_apply_one (m b a v_t α dt : ℝ) :
    mpForcingVec m b a v_t α dt 1 =
      (-2 / (propelledParamS m α + mpParamP m b dt * mpParamQ m b dt)) *
        (a + mpParamP m b dt * v_t) := by rfl

/-- Whenever `0 < m`, `0 < α`, `0 < dt`, and `propelledGamma m b α * dt ≠ 2`, the reduced mid-point
step relation on `z_prev, z_curr : Fin 2 → ℝ` is equivalent to the explicit affine matrix recurrence
`z_curr = (mpMatrix m b α dt).mulVec z_prev + mpForcingVec m b a v_t α dt`. -/
theorem isMidpointReducedStep_iff_mulVec {m b a v_t α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2)
    (z_prev z_curr : Fin 2 → ℝ) :
    IsMidpointReducedStep m b a v_t α dt (z_prev 0) (z_curr 0) (z_prev 1) (z_curr 1) ↔
      z_curr = (mpMatrix m b α dt).mulVec z_prev + mpForcingVec m b a v_t α dt := by
  have hD : propelledParamS m α + mpParamP m b dt * mpParamQ m b dt ≠ 0 :=
    mpDenom_ne_zero hm hα hdt hreg
  rw [isMidpointReducedStep_iff]
  have hvec_iff : z_curr = (mpMatrix m b α dt).mulVec z_prev + mpForcingVec m b a v_t α dt ↔
      (propelledParamS m α + mpParamP m b dt * mpParamQ m b dt) * z_curr 0 =
          -((propelledParamS m α + mpParamQ m b dt ^ 2) * z_prev 0 +
            (-propelledParamS m α * (mpParamP m b dt - mpParamQ m b dt)) * z_prev 1) -
            2 * (mpParamQ m b dt * a - propelledParamS m α * v_t) ∧
        (propelledParamS m α + mpParamP m b dt * mpParamQ m b dt) * z_curr 1 =
          -(-(mpParamP m b dt - mpParamQ m b dt) * z_prev 0 +
            (propelledParamS m α + mpParamP m b dt ^ 2) * z_prev 1) -
            2 * (a + mpParamP m b dt * v_t) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      mpMatrix_apply_zero_zero, mpMatrix_apply_zero_one, mpMatrix_apply_one_zero,
      mpMatrix_apply_one_one, mpForcingVec_apply_zero, mpForcingVec_apply_one]
    refine and_congr ?_ ?_ <;>
      · constructor <;> intro h
        · field_simp [hD] at h; linarith
        · field_simp [hD]; linarith
  rw [hvec_iff]
  set p := mpParamP m b dt
  set q := mpParamQ m b dt
  set s := propelledParamS m α
  constructor
  · rintro ⟨hr1, hr2⟩
    constructor
    · linear_combination -s * hr1 + q * hr2
    · linear_combination p * hr1 + hr2
  · rintro ⟨hv, hlam⟩
    have hr1 : (s + p * q) * (q * z_curr 1 + p * z_prev 1 - z_prev 0 - z_curr 0 + 2 * v_t) = 0 := by
      linear_combination q * hlam - hv
    have hr2 : (s + p * q) *
        (p * z_curr 0 + q * z_prev 0 + s * z_prev 1 + s * z_curr 1 + 2 * a) = 0 := by
      linear_combination p * hv + s * hlam
    exact ⟨(mul_eq_zero.mp hr1).resolve_left hD, (mul_eq_zero.mp hr2).resolve_left hD⟩

/-- Grid-level equivalence between `Papers.arxiv_2302_02464.IsMidpointHBVP` and the explicit
affine matrix recurrence `z_{k + 1} = A z_k + a` paired with the boundary conditions and midpoint
control law (`0 < m`, `0 < α`, `0 < dt`, `propelledGamma m b α * dt ≠ 2`). -/
theorem isMidpointHBVP_iff_mulVec {m b a v_o v_t α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2)
    (N : ℕ) (v lam : Fin (N + 1) → ℝ) (u_mid : Fin N → ℝ) :
    IsMidpointHBVP m b a v_o v_t α dt N v lam u_mid ↔
      v 0 = v_o ∧
        lam (Fin.last N) = 0 ∧
        (∀ k : Fin N,
          ![v k.succ, lam k.succ] =
            (mpMatrix m b α dt).mulVec ![v k.castSucc, lam k.castSucc] +
              mpForcingVec m b a v_t α dt) ∧
        ∀ k : Fin N, u_mid k = -((lam k.castSucc + lam k.succ) / 2) / (α * m) := by
  rw [isMidpointHBVP_iff_reduced hm.ne' hα.ne']
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
    forall_congr' fun k ↦ ?_
  simpa using isMidpointReducedStep_iff_mulVec hm hα hdt hreg
    ![v k.castSucc, lam k.castSucc] ![v k.succ, lam k.succ]

/-- The continuous-time particular equilibrium `![v_p, λ_p]` is a fixed point of the mid-point
affine recurrence for every non-singular step size `dt > 0`. -/
theorem mpMatrix_mulVec_particular_add_mpForcingVec {m b a v_t α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2) :
    (mpMatrix m b α dt).mulVec
        ![propelledParticularState m b a v_t α, propelledParticularAdjoint m b a v_t α] +
      mpForcingVec m b a v_t α dt =
      ![propelledParticularState m b a v_t α, propelledParticularAdjoint m b a v_t α] := by
  symm
  rw [← isMidpointReducedStep_iff_mulVec hm hα hdt hreg]
  simp only [isMidpointReducedStep_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
    mpParamP_def, mpParamQ_def, propelledParamS_def]
  have hp1 := propelledParticularState_sub_b_div_m_mul_particularAdjoint
    (b := b) (a := a) (v_t := v_t) hm hα
  have hp2 := b_div_m_mul_particularState_add_particularAdjoint_div_eq_neg
    (b := b) (a := a) (v_t := v_t) hm hα
  exact ⟨by linear_combination -2 * hp1, by linear_combination 2 * hp2⟩

/-- Symplectic unit-determinant identity: for `0 < m`, `0 < α`, `0 < dt`, and
`propelledGamma m b α * dt ≠ 2`, `(mpMatrix m b α dt).det = 1`. -/
theorem det_mpMatrix {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2) :
    (mpMatrix m b α dt).det = 1 := by
  have hD : propelledParamS m α + mpParamP m b dt * mpParamQ m b dt ≠ 0 :=
    mpDenom_ne_zero hm hα hdt hreg
  rw [Matrix.det_fin_two, mpMatrix_apply_zero_zero, mpMatrix_apply_zero_one,
    mpMatrix_apply_one_zero, mpMatrix_apply_one_one]
  field_simp [hD]
  ring

/-- For `0 < m`, `0 < α`, `0 < dt`, and `propelledGamma m b α * dt ≠ 2`, the linear phase-space map
induced by `Papers.arxiv_2302_02464.mpMatrix` on `ℝ × ℝ` satisfies
`SeparableSplitting.IsSymplecticLinear`. -/
theorem isSymplecticLinear_mpMatrix {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2) :
    SeparableSplitting.IsSymplecticLinear
      (VariationalIntegrator.matrixToProdCLM (mpMatrix m b α dt)) :=
  (VariationalIntegrator.isSymplecticLinear_matrixToProdCLM_iff _).mpr
    (det_mpMatrix hm hα hdt hreg)

/-- For `0 < m`, `0 < α`, `0 < dt`, and `propelledGamma m b α * dt ≠ 2`, the linear phase-space map
induced by `Papers.arxiv_2302_02464.mpMatrix` preserves `TauCeti.stdSymplecticForm` on `ℝ × ℝ`.
-/
theorem stdSymplecticForm_mpMatrix {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2)
    (u v : ℝ × ℝ) :
    TauCeti.stdSymplecticForm
        (VariationalIntegrator.matrixToProdCLM (mpMatrix m b α dt) u)
        (VariationalIntegrator.matrixToProdCLM (mpMatrix m b α dt) v) =
      TauCeti.stdSymplecticForm u v :=
  (VariationalIntegrator.stdSymplecticForm_matrixToProdCLM_iff _).mpr
    (det_mpMatrix hm hα hdt hreg) u v

/-- First eigenvalue `e_1 = (2 + γ * dt) / (2 - γ * dt)` of
`Papers.arxiv_2302_02464.mpMatrix`. -/
noncomputable def mpEigFirst (m b α dt : ℝ) : ℝ :=
  (2 + propelledGamma m b α * dt) / (2 - propelledGamma m b α * dt)
lemma mpEigFirst_def (m b α dt : ℝ) :
    mpEigFirst m b α dt = (2 + propelledGamma m b α * dt) / (2 - propelledGamma m b α * dt) := by
      rfl

/-- Second eigenvalue `e_2 = (2 - γ * dt) / (2 + γ * dt)` of
`Papers.arxiv_2302_02464.mpMatrix`. -/
noncomputable def mpEigSecond (m b α dt : ℝ) : ℝ :=
  (2 - propelledGamma m b α * dt) / (2 + propelledGamma m b α * dt)
lemma mpEigSecond_def (m b α dt : ℝ) :
    mpEigSecond m b α dt = (2 - propelledGamma m b α * dt) / (2 + propelledGamma m b α * dt) := by
      rfl

/-- Reciprocal-pair identity `e_1 * e_2 = 1` for the two mid-point eigenvalues when
`0 < m`, `0 < α`, `0 < dt`, and `propelledGamma m b α * dt ≠ 2`. -/
theorem mpEigFirst_mul_mpEigSecond {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2) :
    mpEigFirst m b α dt * mpEigSecond m b α dt = 1 := by
  have hpos : 2 + propelledGamma m b α * dt ≠ 0 := by
    linarith [mul_pos (propelledGamma_pos (b := b) hm hα) hdt]
  have hneg : 2 - propelledGamma m b α * dt ≠ 0 := sub_ne_zero.mpr hreg.symm
  rw [mpEigFirst_def, mpEigSecond_def]
  field_simp [hpos, hneg]

/-- For `0 < m`, `0 < α`, `0 < dt`, and `propelledGamma m b α * dt ≠ 2`, the two real eigenvalues
`Papers.arxiv_2302_02464.mpEigFirst` and `Papers.arxiv_2302_02464.mpEigSecond` are distinct. -/
theorem mpEigFirst_ne_mpEigSecond {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2) :
    mpEigFirst m b α dt ≠ mpEigSecond m b α dt := by
  intro heq
  have hγdt : 0 < propelledGamma m b α * dt := mul_pos (propelledGamma_pos (b := b) hm hα) hdt
  have hpos : 2 + propelledGamma m b α * dt ≠ 0 := by linarith
  have hneg : 2 - propelledGamma m b α * dt ≠ 0 := sub_ne_zero.mpr hreg.symm
  rw [mpEigFirst_def, mpEigSecond_def, div_eq_div_iff hneg hpos] at heq
  linarith

private lemma trace_mpMatrix_eq_sum_mpEig {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2) :
    (mpMatrix m b α dt).trace = mpEigFirst m b α dt + mpEigSecond m b α dt := by
  have hγdt : 0 < propelledGamma m b α * dt := mul_pos (propelledGamma_pos (b := b) hm hα) hdt
  have hpos : 2 + propelledGamma m b α * dt ≠ 0 := by linarith
  have hneg : 2 - propelledGamma m b α * dt ≠ 0 := sub_ne_zero.mpr hreg.symm
  have hdt_ne : dt ≠ 0 := hdt.ne'
  have hD_eq : propelledParamS m α + mpParamP m b dt * mpParamQ m b dt =
      propelledGamma m b α ^ 2 - 4 / dt ^ 2 :=
    propelledParamS_add_mpParamP_mul_mpParamQ hm hα
  have hD_ne : propelledGamma m b α ^ 2 - 4 / dt ^ 2 ≠ 0 := by
    rw [← hD_eq]; exact mpDenom_ne_zero hm hα hdt hreg
  have hsum : 2 * propelledParamS m α + mpParamQ m b dt ^ 2 + mpParamP m b dt ^ 2 =
      2 * propelledGamma m b α ^ 2 + 8 / dt ^ 2 := by
    rw [propelledParamS_def, mpParamP_def, mpParamQ_def, propelledGamma_sq hm hα]
    ring
  rw [Matrix.trace_fin_two, mpMatrix_apply_zero_zero, mpMatrix_apply_one_one, ← mul_add, hD_eq,
    mpEigFirst_def, mpEigSecond_def]
  have hnum : propelledParamS m α + mpParamQ m b dt ^ 2 +
      (propelledParamS m α + mpParamP m b dt ^ 2) =
      2 * propelledGamma m b α ^ 2 + 8 / dt ^ 2 := by
    linarith [hsum]
  have lhs_eq : -1 / (propelledGamma m b α ^ 2 - 4 / dt ^ 2) *
      (2 * propelledGamma m b α ^ 2 + 8 / dt ^ 2) =
      -(2 * propelledGamma m b α ^ 2 + 8 / dt ^ 2) /
        (propelledGamma m b α ^ 2 - 4 / dt ^ 2) := by
    ring
  rw [hnum, lhs_eq, div_add_div _ _ hneg hpos, div_eq_div_iff hD_ne (mul_ne_zero hneg hpos)]
  field_simp [hdt_ne]
  ring

/-- Factored characteristic polynomial `(X - C e_1) * (X - C e_2)` of
`Papers.arxiv_2302_02464.mpMatrix` over `ℝ` when `0 < m`, `0 < α`, `0 < dt`, and
`propelledGamma m b α * dt ≠ 2`. -/
theorem charpoly_mpMatrix {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2) :
    (mpMatrix m b α dt).charpoly =
      (Polynomial.X - Polynomial.C (mpEigFirst m b α dt)) *
        (Polynomial.X - Polynomial.C (mpEigSecond m b α dt)) := by
  have hdet : (mpMatrix m b α dt).det = mpEigFirst m b α dt * mpEigSecond m b α dt :=
    (det_mpMatrix hm hα hdt hreg).trans (mpEigFirst_mul_mpEigSecond hm hα hdt hreg).symm
  rw [Matrix.charpoly_fin_two, trace_mpMatrix_eq_sum_mpEig hm hα hdt hreg, hdet, map_add, map_mul]
  ring

/-- Real spectrum of `Papers.arxiv_2302_02464.mpMatrix` for `0 < m`, `0 < α`, `0 < dt`, and
`propelledGamma m b α * dt ≠ 2`. -/
theorem spectrum_real_mpMatrix {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2) :
    spectrum ℝ (mpMatrix m b α dt) = {mpEigFirst m b α dt, mpEigSecond m b α dt} := by
  ext r
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_mpMatrix hm hα hdt hreg]
  simp [sub_eq_zero]

/-- Complex spectrum of `(mpMatrix m b α dt).map Complex.ofReal` for `0 < m`, `0 < α`, `0 < dt`,
and `propelledGamma m b α * dt ≠ 2`, confirming that `mpMatrix` has no non-real eigenvalues. -/
theorem spectrum_complex_mpMatrix {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2) :
    spectrum ℂ ((mpMatrix m b α dt).map Complex.ofReal) =
      {(mpEigFirst m b α dt : ℂ), (mpEigSecond m b α dt : ℂ)} := by
  let AC : Matrix (Fin 2) (Fin 2) ℂ := (mpMatrix m b α dt).map Complex.ofReal
  have htr : AC.trace = (mpEigFirst m b α dt : ℂ) + (mpEigSecond m b α dt : ℂ) := by
    rw [Matrix.trace_fin_two]
    change Complex.ofReal (mpMatrix m b α dt 0 0) + Complex.ofReal (mpMatrix m b α dt 1 1) = _
    rw [← Complex.ofReal_add, ← Matrix.trace_fin_two, trace_mpMatrix_eq_sum_mpEig hm hα hdt hreg,
      Complex.ofReal_add]
  have hdet : AC.det = (mpEigFirst m b α dt : ℂ) * (mpEigSecond m b α dt : ℂ) := by
    rw [Matrix.det_fin_two]
    change Complex.ofReal (mpMatrix m b α dt 0 0) * Complex.ofReal (mpMatrix m b α dt 1 1) -
      Complex.ofReal (mpMatrix m b α dt 0 1) * Complex.ofReal (mpMatrix m b α dt 1 0) = _
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, ← Matrix.det_fin_two,
      det_mpMatrix hm hα hdt hreg, ← mpEigFirst_mul_mpEigSecond hm hα hdt hreg, Complex.ofReal_mul]
  have hchar : AC.charpoly =
      (Polynomial.X - Polynomial.C (mpEigFirst m b α dt : ℂ)) *
        (Polynomial.X - Polynomial.C (mpEigSecond m b α dt : ℂ)) := by
    rw [Matrix.charpoly_fin_two, htr, hdet, map_add, map_mul]
    ring
  ext z
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar]
  simp [sub_eq_zero]

/-- For `0 < m`, `0 < α`, `0 < dt`, and `propelledGamma m b α * dt ≠ 2`, the spectral radius value
`(2 + propelledGamma m b α * dt) / |2 - propelledGamma m b α * dt|` strictly exceeds `1`. -/
theorem one_lt_mpSpectralRadiusVal {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2) :
    1 < (2 + propelledGamma m b α * dt) / |2 - propelledGamma m b α * dt| := by
  have hγdt : 0 < propelledGamma m b α * dt := mul_pos (propelledGamma_pos (b := b) hm hα) hdt
  have habs_pos : 0 < |2 - propelledGamma m b α * dt| :=
    abs_pos.mpr (sub_ne_zero.mpr hreg.symm)
  rw [one_lt_div habs_pos, abs_lt]
  constructor <;> linarith

private lemma abs_mpEigFirst_eq {m b α dt : ℝ} (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) :
    |mpEigFirst m b α dt| = (2 + propelledGamma m b α * dt) / |2 - propelledGamma m b α * dt| := by
  have hnum_pos : 0 < 2 + propelledGamma m b α * dt := by
    linarith [mul_pos (propelledGamma_pos (b := b) hm hα) hdt]
  rw [mpEigFirst_def, abs_div, abs_of_pos hnum_pos]

private lemma abs_mpEigSecond_le_abs_mpEigFirst {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2) :
    |mpEigSecond m b α dt| ≤ |mpEigFirst m b α dt| := by
  have hγdt : 0 < propelledGamma m b α * dt := mul_pos (propelledGamma_pos hm hα) hdt
  have hnum_pos : 0 < 2 + propelledGamma m b α * dt := by linarith
  have habs_lt : |2 - propelledGamma m b α * dt| < 2 + propelledGamma m b α * dt :=
    abs_lt.mpr ⟨by linarith, by linarith⟩
  have hsecond_lt_one : |mpEigSecond m b α dt| < 1 := by
    rw [mpEigSecond_def, abs_div, abs_of_pos hnum_pos]
    exact (div_lt_one hnum_pos).mpr habs_lt
  have hone_lt_first : 1 < |mpEigFirst m b α dt| := by
    rw [abs_mpEigFirst_eq hm hα hdt]
    exact one_lt_mpSpectralRadiusVal hm hα hdt hreg
  linarith

/-- Exact real spectral radius of `Papers.arxiv_2302_02464.mpMatrix` for `0 < m`, `0 < α`,
`0 < dt`, and `propelledGamma m b α * dt ≠ 2`. -/
theorem spectralRadius_real_mpMatrix {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2) :
    spectralRadius ℝ (mpMatrix m b α dt) =
      ENNReal.ofReal ((2 + propelledGamma m b α * dt) / |2 - propelledGamma m b α * dt|) := by
  rw [spectralRadius_eq_of_unital, spectrum_real_mpMatrix hm hα hdt hreg, iSup_insert,
    iSup_singleton, ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq, coe_nnNorm, coe_nnNorm,
    Real.norm_eq_abs, Real.norm_eq_abs,
    sup_eq_left.mpr (ENNReal.ofReal_le_ofReal (abs_mpEigSecond_le_abs_mpEigFirst hm hα hdt hreg)),
    abs_mpEigFirst_eq hm hα hdt]

/-- Exact complex spectral radius of `(mpMatrix m b α dt).map Complex.ofReal` for `0 < m`,
`0 < α`, `0 < dt`, and `propelledGamma m b α * dt ≠ 2`. -/
theorem spectralRadius_complex_mpMatrix {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2) :
    spectralRadius ℂ ((mpMatrix m b α dt).map Complex.ofReal) =
      ENNReal.ofReal ((2 + propelledGamma m b α * dt) / |2 - propelledGamma m b α * dt|) := by
  rw [spectralRadius_eq_of_unital, spectrum_complex_mpMatrix hm hα hdt hreg, iSup_insert,
    iSup_singleton, ENNReal.coe_nnreal_eq, ENNReal.coe_nnreal_eq, coe_nnNorm, coe_nnNorm,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sup_eq_left.mpr (ENNReal.ofReal_le_ofReal (abs_mpEigSecond_le_abs_mpEigFirst hm hα hdt hreg)),
    abs_mpEigFirst_eq hm hα hdt]

/-- For every admissible positive tuple `(m, α, dt)` with `propelledGamma m b α * dt ≠ 2`, the
spectral radius of `Papers.arxiv_2302_02464.mpMatrix` strictly exceeds `1`. -/
theorem one_lt_spectralRadius_mpMatrix {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2) :
    1 < spectralRadius ℝ (mpMatrix m b α dt) := by
  rw [spectralRadius_real_mpMatrix hm hα hdt hreg, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans
    (one_lt_mpSpectralRadiusVal hm hα hdt hreg))).mpr
    (one_lt_mpSpectralRadiusVal hm hα hdt hreg)

/-- No admissible positive tuple `(m, α, dt)` with `propelledGamma m b α * dt ≠ 2` satisfies the
forward-marching stability bound `spectralRadius ℝ (mpMatrix m b α dt) ≤ 1`. -/
theorem not_spectralRadius_mpMatrix_le_one {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2) :
    ¬ spectralRadius ℝ (mpMatrix m b α dt) ≤ 1 :=
  not_le_of_gt (one_lt_spectralRadius_mpMatrix hm hα hdt hreg)

/-- Far-from-singularity spectral-radius bound (Section 3.1, line 254): whenever `0 < m`, `0 < α`,
`0 < dt`, and `1 < R` (for instance `R = 10 ^ ε` with `ε > 0`, corresponding to
`|log₁₀ (γ * dt / 2)| > ε`), the regime `γ * dt < 2 / R ∨ 2 * R < γ * dt` avoids the
singularity `γ * dt = 2` and forces
`spectralRadius ℝ (mpMatrix m b α dt) < ENNReal.ofReal ((R + 1) / (R - 1))`. -/
theorem spectralRadius_mpMatrix_lt_of_far {m b α dt R : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hR : 1 < R)
    (hfar : propelledGamma m b α * dt < 2 / R ∨ 2 * R < propelledGamma m b α * dt) :
    propelledGamma m b α * dt ≠ 2 ∧
      spectralRadius ℝ (mpMatrix m b α dt) < ENNReal.ofReal ((R + 1) / (R - 1)) := by
  have hR_pos : 0 < R := zero_lt_one.trans hR
  have hR_sub : 0 < R - 1 := sub_pos.mpr hR
  have htwo_div_R : 2 / R < 2 := (div_lt_iff₀ hR_pos).mpr (by linarith)
  have htwo_lt_twoR : 2 < 2 * R := by linarith
  have hreg : propelledGamma m b α * dt ≠ 2 := by
    rcases hfar with hlt | hgt <;> linarith
  refine ⟨hreg, ?_⟩
  rw [spectralRadius_real_mpMatrix hm hα hdt hreg]
  refine (ENNReal.ofReal_lt_ofReal_iff (div_pos (by linarith) hR_sub)).mpr ?_
  rcases hfar with hlt | hgt
  · have hpos : 0 < 2 - propelledGamma m b α * dt := by linarith
    rw [abs_of_pos hpos, div_lt_div_iff₀ hpos hR_sub]
    have hmul : propelledGamma m b α * dt * R < 2 := (lt_div_iff₀ hR_pos).mp hlt
    linarith
  · have hneg : 2 - propelledGamma m b α * dt < 0 := by linarith
    rw [abs_of_neg hneg, div_lt_div_iff₀ (neg_pos.mpr hneg) hR_sub]
    linarith

end MatrixAndSpectrum

/-! ### 4. Oscillation Threshold `α_{th,MP}` and Supercritical Step-Size Regime -/

section OscillationThreshold

/-- Unconditional characteristic-rate criterion for oscillatory mid-point eigenvalues: for
`0 < m`, `0 < α`, and `0 < dt`, both `mpEigFirst` and `mpEigSecond` are strictly negative if and
only if `2 / dt < propelledGamma m b α`. -/
theorem mpEig_neg_iff_gamma {m b α dt : ℝ} (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) :
    (mpEigFirst m b α dt < 0 ∧ mpEigSecond m b α dt < 0) ↔ 2 / dt < propelledGamma m b α := by
  have hpos : 0 < 2 + propelledGamma m b α * dt := by
    linarith [mul_pos (propelledGamma_pos (b := b) hm hα) hdt]
  rw [mpEigFirst_def, mpEigSecond_def, div_lt_iff₀ hdt]
  constructor
  · rintro ⟨_, h2⟩
    have hsub_neg : 2 - propelledGamma m b α * dt < 0 := by
      exact (div_neg_iff.mp h2).elim (fun h ↦ by linarith) (fun h ↦ h.1)
    linarith
  · intro hlt
    have hsub_neg : 2 - propelledGamma m b α * dt < 0 := by linarith
    exact ⟨div_neg_of_pos_of_neg hpos hsub_neg, div_neg_of_neg_of_pos hsub_neg hpos⟩

/-- Squared-rate criterion for oscillatory mid-point eigenvalues: for `0 < m`, `0 < α`, and
`0 < dt`, both `mpEigFirst` and `mpEigSecond` are strictly negative if and only if
`0 < propelledGamma m b α ^ 2 - 4 / dt ^ 2`. -/
theorem mpEig_neg_iff_gamma_sq {m b α dt : ℝ} (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) :
    (mpEigFirst m b α dt < 0 ∧ mpEigSecond m b α dt < 0) ↔
      0 < propelledGamma m b α ^ 2 - 4 / dt ^ 2 := by
  rw [mpEig_neg_iff_gamma hm hα hdt, sub_pos]
  have hγ : 0 < propelledGamma m b α := propelledGamma_pos (b := b) hm hα
  have h2dt : 0 < 2 / dt := div_pos zero_lt_two hdt
  have hsq : (2 / dt) ^ 2 = 4 / dt ^ 2 := by ring
  rw [← hsq, sq_lt_sq₀ h2dt.le hγ.le]

/-- Unconditional characteristic-rate criterion for non-oscillatory mid-point eigenvalues: for
`0 < m`, `0 < α`, and `0 < dt`, both `mpEigFirst` and `mpEigSecond` are strictly positive if and
only if `propelledGamma m b α < 2 / dt`. -/
theorem mpEig_pos_iff_gamma {m b α dt : ℝ} (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) :
    (0 < mpEigFirst m b α dt ∧ 0 < mpEigSecond m b α dt) ↔ propelledGamma m b α < 2 / dt := by
  have hpos : 0 < 2 + propelledGamma m b α * dt := by
    linarith [mul_pos (propelledGamma_pos (b := b) hm hα) hdt]
  rw [mpEigFirst_def, mpEigSecond_def, lt_div_iff₀ hdt]
  constructor
  · rintro ⟨_, h2⟩
    have hsub_pos : 0 < 2 - propelledGamma m b α * dt := (div_pos_iff_of_pos_right hpos).mp h2
    linarith
  · intro hlt
    have hsub_pos : 0 < 2 - propelledGamma m b α * dt := by linarith
    exact ⟨div_pos hpos hsub_pos, div_pos hsub_pos hpos⟩

/-- Squared-rate criterion for non-oscillatory mid-point eigenvalues: for `0 < m`, `0 < α`, and
`0 < dt`, both `mpEigFirst` and `mpEigSecond` are strictly positive if and only if
`propelledGamma m b α ^ 2 - 4 / dt ^ 2 < 0`. -/
theorem mpEig_pos_iff_gamma_sq {m b α dt : ℝ} (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) :
    (0 < mpEigFirst m b α dt ∧ 0 < mpEigSecond m b α dt) ↔
      propelledGamma m b α ^ 2 - 4 / dt ^ 2 < 0 := by
  rw [mpEig_pos_iff_gamma hm hα hdt, sub_neg]
  have hγ : 0 < propelledGamma m b α := propelledGamma_pos hm hα
  have h2dt : 0 < 2 / dt := div_pos zero_lt_two hdt
  have hsq : (2 / dt) ^ 2 = 4 / dt ^ 2 := by ring
  rw [← hsq, sq_lt_sq₀ hγ.le h2dt.le]

/-- Mid-point regularization oscillation threshold
`α_{th,MP} = dt ^ 2 / (4 * m ^ 2 - b ^ 2 * dt ^ 2)`. -/
noncomputable def mpAlphaThreshold (m b dt : ℝ) : ℝ :=
  dt ^ 2 / (4 * m ^ 2 - b ^ 2 * dt ^ 2)
lemma mpAlphaThreshold_def (m b dt : ℝ) :
    mpAlphaThreshold m b dt = dt ^ 2 / (4 * m ^ 2 - b ^ 2 * dt ^ 2) := by rfl

private lemma four_mul_sq_sub_pos {m b dt : ℝ}
    (hb : 0 ≤ b) (hdt : 0 < dt) (hstep : b * dt < 2 * m) :
    0 < 4 * m ^ 2 - b ^ 2 * dt ^ 2 := by
  have hbdt_nn : 0 ≤ b * dt := mul_nonneg hb hdt.le
  nlinarith

private lemma gamma_sq_sub_four_div_dt_sq_eq {m b α dt : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) :
    propelledGamma m b α ^ 2 - 4 / dt ^ 2 =
      (dt ^ 2 - α * (4 * m ^ 2 - b ^ 2 * dt ^ 2)) / (α * m ^ 2 * dt ^ 2) := by
  have hm_ne : m ≠ 0 := hm.ne'; have hα_ne : α ≠ 0 := hα.ne'; have hdt_ne : dt ≠ 0 := hdt.ne'
  rw [propelledGamma_sq hm hα]; field_simp; ring

/-- Under a subcritical step size `b * dt < 2 * m` (`0 ≤ b`, `0 < dt`), the mid-point
regularization threshold `Papers.arxiv_2302_02464.mpAlphaThreshold m b dt` is strictly positive.
-/
theorem mpAlphaThreshold_pos {m b dt : ℝ}
    (hb : 0 ≤ b) (hdt : 0 < dt) (hstep : b * dt < 2 * m) :
    0 < mpAlphaThreshold m b dt := by
  rw [mpAlphaThreshold_def]
  exact div_pos (sq_pos_of_pos hdt) (four_mul_sq_sub_pos hb hdt hstep)

/-- Under a subcritical step size `b * dt < 2 * m` (`0 < m`, `0 ≤ b`, `0 < α`, `0 < dt`), the
singularity condition `propelledGamma m b α = 2 / dt` holds if and only if
`α = mpAlphaThreshold m b dt`. -/
theorem propelledGamma_eq_two_div_dt_iff {m b α dt : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hα : 0 < α) (hdt : 0 < dt) (hstep : b * dt < 2 * m) :
    propelledGamma m b α = 2 / dt ↔ α = mpAlphaThreshold m b dt := by
  have hscale_ne : α * m ^ 2 * dt ^ 2 ≠ 0 := by positivity
  have hden_pos : 0 < 4 * m ^ 2 - b ^ 2 * dt ^ 2 := four_mul_sq_sub_pos hb hdt hstep
  rw [← propelledParamS_add_mpParamP_mul_mpParamQ_eq_zero_iff hm hα hdt,
    propelledParamS_add_mpParamP_mul_mpParamQ hm hα, gamma_sq_sub_four_div_dt_sq_eq hm hα hdt,
    div_eq_zero_iff, mpAlphaThreshold_def, eq_div_iff hden_pos.ne']
  exact ⟨fun h ↦ by linarith [h.resolve_right hscale_ne], fun h ↦ Or.inl (by linarith)⟩

/-- Under a subcritical step size `b * dt < 2 * m` (`0 < m`, `0 ≤ b`, `0 < α`, `0 < dt`), both
mid-point eigenvalues are strictly negative (oscillatory response) if and only if
`α < mpAlphaThreshold m b dt`. -/
theorem mpEig_neg_iff_lt_mpAlphaThreshold {m b α dt : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hα : 0 < α) (hdt : 0 < dt) (hstep : b * dt < 2 * m) :
    (mpEigFirst m b α dt < 0 ∧ mpEigSecond m b α dt < 0) ↔ α < mpAlphaThreshold m b dt := by
  have hscale_pos : 0 < α * m ^ 2 * dt ^ 2 := by positivity
  have hden_pos : 0 < 4 * m ^ 2 - b ^ 2 * dt ^ 2 := four_mul_sq_sub_pos hb hdt hstep
  rw [mpEig_neg_iff_gamma_sq hm hα hdt, gamma_sq_sub_four_div_dt_sq_eq hm hα hdt,
    div_pos_iff_of_pos_right hscale_pos, sub_pos, mpAlphaThreshold_def, lt_div_iff₀ hden_pos]

/-- Under a subcritical step size `b * dt < 2 * m` (`0 < m`, `0 ≤ b`, `0 < α`, `0 < dt`), both
mid-point eigenvalues are strictly positive (non-oscillatory response) if and only if
`mpAlphaThreshold m b dt < α`. -/
theorem mpEig_pos_iff_gt_mpAlphaThreshold {m b α dt : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hα : 0 < α) (hdt : 0 < dt) (hstep : b * dt < 2 * m) :
    (0 < mpEigFirst m b α dt ∧ 0 < mpEigSecond m b α dt) ↔ mpAlphaThreshold m b dt < α := by
  have hscale_pos : 0 < α * m ^ 2 * dt ^ 2 := by positivity
  have hden_pos : 0 < 4 * m ^ 2 - b ^ 2 * dt ^ 2 := four_mul_sq_sub_pos hb hdt hstep
  rw [mpEig_pos_iff_gamma_sq hm hα hdt, gamma_sq_sub_four_div_dt_sq_eq hm hα hdt, div_neg_iff,
    mpAlphaThreshold_def, div_lt_iff₀ hden_pos]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ by linarith) (fun h2 ↦ by linarith),
    fun h ↦ Or.inr ⟨by linarith, hscale_pos⟩⟩

/-- Supercritical step-size negativity: when `0 < m`, `0 < α`, `0 < dt`, and `2 * m ≤ b * dt`,
both `mpEigFirst m b α dt` and `mpEigSecond m b α dt` are strictly negative for every `α > 0`. -/
theorem mpEig_neg_of_two_mul_m_le_b_mul_dt (m b α dt : ℝ)
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hstep : 2 * m ≤ b * dt) :
    mpEigFirst m b α dt < 0 ∧ mpEigSecond m b α dt < 0 := by
  rw [mpEig_neg_iff_gamma hm hα hdt]
  have hle : 2 / dt ≤ b / m := (div_le_div_iff₀ hdt hm).mpr hstep
  exact hle.trans_lt (b_div_m_lt_propelledGamma hm hα)

/-- Concrete supercritical step-size counterexample on strictly positive parameters
`(m, b, α, dt) = (1, 1, 1, 3)`: the threshold and matrix denominators are nonzero and
`mpAlphaThreshold 1 1 3 < 1` (`α > α_{th,MP}`), yet both eigenvalues of `mpMatrix 1 1 1 3` in
`spectrum ℝ (mpMatrix 1 1 1 3)` are strictly negative. -/
theorem mpEig_counterexample_supercritical_step :
    (4 : ℝ) * 1 ^ 2 - 1 ^ 2 * 3 ^ 2 ≠ 0 ∧
      propelledGamma 1 1 1 * 3 ≠ 2 ∧
      mpAlphaThreshold 1 1 3 < 1 ∧
      mpEigFirst 1 1 1 3 < 0 ∧
      mpEigSecond 1 1 1 3 < 0 ∧
      spectrum ℝ (mpMatrix 1 1 1 3) = {mpEigFirst 1 1 1 3, mpEigSecond 1 1 1 3} ∧
      ∀ μ ∈ spectrum ℝ (mpMatrix 1 1 1 3), μ < 0 := by
  have hm : (0 : ℝ) < 1 := zero_lt_one
  have hdt : (0 : ℝ) < 3 := by norm_num
  have h1lt_gamma : 1 < propelledGamma 1 1 1 := by
    simpa using b_div_m_lt_propelledGamma (m := 1) (b := 1) (α := 1) hm hm
  have hreg : propelledGamma 1 1 1 * 3 ≠ 2 := by linarith
  have hth : mpAlphaThreshold 1 1 3 < 1 := by rw [mpAlphaThreshold_def]; norm_num
  obtain ⟨he1, he2⟩ := mpEig_neg_of_two_mul_m_le_b_mul_dt 1 1 1 3 hm hm hdt (by norm_num)
  have hspec := spectrum_real_mpMatrix (m := 1) (b := 1) (α := 1) (dt := 3) hm hm hdt hreg
  refine ⟨by norm_num, hreg, hth, he1, he2, hspec, ?_⟩
  rw [hspec]; rintro μ (rfl | rfl) <;> assumption

/-! ### 5. Modal Coordinate Propagation and Multi-Step Oscillation Dichotomy -/

/-- First equilibrium-centered modal coordinate along the `mpEigFirst` eigendirection:
`(b / m + γ) * (lam - λ_p) - (v - v_p)`. -/
noncomputable def mpModalPlus (m b a v_t α v lam : ℝ) : ℝ :=
  (b / m + propelledGamma m b α) * (lam - propelledParticularAdjoint m b a v_t α) -
    (v - propelledParticularState m b a v_t α)

lemma mpModalPlus_def (m b a v_t α v lam : ℝ) :
    mpModalPlus m b a v_t α v lam =
      (b / m + propelledGamma m b α) * (lam - propelledParticularAdjoint m b a v_t α) -
        (v - propelledParticularState m b a v_t α) := by
  rfl

/-- Second equilibrium-centered modal coordinate along the `mpEigSecond` eigendirection:
`(v - v_p) - (b / m - γ) * (lam - λ_p)`. -/
noncomputable def mpModalMinus (m b a v_t α v lam : ℝ) : ℝ :=
  (v - propelledParticularState m b a v_t α) -
    (b / m - propelledGamma m b α) * (lam - propelledParticularAdjoint m b a v_t α)

lemma mpModalMinus_def (m b a v_t α v lam : ℝ) :
    mpModalMinus m b a v_t α v lam =
      (v - propelledParticularState m b a v_t α) -
        (b / m - propelledGamma m b α) * (lam - propelledParticularAdjoint m b a v_t α) := by
  rfl

private lemma isMidpointReducedStep_centered {m b a v_t α dt v_prev v_curr lam_prev lam_curr : ℝ}
    (hm : 0 < m) (hα : 0 < α)
    (hstep : IsMidpointReducedStep m b a v_t α dt v_prev v_curr lam_prev lam_curr) :
    mpParamQ m b dt * (lam_curr - propelledParticularAdjoint m b a v_t α) +
        mpParamP m b dt * (lam_prev - propelledParticularAdjoint m b a v_t α) -
        (v_prev - propelledParticularState m b a v_t α) -
        (v_curr - propelledParticularState m b a v_t α) = 0 ∧
      mpParamP m b dt * (v_curr - propelledParticularState m b a v_t α) +
        mpParamQ m b dt * (v_prev - propelledParticularState m b a v_t α) +
        propelledParamS m α * (lam_prev - propelledParticularAdjoint m b a v_t α) +
        propelledParamS m α * (lam_curr - propelledParticularAdjoint m b a v_t α) = 0 := by
  rw [isMidpointReducedStep_iff] at hstep
  have hp1 := propelledParticularState_sub_b_div_m_mul_particularAdjoint
    (b := b) (a := a) (v_t := v_t) hm hα
  have hp2 := b_div_m_mul_particularState_add_particularAdjoint_div_eq_neg
    (b := b) (a := a) (v_t := v_t) hm hα
  have hpq1 : mpParamQ m b dt + mpParamP m b dt = 2 * (b / m) := by
    rw [mpParamP_def, mpParamQ_def]; ring
  have hpq2 : mpParamP m b dt + mpParamQ m b dt = 2 * (b / m) := by
    rw [mpParamP_def, mpParamQ_def]; ring
  refine ⟨?_, ?_⟩
  · linear_combination hstep.1 + 2 * hp1 -
      propelledParticularAdjoint m b a v_t α * hpq1
  · rw [propelledParamS_def] at hstep ⊢
    linear_combination hstep.2 - 2 * hp2 -
      propelledParticularState m b a v_t α * hpq2

/-- Exact modal propagation for `Papers.arxiv_2302_02464.mpModalPlus` across a reduced mid-point
step: `mpModalPlus(..., v_curr, lam_curr) = mpEigFirst m b α dt * mpModalPlus(..., v_prev,
lam_prev)` whenever `0 < m`, `0 < α`, `0 < dt`, and `propelledGamma m b α * dt ≠ 2`. -/
theorem mpModalPlus_step {m b a v_t α dt v_prev v_curr lam_prev lam_curr : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt) (hreg : propelledGamma m b α * dt ≠ 2)
    (hstep : IsMidpointReducedStep m b a v_t α dt v_prev v_curr lam_prev lam_curr) :
    mpModalPlus m b a v_t α v_curr lam_curr =
      mpEigFirst m b α dt * mpModalPlus m b a v_t α v_prev lam_prev := by
  obtain ⟨hc1, hc2⟩ := isMidpointReducedStep_centered hm hα hstep
  set γ := propelledGamma m b α
  set dv0 := v_prev - propelledParticularState m b a v_t α
  set dv1 := v_curr - propelledParticularState m b a v_t α
  set dl0 := lam_prev - propelledParticularAdjoint m b a v_t α
  set dl1 := lam_curr - propelledParticularAdjoint m b a v_t α
  have hden_ne : 2 - γ * dt ≠ 0 := sub_ne_zero.mpr hreg.symm
  have hm_ne : m ≠ 0 := hm.ne'
  have hdt_ne : dt ≠ 0 := hdt.ne'
  have hγ_sq : γ ^ 2 = b ^ 2 / m ^ 2 + 1 / (α * m ^ 2) := propelledGamma_sq hm hα
  have hrel : (2 - γ * dt) * ((b / m + γ) * dl1 - dv1) -
      (2 + γ * dt) * ((b / m + γ) * dl0 - dv0) =
      (-(b / m + γ) * dt) *
        (mpParamQ m b dt * dl1 + mpParamP m b dt * dl0 - dv0 - dv1) -
      dt * (mpParamP m b dt * dv1 + mpParamQ m b dt * dv0 +
        propelledParamS m α * dl0 + propelledParamS m α * dl1) := by
    rw [mpParamP_def, mpParamQ_def, propelledParamS_def]
    have hs : 1 / (α * m ^ 2) = γ ^ 2 - (b / m) ^ 2 := by rw [hγ_sq]; ring
    rw [hs]
    field_simp [hm_ne, hdt_ne]
    ring
  rw [hc1, hc2, mul_zero, mul_zero, sub_zero, sub_eq_zero] at hrel
  rw [mpModalPlus_def, mpModalPlus_def, mpEigFirst_def]
  change (b / m + γ) * dl1 - dv1 = (2 + γ * dt) / (2 - γ * dt) * ((b / m + γ) * dl0 - dv0)
  rw [div_mul_eq_mul_div, eq_div_iff hden_ne]
  linear_combination hrel

/-- Exact modal propagation for `Papers.arxiv_2302_02464.mpModalMinus` across a reduced mid-point
step: `mpModalMinus(..., v_curr, lam_curr) = mpEigSecond m b α dt * mpModalMinus(..., v_prev,
lam_prev)` whenever `0 < m`, `0 < α`, and `0 < dt`. -/
theorem mpModalMinus_step {m b a v_t α dt v_prev v_curr lam_prev lam_curr : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hdt : 0 < dt)
    (hstep : IsMidpointReducedStep m b a v_t α dt v_prev v_curr lam_prev lam_curr) :
    mpModalMinus m b a v_t α v_curr lam_curr =
      mpEigSecond m b α dt * mpModalMinus m b a v_t α v_prev lam_prev := by
  obtain ⟨hc1, hc2⟩ := isMidpointReducedStep_centered hm hα hstep
  set γ := propelledGamma m b α
  set dv0 := v_prev - propelledParticularState m b a v_t α
  set dv1 := v_curr - propelledParticularState m b a v_t α
  set dl0 := lam_prev - propelledParticularAdjoint m b a v_t α
  set dl1 := lam_curr - propelledParticularAdjoint m b a v_t α
  have hden_ne : 2 + γ * dt ≠ 0 := by
    linarith [mul_pos (propelledGamma_pos (b := b) hm hα) hdt]
  have hm_ne : m ≠ 0 := hm.ne'
  have hdt_ne : dt ≠ 0 := hdt.ne'
  have hγ_sq : γ ^ 2 = b ^ 2 / m ^ 2 + 1 / (α * m ^ 2) := propelledGamma_sq hm hα
  have hrel : (2 + γ * dt) * (dv1 - (b / m - γ) * dl1) -
      (2 - γ * dt) * (dv0 - (b / m - γ) * dl0) =
      ((b / m - γ) * dt) *
        (mpParamQ m b dt * dl1 + mpParamP m b dt * dl0 - dv0 - dv1) +
      dt * (mpParamP m b dt * dv1 + mpParamQ m b dt * dv0 +
        propelledParamS m α * dl0 + propelledParamS m α * dl1) := by
    rw [mpParamP_def, mpParamQ_def, propelledParamS_def]
    have hs : 1 / (α * m ^ 2) = γ ^ 2 - (b / m) ^ 2 := by rw [hγ_sq]; ring
    rw [hs]
    field_simp [hm_ne, hdt_ne]
    ring
  rw [hc1, hc2, mul_zero, mul_zero, add_zero, sub_eq_zero] at hrel
  rw [mpModalMinus_def, mpModalMinus_def, mpEigSecond_def]
  change dv1 - (b / m - γ) * dl1 = (2 - γ * dt) / (2 + γ * dt) * (dv0 - (b / m - γ) * dl0)
  rw [div_mul_eq_mul_div, eq_div_iff hden_ne]
  linear_combination hrel

/-- Step-by-step modal sign alternation in the oscillatory regime `α < mpAlphaThreshold m b dt`
(with `0 < m`, `0 ≤ b`, `0 < α`, `0 < dt`, `b * dt < 2 * m`): across any mid-point reduced step,
both `mpModalPlus` and `mpModalMinus` strictly flip sign whenever nonzero. -/
theorem mpModal_alternates_of_lt_mpAlphaThreshold
    {m b a v_t α dt v_prev v_curr lam_prev lam_curr : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hα : 0 < α) (hdt : 0 < dt) (hstep : b * dt < 2 * m)
    (hlo : α < mpAlphaThreshold m b dt)
    (hred : IsMidpointReducedStep m b a v_t α dt v_prev v_curr lam_prev lam_curr) :
    (mpModalPlus m b a v_t α v_prev lam_prev ≠ 0 →
        mpModalPlus m b a v_t α v_curr lam_curr * mpModalPlus m b a v_t α v_prev lam_prev < 0) ∧
      (mpModalMinus m b a v_t α v_prev lam_prev ≠ 0 →
        mpModalMinus m b a v_t α v_curr lam_curr *
          mpModalMinus m b a v_t α v_prev lam_prev < 0) := by
  have hreg : propelledGamma m b α * dt ≠ 2 := by
    intro heq
    have hEq := (propelledGamma_eq_two_div_dt_iff hm hb hα hdt hstep).mp
      ((eq_div_iff hdt.ne').mpr heq)
    linarith
  obtain ⟨he1, he2⟩ := (mpEig_neg_iff_lt_mpAlphaThreshold hm hb hα hdt hstep).mpr hlo
  refine ⟨fun hne ↦ ?_, fun hne ↦ ?_⟩
  · rw [mpModalPlus_step hm hα hdt hreg hred, mul_assoc, ← sq]
    exact mul_neg_of_neg_of_pos he1 (sq_pos_iff.mpr hne)
  · rw [mpModalMinus_step hm hα hdt hred, mul_assoc, ← sq]
    exact mul_neg_of_neg_of_pos he2 (sq_pos_iff.mpr hne)

/-- Step-by-step modal sign preservation in the non-oscillatory regime
`mpAlphaThreshold m b dt < α` (with `0 < m`, `0 ≤ b`, `0 < α`, `0 < dt`, `b * dt < 2 * m`): across
any mid-point reduced step, both `mpModalPlus` and `mpModalMinus` strictly preserve sign whenever
nonzero. -/
theorem mpModal_preserves_sign_of_gt_mpAlphaThreshold
    {m b a v_t α dt v_prev v_curr lam_prev lam_curr : ℝ}
    (hm : 0 < m) (hb : 0 ≤ b) (hα : 0 < α) (hdt : 0 < dt) (hstep : b * dt < 2 * m)
    (hhi : mpAlphaThreshold m b dt < α)
    (hred : IsMidpointReducedStep m b a v_t α dt v_prev v_curr lam_prev lam_curr) :
    (mpModalPlus m b a v_t α v_prev lam_prev ≠ 0 →
        0 < mpModalPlus m b a v_t α v_curr lam_curr *
          mpModalPlus m b a v_t α v_prev lam_prev) ∧
      (mpModalMinus m b a v_t α v_prev lam_prev ≠ 0 →
        0 < mpModalMinus m b a v_t α v_curr lam_curr *
          mpModalMinus m b a v_t α v_prev lam_prev) := by
  have hreg : propelledGamma m b α * dt ≠ 2 := by
    intro heq
    have hEq := (propelledGamma_eq_two_div_dt_iff hm hb hα hdt hstep).mp
      ((eq_div_iff hdt.ne').mpr heq)
    linarith
  obtain ⟨he1, he2⟩ := (mpEig_pos_iff_gt_mpAlphaThreshold hm hb hα hdt hstep).mpr hhi
  refine ⟨fun hne ↦ ?_, fun hne ↦ ?_⟩
  · rw [mpModalPlus_step hm hα hdt hreg hred, mul_assoc, ← sq]
    exact mul_pos he1 (sq_pos_iff.mpr hne)
  · rw [mpModalMinus_step hm hα hdt hred, mul_assoc, ← sq]
    exact mul_pos he2 (sq_pos_iff.mpr hne)

/-- Concrete two-step (`N = 2`) benchmark witness contrasting oscillatory vs non-oscillatory
`Papers.arxiv_2302_02464.IsMidpointHBVP` solutions on `(m, b, a, v_o, v_t, dt) = (1, 1, 1, 0,
20, 1 / 10)`:
1. At `α = 1 / 1000` (`< α_{th,MP} = 1 / 399`), an explicit mid-point HBVP solution on `Fin 3`
   exhibits sign reversal in `lam` (`lam 0 < 0 < lam 1`), sign reversal in `u_mid`
   (`u_mid 1 < 0 < u_mid 0`), and velocity overshoot-reversal (`v 0 < v 1` and `v 2 < v 1`).
2. At `α = 1 / 200` (`∈ (1 / 399, 1 / 99)`), an explicit mid-point HBVP solution on `Fin 3` has
   strictly increasing velocity (`v 0 < v 1 < v 2`), negative interior adjoint
   (`lam 0 < lam 1 < 0`), and strictly positive decreasing midpoint control
   (`0 < u_mid 1 < u_mid 0`). -/
theorem exists_isMidpointHBVP_benchmark_two_oscillatory_and_monotone :
    (∃ (v lam : Fin 3 → ℝ) (u_mid : Fin 2 → ℝ),
        IsMidpointHBVP 1 1 1 0 20 (1 / 1000) (1 / 10) 2 v lam u_mid ∧
          lam 0 < 0 ∧ 0 < lam 1 ∧ u_mid 1 < 0 ∧ 0 < u_mid 0 ∧
          v 0 < v 1 ∧ v 2 < v 1) ∧
      (∃ (v lam : Fin 3 → ℝ) (u_mid : Fin 2 → ℝ),
        IsMidpointHBVP 1 1 1 0 20 (1 / 200) (1 / 10) 2 v lam u_mid ∧
          v 0 < v 1 ∧ v 1 < v 2 ∧ lam 0 < lam 1 ∧ lam 1 < 0 ∧
          0 < u_mid 1 ∧ u_mid 1 < u_mid 0) := by
  refine ⟨⟨![0, 91259478 / 3676481, 63884720 / 3676481],
      ![-2308800 / 3676481, 384998 / 3676481, 0],
      ![961901000 / 3676481, -192499000 / 3676481], ?_, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨![0, 11837078 / 730881, 12748720 / 730881],
      ![-1028800 / 730881, -221402 / 730881, 0],
      ![41673400 / 243627, 22140200 / 730881], ?_, by norm_num, by norm_num,
      by norm_num, by norm_num, by norm_num, by norm_num⟩⟩
  · rw [isMidpointHBVP_iff]
    refine ⟨rfl, rfl, fun k ↦ ?_⟩
    fin_cases k <;>
      · rw [isMidpointStep_iff]
        dsimp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_mk, Fin.succ_mk]
        norm_num
  · rw [isMidpointHBVP_iff]
    refine ⟨rfl, rfl, fun k ↦ ?_⟩
    fin_cases k <;>
      · rw [isMidpointStep_iff]
        dsimp only [Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.castSucc_mk, Fin.succ_mk]
        norm_num

end OscillationThreshold

end Papers.arxiv_2302_02464

end
