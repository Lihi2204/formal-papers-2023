module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Savvopoulos, Panayiotis Stavrinos,
   "Anisotropic Conformal Dark Gravity on the Lorentz Tangent Bundle Spacetime",
   arXiv:2308.13308 (v1), https://arxiv.org/abs/2308.13308, DOI:
   https://doi.org/10.1103/PhysRevD.108.044048. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_13308.Defs
public import Papers.arxiv_2308_13308.FieldEquations
public import Papers.arxiv_2308_13308.FLRWBase
public import Papers.arxiv_2308_13308.FLRWConformalRicci
public import Papers.arxiv_2308_13308.Cosmology
public import Papers.arxiv_2308_13308.CosmologyPaperEqs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2308_13308.AdaptedCalculus
import Papers.arxiv_2308_13308.Curvature
import Papers.arxiv_2308_13308.RicciCurvature
import Papers.arxiv_2308_13308.FLRWRicci

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.Differentiable

/-!
# Linear Conformal Cosmology, Observables, and Non-Vacuity Witnesses

Formalizes the linear conformal-factor cosmological model and cosmological observables from
Section 5.1 (`apssamp.tex`, lines 576--651, Eqs. (577)--(625)) of *Anisotropic Conformal Dark
Gravity on the Lorentz Tangent Bundle Spacetime* (`arXiv:2308.13308v1`) under standard Lean
axioms, together with exact solution witnesses.

## Main declarations

* Linear conformal factor `linearConformalFactor β μ ν` (`f(x, y) = β t + μ y⁰ + ν y¹`):
  `horizPartial_linearConformalFactor`, `vertPartial_linearConformalFactor`,
  `adaptedDeriv_zero_linearConformalFactor`, `adaptedDeriv2_zero_linearConformalFactor`,
  `vertPartial2_linearConformalFactor`.
* True and printed dark-energy evaluations: `rhoDE_true_linear`, `pDE_true_linear`,
  `horizFriedmann_linear_true`, `paperFRW_X_linear`, `paperFRW_Phi_linear`,
  `paperFRW_STilde_linear`, `paperFRW_Psi_linear`, `paperFRW_D_linear`,
  `paperFRW_rhoDE_linear`, `paperFRW_pDE_linear`, `paper_eq588_590_from_printedX`,
  `paperFRW_X_linear_sign_discrepancy`.
* Dust matter, density parameters, and distance observables: `dustDensity`, `deriv_dustDensity`,
  `effDEEoS`, `matterDensityParam`, `deDensityParam`, `densityParam_sum_eq_one`, `cosmoRedshift`,
  `luminosityDistance`, `hasDerivAt_luminosityDistance_div`, `distanceModulus`.
* Exact non-vacuity witnesses: `cosmology_exp_linear_witness` and
  `horizFriedmann_linear_nu_nonzero_witness`.

## Source correspondence

* `apssamp.tex` (Sec. 5.1, lines 576--651): linear conformal factor model, dust continuity,
  `Ω_m + Ω_DE = 1`, redshift, luminosity distance `d_L(z)`, and distance modulus `μ(d_L)`.

## Formalization Notes

* Line 579 prints `X = -3 β H`, whereas `paperFRWX` gives `+3 β H` (`paperFRW_X_linear`);
  `paper_eq588_590_from_printedX` verifies how `-3 β H` yields Eqs. (588)--(590).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_13308

open Filter Matrix Set Topology MeasureTheory

/-! ### Private Helpers -/

private lemma fin4_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide

/-! ### Linear Conformal Factor, Cosmological Parameters, Luminosity Distance & Witness -/

section LinearConformalCosmology

/-- Linear conformal factor `f(x, y) = β t + μ y⁰ + ν y¹` (`apssamp.tex` line 577). -/
@[nolint defsWithUnderscore]
def linearConformalFactor (β μ ν : ℝ)
    (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) : ℝ :=
  β * q.1 0 + μ * q.2 0 + ν * q.2 1

/-- Definitional formula for `linearConformalFactor`. -/
theorem linearConformalFactor_def (β μ ν : ℝ)
    (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    linearConformalFactor β μ ν q = β * q.1 0 + μ * q.2 0 + ν * q.2 1 := by rfl

/-- Pointwise evaluation of `linearConformalFactor`. -/
@[simp] theorem linearConformalFactor_apply (β μ ν : ℝ)
    (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    linearConformalFactor β μ ν q = β * q.1 0 + μ * q.2 0 + ν * q.2 1 := by rfl

private lemma contDiffAt_linearConformalFactor (β μ ν : ℝ)
    (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    ContDiffAt ℝ 2 (linearConformalFactor β μ ν) q := by
  let x0 : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp (ContinuousLinearMap.fst ℝ _ _)
  let y0 : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp (ContinuousLinearMap.snd ℝ _ _)
  let y1 : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).comp (ContinuousLinearMap.snd ℝ _ _)
  exact (((contDiff_const.mul x0.contDiff).add (contDiff_const.mul y0.contDiff)).add
    (contDiff_const.mul y1.contDiff)).contDiffAt

/-- First horizontal partial derivatives of `linearConformalFactor β μ ν`. -/
theorem horizPartial_linearConformalFactor (β μ ν : ℝ) (alpha : Fin 4)
    (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    horizPartial (linearConformalFactor β μ ν) alpha q = if alpha = 0 then β else 0 := by
  let p0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  have hfd : HasFDerivAt (fun z ↦ linearConformalFactor β μ ν (z, q.2)) (β • p0) q.1 :=
    ((((p0.hasFDerivAt (x := q.1)).const_mul β).add_const (μ * q.2 0)).add_const
      (ν * q.2 1)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ by simp [p0, EuclideanSpace.proj, add_assoc])
  rw [horizPartial_apply, hfd.fderiv]; simp only [smul_apply, smul_eq_mul, p0, EuclideanSpace.proj,
    PiLp.proj_apply, PiLp.single_apply]; fin_cases alpha <;> norm_num

/-- First vertical partial derivatives of `linearConformalFactor β μ ν`. -/
theorem vertPartial_linearConformalFactor (β μ ν : ℝ) (a : Fin 4)
    (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    vertPartial (linearConformalFactor β μ ν) a q =
      if a = 0 then μ else if a = 1 then ν else 0 := by
  let p0 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 0
  let p1 : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) 1
  have hfd : HasFDerivAt (fun w ↦ linearConformalFactor β μ ν (q.1, w)) (μ • p0 + ν • p1) q.2 :=
    ((((p0.hasFDerivAt (x := q.2)).const_mul μ).add
      ((p1.hasFDerivAt (x := q.2)).const_mul ν)).const_add (β * q.1 0)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun w ↦ by simp [p0, p1, EuclideanSpace.proj]; ring)
  rw [vertPartial_apply, hfd.fderiv]; simp only [add_apply, smul_apply, smul_eq_mul, p0, p1,
    EuclideanSpace.proj, PiLp.proj_apply, PiLp.single_apply]; fin_cases a <;> norm_num

/-- With `N = 0`, `adaptedDeriv` of `linearConformalFactor β μ ν` is `β` for `α = 0` else `0`. -/
theorem adaptedDeriv_zero_linearConformalFactor (β μ ν : ℝ) (alpha : Fin 4)
    (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    adaptedDeriv (fun _ _ _ ↦ 0) (linearConformalFactor β μ ν) alpha q =
      if alpha = 0 then β else 0 := by
  rw [adaptedDeriv_zero, horizPartial_linearConformalFactor]

/-- Second horizontal `adaptedDeriv` (`N = 0`) of `linearConformalFactor β μ ν` vanishes. -/
theorem adaptedDeriv2_zero_linearConformalFactor (β μ ν : ℝ) (alpha gamma : Fin 4)
    (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    adaptedDeriv (fun _ _ _ ↦ 0) (fun r ↦ adaptedDeriv (fun _ _ _ ↦ 0)
      (linearConformalFactor β μ ν) alpha r) gamma q = 0 := by
  rw [show (fun r ↦ adaptedDeriv (fun _ _ _ ↦ 0) (linearConformalFactor β μ ν) alpha r) =
      fun _ ↦ if alpha = 0 then β else 0 from
    funext (adaptedDeriv_zero_linearConformalFactor β μ ν alpha),
    adaptedDeriv_zero, horizPartial_apply, fderiv_const_apply]; rfl

/-- Second vertical partial derivatives of `linearConformalFactor β μ ν` vanish. -/
theorem vertPartial2_linearConformalFactor (β μ ν : ℝ) (a b : Fin 4)
    (q : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    vertPartial (vertPartial (linearConformalFactor β μ ν) a) b q = 0 := by
  rw [show vertPartial (linearConformalFactor β μ ν) a = fun _ ↦
      if a = 0 then μ else if a = 1 then ν else 0 from
    funext (vertPartial_linearConformalFactor β μ ν a), vertPartial_apply,
    fderiv_const_apply]; rfl

private lemma horizLaplacianF_flrw_zero_linear (a : ℝ → ℝ) (κ β μ ν : ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0) (hk : 1 - κ * p.1 1 ^ 2 ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    horizLaplacianF (flrwBaseMetric a κ) (fun _ _ _ ↦ 0) (linearConformalFactor β μ ν) p =
      -3 * (deriv a (p.1 0) / a (p.1 0)) * β := by
  rw [horizLaplacianF_flrw (fun _ _ _ ↦ 0) (linearConformalFactor β μ ν) hdiff ha hk hr hsin]
  simp only [adaptedDeriv2_zero_linearConformalFactor]
  simp only [adaptedDeriv_zero_linearConformalFactor]; norm_num

private lemma horizGradSqF_flrw_zero_linear (a : ℝ → ℝ) (κ β μ ν : ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (ha : a (p.1 0) ≠ 0)
    (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    horizGradSqF (flrwBaseMetric a κ) (fun _ _ _ ↦ 0) (linearConformalFactor β μ ν) p =
      -(β ^ 2) := by
  rw [horizGradSqF_flrw (fun _ _ _ ↦ 0) (linearConformalFactor β μ ν) ha hk hr hsin]
  simp only [adaptedDeriv_zero_linearConformalFactor]; norm_num

private lemma vertLaplacianF_flrw_linear (a : ℝ → ℝ) (κ β μ ν : ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (ha : a (p.1 0) ≠ 0)
    (hk : 1 - κ * p.1 1 ^ 2 ≠ 0) (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    vertLaplacianF (flrwBaseMetric a κ) (linearConformalFactor β μ ν) p = 0 := by
  rw [vertLaplacianF_flrw (linearConformalFactor β μ ν) ha hk hr hsin]
  simp only [vertPartial2_linearConformalFactor]; ring

private lemma vertGradSqF_flrw_flat_linear (a : ℝ → ℝ) (β μ ν : ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} (ha : a (p.1 0) ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    vertGradSqF (flrwBaseMetric a 0) (linearConformalFactor β μ ν) p =
      -(μ ^ 2) + ν ^ 2 / a (p.1 0) ^ 2 := by
  rw [vertGradSqF_flrw (linearConformalFactor β μ ν) ha (by norm_num) hr hsin]
  simp only [vertPartial_linearConformalFactor]; norm_num; ring

/-- Exact evaluation of `rhoDETrue` on `linearConformalFactor β μ ν` (`κ = 0`, `N = 0`). -/
theorem rhoDE_true_linear (a : ℝ → ℝ) (β μ ν : ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    rhoDETrue (flrwBaseMetric a 0) (fun _ _ _ ↦ 0) (linearConformalFactor β μ ν) p =
      -(3 / 4 : ℝ) * μ ^ 2 + (3 / 4 : ℝ) * (ν ^ 2 / a (p.1 0) ^ 2) -
        3 * β * (deriv a (p.1 0) / a (p.1 0)) - (3 / 4 : ℝ) * β ^ 2 := by
  rw [rhoDE_true_def, horizLaplacianF_flrw_zero_linear a 0 β μ ν hdiff ha (by norm_num) hr hsin,
    horizCovDerivF_flrw_00 _ _ hdiff ha (by norm_num) hr hsin,
    adaptedDeriv2_zero_linearConformalFactor, adaptedDeriv_zero_linearConformalFactor,
    horizGradSqF_flrw_zero_linear a 0 β μ ν ha (by norm_num) hr hsin,
    vertLaplacianF_flrw_linear a 0 β μ ν ha (by norm_num) hr hsin,
    vertGradSqF_flrw_flat_linear a β μ ν ha hr hsin]; norm_num; ring

/-- Exact evaluation of `pDETrue` on `linearConformalFactor β μ ν` (`κ = 0`, `N = 0`). -/
theorem pDE_true_linear (a : ℝ → ℝ) (β μ ν : ℝ)
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)}
    (hdiff : DifferentiableAt ℝ a (p.1 0)) (ha : a (p.1 0) ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0) :
    pDETrue (flrwBaseMetric a 0) (fun _ _ _ ↦ 0) (linearConformalFactor β μ ν) p =
      (3 / 4 : ℝ) * μ ^ 2 - (3 / 4 : ℝ) * (ν ^ 2 / a (p.1 0) ^ 2) +
        2 * β * (deriv a (p.1 0) / a (p.1 0)) + (1 / 4 : ℝ) * β ^ 2 := by
  rw [pDE_true_def, horizLaplacianF_flrw_zero_linear a 0 β μ ν hdiff ha (by norm_num) hr hsin,
    horizCovDerivF_flrw_00 _ _ hdiff ha (by norm_num) hr hsin,
    adaptedDeriv2_zero_linearConformalFactor, adaptedDeriv_zero_linearConformalFactor,
    horizGradSqF_flrw_zero_linear a 0 β μ ν ha (by norm_num) hr hsin,
    vertLaplacianF_flrw_linear a 0 β μ ν ha (by norm_num) hr hsin,
    vertGradSqF_flrw_flat_linear a β μ ν ha hr hsin]; norm_num; ring

/-- True spatially flat (`κ = 0`), dust (`p = 0`), zero-nonlinear-connection (`N = 0`)
Friedmann equations for `linearConformalFactor β μ ν` deduced from the horizontal bundle
Einstein field equations, holding for arbitrary `β, μ, ν : ℝ` (including `ν ≠ 0`). -/
theorem horizFriedmann_linear_true {a : ℝ → ℝ} {β μ ν : ℝ}
    {p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)} {rho : ℝ}
    (ha2 : ContDiffAt ℝ 2 a (p.1 0)) (ha : a (p.1 0) ≠ 0)
    (hr : p.1 1 ≠ 0) (hsin : Real.sin (p.1 2) ≠ 0)
    (hfeH : ∀ alpha gamma : Fin 4,
      horizEinsteinTensor (flrwBaseMetric a 0) (fun _ _ _ ↦ 0)
        (linearConformalFactor β μ ν) p alpha gamma =
        flrwFluidStress a 0 (linearConformalFactor β μ ν) p rho 0 alpha gamma) :
    3 * (deriv a (p.1 0) / a (p.1 0)) ^ 2 =
        rho + (-(3 / 4 : ℝ) * μ ^ 2 + (3 / 4 : ℝ) * (ν ^ 2 / a (p.1 0) ^ 2) -
          3 * β * (deriv a (p.1 0) / a (p.1 0)) - (3 / 4 : ℝ) * β ^ 2) ∧
      2 * deriv (fun t ↦ deriv a t / a t) (p.1 0) +
          3 * (deriv a (p.1 0) / a (p.1 0)) ^ 2 =
        -((3 / 4 : ℝ) * μ ^ 2 - (3 / 4 : ℝ) * (ν ^ 2 / a (p.1 0) ^ 2) +
          2 * β * (deriv a (p.1 0) / a (p.1 0)) + (1 / 4 : ℝ) * β ^ 2) := by
  have hdiff := ha2.differentiableAt (by norm_num)
  have hf := contDiffAt_linearConformalFactor β μ ν p
  have h1 := horizFriedmannHubble1_true (fun _ _ _ ↦ 0) ha2 ha (by norm_num) hr hsin hf
    (fun _ _ ↦ differentiableAt_const _) hfeH
  have h2 := horizFriedmannHubble2_true (fun _ _ _ ↦ 0) ha2 ha (by norm_num) hr hsin hf
    (fun _ _ ↦ differentiableAt_const _) hfeH
  rw [rhoDE_true_linear a β μ ν hdiff ha hr hsin] at h1
  rw [pDE_true_linear a β μ ν hdiff ha hr hsin] at h2
  simp only [zero_div, add_zero, mul_zero, zero_add] at h1 h2; exact ⟨h1, h2⟩

/-- Exact evaluation of `paperFRWX` on `linearConformalFactor β μ ν` (`κ = 0`, `N = 0`) equals
`+3 β H` (in contrast to `-3 β H` printed at `apssamp.tex` line 579). -/
theorem paperFRW_X_linear (a : ℝ → ℝ) (β μ ν : ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    paperFRWX a 0 (fun _ _ _ ↦ 0) (linearConformalFactor β μ ν) p =
      3 * β * (deriv a (p.1 0) / a (p.1 0)) := by
  rw [paperFRW_X_def]; simp only [adaptedDeriv2_zero_linearConformalFactor]
  simp only [adaptedDeriv_zero_linearConformalFactor]; norm_num; ring

/-- Exact evaluation of `paperFRWPhi` on `linearConformalFactor β μ ν` (`κ = 0`, `N = 0`). -/
theorem paperFRW_Phi_linear (a : ℝ → ℝ) (β μ ν : ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    paperFRWPhi a 0 (fun _ _ _ ↦ 0) (linearConformalFactor β μ ν) p = β ^ 2 := by
  rw [paperFRW_Phi_def]; simp only [adaptedDeriv_zero_linearConformalFactor]; norm_num

/-- Exact evaluation of `paperFRWSTilde` on `linearConformalFactor β μ ν` (`κ = 0`). -/
theorem paperFRW_STilde_linear (a : ℝ → ℝ) (β μ ν : ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    paperFRWSTilde a 0 (linearConformalFactor β μ ν) p = -(μ ^ 2) + ν ^ 2 / a (p.1 0) ^ 2 := by
  rw [paperFRW_STilde_def]
  simp only [vertPartial2_linearConformalFactor, vertPartial_linearConformalFactor]
  norm_num; ring

/-- Exact evaluation of `paperFRWPsi` on `linearConformalFactor β μ ν` (`κ = 0`, `N = 0`). -/
theorem paperFRW_Psi_linear (a : ℝ → ℝ) (β μ ν : ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    paperFRWPsi a 0 (fun _ _ _ ↦ 0) (linearConformalFactor β μ ν) p = 0 := by
  rw [paperFRW_Psi_def]; simp only [adaptedDeriv2_zero_linearConformalFactor]; norm_num

/-- Exact evaluation of `paperFRWD` on `linearConformalFactor β μ ν` (`N = 0`). -/
theorem paperFRW_D_linear (β μ ν : ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    paperFRWD (fun _ _ _ ↦ 0) (linearConformalFactor β μ ν) p = β ^ 2 := by
  rw [paperFRW_D_def, adaptedDeriv_zero_linearConformalFactor]; norm_num

/-- Exact evaluation of `paperFRWRhoDE` on `linearConformalFactor β μ ν` (`κ = 0`, `N = 0`). -/
theorem paperFRW_rhoDE_linear (a : ℝ → ℝ) (β μ ν : ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    paperFRWRhoDE a 0 (fun _ _ _ ↦ 0) (linearConformalFactor β μ ν) p =
      8⁻¹ * (3 * μ ^ 2 - β ^ 2) - (3 / 8 : ℝ) * (ν ^ 2 / a (p.1 0) ^ 2) -
        (3 / 4 : ℝ) * β * (deriv a (p.1 0) / a (p.1 0)) := by
  rw [paperFRW_rhoDE_def, paperFRW_STilde_linear, paperFRW_X_linear, paperFRW_Phi_linear]; ring

/-- Exact evaluation of `paperFRWPDE` on `linearConformalFactor β μ ν` (`κ = 0`, `N = 0`). -/
theorem paperFRW_pDE_linear (a : ℝ → ℝ) (β μ ν : ℝ)
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    paperFRWPDE a 0 (fun _ _ _ ↦ 0) (linearConformalFactor β μ ν) p =
      -8⁻¹ * (3 * μ ^ 2 + β ^ 2) + (3 / 8 : ℝ) * (ν ^ 2 / a (p.1 0) ^ 2) +
        4⁻¹ * β * (deriv a (p.1 0) / a (p.1 0)) := by
  rw [paperFRW_pDE_def, paperFRW_STilde_linear, paperFRW_X_linear, paperFRW_Phi_linear,
    paperFRW_Psi_linear, paperFRW_D_linear]; ring

/-- Derivation of Eqs. (588)--(590) using the printed `X = -3 β H` from `apssamp.tex` line 579
together with `Φ = β²`, `S̃ = -μ² + ν²/a²`, `Ψ = 0`, `𝔇 = β²`. -/
theorem paper_eq588_590_from_printedX (a H β μ ν : ℝ) :
    -(3 / 8 : ℝ) * (-(μ ^ 2) + ν ^ 2 / a ^ 2) - 4⁻¹ * (-3 * β * H) - 8⁻¹ * (β ^ 2) =
        8⁻¹ * (3 * μ ^ 2 - β ^ 2) - (3 / 8 : ℝ) * (ν ^ 2 / a ^ 2) + (3 / 4 : ℝ) * β * H ∧
      (3 / 8 : ℝ) * (-(μ ^ 2) + ν ^ 2 / a ^ 2) + 12⁻¹ * (-3 * β * H) +
          24⁻¹ * (β ^ 2) - (0 : ℝ) / 3 - 6⁻¹ * (β ^ 2) =
        -8⁻¹ * (3 * μ ^ 2 + β ^ 2) + (3 / 8 : ℝ) * (ν ^ 2 / a ^ 2) - 4⁻¹ * β * H := by
  constructor <;> ring

/-- Explicit sign discrepancy between `paperFRWX` and `apssamp.tex` line 579 (`-3 β H`):
for `a = Real.exp`, `β = 1`, `μ = 0`, `ν = 0`, `paperFRWX = 3 ≠ -3`. -/
theorem paperFRW_X_linear_sign_discrepancy
    (p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4)) :
    paperFRWX Real.exp 0 (fun _ _ _ ↦ 0) (linearConformalFactor 1 0 0) p = 3 ∧
      paperFRWX Real.exp 0 (fun _ _ _ ↦ 0) (linearConformalFactor 1 0 0) p ≠
        -3 * (1 : ℝ) * (deriv Real.exp (p.1 0) / Real.exp (p.1 0)) := by
  rw [paperFRW_X_linear, Real.deriv_exp, div_self (Real.exp_ne_zero _)]; norm_num

/-- Dust matter energy density `ρ(t) = ρ₀ a(t)⁻³` (`apssamp.tex` line 593). -/
@[nolint defsWithUnderscore]
def dustDensity (rho0 : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ := rho0 * a t ^ (-3 : ℤ)

/-- Definitional formula for `dustDensity`. -/
theorem dustDensity_def (rho0 : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    dustDensity rho0 a t = rho0 * a t ^ (-3 : ℤ) := by rfl

/-- Division form `dustDensity rho0 a t = ρ₀ / a(t)³`. -/
theorem dustDensity_eq_div (rho0 : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    dustDensity rho0 a t = rho0 / a t ^ 3 := by
  rw [dustDensity_def, _root_.zpow_neg, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast,
    div_eq_mul_inv]

/-- Dust continuity identity `dρ/dt = -3 H ρ` (`H = a'/a`). -/
theorem deriv_dustDensity (rho0 : ℝ) {a : ℝ → ℝ} {t : ℝ}
    (ha_diff : DifferentiableAt ℝ a t) (ha : a t ≠ 0) :
    deriv (dustDensity rho0 a) t = -3 * (deriv a t / a t) * dustDensity rho0 a t := by
  have hz : HasDerivAt (fun s ↦ a s ^ (-3 : ℤ))
      (((-3 : ℤ) : ℝ) * a t ^ ((-3 : ℤ) - 1) * deriv a t) t := by
    simpa [Function.comp_def] using
      (hasDerivAt_zpow (-3 : ℤ) (a t) (Or.inl ha)).comp t ha_diff.hasDerivAt
  have hfun : dustDensity rho0 a = fun s ↦ rho0 * a s ^ (-3 : ℤ) :=
    funext (dustDensity_def rho0 a)
  rw [hfun, (hz.const_mul rho0).deriv, ← hfun, dustDensity_def]
  simp only [Int.cast_neg, Int.cast_ofNat]
  rw [show (-3 : ℤ) - 1 = (-4 : ℤ) by norm_num, _root_.zpow_neg, _root_.zpow_neg,
    show (4 : ℤ) = (4 : ℕ) by rfl, show (3 : ℤ) = (3 : ℕ) by rfl, zpow_natCast, zpow_natCast]
  field_simp [ha]

/-- Dark-energy equation-of-state parameter `w_DE = p_DE / ρ_DE` (`apssamp.tex` l. 593). -/
@[nolint defsWithUnderscore]
def effDEEoS (pDE rhoDE : ℝ) : ℝ := pDE / rhoDE

/-- Definitional formula for `effDEEoS`. -/
theorem effDEEoS_def (pDE rhoDE : ℝ) : effDEEoS pDE rhoDE = pDE / rhoDE := by rfl

/-- Dimensionless matter density parameter `Ω_m = ρ / (3 H²)` (`apssamp.tex` line 594). -/
@[nolint defsWithUnderscore]
def matterDensityParam (rho H : ℝ) : ℝ := rho / (3 * H ^ 2)

/-- Definitional formula for `matterDensityParam`. -/
theorem matterDensityParam_def (rho H : ℝ) :
    matterDensityParam rho H = rho / (3 * H ^ 2) := by rfl

/-- Dimensionless dark-energy density parameter `Ω_DE = ρ_DE / (3 H²)` (`apssamp.tex` l. 594). -/
@[nolint defsWithUnderscore]
def deDensityParam (rhoDE H : ℝ) : ℝ := rhoDE / (3 * H ^ 2)

/-- Definitional formula for `deDensityParam`. -/
theorem deDensityParam_def (rhoDE H : ℝ) :
    deDensityParam rhoDE H = rhoDE / (3 * H ^ 2) := by rfl

/-- Spatial flatness sum rule `Ω_m + Ω_DE = 1` whenever `H ≠ 0` and `3 H² = ρ + ρ_DE`. -/
theorem densityParam_sum_eq_one {rho rhoDE H : ℝ} (hH : H ≠ 0)
    (hfried : 3 * H ^ 2 = rho + rhoDE) :
    matterDensityParam rho H + deDensityParam rhoDE H = 1 := by
  rw [matterDensityParam_def, deDensityParam_def, ← add_div, ← hfried,
    div_self (mul_ne_zero (by norm_num) (pow_ne_zero 2 hH))]

/-- Cosmological redshift `z(t) = a₀ / a(t) - 1` (`apssamp.tex` line 594). -/
@[nolint defsWithUnderscore]
def cosmoRedshift (a0 : ℝ) (a : ℝ → ℝ) (t : ℝ) : ℝ := a0 / a t - 1

/-- Definitional formula for `cosmoRedshift`. -/
theorem cosmoRedshift_def (a0 : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    cosmoRedshift a0 a t = a0 / a t - 1 := by rfl

/-- Redshift relation `1 + z = a₀ / a(t)`. -/
theorem one_add_cosmoRedshift (a0 : ℝ) (a : ℝ → ℝ) (t : ℝ) :
    1 + cosmoRedshift a0 a t = a0 / a t := by rw [cosmoRedshift_def]; ring

/-- Scale factor recovery `a(t) = (1 + z)⁻¹` when `a₀ = 1`. -/
theorem scaleFactor_eq_inv_one_add_cosmoRedshift (a : ℝ → ℝ) (t : ℝ) :
    a t = (1 + cosmoRedshift 1 a t)⁻¹ := by rw [one_add_cosmoRedshift, one_div, inv_inv]

/-- Predicted luminosity distance `d_L(z) = (1 + z) ∫₀^z H(z')⁻¹ dz'` (`apssamp.tex` line 624). -/
@[nolint defsWithUnderscore]
def luminosityDistance (H : ℝ → ℝ) (z : ℝ) : ℝ := (1 + z) * ∫ z' in (0 : ℝ)..z, (H z')⁻¹

/-- Definitional formula for `luminosityDistance`. -/
theorem luminosityDistance_def (H : ℝ → ℝ) (z : ℝ) :
    luminosityDistance H z = (1 + z) * ∫ z' in (0 : ℝ)..z, (H z')⁻¹ := by rfl

/-- Luminosity distance vanishes at redshift `z = 0`. -/
@[simp] theorem luminosityDistance_zero (H : ℝ → ℝ) : luminosityDistance H 0 = 0 := by
  simp [luminosityDistance_def]

/-- Nonnegativity of `luminosityDistance H z` for `0 ≤ z` and `0 < H z'` on `[0, z]`. -/
theorem luminosityDistance_nonneg {H : ℝ → ℝ} {z : ℝ} (hz : 0 ≤ z)
    (hH : ∀ z' ∈ Set.Icc (0 : ℝ) z, 0 < H z') : 0 ≤ luminosityDistance H z := by
  rw [luminosityDistance_def]
  exact mul_nonneg (by linarith)
    (intervalIntegral.integral_nonneg hz fun z' hz' ↦ inv_nonneg.mpr (hH z' hz').le)

/-- Strict positivity of `luminosityDistance H z` for `0 < z`. -/
theorem luminosityDistance_pos {H : ℝ → ℝ} {z : ℝ} (hz : 0 < z)
    (hint : IntervalIntegrable (fun z' ↦ (H z')⁻¹) volume 0 z)
    (hH : ∀ z' ∈ Set.Ioo (0 : ℝ) z, 0 < H z') : 0 < luminosityDistance H z := by
  rw [luminosityDistance_def]
  exact mul_pos (by linarith) (intervalIntegral.intervalIntegral_pos_of_pos_on hint
    (fun z' hz' ↦ inv_pos.mpr (hH z' hz')) hz)

/-- Derivative of comoving distance `d_L(z) / (1 + z)` equals `H(z)⁻¹` near `z ≠ -1`. -/
theorem hasDerivAt_luminosityDistance_div_of_open {H : ℝ → ℝ} {s : Set ℝ} {z : ℝ}
    (hs : IsOpen s) (hzs : z ∈ s) (hz : z ≠ -1)
    (hint : IntervalIntegrable (fun z' ↦ (H z')⁻¹) volume 0 z)
    (hH : ∀ z' ∈ s, ContinuousAt H z' ∧ H z' ≠ 0) :
    HasDerivAt (fun w ↦ luminosityDistance H w / (1 + w)) (H z)⁻¹ z := by
  have hcs : ∀ z' ∈ s, ContinuousAt (fun u ↦ (H u)⁻¹) z' :=
    fun z' hz' ↦ (hH z' hz').1.inv₀ (hH z' hz').2
  have hFTC := intervalIntegral.integral_hasDerivAt_right hint
    (ContinuousAt.stronglyMeasurableAtFilter hs hcs z hzs) (hcs z hzs)
  have hne : ∀ᶠ w in 𝓝 z, (1 + w) ≠ 0 := ((continuousAt_const (y := (1 : ℝ))).fun_add
    continuousAt_id).eventually_ne (by change 1 + z ≠ 0; intro h; exact hz (by linarith))
  exact hFTC.congr_of_eventuallyEq
    (hne.mono fun w hw ↦ by dsimp only; rw [luminosityDistance_def, mul_div_cancel_left₀ _ hw])

/-- Derivative of comoving distance `d_L(z) / (1 + z)` on `(-1, ∞)`. -/
theorem hasDerivAt_luminosityDistance_div {H : ℝ → ℝ} {z : ℝ} (hz : -1 < z)
    (hcont : ContinuousOn H (Set.Ioi (-1 : ℝ))) (hpos : ∀ z' ∈ Set.Ioi (-1 : ℝ), 0 < H z') :
    HasDerivAt (fun w ↦ luminosityDistance H w / (1 + w)) (H z)⁻¹ z := by
  have hsub : Set.uIcc (0 : ℝ) z ⊆ Set.Ioi (-1 : ℝ) := fun w hw ↦ Set.mem_Ioi.mpr (by
    rcases Set.mem_uIcc.mp hw with ⟨h0, _⟩ | ⟨h1, _⟩ <;> linarith)
  exact hasDerivAt_luminosityDistance_div_of_open isOpen_Ioi hz (ne_of_gt hz)
    (ContinuousOn.intervalIntegrable ((hcont.mono hsub).inv₀ fun u hu ↦ (hpos u (hsub hu)).ne'))
    fun z' hz' ↦ ⟨hcont.continuousAt (isOpen_Ioi.mem_nhds hz'), (hpos z' hz').ne'⟩

/-- Distance modulus `μ(d_L) = 5 log₁₀(d_L) + 25` (`apssamp.tex` lines 617--618). -/
@[nolint defsWithUnderscore]
def distanceModulus (dL : ℝ) : ℝ := 5 * (Real.log dL / Real.log 10) + 25

/-- Definitional formula for `distanceModulus`. -/
theorem distanceModulus_def (dL : ℝ) :
    distanceModulus dL = 5 * (Real.log dL / Real.log 10) + 25 := by rfl

/-- Distance modulus at `d_L = 1` Mpc equals `25`. -/
@[simp] theorem distanceModulus_one : distanceModulus 1 = 25 := by simp [distanceModulus_def]

/-- Distance modulus at `d_L = 10` Mpc equals `30`. -/
@[simp] theorem distanceModulus_ten : distanceModulus 10 = 30 := by
  rw [distanceModulus_def, div_self (Real.log_pos (by norm_num)).ne']; norm_num

private lemma horizEinsteinTensor_flrw_exp_linear (β μ ν rho pr : ℝ)
    (h00 : 3 + 3 * β + (3 / 4 : ℝ) * β ^ 2 + (3 / 4 : ℝ) * μ ^ 2 - (3 / 4 : ℝ) * ν ^ 2 = rho)
    (hii : -3 - 2 * β - (1 / 4 : ℝ) * β ^ 2 - (3 / 4 : ℝ) * μ ^ 2 + (3 / 4 : ℝ) * ν ^ 2 = pr) :
    let a : ℝ → ℝ := Real.exp
    let N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ :=
      fun _ _ _ ↦ 0
    let f := linearConformalFactor β μ ν
    let p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) :=
      (WithLp.toLp 2 ![0, 1, Real.pi / 2, 0], 0)
    ContDiffAt ℝ 2 a (p.1 0) ∧ a (p.1 0) ≠ 0 ∧ 1 - (0 : ℝ) * p.1 1 ^ 2 ≠ 0 ∧ p.1 1 ≠ 0 ∧
      Real.sin (p.1 2) ≠ 0 ∧ ContDiffAt ℝ 2 f p ∧
      (flrwBaseMetric a 0 p.1).toBilinForm.IsSymm ∧
      (flrwBaseMetric a 0 p.1).toBilinForm.Nondegenerate ∧
      horizScalarR (flrwBaseMetric a 0) N f p = 12 + 9 * β + (3 / 2 : ℝ) * β ^ 2 ∧
      vertScalarS (flrwBaseMetric a 0) f p = (3 / 2 : ℝ) * μ ^ 2 - (3 / 2 : ℝ) * ν ^ 2 ∧
      bundleScalarR (flrwBaseMetric a 0) N f p =
        12 + 9 * β + (3 / 2 : ℝ) * β ^ 2 + (3 / 2 : ℝ) * μ ^ 2 - (3 / 2 : ℝ) * ν ^ 2 ∧
      (∀ alpha gamma : Fin 4, horizEinsteinTensor (flrwBaseMetric a 0) N f p alpha gamma =
        flrwFluidStress a 0 f p rho pr alpha gamma) ∧
      rhoDETrue (flrwBaseMetric a 0) N f p =
        -(3 / 4 : ℝ) * μ ^ 2 + (3 / 4 : ℝ) * ν ^ 2 - 3 * β - (3 / 4 : ℝ) * β ^ 2 ∧
      pDETrue (flrwBaseMetric a 0) N f p =
        (3 / 4 : ℝ) * μ ^ 2 - (3 / 4 : ℝ) * ν ^ 2 + 2 * β + (1 / 4 : ℝ) * β ^ 2 ∧
      deriv a (p.1 0) / a (p.1 0) = 1 := by
  intro a N f p
  have hx1 : p.1 1 = 1 := by simp [p]
  have ha2 : ContDiffAt ℝ 2 a (p.1 0) := Real.contDiff_exp.contDiffAt
  have hdiff := ha2.differentiableAt (by norm_num)
  have ⟨ha_val, ha_ne, hk_ne, hr_ne, hsin_val, hsin_ne, hda, hdda, hH_val, hexp_f, hexp_neg_f⟩ :
      a (p.1 0) = 1 ∧ a (p.1 0) ≠ 0 ∧ 1 - (0 : ℝ) * p.1 1 ^ 2 ≠ 0 ∧ p.1 1 ≠ 0 ∧
      Real.sin (p.1 2) = 1 ∧ Real.sin (p.1 2) ≠ 0 ∧ deriv a (p.1 0) = 1 ∧
      deriv (deriv a) (p.1 0) = 1 ∧ deriv a (p.1 0) / a (p.1 0) = 1 ∧
      Real.exp (f p) = 1 ∧ Real.exp (-f p) = 1 := by
    simp [a, f, p, Real.sin_pi_div_two]
  have hf_cd := contDiffAt_linearConformalFactor β μ ν p
  have hN_diff (c k : Fin 4) : DifferentiableAt ℝ (fun q ↦ N q c k) p := differentiableAt_const _
  have hnd := flrwBaseMetric_nondegenerate ha_ne hk_ne hr_ne hsin_ne
  have hlap := horizLaplacianF_flrw_zero_linear a 0 β μ ν hdiff ha_ne hk_ne hr_ne hsin_ne
  have hgsq := horizGradSqF_flrw_zero_linear a 0 β μ ν ha_ne hk_ne hr_ne hsin_ne
  have hvlap := vertLaplacianF_flrw_linear a 0 β μ ν ha_ne hk_ne hr_ne hsin_ne
  have hvgsq := vertGradSqF_flrw_flat_linear a β μ ν ha_ne hr_ne hsin_ne
  have hR_val : horizScalarR (flrwBaseMetric a 0) N f p = 12 + 9 * β + (3 / 2 : ℝ) * β ^ 2 := by
    dsimp only [N, f]; rw [horizScalarR_flrw _ ha2 ha_ne hk_ne hr_ne hsin_ne hf_cd hN_diff,
      baseScalarK_flrw ha2 ha_ne hk_ne hr_ne hsin_ne, hlap, hgsq, hexp_neg_f, hdda, hda, ha_val]
    ring
  have hS_val :
      vertScalarS (flrwBaseMetric a 0) f p = (3 / 2 : ℝ) * μ ^ 2 - (3 / 2 : ℝ) * ν ^ 2 := by
    dsimp only [f]; rw [vertScalarS_flrw ha_ne hk_ne hr_ne hsin_ne (hf_cd.comp p.2
      (contDiffAt_const.prodMk contDiffAt_id)), hvlap, hvgsq, hexp_neg_f, ha_val]; ring
  have hRtot : bundleScalarR (flrwBaseMetric a 0) N f p =
      12 + 9 * β + (3 / 2 : ℝ) * β ^ 2 + (3 / 2 : ℝ) * μ ^ 2 - (3 / 2 : ℝ) * ν ^ 2 := by
    rw [bundleScalarR_def, hR_val, hS_val]; ring
  have had1 (al : Fin 4) := adaptedDeriv_zero_linearConformalFactor β μ ν al p
  have had2 (al ga : Fin 4) := adaptedDeriv2_zero_linearConformalFactor β μ ν al ga p
  have hcoord (i : Fin 4) : flrwCoordMatrix a 0 p.1 i i = if i = 0 then -1 else 1 := by
    rcases fin4_cases i with rfl | rfl | rfl | rfl <;> simp [flrwCoordMatrix_zero_zero,
      flrwCoordMatrix_one_one, flrwCoordMatrix_two_two, flrwCoordMatrix_three_three, ha_val, hx1,
      hsin_val]
  have hhet : ∀ alpha gamma : Fin 4, horizEinsteinTensor (flrwBaseMetric a 0) N f p alpha gamma =
      flrwFluidStress a 0 f p rho pr alpha gamma := by
    intro nu sigma; by_cases hne : nu = sigma
    · subst hne; rcases fin4_cases nu with rfl | rfl | rfl | rfl
      on_goal 1 => rw [horizEinsteinTensor_def, hRtot,
        horizRicci_flrw_00 N ha2 ha_ne hk_ne hr_ne hsin_ne hf_cd hN_diff, flrwFluidStress_zero_zero,
        conformalMetricMatrix_apply, metricMatrix_flrwBaseMetric, hcoord 0, hexp_f, hdda, ha_val,
        hda]
      on_goal 2 => rw [horizEinsteinTensor_def, hRtot,
        horizRicci_flrw_11 N ha2 ha_ne hk_ne hr_ne hsin_ne hf_cd hN_diff,
        flrwFluidStress_spatial_diag a 0 f p rho pr (by decide), conformalMetricMatrix_apply,
        metricMatrix_flrwBaseMetric, hcoord 1, hdda, hda, ha_val, hx1, hexp_f]
      on_goal 3 => rw [horizEinsteinTensor_def, hRtot,
        horizRicci_flrw_22 N ha2 ha_ne hk_ne hr_ne hsin_ne hf_cd hN_diff,
        flrwFluidStress_spatial_diag a 0 f p rho pr (by decide), conformalMetricMatrix_apply,
        metricMatrix_flrwBaseMetric, hcoord 2, hdda, hda, ha_val, hx1, hexp_f]
      on_goal 4 => rw [horizEinsteinTensor_def, hRtot,
        horizRicci_flrw_33 N ha2 ha_ne hk_ne hr_ne hsin_ne hf_cd hN_diff,
        flrwFluidStress_spatial_diag a 0 f p rho pr (by decide), conformalMetricMatrix_apply,
        metricMatrix_flrwBaseMetric, hcoord 3, hdda, hda, ha_val, hx1, hsin_val, hexp_f]
      all_goals (dsimp only [N]; simp only [had1, had2]; norm_num; linarith)
    · rw [flrwFluidStress_of_ne a 0 f p rho pr hne, horizEinsteinTensor_def,
        conformalMetricMatrix_apply, metricMatrix_flrwBaseMetric, flrwCoordMatrix_of_ne a 0 p.1 hne,
        horizRicci_eq_decomp N (contDiffAt_flrwBaseMetric ha2 hk_ne)
          (flrwBaseMetric_eventually_isSymm a 0 p.1) hnd hf_cd hN_diff nu sigma,
        baseRicci_flrw_of_ne ha2 ha_ne hk_ne hr_ne hsin_ne hne,
        repairedRicciL_eq_symmCore N (flrwBaseMetric_eventually_isSymm a 0 p.1) hf_cd hN_diff nu
          sigma,
        repairedRicciM_def, metricMatrix_flrwBaseMetric, flrwCoordMatrix_of_ne a 0 p.1 hne]
      have hcov0 : horizCovDerivF (flrwBaseMetric a 0) N f p sigma nu = 0 := by
        rw [horizCovDerivF_def, had2 nu sigma, Fin.sum_univ_four]; dsimp only [N, f]
        simp only [had1, baseChristoffel_flrw_eq hdiff ha_ne hk_ne hr_ne hsin_ne]
        fin_cases nu <;> fin_cases sigma <;> first | exact absurd rfl hne | simp
      rw [hcov0, show adaptedDeriv N f nu p * adaptedDeriv N f sigma p = 0 by
        dsimp only [N, f]; rw [had1 nu, had1 sigma]; split_ifs <;> simp_all]; ring
  exact ⟨ha2, ha_ne, hk_ne, hr_ne, hsin_ne, hf_cd, flrwBaseMetric_isSymm a 0 p.1, hnd,
    hR_val, hS_val, hRtot, hhet,
    by dsimp only [N, f]; rw [rhoDE_true_linear a β μ ν hdiff ha_ne hr_ne hsin_ne,
      hH_val, ha_val]; ring,
    by dsimp only [N, f]; rw [pDE_true_linear a β μ ν hdiff ha_ne hr_ne hsin_ne,
      hH_val, ha_val]; ring,
    hH_val⟩

/-- Non-vacuous exact solution witness for the true 4D FLRW anisotropic conformal bundle Einstein
field equations (`a = exp`, `κ = 0`, `N = 0`, `f(x, y) = -3 x⁰ + y⁰`, `p = ((0, 1, π/2, 0), 0)`,
`ρ = 3/2`, `p_r = 0`, `φ = 0`, `ψ = 2⁻¹`). -/
theorem cosmology_exp_linear_witness :
    (let a : ℝ → ℝ := Real.exp
    let κ : ℝ := 0
    let N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ :=
      fun _ _ _ ↦ 0
    let f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      linearConformalFactor (-3) 1 0
    let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, Real.pi / 2, 0]
    let p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (x, 0)
    let rho : ℝ := 3 / 2
    let pr : ℝ := 0
    let phi : ℝ := 0
    let ps : ℝ := 2⁻¹
    ContDiffAt ℝ 2 a (p.1 0) ∧ a (p.1 0) ≠ 0 ∧ 1 - κ * p.1 1 ^ 2 ≠ 0 ∧
      p.1 1 ≠ 0 ∧ Real.sin (p.1 2) ≠ 0 ∧ ContDiffAt ℝ 2 f p ∧
      (flrwBaseMetric a κ p.1).toBilinForm.IsSymm ∧
      (flrwBaseMetric a κ p.1).toBilinForm.Nondegenerate ∧
      SatisfiesBundleFieldEqs (flrwBaseMetric a κ) N f p
        (flrwFluidStress a κ f p rho pr) (flrwFluidStress a κ f p phi ps) ∧
      horizScalarR (flrwBaseMetric a κ) N f p = -(3 / 2 : ℝ) ∧
      vertScalarS (flrwBaseMetric a κ) f p = 3 / 2 ∧
      bundleScalarR (flrwBaseMetric a κ) N f p = 0 ∧
      rhoDETrue (flrwBaseMetric a κ) N f p = 3 / 2 ∧
      pDETrue (flrwBaseMetric a κ) N f p = -3 ∧
      matterDensityParam rho (deriv a (p.1 0) / a (p.1 0)) = 1 / 2 ∧
      deDensityParam (rhoDETrue (flrwBaseMetric a κ) N f p)
        (deriv a (p.1 0) / a (p.1 0)) = 1 / 2 ∧
      effDEEoS (pDETrue (flrwBaseMetric a κ) N f p)
        (rhoDETrue (flrwBaseMetric a κ) N f p) = -2) := by
  intro a κ N f x p rho pr phi ps
  obtain ⟨ha2, ha_ne, hk_ne, hr_ne, hsin_ne, hf_cd, hsymm, hnd, hR_raw, hS_raw, hRtot_raw,
      hhet, hrhoDE_raw, hpDE_raw, hH_val⟩ :=
    horizEinsteinTensor_flrw_exp_linear (-3) 1 0 (3 / 2) 0 (by norm_num) (by norm_num)
  have hRtot : bundleScalarR (flrwBaseMetric a κ) N f p = 0 := by
    dsimp only [κ, N, f]; rw [hRtot_raw]; norm_num
  have hfe : SatisfiesBundleFieldEqs (flrwBaseMetric a κ) N f p
      (flrwFluidStress a κ f p rho pr) (flrwFluidStress a κ f p phi ps) := by
    refine (satisfiesBundleFieldEqs_iff _ _ _ _ _ _).mpr ⟨hhet, fun b c ↦ ?_⟩
    rw [vertEinsteinTensor_def, hRtot]; simp only [mul_zero, zero_mul, sub_zero]
    let g : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ := fun qu ↦ -3 * qu.1 0 + qu.2
    have hg_cd : ContDiffAt ℝ 2 (fun u ↦ g (p.1, u)) (p.2 0) :=
      (contDiffAt_const (c := -3 * p.1 0)).add contDiffAt_id
    have hf_g : f = fun q ↦ g (q.1, q.2 0) := by ext q; simp [f, g]
    rw [hf_g]; by_cases hbc : b = c
    · subst hbc; rcases fin4_cases b with rfl | rfl | rfl | rfl
      · rw [vertRicci_flrw_timeOnly_00 ha_ne hk_ne hr_ne hsin_ne hg_cd,
          flrwFluidStress_zero_zero, ← hf_g, vertPartial2_linearConformalFactor]; norm_num [phi]
      all_goals
        rw [vertRicci_flrw_timeOnly_diag ha_ne hk_ne hr_ne hsin_ne hg_cd (by decide),
          flrwFluidStress_spatial_diag a κ (fun q ↦ g (q.1, q.2 0)) p phi ps (by decide),
          conformalMetricMatrix_apply, ← congrFun hf_g p, show f p = 0 by simp [f, p, x],
          Real.exp_zero, ← hf_g, vertPartial2_linearConformalFactor,
          vertPartial_linearConformalFactor, metricMatrix_flrwBaseMetric]
        norm_num [ps]
    · rw [vertRicci_flrw_timeOnly_of_ne ha_ne hk_ne hr_ne hsin_ne hg_cd hbc,
        flrwFluidStress_of_ne a κ (fun q ↦ g (q.1, q.2 0)) p phi ps hbc]
  have hrhoDE : rhoDETrue (flrwBaseMetric a κ) N f p = 3 / 2 := by
    dsimp only [κ, N, f]; rw [hrhoDE_raw]; norm_num
  have hpDE : pDETrue (flrwBaseMetric a κ) N f p = -3 := by
    dsimp only [κ, N, f]; rw [hpDE_raw]; norm_num
  exact ⟨ha2, ha_ne, hk_ne, hr_ne, hsin_ne, hf_cd, hsymm, hnd, hfe,
    by dsimp only [κ, N, f]; rw [hR_raw]; norm_num, by dsimp only [κ, f]; rw [hS_raw]; norm_num,
    hRtot, hrhoDE, hpDE, by rw [matterDensityParam_def, hH_val]; norm_num [rho],
    by rw [deDensityParam_def, hrhoDE, hH_val]; norm_num,
    by rw [effDEEoS_def, hpDE, hrhoDE]; norm_num⟩

/-- Non-vacuous exact horizontal-sector solution witness for `horizFriedmann_linear_true` with
`ν ≠ 0` (`a = exp`, `κ = 0`, `N = 0`, `β = 1`, `μ = 3`, `ν = 4`, `p = ((0, 1, π/2, 0), 0)`,
`ρ = 3/2`, `p_r = 0`). -/
theorem horizFriedmann_linear_nu_nonzero_witness :
    (let a : ℝ → ℝ := Real.exp
    let κ : ℝ := 0
    let N : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → Fin 4 → Fin 4 → ℝ :=
      fun _ _ _ ↦ 0
    let β : ℝ := 1
    let μ : ℝ := 3
    let ν : ℝ := 4
    let f : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) → ℝ :=
      linearConformalFactor β μ ν
    let x : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![0, 1, Real.pi / 2, 0]
    let p : EuclideanSpace ℝ (Fin 4) × EuclideanSpace ℝ (Fin 4) := (x, 0)
    let rho : ℝ := 3 / 2
    ν ≠ 0 ∧ ContDiffAt ℝ 2 a (p.1 0) ∧ a (p.1 0) ≠ 0 ∧ 1 - κ * p.1 1 ^ 2 ≠ 0 ∧
      p.1 1 ≠ 0 ∧ Real.sin (p.1 2) ≠ 0 ∧ ContDiffAt ℝ 2 f p ∧
      (flrwBaseMetric a κ p.1).toBilinForm.IsSymm ∧
      (flrwBaseMetric a κ p.1).toBilinForm.Nondegenerate ∧
      (∀ alpha gamma : Fin 4, horizEinsteinTensor (flrwBaseMetric a κ) N f p alpha gamma =
        flrwFluidStress a κ f p rho 0 alpha gamma) ∧
      rhoDETrue (flrwBaseMetric a κ) N f p = 3 / 2 ∧
      pDETrue (flrwBaseMetric a κ) N f p = -3 ∧
      3 * (deriv a (p.1 0) / a (p.1 0)) ^ 2 = rho + rhoDETrue (flrwBaseMetric a κ) N f p ∧
      2 * deriv (fun t ↦ deriv a t / a t) (p.1 0) +
        3 * (deriv a (p.1 0) / a (p.1 0)) ^ 2 = -pDETrue (flrwBaseMetric a κ) N f p) := by
  intro a κ N β μ ν f x p rho
  obtain ⟨ha2, ha_ne, hk_ne, hr_ne, hsin_ne, hf_cd, hsymm, hnd, _, _, _, hfeH,
      hrhoDE_raw, hpDE_raw, _⟩ :=
    horizEinsteinTensor_flrw_exp_linear 1 3 4 (3 / 2) 0 (by norm_num) (by norm_num)
  have hF1 := horizFriedmannHubble1_true N ha2 ha_ne hk_ne hr_ne hsin_ne hf_cd
    (fun _ _ ↦ differentiableAt_const _) hfeH
  have hF2 := horizFriedmannHubble2_true N ha2 ha_ne hk_ne hr_ne hsin_ne hf_cd
    (fun _ _ ↦ differentiableAt_const _) hfeH
  simp only [zero_div, add_zero, mul_zero, zero_add] at hF1 hF2
  exact ⟨by norm_num [ν], ha2, ha_ne, hk_ne, hr_ne, hsin_ne, hf_cd, hsymm, hnd, hfeH,
    by dsimp only [κ, N, f]; rw [hrhoDE_raw]; norm_num,
    by dsimp only [κ, N, f]; rw [hpDE_raw]; norm_num, hF1, hF2⟩

end LinearConformalCosmology

end Papers.arxiv_2308_13308
