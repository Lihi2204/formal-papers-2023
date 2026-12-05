module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valeria Giunta, Thomas Hillen, Mark A. Lewis, and Jonathan R. Potts,
"Weakly nonlinear analysis of a two-species non-local advection-diffusion system",
arXiv:2305.14954 (2023-05-24), https://arxiv.org/abs/2305.14954.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Core Definitions for Two-Species Nonlocal Advection-Diffusion Systems

Defines the mathematical objects for the weakly nonlinear bifurcation analysis of the
two-species nonlocal advection-diffusion system from `arXiv:2305.14954`:

1. **Symmetric compact kernels and periodic convolution**:
   `IsSymmetricCompactKernel`, `periodicKernelConv`, `periodicKernelConvC`,
   `kernelFourierCos`, `topHatKernel`, and `ndTopHatKernel` (with concrete verification
   that the top-hat kernel inhabits `IsSymmetricCompactKernel`).
2. **Dimensional and nondimensional PDE systems**: `IsAdvectionDiffusionSol`,
   `IsNDAdvectionDiffusionSol`, `homogeneousEquilibrium`, and `ndEquilibrium`, together with
   periodic boundary-value corollaries and constant steady-state witnesses.
3. **Linear stability objects**: `admissibleWavenumber`, `linearStabilityMatrix`,
   `growthRatePlus`, `growthRateMinus`, `instabilityThresholdPlus`, and
   `instabilityThresholdMinus`.
4. **Amplitude equations and pattern stability objects**:
   `modeVectorRho₂`, `adjointVectorA₂`, `harmonicCoeffPsi₁`, `harmonicCoeffPsi₂`,
   `stuartLandauSigma`, `stuartLandauLambda`, `zeroModeCouplingDelta`, `amplitudeNu`,
   `zeroModeMu`, `amplitudeEta`, `stabilityGamma`, `IsStuartLandauSol`,
   `IsCoupledAmplitudeSol`, `patternStabilityMatrix`, `patternGrowthRatePlus`, and
   `patternGrowthRateMinus`.

## Main declarations

* `Papers.arxiv_2305_14954.IsSymmetricCompactKernel`,
  `Papers.arxiv_2305_14954.periodicKernelConv`,
  `Papers.arxiv_2305_14954.kernelFourierCos`,
  `Papers.arxiv_2305_14954.topHatKernel`,
  `Papers.arxiv_2305_14954.ndTopHatKernel`
* `Papers.arxiv_2305_14954.IsAdvectionDiffusionSol`,
  `Papers.arxiv_2305_14954.IsNDAdvectionDiffusionSol`
* `Papers.arxiv_2305_14954.linearStabilityMatrix`,
  `Papers.arxiv_2305_14954.growthRatePlus`,
  `Papers.arxiv_2305_14954.growthRateMinus`
* `Papers.arxiv_2305_14954.stuartLandauLambda`,
  `Papers.arxiv_2305_14954.stabilityGamma`,
  `Papers.arxiv_2305_14954.IsStuartLandauSol`,
  `Papers.arxiv_2305_14954.IsCoupledAmplitudeSol`,
  `Papers.arxiv_2305_14954.patternStabilityMatrix`

## Source correspondence

* `main.tex` (`\label{eq:system1}`--`\label{eq:gamma_c}`,
  `\label{rhos}`--`\label{eq:coefficients_ampl_eq}`, `\label{eq:Bcoeff}`, `\label{eq:Gamma}`,
  `\label{eq:VWU}`, `\label{eq:top-hat}`, `\label{eq:ndtop-hat}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped Interval

namespace Papers.arxiv_2305_14954

/-! ### 1. Symmetric Compactly Supported Kernels and Periodic Convolution -/

/-- A spatial sensing kernel `K : ℝ → ℝ` with sensing radius `α > 0` is symmetric, nonnegative,
integrable, supported in `[-α, α]`, and normalized to total integral `1` on `[-α, α]`. -/
def IsSymmetricCompactKernel (α : ℝ) (K : ℝ → ℝ) : Prop :=
  0 < α ∧ (∀ x, K (-x) = K x) ∧ (∀ x, 0 ≤ K x) ∧
    (∀ x, α < |x| → K x = 0) ∧ Integrable K ∧ (∫ x in (-α)..α, K x = 1)

/-- Definitional unfolding of `IsSymmetricCompactKernel`. -/
theorem isSymmetricCompactKernel_def (α : ℝ) (K : ℝ → ℝ) :
    IsSymmetricCompactKernel α K =
      (0 < α ∧ (∀ x, K (-x) = K x) ∧ (∀ x, 0 ≤ K x) ∧
        (∀ x, α < |x| → K x = 0) ∧ Integrable K ∧ (∫ x in (-α)..α, K x = 1)) :=
  rfl

/-- Characterization of `IsSymmetricCompactKernel`. -/
@[grind =]
theorem isSymmetricCompactKernel_iff {α : ℝ} {K : ℝ → ℝ} :
    IsSymmetricCompactKernel α K ↔
      0 < α ∧ (∀ x, K (-x) = K x) ∧ (∀ x, 0 ≤ K x) ∧
        (∀ x, α < |x| → K x = 0) ∧ Integrable K ∧ (∫ x in (-α)..α, K x = 1) :=
  Iff.rfl

theorem IsSymmetricCompactKernel.alpha_pos {α : ℝ} {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel α K) : 0 < α := hK.1

theorem IsSymmetricCompactKernel.even {α : ℝ} {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel α K) (x : ℝ) : K (-x) = K x := hK.2.1 x

theorem IsSymmetricCompactKernel.nonneg {α : ℝ} {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel α K) (x : ℝ) : 0 ≤ K x := hK.2.2.1 x

theorem IsSymmetricCompactKernel.eq_zero_of_lt_abs {α : ℝ} {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel α K) {x : ℝ} (hx : α < |x|) : K x = 0 := hK.2.2.2.1 x hx

theorem IsSymmetricCompactKernel.integrable {α : ℝ} {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel α K) : Integrable K := hK.2.2.2.2.1

theorem IsSymmetricCompactKernel.intervalIntegrable {α : ℝ} {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel α K) (a b : ℝ) : IntervalIntegrable K volume a b :=
  hK.integrable.intervalIntegrable

theorem IsSymmetricCompactKernel.integral_eq_one {α : ℝ} {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel α K) : ∫ x in (-α)..α, K x = 1 := hK.2.2.2.2.2

/-- Periodic convolution `(K * u)(x) = ∫_{-α}^{α} K(y) u(x - y) dy` for a kernel supported in
`[-α, α]` with `α < l / 2` acting on an `l`-periodic function `u`. -/
def periodicKernelConv (α : ℝ) (K u : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (-α)..α, K y * u (x - y)

/-- Definitional unfolding of `periodicKernelConv`. -/
theorem periodicKernelConv_def (α : ℝ) (K u : ℝ → ℝ) :
    periodicKernelConv α K u = fun x ↦ ∫ y in (-α)..α, K y * u (x - y) := rfl

/-- Pointwise evaluation formula for `periodicKernelConv`. -/
@[simp, grind =]
theorem periodicKernelConv_apply (α : ℝ) (K u : ℝ → ℝ) (x : ℝ) :
    periodicKernelConv α K u x = ∫ y in (-α)..α, K y * u (x - y) := rfl

/-- Complex-valued periodic convolution `(K * u)(x) = ∫_{-α}^{α} K(y) u(x - y) dy`. -/
def periodicKernelConvC (α : ℝ) (K : ℝ → ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ y in (-α)..α, (K y : ℂ) * u (x - y)

/-- Definitional unfolding of `periodicKernelConvC`. -/
theorem periodicKernelConvC_def (α : ℝ) (K : ℝ → ℝ) (u : ℝ → ℂ) :
    periodicKernelConvC α K u = fun x ↦ ∫ y in (-α)..α, (K y : ℂ) * u (x - y) := rfl

/-- Pointwise evaluation formula for `periodicKernelConvC`. -/
@[simp, grind =]
theorem periodicKernelConvC_apply (α : ℝ) (K : ℝ → ℝ) (u : ℝ → ℂ) (x : ℝ) :
    periodicKernelConvC α K u x = ∫ y in (-α)..α, (K y : ℂ) * u (x - y) := rfl

@[simp, grind =]
theorem periodicKernelConv_zero_right (α : ℝ) (K : ℝ → ℝ) :
    periodicKernelConv α K 0 = 0 := by
  ext x; simp [periodicKernelConv]

@[simp, grind =]
theorem periodicKernelConvC_zero_right (α : ℝ) (K : ℝ → ℝ) :
    periodicKernelConvC α K 0 = 0 := by
  ext x; simp [periodicKernelConvC]

theorem periodicKernelConv_const {α : ℝ} {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel α K) (c x : ℝ) :
    periodicKernelConv α K (fun _ ↦ c) x = c := by
  rw [periodicKernelConv_apply, intervalIntegral.integral_mul_const, hK.integral_eq_one, one_mul]

theorem periodicKernelConv_periodic {α l : ℝ} (K : ℝ → ℝ) {u : ℝ → ℝ}
    (hu : Function.Periodic u l) : Function.Periodic (periodicKernelConv α K u) l := fun x ↦ by
  simp only [periodicKernelConv_apply]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [show x + l - y = (x - y) + l by ring, hu (x - y)]

theorem periodicKernelConvC_periodic {α l : ℝ} (K : ℝ → ℝ) {u : ℝ → ℂ}
    (hu : Function.Periodic u l) : Function.Periodic (periodicKernelConvC α K u) l := fun x ↦ by
  simp only [periodicKernelConvC_apply]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  rw [show x + l - y = (x - y) + l by ring, hu (x - y)]

theorem periodicKernelConv_add_right {α : ℝ} {K u v : ℝ → ℝ}
    (hK : Integrable K) (hu : Continuous u) (hv : Continuous v) :
    periodicKernelConv α K (u + v) = periodicKernelConv α K u + periodicKernelConv α K v := by
  ext x
  simp only [periodicKernelConv_apply, Pi.add_apply, mul_add]
  refine intervalIntegral.integral_add ?_ ?_
  · exact (hK.intervalIntegrable (a := -α) (b := α)).mul_continuousOn
      (hu.comp (continuous_const.sub continuous_id')).continuousOn
  · exact (hK.intervalIntegrable (a := -α) (b := α)).mul_continuousOn
      (hv.comp (continuous_const.sub continuous_id')).continuousOn

theorem periodicKernelConv_smul_right (α : ℝ) (K : ℝ → ℝ) (c : ℝ) (u : ℝ → ℝ) :
    periodicKernelConv α K (c • u) = c • periodicKernelConv α K u := by
  ext x
  simp only [periodicKernelConv_apply, Pi.smul_apply, smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  ring

theorem periodicKernelConvC_add_right {α : ℝ} {K : ℝ → ℝ} {u v : ℝ → ℂ}
    (hK : Integrable K) (hu : Continuous u) (hv : Continuous v) :
    periodicKernelConvC α K (u + v) = periodicKernelConvC α K u + periodicKernelConvC α K v := by
  ext x
  simp only [periodicKernelConvC_apply, Pi.add_apply, mul_add]
  have hKC : IntervalIntegrable (fun y : ℝ ↦ (K y : ℂ)) volume (-α) α :=
    (hK.ofReal.intervalIntegrable : IntervalIntegrable (fun y : ℝ ↦ (K y : ℂ)) volume (-α) α)
  refine intervalIntegral.integral_add ?_ ?_
  · exact hKC.mul_continuousOn (hu.comp (continuous_const.sub continuous_id')).continuousOn
  · exact hKC.mul_continuousOn (hv.comp (continuous_const.sub continuous_id')).continuousOn

/-- Differentiation under the integral sign for `periodicKernelConv α K u` when `u` is `C¹` and
`K` is integrable. -/
theorem hasDerivAt_periodicKernelConv {α : ℝ} (hα : 0 ≤ α) {K u : ℝ → ℝ}
    (hK : Integrable K) (hu : ContDiff ℝ 1 u) (x₀ : ℝ) :
    HasDerivAt (periodicKernelConv α K u) (periodicKernelConv α K (deriv u) x₀) x₀ := by
  have hbound : ∃ M : ℝ, ∀ x ∈ Metric.ball x₀ 1, ∀ y ∈ uIoc (-α) α,
      ‖K y * deriv u (x - y)‖ ≤ |K y| * M := by
    let S : Set ℝ := Set.Icc (x₀ - 1 - α) (x₀ + 1 + α)
    have hcont : Continuous (deriv u) := hu.continuous_deriv le_rfl
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, fun x hx y hy ↦ ?_⟩
    rw [Metric.mem_ball, Real.dist_eq] at hx
    have hxy : x - y ∈ S := by
      rw [uIoc_of_le (by linarith)] at hy
      have hx1 : x₀ - 1 < x := by linarith [(abs_lt.1 hx).1]
      have hx2 : x < x₀ + 1 := by linarith [(abs_lt.1 hx).2]
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    rw [norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hM (x - y) hxy).trans (le_max_left M 0)) (abs_nonneg _)
  obtain ⟨M, hM⟩ := hbound
  have hmeas : ∀ᶠ x in nhds x₀, AEStronglyMeasurable (fun y ↦ K y * u (x - y))
      (volume.restrict (uIoc (-α) α)) := Filter.Eventually.of_forall fun x ↦
    ((hK.aestronglyMeasurable.mul
      (hu.continuous.comp (continuous_const.sub continuous_id')).aestronglyMeasurable)).restrict
  have hint_at : IntervalIntegrable (fun y ↦ K y * u (x₀ - y)) volume (-α) α :=
    (hK.intervalIntegrable (a := -α) (b := α)).mul_continuousOn
      (hu.continuous.comp (continuous_const.sub continuous_id')).continuousOn
  have hmeas' : AEStronglyMeasurable (fun y ↦ K y * deriv u (x₀ - y))
      (volume.restrict (uIoc (-α) α)) :=
    ((hK.aestronglyMeasurable.mul
      ((hu.continuous_deriv le_rfl).comp
        (continuous_const.sub continuous_id')).aestronglyMeasurable)).restrict
  have hbound_ev : ∀ᵐ y ∂volume, y ∈ uIoc (-α) α → ∀ x ∈ Metric.ball x₀ 1,
      ‖K y * deriv u (x - y)‖ ≤ |K y| * M :=
    Filter.Eventually.of_forall fun y hy x hx ↦ hM x hx y hy
  have hbound_int : IntervalIntegrable (fun y ↦ |K y| * M) volume (-α) α :=
    (hK.abs.mul_const M).intervalIntegrable
  have hderiv : ∀ᵐ y ∂volume, y ∈ uIoc (-α) α → ∀ x ∈ Metric.ball x₀ 1,
      HasDerivAt (fun x ↦ K y * u (x - y)) (K y * deriv u (x - y)) x :=
    Filter.Eventually.of_forall fun y _ x _ ↦ by
      have hdu : HasDerivAt u (deriv u (x - y)) (x - y) :=
        (hu.differentiable one_ne_zero (x - y)).hasDerivAt
      have hsub : HasDerivAt (fun s : ℝ ↦ s - y) 1 x := (hasDerivAt_id x).sub_const y
      simpa using (hdu.comp x hsub).const_mul (K y)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds x₀ zero_lt_one) hmeas hint_at hmeas' hbound_ev hbound_int hderiv).2

/-- Derivative of `periodicKernelConv α K u` commutes with convolution when `u` is `C¹`. -/
theorem deriv_periodicKernelConv {α : ℝ} (hα : 0 ≤ α) {K u : ℝ → ℝ}
    (hK : Integrable K) (hu : ContDiff ℝ 1 u) :
    deriv (periodicKernelConv α K u) = periodicKernelConv α K (deriv u) :=
  funext fun x ↦ (hasDerivAt_periodicKernelConv hα hK hu x).deriv

/-- `periodicKernelConv α K u` inherits `ContDiff ℝ n` regularity from `u`. -/
theorem contDiff_periodicKernelConv {α : ℝ} (hα : 0 ≤ α) {K u : ℝ → ℝ}
    (hK : Integrable K) {n : ℕ} (hu : ContDiff ℝ n u) :
    ContDiff ℝ n (periodicKernelConv α K u) := by
  induction n generalizing u with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero] at hu ⊢
    refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
    let S : Set ℝ := Set.Icc (x₀ - 1 - α) (x₀ + 1 + α)
    obtain ⟨M, hM⟩ :=
      isCompact_Icc.exists_bound_of_continuousOn (hu.continuousOn : ContinuousOn u S)
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun y ↦ |K y| * max M 0) ?_ ?_ ?_ ?_
    · exact Filter.Eventually.of_forall fun x ↦
        (hK.aestronglyMeasurable.mul
          (hu.comp (continuous_const.sub continuous_id')).aestronglyMeasurable).restrict
    · filter_upwards [Metric.ball_mem_nhds x₀ zero_lt_one] with x hx
      filter_upwards with y hy
      rw [Metric.mem_ball, Real.dist_eq] at hx
      rw [uIoc_of_le (by linarith)] at hy
      have hxy : x - y ∈ S := ⟨by linarith [(abs_lt.1 hx).1, hy.2],
        by linarith [(abs_lt.1 hx).2, hy.1]⟩
      rw [norm_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left ((hM (x - y) hxy).trans (le_max_left M 0)) (abs_nonneg _)
    · exact (hK.abs.mul_const (max M 0)).intervalIntegrable
    · exact Filter.Eventually.of_forall fun y _ ↦
        (continuous_const.mul (hu.comp (continuous_id'.sub continuous_const))).continuousAt
  | succ n ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_deriv]
    have hu1 : ContDiff ℝ 1 u := hu.of_le (by exact_mod_cast Nat.le_add_left 1 n)
    refine ⟨fun x ↦ (hasDerivAt_periodicKernelConv hα hK hu1 x).differentiableAt,
      fun htop ↦ absurd htop (WithTop.natCast_ne_top _), ?_⟩
    rw [deriv_periodicKernelConv hα hK hu1]
    exact ih (contDiff_succ_iff_deriv.mp hu).2.2

/-- Cosine Fourier transform of the nondimensional kernel `K`:
`K̂(q) = ∫_{-1}^{1} K(x) cos(q x) dx`. -/
def kernelFourierCos (K : ℝ → ℝ) (q : ℝ) : ℝ :=
  ∫ x in (-1 : ℝ)..1, K x * Real.cos (q * x)

/-- Definitional unfolding of `kernelFourierCos`. -/
theorem kernelFourierCos_def (K : ℝ → ℝ) (q : ℝ) :
    kernelFourierCos K q = ∫ x in (-1 : ℝ)..1, K x * Real.cos (q * x) := rfl

@[simp, grind =]
theorem kernelFourierCos_zero {K : ℝ → ℝ} (hK : IsSymmetricCompactKernel 1 K) :
    kernelFourierCos K 0 = 1 := by
  simp [kernelFourierCos, hK.integral_eq_one]

@[simp, grind =]
theorem kernelFourierCos_neg (K : ℝ → ℝ) (q : ℝ) :
    kernelFourierCos K (-q) = kernelFourierCos K q := by
  simp [kernelFourierCos, neg_mul, Real.cos_neg]

/-- For a nonnegative normalized unit-radius kernel `K`, `|K̂(q)| ≤ 1` for every `q : ℝ`. -/
theorem abs_kernelFourierCos_le_one {K : ℝ → ℝ} (hK : IsSymmetricCompactKernel 1 K) (q : ℝ) :
    |kernelFourierCos K q| ≤ 1 := by
  rw [kernelFourierCos_def]
  have hint : IntervalIntegrable (fun x ↦ K x * Real.cos (q * x)) volume (-1) 1 :=
    (hK.intervalIntegrable (-1) 1).mul_continuousOn
      (Real.continuous_cos.comp (continuous_const.mul continuous_id')).continuousOn
  calc |∫ x in (-1 : ℝ)..1, K x * Real.cos (q * x)|
      ≤ ∫ x in (-1 : ℝ)..1, |K x * Real.cos (q * x)| :=
        intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ x in (-1 : ℝ)..1, K x := by
        refine intervalIntegral.integral_mono_on (by norm_num) hint.abs
          (hK.intervalIntegrable (-1) 1) fun x _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hK.nonneg x)]
        exact mul_le_of_le_one_right (hK.nonneg x) (Real.abs_cos_le_one _)
    _ = 1 := hK.integral_eq_one

private theorem integral_even_mul_sin_eq_zero {K : ℝ → ℝ} (hK : IsSymmetricCompactKernel 1 K)
    (q : ℝ) : ∫ x in (-1 : ℝ)..1, K x * Real.sin (q * x) = 0 := by
  have hsym : ∫ x in (-1 : ℝ)..1, K (-x) * Real.sin (q * (-x)) =
      ∫ x in (-1 : ℝ)..1, K x * Real.sin (q * x) := by
    have hcomp := intervalIntegral.integral_comp_neg (fun x ↦ K x * Real.sin (q * x))
      (a := (-1 : ℝ)) (b := (1 : ℝ))
    simpa using hcomp
  have hneg : ∫ x in (-1 : ℝ)..1, K (-x) * Real.sin (q * (-x)) =
      -∫ x in (-1 : ℝ)..1, K x * Real.sin (q * x) := by
    simp_rw [hK.even, mul_neg, Real.sin_neg, mul_neg, intervalIntegral.integral_neg]
  linarith

/-- For an even unit-radius kernel `K`, the complex Fourier integral `∫_{-1}^{1} K(x) e^{-i q x} dx`
equals `kernelFourierCos K q` (Equation `\eqref{eq:hatK}`). -/
theorem integral_kernel_exp_neg_eq {K : ℝ → ℝ} (hK : IsSymmetricCompactKernel 1 K) (q : ℝ) :
    ∫ x in (-1 : ℝ)..1, (K x : ℂ) * Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ)) =
      (kernelFourierCos K q : ℂ) := by
  have hsin_odd : ∫ x in (-1 : ℝ)..1, K x * Real.sin (q * x) = 0 :=
    integral_even_mul_sin_eq_zero hK q
  have hsplit : ∀ x : ℝ, (K x : ℂ) * Complex.exp (-Complex.I * (q : ℂ) * (x : ℂ)) =
      ((K x * Real.cos (q * x) : ℝ) : ℂ) -
        Complex.I * ((K x * Real.sin (q * x) : ℝ) : ℂ) := fun x ↦ by
    have hexp : -Complex.I * (q : ℂ) * (x : ℂ) = ((-(q * x) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  simp_rw [hsplit]
  have hKC : IntervalIntegrable (fun x : ℝ ↦ (K x : ℂ)) volume (-1) 1 :=
    (hK.integrable.ofReal.intervalIntegrable :
      IntervalIntegrable (fun x : ℝ ↦ (K x : ℂ)) volume (-1) 1)
  have hcosC : IntervalIntegrable (fun x : ℝ ↦ ((K x * Real.cos (q * x) : ℝ) : ℂ))
      volume (-1) 1 := by
    simpa [Complex.ofReal_mul] using hKC.mul_continuousOn
      ((Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (continuous_const.mul continuous_id'))).continuousOn)
  have hsinC : IntervalIntegrable (fun x : ℝ ↦ Complex.I * ((K x * Real.sin (q * x) : ℝ) : ℂ))
      volume (-1) 1 := by
    simpa [Complex.ofReal_mul] using (hKC.mul_continuousOn
      ((Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp (continuous_const.mul continuous_id'))).continuousOn)).const_mul
      Complex.I
  rw [intervalIntegral.integral_sub hcosC hsinC, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hsin_odd,
    Complex.ofReal_zero, mul_zero, sub_zero, kernelFourierCos_def]

/-- Action of `periodicKernelConv 1 K` on `cos (q * x)` is multiplication by
`kernelFourierCos K q`. -/
theorem periodicKernelConv_cos {K : ℝ → ℝ} (hK : IsSymmetricCompactKernel 1 K) (q x : ℝ) :
    periodicKernelConv 1 K (fun z ↦ Real.cos (q * z)) x =
      kernelFourierCos K q * Real.cos (q * x) := by
  rw [periodicKernelConv_apply, kernelFourierCos_def, ← intervalIntegral.integral_mul_const]
  have hsin_odd : ∫ y in (-1 : ℝ)..1, K y * Real.sin (q * y) * Real.sin (q * x) = 0 := by
    rw [intervalIntegral.integral_mul_const, integral_even_mul_sin_eq_zero hK q, zero_mul]
  have hadd : (fun y : ℝ ↦ K y * Real.cos (q * (x - y))) =
      fun y ↦ K y * Real.cos (q * y) * Real.cos (q * x) +
        K y * Real.sin (q * y) * Real.sin (q * x) := funext fun y ↦ by
    rw [mul_sub, Real.cos_sub]; ring
  have h1 : IntervalIntegrable (fun y ↦ K y * Real.cos (q * y) * Real.cos (q * x))
      volume (-1) 1 :=
    ((hK.intervalIntegrable (-1) 1).mul_continuousOn
      (Real.continuous_cos.comp (continuous_const.mul continuous_id')).continuousOn).mul_const _
  have h2 : IntervalIntegrable (fun y ↦ K y * Real.sin (q * y) * Real.sin (q * x))
      volume (-1) 1 :=
    ((hK.intervalIntegrable (-1) 1).mul_continuousOn
      (Real.continuous_sin.comp (continuous_const.mul continuous_id')).continuousOn).mul_const _
  rw [hadd, intervalIntegral.integral_add h1 h2, hsin_odd, add_zero]

/-- Action of `periodicKernelConv 1 K` on `sin (q * x)` is multiplication by
`kernelFourierCos K q`. -/
theorem periodicKernelConv_sin {K : ℝ → ℝ} (hK : IsSymmetricCompactKernel 1 K) (q x : ℝ) :
    periodicKernelConv 1 K (fun z ↦ Real.sin (q * z)) x =
      kernelFourierCos K q * Real.sin (q * x) := by
  rw [periodicKernelConv_apply, kernelFourierCos_def, ← intervalIntegral.integral_mul_const]
  have hsin_odd : ∫ y in (-1 : ℝ)..1, K y * Real.sin (q * y) * Real.cos (q * x) = 0 := by
    rw [intervalIntegral.integral_mul_const, integral_even_mul_sin_eq_zero hK q, zero_mul]
  have hsub : (fun y : ℝ ↦ K y * Real.sin (q * (x - y))) =
      fun y ↦ K y * Real.cos (q * y) * Real.sin (q * x) -
        K y * Real.sin (q * y) * Real.cos (q * x) := funext fun y ↦ by
    rw [mul_sub, Real.sin_sub]; ring
  have h1 : IntervalIntegrable (fun y ↦ K y * Real.cos (q * y) * Real.sin (q * x))
      volume (-1) 1 :=
    ((hK.intervalIntegrable (-1) 1).mul_continuousOn
      (Real.continuous_cos.comp (continuous_const.mul continuous_id')).continuousOn).mul_const _
  have h2 : IntervalIntegrable (fun y ↦ K y * Real.sin (q * y) * Real.cos (q * x))
      volume (-1) 1 :=
    ((hK.intervalIntegrable (-1) 1).mul_continuousOn
      (Real.continuous_sin.comp (continuous_const.mul continuous_id')).continuousOn).mul_const _
  rw [hsub, intervalIntegral.integral_sub h1 h2, hsin_odd, sub_zero]

/-- Action of `periodicKernelConvC 1 K` on `exp (I * q * x)` (Equation `\eqref{eq:hat_K}`). -/
theorem periodicKernelConvC_exp {K : ℝ → ℝ} (hK : IsSymmetricCompactKernel 1 K) (q x : ℝ) :
    periodicKernelConvC 1 K (fun z ↦ Complex.exp (Complex.I * (q : ℂ) * (z : ℂ))) x =
      (kernelFourierCos K q : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by
  rw [periodicKernelConvC_apply, ← integral_kernel_exp_neg_eq hK q,
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  calc (K y : ℂ) * Complex.exp (Complex.I * (q : ℂ) * ((x - y : ℝ) : ℂ))
      = (K y : ℂ) * (Complex.exp (-Complex.I * (q : ℂ) * (y : ℂ)) *
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) := by
        rw [← Complex.exp_add]
        congr 2
        push_cast
        ring
    _ = (K y : ℂ) * Complex.exp (-Complex.I * (q : ℂ) * (y : ℂ)) *
          Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by ring

/-- The top-hat kernel `K_α` of sensing radius `α > 0` (Equation `\eqref{eq:top-hat}`). -/
def topHatKernel (α x : ℝ) : ℝ :=
  if |x| ≤ α then (2 * α)⁻¹ else 0

/-- The nondimensional unit-radius top-hat kernel `K_1` (Equation `\eqref{eq:ndtop-hat}`). -/
def ndTopHatKernel (x : ℝ) : ℝ := topHatKernel 1 x

theorem topHatKernel_def (α x : ℝ) :
    topHatKernel α x = if |x| ≤ α then (2 * α)⁻¹ else 0 := rfl

theorem ndTopHatKernel_def (x : ℝ) :
    ndTopHatKernel x = if |x| ≤ (1 : ℝ) then (2 : ℝ)⁻¹ else 0 := by
  simp [ndTopHatKernel, topHatKernel]

@[simp]
theorem topHatKernel_of_abs_le {α x : ℝ} (hx : |x| ≤ α) :
    topHatKernel α x = (2 * α)⁻¹ := by
  simp [topHatKernel, hx]

@[simp]
theorem topHatKernel_of_lt_abs {α x : ℝ} (hx : α < |x|) :
    topHatKernel α x = 0 := by
  simp [topHatKernel, not_le.mpr hx]

@[simp]
theorem ndTopHatKernel_of_abs_le {x : ℝ} (hx : |x| ≤ (1 : ℝ)) :
    ndTopHatKernel x = (2 : ℝ)⁻¹ := by
  simp [ndTopHatKernel_def, hx]

@[simp]
theorem ndTopHatKernel_of_lt_abs {x : ℝ} (hx : (1 : ℝ) < |x|) :
    ndTopHatKernel x = 0 := by
  simp [ndTopHatKernel_def, not_le.mpr hx]

/-- The top-hat kernel `topHatKernel α` satisfies `IsSymmetricCompactKernel α` for every
`α > 0`, establishing non-vacuity of `IsSymmetricCompactKernel` on the paper's main kernel. -/
theorem topHatKernel_isSymmetricCompactKernel {α : ℝ} (hα : 0 < α) :
    IsSymmetricCompactKernel α (topHatKernel α) := by
  refine ⟨hα, fun x ↦ ?_, fun x ↦ ?_, fun x hx ↦ ?_, ?_, ?_⟩
  · simp [topHatKernel, abs_neg]
  · dsimp [topHatKernel]; split_ifs <;> positivity
  · simp [topHatKernel, not_le.mpr hx]
  · have heq : topHatKernel α = (Set.Icc (-α) α).indicator (fun _ ↦ (2 * α)⁻¹) := by
      ext x
      simp only [topHatKernel, Set.indicator_apply, Set.mem_Icc, abs_le]
    rw [heq]
    exact (integrableOn_const (isCompact_Icc.measure_lt_top.ne)).integrable_indicator
      measurableSet_Icc
  · have hcongr : Set.EqOn (topHatKernel α) (fun _ ↦ (2 * α)⁻¹) (Set.uIcc (-α) α) := by
      intro x hx
      rw [Set.uIcc_of_le (by linarith), Set.mem_Icc] at hx
      simp [topHatKernel, abs_le.mpr hx]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
    have h2α : (2 * α) ≠ 0 := by positivity
    calc (α - -α) * (2 * α)⁻¹ = (2 * α) * (2 * α)⁻¹ := by ring
      _ = 1 := mul_inv_cancel₀ h2α

/-- The nondimensional top-hat kernel `ndTopHatKernel` satisfies `IsSymmetricCompactKernel 1`. -/
theorem ndTopHatKernel_isSymmetricCompactKernel :
    IsSymmetricCompactKernel 1 ndTopHatKernel :=
  topHatKernel_isSymmetricCompactKernel zero_lt_one

/-! ### 2. Dimensional and Nondimensional Advection-Diffusion PDE Systems -/

/-- Classical `l`-periodic solution `(u₁, u₂)` to the dimensional two-species nonlocal
advection-diffusion system (`\eqref{eq:system1}`--`\eqref{eq:bc}`) with diffusion coefficient
`D > 0`, domain length `l > 0`, sensing radius `α ∈ (0, l / 2)`, advection strength `γ`, and
symmetric compactly supported kernel `K`. -/
def IsAdvectionDiffusionSol (D l α γ : ℝ) (K : ℝ → ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) : Prop :=
  0 < D ∧ 0 < l ∧ 0 < α ∧ α < l / 2 ∧
  IsSymmetricCompactKernel α K ∧
  (∀ t, Function.Periodic (fun x ↦ u₁ x t) l) ∧
  (∀ t, Function.Periodic (fun x ↦ u₂ x t) l) ∧
  (∀ t, ContDiff ℝ 2 (fun x ↦ u₁ x t)) ∧
  (∀ t, ContDiff ℝ 2 (fun x ↦ u₂ x t)) ∧
  (∀ x, Differentiable ℝ (fun t ↦ u₁ x t)) ∧
  (∀ x, Differentiable ℝ (fun t ↦ u₂ x t)) ∧
  Continuous (Function.uncurry u₁) ∧
  Continuous (Function.uncurry u₂) ∧
  Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ u₁ p.1 t) p.2) ∧
  Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ u₂ p.1 t) p.2) ∧
  (∀ x t,
    deriv (fun s ↦ u₁ x s) t =
      D * iteratedDeriv 2 (fun y ↦ u₁ y t) x +
        γ * deriv (fun y ↦ u₁ y t * deriv (periodicKernelConv α K (fun z ↦ u₂ z t)) y) x) ∧
  (∀ x t,
    deriv (fun s ↦ u₂ x s) t =
      D * iteratedDeriv 2 (fun y ↦ u₂ y t) x +
        γ * deriv (fun y ↦ u₂ y t * deriv (periodicKernelConv α K (fun z ↦ u₁ z t)) y) x)

/-- Definitional unfolding of `IsAdvectionDiffusionSol`. -/
theorem isAdvectionDiffusionSol_def (D l α γ : ℝ) (K : ℝ → ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) :
    IsAdvectionDiffusionSol D l α γ K u₁ u₂ =
      (0 < D ∧ 0 < l ∧ 0 < α ∧ α < l / 2 ∧
      IsSymmetricCompactKernel α K ∧
      (∀ t, Function.Periodic (fun x ↦ u₁ x t) l) ∧
      (∀ t, Function.Periodic (fun x ↦ u₂ x t) l) ∧
      (∀ t, ContDiff ℝ 2 (fun x ↦ u₁ x t)) ∧
      (∀ t, ContDiff ℝ 2 (fun x ↦ u₂ x t)) ∧
      (∀ x, Differentiable ℝ (fun t ↦ u₁ x t)) ∧
      (∀ x, Differentiable ℝ (fun t ↦ u₂ x t)) ∧
      Continuous (Function.uncurry u₁) ∧
      Continuous (Function.uncurry u₂) ∧
      Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ u₁ p.1 t) p.2) ∧
      Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ u₂ p.1 t) p.2) ∧
      (∀ x t,
        deriv (fun s ↦ u₁ x s) t =
          D * iteratedDeriv 2 (fun y ↦ u₁ y t) x +
            γ * deriv (fun y ↦ u₁ y t * deriv (periodicKernelConv α K (fun z ↦ u₂ z t)) y) x) ∧
      (∀ x t,
        deriv (fun s ↦ u₂ x s) t =
          D * iteratedDeriv 2 (fun y ↦ u₂ y t) x +
            γ * deriv (fun y ↦ u₂ y t * deriv (periodicKernelConv α K (fun z ↦ u₁ z t)) y) x)) :=
  rfl

/-- Characterization of `IsAdvectionDiffusionSol`. -/
theorem isAdvectionDiffusionSol_iff {D l α γ : ℝ} {K : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ} :
    IsAdvectionDiffusionSol D l α γ K u₁ u₂ ↔
      0 < D ∧ 0 < l ∧ 0 < α ∧ α < l / 2 ∧
      IsSymmetricCompactKernel α K ∧
      (∀ t, Function.Periodic (fun x ↦ u₁ x t) l) ∧
      (∀ t, Function.Periodic (fun x ↦ u₂ x t) l) ∧
      (∀ t, ContDiff ℝ 2 (fun x ↦ u₁ x t)) ∧
      (∀ t, ContDiff ℝ 2 (fun x ↦ u₂ x t)) ∧
      (∀ x, Differentiable ℝ (fun t ↦ u₁ x t)) ∧
      (∀ x, Differentiable ℝ (fun t ↦ u₂ x t)) ∧
      Continuous (Function.uncurry u₁) ∧
      Continuous (Function.uncurry u₂) ∧
      Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ u₁ p.1 t) p.2) ∧
      Continuous (fun p : ℝ × ℝ ↦ deriv (fun t ↦ u₂ p.1 t) p.2) ∧
      (∀ x t,
        deriv (fun s ↦ u₁ x s) t =
          D * iteratedDeriv 2 (fun y ↦ u₁ y t) x +
            γ * deriv (fun y ↦ u₁ y t * deriv (periodicKernelConv α K (fun z ↦ u₂ z t)) y) x) ∧
      (∀ x t,
        deriv (fun s ↦ u₂ x s) t =
          D * iteratedDeriv 2 (fun y ↦ u₂ y t) x +
            γ * deriv (fun y ↦ u₂ y t * deriv (periodicKernelConv α K (fun z ↦ u₁ z t)) y) x) :=
  Iff.rfl

/-- Nondimensional `L`-periodic solution `(u₁, u₂)` to Equation `\eqref{eq:ndsystem}` with
rescaled domain length `L > 2`, rescaled advection strength `γ`, and unit-radius kernel `K`. -/
def IsNDAdvectionDiffusionSol (L γ : ℝ) (K : ℝ → ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) : Prop :=
  IsAdvectionDiffusionSol 1 L 1 γ K u₁ u₂

theorem isNDAdvectionDiffusionSol_def (L γ : ℝ) (K : ℝ → ℝ) (u₁ u₂ : ℝ → ℝ → ℝ) :
    IsNDAdvectionDiffusionSol L γ K u₁ u₂ = IsAdvectionDiffusionSol 1 L 1 γ K u₁ u₂ := rfl

/-- Characterization of `IsNDAdvectionDiffusionSol`. -/
theorem isNDAdvectionDiffusionSol_iff {L γ : ℝ} {K : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ} :
    IsNDAdvectionDiffusionSol L γ K u₁ u₂ ↔ IsAdvectionDiffusionSol 1 L 1 γ K u₁ u₂ :=
  Iff.rfl

/-- Boundary values at `-l / 2` and `l / 2` for `uᵢ` and `∂ₓ uᵢ` agree automatically for any
solution of `IsAdvectionDiffusionSol` (Equation `\eqref{eq:bc}`). -/
theorem IsAdvectionDiffusionSol.boundary_eq {D l α γ : ℝ} {K : ℝ → ℝ} {u₁ u₂ : ℝ → ℝ → ℝ}
    (h : IsAdvectionDiffusionSol D l α γ K u₁ u₂) (t : ℝ) :
    u₁ (-l / 2) t = u₁ (l / 2) t ∧
    deriv (fun x ↦ u₁ x t) (-l / 2) = deriv (fun x ↦ u₁ x t) (l / 2) ∧
    u₂ (-l / 2) t = u₂ (l / 2) t ∧
    deriv (fun x ↦ u₂ x t) (-l / 2) = deriv (fun x ↦ u₂ x t) (l / 2) := by
  have hp₁ := h.2.2.2.2.2.1 t
  have hp₂ := h.2.2.2.2.2.2.1 t
  have hshift : -l / 2 + l = l / 2 := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hshift] using (hp₁ (-l / 2)).symm
  · simpa [hshift] using (hp₁.deriv (-l / 2)).symm
  · simpa [hshift] using (hp₂ (-l / 2)).symm
  · simpa [hshift] using (hp₂.deriv (-l / 2)).symm

/-- Every spatially and temporally constant state `(c₁, c₂)` solves the dimensional
advection-diffusion PDE (`IsAdvectionDiffusionSol`), certifying non-vacuity of the PDE predicate. -/
theorem isAdvectionDiffusionSol_const {D l α γ : ℝ} {K : ℝ → ℝ} (hD : 0 < D) (hl : 0 < l)
    (hαl : α < l / 2) (hK : IsSymmetricCompactKernel α K) (c₁ c₂ : ℝ) :
    IsAdvectionDiffusionSol D l α γ K (fun _ _ ↦ c₁) (fun _ _ ↦ c₂) := by
  refine ⟨hD, hl, hK.alpha_pos, hαl, hK,
    fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ ↦ contDiff_const, fun _ ↦ contDiff_const,
    fun _ ↦ differentiable_const _, fun _ ↦ differentiable_const _,
    continuous_const, continuous_const, ?_, ?_, ?_, ?_⟩
  · simpa only [deriv_const'] using (continuous_const : Continuous (fun _ : ℝ × ℝ ↦ (0 : ℝ)))
  · simpa only [deriv_const'] using (continuous_const : Continuous (fun _ : ℝ × ℝ ↦ (0 : ℝ)))
  · intro x t
    have hderiv_conv : deriv (periodicKernelConv α K (fun _ ↦ c₂)) = 0 := by
      rw [show periodicKernelConv α K (fun _ ↦ c₂) = fun _ ↦ c₂ from
        funext (periodicKernelConv_const hK c₂)]
      ext y; simp
    simp [deriv_const, iteratedDeriv_const, hderiv_conv]
  · intro x t
    have hderiv_conv : deriv (periodicKernelConv α K (fun _ ↦ c₁)) = 0 := by
      rw [show periodicKernelConv α K (fun _ ↦ c₁) = fun _ ↦ c₁ from
        funext (periodicKernelConv_const hK c₁)]
      ext y; simp
    simp [deriv_const, iteratedDeriv_const, hderiv_conv]

/-- Every constant state `(u₁bar, u₂bar)` solves the nondimensional PDE `IsNDAdvectionDiffusionSol`
for `L > 2` and any unit-radius kernel `K`. -/
theorem isNDAdvectionDiffusionSol_const {L γ : ℝ} (hL : 2 < L) {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel 1 K) (u₁bar u₂bar : ℝ) :
    IsNDAdvectionDiffusionSol L γ K (fun _ _ ↦ u₁bar) (fun _ _ ↦ u₂bar) :=
  isAdvectionDiffusionSol_const zero_lt_one (by linarith) (by linarith) hK u₁bar u₂bar

/-- The dimensional homogeneous equilibrium `(p₁ / l, p₂ / l)` (Section 2). -/
def homogeneousEquilibrium (p₁ p₂ l : ℝ) : ℝ × ℝ := (p₁ / l, p₂ / l)

/-- Definitional unfolding of `homogeneousEquilibrium`. -/
theorem homogeneousEquilibrium_def (p₁ p₂ l : ℝ) :
    homogeneousEquilibrium p₁ p₂ l = (p₁ / l, p₂ / l) := rfl

/-- The nondimensional homogeneous equilibrium `(p₁, p₂)` (Equation `\eqref{eq:equilibrium}`). -/
def ndEquilibrium (p₁ p₂ : ℝ) : ℝ × ℝ := (p₁, p₂)

/-- Definitional unfolding of `ndEquilibrium`. -/
theorem ndEquilibrium_def (p₁ p₂ : ℝ) : ndEquilibrium p₁ p₂ = (p₁, p₂) := rfl

/-! ### 3. Linear Stability Matrix, Wavenumbers, and Thresholds -/

/-- Admissible periodic wavenumber `q_m = 2 π m / L` on `[-L/2, L/2]` (Equation `\eqref{eq:qm}`). -/
def admissibleWavenumber (L : ℝ) (m : ℕ) : ℝ := 2 * Real.pi * (m : ℝ) / L

/-- Definitional unfolding of `admissibleWavenumber`. -/
theorem admissibleWavenumber_def (L : ℝ) (m : ℕ) :
    admissibleWavenumber L m = 2 * Real.pi * (m : ℝ) / L := rfl

@[simp, grind =]
theorem admissibleWavenumber_zero (L : ℝ) : admissibleWavenumber L 0 = 0 := by
  simp [admissibleWavenumber]

/-- Linearized Fourier symbol matrix `ℒ(q)` from Equation `\eqref{eq:L}`. -/
def linearStabilityMatrix (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -(q ^ 2)
    | 0, 1 => -(q ^ 2 * (γ * u₁bar * kernelFourierCos K q))
    | 1, 0 => -(q ^ 2 * (γ * u₂bar * kernelFourierCos K q))
    | 1, 1 => -(q ^ 2)

/-- Definitional unfolding of `linearStabilityMatrix`. -/
theorem linearStabilityMatrix_def (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) :
    linearStabilityMatrix γ u₁bar u₂bar K q =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -(q ^ 2)
        | 0, 1 => -(q ^ 2 * (γ * u₁bar * kernelFourierCos K q))
        | 1, 0 => -(q ^ 2 * (γ * u₂bar * kernelFourierCos K q))
        | 1, 1 => -(q ^ 2) := rfl

@[simp]
theorem linearStabilityMatrix_apply_00 (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) :
    linearStabilityMatrix γ u₁bar u₂bar K q 0 0 = -(q ^ 2) := rfl

@[simp]
theorem linearStabilityMatrix_apply_01 (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) :
    linearStabilityMatrix γ u₁bar u₂bar K q 0 1 =
      -(q ^ 2 * (γ * u₁bar * kernelFourierCos K q)) := rfl

@[simp]
theorem linearStabilityMatrix_apply_10 (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) :
    linearStabilityMatrix γ u₁bar u₂bar K q 1 0 =
      -(q ^ 2 * (γ * u₂bar * kernelFourierCos K q)) := rfl

@[simp]
theorem linearStabilityMatrix_apply_11 (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) :
    linearStabilityMatrix γ u₁bar u₂bar K q 1 1 = -(q ^ 2) := rfl

/-- Linear growth rate `λ⁺(q) = -q² (1 + γ |K̂(q)| √(ū₁ ū₂))` (Equation `\eqref{eq:lambdapm}`). -/
def growthRatePlus (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) : ℝ :=
  -(q ^ 2) * (1 + γ * |kernelFourierCos K q| * Real.sqrt (u₁bar * u₂bar))

/-- Definitional unfolding of `growthRatePlus`. -/
theorem growthRatePlus_def (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) :
    growthRatePlus γ u₁bar u₂bar K q =
      -(q ^ 2) * (1 + γ * |kernelFourierCos K q| * Real.sqrt (u₁bar * u₂bar)) := rfl

/-- Linear growth rate `λ⁻(q) = -q² (1 - γ |K̂(q)| √(ū₁ ū₂))` (Equation `\eqref{eq:lambdapm}`). -/
def growthRateMinus (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) : ℝ :=
  -(q ^ 2) * (1 - γ * |kernelFourierCos K q| * Real.sqrt (u₁bar * u₂bar))

/-- Definitional unfolding of `growthRateMinus`. -/
theorem growthRateMinus_def (γ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) :
    growthRateMinus γ u₁bar u₂bar K q =
      -(q ^ 2) * (1 - γ * |kernelFourierCos K q| * Real.sqrt (u₁bar * u₂bar)) := rfl

/-- Positive instability threshold `γ⁺(q) = 1 / (|K̂(q)| √(ū₁ ū₂))` (`\eqref{eq:gammapm}`). -/
def instabilityThresholdPlus (u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) : ℝ :=
  1 / (|kernelFourierCos K q| * Real.sqrt (u₁bar * u₂bar))

/-- Definitional unfolding of `instabilityThresholdPlus`. -/
theorem instabilityThresholdPlus_def (u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) :
    instabilityThresholdPlus u₁bar u₂bar K q =
      1 / (|kernelFourierCos K q| * Real.sqrt (u₁bar * u₂bar)) := rfl

/-- Negative instability threshold `γ⁻(q) = -1 / (|K̂(q)| √(ū₁ ū₂))` (`\eqref{eq:gammapm}`). -/
def instabilityThresholdMinus (u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) : ℝ :=
  -(1 / (|kernelFourierCos K q| * Real.sqrt (u₁bar * u₂bar)))

/-- Definitional unfolding of `instabilityThresholdMinus`. -/
theorem instabilityThresholdMinus_def (u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (q : ℝ) :
    instabilityThresholdMinus u₁bar u₂bar K q =
      -(1 / (|kernelFourierCos K q| * Real.sqrt (u₁bar * u₂bar))) := rfl

/-! ### 4. Weakly Nonlinear Coefficients, Amplitude Systems, and Stability Matrix -/

/-- Critical kernel vector second component `ρ₂ = -1 / (γ_c ū₁ K̂(q_c))`
(Equation `\eqref{rhos}`). -/
def modeVectorRho₂ (γc u₁bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) : ℝ :=
  -(1 / (γc * u₁bar * kernelFourierCos K qc))

/-- Definitional unfolding of `modeVectorRho₂`. -/
theorem modeVectorRho₂_def (γc u₁bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) :
    modeVectorRho₂ γc u₁bar K qc = -(1 / (γc * u₁bar * kernelFourierCos K qc)) := rfl

/-- Adjoint kernel vector second component `a₂ = -1 / (γ_c ū₂ K̂(q_c))` (`\eqref{eq:aest}`). -/
def adjointVectorA₂ (γc u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) : ℝ :=
  -(1 / (γc * u₂bar * kernelFourierCos K qc))

/-- Definitional unfolding of `adjointVectorA₂`. -/
theorem adjointVectorA₂_def (γc u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) :
    adjointVectorA₂ γc u₂bar K qc = -(1 / (γc * u₂bar * kernelFourierCos K qc)) := rfl

/-- Second-harmonic first component `ψ₁` (Equation `\eqref{rhos}`). -/
def harmonicCoeffPsi₁ (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) : ℝ :=
  (1 / (2 * u₁bar)) *
    ((1 - γc * u₁bar * kernelFourierCos K (2 * qc)) /
      (1 - γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K (2 * qc) ^ 2))

/-- Definitional unfolding of `harmonicCoeffPsi₁`. -/
theorem harmonicCoeffPsi₁_def (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) :
    harmonicCoeffPsi₁ γc u₁bar u₂bar K qc =
      (1 / (2 * u₁bar)) *
        ((1 - γc * u₁bar * kernelFourierCos K (2 * qc)) /
          (1 - γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K (2 * qc) ^ 2)) := rfl

/-- Second-harmonic second component `ψ₂` (Equation `\eqref{rhos}`). -/
def harmonicCoeffPsi₂ (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) : ℝ :=
  (1 / (2 * u₁bar)) *
    ((1 - γc * u₂bar * kernelFourierCos K (2 * qc)) /
      (1 - γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K (2 * qc) ^ 2))

/-- Definitional unfolding of `harmonicCoeffPsi₂`. -/
theorem harmonicCoeffPsi₂_def (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) :
    harmonicCoeffPsi₂ γc u₁bar u₂bar K qc =
      (1 / (2 * u₁bar)) *
        ((1 - γc * u₂bar * kernelFourierCos K (2 * qc)) /
          (1 - γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K (2 * qc) ^ 2)) := rfl

/-- Linear Stuart–Landau coefficient `σ = q_c² γ⁽²⁾ / γ_c` (Equation `\eqref{eq:Acoeff}`). -/
def stuartLandauSigma (γc γ₂ qc : ℝ) : ℝ :=
  qc ^ 2 * (γ₂ / γc)

/-- Definitional unfolding of `stuartLandauSigma`. -/
theorem stuartLandauSigma_def (γc γ₂ qc : ℝ) :
    stuartLandauSigma γc γ₂ qc = qc ^ 2 * (γ₂ / γc) := rfl

/-- Cubic Stuart–Landau coefficient `Λ` (Equation `\eqref{eq:coefficients_ampl_eq}`). -/
def stuartLandauLambda (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) : ℝ :=
  (1 / 2 : ℝ) * qc ^ 2 * γc *
    (2 * kernelFourierCos K (2 * qc) *
        (harmonicCoeffPsi₁ γc u₁bar u₂bar K qc + harmonicCoeffPsi₂ γc u₁bar u₂bar K qc) -
      kernelFourierCos K qc *
        (harmonicCoeffPsi₁ γc u₁bar u₂bar K qc * modeVectorRho₂ γc u₁bar K qc +
          harmonicCoeffPsi₂ γc u₁bar u₂bar K qc * adjointVectorA₂ γc u₂bar K qc))

/-- Definitional unfolding of `stuartLandauLambda`. -/
theorem stuartLandauLambda_def (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) :
    stuartLandauLambda γc u₁bar u₂bar K qc =
      (1 / 2 : ℝ) * qc ^ 2 * γc *
        (2 * kernelFourierCos K (2 * qc) *
            (harmonicCoeffPsi₁ γc u₁bar u₂bar K qc + harmonicCoeffPsi₂ γc u₁bar u₂bar K qc) -
          kernelFourierCos K qc *
            (harmonicCoeffPsi₁ γc u₁bar u₂bar K qc * modeVectorRho₂ γc u₁bar K qc +
              harmonicCoeffPsi₂ γc u₁bar u₂bar K qc * adjointVectorA₂ γc u₂bar K qc)) := rfl

/-- Zero-mode coupling coefficient `δ = (1/2) q_c² (ψ₀₁/ū₁ + ψ₀₂/ū₂)` (`\eqref{eq:Acoeff}`). -/
def zeroModeCouplingDelta (u₁bar u₂bar qc ψ₀₁ ψ₀₂ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * qc ^ 2 * (ψ₀₁ / u₁bar + ψ₀₂ / u₂bar)

/-- Definitional unfolding of `zeroModeCouplingDelta`. -/
theorem zeroModeCouplingDelta_def (u₁bar u₂bar qc ψ₀₁ ψ₀₂ : ℝ) :
    zeroModeCouplingDelta u₁bar u₂bar qc ψ₀₁ ψ₀₂ =
      (1 / 2 : ℝ) * qc ^ 2 * (ψ₀₁ / u₁bar + ψ₀₂ / u₂bar) := rfl

/-- Coupling coefficient `ν = q_c² / ū₁` in Equation `\eqref{eq:Bcoeff}`. -/
def amplitudeNu (u₁bar qc : ℝ) : ℝ := qc ^ 2 / u₁bar

/-- Definitional unfolding of `amplitudeNu`. -/
theorem amplitudeNu_def (u₁bar qc : ℝ) : amplitudeNu u₁bar qc = qc ^ 2 / u₁bar := rfl

/-- Zero-mode diffusivity `μ = 1 + γ_c ū₁ K̂(0)` in Equation `\eqref{eq:Bcoeff}`. -/
def zeroModeMu (γc u₁bar : ℝ) (K : ℝ → ℝ) : ℝ := 1 + γc * u₁bar * kernelFourierCos K 0

/-- Definitional unfolding of `zeroModeMu`. -/
theorem zeroModeMu_def (γc u₁bar : ℝ) (K : ℝ → ℝ) :
    zeroModeMu γc u₁bar K = 1 + γc * u₁bar * kernelFourierCos K 0 := rfl

/-- Zero-mode forcing coefficient `η = 1 / ū₁` in Equation `\eqref{eq:Bcoeff}`. -/
def amplitudeEta (u₁bar : ℝ) : ℝ := 1 / u₁bar

/-- Definitional unfolding of `amplitudeEta`. -/
theorem amplitudeEta_def (u₁bar : ℝ) : amplitudeEta u₁bar = 1 / u₁bar := rfl

/-- Stability indicator `Γ = Λ μ / (η ν) - 1` (Equation `\eqref{eq:Gamma}`). -/
def stabilityGamma (Lambda mu eta nu : ℝ) : ℝ := Lambda * mu / (eta * nu) - 1

/-- Definitional unfolding of `stabilityGamma`. -/
theorem stabilityGamma_def (Lambda mu eta nu : ℝ) :
    stabilityGamma Lambda mu eta nu = Lambda * mu / (eta * nu) - 1 := rfl

/-- Solutions `(A, B)` to the uncoupled Stuart–Landau system `\eqref{eq:A2}` when `ū₁ ≠ ū₂`. -/
def IsStuartLandauSol (σ Lambda : ℝ) (A : ℝ → ℝ → ℂ) (B : ℝ → ℝ → ℝ) : Prop :=
  (∀ X T, HasDerivAt (fun t ↦ A X t)
    ((σ : ℂ) * A X T - (Lambda : ℂ) * ((Complex.normSq (A X T) : ℝ) : ℂ) * A X T) T) ∧
  (∀ X T, B X T = 0)

/-- Definitional unfolding of `IsStuartLandauSol`. -/
theorem isStuartLandauSol_def (σ Lambda : ℝ) (A : ℝ → ℝ → ℂ) (B : ℝ → ℝ → ℝ) :
    IsStuartLandauSol σ Lambda A B =
      ((∀ X T, HasDerivAt (fun t ↦ A X t)
        ((σ : ℂ) * A X T - (Lambda : ℂ) * ((Complex.normSq (A X T) : ℝ) : ℂ) * A X T) T) ∧
      (∀ X T, B X T = 0)) := rfl

/-- Characterization of `IsStuartLandauSol`. -/
theorem isStuartLandauSol_iff {σ Lambda : ℝ} {A : ℝ → ℝ → ℂ} {B : ℝ → ℝ → ℝ} :
    IsStuartLandauSol σ Lambda A B ↔
      (∀ X T, HasDerivAt (fun t ↦ A X t)
        ((σ : ℂ) * A X T - (Lambda : ℂ) * ((Complex.normSq (A X T) : ℝ) : ℂ) * A X T) T) ∧
      (∀ X T, B X T = 0) := Iff.rfl

/-- Solutions `(A, B)` to the coupled Ginzburg–Landau and zero-mode amplitude system
`\eqref{eq:AB2}` when `ū₁ = ū₂`. -/
def IsCoupledAmplitudeSol (σ Lambda nu mu eta : ℝ) (A : ℝ → ℝ → ℂ) (B : ℝ → ℝ → ℝ) : Prop :=
  (∀ X T, HasDerivAt (fun t ↦ A X t)
    ((σ : ℂ) * A X T - (Lambda : ℂ) * ((Complex.normSq (A X T) : ℝ) : ℂ) * A X T +
      (nu : ℂ) * A X T * (B X T : ℂ)) T) ∧
  (∀ X T, HasDerivAt (fun t ↦ B X t)
    (mu * iteratedDeriv 2 (fun x ↦ B x T) X -
      eta * iteratedDeriv 2 (fun x ↦ Complex.normSq (A x T)) X) T)

/-- Definitional unfolding of `IsCoupledAmplitudeSol`. -/
theorem isCoupledAmplitudeSol_def (σ Lambda nu mu eta : ℝ) (A : ℝ → ℝ → ℂ) (B : ℝ → ℝ → ℝ) :
    IsCoupledAmplitudeSol σ Lambda nu mu eta A B =
      ((∀ X T, HasDerivAt (fun t ↦ A X t)
        ((σ : ℂ) * A X T - (Lambda : ℂ) * ((Complex.normSq (A X T) : ℝ) : ℂ) * A X T +
          (nu : ℂ) * A X T * (B X T : ℂ)) T) ∧
      (∀ X T, HasDerivAt (fun t ↦ B X t)
        (mu * iteratedDeriv 2 (fun x ↦ B x T) X -
          eta * iteratedDeriv 2 (fun x ↦ Complex.normSq (A x T)) X) T)) := rfl

/-- Characterization of `IsCoupledAmplitudeSol`. -/
theorem isCoupledAmplitudeSol_iff {σ Lambda nu mu eta : ℝ} {A : ℝ → ℝ → ℂ} {B : ℝ → ℝ → ℝ} :
    IsCoupledAmplitudeSol σ Lambda nu mu eta A B ↔
      (∀ X T, HasDerivAt (fun t ↦ A X t)
        ((σ : ℂ) * A X T - (Lambda : ℂ) * ((Complex.normSq (A X T) : ℝ) : ℂ) * A X T +
          (nu : ℂ) * A X T * (B X T : ℂ)) T) ∧
      (∀ X T, HasDerivAt (fun t ↦ B X t)
        (mu * iteratedDeriv 2 (fun x ↦ B x T) X -
          eta * iteratedDeriv 2 (fun x ↦ Complex.normSq (A x T)) X) T) := Iff.rfl

/-- Linear stability `3 × 3` matrix for mode `Q` in Proposition `\ref{pr:stability}`
(Equation `\eqref{eq:VWU}`). -/
def patternStabilityMatrix (σ nu a₀ eta mu Q : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => -σ
    | 0, 1 => -σ
    | 0, 2 => nu * a₀
    | 1, 0 => -σ
    | 1, 1 => -σ
    | 1, 2 => nu * a₀
    | 2, 0 => eta * a₀ * Q ^ 2
    | 2, 1 => eta * a₀ * Q ^ 2
    | 2, 2 => -(mu * Q ^ 2)

/-- Definitional unfolding of `patternStabilityMatrix`. -/
theorem patternStabilityMatrix_def (σ nu a₀ eta mu Q : ℝ) :
    patternStabilityMatrix σ nu a₀ eta mu Q =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => -σ
        | 0, 1 => -σ
        | 0, 2 => nu * a₀
        | 1, 0 => -σ
        | 1, 1 => -σ
        | 1, 2 => nu * a₀
        | 2, 0 => eta * a₀ * Q ^ 2
        | 2, 1 => eta * a₀ * Q ^ 2
        | 2, 2 => -(mu * Q ^ 2) := rfl

@[simp] theorem patternStabilityMatrix_00 (σ nu a₀ eta mu Q : ℝ) :
    patternStabilityMatrix σ nu a₀ eta mu Q 0 0 = -σ := rfl
@[simp] theorem patternStabilityMatrix_01 (σ nu a₀ eta mu Q : ℝ) :
    patternStabilityMatrix σ nu a₀ eta mu Q 0 1 = -σ := rfl
@[simp] theorem patternStabilityMatrix_02 (σ nu a₀ eta mu Q : ℝ) :
    patternStabilityMatrix σ nu a₀ eta mu Q 0 2 = nu * a₀ := rfl
@[simp] theorem patternStabilityMatrix_10 (σ nu a₀ eta mu Q : ℝ) :
    patternStabilityMatrix σ nu a₀ eta mu Q 1 0 = -σ := rfl
@[simp] theorem patternStabilityMatrix_11 (σ nu a₀ eta mu Q : ℝ) :
    patternStabilityMatrix σ nu a₀ eta mu Q 1 1 = -σ := rfl
@[simp] theorem patternStabilityMatrix_12 (σ nu a₀ eta mu Q : ℝ) :
    patternStabilityMatrix σ nu a₀ eta mu Q 1 2 = nu * a₀ := rfl
@[simp] theorem patternStabilityMatrix_20 (σ nu a₀ eta mu Q : ℝ) :
    patternStabilityMatrix σ nu a₀ eta mu Q 2 0 = eta * a₀ * Q ^ 2 := rfl
@[simp] theorem patternStabilityMatrix_21 (σ nu a₀ eta mu Q : ℝ) :
    patternStabilityMatrix σ nu a₀ eta mu Q 2 1 = eta * a₀ * Q ^ 2 := rfl
@[simp] theorem patternStabilityMatrix_22 (σ nu a₀ eta mu Q : ℝ) :
    patternStabilityMatrix σ nu a₀ eta mu Q 2 2 = -(mu * Q ^ 2) := rfl

/-- Larger nonzero branch growth rate `λ̄⁺(Q)` from Proposition `\ref{pr:stability}`. -/
def patternGrowthRatePlus (σ nu a₀ eta mu Q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-(mu * Q ^ 2) - 2 * σ +
    Real.sqrt (mu ^ 2 * Q ^ 4 + Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) + 4 * σ ^ 2))

/-- Definitional unfolding of `patternGrowthRatePlus`. -/
theorem patternGrowthRatePlus_def (σ nu a₀ eta mu Q : ℝ) :
    patternGrowthRatePlus σ nu a₀ eta mu Q =
      (1 / 2 : ℝ) * (-(mu * Q ^ 2) - 2 * σ +
        Real.sqrt (mu ^ 2 * Q ^ 4 + Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) +
          4 * σ ^ 2)) := rfl

/-- Smaller nonzero branch growth rate `λ̄⁻(Q)` from Proposition `\ref{pr:stability}`. -/
def patternGrowthRateMinus (σ nu a₀ eta mu Q : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (-(mu * Q ^ 2) - 2 * σ -
    Real.sqrt (mu ^ 2 * Q ^ 4 + Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) + 4 * σ ^ 2))

/-- Definitional unfolding of `patternGrowthRateMinus`. -/
theorem patternGrowthRateMinus_def (σ nu a₀ eta mu Q : ℝ) :
    patternGrowthRateMinus σ nu a₀ eta mu Q =
      (1 / 2 : ℝ) * (-(mu * Q ^ 2) - 2 * σ -
        Real.sqrt (mu ^ 2 * Q ^ 4 + Q ^ 2 * (8 * a₀ ^ 2 * eta * nu - 4 * mu * σ) +
          4 * σ ^ 2)) := rfl

end Papers.arxiv_2305_14954
