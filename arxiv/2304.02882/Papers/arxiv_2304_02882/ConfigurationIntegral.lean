/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin B. Bruce, Malabika Pramanik,
   "Two-point patterns determined by curves", arXiv:2304.02882 (2025-08-20),
   https://arxiv.org/abs/2304.02882, DOI: https://doi.org/10.1007/s00208-025-03254-y. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.SpectralMeasure.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Configuration Integrals, Pattern Existence, and Normalized Gaussian Plancherel Identity

This module formalizes the configuration-integral criterion for two-point difference patterns in
`EuclideanSpace ℝ (Fin d)` (Proposition 2.2 / Section 6 of Bruce–Pramanik) together with the
normalized Gaussian Schwartz kernel `gaussianSchwartz` and its exact Plancherel representation
needed for the spectral-gap argument.

## Main declarations

- **Schwartz rescaling & convolution**: `schwartzRescale`,
  `schwartzRescale_def`, `schwartzRescale_apply`,
  `continuous_schwartzRescale`, `norm_schwartzRescale_le`,
  `measureConvFn`, `measureConvFn_def`,
  `measureConvFn_zero_measure`, `measureConvFn_dirac`,
  `continuous_measureConvFn`, `norm_measureConvFn_le`,
  `measureConvFn_comm`.
- **Configuration integral & Proposition 2.2**: `configIntegralAt`,
  `configIntegralAt_def`, `configIntegralAt_zero_right`,
  `configIntegral`, `configIntegral_def`,
  `configIntegral_zero_right`,
  `exists_forall_norm_configIntegralAt_ge_of_pos`,
  `ofReal_le_configIntegral_of_eventually`,
  `exists_mem_support_inter_sub_of_configIntegral_pos`.
- **Normalized Gaussian Schwartz kernel & Plancherel identity**: `gaussianSchwartz`,
  `gaussianSchwartz_def`, `gaussianSchwartz_apply`,
  `gaussianSchwartz_zero`, `norm_gaussianSchwartz_le_one`,
  `gaussianSchwartz_re_nonneg`, `gaussianSchwartz_im_eq_zero`,
  `gaussianHalfRadius`, `gaussianHalfRadius_def`,
  `gaussianHalfRadius_pos`, `gaussianSchwartz_re_ge_half_of_norm_le`,
  `gaussianSchwartz_re_ge_half_of_norm_le_one_third`,
  `norm_gaussianSchwartz_sub_one_le`,
  `integral_expChar_mul_gaussianSchwartz`,
  `schwartzRescale_gaussianSchwartz_eq_integral`,
  `configIntegralAt_gaussianSchwartz_eq_integral`,
  `integrable_configIntegralAt_gaussianSchwartz_diff_bound`,
  `norm_configIntegralAt_gaussianSchwartz_sub_le`,
  `configIntegralAt_gaussianSchwartz_im_eq_zero`,
  `configIntegralAt_gaussianSchwartz_re_nonneg`.
- **Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)`**:
  `configIntegral_pos_twoPoint_witness`,
  `configIntegral_eq_zero_disjoint_witness`,
  `support_inter_sub_eq_empty_disjoint_witness`.

## Source correspondence

All anchors refer to `main.tex`:
- Section 2.2.1, Section 6: `schwartzRescale`,
  `measureConvFn`, `configIntegralAt`, `configIntegral`,
  `exists_mem_support_inter_sub_of_configIntegral_pos`.
- Section 2.2.1 and
  Section 7.4 (`\label{spectral gap lemma proof}`, Plancherel estimate for $\mathbb{I}_2$):
  `gaussianSchwartz`, `gaussianSchwartz_zero`,
  `norm_gaussianSchwartz_le_one`, `gaussianSchwartz_re_nonneg`,
  `gaussianSchwartz_re_ge_half_of_norm_le`,
  `norm_gaussianSchwartz_sub_one_le`,
  `integral_expChar_mul_gaussianSchwartz`,
  `schwartzRescale_gaussianSchwartz_eq_integral`,
  `configIntegralAt_gaussianSchwartz_eq_integral`,
  `norm_configIntegralAt_gaussianSchwartz_sub_le`.

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal Pointwise RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2304_02882

/-! ### Schwartz rescaling -/

section SchwartzRescale

variable {d : ℕ}

/-- The $L^1$-normalized dilation $\psi_\delta(x) = \delta^{-d} \psi(\delta^{-1} x)$ of a
complex-valued Schwartz function `ψ` on `EuclideanSpace ℝ (Fin d)`. -/
def schwartzRescale (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((δ ^ d : ℝ) : ℂ)⁻¹ * ψ (δ⁻¹ • x)

/-- Definitional expansion of `schwartzRescale`. -/
lemma schwartzRescale_def (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    schwartzRescale ψ δ x = ((δ ^ d : ℝ) : ℂ)⁻¹ * ψ (δ⁻¹ • x) := rfl

@[simp, grind =]
lemma schwartzRescale_apply (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    schwartzRescale ψ δ x = ((δ ^ d : ℝ) : ℂ)⁻¹ * ψ (δ⁻¹ • x) := rfl

@[fun_prop]
lemma continuous_schwartzRescale (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (δ : ℝ) :
    Continuous (schwartzRescale ψ δ) := by
  change Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ((δ ^ d : ℝ) : ℂ)⁻¹ * ψ (δ⁻¹ • x)
  exact continuous_const.mul (ψ.continuous.comp (continuous_const_smul δ⁻¹))

@[fun_prop]
lemma measurable_schwartzRescale (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (δ : ℝ) :
    Measurable (schwartzRescale ψ δ) := (continuous_schwartzRescale ψ δ).measurable

/-- Uniform sup-norm bound on `schwartzRescale ψ δ` via the `(0, 0)` Schwartz seminorm. -/
lemma norm_schwartzRescale_le (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖schwartzRescale ψ δ x‖ ≤ (δ ^ d)⁻¹ * SchwartzMap.seminorm ℝ 0 0 ψ := by
  rw [schwartzRescale_apply, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg hδ.le d)]
  exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℝ ψ (δ⁻¹ • x))
    (inv_nonneg.mpr (pow_nonneg hδ.le d))

end SchwartzRescale

/-! ### Measure-function convolution -/

section MeasureConvFn

variable {d : ℕ}

/-- The convolution `(μ * f)(x) = ∫ y, f (x - y) ∂μ` of a Borel measure `μ` with a function
`f : EuclideanSpace ℝ (Fin d) → ℂ`. -/
def measureConvFn (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∫ y, f (x - y) ∂μ

/-- Definitional expansion of `measureConvFn`. -/
lemma measureConvFn_def (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    measureConvFn μ f x = ∫ y, f (x - y) ∂μ := rfl

@[simp, grind =]
lemma measureConvFn_zero_measure (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    measureConvFn (0 : Measure (EuclideanSpace ℝ (Fin d))) f x = 0 := by simp [measureConvFn_def]

@[simp, grind =]
lemma measureConvFn_dirac (a : EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    measureConvFn (Measure.dirac a) f x = f (x - a) := by simp [measureConvFn_def]

/-- Convolution with a bounded continuous function is bounded by `C * μ.real univ`. -/
lemma norm_measureConvFn_le (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℂ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ z, ‖f z‖ ≤ C)
    (x : EuclideanSpace ℝ (Fin d)) : ‖measureConvFn μ f x‖ ≤ C * μ.real univ := by
  rw [measureConvFn_def]
  calc ‖∫ y, f (x - y) ∂μ‖ ≤ ∫ y, ‖f (x - y)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _y, C ∂μ := by
        by_cases hint : Integrable (fun y ↦ ‖f (x - y)‖) μ
        · exact integral_mono hint (integrable_const C) fun y ↦ hf (x - y)
        · rw [integral_undef hint, integral_const, smul_eq_mul]
          exact mul_nonneg ENNReal.toReal_nonneg hC
    _ = C * μ.real univ := by rw [integral_const, smul_eq_mul, mul_comm]

/-- A bounded continuous function composed with subtraction is integrable against any finite
Borel measure. -/
lemma integrable_sub_of_continuous_of_norm_le (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_cont : Continuous f)
    {C : ℝ} (hf_bound : ∀ z, ‖f z‖ ≤ C) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ f (x - y)) μ :=
  (integrable_const C).mono'
    (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (ae_of_all μ fun y ↦ hf_bound (x - y))

/-- Convolution of a finite Borel measure with a bounded continuous function is continuous. -/
lemma continuous_measureConvFn (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ]
    {f : EuclideanSpace ℝ (Fin d) → ℂ} (hf_cont : Continuous f)
    {C : ℝ} (hf_bound : ∀ z, ‖f z‖ ≤ C) : Continuous (measureConvFn μ f) :=
  continuous_of_dominated (bound := fun _ ↦ C)
    (fun _ ↦ (hf_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun x ↦ ae_of_all μ fun y ↦ hf_bound (x - y)) (integrable_const C)
    (ae_of_all μ fun _ ↦ hf_cont.comp (continuous_id.sub continuous_const))

/-- Convolution of a finite Borel measure with a bounded continuous function is integrable
against any other finite Borel measure. -/
lemma integrable_measureConvFn (μ ν : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_cont : Continuous f) {C : ℝ} (hC : 0 ≤ C) (hf_bound : ∀ z, ‖f z‖ ≤ C) :
    Integrable (measureConvFn μ f) ν :=
  (integrable_const (C * μ.real univ)).mono'
    (continuous_measureConvFn μ hf_cont hf_bound).aestronglyMeasurable
    (ae_of_all ν fun x ↦ norm_measureConvFn_le μ hC hf_bound x)

/-- Commutativity of iterated measure-function convolution `π * (μ * f) = μ * (π * f)` for
bounded continuous `f` and finite Borel measures `μ, π`, proved via Fubini's theorem. -/
theorem measureConvFn_comm (μ π : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure μ] [IsFiniteMeasure π] {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf_cont : Continuous f) {C : ℝ} (hf_bound : ∀ z, ‖f z‖ ≤ C)
    (x : EuclideanSpace ℝ (Fin d)) :
    measureConvFn π (measureConvFn μ f) x = measureConvFn μ (measureConvFn π f) x := by
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℂ := fun y z ↦ f (x - y - z)
  have hg_int : Integrable (Function.uncurry g) (π.prod μ) :=
    (integrable_const C).mono'
      (hf_cont.comp ((continuous_const.sub continuous_fst).sub continuous_snd)).aestronglyMeasurable
      (ae_of_all (π.prod μ) fun p ↦ hf_bound (x - p.1 - p.2))
  calc measureConvFn π (measureConvFn μ f) x
      = ∫ y, ∫ z, g y z ∂μ ∂π := rfl
    _ = ∫ z, ∫ y, g y z ∂π ∂μ := integral_integral_swap hg_int
    _ = measureConvFn μ (measureConvFn π f) x :=
        integral_congr_ae (ae_of_all μ fun z ↦ integral_congr_ae (ae_of_all π fun y ↦ by
          change f (x - y - z) = f (x - z - y); rw [sub_right_comm]))

end MeasureConvFn

/-! ### Configuration integral -/

section ConfigIntegral

variable {d : ℕ}

/-- The configuration integral at scale `δ`:
`∫ x, ((μ * ψ_δ) * π)(x) ∂μ = ∫ x, measureConvFn π (measureConvFn μ (schwartzRescale ψ δ)) x ∂μ`. -/
def configIntegralAt (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (μ π : Measure (EuclideanSpace ℝ (Fin d))) (δ : ℝ) : ℂ :=
  ∫ x, measureConvFn π (measureConvFn μ (schwartzRescale ψ δ)) x ∂μ

/-- Definitional expansion of `configIntegralAt`. -/
lemma configIntegralAt_def (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (μ π : Measure (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    configIntegralAt ψ μ π δ =
      ∫ x, measureConvFn π (measureConvFn μ (schwartzRescale ψ δ)) x ∂μ := rfl

@[simp, grind =]
lemma configIntegralAt_zero_right (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    configIntegralAt ψ μ (0 : Measure (EuclideanSpace ℝ (Fin d))) δ = 0 := by
  simp [configIntegralAt_def]

@[simp, grind =]
lemma configIntegralAt_zero_left (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (π : Measure (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    configIntegralAt ψ (0 : Measure (EuclideanSpace ℝ (Fin d))) π δ = 0 := by
  simp [configIntegralAt_def]

/-- The configuration integral $\mathscr{I}[\mu, \pi] = \liminf_{\delta \searrow 0}
\left|\int (\mu * \psi_\delta) * \pi \, \mathrm{d}\mu\right|$ valued in `ℝ≥0∞`. -/
def configIntegral (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (μ π : Measure (EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  Filter.liminf (fun δ ↦ ENNReal.ofReal ‖configIntegralAt ψ μ π δ‖) (𝓝[>] (0 : ℝ))

/-- Definitional expansion of `configIntegral`. -/
lemma configIntegral_def (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (μ π : Measure (EuclideanSpace ℝ (Fin d))) : configIntegral ψ μ π =
      Filter.liminf (fun δ ↦ ENNReal.ofReal ‖configIntegralAt ψ μ π δ‖) (𝓝[>] (0 : ℝ)) := rfl

@[simp, grind =]
lemma configIntegral_zero_right (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    configIntegral ψ μ (0 : Measure (EuclideanSpace ℝ (Fin d))) = 0 := by simp [configIntegral_def]

@[simp, grind =]
lemma configIntegral_zero_left (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (π : Measure (EuclideanSpace ℝ (Fin d))) :
    configIntegral ψ (0 : Measure (EuclideanSpace ℝ (Fin d))) π = 0 := by simp [configIntegral_def]

/-- If `configIntegral ψ μ π > 0`, then there exist `I₀ > 0` and `δ₀ > 0` such that
`I₀ ≤ ‖configIntegralAt ψ μ π δ‖` for all `δ ∈ (0, δ₀]`. -/
theorem exists_forall_norm_configIntegralAt_ge_of_pos {ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    {μ π : Measure (EuclideanSpace ℝ (Fin d))} (hpos : 0 < configIntegral ψ μ π) :
    ∃ I₀ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ δ₀ → I₀ ≤ ‖configIntegralAt ψ μ π δ‖ := by
  obtain ⟨r, hr0, hr_lt⟩ := exists_between hpos
  have hr_top : r ≠ ⊤ := ne_top_of_lt hr_lt
  let I₀ : ℝ := r.toReal
  have hI₀_pos : 0 < I₀ := ENNReal.toReal_pos hr0.ne' hr_top
  have hI₀_lt : ENNReal.ofReal I₀ < configIntegral ψ μ π := by rwa [ENNReal.ofReal_toReal hr_top]
  rw [configIntegral_def] at hI₀_lt
  obtain ⟨ε, hε, hε_ball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (Filter.eventually_lt_of_lt_liminf hI₀_lt))
  refine ⟨I₀, hI₀_pos, ε / 2, half_pos hε, fun δ hδ_pos hδ_le ↦ ?_⟩
  have hdist : dist δ (0 : ℝ) < ε := by rw [Real.dist_eq, sub_zero, abs_of_pos hδ_pos]; linarith
  have hlt := hε_ball hdist hδ_pos
  exact le_of_lt ((ENNReal.ofReal_lt_ofReal_iff
    (ENNReal.ofReal_pos.mp ((ENNReal.ofReal_pos.mpr hI₀_pos).trans hlt))).mp hlt)

/-- Lower bound on `configIntegral` from an eventual lower bound on `‖configIntegralAt ψ μ π δ‖`
as `δ → 0⁺`. -/
theorem ofReal_le_configIntegral_of_eventually {ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)}
    {μ π : Measure (EuclideanSpace ℝ (Fin d))} {c : ℝ} {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (hge : ∀ δ, 0 < δ → δ ≤ δ₀ → c ≤ ‖configIntegralAt ψ μ π δ‖) :
    ENNReal.ofReal c ≤ configIntegral ψ μ π := by
  rw [configIntegral_def]
  refine Filter.le_liminf_of_le (by isBoundedDefault) (eventually_nhdsWithin_iff.mpr
    (Metric.eventually_nhds_iff.mpr ⟨δ₀, hδ₀, fun δ hdist hpos ↦ ?_⟩))
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hdist
  exact ENNReal.ofReal_le_ofReal (hge δ hpos hdist.le)

end ConfigIntegral

/-! ### Proposition 2.2: Pattern existence from a positive configuration integral -/

section PatternExistence

variable {d : ℕ}

private lemma exists_mem_support_norm_ge_of_norm_integral_ge
    {μ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ]
    {g : EuclideanSpace ℝ (Fin d) → ℂ} (hg : Integrable g μ)
    {I₀ : ℝ} (hint : I₀ ≤ ‖∫ x, g x ∂μ‖) :
    ∃ x ∈ μ.support, I₀ ≤ ‖g x‖ := by
  by_contra hno
  push Not at hno
  have hsupp_ae : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae (μ := μ)
  have hnn_ae : 0 ≤ᵐ[μ] fun x ↦ I₀ - ‖g x‖ :=
    hsupp_ae.mono fun x hx ↦ sub_nonneg.mpr (hno x hx).le
  have hint_sub : Integrable (fun x ↦ I₀ - ‖g x‖) μ := (integrable_const I₀).sub hg.norm
  have hpos_sub : 0 < ∫ x, (I₀ - ‖g x‖) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae hnn_ae hint_sub]
    have hsub : μ.support ⊆ Function.support (fun x ↦ I₀ - ‖g x‖) :=
      fun x hx ↦ Function.mem_support.mpr (sub_ne_zero.mpr (hno x hx).ne')
    have h1 : μ μ.support + μ μ.supportᶜ = μ univ :=
      measure_add_measure_compl Measure.isClosed_support.measurableSet
    rw [Measure.measure_compl_support, add_zero, measure_univ] at h1
    exact lt_of_lt_of_le zero_lt_one (h1 ▸ measure_mono hsub)
  rw [integral_sub (integrable_const I₀) hg.norm, integral_const, probReal_univ,
    one_smul] at hpos_sub
  linarith [hint.trans (norm_integral_le_integral_norm g)]

private lemma norm_measureConvFn_schwartzRescale_le_of_sqrt_lt_infDist
    (ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (π : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure π]
    {δ : ℝ} (hδ : 0 < δ) {z : EuclideanSpace ℝ (Fin d)}
    (hdist : Real.sqrt δ < Metric.infDist z π.support) :
    ‖measureConvFn π (schwartzRescale ψ δ) z‖ ≤
      SchwartzMap.seminorm ℝ (2 * d + 3) 0 ψ * π.real univ * δ ^ (3 / 2 : ℝ) := by
  set N : ℕ := 2 * d + 3
  set C : ℝ := SchwartzMap.seminorm ℝ N 0 ψ
  have hbound : ∀ w ∈ π.support,
      ‖schwartzRescale ψ δ (z - w)‖ ≤ C * δ ^ (3 / 2 : ℝ) := fun w hw ↦ by
    have hdw_gt : Real.sqrt δ < ‖z - w‖ := by
      rw [← dist_eq_norm]; exact hdist.trans_le (Metric.infDist_le_dist_of_mem hw)
    have hscale_gt : δ ^ (-(1 / 2 : ℝ)) < ‖δ⁻¹ • (z - w)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ)]
      calc δ ^ (-(1 / 2 : ℝ))
          = δ⁻¹ * Real.sqrt δ := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg_one, ← Real.rpow_add hδ]; congr 1; norm_num
        _ < δ⁻¹ * ‖z - w‖ := mul_lt_mul_of_pos_left hdw_gt (inv_pos.mpr hδ)
    have hdecay := SchwartzMap.norm_pow_mul_le_seminorm ℝ ψ N (δ⁻¹ • (z - w))
    have hpow_le := pow_le_pow_left₀ (Real.rpow_pos_of_pos hδ _).le hscale_gt.le N
    have hψ_le : ‖ψ (δ⁻¹ • (z - w))‖ ≤ C * δ ^ ((N : ℝ) / 2) := by
      have h1 : (δ ^ (-(1 / 2 : ℝ))) ^ N * ‖ψ (δ⁻¹ • (z - w))‖ ≤ C :=
        (mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)).trans hdecay
      have hpow_eq : (δ ^ (-(1 / 2 : ℝ))) ^ N = (δ ^ ((N : ℝ) / 2))⁻¹ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hδ.le, ← Real.rpow_neg hδ.le]; congr 1; ring
      rw [hpow_eq] at h1
      have hpos_pow : 0 < δ ^ ((N : ℝ) / 2) := Real.rpow_pos_of_pos hδ _
      calc ‖ψ (δ⁻¹ • (z - w))‖
          = ((δ ^ ((N : ℝ) / 2))⁻¹ * ‖ψ (δ⁻¹ • (z - w))‖) * δ ^ ((N : ℝ) / 2) := by
            field_simp [hpos_pow.ne']
        _ ≤ C * δ ^ ((N : ℝ) / 2) := mul_le_mul_of_nonneg_right h1 hpos_pow.le
    rw [schwartzRescale_apply, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hδ.le d)]
    have hexp : (δ ^ d)⁻¹ * δ ^ ((N : ℝ) / 2) = δ ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast δ d, ← Real.rpow_neg hδ.le, ← Real.rpow_add hδ]
      congr 1; push_cast [N]; ring
    calc (δ ^ d)⁻¹ * ‖ψ (δ⁻¹ • (z - w))‖
        ≤ (δ ^ d)⁻¹ * (C * δ ^ ((N : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left hψ_le (inv_nonneg.mpr (pow_nonneg hδ.le d))
      _ = C * ((δ ^ d)⁻¹ * δ ^ ((N : ℝ) / 2)) := by ring
      _ = C * δ ^ (3 / 2 : ℝ) := by rw [hexp]
  have hint : Integrable (fun w ↦ ‖schwartzRescale ψ δ (z - w)‖) π :=
    (integrable_sub_of_continuous_of_norm_le π (continuous_schwartzRescale ψ δ)
      (norm_schwartzRescale_le ψ hδ) z).norm
  have hsupp_ae : ∀ᵐ w ∂π, w ∈ π.support := Measure.support_mem_ae (μ := π)
  rw [measureConvFn_def]
  calc ‖∫ w, schwartzRescale ψ δ (z - w) ∂π‖
      ≤ ∫ w, ‖schwartzRescale ψ δ (z - w)‖ ∂π := norm_integral_le_integral_norm _
    _ ≤ ∫ _w, C * δ ^ (3 / 2 : ℝ) ∂π :=
        integral_mono_ae hint (integrable_const _) (hsupp_ae.mono fun w hw ↦ hbound w hw)
    _ = C * π.real univ * δ ^ (3 / 2 : ℝ) := by rw [integral_const, smul_eq_mul]; ring

/-- **Pattern-detection criterion**: let `ψ` be a Schwartz function on `EuclideanSpace ℝ (Fin d)`,
`μ` a compactly supported Borel probability measure, and `π` a finite Borel measure. If
`0 < configIntegral ψ μ π`, then `(π.support ∩ (μ.support - μ.support)).Nonempty`. -/
theorem exists_mem_support_inter_sub_of_configIntegral_pos
    {ψ : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)} {μ π : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] [IsFiniteMeasure π]
    (hμ_cpt : IsCompact μ.support) (hpos : 0 < configIntegral ψ μ π) :
    (π.support ∩ (μ.support - μ.support)).Nonempty := by
  have hπ_supp_ne : π.support.Nonempty := Measure.nonempty_support fun h0 ↦ by
    rw [h0, configIntegral_zero_right] at hpos; exact lt_irrefl 0 hpos
  obtain ⟨I₀, hI₀_pos, δ₀, hδ₀_pos, hI₀_ge⟩ :=
    exists_forall_norm_configIntegralAt_ge_of_pos hpos
  set M : ℝ := SchwartzMap.seminorm ℝ (2 * d + 3) 0 ψ * π.real univ
  have hM_nn : 0 ≤ M := mul_nonneg (apply_nonneg _ _) ENNReal.toReal_nonneg
  have hstep : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → M * δ ^ (3 / 2 : ℝ) < I₀ →
      ∃ x ∈ μ.support, ∃ y ∈ μ.support, Metric.infDist (x - y) π.support ≤ Real.sqrt δ := by
    intro δ hδ_pos hδ_le hM_lt
    have hf_cont := continuous_schwartzRescale ψ δ
    set B : ℝ := (δ ^ d)⁻¹ * SchwartzMap.seminorm ℝ 0 0 ψ
    have hB_nn : 0 ≤ B := mul_nonneg (inv_nonneg.mpr (pow_nonneg hδ_pos.le d)) (apply_nonneg _ _)
    have hf_bound := norm_schwartzRescale_le ψ hδ_pos
    have hg_int : Integrable (measureConvFn π (measureConvFn μ (schwartzRescale ψ δ))) μ :=
      integrable_measureConvFn π μ (continuous_measureConvFn μ hf_cont hf_bound)
        (mul_nonneg hB_nn ENNReal.toReal_nonneg) (norm_measureConvFn_le μ hB_nn hf_bound)
    obtain ⟨x, hx_supp, hx_ge⟩ :=
      exists_mem_support_norm_ge_of_norm_integral_ge hg_int (hI₀_ge δ hδ_pos hδ_le)
    rw [measureConvFn_comm μ π hf_cont hf_bound x] at hx_ge
    refine ⟨x, hx_supp, ?_⟩
    by_contra hno_y
    push Not at hno_y
    have hint_y : Integrable (fun y ↦ measureConvFn π (schwartzRescale ψ δ) (x - y)) μ :=
      integrable_sub_of_continuous_of_norm_le μ (continuous_measureConvFn π hf_cont hf_bound)
        (norm_measureConvFn_le π hB_nn hf_bound) x
    have hsupp_μ : ∀ᵐ y ∂μ, y ∈ μ.support := Measure.support_mem_ae (μ := μ)
    have hle_M : ‖measureConvFn μ (measureConvFn π (schwartzRescale ψ δ)) x‖ ≤
        M * δ ^ (3 / 2 : ℝ) := by
      rw [measureConvFn_def]
      calc ‖∫ y, measureConvFn π (schwartzRescale ψ δ) (x - y) ∂μ‖
          ≤ ∫ y, ‖measureConvFn π (schwartzRescale ψ δ) (x - y)‖ ∂μ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _y, M * δ ^ (3 / 2 : ℝ) ∂μ :=
            integral_mono_ae hint_y.norm (integrable_const _) (hsupp_μ.mono fun y hy ↦
              norm_measureConvFn_schwartzRescale_le_of_sqrt_lt_infDist ψ π hδ_pos (hno_y y hy))
        _ = M * δ ^ (3 / 2 : ℝ) := by simp
    linarith
  have hsmall : ∃ δ₁ > (0 : ℝ), δ₁ ≤ δ₀ ∧ ∀ δ, 0 < δ → δ ≤ δ₁ → M * δ ^ (3 / 2 : ℝ) < I₀ := by
    by_cases hM0 : M = 0
    · exact ⟨δ₀, hδ₀_pos, le_rfl, fun δ _ _ ↦ by simpa [hM0] using hI₀_pos⟩
    · have hM_pos : 0 < M := lt_of_le_of_ne hM_nn (Ne.symm hM0)
      let δ₁ : ℝ := min δ₀ (min 1 (I₀ / (2 * M)))
      refine ⟨δ₁, lt_min hδ₀_pos (lt_min one_pos (by positivity)), min_le_left _ _,
        fun δ hδ_pos hδ_le ↦ ?_⟩
      have hδ_le_one : δ ≤ 1 := hδ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hδ_le_ratio : δ ≤ I₀ / (2 * M) :=
        hδ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hpow_le : δ ^ (3 / 2 : ℝ) ≤ δ :=
        (Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ_le_one (by norm_num)).trans_eq (Real.rpow_one δ)
      calc M * δ ^ (3 / 2 : ℝ) ≤ M * δ := mul_le_mul_of_nonneg_left hpow_le hM_pos.le
        _ ≤ M * (I₀ / (2 * M)) := mul_le_mul_of_nonneg_left hδ_le_ratio hM_pos.le
        _ = I₀ / 2 := by field_simp [hM_pos.ne']
        _ < I₀ := half_lt_self hI₀_pos
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le, hδ₁_small⟩ := hsmall
  let δseq : ℕ → ℝ := fun n ↦ δ₁ / ((n : ℝ) + 1)
  have hδseq_pos : ∀ n, 0 < δseq n := fun n ↦ by positivity
  have hδseq_le : ∀ n, δseq n ≤ δ₁ := fun n ↦
    div_le_self hδ₁_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hpts : ∀ n : ℕ, ∃ p ∈ μ.support ×ˢ μ.support,
      Metric.infDist (p.1 - p.2) π.support ≤ Real.sqrt (δseq n) := fun n ↦ by
    obtain ⟨x, hx, y, hy, hdist⟩ := hstep (δseq n) (hδseq_pos n)
      ((hδseq_le n).trans hδ₁_le) (hδ₁_small (δseq n) (hδseq_pos n) (hδseq_le n))
    exact ⟨(x, y), ⟨hx, hy⟩, hdist⟩
  choose p hp_mem hp_dist using hpts
  obtain ⟨q, hq_mem, φ, hφ_mono, hφ_tendsto⟩ := (hμ_cpt.prod hμ_cpt).tendsto_subseq hp_mem
  have hinfDist_tendsto :
      Tendsto (fun n ↦ Metric.infDist ((p (φ n)).1 - (p (φ n)).2) π.support) atTop
        (𝓝 (Metric.infDist (q.1 - q.2) π.support)) :=
    (Metric.continuous_infDist_pt π.support).continuousAt.tendsto.comp
      (((continuous_fst.sub continuous_snd).tendsto q).comp hφ_tendsto)
  have hδseq_tendsto : Tendsto (fun n ↦ Real.sqrt (δseq (φ n))) atTop (𝓝 0) := by
    have hzero : Tendsto (fun n : ℕ ↦ δseq (φ n)) atTop (𝓝 0) := by
      have hdiv := (tendsto_const_div_atTop_nhds_zero_nat δ₁).comp
        ((tendsto_add_atTop_nat 1).comp hφ_mono.tendsto_atTop)
      exact hdiv.congr fun n ↦ by simp [δseq]
    rw [← Real.sqrt_zero]
    exact (Real.continuous_sqrt.tendsto 0).comp hzero
  have hinfDist_eq_zero : Metric.infDist (q.1 - q.2) π.support = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto hinfDist_tendsto hδseq_tendsto
      (Eventually.of_forall fun n ↦ hp_dist (φ n))) Metric.infDist_nonneg
  have hmem_pi : q.1 - q.2 ∈ π.support := by
    rw [← Measure.isClosed_support.closure_eq]
    exact (Metric.mem_closure_iff_infDist_zero hπ_supp_ne).mpr hinfDist_eq_zero
  exact ⟨q.1 - q.2, hmem_pi, Set.sub_mem_sub hq_mem.1 hq_mem.2⟩

end PatternExistence

/-! ### Normalized Gaussian Schwartz kernel and Plancherel identity -/

section GaussianSchwartz

variable {d : ℕ}

/-- The normalized Gaussian Schwartz function $\psi(x) = e^{-\pi \|x\|^2}$ on
`EuclideanSpace ℝ (Fin d)`. -/
def gaussianSchwartz (d : ℕ) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin d)) (b := (Real.pi : ℂ))
    (by simp [Real.pi_pos])

/-- Definitional expansion of `gaussianSchwartz`. -/
lemma gaussianSchwartz_def (d : ℕ) :
    gaussianSchwartz d =
      SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin d)) (b := (Real.pi : ℂ))
        (by simp [Real.pi_pos]) := rfl

@[simp, grind =]
lemma gaussianSchwartz_apply (x : EuclideanSpace ℝ (Fin d)) :
    gaussianSchwartz d x = (Real.exp (-Real.pi * ‖x‖ ^ 2) : ℂ) := by
  rw [gaussianSchwartz_def, SchwartzMap.gaussian_apply, Complex.ofReal_exp]
  congr 1; push_cast; ring

@[grind =]
lemma gaussianSchwartz_zero : gaussianSchwartz d 0 = 1 := by simp [gaussianSchwartz_apply]

@[grind =]
lemma gaussianSchwartz_im_eq_zero (x : EuclideanSpace ℝ (Fin d)) :
    (gaussianSchwartz d x).im = 0 := by rw [gaussianSchwartz_apply, Complex.ofReal_im]

private lemma gaussianSchwartz_re_eq (x : EuclideanSpace ℝ (Fin d)) :
    (gaussianSchwartz d x).re = Real.exp (-Real.pi * ‖x‖ ^ 2) := by
  rw [gaussianSchwartz_apply, Complex.ofReal_re]

lemma gaussianSchwartz_re_pos (x : EuclideanSpace ℝ (Fin d)) :
    0 < (gaussianSchwartz d x).re := by rw [gaussianSchwartz_re_eq]; exact Real.exp_pos _

lemma gaussianSchwartz_re_nonneg (x : EuclideanSpace ℝ (Fin d)) :
    0 ≤ (gaussianSchwartz d x).re := (gaussianSchwartz_re_pos x).le

private lemma norm_gaussianSchwartz_eq (x : EuclideanSpace ℝ (Fin d)) :
    ‖gaussianSchwartz d x‖ = Real.exp (-Real.pi * ‖x‖ ^ 2) := by
  rw [gaussianSchwartz_apply, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]

lemma norm_gaussianSchwartz_le_one (x : EuclideanSpace ℝ (Fin d)) :
    ‖gaussianSchwartz d x‖ ≤ 1 := by
  rw [norm_gaussianSchwartz_eq, Real.exp_le_one_iff]; nlinarith [Real.pi_pos, sq_nonneg ‖x‖]

/-- The explicit threshold radius `√(log 2 / π)` on which the normalized Gaussian is at least
`1 / 2`. -/
def gaussianHalfRadius : ℝ := Real.sqrt (Real.log 2 / Real.pi)

/-- Definitional expansion of `gaussianHalfRadius`. -/
lemma gaussianHalfRadius_def : gaussianHalfRadius = Real.sqrt (Real.log 2 / Real.pi) := rfl

lemma gaussianHalfRadius_pos : 0 < gaussianHalfRadius :=
  Real.sqrt_pos.mpr (div_pos (Real.log_pos one_lt_two) Real.pi_pos)

/-- For `‖x‖ ≤ gaussianHalfRadius`, `(gaussianSchwartz d x).re ≥ 1 / 2`. -/
lemma gaussianSchwartz_re_ge_half_of_norm_le {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ gaussianHalfRadius) : (1 / 2 : ℝ) ≤ (gaussianSchwartz d x).re := by
  rw [gaussianSchwartz_re_eq]
  have hsq : ‖x‖ ^ 2 ≤ Real.log 2 / Real.pi :=
    (pow_le_pow_left₀ (norm_nonneg x) hx 2).trans_eq (by
      rw [gaussianHalfRadius_def,
        Real.sq_sqrt (div_nonneg (Real.log_nonneg one_le_two) Real.pi_pos.le)])
  have hmul : Real.pi * ‖x‖ ^ 2 ≤ Real.log 2 :=
    (mul_le_mul_of_nonneg_left hsq Real.pi_pos.le).trans_eq (mul_div_cancel₀ _ Real.pi_pos.ne')
  calc (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log two_pos, one_div]
    _ ≤ Real.exp (-Real.pi * ‖x‖ ^ 2) := Real.exp_le_exp.mpr (by linarith)

/-- Concrete rational radius bound: for `‖x‖ ≤ 1 / 3`, `(gaussianSchwartz d x).re ≥ 1 / 2`. -/
lemma gaussianSchwartz_re_ge_half_of_norm_le_one_third {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ ≤ 1 / 3) : (1 / 2 : ℝ) ≤ (gaussianSchwartz d x).re := by
  refine gaussianSchwartz_re_ge_half_of_norm_le (hx.trans ?_)
  rw [gaussianHalfRadius_def]
  have hsq : ((1 / 3 : ℝ) ^ 2) ≤ Real.log 2 / Real.pi :=
    (le_div_iff₀ Real.pi_pos).mpr (by nlinarith [Real.log_two_gt_d9, Real.pi_lt_d2, Real.pi_pos])
  exact (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)).symm.trans_le (Real.sqrt_le_sqrt hsq)

/-- Quadratic deviation bound near the origin: `‖gaussianSchwartz d ξ - 1‖ ≤ π * ‖ξ‖ ^ 2`. -/
lemma norm_gaussianSchwartz_sub_one_le (ξ : EuclideanSpace ℝ (Fin d)) :
    ‖gaussianSchwartz d ξ - 1‖ ≤ Real.pi * ‖ξ‖ ^ 2 := by
  have hsub : gaussianSchwartz d ξ - 1 = ((Real.exp (-Real.pi * ‖ξ‖ ^ 2) - 1 : ℝ) : ℂ) := by
    rw [gaussianSchwartz_apply, Complex.ofReal_sub, Complex.ofReal_one]
  have hle1 : Real.exp (-Real.pi * ‖ξ‖ ^ 2) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg ‖ξ‖])
  rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hle1), neg_sub]
  linarith [Real.add_one_le_exp (-Real.pi * ‖ξ‖ ^ 2)]

/-- Self-duality of the normalized Gaussian under the `2π`-Fourier transform:
`∫ x, expChar ξ x * gaussianSchwartz d x = gaussianSchwartz d ξ`. -/
theorem integral_expChar_mul_gaussianSchwartz (ξ : EuclideanSpace ℝ (Fin d)) :
    ∫ x : EuclideanSpace ℝ (Fin d), expChar ξ x * gaussianSchwartz d x =
      gaussianSchwartz d ξ := by
  have hb : 0 < (Real.pi : ℂ).re := by simp [Real.pi_pos]
  have hfg := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin d)) hb (-(2 * Real.pi * Complex.I)) ξ
  have hlhs : (∫ x : EuclideanSpace ℝ (Fin d), expChar ξ x * gaussianSchwartz d x) =
      ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 +
        (-(2 * Real.pi * Complex.I)) * (⟪ξ, x⟫_ℝ : ℂ)) :=
    integral_congr_ae (ae_of_all (volume : Measure (EuclideanSpace ℝ (Fin d))) fun x ↦ by
      dsimp only; rw [expChar_def, gaussianSchwartz_apply, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring)
  rw [hlhs, hfg, div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero), Complex.one_cpow,
    one_mul, gaussianSchwartz_apply, Complex.ofReal_exp]
  congr 1
  have hI : (-(2 * (Real.pi : ℂ) * Complex.I)) ^ 2 = -4 * (Real.pi : ℂ) ^ 2 := by
    ring_nf; rw [Complex.I_sq]; ring
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [hI]; field_simp [hpi_ne]; push_cast; ring

/-- Scaled Fourier inversion formula for the normalized Gaussian:
for `0 < δ`, `schwartzRescale (gaussianSchwartz d) δ x =
  ∫ ξ, star (expChar ξ x) * gaussianSchwartz d (δ • ξ)`. -/
theorem schwartzRescale_gaussianSchwartz_eq_integral {δ : ℝ} (hδ : 0 < δ)
    (x : EuclideanSpace ℝ (Fin d)) :
    schwartzRescale (gaussianSchwartz d) δ x =
      ∫ ξ : EuclideanSpace ℝ (Fin d), star (expChar ξ x) * gaussianSchwartz d (δ • ξ) := by
  have hb : 0 < ((Real.pi * δ ^ 2 : ℝ) : ℂ).re := by
    simp only [Complex.ofReal_re]; exact mul_pos Real.pi_pos (sq_pos_of_pos hδ)
  have hfg := GaussianFourier.integral_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin d)) hb (2 * Real.pi * Complex.I) x
  have hrhs : (∫ ξ : EuclideanSpace ℝ (Fin d),
        star (expChar ξ x) * gaussianSchwartz d (δ • ξ)) =
      ∫ ξ : EuclideanSpace ℝ (Fin d), Complex.exp (-((Real.pi * δ ^ 2 : ℝ) : ℂ) * (‖ξ‖ : ℂ) ^ 2 +
        (2 * Real.pi * Complex.I) * (⟪x, ξ⟫_ℝ : ℂ)) :=
    integral_congr_ae (ae_of_all (volume : Measure (EuclideanSpace ℝ (Fin d))) fun ξ ↦ by
      dsimp only
      rw [star_expChar, expChar_def, inner_neg_left, real_inner_comm, gaussianSchwartz_apply,
        norm_smul, Real.norm_eq_abs, abs_of_pos hδ, Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; push_cast; ring)
  rw [hrhs, hfg, finrank_euclideanSpace_fin, schwartzRescale_apply, gaussianSchwartz_apply,
    norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hδ), Complex.ofReal_exp]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hδ_ne : (δ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hδ.ne'
  have hpref : ((Real.pi : ℂ) / ((Real.pi * δ ^ 2 : ℝ) : ℂ)) ^ ((d : ℂ) / 2) =
      ((δ ^ d : ℝ) : ℂ)⁻¹ := by
    have hdiv : (Real.pi : ℂ) / ((Real.pi * δ ^ 2 : ℝ) : ℂ) = (((δ ^ 2)⁻¹ : ℝ) : ℂ) := by
      push_cast; field_simp [hpi_ne]
    rw [hdiv, show (d : ℂ) / 2 = (((d : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_cpow (inv_nonneg.mpr (sq_nonneg δ)), ← Complex.ofReal_inv]
    congr 1
    rw [Real.inv_rpow (sq_nonneg δ), ← Real.rpow_natCast δ 2, ← Real.rpow_mul hδ.le,
      Nat.cast_ofNat, show (2 : ℝ) * ((d : ℝ) / 2) = (d : ℝ) by ring, Real.rpow_natCast]
  have hexp : Complex.exp ((2 * Real.pi * Complex.I) ^ 2 * (‖x‖ : ℂ) ^ 2 /
        (4 * ((Real.pi * δ ^ 2 : ℝ) : ℂ))) =
      Complex.exp ((-Real.pi * (δ⁻¹ * ‖x‖) ^ 2 : ℝ) : ℂ) := by
    congr 1
    have hI : (2 * (Real.pi : ℂ) * Complex.I) ^ 2 = -4 * (Real.pi : ℂ) ^ 2 := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hI]; push_cast; field_simp [hpi_ne, hδ_ne]
  rw [hpref, hexp]

lemma integrable_gaussianSchwartz_smul {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ gaussianSchwartz d (δ • ξ)) volume := by
  have hb : 0 < ((Real.pi * δ ^ 2 : ℝ) : ℂ).re := by
    simp only [Complex.ofReal_re]; exact mul_pos Real.pi_pos (sq_pos_of_pos hδ)
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (V := EuclideanSpace ℝ (Fin d)) hb 0 0
  refine hc.congr (ae_of_all _ fun ξ ↦ ?_)
  dsimp only
  rw [gaussianSchwartz_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hδ, Complex.ofReal_exp]
  congr 1; push_cast; ring

/-- **Gaussian Plancherel identity for the configuration integral**:
for `0 < δ` and finite Borel measures `μ, π` on `EuclideanSpace ℝ (Fin d)`,
`configIntegralAt (gaussianSchwartz d) μ π δ =
  ∫ ξ, ‖fourierMeasure μ ξ‖^2 * gaussianSchwartz d (δ • ξ) * fourierMeasure π ξ`. -/
theorem configIntegralAt_gaussianSchwartz_eq_integral
    (μ π : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure π]
    {δ : ℝ} (hδ : 0 < δ) :
    configIntegralAt (gaussianSchwartz d) μ π δ =
      ∫ ξ : EuclideanSpace ℝ (Fin d),
        ((‖fourierMeasure μ ξ‖ ^ 2 : ℝ) : ℂ) * gaussianSchwartz d (δ • ξ) *
          fourierMeasure π ξ := by
  let E := EuclideanSpace ℝ (Fin d)
  let g : E → ℂ := fun ξ ↦ gaussianSchwartz d (δ • ξ)
  have hg_norm_int : Integrable (fun ξ ↦ ‖g ξ‖) volume := (integrable_gaussianSchwartz_smul hδ).norm
  let ν : Measure (E × (E × E)) := μ.prod (π.prod μ)
  let K : (E × (E × E)) → E → ℂ := fun p ξ ↦ star (expChar ξ (p.1 - p.2.1 - p.2.2)) * g ξ
  have hK_cont : Continuous (Function.uncurry K) := by
    change Continuous fun q : (E × (E × E)) × E ↦
      star (expChar q.2 (q.1.1 - q.1.2.1 - q.1.2.2)) * gaussianSchwartz d (δ • q.2)
    have hchar : Continuous fun q : (E × (E × E)) × E ↦
        expChar q.2 (q.1.1 - q.1.2.1 - q.1.2.2) := by
      have heq : (fun q : (E × (E × E)) × E ↦ expChar q.2 (q.1.1 - q.1.2.1 - q.1.2.2)) =
          fun q ↦ Complex.exp (-(2 * Real.pi * Complex.I) *
            (⟪q.2, q.1.1 - q.1.2.1 - q.1.2.2⟫_ℝ : ℂ)) :=
        funext fun q ↦ expChar_def q.2 (q.1.1 - q.1.2.1 - q.1.2.2)
      rw [heq]; fun_prop
    exact (continuous_star.comp hchar).mul
      ((gaussianSchwartz d).continuous.comp ((continuous_const_smul δ).comp continuous_snd))
  have hK_int : Integrable (Function.uncurry K) (ν.prod volume) := by
    refine ((integrable_const (1 : ℝ)).mul_prod hg_norm_int).mono'
      hK_cont.aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    change ‖star (expChar q.2 (q.1.1 - q.1.2.1 - q.1.2.2)) * g q.2‖ ≤ 1 * ‖g q.2‖
    rw [norm_mul, norm_star, norm_expChar]
  have hsch_int : Integrable
      (fun p : E × (E × E) ↦ schwartzRescale (gaussianSchwartz d) δ (p.1 - p.2.1 - p.2.2)) ν :=
    (integrable_const ((δ ^ d)⁻¹ * SchwartzMap.seminorm ℝ 0 0 (gaussianSchwartz d))).mono'
      ((continuous_schwartzRescale (gaussianSchwartz d) δ).comp
        ((continuous_fst.sub (continuous_fst.comp continuous_snd)).sub
          (continuous_snd.comp continuous_snd))).aestronglyMeasurable
      (ae_of_all ν fun _ ↦ norm_schwartzRescale_le _ hδ _)
  have hsch_inner : ∀ x : E, Integrable
      (fun r : E × E ↦ schwartzRescale (gaussianSchwartz d) δ (x - r.1 - r.2)) (π.prod μ) :=
    fun x ↦ (integrable_const ((δ ^ d)⁻¹ * SchwartzMap.seminorm ℝ 0 0 (gaussianSchwartz d))).mono'
      ((continuous_schwartzRescale (gaussianSchwartz d) δ).comp
        ((continuous_const.sub continuous_fst).sub continuous_snd)).aestronglyMeasurable
      (ae_of_all (π.prod μ) fun _ ↦ norm_schwartzRescale_le _ hδ _)
  have htriple : configIntegralAt (gaussianSchwartz d) μ π δ =
      ∫ p, schwartzRescale (gaussianSchwartz d) δ (p.1 - p.2.1 - p.2.2) ∂ν := by
    rw [integral_prod _ hsch_int, configIntegralAt_def]
    refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
    dsimp only; rw [integral_prod _ (hsch_inner x)]; rfl
  have hexp_split : ∀ ξ x y z : E,
      star (expChar ξ (x - y - z)) = star (expChar ξ x) * (expChar ξ y * expChar ξ z) :=
    fun ξ x y z ↦ by
      rw [show x - y - z = x + (-y + -z) by abel, expChar_add_right, expChar_add_right,
        star_mul, star_mul, expChar_neg_right, expChar_neg_right, star_star, star_star]; ring
  have hfactor : ∀ ξ : E,
      (∫ p, K p ξ ∂ν) = ((‖fourierMeasure μ ξ‖ ^ 2 : ℝ) : ℂ) * g ξ * fourierMeasure π ξ :=
    fun ξ ↦ by
      have hint_p : Integrable (fun p : E × (E × E) ↦ star (expChar ξ (p.1 - p.2.1 - p.2.2))) ν :=
        (integrable_const (1 : ℝ)).mono'
          (continuous_star.comp ((continuous_expChar ξ).comp
            ((continuous_fst.sub (continuous_fst.comp continuous_snd)).sub
              (continuous_snd.comp continuous_snd)))).aestronglyMeasurable
          (ae_of_all ν fun _ ↦ by rw [norm_star, norm_expChar])
      have hint_yz : Integrable (fun r : E × E ↦ expChar ξ r.1 * expChar ξ r.2) (π.prod μ) :=
        (integrable_expChar ξ).mul_prod (integrable_expChar ξ)
      have hcongr : (fun p : E × (E × E) ↦ star (expChar ξ (p.1 - p.2.1 - p.2.2))) =
          fun p ↦ star (expChar ξ p.1) * (expChar ξ p.2.1 * expChar ξ p.2.2) :=
        funext fun p ↦ hexp_split ξ p.1 p.2.1 p.2.2
      have hsplit_int : (∫ p, star (expChar ξ (p.1 - p.2.1 - p.2.2)) ∂ν) =
          star (fourierMeasure μ ξ) * (fourierMeasure π ξ * fourierMeasure μ ξ) := by
        rw [hcongr, integral_prod _ (by rwa [← hcongr])]
        simp_rw [integral_const_mul]
        rw [integral_mul_const, integral_prod _ hint_yz]
        simp_rw [integral_const_mul]
        rw [integral_mul_const]
        have hstar : (∫ x, star (expChar ξ x) ∂μ) = star (fourierMeasure μ ξ) := by
          rw [fourierMeasure_def, Complex.star_def, ← integral_conj]
        rw [hstar, fourierMeasure_def, fourierMeasure_def]
      have hnorm_sq : star (fourierMeasure μ ξ) * fourierMeasure μ ξ =
          ((‖fourierMeasure μ ξ‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc ∫ p, K p ξ ∂ν
          = (∫ p, star (expChar ξ (p.1 - p.2.1 - p.2.2)) ∂ν) * g ξ := integral_mul_const _ _
        _ = (star (fourierMeasure μ ξ) * (fourierMeasure π ξ * fourierMeasure μ ξ)) * g ξ := by
            rw [hsplit_int]
        _ = (star (fourierMeasure μ ξ) * fourierMeasure μ ξ) * g ξ * fourierMeasure π ξ := by ring
        _ = ((‖fourierMeasure μ ξ‖ ^ 2 : ℝ) : ℂ) * g ξ * fourierMeasure π ξ := by rw [hnorm_sq]
  calc configIntegralAt (gaussianSchwartz d) μ π δ
      = ∫ p, schwartzRescale (gaussianSchwartz d) δ (p.1 - p.2.1 - p.2.2) ∂ν := htriple
    _ = ∫ p, ∫ ξ, K p ξ ∂(volume : Measure E) ∂ν :=
        integral_congr_ae (ae_of_all ν fun p ↦
          schwartzRescale_gaussianSchwartz_eq_integral hδ (p.1 - p.2.1 - p.2.2))
    _ = ∫ ξ, ∫ p, K p ξ ∂ν ∂(volume : Measure E) := integral_integral_swap hK_int
    _ = ∫ ξ, ((‖fourierMeasure μ ξ‖ ^ 2 : ℝ) : ℂ) * gaussianSchwartz d (δ • ξ) *
          fourierMeasure π ξ :=
        integral_congr_ae (ae_of_all (volume : Measure E) fun ξ ↦ hfactor ξ)

/-- Integrability of the Plancherel integrand for `configIntegralAt (gaussianSchwartz d) μ π δ`. -/
lemma integrable_configIntegralAt_gaussianSchwartz_integrand
    (μ π : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure π]
    {δ : ℝ} (hδ : 0 < δ) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ((‖fourierMeasure μ ξ‖ ^ 2 : ℝ) : ℂ) * gaussianSchwartz d (δ • ξ) *
        fourierMeasure π ξ) volume := by
  have hg := (integrable_gaussianSchwartz_smul (d := d) hδ).norm
  have hc : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ((‖fourierMeasure μ ξ‖ ^ 2 : ℝ) : ℂ) * gaussianSchwartz d (δ • ξ) * fourierMeasure π ξ) :=
    ((Complex.continuous_ofReal.comp ((continuous_fourierMeasure μ).norm.pow 2)).mul
      ((gaussianSchwartz d).continuous.comp (continuous_const_smul δ))).mul
      (continuous_fourierMeasure π)
  refine (hg.const_mul (μ.real univ ^ 2 * π.real univ)).mono' hc.aestronglyMeasurable
    (ae_of_all (volume : Measure (EuclideanSpace ℝ (Fin d))) fun ξ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  have hμ := pow_le_pow_left₀ (norm_nonneg _) (norm_fourierMeasure_le μ ξ) 2
  have hπ := norm_fourierMeasure_le π ξ
  calc ‖fourierMeasure μ ξ‖ ^ 2 * ‖gaussianSchwartz d (δ • ξ)‖ * ‖fourierMeasure π ξ‖
      ≤ μ.real univ ^ 2 * ‖gaussianSchwartz d (δ • ξ)‖ * π.real univ := by gcongr
    _ = μ.real univ ^ 2 * π.real univ * ‖gaussianSchwartz d (δ • ξ)‖ := by ring

/-- Integrability of the Plancherel difference bound integrand
`ξ ↦ ‖fourierMeasure μ ξ‖^2 * ‖gaussianSchwartz d (δ₁ • ξ) - gaussianSchwartz d (δ₂ • ξ)‖ *
  ‖fourierMeasure π ξ‖`. -/
lemma integrable_configIntegralAt_gaussianSchwartz_diff_bound
    (μ π : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure π]
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierMeasure μ ξ‖ ^ 2 *
        ‖gaussianSchwartz d (δ₁ • ξ) - gaussianSchwartz d (δ₂ • ξ)‖ *
        ‖fourierMeasure π ξ‖) volume := by
  have hdiff_int := ((integrable_gaussianSchwartz_smul (d := d) hδ₁).sub
    (integrable_gaussianSchwartz_smul hδ₂)).norm
  have hc : Continuous (fun ξ : EuclideanSpace ℝ (Fin d) ↦
      ‖fourierMeasure μ ξ‖ ^ 2 *
        ‖gaussianSchwartz d (δ₁ • ξ) - gaussianSchwartz d (δ₂ • ξ)‖ * ‖fourierMeasure π ξ‖) :=
    (((continuous_fourierMeasure μ).norm.pow 2).mul
      ((((gaussianSchwartz d).continuous.comp (continuous_const_smul δ₁)).sub
        ((gaussianSchwartz d).continuous.comp (continuous_const_smul δ₂))).norm)).mul
      (continuous_fourierMeasure π).norm
  refine (hdiff_int.const_mul (μ.real univ ^ 2 * π.real univ)).mono' hc.aestronglyMeasurable
    (ae_of_all (volume : Measure (EuclideanSpace ℝ (Fin d))) fun ξ ↦ ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hμ := pow_le_pow_left₀ (norm_nonneg _) (norm_fourierMeasure_le μ ξ) 2
  have hπ := norm_fourierMeasure_le π ξ
  calc ‖fourierMeasure μ ξ‖ ^ 2 *
        ‖gaussianSchwartz d (δ₁ • ξ) - gaussianSchwartz d (δ₂ • ξ)‖ * ‖fourierMeasure π ξ‖
      ≤ μ.real univ ^ 2 *
        ‖gaussianSchwartz d (δ₁ • ξ) - gaussianSchwartz d (δ₂ • ξ)‖ * π.real univ := by gcongr
    _ = μ.real univ ^ 2 * π.real univ *
        ‖gaussianSchwartz d (δ₁ • ξ) - gaussianSchwartz d (δ₂ • ξ)‖ := by ring

/-- **Plancherel difference bound**: for `0 < δ₁`, `0 < δ₂`, and finite Borel measures `μ, π`,
`‖configIntegralAt (gaussianSchwartz d) μ π δ₁ - configIntegralAt (gaussianSchwartz d) μ π δ₂‖ ≤
  ∫ ξ, ‖fourierMeasure μ ξ‖^2 * ‖gaussianSchwartz d (δ₁ • ξ) - gaussianSchwartz d (δ₂ • ξ)‖ *
    ‖fourierMeasure π ξ‖`. -/
theorem norm_configIntegralAt_gaussianSchwartz_sub_le
    (μ π : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure μ] [IsFiniteMeasure π]
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ‖configIntegralAt (gaussianSchwartz d) μ π δ₁ -
        configIntegralAt (gaussianSchwartz d) μ π δ₂‖ ≤
      ∫ ξ : EuclideanSpace ℝ (Fin d), ‖fourierMeasure μ ξ‖ ^ 2 *
        ‖gaussianSchwartz d (δ₁ • ξ) - gaussianSchwartz d (δ₂ • ξ)‖ * ‖fourierMeasure π ξ‖ := by
  rw [configIntegralAt_gaussianSchwartz_eq_integral μ π hδ₁,
    configIntegralAt_gaussianSchwartz_eq_integral μ π hδ₂,
    ← integral_sub (integrable_configIntegralAt_gaussianSchwartz_integrand μ π hδ₁)
      (integrable_configIntegralAt_gaussianSchwartz_integrand μ π hδ₂)]
  refine (norm_integral_le_integral_norm _).trans_eq
    (integral_congr_ae (ae_of_all (volume : Measure (EuclideanSpace ℝ (Fin d))) fun ξ ↦ ?_))
  dsimp only
  rw [show ((‖fourierMeasure μ ξ‖ ^ 2 : ℝ) : ℂ) * gaussianSchwartz d (δ₁ • ξ) * fourierMeasure π ξ -
      ((‖fourierMeasure μ ξ‖ ^ 2 : ℝ) : ℂ) * gaussianSchwartz d (δ₂ • ξ) * fourierMeasure π ξ =
      ((‖fourierMeasure μ ξ‖ ^ 2 : ℝ) : ℂ) *
        (gaussianSchwartz d (δ₁ • ξ) - gaussianSchwartz d (δ₂ • ξ)) * fourierMeasure π ξ by ring,
    norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]

private lemma configIntegralAt_gaussianSchwartz_eq_ofReal
    (μ π : Measure (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    configIntegralAt (gaussianSchwartz d) μ π δ =
      ((∫ x, ∫ y, ∫ z, (δ ^ d)⁻¹ *
        Real.exp (-Real.pi * ‖δ⁻¹ • (x - y - z)‖ ^ 2) ∂μ ∂π ∂μ : ℝ) : ℂ) := by
  have hreal_inner : ∀ y : EuclideanSpace ℝ (Fin d),
      measureConvFn μ (schwartzRescale (gaussianSchwartz d) δ) y =
        ((∫ z, (δ ^ d)⁻¹ * Real.exp (-Real.pi * ‖δ⁻¹ • (y - z)‖ ^ 2) ∂μ : ℝ) : ℂ) := fun y ↦ by
    rw [measureConvFn_def, ← integral_complex_ofReal]
    exact integral_congr_ae (ae_of_all μ fun z ↦ by
      dsimp only
      rw [schwartzRescale_apply, gaussianSchwartz_apply, Complex.ofReal_mul, Complex.ofReal_inv])
  rw [configIntegralAt_def, ← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all μ fun x ↦ ?_)
  dsimp only
  rw [measureConvFn_def, ← integral_complex_ofReal]
  exact integral_congr_ae (ae_of_all π fun y ↦ hreal_inner (x - y))

/-- For any `δ : ℝ` and Borel measures `μ, π`, the Gaussian configuration integral has
imaginary part zero. -/
lemma configIntegralAt_gaussianSchwartz_im_eq_zero
    (μ π : Measure (EuclideanSpace ℝ (Fin d))) (δ : ℝ) :
    (configIntegralAt (gaussianSchwartz d) μ π δ).im = 0 := by
  rw [configIntegralAt_gaussianSchwartz_eq_ofReal μ π δ, Complex.ofReal_im]

/-- For `0 < δ` and Borel measures `μ, π`, the Gaussian configuration integral has
nonnegative real part. -/
lemma configIntegralAt_gaussianSchwartz_re_nonneg
    (μ π : Measure (EuclideanSpace ℝ (Fin d))) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ (configIntegralAt (gaussianSchwartz d) μ π δ).re := by
  rw [configIntegralAt_gaussianSchwartz_eq_ofReal μ π δ, Complex.ofReal_re]
  exact integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ integral_nonneg fun _ ↦
    mul_nonneg (inv_nonneg.mpr (pow_nonneg hδ.le d)) (Real.exp_pos _).le

end GaussianSchwartz

/-! ### Concrete `[Nontrivial]` witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

private lemma measureConvFn_half_add_dirac (v : EuclideanSpace ℝ (Fin 2))
    (f : EuclideanSpace ℝ (Fin 2) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) :
    measureConvFn ((1 / 2 : ℝ≥0∞) • Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac v) f x =
      (1 / 2 : ℂ) * f x + (1 / 2 : ℂ) * f (x - v) := by
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hhalf_toReal : ((1 / 2 : ℝ≥0∞).toReal : ℂ) = (1 / 2 : ℂ) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]; push_cast; rfl
  have h1 := (integrable_dirac (a := (0 : EuclideanSpace ℝ (Fin 2)))
    (f := fun y ↦ f (x - y)) (by simp)).smul_measure hhalf_ne
  have h2 := (integrable_dirac (a := v) (f := fun y ↦ f (x - y)) (by simp)).smul_measure hhalf_ne
  rw [measureConvFn_def, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, sub_zero, Complex.real_smul, Complex.real_smul, hhalf_toReal]

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)`: for `v = EuclideanSpace.single 0 1`,
`μ = (1 / 2) δ_0 + (1 / 2) δ_v`, and `π = δ_v`, the configuration integral
`configIntegral (gaussianSchwartz 2) μ π` is strictly positive. -/
theorem configIntegral_pos_twoPoint_witness :
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac v
    let π : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac v
    0 < configIntegral (gaussianSchwartz 2) μ π := by
  intro v μ π
  have hhalf_ne : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have hhalf_toReal : ((1 / 2 : ℝ≥0∞).toReal : ℂ) = (1 / 2 : ℂ) := by
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]; push_cast; rfl
  have hge : ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      (1 / 4 : ℝ) ≤ ‖configIntegralAt (gaussianSchwartz 2) μ π δ‖ := fun δ hδ_pos hδ_le ↦ by
    let f : EuclideanSpace ℝ (Fin 2) → ℂ := schwartzRescale (gaussianSchwartz 2) δ
    have h1 := (integrable_dirac (a := (0 : EuclideanSpace ℝ (Fin 2)))
      (f := measureConvFn π (measureConvFn μ f)) (by simp)).smul_measure hhalf_ne
    have h2 := (integrable_dirac (a := v)
      (f := measureConvFn π (measureConvFn μ f)) (by simp)).smul_measure hhalf_ne
    have hval : configIntegralAt (gaussianSchwartz 2) μ π δ =
        (1 / 4 : ℂ) * f (-v) + (1 / 4 : ℂ) * f (-v - v) +
        (1 / 4 : ℂ) * f 0 + (1 / 4 : ℂ) * f (-v) := by
      rw [configIntegralAt_def, integral_add_measure h1 h2, integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac, Complex.real_smul,
        Complex.real_smul, hhalf_toReal]
      simp only [π, measureConvFn_dirac, μ, measureConvFn_half_add_dirac, zero_sub, sub_self]; ring
    have hf_re : ∀ x : EuclideanSpace ℝ (Fin 2), 0 ≤ (f x).re := fun x ↦ by
      simp only [f, schwartzRescale_apply, gaussianSchwartz_apply, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg (inv_nonneg.mpr (pow_nonneg hδ_pos.le 2)) (Real.exp_pos _).le
    have hf0 : (f 0).re = (δ ^ 2)⁻¹ := by
      change (((δ ^ 2 : ℝ) : ℂ)⁻¹ * gaussianSchwartz 2 (δ⁻¹ • 0)).re = (δ ^ 2)⁻¹
      rw [smul_zero, gaussianSchwartz_zero, mul_one, ← Complex.ofReal_inv, Complex.ofReal_re]
    have hinv_ge : (1 : ℝ) ≤ (δ ^ 2)⁻¹ := (one_le_inv₀ (sq_pos_of_pos hδ_pos)).mpr (by nlinarith)
    have hre_ge : (1 / 4 : ℝ) ≤ (configIntegralAt (gaussianSchwartz 2) μ π δ).re := by
      rw [hval]
      simp only [Complex.add_re, Complex.mul_re, Complex.div_ofNat_re, Complex.one_re,
        Complex.div_ofNat_im, Complex.one_im, zero_div, zero_mul, sub_zero, hf0]
      nlinarith [hf_re (-v), hf_re (-v - v)]
    exact hre_ge.trans (Complex.re_le_norm _)
  exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (by norm_num))
    (ofReal_le_configIntegral_of_eventually one_pos hge)

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)`: for `v = EuclideanSpace.single 0 1`,
`μ = δ_0`, and `π = δ_v`, the configuration integral vanishes:
`configIntegral (gaussianSchwartz 2) μ π = 0`. -/
theorem configIntegral_eq_zero_disjoint_witness :
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
    let π : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac v
    configIntegral (gaussianSchwartz 2) μ π = 0 := by
  intro v μ π
  have hv_norm : ‖v‖ = 1 := by simp [v]
  have heval : ∀ δ : ℝ, 0 < δ → ‖configIntegralAt (gaussianSchwartz 2) μ π δ‖ =
      (δ ^ 2)⁻¹ * Real.exp (-Real.pi * (δ⁻¹) ^ 2) := fun δ hδ_pos ↦ by
    rw [configIntegralAt_def, integral_dirac]
    simp only [π, μ, measureConvFn_dirac, zero_sub, sub_zero, schwartzRescale_apply,
      gaussianSchwartz_apply, norm_smul, norm_neg, hv_norm, mul_one, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hδ_pos), ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.norm_real, Real.norm_of_nonneg
        (mul_nonneg (inv_nonneg.mpr (pow_nonneg hδ_pos.le 2)) (Real.exp_pos _).le)]
  have htend_core : Tendsto (fun t : ℝ ↦ t * Real.exp (-Real.pi * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun u : ℝ ↦ u * Real.exp (-u)) atTop (𝓝 0) := by
      simpa [Real.exp_neg, div_eq_mul_inv] using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    have hconst := (hmul.comp (tendsto_id.const_mul_atTop Real.pi_pos)).const_mul Real.pi⁻¹
    rw [mul_zero] at hconst
    refine hconst.congr fun t ↦ ?_
    change Real.pi⁻¹ * (Real.pi * t * Real.exp (-(Real.pi * t))) = t * Real.exp (-Real.pi * t)
    rw [neg_mul, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ Real.pi_ne_zero, one_mul]
  have htend : Tendsto (fun δ : ℝ ↦ ‖configIntegralAt (gaussianSchwartz 2) μ π δ‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have htend_inv : Tendsto (fun δ : ℝ ↦ (δ⁻¹) ^ 2) (𝓝[>] (0 : ℝ)) atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_inv_nhdsGT_zero
    have htend_rhs : Tendsto (fun δ : ℝ ↦ (δ ^ 2)⁻¹ * Real.exp (-Real.pi * (δ⁻¹) ^ 2))
        (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      (htend_core.comp htend_inv).congr fun δ ↦ by simp [inv_pow]
    exact htend_rhs.congr' (by
      filter_upwards [self_mem_nhdsWithin] with δ hδ using (heval δ hδ).symm)
  have htend_enn :
      Tendsto (fun δ : ℝ ↦ ENNReal.ofReal ‖configIntegralAt (gaussianSchwartz 2) μ π δ‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]; exact (ENNReal.continuous_ofReal.tendsto 0).comp htend
  rw [configIntegral_def]; exact htend_enn.liminf_eq

/-- Companion support disjointness for the negative witness on `EuclideanSpace ℝ (Fin 2)`:
for `v = EuclideanSpace.single 0 1`, `μ = δ_0`, and `π = δ_v`,
`π.support ∩ (μ.support - μ.support) = ∅`. -/
theorem support_inter_sub_eq_empty_disjoint_witness :
    let v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
    let π : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac v
    π.support ∩ (μ.support - μ.support) = ∅ := by
  intro v μ π
  have hsupp_dirac : ∀ a : EuclideanSpace ℝ (Fin 2), (Measure.dirac a).support = {a} := fun a ↦ by
    ext x; rw [Measure.mem_support_iff_forall, Set.mem_singleton_iff]
    refine ⟨fun h ↦ ?_, fun hxa U hU ↦ ?_⟩
    · by_contra hne
      have hpos := h _ (isClosed_singleton.isOpen_compl.mem_nhds hne)
      simp [Measure.dirac_apply' _ isClosed_singleton.isOpen_compl.measurableSet] at hpos
    · subst hxa
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
      have hVpos : 0 < Measure.dirac x (Metric.ball x ε) := by
        simp [Measure.dirac_apply' _ Metric.isOpen_ball.measurableSet, Metric.mem_ball_self hε]
      exact hVpos.trans_le (measure_mono hball)
  have hv_ne : v ≠ 0 := fun h0 ↦ by simpa [v] using congrArg (fun x ↦ x 0) h0
  rw [hsupp_dirac v, hsupp_dirac 0]; ext x
  simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_sub, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro rfl ⟨_, rfl, _, rfl, hab⟩; rw [sub_self] at hab; exact hv_ne hab.symm

end Witnesses

end Papers.arxiv_2304_02882
