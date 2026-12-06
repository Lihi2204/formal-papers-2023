module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Vito Difonzo, Luciano Lopez, Sabrina
   Francesca Pellegrino, "Physics Informed Neural Networks for an Inverse Problem in Peridynamic
   Models", arXiv:2312.11316, https://arxiv.org/abs/2312.11316. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Basic
public import Papers.arxiv_2312_11316.PeridynamicModel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Order.Filter.AtTopBot.Group
import Mathlib.Order.Filter.AtTopBot.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Benchmark Micromodulus Kernels for Peridynamic Inverse Problems

This module formalizes the three analytical benchmark micromodulus kernels, their total integrals,
admissibility properties, discrete grid interaction bandwidths, and exact Fourier dispersion and
standing-wave solutions from Difonzo, Lopez, and Pellegrino (`arXiv:2312.11316`).

## Main declarations

- **V-shaped interior kernel (Section 4, Example 4.1)**: `ex1VKernel`, `ex1TruncatedKernel`,
  `ex1TruncatedKernel_eq_ex1VKernel_of_abs_le`, `not_integrable_ex1VKernel`,
  `ex1VKernel_nonneg`, `ex1VKernel_even`, `ex1VKernel_continuous`, `ex1TruncatedKernel_nonneg`,
  `ex1TruncatedKernel_even`, `ex1TruncatedKernel_hasFiniteHorizon`,
  `ex1TruncatedKernel_hasAsymptoticDecay`, `ex1TruncatedKernel_integrable`,
  `integral_ex1TruncatedKernel`, `integral_ex1TruncatedKernel_ten`,
  `isDispersiveKernel_ex1TruncatedKernel`, `isAdmissibleMicromodulus_ex1TruncatedKernel`,
  `ex1_grid_bandwidth`.
- **Boundary-concentrated V-shaped kernel (Section 4, Example 4.2)**: `ex2BoundaryVKernel`,
  `ex2DomainKernel`, `ex2DomainKernel_eq_ex2BoundaryVKernel_of_abs_le`,
  `ex2DomainKernel_eq_zero_of_abs_le`, `ex2BoundaryVKernel_even`, `ex2BoundaryVKernel_continuous`,
  `ex2BoundaryVKernel_nonneg_on_Icc`, `ex2BoundaryVKernel_eq_zero_interior`,
  `ex2DomainKernel_nonneg`, `ex2DomainKernel_even`, `ex2DomainKernel_hasFiniteHorizon`,
  `ex2DomainKernel_not_hasFiniteHorizon_of_lt`, `ex2DomainKernel_not_hasFiniteHorizon_one`,
  `not_integrable_ex2BoundaryVKernel`, `ex2DomainKernel_integrable`, `integral_ex2DomainKernel`,
  `isDispersiveKernel_ex2DomainKernel`, `isAdmissibleMicromodulus_ex2DomainKernel`,
  `ex2_grid_bandwidth`.
- **Gaussian micromodulus kernel (Section 4, Example 4.3)**: `gaussianParamKernel`,
  `ex3GaussianKernel`, `gaussianParamKernel_pos`, `gaussianParamKernel_even`,
  `gaussianParamKernel_contDiff`, `gaussianParamKernel_hasAsymptoticDecay`,
  `gaussianParamKernel_integrable`, `integral_gaussianParamKernel`, `integral_ex3GaussianKernel`,
  `integral_cos_mul_gaussianParamKernel`, `integral_one_sub_cos_mul_gaussianParamKernel`,
  `integral_one_sub_cos_mul_ex3GaussianKernel`, `isDispersiveKernel_gaussianParamKernel`,
  `isAdmissibleMicromodulus_gaussianParamKernel`, `isAdmissibleMicromodulus_ex3GaussianKernel`,
  `ex3GaussianKernel_not_hasFiniteHorizon`, `ex3StandingWave`,
  `isPeridynamicWaveSolution_ex3StandingWave`.

## Source correspondence

Formalized from `peridynamicPinn.tex` (`arXiv:2312.11316v1`):
- Section 4, Example 4.1 and Eq. (4.1): `ex1VKernel`
  (`C(x) = (3 / 5) * |x|`), its horizon truncation `ex1TruncatedKernel` on `[-δ, δ]`, total mass
  `(3 / 5) * δ ^ 2` (`60` at `δ = 10`), admissibility, and discrete bandwidth `|i - j| < 50` at
  stepsize `h = 1 / 5` and `δ = 10`.
- Section 4, Example 4.2 and Eq. (4.2): `ex2BoundaryVKernel` and its domain
  restriction `ex2DomainKernel` on `[-10, 10]`, total mass `δ`, admissibility for `0 < δ ≤ 10`,
  and discrete bandwidth `|i - j| < 5` at stepsize `h = 1 / 5` and `δ = 1`.
- Section 4, Example 4.3 and Eq. (4.4): `gaussianParamKernel`
  (`C^*(x) = γ^* * exp(-σ^* * x^2)`), `ex3GaussianKernel` (`(4 / √π) * exp(-x^2)`), Gaussian
  Fourier cosine integrals, admissibility, non-compactness of support on `ℝ`, and the exact
  dispersive standing-wave solution `ex3StandingWave` of the sign-repaired wave equation.

## Formalization notes

1. **Compact-support extension of Examples 4.1–4.2 for `ℝ`-integrability (`peridynamicPinn.tex`,
   Section 4, lines 527, 545–579)**: Because `peridynamicOp` and `IsAdmissibleMicromodulus`
   integrate over `ℝ` (`MeasureTheory.Integrable C`), the unbounded piecewise formulas
   `ex1VKernel` and `ex2BoundaryVKernel δ` on the computational domain `x ∈ [-10, 10]` are not
   integrable over all of `ℝ` (`not_integrable_ex1VKernel`, `not_integrable_ex2BoundaryVKernel`).
   Accordingly, `ex1TruncatedKernel δ` extends `ex1VKernel` by `0` outside `[-δ, δ]` (matching
   lines 527 and 545 with `δ = 10` on `[-10, 10]`), and `ex2DomainKernel δ` extends
   `ex2BoundaryVKernel δ` by `0` outside `[-10, 10]`.
2. **Horizon `10` vs. boundary-layer width `δ = 1` in Example 4.2 (`peridynamicPinn.tex`, lines
   571–579)**: On `[-10, 10]`, `ex2DomainKernel δ` is supported in the boundary collar
   `[-10, -10 + δ] ∪ [10 - δ, 10]` of width `δ` (`ex2DomainKernel_eq_zero_of_abs_le`), peaking at
   `1` at `x = ±10`. Thus on `ℝ` its support radius around `0` is `10` (`HasFiniteHorizon _ 10`)
   rather than `δ = 1` (`ex2DomainKernel_not_hasFiniteHorizon_one`), while `δ = 1` acts as the
   boundary-layer width parameter and the discrete grid interaction radius (`ex2_grid_bandwidth`).
-/

public section

namespace Papers.arxiv_2312_11316

open MeasureTheory Filter Topology

/-! ### Example 4.1: V-Shaped Interior Kernel -/

/-- Unbounded V-shaped micromodulus profile `x ↦ (3 / 5) * |x|`. -/
@[expose] noncomputable def ex1VKernel (x : ℝ) : ℝ := (3 / 5 : ℝ) * |x|

/-- Definitional unfolding lemma for `ex1VKernel`. -/
theorem ex1VKernel_def (x : ℝ) : ex1VKernel x = (3 / 5 : ℝ) * |x| := rfl

/-- Evaluation rule for `ex1VKernel`. -/
@[simp, grind =]
theorem ex1VKernel_apply (x : ℝ) : ex1VKernel x = (3 / 5 : ℝ) * |x| := rfl

/-- Horizon-truncated V-shaped micromodulus kernel supported on `[-δ, δ]`. -/
@[expose] noncomputable def ex1TruncatedKernel (δ x : ℝ) : ℝ :=
  if |x| ≤ δ then (3 / 5 : ℝ) * |x| else 0

/-- Definitional unfolding lemma for `ex1TruncatedKernel`. -/
theorem ex1TruncatedKernel_def (δ x : ℝ) :
    ex1TruncatedKernel δ x = if |x| ≤ δ then (3 / 5 : ℝ) * |x| else 0 := rfl

/-- Evaluation rule for `ex1TruncatedKernel`. -/
@[simp, grind =]
theorem ex1TruncatedKernel_apply (δ x : ℝ) :
    ex1TruncatedKernel δ x = if |x| ≤ δ then (3 / 5 : ℝ) * |x| else 0 := rfl

/-- Nonnegativity of `ex1VKernel` everywhere on `ℝ`. -/
theorem ex1VKernel_nonneg (x : ℝ) : 0 ≤ ex1VKernel x := by
  rw [ex1VKernel_apply]
  positivity

/-- Evenness of `ex1VKernel`. -/
theorem ex1VKernel_even : IsEvenKernel ex1VKernel := by
  intro x
  simp [ex1VKernel_apply]

/-- Global continuity of `ex1VKernel`. -/
theorem ex1VKernel_continuous : Continuous ex1VKernel := by
  change Continuous fun x : ℝ ↦ (3 / 5 : ℝ) * |x|
  fun_prop

/-- On `[-δ, δ]`, `ex1TruncatedKernel δ` coincides with `ex1VKernel`. -/
theorem ex1TruncatedKernel_eq_ex1VKernel_of_abs_le {δ x : ℝ} (hx : |x| ≤ δ) :
    ex1TruncatedKernel δ x = ex1VKernel x := by
  rw [ex1TruncatedKernel_apply, ex1VKernel_apply, ite_eq_left hx]

/-- The untruncated V-shaped profile `ex1VKernel` is not Lebesgue integrable over `ℝ`,
explaining why compact truncation to `[-δ, δ]` (`ex1TruncatedKernel δ`) is needed for
`ℝ`-integrability. -/
theorem not_integrable_ex1VKernel : ¬ MeasureTheory.Integrable ex1VKernel := by
  intro hInt
  have hConst : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ (3 / 5 : ℝ)) (Set.Ici 1) := by
    refine hInt.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num), ex1VKernel_apply,
      abs_of_pos (by linarith [Set.mem_Ici.mp hx])]
    nlinarith [Set.mem_Ici.mp hx]
  have hfin : (∫⁻ _ in Set.Ici (1 : ℝ), ‖(3 / 5 : ℝ)‖ₑ) < ⊤ := hConst.hasFiniteIntegral
  rw [MeasureTheory.setLIntegral_const, Real.volume_Ici,
    ENNReal.mul_top (by simp)] at hfin
  exact lt_irrefl ⊤ hfin

/-- Nonnegativity of `ex1TruncatedKernel δ` for every horizon parameter `δ`. -/
theorem ex1TruncatedKernel_nonneg (δ x : ℝ) : 0 ≤ ex1TruncatedKernel δ x := by
  rw [ex1TruncatedKernel_apply]
  split_ifs
  · positivity
  · exact le_rfl

/-- Evenness of `ex1TruncatedKernel δ` for every horizon parameter `δ`. -/
theorem ex1TruncatedKernel_even (δ : ℝ) : IsEvenKernel (ex1TruncatedKernel δ) := by
  intro x
  simp [ex1TruncatedKernel_apply]

/-- Finite horizon property of `ex1TruncatedKernel δ` for any `δ > 0`. -/
theorem ex1TruncatedKernel_hasFiniteHorizon {δ : ℝ} (hδ : 0 < δ) :
    HasFiniteHorizon (ex1TruncatedKernel δ) δ := by
  refine ⟨hδ, fun ξ hξ ↦ ?_⟩
  rw [ex1TruncatedKernel_apply]
  split_ifs with hle
  · linarith
  · rfl

/-- Asymptotic decay at `±∞` of `ex1TruncatedKernel δ` for any `δ > 0`. -/
theorem ex1TruncatedKernel_hasAsymptoticDecay {δ : ℝ} (hδ : 0 < δ) :
    HasAsymptoticDecay (ex1TruncatedKernel δ) :=
  hasAsymptoticDecay_of_hasFiniteHorizon (ex1TruncatedKernel_hasFiniteHorizon hδ)

private lemma ex1TruncatedKernel_eq_indicator (δ : ℝ) :
    ex1TruncatedKernel δ = Set.indicator (Set.Icc (-δ) δ) ex1VKernel := by
  ext ξ
  simp only [ex1TruncatedKernel_apply, Set.indicator_apply, Set.mem_Icc, ← abs_le, ex1VKernel_apply]

/-- Lebesgue integrability of `ex1TruncatedKernel δ` for every `δ : ℝ`. -/
theorem ex1TruncatedKernel_integrable (δ : ℝ) :
    MeasureTheory.Integrable (ex1TruncatedKernel δ) := by
  rw [ex1TruncatedKernel_eq_indicator]
  exact ex1VKernel_continuous.integrableOn_Icc.integrable_indicator measurableSet_Icc

/-- Total integral of `ex1TruncatedKernel δ` equals `(3 / 5) * δ ^ 2` for `0 ≤ δ`. -/
theorem integral_ex1TruncatedKernel {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ ξ, ex1TruncatedKernel δ ξ = (3 / 5 : ℝ) * δ ^ 2 := by
  rw [ex1TruncatedKernel_eq_indicator, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith : -δ ≤ δ)]
  simp_rw [ex1VKernel_apply]
  rw [intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add_adjacent_intervals
      (continuous_abs.intervalIntegrable (-δ) 0)
      (continuous_abs.intervalIntegrable 0 δ)]
  have hleft : ∫ ξ in (-δ)..0, |ξ| = δ ^ 2 / 2 := by
    have hcongr : ∫ ξ in (-δ)..0, |ξ| = ∫ ξ in (-δ)..0, (-ξ) := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [Set.uIcc_of_le (by linarith : -δ ≤ 0), Set.mem_Icc] at hξ
      exact abs_of_nonpos hξ.2
    rw [hcongr, intervalIntegral.integral_neg, integral_id]
    ring
  have hright : ∫ ξ in (0 : ℝ)..δ, |ξ| = δ ^ 2 / 2 := by
    have hcongr : ∫ ξ in (0 : ℝ)..δ, |ξ| = ∫ ξ in (0 : ℝ)..δ, ξ := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [Set.uIcc_of_le hδ, Set.mem_Icc] at hξ
      exact abs_of_nonneg hξ.1
    rw [hcongr, integral_id]
    ring
  rw [hleft, hright]
  ring

/-- Total integral of `ex1TruncatedKernel 10` equals `60`. -/
theorem integral_ex1TruncatedKernel_ten :
    ∫ ξ, ex1TruncatedKernel 10 ξ = 60 := by
  rw [integral_ex1TruncatedKernel (by norm_num)]
  norm_num

/-- Dispersivity of `ex1TruncatedKernel δ` for every `δ > 0`. -/
theorem isDispersiveKernel_ex1TruncatedKernel {δ : ℝ} (hδ : 0 < δ) :
    IsDispersiveKernel (ex1TruncatedKernel δ) := by
  refine isDispersiveKernel_of_nonneg_of_continuousAt_pos
    (ex1TruncatedKernel_integrable δ) (ex1TruncatedKernel_nonneg δ) (ξ₀ := δ / 2) ?_ ?_
  · have hev : ex1TruncatedKernel δ =ᶠ[nhds (δ / 2)] ex1VKernel := by
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : δ / 2 ∈ Set.Ioo 0 δ)]
        with ξ hξ
      rw [ex1TruncatedKernel_apply, ex1VKernel_apply]
      split_ifs with hle
      · rfl
      · exact False.elim (hle (by rw [abs_of_pos hξ.1]; exact le_of_lt hξ.2))
    exact ex1VKernel_continuous.continuousAt.congr hev.symm
  · rw [ex1TruncatedKernel_apply]
    split_ifs with hle
    · positivity
    · exact False.elim (hle (by rw [abs_of_pos (half_pos hδ)]; linarith))

/-- Full micromodulus admissibility of `ex1TruncatedKernel δ` for every `δ > 0`. -/
theorem isAdmissibleMicromodulus_ex1TruncatedKernel {δ : ℝ} (hδ : 0 < δ) :
    IsAdmissibleMicromodulus (ex1TruncatedKernel δ) :=
  ⟨ex1TruncatedKernel_integrable δ, ex1TruncatedKernel_nonneg δ, ex1TruncatedKernel_even δ,
    isDispersiveKernel_ex1TruncatedKernel hδ, ex1TruncatedKernel_hasAsymptoticDecay hδ⟩

/-- Discrete spatial grid interaction bound for stepsize `h = 1 / 5` and horizon `δ = 10`:
grid nodes `i / 5` and `j / 5` interact if and only if `|i - j| < 50`. -/
theorem ex1_grid_bandwidth :
    ∀ i j : ℤ, |(i : ℝ) * (1 / 5) - (j : ℝ) * (1 / 5)| < 10 ↔ ((|i - j| : ℤ) : ℝ) < 50 := by
  intro i j
  have h := uniformGrid_dist_lt_iff_int (h := 1 / 5) (δ := 10) (by norm_num) i j
  have hdiv : (10 : ℝ) / (1 / 5) = 50 := by norm_num
  rwa [hdiv] at h

/-! ### Example 4.2: Boundary-Concentrated V-Shaped Kernel -/

/-- Piecewise-linear boundary-concentrated V-shaped kernel on `[-10, 10]` with boundary layer
width `δ`. -/
@[expose] noncomputable def ex2BoundaryVKernel (δ x : ℝ) : ℝ :=
  if x ≤ -10 + δ then (δ - x - 10) / δ
  else if x ≤ 10 - δ then 0
  else (δ + x - 10) / δ

/-- Definitional unfolding lemma for `ex2BoundaryVKernel`. -/
theorem ex2BoundaryVKernel_def (δ x : ℝ) :
    ex2BoundaryVKernel δ x =
      if x ≤ -10 + δ then (δ - x - 10) / δ
      else if x ≤ 10 - δ then 0
      else (δ + x - 10) / δ := rfl

/-- Evaluation rule for `ex2BoundaryVKernel`. -/
@[simp, grind =]
theorem ex2BoundaryVKernel_apply (δ x : ℝ) :
    ex2BoundaryVKernel δ x =
      if x ≤ -10 + δ then (δ - x - 10) / δ
      else if x ≤ 10 - δ then 0
      else (δ + x - 10) / δ := rfl

/-- Domain-truncated boundary V-shaped kernel supported on `[-10, 10]`. -/
@[expose] noncomputable def ex2DomainKernel (δ x : ℝ) : ℝ :=
  if |x| ≤ 10 then ex2BoundaryVKernel δ x else 0

/-- Definitional unfolding lemma for `ex2DomainKernel`. -/
theorem ex2DomainKernel_def (δ x : ℝ) :
    ex2DomainKernel δ x = if |x| ≤ 10 then ex2BoundaryVKernel δ x else 0 := rfl

/-- Evaluation rule for `ex2DomainKernel`. -/
@[simp, grind =]
theorem ex2DomainKernel_apply (δ x : ℝ) :
    ex2DomainKernel δ x = if |x| ≤ 10 then ex2BoundaryVKernel δ x else 0 := rfl

private lemma ex2BoundaryVKernel_eq_max {δ : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 10) (x : ℝ) :
    ex2BoundaryVKernel δ x = max 0 (max ((δ - x - 10) / δ) ((δ + x - 10) / δ)) := by
  rw [ex2BoundaryVKernel_apply]
  split_ifs with h1 h2
  · have ha : 0 ≤ (δ - x - 10) / δ := div_nonneg (by linarith) hδ.le
    have hb : (δ + x - 10) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    rw [max_eq_left (le_trans hb ha), max_eq_right ha]
  · have ha : (δ - x - 10) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    have hb : (δ + x - 10) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    rw [max_eq_left (max_le ha hb)]
  · have ha : (δ - x - 10) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
    have hb : 0 ≤ (δ + x - 10) / δ := div_nonneg (by linarith) hδ.le
    rw [max_eq_right (le_trans ha hb), max_eq_right hb]

/-- Evenness of `ex2BoundaryVKernel δ` for `0 < δ ≤ 10`. -/
theorem ex2BoundaryVKernel_even {δ : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 10) :
    IsEvenKernel (ex2BoundaryVKernel δ) := by
  intro x
  rw [ex2BoundaryVKernel_eq_max hδ hδ10 (-x), ex2BoundaryVKernel_eq_max hδ hδ10 x]
  have h1 : (δ - -x - 10) / δ = (δ + x - 10) / δ := by ring
  have h2 : (δ + -x - 10) / δ = (δ - x - 10) / δ := by ring
  rw [h1, h2, max_comm ((δ + x - 10) / δ) ((δ - x - 10) / δ)]

/-- Global continuity of `ex2BoundaryVKernel δ` for `0 < δ ≤ 10`. -/
theorem ex2BoundaryVKernel_continuous {δ : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 10) :
    Continuous (ex2BoundaryVKernel δ) := by
  have heq : ex2BoundaryVKernel δ =
      fun x ↦ max 0 (max ((δ - x - 10) / δ) ((δ + x - 10) / δ)) :=
    funext (ex2BoundaryVKernel_eq_max hδ hδ10)
  rw [heq]
  fun_prop

/-- Nonnegativity of `ex2BoundaryVKernel δ` on `[-10, 10]` for `0 < δ ≤ 10`. -/
theorem ex2BoundaryVKernel_nonneg_on_Icc {δ : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 10) :
    ∀ x ∈ Set.Icc (-10 : ℝ) 10, 0 ≤ ex2BoundaryVKernel δ x := by
  intro x _
  rw [ex2BoundaryVKernel_eq_max hδ hδ10]
  exact le_max_left _ _

/-- Vanishing of `ex2BoundaryVKernel δ` on the interior interval `[-10 + δ, 10 - δ]` for
`δ ≤ 10`. -/
theorem ex2BoundaryVKernel_eq_zero_interior {δ : ℝ} (hδ10 : δ ≤ 10) :
    ∀ x ∈ Set.Icc (-10 + δ) (10 - δ), ex2BoundaryVKernel δ x = 0 := by
  intro x hx
  have hle : -10 + δ ≤ 10 - δ := by linarith
  rw [ex2BoundaryVKernel_apply]
  rcases eq_or_lt_of_le hle with heq | _
  · have hxeq : x = -10 + δ := le_antisymm (by linarith [hx.2, heq]) hx.1
    rw [hxeq]
    split_ifs <;> ring
  · split_ifs with h1 h2
    · have hxeq : x = -10 + δ := le_antisymm h1 hx.1
      rw [hxeq]
      ring
    · rfl
    · exact False.elim (h2 hx.2)

/-- Nonnegativity of `ex2DomainKernel δ` everywhere on `ℝ` for `0 < δ ≤ 10`. -/
theorem ex2DomainKernel_nonneg {δ : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 10) (x : ℝ) :
    0 ≤ ex2DomainKernel δ x := by
  rw [ex2DomainKernel_apply]
  split_ifs with hx
  · exact ex2BoundaryVKernel_nonneg_on_Icc hδ hδ10 x (abs_le.mp hx)
  · exact le_rfl

/-- Evenness of `ex2DomainKernel δ` for `0 < δ ≤ 10`. -/
theorem ex2DomainKernel_even {δ : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 10) :
    IsEvenKernel (ex2DomainKernel δ) := by
  intro x
  rw [ex2DomainKernel_apply, ex2DomainKernel_apply, abs_neg]
  split_ifs
  · exact ex2BoundaryVKernel_even hδ hδ10 x
  · rfl

/-- Finite horizon property of `ex2DomainKernel δ` with horizon `10` for any `δ : ℝ`. -/
theorem ex2DomainKernel_hasFiniteHorizon (δ : ℝ) :
    HasFiniteHorizon (ex2DomainKernel δ) 10 := by
  refine ⟨by norm_num, fun ξ hξ ↦ ?_⟩
  rw [ex2DomainKernel_apply]
  split_ifs with hle
  · linarith
  · rfl

/-- On `[-10, 10]`, `ex2DomainKernel δ` coincides with `ex2BoundaryVKernel δ`. -/
theorem ex2DomainKernel_eq_ex2BoundaryVKernel_of_abs_le {δ x : ℝ} (hx : |x| ≤ 10) :
    ex2DomainKernel δ x = ex2BoundaryVKernel δ x := by
  rw [ex2DomainKernel_apply, ite_eq_left hx]

/-- On the interior `|x| ≤ 10 - δ` (for `δ ≤ 10`), `ex2DomainKernel δ` vanishes identically,
showing that `δ` is the boundary-layer collar width near `x = ±10`. -/
theorem ex2DomainKernel_eq_zero_of_abs_le {δ x : ℝ} (hδ10 : δ ≤ 10) (hx : |x| ≤ 10 - δ) :
    ex2DomainKernel δ x = 0 := by
  rw [ex2DomainKernel_apply]
  split_ifs with hle
  · exact ex2BoundaryVKernel_eq_zero_interior hδ10 x
      ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
  · rfl

/-- For `0 < δ < 20`, `ex2DomainKernel δ` does not have any finite horizon `r < 10` on `ℝ`, since
it takes value `1` at `x = ±10`. -/
theorem ex2DomainKernel_not_hasFiniteHorizon_of_lt {δ r : ℝ} (hδ : 0 < δ) (hδ20 : δ < 20)
    (hr : r < 10) :
    ¬ HasFiniteHorizon (ex2DomainKernel δ) r := by
  intro hHor
  have h10 : r < |(10 : ℝ)| := by simpa [abs_of_pos (by norm_num : (0 : ℝ) < 10)] using hr
  have hzero := hHor.2 10 h10
  rw [ex2DomainKernel_apply, ite_eq_left (by norm_num), ex2BoundaryVKernel_apply,
    ite_eq_right (by linarith), ite_eq_right (by linarith)] at hzero
  have hne : δ ≠ 0 := hδ.ne'
  have hone : (δ + 10 - 10) / δ = 1 := by field_simp; ring
  rw [hone] at hzero
  norm_num at hzero

/-- At the paper's boundary-layer parameter `δ = 1`, `ex2DomainKernel 1` has `ℝ`-horizon `10`
rather than `1`. -/
theorem ex2DomainKernel_not_hasFiniteHorizon_one :
    ¬ HasFiniteHorizon (ex2DomainKernel 1) 1 :=
  ex2DomainKernel_not_hasFiniteHorizon_of_lt one_pos (by norm_num) (by norm_num)

/-- For `0 < δ`, the untruncated piecewise formula `ex2BoundaryVKernel δ` is not Lebesgue
integrable over `ℝ`, explaining why domain truncation to `[-10, 10]` (`ex2DomainKernel δ`) is
required for `ℝ`-integrability. -/
theorem not_integrable_ex2BoundaryVKernel {δ : ℝ} (hδ : 0 < δ) :
    ¬ MeasureTheory.Integrable (ex2BoundaryVKernel δ) := by
  intro hInt
  have hConst : MeasureTheory.IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ici (10 + δ)) := by
    refine hInt.integrableOn.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
    have hx' : 10 + δ ≤ x := hx
    rw [Real.norm_eq_abs, abs_one, ex2BoundaryVKernel_apply,
      ite_eq_right (by linarith), ite_eq_right (by linarith), le_div_iff₀ hδ]
    linarith
  have hfin : (∫⁻ _ in Set.Ici (10 + δ), ‖(1 : ℝ)‖ₑ) < ⊤ := hConst.hasFiniteIntegral
  rw [MeasureTheory.setLIntegral_const, Real.volume_Ici,
    ENNReal.mul_top (by simp)] at hfin
  exact lt_irrefl ⊤ hfin

private lemma ex2DomainKernel_eq_indicator (δ : ℝ) :
    ex2DomainKernel δ = Set.indicator (Set.Icc (-10 : ℝ) 10) (ex2BoundaryVKernel δ) := by
  ext ξ
  simp only [ex2DomainKernel_apply, Set.indicator_apply, Set.mem_Icc, ← abs_le]

private lemma measurable_ex2BoundaryVKernel (δ : ℝ) :
    Measurable (ex2BoundaryVKernel δ) := by
  change Measurable fun x : ℝ ↦
    if x ≤ -10 + δ then (δ - x - 10) / δ
    else if x ≤ 10 - δ then 0
    else (δ + x - 10) / δ
  refine Measurable.ite (measurableSet_le measurable_id measurable_const)
    (by fun_prop)
    (Measurable.ite (measurableSet_le measurable_id measurable_const)
      measurable_const (by fun_prop))

/-- Lebesgue integrability of `ex2DomainKernel δ` for every `δ : ℝ`. -/
theorem ex2DomainKernel_integrable (δ : ℝ) :
    MeasureTheory.Integrable (ex2DomainKernel δ) := by
  rw [ex2DomainKernel_eq_indicator]
  refine IntegrableOn.integrable_indicator ?_ measurableSet_Icc
  refine IntegrableOn.of_bound measure_Icc_lt_top
    (measurable_ex2BoundaryVKernel δ).aestronglyMeasurable.restrict
    ((|δ| + 20) / |δ|) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  rw [Real.norm_eq_abs, ex2BoundaryVKernel_apply]
  have habsx : |x| ≤ 10 := abs_le.mpr hx
  have hsub1 : |(δ - x - 10) / δ| ≤ (|δ| + 20) / |δ| := by
    rw [abs_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg δ)
    have hsplit : δ - x - 10 = δ + (-x + -10) := by ring
    have htail : |-x + -10| ≤ 20 := by
      have htri : |-x + -10| ≤ |-x| + |-10| := abs_add_le _ _
      rw [abs_neg, abs_neg] at htri
      norm_num at htri
      linarith
    rw [hsplit]
    linarith [abs_add_le δ (-x + -10), htail]
  have hsub2 : |(δ + x - 10) / δ| ≤ (|δ| + 20) / |δ| := by
    rw [abs_div]
    refine div_le_div_of_nonneg_right ?_ (abs_nonneg δ)
    have hsplit : δ + x - 10 = δ + (x + -10) := by ring
    have htail : |x + -10| ≤ 20 := by
      have htri : |x + -10| ≤ |x| + |-10| := abs_add_le _ _
      rw [abs_neg] at htri
      norm_num at htri
      linarith
    rw [hsplit]
    linarith [abs_add_le δ (x + -10), htail]
  split_ifs
  · exact hsub1
  · rw [abs_zero]
    positivity
  · exact hsub2

/-- Total integral of `ex2DomainKernel δ` equals `δ` for `0 < δ ≤ 10`. -/
theorem integral_ex2DomainKernel {δ : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 10) :
    ∫ ξ, ex2DomainKernel δ ξ = δ := by
  rw [ex2DomainKernel_eq_indicator, MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-10 : ℝ) ≤ 10)]
  have hcont := ex2BoundaryVKernel_continuous hδ hδ10
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-10) (-10 + δ))
      (hcont.intervalIntegrable (-10 + δ) 10),
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-10 + δ) (10 - δ))
      (hcont.intervalIntegrable (10 - δ) 10)]
  have hleft : ∫ ξ in (-10 : ℝ)..(-10 + δ), ex2BoundaryVKernel δ ξ = δ / 2 := by
    have hcongr : ∫ ξ in (-10 : ℝ)..(-10 + δ), ex2BoundaryVKernel δ ξ =
        ∫ ξ in (-10 : ℝ)..(-10 + δ), ((δ - 10) / δ - (1 / δ) * ξ) := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [Set.uIcc_of_le (by linarith : (-10 : ℝ) ≤ -10 + δ), Set.mem_Icc] at hξ
      rw [ex2BoundaryVKernel_apply, ite_eq_left hξ.2]
      ring
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (δ - 10) / δ) volume (-10) (-10 + δ) :=
      continuous_const.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun ξ : ℝ ↦ (1 / δ) * ξ) volume (-10) (-10 + δ) :=
      (by fun_prop : Continuous fun ξ : ℝ ↦ (1 / δ) * ξ).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_sub hi1 hi2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]
    have hne : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  have hmid : ∫ ξ in (-10 + δ)..(10 - δ), ex2BoundaryVKernel δ ξ = 0 := by
    have hcongr : ∫ ξ in (-10 + δ)..(10 - δ), ex2BoundaryVKernel δ ξ =
        ∫ _ in (-10 + δ)..(10 - δ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [Set.uIcc_of_le (by linarith : -10 + δ ≤ 10 - δ)] at hξ
      exact ex2BoundaryVKernel_eq_zero_interior hδ10 ξ hξ
    rw [hcongr, intervalIntegral.integral_zero]
  have hright : ∫ ξ in (10 - δ)..10, ex2BoundaryVKernel δ ξ = δ / 2 := by
    have hcongr : ∫ ξ in (10 - δ)..10, ex2BoundaryVKernel δ ξ =
        ∫ ξ in (10 - δ)..10, ((δ - 10) / δ + (1 / δ) * ξ) := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [Set.uIcc_of_le (by linarith : 10 - δ ≤ 10), Set.mem_Icc] at hξ
      rw [ex2BoundaryVKernel_eq_max hδ hδ10]
      have ha : (δ - ξ - 10) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      have hb : 0 ≤ (δ + ξ - 10) / δ := div_nonneg (by linarith) hδ.le
      rw [max_eq_right (le_trans ha hb), max_eq_right hb]
      ring
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (δ - 10) / δ) volume (10 - δ) 10 :=
      continuous_const.intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun ξ : ℝ ↦ (1 / δ) * ξ) volume (10 - δ) 10 :=
      (by fun_prop : Continuous fun ξ : ℝ ↦ (1 / δ) * ξ).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id]
    simp only [smul_eq_mul]
    have hne : δ ≠ 0 := hδ.ne'
    field_simp
    ring
  rw [hleft, hmid, hright]
  ring

/-- Dispersivity of `ex2DomainKernel δ` for `0 < δ ≤ 10`. -/
theorem isDispersiveKernel_ex2DomainKernel {δ : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 10) :
    IsDispersiveKernel (ex2DomainKernel δ) := by
  refine isDispersiveKernel_of_nonneg_of_continuousAt_pos
    (ex2DomainKernel_integrable δ) (ex2DomainKernel_nonneg hδ hδ10) (ξ₀ := 10 - δ / 2) ?_ ?_
  · have hev : ex2DomainKernel δ =ᶠ[nhds (10 - δ / 2)] ex2BoundaryVKernel δ := by
      filter_upwards [isOpen_Ioo.mem_nhds
        (⟨by linarith, by linarith⟩ : 10 - δ / 2 ∈ Set.Ioo (10 - δ) 10)] with ξ hξ
      rw [ex2DomainKernel_apply, ite_eq_left (abs_le.mpr ⟨by linarith [hξ.1], le_of_lt hξ.2⟩)]
    exact (ex2BoundaryVKernel_continuous hδ hδ10).continuousAt.congr hev.symm
  · have habs : |10 - δ / 2| ≤ 10 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [ex2DomainKernel_apply, ite_eq_left habs, ex2BoundaryVKernel_apply,
      ite_eq_right (by linarith), ite_eq_right (by linarith)]
    have hval : (δ + (10 - δ / 2) - 10) / δ = 1 / 2 := by
      have hne : δ ≠ 0 := hδ.ne'
      field_simp
      ring
    rw [hval]
    norm_num

/-- Full micromodulus admissibility of `ex2DomainKernel δ` for `0 < δ ≤ 10`. -/
theorem isAdmissibleMicromodulus_ex2DomainKernel {δ : ℝ} (hδ : 0 < δ) (hδ10 : δ ≤ 10) :
    IsAdmissibleMicromodulus (ex2DomainKernel δ) :=
  ⟨ex2DomainKernel_integrable δ, ex2DomainKernel_nonneg hδ hδ10, ex2DomainKernel_even hδ hδ10,
    isDispersiveKernel_ex2DomainKernel hδ hδ10,
    hasAsymptoticDecay_of_hasFiniteHorizon (ex2DomainKernel_hasFiniteHorizon δ)⟩

/-- Discrete spatial grid interaction bound for stepsize `h = 1 / 5` and horizon `δ = 1`:
grid nodes `i / 5` and `j / 5` interact if and only if `|i - j| < 5`. -/
theorem ex2_grid_bandwidth :
    ∀ i j : ℤ, |(i : ℝ) * (1 / 5) - (j : ℝ) * (1 / 5)| < 1 ↔ ((|i - j| : ℤ) : ℝ) < 5 := by
  intro i j
  have h := uniformGrid_dist_lt_iff_int (h := 1 / 5) (δ := 1) (by norm_num) i j
  have hdiv : (1 : ℝ) / (1 / 5) = 5 := by norm_num
  rwa [hdiv] at h

/-! ### Example 4.3: Gaussian Micromodulus Kernel -/

/-- Parametric Gaussian micromodulus kernel `x ↦ γ^* * exp (-σ^* * x ^ 2)`. -/
@[expose] noncomputable def gaussianParamKernel (γStar σStar x : ℝ) : ℝ :=
  γStar * Real.exp (-σStar * x ^ 2)

/-- Definitional unfolding lemma for `gaussianParamKernel`. -/
theorem gaussianParamKernel_def (γStar σStar x : ℝ) :
    gaussianParamKernel γStar σStar x = γStar * Real.exp (-σStar * x ^ 2) := rfl

/-- Evaluation rule for `gaussianParamKernel`. -/
@[simp, grind =]
theorem gaussianParamKernel_apply (γStar σStar x : ℝ) :
    gaussianParamKernel γStar σStar x = γStar * Real.exp (-σStar * x ^ 2) := rfl

/-- Normalized Gaussian micromodulus kernel `x ↦ (4 / √π) * exp (-x ^ 2)`. -/
@[expose] noncomputable def ex3GaussianKernel (x : ℝ) : ℝ :=
  gaussianParamKernel (4 / Real.sqrt Real.pi) 1 x

/-- Definitional unfolding lemma for `ex3GaussianKernel`. -/
theorem ex3GaussianKernel_def (x : ℝ) :
    ex3GaussianKernel x = gaussianParamKernel (4 / Real.sqrt Real.pi) 1 x := rfl

/-- Evaluation rule for `ex3GaussianKernel`. -/
@[simp, grind =]
theorem ex3GaussianKernel_apply (x : ℝ) :
    ex3GaussianKernel x = gaussianParamKernel (4 / Real.sqrt Real.pi) 1 x := rfl

/-- Strict positivity of `gaussianParamKernel γStar σStar` everywhere on `ℝ` for `γStar > 0`. -/
theorem gaussianParamKernel_pos {γStar σStar : ℝ} (hγ : 0 < γStar) (x : ℝ) :
    0 < gaussianParamKernel γStar σStar x :=
  mul_pos hγ (Real.exp_pos _)

/-- Evenness of `gaussianParamKernel γStar σStar`. -/
theorem gaussianParamKernel_even (γStar σStar : ℝ) :
    IsEvenKernel (gaussianParamKernel γStar σStar) := by
  intro x
  simp [gaussianParamKernel_apply]

/-- Smoothness (`ContDiff ℝ n` for all `n`) of `gaussianParamKernel γStar σStar`. -/
theorem gaussianParamKernel_contDiff (γStar σStar : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (gaussianParamKernel γStar σStar) := by
  change ContDiff ℝ n fun x : ℝ ↦ γStar * Real.exp (-σStar * x ^ 2)
  exact contDiff_const.mul ((contDiff_const.mul (contDiff_id.pow 2)).exp)

/-- Asymptotic decay to `0` as `x → ±∞` of `gaussianParamKernel γStar σStar` for `σStar > 0`. -/
theorem gaussianParamKernel_hasAsymptoticDecay {γStar σStar : ℝ} (hσ : 0 < σStar) :
    HasAsymptoticDecay (gaussianParamKernel γStar σStar) := by
  have hsq : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)
  have hexp : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-σStar * x ^ 2)) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hσ) hsq)
  have htop : Filter.Tendsto (gaussianParamKernel γStar σStar) Filter.atTop (nhds 0) := by
    change Filter.Tendsto (fun x : ℝ ↦ γStar * Real.exp (-σStar * x ^ 2)) Filter.atTop (nhds 0)
    simpa only [mul_zero] using hexp.const_mul γStar
  have hbot : Filter.Tendsto (gaussianParamKernel γStar σStar) Filter.atBot (nhds 0) := by
    have hcomp : gaussianParamKernel γStar σStar =
        gaussianParamKernel γStar σStar ∘ Neg.neg := by
      ext x
      exact (gaussianParamKernel_even γStar σStar x).symm
    rw [hcomp]
    exact htop.comp Filter.tendsto_neg_atBot_atTop
  exact ⟨htop, hbot⟩

/-- Lebesgue integrability of `gaussianParamKernel γStar σStar` for `σStar > 0`. -/
theorem gaussianParamKernel_integrable {γStar σStar : ℝ} (hσ : 0 < σStar) :
    MeasureTheory.Integrable (gaussianParamKernel γStar σStar) := by
  change MeasureTheory.Integrable fun x : ℝ ↦ γStar * Real.exp (-σStar * x ^ 2)
  exact (integrable_exp_neg_mul_sq hσ).const_mul γStar

/-- Cosine Fourier integral of `gaussianParamKernel γStar σStar`:
`∫ ξ, cos (k * ξ) * gaussianParamKernel γStar σStar ξ =
  γStar * √(π / σStar) * exp (-k ^ 2 / (4 * σStar))` for `σStar > 0`. -/
theorem integral_cos_mul_gaussianParamKernel {γStar σStar : ℝ} (hσ : 0 < σStar) (k : ℝ) :
    ∫ ξ, Real.cos (k * ξ) * gaussianParamKernel γStar σStar ξ =
      γStar * Real.sqrt (Real.pi / σStar) * Real.exp (-k ^ 2 / (4 * σStar)) := by
  have hfactor : (∫ ξ, Real.cos (k * ξ) * gaussianParamKernel γStar σStar ξ) =
      γStar * ∫ ξ, Real.cos (k * ξ) * Real.exp (-σStar * ξ ^ 2) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [gaussianParamKernel_apply]
    ring
  rw [hfactor]
  have hb : 0 < (σStar : ℂ).re := by simpa using hσ
  have hf := fourierIntegral_gaussian hb (k : ℂ)
  have hint : MeasureTheory.Integrable
      (fun ξ : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (ξ : ℂ)) *
        Complex.exp (-(σStar : ℂ) * (ξ : ℂ) ^ 2)) := by
    refine (integrable_cexp_quadratic hb (Complex.I * (k : ℂ)) 0).congr
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← Complex.exp_add]
    congr 1
    ring
  have hre : (∫ ξ : ℝ, (Complex.exp (Complex.I * (k : ℂ) * (ξ : ℂ)) *
      Complex.exp (-(σStar : ℂ) * (ξ : ℂ) ^ 2)).re) =
      (((Real.pi : ℂ) / (σStar : ℂ)) ^ (1 / 2 : ℂ) *
        Complex.exp (-(k : ℂ) ^ 2 / (4 * (σStar : ℂ)))).re := by
    have h0 := congr_arg RCLike.re hf
    rw [← integral_re hint] at h0
    simpa only [RCLike.re_to_complex] using h0
  have hlhs : (∫ ξ : ℝ, (Complex.exp (Complex.I * (k : ℂ) * (ξ : ℂ)) *
      Complex.exp (-(σStar : ℂ) * (ξ : ℂ) ^ 2)).re) =
      ∫ ξ : ℝ, Real.cos (k * ξ) * Real.exp (-σStar * ξ ^ 2) := by
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    rw [← Complex.exp_add]
    have hexp_re : (Complex.exp (Complex.I * (k : ℂ) * (ξ : ℂ) +
        -(σStar : ℂ) * (ξ : ℂ) ^ 2)).re =
        Real.exp (-σStar * ξ ^ 2) * Real.cos (k * ξ) := by
      rw [Complex.exp_re]
      simp [← Complex.ofReal_pow, mul_comm]
    rw [hexp_re, mul_comm]
  have hrhs : (((Real.pi : ℂ) / (σStar : ℂ)) ^ (1 / 2 : ℂ) *
      Complex.exp (-(k : ℂ) ^ 2 / (4 * (σStar : ℂ)))).re =
      Real.sqrt (Real.pi / σStar) * Real.exp (-k ^ 2 / (4 * σStar)) := by
    have hpow : ((Real.pi : ℂ) / (σStar : ℂ)) ^ (1 / 2 : ℂ) =
        ((Real.sqrt (Real.pi / σStar) : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hσ.le)]
      push_cast
      rfl
    have hexp : Complex.exp (-(k : ℂ) ^ 2 / (4 * (σStar : ℂ))) =
        ((Real.exp (-k ^ 2 / (4 * σStar)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast
      rfl
    rw [hpow, hexp, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hlhs, hrhs] at hre
  rw [hre]
  ring

/-- Total integral of `gaussianParamKernel γStar σStar` equals `γStar * √(π / σStar)` for
`σStar > 0`. -/
theorem integral_gaussianParamKernel {γStar σStar : ℝ} (hσ : 0 < σStar) :
    ∫ ξ, gaussianParamKernel γStar σStar ξ = γStar * Real.sqrt (Real.pi / σStar) := by
  simpa using integral_cos_mul_gaussianParamKernel hσ 0

/-- Total integral of `ex3GaussianKernel` equals `4`. -/
theorem integral_ex3GaussianKernel :
    ∫ ξ, ex3GaussianKernel ξ = 4 := by
  simp_rw [ex3GaussianKernel_apply]
  rw [integral_gaussianParamKernel zero_lt_one, div_one]
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  field_simp

/-- Dispersive integral identity for `gaussianParamKernel γStar σStar` when `σStar > 0`. -/
theorem integral_one_sub_cos_mul_gaussianParamKernel {γStar σStar : ℝ} (hσ : 0 < σStar) (k : ℝ) :
    ∫ ξ, (1 - Real.cos (k * ξ)) * gaussianParamKernel γStar σStar ξ =
      γStar * Real.sqrt (Real.pi / σStar) * (1 - Real.exp (-k ^ 2 / (4 * σStar))) := by
  have hint1 : MeasureTheory.Integrable (gaussianParamKernel γStar σStar) :=
    gaussianParamKernel_integrable hσ
  have hint2 : MeasureTheory.Integrable
      (fun ξ ↦ Real.cos (k * ξ) * gaussianParamKernel γStar σStar ξ) := by
    refine hint1.bdd_mul (c := 1)
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_eq_abs]
    exact Real.abs_cos_le_one _
  have hsub : (∫ ξ, (1 - Real.cos (k * ξ)) * gaussianParamKernel γStar σStar ξ) =
      (∫ ξ, gaussianParamKernel γStar σStar ξ) -
        ∫ ξ, Real.cos (k * ξ) * gaussianParamKernel γStar σStar ξ := by
    rw [← MeasureTheory.integral_sub hint1 hint2]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    ring
  rw [hsub, integral_gaussianParamKernel hσ, integral_cos_mul_gaussianParamKernel hσ k]
  ring

/-- Dispersive integral identity for `ex3GaussianKernel`. -/
theorem integral_one_sub_cos_mul_ex3GaussianKernel (k : ℝ) :
    ∫ ξ, (1 - Real.cos (k * ξ)) * ex3GaussianKernel ξ =
      4 * (1 - Real.exp (-k ^ 2 / 4)) := by
  simp_rw [ex3GaussianKernel_apply]
  rw [integral_one_sub_cos_mul_gaussianParamKernel zero_lt_one k, div_one]
  have hpi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hfour : (4 : ℝ) * 1 = 4 := mul_one 4
  rw [hfour]
  field_simp

/-- Dispersivity of `gaussianParamKernel γStar σStar` for `γStar > 0` and `σStar > 0`. -/
theorem isDispersiveKernel_gaussianParamKernel {γStar σStar : ℝ}
    (hγ : 0 < γStar) (hσ : 0 < σStar) :
    IsDispersiveKernel (gaussianParamKernel γStar σStar) := by
  intro k hk
  rw [integral_one_sub_cos_mul_gaussianParamKernel hσ k]
  have hexp_lt : Real.exp (-k ^ 2 / (4 * σStar)) < 1 := by
    rw [Real.exp_lt_one_iff]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_ne_zero hk)) (by positivity)
  have hsqrt_pos : 0 < Real.sqrt (Real.pi / σStar) :=
    Real.sqrt_pos.mpr (div_pos Real.pi_pos hσ)
  exact mul_pos (mul_pos hγ hsqrt_pos) (sub_pos.mpr hexp_lt)

/-- Full micromodulus admissibility of `gaussianParamKernel γStar σStar` for `γStar > 0` and
`σStar > 0`. -/
theorem isAdmissibleMicromodulus_gaussianParamKernel {γStar σStar : ℝ}
    (hγ : 0 < γStar) (hσ : 0 < σStar) :
    IsAdmissibleMicromodulus (gaussianParamKernel γStar σStar) :=
  ⟨gaussianParamKernel_integrable hσ,
    fun ξ ↦ (gaussianParamKernel_pos hγ ξ).le,
    gaussianParamKernel_even γStar σStar,
    isDispersiveKernel_gaussianParamKernel hγ hσ,
    gaussianParamKernel_hasAsymptoticDecay hσ⟩

/-- Full micromodulus admissibility of `ex3GaussianKernel`. -/
theorem isAdmissibleMicromodulus_ex3GaussianKernel :
    IsAdmissibleMicromodulus ex3GaussianKernel :=
  isAdmissibleMicromodulus_gaussianParamKernel (by positivity) zero_lt_one

/-- `ex3GaussianKernel` is strictly positive everywhere on `ℝ` and therefore fails to have finite
horizon for any `δ : ℝ`. -/
theorem ex3GaussianKernel_not_hasFiniteHorizon :
    ∀ δ : ℝ, ¬ HasFiniteHorizon ex3GaussianKernel δ := by
  intro δ hδ
  let ξ : ℝ := max δ 0 + 1
  have hξ_pos : 0 < ξ := by positivity
  have hδ_lt : δ < |ξ| := by
    rw [abs_of_pos hξ_pos]
    exact lt_of_le_of_lt (le_max_left δ 0) (lt_add_one _)
  have hzero : ex3GaussianKernel ξ = 0 := hδ.2 ξ hδ_lt
  have hpos : 0 < ex3GaussianKernel ξ := gaussianParamKernel_pos (by positivity) ξ
  linarith

/-- Exact standing-wave solution associated with `ex3GaussianKernel` at wavenumber `k`. -/
@[expose] noncomputable def ex3StandingWave (k x t : ℝ) : ℝ :=
  Real.cos (k * x) * Real.cos (2 * Real.sqrt (1 - Real.exp (-k ^ 2 / 4)) * t)

/-- Definitional unfolding lemma for `ex3StandingWave`. -/
theorem ex3StandingWave_def (k x t : ℝ) :
    ex3StandingWave k x t =
      Real.cos (k * x) * Real.cos (2 * Real.sqrt (1 - Real.exp (-k ^ 2 / 4)) * t) := rfl

/-- Evaluation rule for `ex3StandingWave`. -/
@[simp, grind =]
theorem ex3StandingWave_apply (k x t : ℝ) :
    ex3StandingWave k x t =
      Real.cos (k * x) * Real.cos (2 * Real.sqrt (1 - Real.exp (-k ^ 2 / 4)) * t) := rfl

/-- For every nonzero wavenumber `k ≠ 0`, `ex3StandingWave k` solves the sign-repaired peridynamic
wave equation with kernel `ex3GaussianKernel`. -/
theorem isPeridynamicWaveSolution_ex3StandingWave {k : ℝ} (hk : k ≠ 0) :
    IsPeridynamicWaveSolution ex3GaussianKernel (ex3StandingWave k) := by
  have hAdm := isAdmissibleMicromodulus_ex3GaussianKernel
  have hWave := isPeridynamicWaveSolution_standingWave hAdm.1 hAdm.2.2.1 hAdm.2.2.2.1 hk
  have hfreq : dispersionFreq ex3GaussianKernel k =
      2 * Real.sqrt (1 - Real.exp (-k ^ 2 / 4)) := by
    rw [dispersionFreq_apply, integral_one_sub_cos_mul_ex3GaussianKernel k,
      Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have heq : ex3StandingWave k =
      fun x t ↦ Real.cos (k * x) * Real.cos (dispersionFreq ex3GaussianKernel k * t) := by
    ext x t
    rw [ex3StandingWave_apply, hfreq]
  rwa [heq]

end Papers.arxiv_2312_11316
