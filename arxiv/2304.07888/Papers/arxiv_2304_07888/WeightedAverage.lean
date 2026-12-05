module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenxiong Chen, Lingwei Ma, "Gibbons'
   conjecture for entire solutions of master equations", arXiv:2304.07888,
   https://arxiv.org/abs/2304.07888, DOI: https://doi.org/10.1142/s0219199724500305. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.FractionalHeatOperator
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2304_07888.Defs

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Generalized Weighted Average Inequality and Bounded-Domain Maximum Principle

This module formalizes the generalized weighted average inequality for the fractional heat master
operator `(∂_t - Δ)^s` (`0 < s < 1`) at global past maximum points, its subsolution form,
and the resulting parabolic maximum principle on bounded spatial domains in `arXiv:2304.07888`,
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2304.07888».weighted_average_measure_eq_one`,
  `Papers.«arxiv-2304.07888».weighted_average_measure_Iic_eq_one`: unit-mass normalization of the
  exterior parabolic cone measure on `B_r(x₀)ᶜ × (-∞, t₀ - r²)` and `B_r(x₀)ᶜ × (-∞, t₀ - r²]`.
* `Papers.«arxiv-2304.07888».weighted_average_inequality`,
  `Papers.«arxiv-2304.07888».weighted_average_inequality_univ`,
  `Papers.«arxiv-2304.07888».weighted_average_inequality_Iic`: generalized weighted average
  inequality bounding `u(x₀, t₀)` at a global past maximum in terms of `(∂_t - Δ)^s u(x₀, t₀)`
  and the exterior parabolic cone average of `u`.
* `Papers.«arxiv-2304.07888».weighted_average_inequality_subsolution`,
  `Papers.«arxiv-2304.07888».weighted_average_inequality_subsolution_univ`,
  `Papers.«arxiv-2304.07888».weighted_average_inequality_subsolution_Iic`: subsolution weighted
  average bound when `(∂_t - Δ)^s u(x₀, t₀) ≤ 0`.
* `Papers.«arxiv-2304.07888».maximum_principle_bounded_domain`: maximum principle on bounded open
  domains `Ω ⊂ ℝ^n` over `(t₁, t₂]` under initial and exterior nonpositivity.
* `Papers.«arxiv-2304.07888».exists_strict_subsolution_bounded_cylinder`: non-constant smooth
  space-time subsolution witness on `B_1(0) × (0, 1]` jointly instantiating all hypotheses of
  `maximum_principle_bounded_domain`.

## Source correspondence

* Theorem 1.2 (`\label{weightAveIneq}`, `\eqref{WAI}`, `\eqref{measure}`) and Section 3 proof:
  `main.tex:474-487`, `794-827`.
* Remark 1.3 (`\eqref{WAIS}`): `main.tex:500-518`.
* Corollary 1.3 (`\label{MPBD}`, `\eqref{MP1}`): `main.tex:521-541`.
-/

public section

namespace Papers.arxiv_2304_07888

open Filter MeasureTheory Metric Set
open scoped Topology

noncomputable section

/-! ### 1. Exterior Parabolic Cone Measure Normalization -/

/-- Unit-mass identity for the exterior parabolic cone kernel on `B_r(x₀)ᶜ × (-∞, t₀ - r²)`
in nonzero spatial dimension `n` for `s > 0` and `r > 0`. -/
theorem weighted_average_measure_eq_one {n : ℕ} [NeZero n] {s : ℝ} (hs : 0 < s)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    exteriorConeConst n s * r ^ (2 * s) *
      ∫ τ in Set.Iio (t₀ - r ^ 2), ∫ y in (Metric.ball x₀ r)ᶜ,
        Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) /
          (t₀ - τ) ^ ((n : ℝ) / 2 + 1 + s) = 1 :=
  exteriorConeConst_mul_integral_eq_one hs x₀ t₀ hr

/-- Closed-endpoint unit-mass identity for the exterior parabolic cone kernel on
`B_r(x₀)ᶜ × (-∞, t₀ - r²]`. -/
theorem weighted_average_measure_Iic_eq_one {n : ℕ} [NeZero n] {s : ℝ} (hs : 0 < s)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    exteriorConeConst n s * r ^ (2 * s) *
      ∫ τ in Set.Iic (t₀ - r ^ 2), ∫ y in (Metric.ball x₀ r)ᶜ,
        Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) /
          (t₀ - τ) ^ ((n : ℝ) / 2 + 1 + s) = 1 :=
  exteriorConeConst_mul_integral_Iic_eq_one hs x₀ t₀ hr

/-! ### 2. Generalized Weighted Average Inequality and Subsolution Form -/

/-- Fubini splitting and `τ`-slice integrability for the difference integrand on the exterior
parabolic cone `B_r(x₀)ᶜ × (-∞, t₀ - r²)`. -/
private theorem exteriorCone_slice_diff_split {n : ℕ} {s : ℝ} (hs : 0 < s)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_slow : FractionalHeat.MemSlowlyIncreasing s u)
    (x₀ : EuclideanSpace ℝ (Fin n)) (t₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn
      (fun τ : ℝ ↦ ∫ y in (Metric.ball x₀ r)ᶜ,
        (u (x₀, t₀) - u (y, τ)) * FractionalHeat.masterKernel s (t₀ - τ) (x₀ - y))
      (Set.Iio (t₀ - r ^ 2)) volume ∧
    (∫ τ in Set.Iio (t₀ - r ^ 2), ∫ y in (Metric.ball x₀ r)ᶜ,
        (u (x₀, t₀) - u (y, τ)) * FractionalHeat.masterKernel s (t₀ - τ) (x₀ - y)) =
      u (x₀, t₀) *
        (∫ τ in Set.Iio (t₀ - r ^ 2), ∫ y in (Metric.ball x₀ r)ᶜ,
          Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) /
            (t₀ - τ) ^ ((n : ℝ) / 2 + 1 + s)) -
      ∫ τ in Set.Iio (t₀ - r ^ 2), ∫ y in (Metric.ball x₀ r)ᶜ,
        u (y, τ) * Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) /
          (t₀ - τ) ^ ((n : ℝ) / 2 + 1 + s) := by
  let E := EuclideanSpace ℝ (Fin n)
  let A : Set (E × ℝ) := (Metric.ball x₀ r)ᶜ ×ˢ Set.Iio (t₀ - r ^ 2)
  have hmA : MeasurableSet A := measurableSet_ball.compl.prod measurableSet_Iio
  let F₁ : E × ℝ → ℝ := fun q ↦
    u (x₀, t₀) * FractionalHeat.masterKernel s (t₀ - q.2) (x₀ - q.1)
  let F₂ : E × ℝ → ℝ := fun q ↦
    u q * FractionalHeat.masterKernel s (t₀ - q.2) (x₀ - q.1)
  have hF₁_int : IntegrableOn F₁ A volume := by
    have hc : IntegrableOn
        (fun q : E × ℝ ↦ u (x₀, t₀) *
          (Real.exp (-‖x₀ - q.1‖ ^ 2 / (4 * (t₀ - q.2))) /
            (t₀ - q.2) ^ ((n : ℝ) / 2 + 1 + s))) A volume :=
      (integrableOn_exteriorCone hs x₀ t₀ hr).const_mul (u (x₀, t₀))
    exact IntegrableOn.congr_fun hc
      (fun q _ ↦ by simp [F₁, FractionalHeat.masterKernel_apply]) hmA
  have hF₂_int : IntegrableOn F₂ A volume :=
    (hu_slow.integrableOn_Iio_sub_sq hs (x₀, t₀) hr).mono_set
      (Set.prod_mono (subset_univ _) Subset.rfl)
  have hF₁_prod : Integrable F₁
      ((volume.restrict (Metric.ball x₀ r)ᶜ).prod (volume.restrict (Set.Iio (t₀ - r ^ 2)))) := by
    rwa [Measure.prod_restrict]
  have hF₂_prod : Integrable F₂
      ((volume.restrict (Metric.ball x₀ r)ᶜ).prod (volume.restrict (Set.Iio (t₀ - r ^ 2)))) := by
    rwa [Measure.prod_restrict]
  have hae_sub : ∀ᵐ τ ∂(volume.restrict (Set.Iio (t₀ - r ^ 2))),
      (∫ y in (Metric.ball x₀ r)ᶜ,
        (u (x₀, t₀) - u (y, τ)) * FractionalHeat.masterKernel s (t₀ - τ) (x₀ - y)) =
      (∫ y in (Metric.ball x₀ r)ᶜ, F₁ (y, τ)) -
        ∫ y in (Metric.ball x₀ r)ᶜ, F₂ (y, τ) := by
    filter_upwards [hF₁_prod.prod_left_ae, hF₂_prod.prod_left_ae] with τ hτ₁ hτ₂
    rw [← integral_sub hτ₁ hτ₂]
    refine setIntegral_congr_fun measurableSet_ball.compl fun y _ ↦ ?_
    simp only [F₁, F₂]
    ring
  have hint_outer : IntegrableOn
      (fun τ : ℝ ↦ ∫ y in (Metric.ball x₀ r)ᶜ,
        (u (x₀, t₀) - u (y, τ)) * FractionalHeat.masterKernel s (t₀ - τ) (x₀ - y))
      (Set.Iio (t₀ - r ^ 2)) volume := by
    exact (hF₁_prod.integral_prod_right.sub hF₂_prod.integral_prod_right).congr
      (hae_sub.mono fun _ h ↦ h.symm)
  refine ⟨hint_outer, ?_⟩
  rw [integral_congr_ae hae_sub,
    integral_sub hF₁_prod.integral_prod_right hF₂_prod.integral_prod_right]
  congr 1
  · have h1 : ∀ τ ∈ Set.Iio (t₀ - r ^ 2), (∫ y in (Metric.ball x₀ r)ᶜ, F₁ (y, τ)) =
        u (x₀, t₀) * ∫ y in (Metric.ball x₀ r)ᶜ,
          Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) /
            (t₀ - τ) ^ ((n : ℝ) / 2 + 1 + s) := fun τ _ ↦ by
      simp only [F₁, FractionalHeat.masterKernel_apply, finrank_euclideanSpace_fin]
      exact integral_const_mul _ _
    rw [setIntegral_congr_fun measurableSet_Iio h1, integral_const_mul]
  · refine setIntegral_congr_fun measurableSet_Iio fun τ _ ↦
      setIntegral_congr_fun measurableSet_ball.compl fun y _ ↦ ?_
    simp only [F₂, FractionalHeat.masterKernel_apply, finrank_euclideanSpace_fin, mul_div_assoc]

/-- Generalized weighted average inequality for `(∂_t - Δ)^s` on a local domain `U`: if `u` is
locally parabolically Hölder of order `α > s` near `(x₀, t₀) ∈ U`, belongs to
`MemSlowlyIncreasing s`, and attains its past maximum on `ℝ^n × (-∞, t₀]` at `(x₀, t₀)`, then
`u(x₀, t₀)` is bounded for every `r > 0` by `(C₀ / C_{n,s}) r^{2s} (∂_t - Δ)^s u(x₀, t₀)` plus
the normalized exterior parabolic cone integral over `B_r(x₀)ᶜ × (-∞, t₀ - r²)`. -/
theorem weighted_average_inequality {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α U u)
    (hu_slow : FractionalHeat.MemSlowlyIncreasing s u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} (hp : (x₀, t₀) ∈ U)
    (hmax : ∀ y : EuclideanSpace ℝ (Fin n), ∀ τ ≤ t₀, u (y, τ) ≤ u (x₀, t₀))
    {r : ℝ} (hr : 0 < r) :
    u (x₀, t₀) ≤
      (exteriorConeConst n s / FractionalHeat.masterConst n s) * r ^ (2 * s) *
        FractionalHeat.masterOperator s u (x₀, t₀) +
      exteriorConeConst n s * r ^ (2 * s) *
        ∫ τ in Set.Iio (t₀ - r ^ 2), ∫ y in (Metric.ball x₀ r)ᶜ,
          u (y, τ) * Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) /
            (t₀ - τ) ^ ((n : ℝ) / 2 + 1 + s) := by
  let E := EuclideanSpace ℝ (Fin n)
  let sliceFull : ℝ → ℝ := fun τ ↦
    ∫ y : E, (u (x₀, t₀) - u (y, τ)) * FractionalHeat.masterKernel s (t₀ - τ) (x₀ - y)
  let sliceExt : ℝ → ℝ := fun τ ↦
    ∫ y in (Metric.ball x₀ r)ᶜ,
      (u (x₀, t₀) - u (y, τ)) * FractionalHeat.masterKernel s (t₀ - τ) (x₀ - y)
  have hfull_int : IntegrableOn sliceFull (Set.Iio t₀) volume :=
    FractionalHeat.integrableOn_masterOperator_slices hs₀ hs₁ hα hu_loc hu_slow hp
  have hsub_time : Set.Iio (t₀ - r ^ 2) ⊆ Set.Iio t₀ :=
    Iio_subset_Iio (by linarith [sq_pos_of_pos hr])
  have hfull_nn : 0 ≤ᵐ[volume.restrict (Set.Iio t₀)] sliceFull := by
    filter_upwards [self_mem_ae_restrict measurableSet_Iio] with τ hτ
    refine integral_nonneg fun y ↦ mul_nonneg (sub_nonneg.mpr (hmax y τ hτ.le))
      (FractionalHeat.masterKernel_nonneg (sub_pos.mpr hτ).le _)
  have hmono_time : ∫ τ in Set.Iio (t₀ - r ^ 2), sliceFull τ ≤ ∫ τ in Set.Iio t₀, sliceFull τ :=
    setIntegral_mono_set hfull_int hfull_nn hsub_time.eventuallySubset
  obtain ⟨hext_int, hext_split⟩ := exteriorCone_slice_diff_split hs₀ hu_slow x₀ t₀ hr
  have hae_slice_le : sliceExt ≤ᵐ[volume.restrict (Set.Iio (t₀ - r ^ 2))] sliceFull := by
    have hae_int := ae_restrict_of_ae_restrict_of_subset hsub_time
      (FractionalHeat.ae_integrable_masterOperator_slice hs₀ hu_loc hu_slow hp)
    filter_upwards [hae_int, self_mem_ae_restrict measurableSet_Iio] with τ hτ_int hτ_lt
    have hτ_t₀ : τ < t₀ := hsub_time hτ_lt
    rw [show sliceFull τ = ∫ y in (Set.univ : Set E),
        (u (x₀, t₀) - u (y, τ)) * FractionalHeat.masterKernel s (t₀ - τ) (x₀ - y) by
      simp [sliceFull]]
    refine setIntegral_mono_set hτ_int.integrableOn ?_ (subset_univ _).eventuallySubset
    exact Filter.Eventually.of_forall fun y ↦ mul_nonneg (sub_nonneg.mpr (hmax y τ hτ_t₀.le))
      (FractionalHeat.masterKernel_nonneg (sub_pos.mpr hτ_t₀).le _)
  have hmono_space :
      ∫ τ in Set.Iio (t₀ - r ^ 2), sliceExt τ ≤ ∫ τ in Set.Iio (t₀ - r ^ 2), sliceFull τ :=
    integral_mono_ae hext_int (hfull_int.mono_set hsub_time) hae_slice_le
  have hC_pos : 0 < FractionalHeat.masterConst n s := FractionalHeat.masterConst_pos n hs₀ hs₁
  have hC₀_pos : 0 < exteriorConeConst n s := exteriorConeConst_pos hs₀
  have hr_pos : 0 < r ^ (2 * s) := Real.rpow_pos_of_pos hr (2 * s)
  have hop_ge : FractionalHeat.masterConst n s * ∫ τ in Set.Iio (t₀ - r ^ 2), sliceExt τ ≤
      FractionalHeat.masterOperator s u (x₀, t₀) := by
    rw [FractionalHeat.masterOperator_apply, finrank_euclideanSpace_fin]
    exact mul_le_mul_of_nonneg_left (hmono_space.trans hmono_time) hC_pos.le
  set Icone : ℝ := ∫ τ in Set.Iio (t₀ - r ^ 2), ∫ y in (Metric.ball x₀ r)ᶜ,
    Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) / (t₀ - τ) ^ ((n : ℝ) / 2 + 1 + s)
  set Iu : ℝ := ∫ τ in Set.Iio (t₀ - r ^ 2), ∫ y in (Metric.ball x₀ r)ᶜ,
    u (y, τ) * Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) / (t₀ - τ) ^ ((n : ℝ) / 2 + 1 + s)
  have hunit : exteriorConeConst n s * r ^ (2 * s) * Icone = 1 :=
    exteriorConeConst_mul_integral_eq_one hs₀ x₀ t₀ hr
  have hmul := mul_le_mul_of_nonneg_left hop_ge
    (mul_nonneg (div_nonneg hC₀_pos.le hC_pos.le) hr_pos.le)
  have hlhs : (exteriorConeConst n s / FractionalHeat.masterConst n s) * r ^ (2 * s) *
      (FractionalHeat.masterConst n s * ∫ τ in Set.Iio (t₀ - r ^ 2), sliceExt τ) =
      u (x₀, t₀) - exteriorConeConst n s * r ^ (2 * s) * Iu := by
    change (exteriorConeConst n s / FractionalHeat.masterConst n s) * r ^ (2 * s) *
      (FractionalHeat.masterConst n s *
        ∫ τ in Set.Iio (t₀ - r ^ 2), ∫ y in (Metric.ball x₀ r)ᶜ,
          (u (x₀, t₀) - u (y, τ)) * FractionalHeat.masterKernel s (t₀ - τ) (x₀ - y)) = _
    rw [hext_split]
    have hcancel : (exteriorConeConst n s / FractionalHeat.masterConst n s) * r ^ (2 * s) *
        FractionalHeat.masterConst n s = exteriorConeConst n s * r ^ (2 * s) := by
      field_simp [hC_pos.ne']
    calc
      (exteriorConeConst n s / FractionalHeat.masterConst n s) * r ^ (2 * s) *
          (FractionalHeat.masterConst n s * (u (x₀, t₀) * Icone - Iu))
        = ((exteriorConeConst n s / FractionalHeat.masterConst n s) * r ^ (2 * s) *
            FractionalHeat.masterConst n s) * (u (x₀, t₀) * Icone - Iu) := by ring
      _ = (exteriorConeConst n s * r ^ (2 * s)) * (u (x₀, t₀) * Icone - Iu) := by rw [hcancel]
      _ = u (x₀, t₀) * (exteriorConeConst n s * r ^ (2 * s) * Icone) -
            exteriorConeConst n s * r ^ (2 * s) * Iu := by ring
      _ = u (x₀, t₀) - exteriorConeConst n s * r ^ (2 * s) * Iu := by rw [hunit, mul_one]
  linarith

/-- Global (`U = Set.univ`) form of the generalized weighted average inequality for `(∂_t - Δ)^s`
at a past maximum point `(x₀, t₀)`. -/
theorem weighted_average_inequality_univ {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    (hu_slow : FractionalHeat.MemSlowlyIncreasing s u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hmax : ∀ y : EuclideanSpace ℝ (Fin n), ∀ τ ≤ t₀, u (y, τ) ≤ u (x₀, t₀))
    {r : ℝ} (hr : 0 < r) :
    u (x₀, t₀) ≤
      (exteriorConeConst n s / FractionalHeat.masterConst n s) * r ^ (2 * s) *
        FractionalHeat.masterOperator s u (x₀, t₀) +
      exteriorConeConst n s * r ^ (2 * s) *
        ∫ τ in Set.Iio (t₀ - r ^ 2), ∫ y in (Metric.ball x₀ r)ᶜ,
          u (y, τ) * Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) /
            (t₀ - τ) ^ ((n : ℝ) / 2 + 1 + s) :=
  weighted_average_inequality hs₀ hs₁ hα hu_loc hu_slow (mem_univ (x₀, t₀)) hmax hr

/-- Closed-time-endpoint (`Set.Iic (t₀ - r²)`) counterpart of `weighted_average_inequality`. -/
theorem weighted_average_inequality_Iic {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α U u)
    (hu_slow : FractionalHeat.MemSlowlyIncreasing s u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} (hp : (x₀, t₀) ∈ U)
    (hmax : ∀ y : EuclideanSpace ℝ (Fin n), ∀ τ ≤ t₀, u (y, τ) ≤ u (x₀, t₀))
    {r : ℝ} (hr : 0 < r) :
    u (x₀, t₀) ≤
      (exteriorConeConst n s / FractionalHeat.masterConst n s) * r ^ (2 * s) *
        FractionalHeat.masterOperator s u (x₀, t₀) +
      exteriorConeConst n s * r ^ (2 * s) *
        ∫ τ in Set.Iic (t₀ - r ^ 2), ∫ y in (Metric.ball x₀ r)ᶜ,
          u (y, τ) * Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) /
            (t₀ - τ) ^ ((n : ℝ) / 2 + 1 + s) := by
  rw [← setIntegral_congr_set Iio_ae_eq_Iic]
  exact weighted_average_inequality hs₀ hs₁ hα hu_loc hu_slow hp hmax hr

/-- Subsolution weighted average inequality: if `(∂_t - Δ)^s u(x₀, t₀) ≤ 0` at a global past
maximum point `(x₀, t₀) ∈ U`, then `u(x₀, t₀)` is bounded by its normalized exterior parabolic
cone average over `B_r(x₀)ᶜ × (-∞, t₀ - r²)`. -/
theorem weighted_average_inequality_subsolution {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α U u)
    (hu_slow : FractionalHeat.MemSlowlyIncreasing s u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} (hp : (x₀, t₀) ∈ U)
    (hmax : ∀ y : EuclideanSpace ℝ (Fin n), ∀ τ ≤ t₀, u (y, τ) ≤ u (x₀, t₀))
    {r : ℝ} (hr : 0 < r)
    (hsub : FractionalHeat.masterOperator s u (x₀, t₀) ≤ 0) :
    u (x₀, t₀) ≤
      exteriorConeConst n s * r ^ (2 * s) *
        ∫ τ in Set.Iio (t₀ - r ^ 2), ∫ y in (Metric.ball x₀ r)ᶜ,
          u (y, τ) * Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) /
            (t₀ - τ) ^ ((n : ℝ) / 2 + 1 + s) := by
  have hwai := weighted_average_inequality hs₀ hs₁ hα hu_loc hu_slow hp hmax hr
  have hcoef_nn : 0 ≤ (exteriorConeConst n s / FractionalHeat.masterConst n s) * r ^ (2 * s) :=
    mul_nonneg (div_nonneg (exteriorConeConst_pos hs₀).le
      (FractionalHeat.masterConst_pos n hs₀ hs₁).le) (Real.rpow_pos_of_pos hr _).le
  have hterm_nonpos :
      (exteriorConeConst n s / FractionalHeat.masterConst n s) * r ^ (2 * s) *
        FractionalHeat.masterOperator s u (x₀, t₀) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcoef_nn hsub
  linarith

/-- Global (`U = Set.univ`) subsolution weighted average inequality. -/
theorem weighted_average_inequality_subsolution_univ {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ u)
    (hu_slow : FractionalHeat.MemSlowlyIncreasing s u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ}
    (hmax : ∀ y : EuclideanSpace ℝ (Fin n), ∀ τ ≤ t₀, u (y, τ) ≤ u (x₀, t₀))
    {r : ℝ} (hr : 0 < r)
    (hsub : FractionalHeat.masterOperator s u (x₀, t₀) ≤ 0) :
    u (x₀, t₀) ≤
      exteriorConeConst n s * r ^ (2 * s) *
        ∫ τ in Set.Iio (t₀ - r ^ 2), ∫ y in (Metric.ball x₀ r)ᶜ,
          u (y, τ) * Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) /
            (t₀ - τ) ^ ((n : ℝ) / 2 + 1 + s) :=
  weighted_average_inequality_subsolution hs₀ hs₁ hα hu_loc hu_slow (mem_univ (x₀, t₀)) hmax hr
    hsub

/-- Closed-time-endpoint (`Set.Iic (t₀ - r²)`) subsolution weighted average inequality. -/
theorem weighted_average_inequality_subsolution_Iic {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {U : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α U u)
    (hu_slow : FractionalHeat.MemSlowlyIncreasing s u)
    {x₀ : EuclideanSpace ℝ (Fin n)} {t₀ : ℝ} (hp : (x₀, t₀) ∈ U)
    (hmax : ∀ y : EuclideanSpace ℝ (Fin n), ∀ τ ≤ t₀, u (y, τ) ≤ u (x₀, t₀))
    {r : ℝ} (hr : 0 < r)
    (hsub : FractionalHeat.masterOperator s u (x₀, t₀) ≤ 0) :
    u (x₀, t₀) ≤
      exteriorConeConst n s * r ^ (2 * s) *
        ∫ τ in Set.Iic (t₀ - r ^ 2), ∫ y in (Metric.ball x₀ r)ᶜ,
          u (y, τ) * Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) /
            (t₀ - τ) ^ ((n : ℝ) / 2 + 1 + s) := by
  rw [← setIntegral_congr_set Iio_ae_eq_Iic]
  exact weighted_average_inequality_subsolution hs₀ hs₁ hα hu_loc hu_slow hp hmax hr hsub

/-! ### 3. Maximum Principle on Bounded Spatial Domains -/

/-- Strict-interior-time step of the bounded-domain maximum principle on `Ω × (t₁, t₂)`. -/
private theorem maximum_principle_bounded_domain_Ioo {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    {t₁ t₂ : ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α (Ω ×ˢ Set.Ioc t₁ t₂) u)
    (hu_slow : FractionalHeat.MemSlowlyIncreasing s u)
    (hu_usc : UpperSemicontinuousOn u (closure Ω ×ˢ Set.Icc t₁ t₂))
    (h_pde : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc t₁ t₂, FractionalHeat.masterOperator s u (x, t) ≤ 0)
    (h_init : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ≤ t₁, u (x, t) ≤ 0)
    (h_ext : ∀ x ∈ Ωᶜ, ∀ t ∈ Set.Ioo t₁ t₂, u (x, t) ≤ 0) :
    ∀ x ∈ Ω, ∀ t' ∈ Set.Ioo t₁ t₂, u (x, t') ≤ 0 := by
  intro x₁ hx₁ t' ht'
  let K : Set (EuclideanSpace ℝ (Fin n) × ℝ) := closure Ω ×ˢ Set.Icc t₁ t'
  have hK_ne : K.Nonempty := ⟨(x₁, t'), subset_closure hx₁, ⟨ht'.1.le, le_rfl⟩⟩
  have hK_comp : IsCompact K := hΩ_bdd.isCompact_closure.prod isCompact_Icc
  have hK_sub : K ⊆ closure Ω ×ˢ Set.Icc t₁ t₂ :=
    Set.prod_mono Subset.rfl (Icc_subset_Icc_right ht'.2.le)
  obtain ⟨⟨x₀, t₀⟩, hpK, hmaxK⟩ := (hu_usc.mono hK_sub).exists_isMaxOn hK_ne hK_comp
  have hx₁_le : u (x₁, t') ≤ u (x₀, t₀) :=
    hmaxK ⟨subset_closure hx₁, ⟨ht'.1.le, le_rfl⟩⟩
  by_contra hpos_x
  push Not at hpos_x
  have hu_pos : 0 < u (x₀, t₀) := hpos_x.trans_le hx₁_le
  have ht₁_lt : t₁ < t₀ := by
    rcases eq_or_lt_of_le hpK.2.1 with h_eq | hlt
    · have : u (x₀, t₀) ≤ 0 := h_init x₀ t₀ (le_of_eq h_eq.symm)
      linarith
    · exact hlt
  have ht₀_lt : t₀ < t₂ := hpK.2.2.trans_lt ht'.2
  have ht₀_Ioo : t₀ ∈ Set.Ioo t₁ t₂ := ⟨ht₁_lt, ht₀_lt⟩
  have ht₀_Ioc : t₀ ∈ Set.Ioc t₁ t₂ := ⟨ht₁_lt, ht₀_lt.le⟩
  have hx₀_Ω : x₀ ∈ Ω := by
    rw [← hΩ_open.interior_eq]
    by_contra hx₀_nint
    have hx₀_fr : x₀ ∈ frontier Ω := ⟨hpK.1, hx₀_nint⟩
    have hx₀_compl : x₀ ∈ Ωᶜ := by
      rw [← hΩ_open.interior_eq] at hx₀_nint ⊢
      exact hx₀_fr.2
    linarith [h_ext x₀ hx₀_compl t₀ ht₀_Ioo]
  have hmax_past : ∀ y : EuclideanSpace ℝ (Fin n), ∀ τ ≤ t₀, u (y, τ) ≤ u (x₀, t₀) := by
    intro y τ hτ
    by_cases hτ₁ : τ ≤ t₁
    · exact (h_init y τ hτ₁).trans hu_pos.le
    · push Not at hτ₁
      by_cases hy : y ∈ Ω
      · exact hmaxK ⟨subset_closure hy, ⟨hτ₁.le, hτ.trans hpK.2.2⟩⟩
      · exact (h_ext y hy τ ⟨hτ₁, hτ.trans_lt ht₀_lt⟩).trans hu_pos.le
  obtain ⟨R, hΩ_R⟩ := hΩ_bdd.subset_ball x₀
  let r : ℝ := max R 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hΩ_ball : Ω ⊆ Metric.ball x₀ r :=
    hΩ_R.trans (Metric.ball_subset_ball (le_max_left R 1))
  have hcompl_sub : (Metric.ball x₀ r)ᶜ ⊆ Ωᶜ := Set.compl_subset_compl.mpr hΩ_ball
  have hwai := weighted_average_inequality_subsolution hs₀ hs₁ hα hu_loc hu_slow
    ⟨hx₀_Ω, ht₀_Ioc⟩ hmax_past hr (h_pde x₀ hx₀_Ω t₀ ht₀_Ioc)
  have hint_nonpos :
      (∫ τ in Set.Iio (t₀ - r ^ 2), ∫ y in (Metric.ball x₀ r)ᶜ,
        u (y, τ) * Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) /
          (t₀ - τ) ^ ((n : ℝ) / 2 + 1 + s)) ≤ 0 := by
    refine setIntegral_nonpos measurableSet_Iio fun τ hτ ↦ ?_
    have hτ_lt_t₀ : τ < t₀ := (mem_Iio.mp hτ).trans (by linarith [sq_pos_of_pos hr])
    have hδ_pos : 0 < t₀ - τ := sub_pos.mpr hτ_lt_t₀
    refine setIntegral_nonpos measurableSet_ball.compl fun y hy ↦ ?_
    have hu_le : u (y, τ) ≤ 0 := by
      by_cases hτ₁ : τ ≤ t₁
      · exact h_init y τ hτ₁
      · push Not at hτ₁
        exact h_ext y (hcompl_sub hy) τ ⟨hτ₁, hτ_lt_t₀.trans ht₀_lt⟩
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hu_le (Real.exp_nonneg _))
      (Real.rpow_pos_of_pos hδ_pos _).le
  have hrhs_nonpos :
      exteriorConeConst n s * r ^ (2 * s) *
        (∫ τ in Set.Iio (t₀ - r ^ 2), ∫ y in (Metric.ball x₀ r)ᶜ,
          u (y, τ) * Real.exp (-‖x₀ - y‖ ^ 2 / (4 * (t₀ - τ))) /
            (t₀ - τ) ^ ((n : ℝ) / 2 + 1 + s)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (exteriorConeConst_pos hs₀).le (Real.rpow_pos_of_pos hr _).le)
      hint_nonpos
  linarith

/-- **Maximum principle on bounded domains**: let `Ω ⊂ ℝ^n` (`[NeZero n]`) be a bounded open set
and `t₁ < t₂`. If `u` belongs to `IsLocalParabolicHolder α (Ω ×ˢ Set.Ioc t₁ t₂)` (`0 < s < 1`,
`s < α`) and `MemSlowlyIncreasing s`, is upper semicontinuous on `closure Ω ×ˢ Set.Icc t₁ t₂`,
and satisfies `(∂_t - Δ)^s u ≤ 0` on `Ω × (t₁, t₂]`, `u ≤ 0` on `ℝ^n × (-∞, t₁]`, and `u ≤ 0`
on `Ωᶜ × (t₁, t₂)`, then `u ≤ 0` throughout `Ω × (t₁, t₂]`. -/
theorem maximum_principle_bounded_domain {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω)
    {t₁ t₂ : ℝ} (ht : t₁ < t₂)
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hu_loc : ParabolicHolder.IsLocalParabolicHolder α (Ω ×ˢ Set.Ioc t₁ t₂) u)
    (hu_slow : FractionalHeat.MemSlowlyIncreasing s u)
    (hu_usc : UpperSemicontinuousOn u (closure Ω ×ˢ Set.Icc t₁ t₂))
    (h_pde : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc t₁ t₂,
      FractionalHeat.masterOperator s u (x, t) ≤ 0)
    (h_init : ∀ x : EuclideanSpace ℝ (Fin n), ∀ t ≤ t₁, u (x, t) ≤ 0)
    (h_ext : ∀ x ∈ Ωᶜ, ∀ t ∈ Set.Ioo t₁ t₂, u (x, t) ≤ 0) :
    ∀ x ∈ Ω, ∀ t ∈ Set.Ioc t₁ t₂, u (x, t) ≤ 0 := by
  have hIoo := maximum_principle_bounded_domain_Ioo hs₀ hs₁ hα hΩ_open hΩ_bdd hu_loc hu_slow
    hu_usc h_pde h_init h_ext
  intro x hx t ht_mem
  rcases lt_or_eq_of_le ht_mem.2 with ht_lt | ht_eq
  · exact hIoo x hx t ⟨ht_mem.1, ht_lt⟩
  · subst ht_eq
    let seq : ℕ → ℝ := fun k ↦ t - (t - t₁) / ((k : ℝ) + 2)
    have hseq_Ioo : ∀ k : ℕ, seq k ∈ Set.Ioo t₁ t := fun k ↦ by
      have hk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hpos : 0 < (t - t₁) / ((k : ℝ) + 2) := div_pos (sub_pos.mpr ht) (by linarith)
      have hlt : (t - t₁) / ((k : ℝ) + 2) < t - t₁ := div_lt_self (sub_pos.mpr ht) hk
      exact ⟨by simp only [seq]; linarith, by simp only [seq]; linarith⟩
    have hseq_tend : Tendsto seq atTop (𝓝 t) := by
      have hdiv : Tendsto (fun k : ℕ ↦ (t - t₁) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      simpa [sub_zero] using tendsto_const_nhds.sub hdiv
    have hpt_tend :
        Tendsto (fun k : ℕ ↦ (x, seq k)) atTop (𝓝[Ω ×ˢ Set.Ioc t₁ t] (x, t)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (tendsto_const_nhds.prodMk_nhds hseq_tend)
        (Filter.Eventually.of_forall fun k ↦ ⟨hx, (hseq_Ioo k).1, (hseq_Ioo k).2.le⟩)
    have hu_cont : ContinuousWithinAt u (Ω ×ˢ Set.Ioc t₁ t) (x, t) :=
      hu_loc.continuousOn (x, t) ⟨hx, ht, le_rfl⟩
    exact le_of_tendsto (hu_cont.tendsto.comp hpt_tend)
      (Filter.Eventually.of_forall fun k ↦ hIoo x hx (seq k) (hseq_Ioo k))

/-! ### 4. Intended-Domain Non-Constant Subsolution Witness -/

/-- Upper bound `(∂_t - Δ)^s (fun q ↦ -Real.arctan q.2 - 2) (x, t) ≤ -c < 0` on `ℝ^n × [0, 1]`. -/
private theorem masterOperator_neg_arctan_sub_two_le {n : ℕ} {s : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (x : EuclideanSpace ℝ (Fin n)) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    FractionalHeat.masterOperator s (fun q : EuclideanSpace ℝ (Fin n) × ℝ ↦ -Real.arctan q.2 - 2)
      (x, t) ≤ -1 / (5 * (1 - s) * |Real.Gamma (-s)|) := by
  let E := EuclideanSpace ℝ (Fin n)
  let w : E × ℝ → ℝ := fun q ↦ Real.arctan q.2
  have hw_smooth : ContDiff ℝ (⊤ : ℕ∞) w := Real.contDiff_arctan.comp contDiff_snd
  have hw_loc : ParabolicHolder.IsLocalParabolicHolder 1 Set.univ w :=
    ParabolicHolder.IsLocalParabolicHolder.of_contDiff zero_lt_one hw_smooth
  have hw_slow : FractionalHeat.MemSlowlyIncreasing s w :=
    FractionalHeat.MemSlowlyIncreasing.of_bounded hs₀ hw_smooth.continuous.aestronglyMeasurable
      (M := Real.pi / 2) fun q ↦ abs_le.mpr
        ⟨(Real.neg_pi_div_two_lt_arctan q.2).le, (Real.arctan_lt_pi_div_two q.2).le⟩
  have hrew : (fun q : E × ℝ ↦ -Real.arctan q.2 - 2) = fun q ↦ (-w) q - 2 := rfl
  rw [hrew, FractionalHeat.masterOperator_sub_const, FractionalHeat.masterOperator_neg, neg_div]
  suffices hlow : 1 / (5 * (1 - s) * |Real.Gamma (-s)|) ≤
      FractionalHeat.masterOperator s w (x, t) from neg_le_neg hlow
  let slice : ℝ → ℝ := fun τ ↦
    ∫ y : E, (w (x, t) - w (y, τ)) * FractionalHeat.masterKernel s (t - τ) (x - y)
  have hslice_int : IntegrableOn slice (Set.Iio t) volume :=
    FractionalHeat.integrableOn_masterOperator_slices hs₀ hs₁ hs₁ hw_loc hw_slow (mem_univ (x, t))
  have hslice_nn : 0 ≤ᵐ[volume.restrict (Set.Iio t)] slice := by
    filter_upwards [self_mem_ae_restrict measurableSet_Iio] with τ hτ
    refine integral_nonneg fun y ↦ mul_nonneg
      (sub_nonneg.mpr (Real.arctan_lt_arctan_iff.mpr hτ).le)
      (FractionalHeat.masterKernel_nonneg (sub_pos.mpr hτ).le _)
  have hmono_Ico : ∫ τ in Set.Ico (t - 1) t, slice τ ≤ ∫ τ in Set.Iio t, slice τ :=
    setIntegral_mono_set hslice_int hslice_nn Ico_subset_Iio_self.eventuallySubset
  have hslice_eval : ∀ τ ∈ Set.Ico (t - 1) t,
      (1 / 5 : ℝ) * (4 * Real.pi) ^ ((n : ℝ) / 2) * (t - τ) ^ (-s) ≤ slice τ := by
    intro τ hτ
    have hδ : 0 < t - τ := sub_pos.mpr hτ.2
    have hmvt : (1 / 5 : ℝ) * (t - τ) ≤ Real.arctan t - Real.arctan τ := by
      refine Convex.mul_sub_le_image_sub_of_le_deriv (convex_Icc τ t)
        Real.continuous_arctan.continuousOn
        (fun ξ _ ↦ (Real.differentiableAt_arctan ξ).differentiableWithinAt)
        (fun ξ hξ ↦ by
          have hξ_Icc : ξ ∈ Set.Icc τ t := interior_subset hξ
          rw [Real.deriv_arctan]
          have hξ_abs : ξ ^ 2 ≤ 4 := by
            have h1 : -1 ≤ ξ := by linarith [ht.1, hτ.1, hξ_Icc.1]
            have h2 : ξ ≤ 1 := by linarith [ht.2, hξ_Icc.2]
            nlinarith
          have hden : 1 + ξ ^ 2 ≤ 5 := by linarith
          have hpos : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
          simpa [one_div] using one_div_le_one_div_of_le hpos hden)
        τ (left_mem_Icc.mpr hτ.2.le) t (right_mem_Icc.mpr hτ.2.le) hτ.2.le
    have hk_shift : (∫ y : E, FractionalHeat.masterKernel s (t - τ) (x - y)) =
        (4 * Real.pi) ^ ((n : ℝ) / 2) * (t - τ) ^ (-(1 + s)) := by
      have hmp : MeasurePreserving (fun y : E ↦ x - y) volume volume := by
        rw [funext (sub_eq_add_neg x)]
        exact (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
      have hsub := hmp.integral_comp (Homeomorph.subLeft x).measurableEmbedding
        (FractionalHeat.masterKernel s (t - τ))
      rw [show (fun x_1 : E ↦ FractionalHeat.masterKernel s (t - τ) (x - x_1)) =
          fun y : E ↦ FractionalHeat.masterKernel s (t - τ) (x - y) by rfl] at hsub
      rw [hsub, FractionalHeat.integral_masterKernel s hδ, finrank_euclideanSpace_fin]
    have hconst_pull : slice τ =
        (Real.arctan t - Real.arctan τ) *
          ∫ y : E, FractionalHeat.masterKernel s (t - τ) (x - y) := by
      simp only [slice, w, integral_const_mul]
    rw [hconst_pull, hk_shift]
    have hpow : (t - τ) * (t - τ) ^ (-(1 + s)) = (t - τ) ^ (-s) := by
      calc (t - τ) * (t - τ) ^ (-(1 + s))
          = (t - τ) ^ (1 : ℝ) * (t - τ) ^ (-(1 + s)) := by rw [Real.rpow_one]
        _ = (t - τ) ^ (-s) := by rw [← Real.rpow_add hδ]; congr 1; ring
    calc
      (1 / 5 : ℝ) * (4 * Real.pi) ^ ((n : ℝ) / 2) * (t - τ) ^ (-s)
        = ((1 / 5 : ℝ) * (t - τ)) *
            ((4 * Real.pi) ^ ((n : ℝ) / 2) * (t - τ) ^ (-(1 + s))) := by
            rw [← hpow]; ring
      _ ≤ (Real.arctan t - Real.arctan τ) *
            ((4 * Real.pi) ^ ((n : ℝ) / 2) * (t - τ) ^ (-(1 + s))) :=
          mul_le_mul_of_nonneg_right hmvt (by positivity)
  have hrpow_int : IntegrableOn (fun τ : ℝ ↦ (t - τ) ^ (-s)) (Set.Ico (t - 1) t) volume := by
    have hint_Ioc : IntegrableOn (fun δ : ℝ ↦ δ ^ (-s)) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    let φ : ℝ ≃ₜ ℝ := (Homeomorph.neg ℝ).trans (Homeomorph.addRight t)
    have hφ_ap : ∀ τ : ℝ, φ τ = t - τ := fun τ ↦ by
      simp only [φ, Homeomorph.trans_apply]
      change -τ + t = t - τ
      ring
    have hφ_mp : MeasurePreserving φ volume volume :=
      (measurePreserving_add_right volume t).comp (Measure.measurePreserving_neg volume)
    have hpre : φ ⁻¹' Set.Ioc 0 1 = Set.Ico (t - 1) t := by
      ext τ
      simp only [mem_preimage, hφ_ap, mem_Ioc, mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hcomp := (hφ_mp.integrableOn_comp_preimage φ.measurableEmbedding).mpr hint_Ioc
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun τ _ ↦ congrArg (· ^ (-s)) (hφ_ap τ)) measurableSet_Ico
  have hrpow_eval : ∫ τ in Set.Ico (t - 1) t, (t - τ) ^ (-s) = 1 / (1 - s) := by
    let φ : ℝ ≃ₜ ℝ := (Homeomorph.neg ℝ).trans (Homeomorph.addRight t)
    have hφ_ap : ∀ τ : ℝ, φ τ = t - τ := fun τ ↦ by
      simp only [φ, Homeomorph.trans_apply]
      change -τ + t = t - τ
      ring
    have hpre : φ ⁻¹' Set.Ioc 0 1 = Set.Ico (t - 1) t := by
      ext τ
      simp only [mem_preimage, hφ_ap, mem_Ioc, mem_Ico]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    have hmp : MeasurePreserving φ (volume.restrict (Set.Ico (t - 1) t))
        (volume.restrict (Set.Ioc 0 1)) :=
      hpre ▸ ((measurePreserving_add_right volume t).comp
        (Measure.measurePreserving_neg volume)).restrict_preimage measurableSet_Ioc
    have hchg : (∫ τ in Set.Ico (t - 1) t, (t - τ) ^ (-s)) =
        ∫ δ in Set.Ioc (0 : ℝ) 1, δ ^ (-s) := by
      rw [← hmp.integral_comp φ.measurableEmbedding (fun δ : ℝ ↦ δ ^ (-s))]
      exact setIntegral_congr_fun measurableSet_Ico fun τ _ ↦
        congrArg (· ^ (-s)) (hφ_ap τ).symm
    rw [hchg, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by linarith : -1 < -s)),
      Real.one_rpow, Real.zero_rpow (by linarith : -s + 1 ≠ 0), sub_zero]
    congr 1; ring
  have hIco_ge :
      (1 / 5 : ℝ) * (4 * Real.pi) ^ ((n : ℝ) / 2) / (1 - s) ≤
        ∫ τ in Set.Ico (t - 1) t, slice τ := by
    calc
      (1 / 5 : ℝ) * (4 * Real.pi) ^ ((n : ℝ) / 2) / (1 - s)
        = ∫ τ in Set.Ico (t - 1) t,
            ((1 / 5 : ℝ) * (4 * Real.pi) ^ ((n : ℝ) / 2)) * (t - τ) ^ (-s) := by
            rw [integral_const_mul, hrpow_eval]; ring
      _ ≤ ∫ τ in Set.Ico (t - 1) t, slice τ :=
          setIntegral_mono_on (hrpow_int.const_mul _)
            (hslice_int.mono_set Ico_subset_Iio_self) measurableSet_Ico hslice_eval
  have hC_pos : 0 < FractionalHeat.masterConst n s := FractionalHeat.masterConst_pos n hs₀ hs₁
  have h4pi_ne : (4 * Real.pi) ^ ((n : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have h1s_ne : 1 - s ≠ 0 := (sub_pos.mpr hs₁).ne'
  have hrec : Real.Gamma (1 - s) = -s * Real.Gamma (-s) := by
    simpa [sub_eq_add_neg, add_comm] using Real.Gamma_add_one (neg_ne_zero.mpr hs₀.ne')
  have hg_ne : |Real.Gamma (-s)| ≠ 0 :=
    (abs_pos.mpr fun h0 ↦ by
      have := Real.Gamma_pos_of_pos (sub_pos.mpr hs₁)
      rw [h0, mul_zero] at hrec; linarith).ne'
  rw [FractionalHeat.masterOperator_apply, finrank_euclideanSpace_fin]
  calc
    1 / (5 * (1 - s) * |Real.Gamma (-s)|)
      = FractionalHeat.masterConst n s *
          ((1 / 5 : ℝ) * (4 * Real.pi) ^ ((n : ℝ) / 2) / (1 - s)) := by
          rw [FractionalHeat.masterConst_apply]
          field_simp [h4pi_ne, h1s_ne, hg_ne]
    _ ≤ FractionalHeat.masterConst n s * ∫ τ in Set.Iio t, slice τ :=
        mul_le_mul_of_nonneg_left (hIco_ge.trans hmono_Ico) hC_pos.le

/-- Non-vacuity and intended-domain instantiation of `maximum_principle_bounded_domain`: for every
nonzero spatial dimension `n`, `s ∈ (0, 1)`, and `α > s`, there exists a smooth function `u` on
`ℝ^n × ℝ` that varies non-trivially in both space and time on `B_1(0) × (0, 1]`, satisfies every
regularity, growth, PDE subsolution, initial, and exterior hypothesis of
`maximum_principle_bounded_domain` on `Ω = B_1(0)` and `(t₁, t₂] = (0, 1]`, and hence satisfies
`u ≤ 0` on `B_1(0) × (0, 1]`. -/
theorem exists_strict_subsolution_bounded_cylinder {n : ℕ} [NeZero n] {s α : ℝ}
    (hs₀ : 0 < s) (hs₁ : s < 1) (hα : s < α) :
    let Ω : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
    ∃ u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ,
      (∃ x₁ ∈ Ω, ∃ x₂ ∈ Ω, u (x₁, 1 / 4) ≠ u (x₂, 1 / 4)) ∧
      (∃ x₀ ∈ Ω, u (x₀, 1 / 4) ≠ u (x₀, 3 / 4)) ∧
      ParabolicHolder.IsLocalParabolicHolder α (Ω ×ˢ Set.Ioc 0 1) u ∧
      FractionalHeat.MemSlowlyIncreasing s u ∧
      UpperSemicontinuousOn u (closure Ω ×ˢ Set.Icc 0 1) ∧
      (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 1, FractionalHeat.masterOperator s u (x, t) ≤ 0) ∧
      (∀ x : EuclideanSpace ℝ (Fin n), ∀ t ≤ 0, u (x, t) ≤ 0) ∧
      (∀ x ∈ Ωᶜ, ∀ t ∈ Set.Ioo 0 1, u (x, t) ≤ 0) ∧
      (∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 1, u (x, t) ≤ 0) := by
  intro Ω
  let E := EuclideanSpace ℝ (Fin n)
  obtain ⟨η, hη_smooth, _, hη_tsupp, hη_Icc, hη_one⟩ :=
    FractionalHeat.exists_smooth_spacetime_cutoff (E := E)
  let ψ : E × ℝ → ℝ := fun q ↦ η ((2 : ℝ) • q.1, 4 * (q.2 - 1 / 4))
  have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) ψ :=
    hη_smooth.comp ((contDiff_fst.const_smul (2 : ℝ)).prodMk
      (contDiff_const.mul (contDiff_snd.sub contDiff_const)))
  have hψ_supp_small : Function.support ψ ⊆ Metric.ball (0 : E) (1 / 2) ×ˢ Set.Ioo 0 (1 / 2) := by
    intro q hq
    have hmem : ((2 : ℝ) • q.1, 4 * (q.2 - 1 / 4)) ∈ Metric.ball (0 : E) 1 ×ˢ Set.Ioo (-1) 1 :=
      hη_tsupp (subset_tsupport _ hq)
    rw [mem_prod, Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg zero_le_two,
      mem_Ioo] at hmem
    exact ⟨Metric.mem_ball.mpr (by rw [dist_zero_right]; linarith [hmem.1]),
      ⟨by linarith [hmem.2.1], by linarith [hmem.2.2]⟩⟩
  have hψ_supp : Function.support ψ ⊆ Metric.ball (0 : E) 1 ×ˢ Set.Ioo (-1) 1 :=
    hψ_supp_small.trans (Set.prod_mono (Metric.ball_subset_ball (by norm_num))
      (Ioo_subset_Ioo (by norm_num) (by norm_num)))
  have hψ_zero_out : ∀ q : E × ℝ, q ∉ Metric.ball (0 : E) (1 / 2) ×ˢ Set.Ioo 0 (1 / 2) →
      ψ q = 0 := by
    intro q hq
    by_contra hne
    exact hq (hψ_supp_small (Function.mem_support.mpr hne))
  let K : Set (E × ℝ) := Metric.closedBall (0 : E) 1 ×ˢ Set.Icc (-1) 1
  have hK_comp : IsCompact K := (isCompact_closedBall (0 : E) 1).prod isCompact_Icc
  have hψ_ev_zero : ∀ p ∉ K, ψ =ᶠ[𝓝 p] 0 := fun p hp ↦ by
    filter_upwards [(isClosed_closedBall.prod isClosed_Icc).isOpen_compl.mem_nhds hp] with q hq
    by_contra hne
    exact hq ((Set.prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self)
      (hψ_supp (Function.mem_support.mpr hne)))
  have hcont1 : ContinuousOn (fun q : E × ℝ ↦ ‖iteratedFDeriv ℝ 1 ψ q‖) K :=
    ((hψ_smooth.iteratedFDeriv_right (m := (0 : ℕ∞)) (i := 1)
      (by simp)).continuous.norm).continuousOn
  have hcont2 : ContinuousOn (fun q : E × ℝ ↦ ‖iteratedFDeriv ℝ 2 ψ q‖) K :=
    ((hψ_smooth.iteratedFDeriv_right (m := (0 : ℕ∞)) (i := 2)
      (by simp)).continuous.norm).continuousOn
  have hK_ne : K.Nonempty := ⟨(0, 0), mem_ball_self zero_lt_one |> Metric.ball_subset_closedBall,
    ⟨by norm_num, by norm_num⟩⟩
  obtain ⟨q₁, _, hq₁⟩ := hK_comp.exists_isMaxOn hK_ne hcont1
  obtain ⟨q₂, _, hq₂⟩ := hK_comp.exists_isMaxOn hK_ne hcont2
  let Mt : ℝ := ‖iteratedFDeriv ℝ 1 ψ q₁‖
  let Mxx : ℝ := ‖iteratedFDeriv ℝ 2 ψ q₂‖
  have hMt_nn : 0 ≤ Mt := norm_nonneg _
  have hMxx_nn : 0 ≤ Mxx := norm_nonneg _
  have hbt : ∀ q : E × ℝ, |deriv (fun τ ↦ ψ (q.1, τ)) q.2| ≤ Mt := fun q ↦ by
    have hhd : HasDerivAt (fun τ : ℝ ↦ ψ (q.1, τ)) (fderiv ℝ ψ q ((0 : E), 1)) q.2 := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ (q.1, τ)) ((0 : E), 1) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      exact (hψ_smooth.differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt
        q.2 h1
    rw [hhd.deriv]
    have hle_fd : |fderiv ℝ ψ q ((0 : E), 1)| ≤ ‖iteratedFDeriv ℝ 1 ψ q‖ := by
      have hnorm1 : ‖((0 : E), (1 : ℝ))‖ = 1 := by simp [Prod.norm_def]
      have h1 : |fderiv ℝ ψ q ((0 : E), 1)| ≤ ‖fderiv ℝ ψ q‖ * ‖((0 : E), (1 : ℝ))‖ := by
        simpa [Real.norm_eq_abs] using ContinuousLinearMap.le_opNorm (fderiv ℝ ψ q) ((0 : E), 1)
      have h2 : ‖fderiv ℝ ψ q‖ = ‖iteratedFDeriv ℝ 1 ψ q‖ := by
        have hc : continuousMultilinearCurryFin1 ℝ (E × ℝ) ℝ (iteratedFDeriv ℝ 1 ψ q) =
            fderiv ℝ ψ q := by
          apply ContinuousLinearMap.ext
          intro v
          simp [continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]
        rw [← hc, LinearIsometryEquiv.norm_map]
      rw [hnorm1, mul_one, h2] at h1
      exact h1
    by_cases hqK : q ∈ K
    · exact hle_fd.trans (hq₁ hqK)
    · have hz : iteratedFDeriv ℝ 1 ψ q = 0 := by
        rw [(hψ_ev_zero q hqK).iteratedFDeriv ℝ 1 |>.eq_of_nhds, iteratedFDeriv_zero]
        rfl
      rw [hz, norm_zero] at hle_fd
      exact hle_fd.trans hMt_nn
  have hbxx : ∀ q : E × ℝ, ‖iteratedFDeriv ℝ 2 (fun y ↦ ψ (y, q.2)) q.1‖ ≤ Mxx := fun q ↦ by
    let inl := ContinuousLinearMap.inl ℝ E ℝ
    let ft : E × ℝ → ℝ := fun z ↦ ψ (z + ((0 : E), q.2))
    have hft : ContDiff ℝ (⊤ : ℕ∞) ft := hψ_smooth.comp (contDiff_id.add contDiff_const)
    have hcomp : iteratedFDeriv ℝ 2 (fun y : E ↦ ψ (y, q.2)) q.1 =
        (iteratedFDeriv ℝ 2 ψ q).compContinuousLinearMap (fun _ ↦ inl) := by
      have hc := inl.iteratedFDeriv_comp_right hft q.1 (i := 2) (by simp)
      have hfun : ft ∘ inl = fun y : E ↦ ψ (y, q.2) := by funext y; simp [ft, inl]
      have hsh := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := ψ) 2 ((0 : E), q.2) (inl q.1)
      have hp_eq : inl q.1 + ((0 : E), q.2) = q := by ext <;> simp [inl]
      rw [hfun] at hc
      rw [hc, show iteratedFDeriv ℝ 2 ft (inl q.1) = iteratedFDeriv ℝ 2 ψ q by
        simpa [ft, hp_eq] using hsh]
    have hinl_le : ‖inl‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp [inl, Prod.norm_def]
    have hle2 : ‖iteratedFDeriv ℝ 2 (fun y ↦ ψ (y, q.2)) q.1‖ ≤ ‖iteratedFDeriv ℝ 2 ψ q‖ := by
      rw [hcomp]
      calc
        ‖(iteratedFDeriv ℝ 2 ψ q).compContinuousLinearMap (fun _ ↦ inl)‖
          ≤ ‖iteratedFDeriv ℝ 2 ψ q‖ * ∏ _ : Fin 2, ‖inl‖ :=
            ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _
        _ ≤ ‖iteratedFDeriv ℝ 2 ψ q‖ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [Fin.prod_univ_two]
            simpa only [mul_one] using mul_le_mul hinl_le hinl_le (norm_nonneg _) zero_le_one
        _ = ‖iteratedFDeriv ℝ 2 ψ q‖ := mul_one _
    by_cases hqK : q ∈ K
    · exact hle2.trans (hq₂ hqK)
    · have hz : iteratedFDeriv ℝ 2 ψ q = 0 := by
        rw [(hψ_ev_zero q hqK).iteratedFDeriv ℝ 2 |>.eq_of_nhds, iteratedFDeriv_zero]
        rfl
      rw [hz, norm_zero] at hle2
      exact hle2.trans hMxx_nn
  let Bψ : ℝ := FractionalHeat.cutoffBoundFactor n s * (1 + Mt + Mxx)
  have hBψ_pos : 0 < Bψ := mul_pos (FractionalHeat.cutoffBoundFactor_pos n hs₀ hs₁)
    (by linarith)
  have hψ_op_le : ∀ p : E × ℝ, |FractionalHeat.masterOperator s ψ p| ≤ Bψ := fun p ↦ by
    have hraw := FractionalHeat.abs_masterOperator_cutoff_le (E := E) hs₀ hs₁ hψ_smooth hψ_supp
      zero_le_one hMt_nn hMxx_nn
      (fun q ↦ abs_le.mpr ⟨by linarith [(hη_Icc ((2 : ℝ) • q.1, 4 * (q.2 - 1 / 4))).1],
        (hη_Icc _).2⟩)
      hbt hbxx p
    rwa [finrank_euclideanSpace_fin] at hraw
  let c₀ : ℝ := 1 / (5 * (1 - s) * |Real.Gamma (-s)|)
  have hc₀_pos : 0 < c₀ := by
    have hrec : Real.Gamma (1 - s) = -s * Real.Gamma (-s) := by
      simpa [sub_eq_add_neg, add_comm] using Real.Gamma_add_one (neg_ne_zero.mpr hs₀.ne')
    have hg_pos : 0 < |Real.Gamma (-s)| :=
      abs_pos.mpr fun h0 ↦ by
        have := Real.Gamma_pos_of_pos (sub_pos.mpr hs₁)
        rw [h0, mul_zero] at hrec; linarith
    have h1s : 0 < 1 - s := sub_pos.mpr hs₁
    positivity
  let ε : ℝ := min (1 / 4) (c₀ / Bψ)
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos hc₀_pos hBψ_pos)
  let base : E × ℝ → ℝ := fun q ↦ -Real.arctan q.2 - 2
  let u : E × ℝ → ℝ := base + ε • ψ
  have hu_smooth : ContDiff ℝ (⊤ : ℕ∞) u :=
    ((Real.contDiff_arctan.comp contDiff_snd).neg.sub contDiff_const).add
      (contDiff_const.smul hψ_smooth)
  have hbase_slow : FractionalHeat.MemSlowlyIncreasing s base :=
    FractionalHeat.MemSlowlyIncreasing.of_bounded hs₀
      ((Real.continuous_arctan.comp continuous_snd).neg.sub continuous_const).aestronglyMeasurable
      (M := 4) fun q ↦ by
        have h1 := Real.neg_pi_div_two_lt_arctan q.2
        have h2 := Real.arctan_lt_pi_div_two q.2
        have hpi := Real.pi_lt_four
        exact abs_le.mpr ⟨by dsimp only [base]; linarith, by dsimp only [base]; linarith⟩
  have hψ_slow : FractionalHeat.MemSlowlyIncreasing s ψ :=
    FractionalHeat.MemSlowlyIncreasing.of_hasCompactSupport hψ_smooth.continuous
      (HasCompactSupport.of_support_subset_isCompact hK_comp
        (hψ_supp.trans (Set.prod_mono Metric.ball_subset_closedBall Ioo_subset_Icc_self)))
  have hu_slow : FractionalHeat.MemSlowlyIncreasing s u := hbase_slow.add (hψ_slow.smul ε)
  have hu_loc : ParabolicHolder.IsLocalParabolicHolder α (Ω ×ˢ Set.Ioc 0 1) u :=
    ParabolicHolder.IsLocalParabolicHolder.of_contDiff_cylinder_Ioc (hs₀.trans hα)
      Metric.isOpen_ball hu_smooth
  have hu_usc : UpperSemicontinuousOn u (closure Ω ×ˢ Set.Icc 0 1) :=
    hu_smooth.continuous.continuousOn.upperSemicontinuousOn
  have hpde : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 1, FractionalHeat.masterOperator s u (x, t) ≤ 0 := by
    intro x hx t ht
    have hbase_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ base :=
      ParabolicHolder.IsLocalParabolicHolder.of_contDiff (hs₀.trans hα)
        ((Real.contDiff_arctan.comp contDiff_snd).neg.sub contDiff_const)
    have hψ_loc : ParabolicHolder.IsLocalParabolicHolder α Set.univ (ε • ψ) :=
      ParabolicHolder.IsLocalParabolicHolder.of_contDiff (hs₀.trans hα)
        (contDiff_const.smul hψ_smooth)
    rw [FractionalHeat.masterOperator_add hs₀ hs₁ hα hbase_loc hbase_slow hψ_loc (hψ_slow.smul ε)
        (mem_univ (x, t)),
      FractionalHeat.masterOperator_smul]
    have hb_le : FractionalHeat.masterOperator s base (x, t) ≤ -c₀ := by
      simpa [base, c₀, neg_div] using
        masterOperator_neg_arctan_sub_two_le hs₀ hs₁ x ⟨ht.1.le, ht.2⟩
    have hψ_le : FractionalHeat.masterOperator s ψ (x, t) ≤ Bψ := (abs_le.mp (hψ_op_le (x, t))).2
    have hεB : ε * FractionalHeat.masterOperator s ψ (x, t) ≤ c₀ := calc
      ε * FractionalHeat.masterOperator s ψ (x, t) ≤ ε * Bψ :=
        mul_le_mul_of_nonneg_left hψ_le hε_pos.le
      _ ≤ (c₀ / Bψ) * Bψ := mul_le_mul_of_nonneg_right (min_le_right _ _) hBψ_pos.le
      _ = c₀ := div_mul_cancel₀ c₀ hBψ_pos.ne'
    linarith
  have hinit : ∀ x : E, ∀ t ≤ 0, u (x, t) ≤ 0 := fun x t ht ↦ by
    have h0 : ψ (x, t) = 0 := hψ_zero_out (x, t) fun h ↦ by linarith [h.2.1]
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have hpi := Real.pi_lt_four
    have hu_eq : u (x, t) = -Real.arctan t - 2 := by
      simp [u, base, h0]
    linarith
  have hext : ∀ x ∈ Ωᶜ, ∀ t ∈ Set.Ioo 0 1, u (x, t) ≤ 0 := fun x hx t _ ↦ by
    have h0 : ψ (x, t) = 0 := hψ_zero_out (x, t) fun h ↦
      hx (Metric.ball_subset_ball (by norm_num) h.1)
    have h1 := Real.neg_pi_div_two_lt_arctan t
    have hpi := Real.pi_lt_four
    have hu_eq : u (x, t) = -Real.arctan t - 2 := by
      simp [u, base, h0]
    linarith
  refine ⟨u, ?_, ?_, hu_loc, hu_slow, hu_usc, hpde, hinit, hext,
    maximum_principle_bounded_domain hs₀ hs₁ hα Metric.isOpen_ball Metric.isBounded_ball
      zero_lt_one hu_loc hu_slow hu_usc hpde hinit hext⟩
  · let x₂ : E := (3 / 4 : ℝ) • basisLast n
    have hx₁ : (0 : E) ∈ Ω := Metric.mem_ball_self zero_lt_one
    have hx₂ : x₂ ∈ Ω := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, norm_basisLast]
      norm_num
    refine ⟨0, hx₁, x₂, hx₂, ?_⟩
    have hψ₁ : ψ (0, 1 / 4) = 1 := by
      have hm : ((2 : ℝ) • (0 : E), 4 * ((1 / 4 : ℝ) - 1 / 4)) ∈
          Metric.ball (0 : E) (1 / 2) ×ˢ Set.Ioo (-1 / 2) (1 / 2) := by
        simp [Metric.mem_ball]
        norm_num
      exact hη_one _ hm
    have hψ₂ : ψ (x₂, 1 / 4) = 0 := hψ_zero_out (x₂, 1 / 4) fun h ↦ by
      have hn : ‖x₂‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_zero_right] using h.1
      have hnx₂ : ‖x₂‖ = 3 / 4 := by
        rw [show x₂ = (3 / 4 : ℝ) • basisLast n from rfl, norm_smul, norm_basisLast]
        norm_num
      linarith
    intro heq
    simp only [u, base, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hψ₁, hψ₂, mul_one,
      mul_zero, add_zero] at heq
    linarith
  · refine ⟨0, Metric.mem_ball_self zero_lt_one, ?_⟩
    have hψ₁ : ψ (0, 1 / 4) = 1 := by
      have hm : ((2 : ℝ) • (0 : E), 4 * ((1 / 4 : ℝ) - 1 / 4)) ∈
          Metric.ball (0 : E) (1 / 2) ×ˢ Set.Ioo (-1 / 2) (1 / 2) := by
        simp [Metric.mem_ball]
        norm_num
      exact hη_one _ hm
    have hψ₂ : ψ (0, 3 / 4) = 0 := hψ_zero_out (0, 3 / 4) fun h ↦ by
      linarith [h.2.2]
    have harctan : Real.arctan (1 / 4 : ℝ) < Real.arctan (3 / 4 : ℝ) :=
      Real.arctan_lt_arctan_iff.mpr (by norm_num)
    intro heq
    simp only [u, base, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hψ₁, hψ₂, mul_one,
      mul_zero, add_zero] at heq
    linarith

end

end Papers.arxiv_2304_07888
