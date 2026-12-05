module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nomvelo Karabo Sibisi, "Stable Densities, Fractional Integrals and the Mittag-Leffler Function",
arXiv:2304.00526v1 (2023), https://arxiv.org/abs/2304.00526v1. Original paper copyright (c) 2023
Nomvelo Karabo Sibisi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2304_00526.Defs

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Unilateral Laplace Transform Uniqueness and Differentiation

This module establishes unilateral Laplace transform uniqueness on $(0, \infty)$ for continuous
real-valued functions (both for nonnegative functions normalized at $s_0 = 1$ and for arbitrary
signed continuous functions with exponential integrability above any abscissa $s_0 > 0$), together
with differentiation under the Laplace integral for nonnegative functions. These results support
the Laplace-transform arguments across Sections 2, 3, and 5 of Nomvelo Karabo Sibisi, *Stable
Densities, Fractional Integrals and the Mittag-Leffler Function* (`arXiv:2304.00526v1`).

## Main declarations

- `eqOn_Ioi_of_laplace_eq_of_nonneg`: uniqueness on $(0, \infty)$ for continuous nonnegative
  functions whose unilateral Laplace transforms agree for all $s \ge 1$.
- `eqOn_Ioi_of_laplace_eq`: general uniqueness on $(0, \infty)$ for continuous real-valued
  functions (without sign restriction) whose unilateral Laplace transforms agree for all
  $s \ge s_0 > 0$.
- `hasDerivAt_laplace_of_nonneg`: integrability of $x \mapsto e^{-sx} x f(x)$ and differentiation
  under the integral sign $\frac{d}{ds} \int_0^\infty e^{-sx} f(x)\,dx = -\int_0^\infty e^{-sx} x
  f(x)\,dx$ for nonnegative $f$ and $s > 0$.

## Source correspondence

* `MittagLeffler-RL.tex`:
  - `\label{sec:CM}`, `\label{eq:LT}`: Laplace–Stieltjes and unilateral Laplace transforms of
    nonnegative distributions and densities (`eqOn_Ioi_of_laplace_eq_of_nonneg`).
  - `\label{sec:main}`: Laplace-transform identification of fractional integrals of stable
    densities and Prabhakar kernels (`eqOn_Ioi_of_laplace_eq`, `hasDerivAt_laplace_of_nonneg`).
  - `\label{sec:ID}`: differentiation of the unilateral Laplace transform in the characterization
    of infinitely divisible densities on $[0, \infty)$ (`hasDerivAt_laplace_of_nonneg`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_00526

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Real

private lemma measurable_indicator_Ioi_exp_neg_mul {f : ℝ → ℝ}
    (hf : ContinuousOn f (Ioi (0 : ℝ))) :
    Measurable ((Ioi (0 : ℝ)).indicator (fun y ↦ Real.exp (-y) * f y)) := by
  have hpw : Measurable
      (Set.piecewise (Ioi (0 : ℝ)) (fun y ↦ Real.exp (-y) * f y) (fun _ ↦ 0)) :=
    ((Real.continuous_exp.comp continuous_id.neg).continuousOn.mul hf).measurable_piecewise
      continuous_zero.continuousOn measurableSet_Ioi
  convert hpw using 1
  ext y
  by_cases hy : y ∈ Ioi (0 : ℝ) <;> simp [Set.piecewise, hy]

private lemma integrableOn_exp_neg_mul_of_le {u : ℝ → ℝ} {s₀ s : ℝ} (hs : s₀ ≤ s)
    (hu : IntegrableOn (fun y : ℝ ↦ Real.exp (-(s₀ * y)) * u y) (Ioi (0 : ℝ)) volume) :
    IntegrableOn (fun y : ℝ ↦ Real.exp (-(s * y)) * u y) (Ioi (0 : ℝ)) volume := by
  have heq : (fun y : ℝ ↦ Real.exp (-(s * y)) * u y) =
      fun y : ℝ ↦ Real.exp (-((s - s₀) * y)) * (Real.exp (-(s₀ * y)) * u y) := by
    ext y
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hmeas : AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (-(s * y)) * u y)
      (volume.restrict (Ioi (0 : ℝ))) := by
    rw [heq]
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg).aestronglyMeasurable.mul hu.aestronglyMeasurable
  refine Integrable.mono hu hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 0 < y)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg _)

/-- Uniqueness of the unilateral Laplace transform on $(0, \infty)$ for continuous nonnegative
functions: if $f, g$ are continuous and nonnegative on $(0, \infty)$, $y \mapsto e^{-y} f(y)$ and
$y \mapsto e^{-y} g(y)$ are integrable on $(0, \infty)$, and $\int_0^\infty e^{-sy} f(y)\,dy =
\int_0^\infty e^{-sy} g(y)\,dy$ for all $s \ge 1$, then $f = g$ on $(0, \infty)$. -/
theorem eqOn_Ioi_of_laplace_eq_of_nonneg {f g : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioi (0 : ℝ))) (hg_cont : ContinuousOn g (Ioi (0 : ℝ)))
    (hf_nn : ∀ y > 0, 0 ≤ f y) (hg_nn : ∀ y > 0, 0 ≤ g y)
    (hf_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-(1 * y)) * f y) (Ioi (0 : ℝ)) volume)
    (hg_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-(1 * y)) * g y) (Ioi (0 : ℝ)) volume)
    (hlap : ∀ s ≥ (1 : ℝ),
      ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * f y =
        ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * g y) :
    EqOn f g (Ioi (0 : ℝ)) := by
  let d₁ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun y ↦ Real.exp (-y) * f y)
  let d₂ : ℝ → ℝ := (Ioi (0 : ℝ)).indicator (fun y ↦ Real.exp (-y) * g y)
  have hd₁_meas : Measurable d₁ := measurable_indicator_Ioi_exp_neg_mul hf_cont
  have hd₂_meas : Measurable d₂ := measurable_indicator_Ioi_exp_neg_mul hg_cont
  have hd₁_nn : ∀ y, 0 ≤ d₁ y := fun y ↦ by
    by_cases hy : 0 < y
    · simp only [d₁, indicator_of_mem (mem_Ioi.mpr hy)]
      exact mul_nonneg (Real.exp_pos _).le (hf_nn y hy)
    · simp [d₁, indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from hy)]
  have hd₂_nn : ∀ y, 0 ≤ d₂ y := fun y ↦ by
    by_cases hy : 0 < y
    · simp only [d₂, indicator_of_mem (mem_Ioi.mpr hy)]
      exact mul_nonneg (Real.exp_pos _).le (hg_nn y hy)
    · simp [d₂, indicator_of_notMem (show y ∉ Ioi (0 : ℝ) from hy)]
  have hd₁_int : IntegrableOn d₁ (Ioi (0 : ℝ)) volume :=
    hf_int.congr_fun (fun y hy ↦ by simp [d₁, indicator_of_mem hy]) measurableSet_Ioi
  have hd₂_int : IntegrableOn d₂ (Ioi (0 : ℝ)) volume :=
    hg_int.congr_fun (fun y hy ↦ by simp [d₂, indicator_of_mem hy]) measurableSet_Ioi
  let ν₁ : Measure ℝ := volume.withDensity (fun y ↦ ENNReal.ofReal (d₁ y))
  let ν₂ : Measure ℝ := volume.withDensity (fun y ↦ ENNReal.ofReal (d₂ y))
  have hfin : ∀ {d : ℝ → ℝ}, (∀ y, 0 ≤ d y) → (∀ y ≤ 0, d y = 0) →
      IntegrableOn d (Ioi 0) volume →
      IsFiniteMeasure (volume.withDensity (fun y ↦ ENNReal.ofReal (d y))) := by
    intro d hd_nn hd_zero hd_int
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hsplit : ∫⁻ y, ENNReal.ofReal (d y) = ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (d y) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : 0 < y
      · simp [hy]
      · simp [hy, hd_zero y (not_lt.mp hy)]
    rw [hsplit, ← ofReal_integral_eq_lintegral_ofReal hd_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun y _ ↦ hd_nn y)]
    exact ENNReal.ofReal_lt_top
  have hd₁_zero : ∀ y ≤ 0, d₁ y = 0 := fun y hy ↦ indicator_of_notMem (not_lt.mpr hy) _
  have hd₂_zero : ∀ y ≤ 0, d₂ y = 0 := fun y hy ↦ indicator_of_notMem (not_lt.mpr hy) _
  have hfin₁ := hfin hd₁_nn hd₁_zero hd₁_int
  have hfin₂ := hfin hd₂_nn hd₂_zero hd₂_int
  have hIic : ∀ {d : ℝ → ℝ}, (∀ y ≤ 0, d y = 0) →
      (volume.withDensity (fun y ↦ ENNReal.ofReal (d y))) (Iic 0) = 0 := by
    intro d hd_zero
    rw [withDensity_apply _ measurableSet_Iic]
    refine (setLIntegral_congr_fun measurableSet_Iic (g := fun _ ↦ 0) fun y hy ↦ ?_).trans
      lintegral_zero
    simp [hd_zero y hy]
  have hν₁_Iic := hIic hd₁_zero
  have hν₂_Iic := hIic hd₂_zero
  have h_nnreal_eq : toNNRealMeasure ν₁ = toNNRealMeasure ν₂ := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun s hs ↦ ?_
    have hν₁_Iio : ν₁ (Iio 0) = 0 := measure_mono_null Iio_subset_Iic_self hν₁_Iic
    have hν₂_Iio : ν₂ (Iio 0) = 0 := measure_mono_null Iio_subset_Iic_self hν₂_Iic
    have h1 : ∫ x : ℝ≥0, Real.exp (-s * (x : ℝ)) ∂(toNNRealMeasure ν₁) =
        ∫ y, Real.exp (-(s * y)) ∂ν₁ := by
      simpa only [neg_mul, TauCeti.laplaceTransform_apply] using
        laplaceTransform_toNNRealMeasure hν₁_Iio s
    have h2 : ∫ x : ℝ≥0, Real.exp (-s * (x : ℝ)) ∂(toNNRealMeasure ν₂) =
        ∫ y, Real.exp (-(s * y)) ∂ν₂ := by
      simpa only [neg_mul, TauCeti.laplaceTransform_apply] using
        laplaceTransform_toNNRealMeasure hν₂_Iio s
    rw [h1, h2, integral_withDensity_ofReal_eq_setIntegral_Ioi hd₁_meas hd₁_nn hd₁_zero,
      integral_withDensity_ofReal_eq_setIntegral_Ioi hd₂_meas hd₂_nn hd₂_zero]
    have hs1 : 1 ≤ s + 1 := by linarith
    refine (setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_).trans
      ((hlap (s + 1) hs1).trans (setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_))
    · simp only [d₁, indicator_of_mem hy]
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
    · simp only [d₂, indicator_of_mem hy]
      rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hae_enn :
      (fun y ↦ ENNReal.ofReal (d₁ y)) =ᵐ[volume] fun y ↦ ENNReal.ofReal (d₂ y) := by
    refine (withDensity_eq_iff_of_sigmaFinite hd₁_meas.ennreal_ofReal.aemeasurable
      hd₂_meas.ennreal_ofReal.aemeasurable).mp ?_
    ext s hs
    have hIoi : ν₁ (s ∩ Ioi 0) = ν₂ (s ∩ Ioi 0) := by
      let S : Set ℝ≥0 := {x : ℝ≥0 | 0 < (x : ℝ) ∧ (x : ℝ) ∈ s}
      have hS_meas : MeasurableSet S :=
        (isOpen_lt continuous_const NNReal.continuous_coe).measurableSet.inter
          (hs.preimage NNReal.continuous_coe.measurable)
      have hpre : Real.toNNReal ⁻¹' S = s ∩ Ioi 0 := by
        ext y
        simp only [mem_preimage, mem_ofPred_eq, S, mem_inter_iff, mem_Ioi]
        constructor
        · rintro ⟨hy0, hys⟩
          have hypos : 0 < y := by
            by_contra hle
            rw [not_lt] at hle
            simp [Real.toNNReal_of_nonpos hle] at hy0
          rw [Real.coe_toNNReal y hypos.le] at hys
          exact ⟨hys, hypos⟩
        · rintro ⟨hys, hypos⟩
          rw [Real.coe_toNNReal y hypos.le]
          exact ⟨hypos, hys⟩
      have hm := congrArg (fun m : Measure ℝ≥0 ↦ m S) h_nnreal_eq
      rw [toNNRealMeasure_def, toNNRealMeasure_def,
        Measure.map_apply measurable_real_toNNReal hS_meas,
        Measure.map_apply measurable_real_toNNReal hS_meas, hpre] at hm
      exact hm
    have hsplit : ∀ (ν : Measure ℝ), ν (Iic 0) = 0 → ν s = ν (s ∩ Ioi 0) := fun ν hν0 ↦ by
      have hdisj : Disjoint (s ∩ Ioi 0) (s ∩ Iic 0) :=
        disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.2 h1.2
      have hunion : s = (s ∩ Ioi 0) ∪ (s ∩ Iic 0) := by
        ext y
        simp only [mem_union, mem_inter_iff, mem_Ioi, mem_Iic]
        exact ⟨fun hy ↦ (lt_or_ge 0 y).imp (fun h ↦ ⟨hy, h⟩) (fun h ↦ ⟨hy, h⟩),
          fun h ↦ h.elim And.left And.left⟩
      conv_lhs => rw [hunion]
      rw [measure_union hdisj (hs.inter measurableSet_Iic),
        measure_mono_null inter_subset_right hν0, add_zero]
    rw [hsplit ν₁ hν₁_Iic, hsplit ν₂ hν₂_Iic, hIoi]
  have hae_eq : f =ᵐ[volume.restrict (Ioi (0 : ℝ))] g := by
    filter_upwards [ae_restrict_of_ae hae_enn,
      ae_restrict_mem measurableSet_Ioi] with y hy hy_pos
    have hy1 := congrArg ENNReal.toReal hy
    simp only [d₁, d₂, indicator_of_mem hy_pos,
      ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (hf_nn y hy_pos)),
      ENNReal.toReal_ofReal (mul_nonneg (Real.exp_pos _).le (hg_nn y hy_pos))] at hy1
    exact mul_left_cancel₀ (Real.exp_pos (-y)).ne' hy1
  exact Measure.eqOn_open_of_ae_eq hae_eq isOpen_Ioi hf_cont hg_cont

/-- General uniqueness of the unilateral Laplace transform on $(0, \infty)$ for continuous
real-valued functions without sign restriction: if $f, g$ are continuous on $(0, \infty)$,
$y \mapsto e^{-s_0 y} f(y)$ and $y \mapsto e^{-s_0 y} g(y)$ are integrable on $(0, \infty)$ for
some $s_0 > 0$, and $\int_0^\infty e^{-sy} f(y)\,dy = \int_0^\infty e^{-sy} g(y)\,dy$ for all
$s \ge s_0$, then $f = g$ on $(0, \infty)$. -/
theorem eqOn_Ioi_of_laplace_eq {f g : ℝ → ℝ} {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hf_cont : ContinuousOn f (Ioi (0 : ℝ))) (hg_cont : ContinuousOn g (Ioi (0 : ℝ)))
    (hf_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-(s₀ * y)) * f y) (Ioi (0 : ℝ)) volume)
    (hg_int : IntegrableOn (fun y : ℝ ↦ Real.exp (-(s₀ * y)) * g y) (Ioi (0 : ℝ)) volume)
    (hlap : ∀ s ≥ s₀,
      ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * f y =
        ∫ y in Ioi (0 : ℝ), Real.exp (-(s * y)) * g y) :
    EqOn f g (Ioi (0 : ℝ)) := by
  let f₁ : ℝ → ℝ := fun y ↦ max (f y) 0 + max (-g y) 0
  let g₁ : ℝ → ℝ := fun y ↦ max (g y) 0 + max (-f y) 0
  have hbridge : ∀ {u v : ℝ → ℝ}, ContinuousOn u (Ioi (0 : ℝ)) → ContinuousOn v (Ioi (0 : ℝ)) →
      IntegrableOn (fun y : ℝ ↦ Real.exp (-(s₀ * y)) * u y) (Ioi (0 : ℝ)) volume →
      IntegrableOn (fun y : ℝ ↦ Real.exp (-(s₀ * y)) * v y) (Ioi (0 : ℝ)) volume →
      ContinuousOn (fun y ↦ max (u y) 0 + max (-v y) 0) (Ioi (0 : ℝ)) ∧
        IntegrableOn (fun y : ℝ ↦ Real.exp (-(s₀ * y)) * (max (u y) 0 + max (-v y) 0))
          (Ioi (0 : ℝ)) volume := by
    intro u v hu_c hv_c hu_i hv_i
    refine ⟨ContinuousOn.add
      (continuous_max.comp_continuousOn (hu_c.prodMk continuousOn_const))
      (continuous_max.comp_continuousOn (hv_c.neg.prodMk continuousOn_const)), ?_⟩
    refine IntegrableOn.congr_fun (hu_i.pos_part.add hv_i.neg_part) (fun y _ ↦ ?_)
      measurableSet_Ioi
    have hexp : 0 ≤ Real.exp (-(s₀ * y)) := (Real.exp_pos _).le
    rw [Pi.add_apply, mul_add, mul_max_of_nonneg _ _ hexp, mul_max_of_nonneg _ _ hexp,
      mul_zero, mul_neg]
  obtain ⟨hf₁_cont, hf₁_int⟩ := hbridge hf_cont hg_cont hf_int hg_int
  obtain ⟨hg₁_cont, hg₁_int⟩ := hbridge hg_cont hf_cont hg_int hf_int
  have hdiff : ∀ y, f₁ y - g₁ y = f y - g y := fun y ↦ by
    dsimp only [f₁, g₁]
    cases max_cases (f y) 0 <;> cases max_cases (-g y) 0 <;>
      cases max_cases (g y) 0 <;> cases max_cases (-f y) 0 <;> linarith
  let f₂ : ℝ → ℝ := fun u ↦ f₁ (u / s₀)
  let g₂ : ℝ → ℝ := fun u ↦ g₁ (u / s₀)
  have hsinv : 0 < s₀⁻¹ := inv_pos.mpr hs₀
  have hrescale_int : ∀ {h : ℝ → ℝ},
      IntegrableOn (fun y : ℝ ↦ Real.exp (-(s₀ * y)) * h y) (Ioi (0 : ℝ)) volume →
      IntegrableOn (fun u : ℝ ↦ Real.exp (-(1 * u)) * h (u / s₀)) (Ioi (0 : ℝ)) volume := by
    intro h hh
    have h1 := (integrableOn_Ioi_comp_mul_right_iff
      (fun y : ℝ ↦ Real.exp (-(s₀ * y)) * h y) 0 hsinv).mpr (by simpa using hh)
    refine h1.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    rw [div_eq_mul_inv, one_mul]
    dsimp only
    rw [mul_left_comm, mul_inv_cancel₀ hs₀.ne', mul_one]
  have hlap₂ : ∀ r ≥ (1 : ℝ),
      ∫ u in Ioi (0 : ℝ), Real.exp (-(r * u)) * f₂ u =
        ∫ u in Ioi (0 : ℝ), Real.exp (-(r * u)) * g₂ u := by
    intro r hr
    have hrs : s₀ ≤ r * s₀ := by nlinarith
    have hscale : ∀ h : ℝ → ℝ,
        ∫ u in Ioi (0 : ℝ), Real.exp (-(r * u)) * h (u / s₀) =
          s₀ * ∫ y in Ioi (0 : ℝ), Real.exp (-((r * s₀) * y)) * h y := by
      intro h
      have hch := integral_comp_mul_right_Ioi
        (fun y : ℝ ↦ Real.exp (-((r * s₀) * y)) * h y) 0 hsinv
      simp only [zero_mul, inv_inv, smul_eq_mul] at hch
      rw [← hch]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
      rw [div_eq_mul_inv, mul_assoc r s₀ (u * s₀⁻¹), mul_left_comm s₀ u s₀⁻¹,
        mul_inv_cancel₀ hs₀.ne', mul_one]
    change ∫ u in Ioi (0 : ℝ), Real.exp (-(r * u)) * f₁ (u / s₀) =
      ∫ u in Ioi (0 : ℝ), Real.exp (-(r * u)) * g₁ (u / s₀)
    rw [hscale f₁, hscale g₁]
    congr 1
    have hsub :
        (∫ y in Ioi (0 : ℝ), Real.exp (-((r * s₀) * y)) * f₁ y) -
          ∫ y in Ioi (0 : ℝ), Real.exp (-((r * s₀) * y)) * g₁ y =
        (∫ y in Ioi (0 : ℝ), Real.exp (-((r * s₀) * y)) * f y) -
          ∫ y in Ioi (0 : ℝ), Real.exp (-((r * s₀) * y)) * g y := by
      rw [← integral_sub (integrableOn_exp_neg_mul_of_le hrs hf₁_int)
          (integrableOn_exp_neg_mul_of_le hrs hg₁_int),
        ← integral_sub (integrableOn_exp_neg_mul_of_le hrs hf_int)
          (integrableOn_exp_neg_mul_of_le hrs hg_int)]
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      calc Real.exp (-((r * s₀) * y)) * f₁ y - Real.exp (-((r * s₀) * y)) * g₁ y
          = Real.exp (-((r * s₀) * y)) * (f₁ y - g₁ y) := by ring
        _ = Real.exp (-((r * s₀) * y)) * (f y - g y) := by rw [hdiff y]
        _ = Real.exp (-((r * s₀) * y)) * f y - Real.exp (-((r * s₀) * y)) * g y := by ring
    exact sub_eq_zero.mp (hsub.trans (sub_eq_zero.mpr (hlap (r * s₀) hrs)))
  have heq₂ : EqOn f₂ g₂ (Ioi (0 : ℝ)) :=
    eqOn_Ioi_of_laplace_eq_of_nonneg
      (ContinuousOn.comp hf₁_cont (continuous_id.div_const s₀).continuousOn
        fun _ hu ↦ div_pos hu hs₀)
      (ContinuousOn.comp hg₁_cont (continuous_id.div_const s₀).continuousOn
        fun _ hu ↦ div_pos hu hs₀)
      (fun _ _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _))
      (fun _ _ ↦ add_nonneg (le_max_right _ _) (le_max_right _ _))
      (hrescale_int hf₁_int) (hrescale_int hg₁_int) hlap₂
  intro x (hx : 0 < x)
  have hx' := heq₂ (show s₀ * x ∈ Ioi (0 : ℝ) from mul_pos hs₀ hx)
  dsimp only [f₂, g₂] at hx'
  rw [mul_div_cancel_left₀ x hs₀.ne'] at hx'
  exact sub_eq_zero.mp ((hdiff x).symm.trans (sub_eq_zero.mpr hx'))

/-- Differentiation under the Laplace integral for a nonnegative function on $(0, \infty)$:
if $f(x) \ge 0$ for $x > 0$ and $x \mapsto e^{-sx} f(x)$ is integrable on $(0, \infty)$ for every
$s > 0$, then at each $s > 0$ both $x \mapsto e^{-sx} (x f(x))$ is integrable on $(0, \infty)$ and
$\frac{d}{ds} \int_0^\infty e^{-sx} f(x)\,dx = -\int_0^\infty e^{-sx} x f(x)\,dx$. -/
theorem hasDerivAt_laplace_of_nonneg {f : ℝ → ℝ} (hf_nn : ∀ x > 0, 0 ≤ f x)
    (hf_int : ∀ s > 0, IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * f x) (Ioi (0 : ℝ)) volume)
    {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (-(s * x)) * (x * f x)) (Ioi (0 : ℝ)) volume ∧
      HasDerivAt (fun u : ℝ ↦ ∫ x in Ioi (0 : ℝ), Real.exp (-(u * x)) * f x)
        (-(∫ x in Ioi (0 : ℝ), Real.exp (-(s * x)) * (x * f x))) s := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun u x ↦ Real.exp (-(u * x)) * f x
  let F' : ℝ → ℝ → ℝ := fun u x ↦ -(Real.exp (-(u * x)) * (x * f x))
  let bound : ℝ → ℝ := fun x ↦ (4 / s) * (Real.exp (-(s / 2 * x)) * f x)
  have hball : Metric.ball s (s / 4) ∈ 𝓝 s := Metric.ball_mem_nhds s (by positivity)
  have hF_meas : ∀ᶠ u in 𝓝 s, AEStronglyMeasurable (F u) μ := by
    filter_upwards [hball] with u hu
    have hu_pos : 0 < u := by
      have hdist := abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp hu)
      linarith
    exact (hf_int u hu_pos).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    have heq : F' s = fun x ↦ (-x) * (Real.exp (-(s * x)) * f x) := by
      ext x; dsimp only [F']; ring
    rw [heq]
    exact (continuous_id.neg).aestronglyMeasurable.mul (hf_int s hs).aestronglyMeasurable
  have hbound_int : Integrable bound μ := (hf_int (s / 2) (by positivity)).const_mul (4 / s)
  have h_bound : ∀ᵐ x ∂μ, ∀ u ∈ Metric.ball s (s / 4), ‖F' u x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x (hx : 0 < x) u hu
    have hu_ge : 3 * s / 4 ≤ u := by
      have hdist := abs_lt.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp hu)
      linarith
    have hfx : 0 ≤ f x := hf_nn x hx
    have hnn : 0 ≤ Real.exp (-(u * x)) * (x * f x) := by positivity
    dsimp only [F', bound]
    rw [norm_neg, Real.norm_of_nonneg hnn]
    have hlin : s / 4 * x ≤ Real.exp (s / 4 * x) := by linarith [Real.add_one_le_exp (s / 4 * x)]
    have hx_le : x * Real.exp (-(s / 4 * x)) ≤ 4 / s := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      calc x = (4 / s) * (s / 4 * x) := by field_simp [hs.ne']
        _ ≤ (4 / s) * Real.exp (s / 4 * x) := mul_le_mul_of_nonneg_left hlin (by positivity)
    have hexp_le :
        Real.exp (-(u * x)) ≤ Real.exp (-(s / 4 * x)) * Real.exp (-(s / 2 * x)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith)
    calc Real.exp (-(u * x)) * (x * f x)
        ≤ (Real.exp (-(s / 4 * x)) * Real.exp (-(s / 2 * x))) * (x * f x) :=
          mul_le_mul_of_nonneg_right hexp_le (by positivity)
      _ = (x * Real.exp (-(s / 4 * x))) * (Real.exp (-(s / 2 * x)) * f x) := by ring
      _ ≤ (4 / s) * (Real.exp (-(s / 2 * x)) * f x) :=
          mul_le_mul_of_nonneg_right hx_le (by positivity)
  have h_diff : ∀ᵐ x ∂μ, ∀ u ∈ Metric.ball s (s / 4), HasDerivAt (F · x) (F' u x) u := by
    filter_upwards with x u _
    have hd1 : HasDerivAt (fun w : ℝ ↦ -(w * x)) (-x) u :=
      ((hasDerivAt_id u).mul_const x).neg.congr_deriv (by simp)
    have hd2 : HasDerivAt (fun w : ℝ ↦ Real.exp (-(w * x)) * f x)
        ((Real.exp (-(u * x)) * -x) * f x) u := (hd1.exp).mul_const (f x)
    refine hd2.congr_deriv ?_
    dsimp only [F']; ring
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hF_meas (hf_int s hs)
    hF'_meas h_bound hbound_int h_diff
  refine ⟨?_, ?_⟩
  · refine hres.1.neg.congr (ae_of_all _ fun x ↦ ?_)
    simp [F']
  · exact hres.2.congr_deriv (by rw [← integral_neg])

end Papers.arxiv_2304_00526
