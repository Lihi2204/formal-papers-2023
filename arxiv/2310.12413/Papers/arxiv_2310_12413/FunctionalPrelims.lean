module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zengle Zhang, Jiazu Zhou, "An affine
   isoperimetric inequality for log-concave functions", arXiv:2310.12413,
   https://arxiv.org/abs/2310.12413, DOI: https://doi.org/10.1016/j.aam.2025.102956. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12413.Defs

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices
import TauCeti.MeasureTheory.Measure.PiWithDensity

/-!
# Surface-Area Moment Identities and Positivity of the First Variation

This module establishes the analytical properties of the surface area measure
$\mu_f = (\nabla \varphi)_\# (e^{-\varphi(x)} \, \mathrm{d}x)$ and the first variation
$\delta J(f, f) = \int_{\mathbb{R}^n} \varphi^*(x) \, \mathrm{d}\mu_f(x)$ stated in Section 2.2 of
Zengle Zhang and Jiazu Zhou, *An affine isoperimetric inequality for log-concave functions*
(`arXiv:2310.12413`):

- **First-moment integrability and vanishing barycenter of $\mu_f$ (`L309`)**:
  `integrable_norm_surfaceAreaMeasure`, `integral_id_surfaceAreaMeasure_eq_zero`, proved via
  orthogonal line-slice Fubini decomposition (`TauCeti.lintegral_eq_lintegral_lintegral_line`) and
  the fundamental theorem of calculus for monotone right derivatives of 1D convex slices.
- **Integrability of $\varphi^*$ under $\mu_f$ and strict positivity $0 < \delta J(f, f)$
  (`L313`)**:
  `legendreTransform_zero_nonneg_of_pos_ne_zero`, `integrable_legendreTransform_surfaceAreaMeasure`,
  and `firstVariation_self_pos`, proved via radial-dilation difference quotients and Fatou's lemma.

## Main declarations

- `Papers.arxiv_2310_12413.integrable_norm_surfaceAreaMeasure`
- `Papers.arxiv_2310_12413.integral_id_surfaceAreaMeasure_eq_zero`
- `Papers.arxiv_2310_12413.legendreTransform_zero_nonneg_of_pos_ne_zero`
- `Papers.arxiv_2310_12413.integrable_legendreTransform_surfaceAreaMeasure`
- `Papers.arxiv_2310_12413.firstVariation_self_pos`

## Source correspondence

Corresponds to `Functional-LYZ-Inequality.tex` (`arXiv:2310.12413`), Section 2.2:

- `L308--309` (barycenter of $\mu_f$ at the origin): `integrable_norm_surfaceAreaMeasure`,
  `integral_id_surfaceAreaMeasure_eq_zero`.
- `\label{definition of the first variation}` (`L310--314`, $0 < \delta J(f, f)$ when
  $\varphi^*(x) > 0$ for $x \neq 0$): `integrable_legendreTransform_surfaceAreaMeasure`,
  `firstVariation_self_pos`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_12413

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped BigOperators ENNReal InnerProductSpace Pointwise RealInnerProductSpace Topology

/-! ### 1. Exponential-norm integrability on finite-dimensional Euclidean spaces -/

private lemma integrable_exp_neg_mul_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {c : ℝ} (hc : 0 < c) :
    Integrable (fun x : E ↦ Real.exp (-c * ‖x‖)) volume := by
  let d := Module.finrank ℝ E
  let iso : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ E).repr
  suffices hEuc : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖z‖)) volume by
    simpa [Function.comp_def, LinearIsometryEquiv.norm_map] using
      iso.measurePreserving.integrable_comp_of_integrable hEuc
  rcases Nat.eq_zero_or_pos d with hd0 | hd_pos
  · have : Subsingleton (EuclideanSpace ℝ (Fin d)) := by rw [hd0]; infer_instance
    exact (Real.continuous_exp.comp
      (continuous_const.mul continuous_norm)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  · set c' : ℝ := c / Real.sqrt (d : ℝ)
    have hd_real : 0 < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hsqrt_pos : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_real
    have hc'_pos : 0 < c' := div_pos hc hsqrt_pos
    have h1d : Integrable (fun s : ℝ ↦ Real.exp (-c' * |s|)) volume := by
      have h_half : IntegrableOn (fun s : ℝ ↦ Real.exp (-c' * s)) (Ioi 0) volume :=
        integrableOn_exp_mul_Ioi (neg_neg_of_pos hc'_pos) 0
      have h_pos : IntegrableOn (fun s : ℝ ↦ Real.exp (-c' * |s|)) (Ioi 0) volume :=
        h_half.congr_fun (fun s hs ↦ by rw [abs_of_pos hs]) measurableSet_Ioi
      have h_neg : IntegrableOn (fun s : ℝ ↦ Real.exp (-c' * |s|)) (Iic 0) volume := by
        have h1 : IntegrableOn (fun s : ℝ ↦ Real.exp (-c' * |s|)) (Neg.neg ⁻¹' Ioi 0) volume := by
          simpa [abs_neg] using h_pos.comp_neg
        have hsub : Iio (0 : ℝ) = Neg.neg ⁻¹' Ioi (0 : ℝ) := by ext s; simp
        rw [← hsub] at h1
        exact h1.congr_set_ae Iio_ae_eq_Iic.symm
      have h_union := h_neg.union h_pos
      rw [Iic_union_Ioi] at h_union
      exact integrableOn_univ.mp h_union
    let ν : Measure ℝ := volume.withDensity fun s ↦ ENNReal.ofReal (Real.exp (-c' * |s|))
    have hν_meas : Measurable fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-c' * |s|)) :=
      Measurable.ennreal_ofReal
        (Real.measurable_exp.comp (measurable_const.mul continuous_abs.measurable))
    have : IsFiniteMeasure ν := by
      refine ⟨?_⟩
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal h1d (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
      exact ENNReal.ofReal_lt_top
    have hpi_fin :
        (∫⁻ y : Fin d → ℝ, ∏ i : Fin d, ENNReal.ofReal (Real.exp (-c' * |y i|))) < ⊤ := by
      have hdens := TauCeti.pi_withDensity (ι := Fin d) (fun _ ↦ (volume : Measure ℝ))
        (fun _ ↦ hν_meas)
      have huniv : (Measure.pi fun _ : Fin d ↦ ν) Set.univ < ⊤ := measure_lt_top _ _
      rw [hdens, ← volume_pi, withDensity_apply _ MeasurableSet.univ,
        Measure.restrict_univ] at huniv
      exact huniv
    have heuc_fin :
        (∫⁻ z : EuclideanSpace ℝ (Fin d),
          ∏ i : Fin d, ENNReal.ofReal (Real.exp (-c' * |z i|))) < ⊤ := by
      have hmp := (PiLp.volume_preserving_toLp (Fin d)).lintegral_comp
        (f := fun z : EuclideanSpace ℝ (Fin d) ↦
          ∏ i : Fin d, ENNReal.ofReal (Real.exp (-c' * |z i|)))
        (Finset.measurable_prod _ fun i _ ↦
          hν_meas.comp
            (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.measurable)
      exact (hmp.symm ▸ hpi_fin)
    refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_norm)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).mpr ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun z ↦ ?_) heuc_fin
    have hcs : (∑ i : Fin d, |z i|) ^ 2 ≤ (d : ℝ) * ‖z‖ ^ 2 := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin d ↦ (1 : ℝ))
        (fun i ↦ |z i|)
      simpa [EuclideanSpace.norm_sq_eq] using h1
    have hl1_le : ∑ i : Fin d, |z i| ≤ Real.sqrt (d : ℝ) * ‖z‖ := by
      have hsq : (∑ i : Fin d, |z i|) ^ 2 ≤ (Real.sqrt (d : ℝ) * ‖z‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hd_real.le]
        exact hcs
      exact le_of_sq_le_sq hsq (mul_nonneg hsqrt_pos.le (norm_nonneg z))
    have hexp_le : Real.exp (-c * ‖z‖) ≤ ∏ i : Fin d, Real.exp (-c' * |z i|) := by
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      have hsum : ∑ i : Fin d, (-c' * |z i|) = -c' * ∑ i : Fin d, |z i| := by
        rw [Finset.mul_sum]
      rw [hsum]
      have hmul := mul_le_mul_of_nonneg_left hl1_le hc'_pos.le
      have hcancel : c' * (Real.sqrt (d : ℝ) * ‖z‖) = c * ‖z‖ := by
        dsimp [c']
        field_simp [hsqrt_pos.ne']
      linarith
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ (Real.exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal hexp_le

/-! ### 2. 1D convex slice derivative integrals and lifting to $\mathbb{R}^n$ -/

private lemma one_dim_convex_deriv_exp {g : ℝ → ℝ} (hg : ConvexOn ℝ Set.univ g)
    {a b : ℝ} (ha : 0 < a) (hcoer : ∀ t : ℝ, a * |t| - b ≤ g t) :
    let gR : ℝ → ℝ := fun t ↦ derivWithin g (Ioi t) t
    Integrable (fun t ↦ |gR t| * Real.exp (-g t)) volume ∧
      (∫⁻ t, ENNReal.ofReal (|gR t| * Real.exp (-g t))) ≤
        ENNReal.ofReal (2 * Real.exp b) ∧
      (∫ t, gR t * Real.exp (-g t) = 0) := by
  intro gR
  have hg_cont : Continuous g := by
    have hc := hg.continuousOn_interior
    rwa [interior_univ, continuousOn_univ] at hc
  have hgR_mono : Monotone gR := fun _ _ hst ↦ hg.monotoneOn_rightDeriv (by simp) (by simp) hst
  have hgR_deriv : ∀ t : ℝ, HasDerivWithinAt g (gR t) (Ioi t) t :=
    fun t ↦ hg.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
  let R₀ : ℝ := (|g 0| + |b| + 1) / a
  have hR₀_pos : 0 < R₀ := by positivity
  obtain ⟨t₀, _, ht₀_min_ball⟩ := (isCompact_Icc (a := -R₀) (b := R₀)).exists_isMinOn
    ⟨0, by constructor <;> linarith⟩ hg_cont.continuousOn
  have ht₀_min : ∀ t : ℝ, g t₀ ≤ g t := by
    intro t
    by_cases ht : t ∈ Icc (-R₀) R₀
    · exact ht₀_min_ball ht
    · have hgt : R₀ < |t| := by
        rw [mem_Icc, not_and_or] at ht
        rcases ht with h1 | h2 <;> push Not at *
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have h1 : g t₀ ≤ g 0 := ht₀_min_ball ⟨by linarith, by linarith⟩
      have h2 : a * R₀ - b < a * |t| - b := by nlinarith
      have h3 : g 0 < a * R₀ - b := by
        dsimp [R₀]
        rw [mul_div_cancel₀ _ ha.ne']
        linarith [le_abs_self (g 0), le_abs_self b]
      linarith [hcoer t]
  have hexp_t₀_le : Real.exp (-g t₀) ≤ Real.exp b :=
    Real.exp_le_exp.mpr (by linarith [hcoer t₀, abs_nonneg t₀, mul_nonneg ha.le (abs_nonneg t₀)])
  have hgR_nonneg : ∀ t : ℝ, t₀ ≤ t → 0 ≤ gR t := by
    intro t htt₀
    have h0 : 0 ≤ gR t₀ := by
      rw [show gR t₀ = derivWithin g (Ioi t₀) t₀ from rfl,
        hg.rightDeriv_eq_sInf_slope_of_mem_interior (by simp)]
      refine le_csInf ⟨slope g t₀ (t₀ + 1), t₀ + 1, ⟨trivial, by linarith⟩, rfl⟩ ?_
      rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
      rw [slope_def_field]
      exact div_nonneg (sub_nonneg.mpr (ht₀_min y)) (sub_pos.mpr hy).le
    exact h0.trans (hgR_mono htt₀)
  have hgR_nonpos : ∀ t : ℝ, t < t₀ → gR t ≤ 0 := by
    intro t htt₀
    have hle := hg.rightDeriv_le_slope_of_mem_interior (x := t) (y := t₀) (by simp) trivial htt₀
    rw [slope_def_field] at hle
    exact hle.trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht₀_min t))
      (sub_pos.mpr htt₀).le)
  have hF_deriv : ∀ t : ℝ,
      HasDerivWithinAt (fun s ↦ -Real.exp (-g s)) (gR t * Real.exp (-g t)) (Ioi t) t := by
    intro t
    have h1 := ((hgR_deriv t).neg.exp).neg
    convert h1 using 1
    simp only [Pi.neg_apply]
    ring
  have hF_cont : Continuous (fun s ↦ -Real.exp (-g s)) :=
    (Real.continuous_exp.comp hg_cont.neg).neg
  have hgR_int_Icc : ∀ u v : ℝ, IntegrableOn (fun t ↦ gR t * Real.exp (-g t)) (Icc u v) volume :=
    fun u v ↦ (hgR_mono.locallyIntegrable.integrableOn_isCompact isCompact_Icc).mul_continuousOn
      (Real.continuous_exp.comp hg_cont.neg).continuousOn isCompact_Icc
  have hgR_ivl : ∀ u v : ℝ, IntervalIntegrable (fun t ↦ gR t * Real.exp (-g t)) volume u v := by
    intro u v
    rw [intervalIntegrable_iff]
    exact (hgR_int_Icc (min u v) (max u v)).mono_set Ioc_subset_Icc_self
  have hmeas_abs : Measurable (fun t ↦ |gR t| * Real.exp (-g t)) :=
    (continuous_abs.measurable.comp hgR_mono.measurable).mul
      (Real.continuous_exp.comp hg_cont.neg).measurable
  have hlint_R : ∀ R : ℝ, |t₀| + 1 ≤ R →
      (∫⁻ t in Ioc (-R) R, ENNReal.ofReal (|gR t| * Real.exp (-g t))) ≤
        ENNReal.ofReal (2 * Real.exp b) := by
    intro R hR
    have ht₀_L : -R < t₀ := by linarith [neg_abs_le t₀]
    have ht₀_R : t₀ < R := by linarith [le_abs_self t₀]
    have hsplit : Ioc (-R) R = Ioc (-R) t₀ ∪ Ioc t₀ R :=
      (Ioc_union_Ioc_eq_Ioc ht₀_L.le ht₀_R.le).symm
    rw [hsplit, lintegral_union measurableSet_Ioc (Ioc_disjoint_Ioc_of_le le_rfl)]
    have h_int_abs : IntegrableOn (fun t ↦ |gR t| * Real.exp (-g t)) (Icc (-R) R) volume :=
      (hgR_int_Icc (-R) R).norm.congr
        (ae_of_all _ fun t ↦ by simp [abs_of_pos (Real.exp_pos _)])
    have hleft : (∫⁻ t in Ioc (-R) t₀, ENNReal.ofReal (|gR t| * Real.exp (-g t))) ≤
        ENNReal.ofReal (Real.exp b) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (h_int_abs.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht₀_R.le)))
        (ae_of_all _ fun _ ↦ by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcongr : ∫ t in Ioc (-R) t₀, |gR t| * Real.exp (-g t) =
          ∫ t in (-R)..t₀, -(gR t * Real.exp (-g t)) := by
        rw [intervalIntegral.integral_of_le ht₀_L.le, integral_Ioc_eq_integral_Ioo,
          integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
        rw [abs_of_nonpos (hgR_nonpos t ht.2), neg_mul]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht₀_L.le
        hF_cont.neg.continuousOn (fun t _ ↦ (hF_deriv t).neg) (hgR_ivl (-R) t₀).neg
      simp only [Pi.neg_apply, neg_neg] at hftc
      rw [hcongr, hftc]
      linarith [Real.exp_pos (-g (-R)), hexp_t₀_le]
    have hright : (∫⁻ t in Ioc t₀ R, ENNReal.ofReal (|gR t| * Real.exp (-g t))) ≤
        ENNReal.ofReal (Real.exp b) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (h_int_abs.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht₀_L.le)))
        (ae_of_all _ fun _ ↦ by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcongr : ∫ t in Ioc t₀ R, |gR t| * Real.exp (-g t) =
          ∫ t in t₀..R, gR t * Real.exp (-g t) := by
        rw [intervalIntegral.integral_of_le ht₀_R.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        rw [abs_of_nonneg (hgR_nonneg t ht.1.le)]
      have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht₀_R.le
        hF_cont.continuousOn (fun t _ ↦ hF_deriv t) (hgR_ivl t₀ R)
      rw [hcongr, hftc]
      linarith [Real.exp_pos (-g R), hexp_t₀_le]
    calc (∫⁻ t in Ioc (-R) t₀, ENNReal.ofReal (|gR t| * Real.exp (-g t))) +
          (∫⁻ t in Ioc t₀ R, ENNReal.ofReal (|gR t| * Real.exp (-g t)))
        ≤ ENNReal.ofReal (Real.exp b) + ENNReal.ofReal (Real.exp b) := add_le_add hleft hright
      _ = ENNReal.ofReal (2 * Real.exp b) := by
          rw [← ENNReal.ofReal_add (Real.exp_pos b).le (Real.exp_pos b).le, two_mul]
  have hlint_univ : (∫⁻ t, ENNReal.ofReal (|gR t| * Real.exp (-g t))) ≤
      ENNReal.ofReal (2 * Real.exp b) := by
    let seq : ℕ → ℝ → ℝ≥0∞ := fun k ↦
      (Ioc (-((k : ℝ) + |t₀| + 1)) ((k : ℝ) + |t₀| + 1)).indicator
        (fun t ↦ ENNReal.ofReal (|gR t| * Real.exp (-g t)))
    have hmono : Monotone seq := fun k m hkm t ↦ by
      refine Set.indicator_le_indicator_of_subset ?_ (fun _ ↦ bot_le) t
      have hk_le : (k : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
      exact Ioc_subset_Ioc (by linarith) (by linarith)
    have hsup : ∀ t : ℝ, (⨆ k : ℕ, seq k t) = ENNReal.ofReal (|gR t| * Real.exp (-g t)) := by
      intro t
      obtain ⟨k, hk⟩ := exists_nat_gt |t|
      refine le_antisymm (iSup_le fun m ↦ Set.indicator_le_self _ _ t) ?_
      refine le_trans ?_ (le_iSup (fun m ↦ seq m t) k)
      have hmem : t ∈ Ioc (-((k : ℝ) + |t₀| + 1)) ((k : ℝ) + |t₀| + 1) := by
        constructor <;> linarith [neg_abs_le t, le_abs_self t, abs_nonneg t₀]
      dsimp only [seq]
      rw [Set.indicator_of_mem hmem]
    simp_rw [← hsup]
    rw [lintegral_iSup (fun k ↦ hmeas_abs.ennreal_ofReal.indicator measurableSet_Ioc) hmono]
    refine iSup_le fun k ↦ ?_
    rw [lintegral_indicator measurableSet_Ioc]
    exact hlint_R ((k : ℝ) + |t₀| + 1) (by linarith)
  have hint_abs : Integrable (fun t ↦ |gR t| * Real.exp (-g t)) volume :=
    ⟨hmeas_abs.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ by positivity)).mpr
        (hlint_univ.trans_lt ENNReal.ofReal_lt_top)⟩
  have hint_signed : Integrable (fun t ↦ gR t * Real.exp (-g t)) volume :=
    hint_abs.mono'
      (hgR_mono.measurable.mul
        (Real.continuous_exp.comp hg_cont.neg).measurable).aestronglyMeasurable
      (ae_of_all _ fun t ↦ by simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
  have htend_exp_top : Tendsto (fun k : ℕ ↦ Real.exp (-g (k : ℝ))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ -a * R + b) atTop atBot :=
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha)).atBot_add tendsto_const_nhds
    have h2 : Tendsto (fun k : ℕ ↦ Real.exp (-a * (k : ℝ) + b)) atTop (𝓝 0) :=
      ((Real.tendsto_exp_atBot.comp h1).comp tendsto_natCast_atTop_atTop).congr fun _ ↦ rfl
    refine squeeze_zero (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ Real.exp_le_exp.mpr ?_) h2
    have hc := hcoer (k : ℝ)
    rw [abs_of_nonneg (Nat.cast_nonneg k)] at hc
    linarith
  have htend_exp_bot : Tendsto (fun k : ℕ ↦ Real.exp (-g (-(k : ℝ)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ -a * R + b) atTop atBot :=
      (tendsto_id.const_mul_atTop_of_neg (neg_neg_of_pos ha)).atBot_add tendsto_const_nhds
    have h2 : Tendsto (fun k : ℕ ↦ Real.exp (-a * (k : ℝ) + b)) atTop (𝓝 0) :=
      ((Real.tendsto_exp_atBot.comp h1).comp tendsto_natCast_atTop_atTop).congr fun _ ↦ rfl
    refine squeeze_zero (fun _ ↦ (Real.exp_pos _).le) (fun k ↦ Real.exp_le_exp.mpr ?_) h2
    have hc := hcoer (-(k : ℝ))
    rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg k)] at hc
    linarith
  have hint_zero : ∫ t, gR t * Real.exp (-g t) = 0 := by
    have hseq : Tendsto (fun k : ℕ ↦ ∫ t in Ioc (-(k : ℝ)) (k : ℝ), gR t * Real.exp (-g t))
        atTop (𝓝 (∫ t, gR t * Real.exp (-g t))) := by
      have hmono_set : Monotone (fun k : ℕ ↦ Ioc (-(k : ℝ)) (k : ℝ)) := fun i j hij ↦
        Ioc_subset_Ioc (neg_le_neg (by exact_mod_cast hij)) (by exact_mod_cast hij)
      have hiUnion : (⋃ k : ℕ, Ioc (-(k : ℝ)) (k : ℝ)) = Set.univ := by
        ext t; simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
        obtain ⟨k, hk⟩ := exists_nat_gt |t|
        exact ⟨k, by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
      simpa [hiUnion] using MeasureTheory.tendsto_setIntegral_of_monotone
        (fun _ ↦ measurableSet_Ioc) hmono_set hint_signed.integrableOn
    have hseq0 : Tendsto (fun k : ℕ ↦ ∫ t in Ioc (-(k : ℝ)) (k : ℝ), gR t * Real.exp (-g t))
        atTop (𝓝 0) := by
      have heq_k : ∀ k : ℕ, ∫ t in Ioc (-(k : ℝ)) (k : ℝ), gR t * Real.exp (-g t) =
          Real.exp (-g (-(k : ℝ))) - Real.exp (-g (k : ℝ)) := fun k ↦ by
        rw [← intervalIntegral.integral_of_le (by linarith : -(k : ℝ) ≤ (k : ℝ)),
          intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (by linarith)
            hF_cont.continuousOn (fun t _ ↦ hF_deriv t) (hgR_ivl (-(k : ℝ)) (k : ℝ))]
        ring
      simp_rw [heq_k]
      simpa using htend_exp_bot.sub htend_exp_top
    exact tendsto_nhds_unique hseq hseq0
  exact ⟨hint_abs, hlint_univ, hint_zero⟩

/-- Directional gradient integrability and vanishing integral: for every $f = e^{-\varphi} \in
\mathrm{LC}_n$ and every $v \in \mathbb{R}^n$, $\langle v, \nabla \varphi(y) \rangle
e^{-\varphi(y)}$ is integrable on $\mathbb{R}^n$ with integral $0$. -/
theorem integrable_and_integral_inner_gradient_exp_eq_zero {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ ⟪v, gradient φ y⟫ * Real.exp (-φ y)) volume ∧
      ∫ y, ⟪v, gradient φ y⟫ * Real.exp (-φ y) = 0 := by
  by_cases hv0 : v = 0
  · simp [hv0]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let e : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  suffices hu : Integrable (fun y ↦ ⟪e, gradient φ y⟫ * Real.exp (-φ y)) volume ∧
      ∫ y, ⟪e, gradient φ y⟫ * Real.exp (-φ y) = 0 by
    have hv_eq : v = ‖v‖ • e := by dsimp [e]; rw [smul_inv_smul₀ hv_pos.ne']
    have hfun : (fun y ↦ ⟪v, gradient φ y⟫ * Real.exp (-φ y)) =
        fun y ↦ ‖v‖ * (⟪e, gradient φ y⟫ * Real.exp (-φ y)) := by
      ext y; conv_lhs => rw [hv_eq]
      rw [real_inner_smul_left, mul_assoc]
    rw [hfun]
    exact ⟨hu.1.const_mul ‖v‖, by rw [integral_const_mul, hu.2, mul_zero]⟩
  obtain ⟨a, b, ha, hcoer⟩ := hφ.exists_linear_lower_bound
  have hgrad_meas : Measurable (gradient φ) := measurable_gradient φ
  have hfn_meas : Measurable (fun y ↦ ⟪e, gradient φ y⟫ * Real.exp (-φ y)) :=
    ((continuous_const.inner continuous_id).measurable.comp hgrad_meas).mul
      (Real.continuous_exp.comp (continuous_of_convexOn_univ hφ.convexOn).neg).measurable
  -- Orthogonal line slice properties for every `z : (ℝ ∙ e)ᗮ`
  have hline_coer : ∀ (z : (ℝ ∙ e)ᗮ) (t : ℝ),
      (a / 2) * |t| - (b - (a / 2) * ‖(z : EuclideanSpace ℝ (Fin n))‖) ≤
        φ ((z : EuclideanSpace ℝ (Fin n)) + t • e) := by
    intro z t
    have horth : ⟪(z : EuclideanSpace ℝ (Fin n)), t • e⟫ = 0 := by
      rw [real_inner_smul_right, Submodule.mem_orthogonal_singleton_iff_inner_left.mp z.2, mul_zero]
    have hpyth : ‖(z : EuclideanSpace ℝ (Fin n)) + t • e‖ ^ 2 =
        ‖(z : EuclideanSpace ℝ (Fin n))‖ ^ 2 + |t| ^ 2 := by
      rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, he, mul_one]
    have hhalf_norm : (‖(z : EuclideanSpace ℝ (Fin n))‖ + |t|) / 2 ≤
        ‖(z : EuclideanSpace ℝ (Fin n)) + t • e‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _)
      rw [hpyth]
      nlinarith [sq_nonneg (‖(z : EuclideanSpace ℝ (Fin n))‖ - |t|)]
    have hc := hcoer ((z : EuclideanSpace ℝ (Fin n)) + t • e)
    nlinarith
  have hline_conv : ∀ z : (ℝ ∙ e)ᗮ,
      ConvexOn ℝ Set.univ (fun t : ℝ ↦ φ ((z : EuclideanSpace ℝ (Fin n)) + t • e)) := by
    intro z
    refine ⟨convex_univ, fun t₁ _ t₂ _ u w hu hw huw ↦ ?_⟩
    have hlin : (z : EuclideanSpace ℝ (Fin n)) + (u • t₁ + w • t₂) • e =
        u • ((z : EuclideanSpace ℝ (Fin n)) + t₁ • e) +
          w • ((z : EuclideanSpace ℝ (Fin n)) + t₂ • e) := by
      calc (z : EuclideanSpace ℝ (Fin n)) + (u • t₁ + w • t₂) • e
          = (u + w) • (z : EuclideanSpace ℝ (Fin n)) + (u * t₁ + w * t₂) • e := by
              rw [huw, one_smul]; rfl
        _ = u • ((z : EuclideanSpace ℝ (Fin n)) + t₁ • e) +
              w • ((z : EuclideanSpace ℝ (Fin n)) + t₂ • e) := by module
    dsimp only
    rw [hlin]
    exact hφ.convexOn.2 trivial trivial hu hw huw
  -- Almost everywhere differentiability along almost every line
  have hd_ae : ∀ᵐ z : (ℝ ∙ e)ᗮ ∂volume, ∀ᵐ t : ℝ ∂volume,
      DifferentiableAt ℝ φ ((z : EuclideanSpace ℝ (Fin n)) + t • e) := by
    have hd_prod : ∀ᵐ p : (ℝ ∙ e)ᗮ × ℝ ∂(volume.prod volume),
        DifferentiableAt ℝ φ (TauCeti.orthogonalLineEquiv e he p) :=
      (TauCeti.measurePreserving_orthogonalLineEquiv e he).quasiMeasurePreserving.ae
        (ae_differentiableAt_of_convexOn_univ hφ.convexOn)
    exact (Measure.ae_ae_of_ae_prod hd_prod).mono fun z hz ↦
      hz.mono fun t ht ↦ by simpa [TauCeti.orthogonalLineEquiv_apply] using ht
  have hderiv_eq : ∀ (z : (ℝ ∙ e)ᗮ) (t : ℝ),
      DifferentiableAt ℝ φ ((z : EuclideanSpace ℝ (Fin n)) + t • e) →
      derivWithin (fun s : ℝ ↦ φ ((z : EuclideanSpace ℝ (Fin n)) + s • e)) (Ioi t) t =
        ⟪e, gradient φ ((z : EuclideanSpace ℝ (Fin n)) + t • e)⟫ := by
    intro z t hd
    have hcurve : HasDerivAt (fun s : ℝ ↦ (z : EuclideanSpace ℝ (Fin n)) + s • e) e t := by
      simpa using (hasDerivAt_id t).smul_const e |>.const_add (z : EuclideanSpace ℝ (Fin n))
    have hcomp : HasDerivAt (fun s : ℝ ↦ φ ((z : EuclideanSpace ℝ (Fin n)) + s • e))
        ⟪gradient φ ((z : EuclideanSpace ℝ (Fin n)) + t • e), e⟫ t := by
      have hf := hd.hasFDerivAt.comp_hasDerivAt t hcurve
      rwa [← inner_gradient_left] at hf
    rw [hcomp.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi t), real_inner_comm]
  -- Global integrability via Tonelli (`TauCeti.lintegral_eq_lintegral_lintegral_line`)
  have hint : Integrable (fun y ↦ ⟪e, gradient φ y⟫ * Real.exp (-φ y)) volume := by
    refine ⟨hfn_meas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_def]
    simp_rw [← ofReal_norm]
    have hnorm_eq : (fun y ↦ ENNReal.ofReal ‖⟪e, gradient φ y⟫ * Real.exp (-φ y)‖) =
        fun y ↦ ENNReal.ofReal (|⟪e, gradient φ y⟫| * Real.exp (-φ y)) := by
      ext y; simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hae_meas : AEMeasurable
        (fun y ↦ ENNReal.ofReal (|⟪e, gradient φ y⟫| * Real.exp (-φ y))) volume :=
      (((continuous_abs.comp (continuous_const.inner continuous_id)).measurable.comp
        hgrad_meas).mul
        (Real.continuous_exp.comp
          (continuous_of_convexOn_univ hφ.convexOn).neg).measurable).ennreal_ofReal.aemeasurable
    rw [hnorm_eq, TauCeti.lintegral_eq_lintegral_lintegral_line e he hae_meas]
    have hslice_le : ∀ᵐ z : (ℝ ∙ e)ᗮ ∂volume,
        (∫⁻ t : ℝ, ENNReal.ofReal (|⟪e, gradient φ ((z : EuclideanSpace ℝ (Fin n)) + t • e)⟫| *
          Real.exp (-φ ((z : EuclideanSpace ℝ (Fin n)) + t • e)))) ≤
          ENNReal.ofReal ((2 * Real.exp b) * Real.exp (-(a / 2) * ‖(z : (ℝ ∙ e)ᗮ)‖)) := by
      filter_upwards [hd_ae] with z hz
      have h1d := one_dim_convex_deriv_exp (hline_conv z) (half_pos ha) (hline_coer z)
      have hae_eq : (fun t : ℝ ↦ ENNReal.ofReal
          (|⟪e, gradient φ ((z : EuclideanSpace ℝ (Fin n)) + t • e)⟫| *
            Real.exp (-φ ((z : EuclideanSpace ℝ (Fin n)) + t • e)))) =ᵐ[volume]
          fun t : ℝ ↦ ENNReal.ofReal
            (|derivWithin (fun s ↦ φ ((z : EuclideanSpace ℝ (Fin n)) + s • e)) (Ioi t) t| *
              Real.exp (-φ ((z : EuclideanSpace ℝ (Fin n)) + t • e))) := by
        filter_upwards [hz] with t ht
        rw [hderiv_eq z t ht]
      rw [lintegral_congr_ae hae_eq]
      refine h1d.2.1.trans ?_
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      change 2 * Real.exp (b - a / 2 * ‖z‖) = 2 * Real.exp b * Real.exp (-(a / 2) * ‖z‖)
      rw [show b - a / 2 * ‖z‖ = b + -(a / 2) * ‖z‖ by ring, Real.exp_add]
      ring
    refine lt_of_le_of_lt (lintegral_mono_ae hslice_le) ?_
    have hint_orth := (integrable_exp_neg_mul_norm (E := (ℝ ∙ e)ᗮ) (half_pos ha)).const_mul
      (2 * Real.exp b)
    rw [← ofReal_integral_eq_lintegral_ofReal hint_orth (ae_of_all _ fun _ ↦ by positivity)]
    exact ENNReal.ofReal_lt_top
  -- Vanishing integral via Fubini (`integral_prod`)
  refine ⟨hint, ?_⟩
  have hmp := TauCeti.measurePreserving_orthogonalLineEquiv e he
  have hint_prod : Integrable
      (fun x : (ℝ ∙ e)ᗮ × ℝ ↦
        ⟪e, gradient φ (TauCeti.orthogonalLineEquiv e he x)⟫ *
          Real.exp (-φ (TauCeti.orthogonalLineEquiv e he x)))
      (volume.prod volume) :=
    hmp.integrable_comp_of_integrable hint
  rw [← hmp.map_eq,
    integral_map hmp.measurable.aemeasurable hfn_meas.aestronglyMeasurable,
    integral_prod _ hint_prod]
  have hslice_zero : ∀ᵐ z : (ℝ ∙ e)ᗮ ∂volume,
      ∫ t : ℝ, ⟪e, gradient φ ((z : EuclideanSpace ℝ (Fin n)) + t • e)⟫ *
        Real.exp (-φ ((z : EuclideanSpace ℝ (Fin n)) + t • e)) = 0 := by
    filter_upwards [hd_ae] with z hz
    have h1d := one_dim_convex_deriv_exp (hline_conv z) (half_pos ha) (hline_coer z)
    have hae_eq : (fun t : ℝ ↦ ⟪e, gradient φ ((z : EuclideanSpace ℝ (Fin n)) + t • e)⟫ *
        Real.exp (-φ ((z : EuclideanSpace ℝ (Fin n)) + t • e))) =ᵐ[volume]
        fun t : ℝ ↦ derivWithin (fun s ↦ φ ((z : EuclideanSpace ℝ (Fin n)) + s • e)) (Ioi t) t *
          Real.exp (-φ ((z : EuclideanSpace ℝ (Fin n)) + t • e)) := by
      filter_upwards [hz] with t ht
      rw [hderiv_eq z t ht]
    rw [integral_congr_ae hae_eq, h1d.2.2]
  have hslice_zero' : ∀ᵐ z : (ℝ ∙ e)ᗮ ∂volume,
      ∫ t : ℝ, ⟪e, gradient φ (TauCeti.orthogonalLineEquiv e he (z, t))⟫ *
        Real.exp (-φ (TauCeti.orthogonalLineEquiv e he (z, t))) = 0 :=
    hslice_zero.mono fun z hz ↦ by simpa [TauCeti.orthogonalLineEquiv_apply] using hz
  simpa using integral_congr_ae hslice_zero'

/-- First-moment integrability $\int_{\mathbb{R}^n} \|x\| \, \mathrm{d}\mu_f(x) < \infty$ of the
surface area measure $\mu_f$ (`L309`). -/
theorem integrable_norm_surfaceAreaMeasure {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsLogConcavePotential φ) :
    Integrable (fun x ↦ ‖x‖) (surfaceAreaMeasure φ) := by
  have hgrad_meas : Measurable (gradient φ) := measurable_gradient φ
  have hw_meas : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (Real.exp (-φ y))) :=
    (Real.continuous_exp.comp
      (continuous_of_convexOn_univ hφ.convexOn).neg).measurable.ennreal_ofReal
  rw [surfaceAreaMeasure_def, integrable_map_measure continuous_norm.aestronglyMeasurable
    hgrad_meas.aemeasurable, integrable_withDensity_iff hw_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hdom : Integrable (fun y ↦ ∑ i : Fin n,
      |⟪EuclideanSpace.single i 1, gradient φ y⟫| * Real.exp (-φ y)) volume := by
    refine integrable_finsetSum _ fun i _ ↦ ?_
    exact (integrable_and_integral_inner_gradient_exp_eq_zero hφ
      (EuclideanSpace.single i 1)).1.norm.congr (ae_of_all _ fun y ↦ by
        simp [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)])
  have hprod_int : Integrable (fun y ↦ ‖gradient φ y‖ * Real.exp (-φ y)) volume := by
    refine Integrable.mono' hdom
      (hgrad_meas.norm.mul
        (Real.continuous_exp.comp
          (continuous_of_convexOn_univ hφ.convexOn).neg).measurable).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le), ← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    calc ‖gradient φ y‖
        = √(∑ i : Fin n, ‖gradient φ y i‖ ^ 2) := by
            rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      _ ≤ ∑ i : Fin n, |gradient φ y i| := by
            refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg fun i _ ↦ abs_nonneg _, ?_⟩
            rw [sq, Finset.sum_mul_sum]
            refine Finset.sum_le_sum fun i _ ↦ ?_
            simpa [Real.norm_eq_abs, sq] using Finset.single_le_sum
              (fun j _ ↦ mul_nonneg (abs_nonneg (gradient φ y i)) (abs_nonneg (gradient φ y j)))
              (Finset.mem_univ i)
      _ = ∑ i : Fin n, |⟪EuclideanSpace.single i 1, gradient φ y⟫| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
  refine hprod_int.congr (ae_of_all _ fun y ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le]

/-- The surface area measure $\mu_f$ has its barycenter at the origin (`L309`):
$$\int_{\mathbb{R}^n} x \, \mathrm{d}\mu_f(x) = 0.$$ -/
theorem integral_id_surfaceAreaMeasure_eq_zero {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsLogConcavePotential φ) :
    ∫ x, x ∂(surfaceAreaMeasure φ) = 0 := by
  have hint_id : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ x) (surfaceAreaMeasure φ) :=
    (integrable_norm_surfaceAreaMeasure hφ).mono' continuous_id.aestronglyMeasurable
      (ae_of_all _ fun _ ↦ le_rfl)
  ext i
  let proj_i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  change proj_i (∫ x, x ∂(surfaceAreaMeasure φ)) = 0
  rw [← proj_i.integral_comp_comm hint_id,
    integral_surfaceAreaMeasure_eq hφ proj_i.continuous.aestronglyMeasurable]
  have heq : (fun y ↦ Real.exp (-φ y) • proj_i (gradient φ y)) =
      fun y ↦ ⟪EuclideanSpace.single i 1, gradient φ y⟫ * Real.exp (-φ y) := by
    ext y
    change Real.exp (-φ y) * (gradient φ y) i =
      ⟪EuclideanSpace.single i 1, gradient φ y⟫ * Real.exp (-φ y)
    simp only [EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul,
      mul_comm]
  rw [heq, (integrable_and_integral_inner_gradient_exp_eq_zero hφ (EuclideanSpace.single i 1)).2]

/-! ### 3. Integrability and strict positivity of the first variation $\delta J(f, f)$ -/

/-- If $n \ge 1$, $f = e^{-\varphi} \in \mathrm{LC}_n$, and $\varphi^*(x) > 0$ for every $x \neq 0$,
then automatically $\varphi^*(0) \ge 0$. -/
theorem legendreTransform_zero_nonneg_of_pos_ne_zero {n : ℕ} (hn : 1 ≤ n)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < legendreTransform φ x) :
    0 ≤ legendreTransform φ 0 := by
  by_contra hneg
  push Not at hneg
  have htop : legendreTransform φ 0 ≠ ⊤ := (lt_trans hneg EReal.zero_lt_top).ne
  have hbot : legendreTransform φ 0 ≠ ⊥ := legendreTransform_ne_bot φ 0
  lift legendreTransform φ 0 to ℝ using ⟨htop, hbot⟩ with r hr
  have hc_pos : 0 < -r := by
    have hr_neg : r < 0 := by exact_mod_cast hneg
    linarith
  set c : ℝ := -r
  have hφ_ge_c : ∀ y : EuclideanSpace ℝ (Fin n), c ≤ φ y := by
    intro y
    have hle : ((-φ y : ℝ) : EReal) ≤ (-c : ℝ) := by
      have h1 :
          ((⟪y, (0 : EuclideanSpace ℝ (Fin n))⟫ - φ y : ℝ) : EReal) ≤ legendreTransform φ 0 := by
        rw [legendreTransform_apply]
        exact le_iSup (fun z : EuclideanSpace ℝ (Fin n) ↦ ((⟪z, 0⟫ - φ z : ℝ) : EReal)) y
      simpa [← hr, c] using h1
    rw [EReal.coe_le_coe_iff] at hle
    linarith
  obtain ⟨a, b, ha, hcoer⟩ := hφ.exists_linear_lower_bound
  let R : ℝ := max 1 ((2 * |b| + c) / a)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let s : ℝ := min (a / 2) (c / (2 * R))
  have hs_pos : 0 < s := lt_min (half_pos ha) (div_pos hc_pos (mul_pos two_pos hR_pos))
  let x₀ : EuclideanSpace ℝ (Fin n) := s • EuclideanSpace.single ⟨0, by omega⟩ 1
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    have hnorm := congrArg norm h0
    simp [x₀, norm_smul, abs_of_pos hs_pos, hs_pos.ne'] at hnorm
  have hx₀_norm : ‖x₀‖ = s := by
    simp [x₀, norm_smul, abs_of_pos hs_pos]
  have hle_neg : legendreTransform φ x₀ ≤ ((-c / 2 : ℝ) : EReal) := by
    rw [legendreTransform_apply]
    refine iSup_le fun y ↦ EReal.coe_le_coe_iff.mpr ?_
    have hcs : ⟪y, x₀⟫ ≤ ‖y‖ * s := by
      rw [← hx₀_norm]
      exact real_inner_le_norm y x₀
    by_cases hyR : ‖y‖ ≤ R
    · have hs_le : s ≤ c / (2 * R) := min_le_right _ _
      have hprod : ‖y‖ * s ≤ R * (c / (2 * R)) :=
        mul_le_mul hyR hs_le hs_pos.le hR_pos.le
      have hsimp : R * (c / (2 * R)) = c / 2 := by field_simp [hR_pos.ne']
      linarith [hφ_ge_c y]
    · push Not at hyR
      have hs_le : s ≤ a / 2 := min_le_left _ _
      have hprod : ‖y‖ * s ≤ (a / 2) * ‖y‖ := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hs_le (norm_nonneg y)
      have hR_ge : (2 * |b| + c) / a ≤ R := le_max_right _ _
      have haR : 2 * |b| + c ≤ a * R := mul_comm R a ▸ (div_le_iff₀ ha).mp hR_ge
      linarith [hcoer y, le_abs_self b, mul_lt_mul_of_pos_left hyR ha]
  have hgt0 := hpos x₀ hx₀_ne
  have hlt0 : ((-c / 2 : ℝ) : EReal) < 0 := by exact_mod_cast (by linarith : -c / 2 < 0)
  exact not_lt_of_ge hle_neg (lt_trans hlt0 hgt0)

private lemma integrable_mul_exp_neg {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsLogConcavePotential φ) :
    Integrable (fun y ↦ φ y * Real.exp (-φ y)) volume := by
  obtain ⟨a, b, ha, hcoer⟩ := hφ.exists_linear_lower_bound
  let R₀ : ℝ := max 1 ((|b| + 1) / a)
  have hcont : Continuous (fun y ↦ φ y * Real.exp (-φ y)) :=
    (continuous_of_convexOn_univ hφ.convexOn).mul
      (Real.continuous_exp.comp (continuous_of_convexOn_univ hφ.convexOn).neg)
  have hball : IntegrableOn (fun y ↦ φ y * Real.exp (-φ y))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀) volume :=
    hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₀)
  have hout : IntegrableOn (fun y ↦ φ y * Real.exp (-φ y))
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀)ᶜ volume := by
    refine Integrable.mono'
      ((integrable_exp_neg_mul_norm (E := EuclideanSpace ℝ (Fin n)) (half_pos ha)).const_mul
        (2 * Real.exp (b / 2))).integrableOn
      hcont.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem isClosed_closedBall.isOpen_compl.measurableSet fun y hy ↦ ?_)
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
    have hR_ge : (|b| + 1) / a ≤ R₀ := le_max_right _ _
    have haR : |b| + 1 ≤ a * R₀ := mul_comm R₀ a ▸ (div_le_iff₀ ha).mp hR_ge
    have hφ_pos : 0 < φ y := by
      have hc := hcoer y
      have h1 : a * R₀ < a * ‖y‖ := mul_lt_mul_of_pos_left hy ha
      linarith [le_abs_self b]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hφ_pos, abs_of_pos (Real.exp_pos _)]
    have hle_exp : φ y / 2 ≤ Real.exp (φ y / 2) := by
      linarith [Real.add_one_le_exp (φ y / 2)]
    calc φ y * Real.exp (-φ y)
        = 2 * (φ y / 2) * Real.exp (-φ y) := by ring
      _ ≤ 2 * Real.exp (φ y / 2) * Real.exp (-φ y) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle_exp two_pos.le)
            (Real.exp_pos _).le
      _ = 2 * Real.exp (-φ y / 2) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2; ring
      _ ≤ 2 * Real.exp (b / 2) * Real.exp (-(a / 2) * ‖y‖) := by
          rw [mul_assoc, ← Real.exp_add]
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (by linarith [hcoer y])) two_pos.le
  have h_union := hball.union hout
  rw [Set.union_compl_self] at h_union
  exact integrableOn_univ.mp h_union

/-- Integrability of $\langle y, \nabla \varphi(y) \rangle e^{-\varphi(y)}$ on $\mathbb{R}^n$ via
radial-dilation difference quotients and Fatou's lemma. -/
theorem integrable_inner_gradient_exp {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsLogConcavePotential φ) :
    Integrable (fun y ↦ ⟪y, gradient φ y⟫ * Real.exp (-φ y)) volume := by
  obtain ⟨a, b, ha, hcoer⟩ := hφ.exists_linear_lower_bound
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ φ y - φ 0
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun x _ y _ u w hu hw huw ↦ ?_⟩
    have h1 := hφ.convexOn.2 trivial trivial hu hw huw (x := x) (y := y)
    dsimp [ψ]
    simp only [smul_eq_mul] at h1 ⊢
    calc φ (u • x + w • y) - φ 0
        ≤ (u * φ x + w * φ y) - (u + w) * φ 0 := by rw [huw, one_mul]; linarith
      _ = u * (φ x - φ 0) + w * (φ y - φ 0) := by ring
  have hψ0 : ψ 0 = 0 := sub_self (φ 0)
  have hψ_scale :
      ∀ (y : EuclideanSpace ℝ (Fin n)) {lam : ℝ}, 1 ≤ lam → lam * ψ y ≤ ψ (lam • y) := by
    intro y lam hlam
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
    have hinv_le : lam⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam
    have hcomb : y = (1 - lam⁻¹) • (0 : EuclideanSpace ℝ (Fin n)) + lam⁻¹ • (lam • y) := by
      rw [smul_zero, zero_add, inv_smul_smul₀ hlam_pos.ne']
    have hconv := hψ_conv.2 trivial trivial (sub_nonneg.mpr hinv_le) (inv_nonneg.mpr hlam_pos.le)
      (sub_add_cancel 1 lam⁻¹) (x := 0) (y := lam • y)
    rw [← hcomb, hψ0, smul_zero, zero_add, smul_eq_mul] at hconv
    exact (le_inv_mul_iff₀ hlam_pos).mp hconv
  let R₀ : ℝ := max 1 ((|b + φ 0| + 1) / a)
  let B₀ : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 R₀
  have hgrad_meas : Measurable (gradient φ) := measurable_gradient φ
  have hfn_meas : Measurable (fun y ↦ ⟪y, gradient φ y⟫ * Real.exp (-φ y)) :=
    ((Continuous.inner continuous_fst continuous_snd).measurable.comp
      (measurable_id.prodMk hgrad_meas)).mul
      (Real.continuous_exp.comp (continuous_of_convexOn_univ hφ.convexOn).neg).measurable
  -- Boundedness on the compact ball `B₀` via local Lipschitzness of `φ`
  have hB₀_int : IntegrableOn (fun y ↦ ⟪y, gradient φ y⟫ * Real.exp (-φ y)) B₀ volume := by
    obtain ⟨K, hK_ball⟩ :=
      (hφ.convexOn.subset (subset_univ _) (convex_ball 0 (R₀ + 3))
        ).exists_lipschitzOnWith_of_isBounded (r' := R₀ + 2) (by linarith)
        (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (R₀ + 3)).image
          (continuous_of_convexOn_univ hφ.convexOn)).isBounded.subset
            (Set.image_mono Metric.ball_subset_closedBall))
    have hK_lip : LipschitzOnWith K φ (Metric.closedBall 0 (R₀ + 1)) :=
      hK_ball.mono fun z hz ↦ Metric.mem_ball.mpr
        (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith))
    obtain ⟨y_min, _, hy_min⟩ :=
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀).exists_isMinOn
        ⟨0, Metric.mem_closedBall_self (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le⟩
        (continuous_of_convexOn_univ hφ.convexOn).continuousOn
    refine Integrable.mono'
      (integrableOn_const (hs := (measure_closedBall_lt_top (x := (0 : EuclideanSpace ℝ (Fin n)))
        (r := R₀)).ne) (C := R₀ * (K : ℝ) * Real.exp (-φ y_min)))
      hfn_meas.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem measurableSet_closedBall fun y hy ↦ ?_)
    have hy_norm : ‖y‖ ≤ R₀ := by simpa [B₀] using hy
    have hfderiv_le : ‖gradient φ y‖ ≤ (K : ℝ) := by
      by_cases hd : DifferentiableAt ℝ φ y
      · rw [show ‖gradient φ y‖ = ‖fderiv ℝ φ y‖ from
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.norm_map (fderiv ℝ φ y)]
        refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun v ↦ ?_
        by_cases hv : v = 0
        · simp [hv]
        · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
          have hunit : ‖fderiv ℝ φ y (‖v‖⁻¹ • v)‖ ≤ (K : ℝ) := by
            refine le_of_forall_pos_le_add fun ε hε ↦ ?_
            let w : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
            have hw_norm : ‖w‖ = 1 := by
              dsimp [w]
              rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
                inv_mul_cancel₀ hv_pos.ne']
            have ho := Asymptotics.isLittleO_iff.mp hd.hasFDerivAt.isLittleO hε
            obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp ho
            set t : ℝ := min 1 (δ / 2)
            have ht_pos : 0 < t := lt_min zero_lt_one (half_pos hδ_pos)
            have ht_le1 : t ≤ 1 := min_le_left _ _
            have hyt_ball : y + t • w ∈ Metric.ball y δ := by
              rw [Metric.mem_ball, dist_self_add_left, norm_smul,
                Real.norm_of_nonneg ht_pos.le, hw_norm, mul_one]
              exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ_pos)
            have herr : ‖φ (y + t • w) - φ y - (fderiv ℝ φ y) (y + t • w - y)‖ ≤
                ε * ‖y + t • w - y‖ := hδ hyt_ball
            rw [add_sub_cancel_left, map_smul, norm_smul,
              Real.norm_of_nonneg ht_pos.le, hw_norm, mul_one] at herr
            have hmem1 : y + t • w ∈
                Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R₀ + 1) := by
              rw [Metric.mem_closedBall, dist_zero_right]
              calc ‖y + t • w‖ ≤ ‖y‖ + ‖t • w‖ := norm_add_le _ _
                _ = ‖y‖ + t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, hw_norm, mul_one]
                _ ≤ R₀ + 1 := add_le_add hy_norm ht_le1
            have hmem2 : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (R₀ + 1) := by
              rw [Metric.mem_closedBall, dist_zero_right]; linarith
            have hdist := hK_lip.dist_le_mul _ hmem1 _ hmem2
            rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
              Real.norm_of_nonneg ht_pos.le, hw_norm, mul_one, ← Real.norm_eq_abs] at hdist
            have htri : t * ‖fderiv ℝ φ y w‖ ≤ ((K : ℝ) + ε) * t := by
              have h1 : ‖t • fderiv ℝ φ y w‖ ≤
                  ‖φ (y + t • w) - φ y‖ +
                    ‖φ (y + t • w) - φ y - t • fderiv ℝ φ y w‖ := by
                have heq : t • fderiv ℝ φ y w =
                    (φ (y + t • w) - φ y) - (φ (y + t • w) - φ y - t • fderiv ℝ φ y w) := by ring
                conv_lhs => rw [heq]
                exact norm_sub_le _ _
              rw [norm_smul, Real.norm_of_nonneg ht_pos.le] at h1
              nlinarith
            exact le_of_mul_le_mul_right (by linarith) ht_pos
          rw [map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le)] at hunit
          exact mul_comm ‖v‖ (K : ℝ) ▸ (inv_mul_le_iff₀ hv_pos).mp hunit
      · simp [gradient, fderiv_zero_of_not_differentiableAt hd]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hcs : |⟪y, gradient φ y⟫| ≤ R₀ * (K : ℝ) :=
      (abs_real_inner_le_norm y (gradient φ y)).trans
        (mul_le_mul hy_norm hfderiv_le (norm_nonneg _) (by positivity))
    exact mul_le_mul hcs (Real.exp_le_exp.mpr (neg_le_neg (hy_min hy)))
      (Real.exp_pos _).le (by positivity)
  -- Outside `B₀`, `ψ y > 0`, `⟪y, gradient φ y⟫ ≥ 0`, and Fatou on radial quotients bounds `∫⁻`!
  have hψ_pos_out : ∀ y ∈ B₀ᶜ, 0 < ψ y := by
    intro y hy
    rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hy
    have hR_ge : (|b + φ 0| + 1) / a ≤ R₀ := le_max_right _ _
    have haR : |b + φ 0| + 1 ≤ a * R₀ := mul_comm R₀ a ▸ (div_le_iff₀ ha).mp hR_ge
    have h1 : a * R₀ < a * ‖y‖ := mul_lt_mul_of_pos_left hy ha
    dsimp [ψ]
    linarith [hcoer y, le_abs_self (b + φ 0)]
  have hout_int : IntegrableOn (fun y ↦ ⟪y, gradient φ y⟫ * Real.exp (-φ y)) B₀ᶜ volume := by
    refine ⟨hfn_meas.aestronglyMeasurable.restrict, ?_⟩
    rw [hasFiniteIntegral_def]
    simp_rw [← ofReal_norm]
    let lam : ℕ → ℝ := fun k ↦ 1 + ((k : ℝ) + 1)⁻¹
    let D : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k y ↦
      (Real.exp (-φ y) - Real.exp (-φ (lam k • y))) / (lam k - 1)
    have hD_nonneg_out : ∀ (k : ℕ) (y : EuclideanSpace ℝ (Fin n)), y ∈ B₀ᶜ → 0 ≤ D k y := by
      intro k y hy
      have hlam_gt : 1 < lam k := by dsimp [lam]; linarith [show 0 < ((k : ℝ) + 1)⁻¹ by positivity]
      have hψ_pos := hψ_pos_out y hy
      have hle_ψ : ψ y ≤ ψ (lam k • y) := by
        have h1 := hψ_scale y hlam_gt.le
        nlinarith
      have hle_φ : φ y ≤ φ (lam k • y) := by dsimp [ψ] at hle_ψ; linarith
      exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hle_φ)))
        (sub_pos.mpr hlam_gt).le
    have hlim_ae : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂(volume.restrict B₀ᶜ),
        ENNReal.ofReal ‖⟪y, gradient φ y⟫ * Real.exp (-φ y)‖ ≤
          Filter.liminf (fun k ↦ ENNReal.ofReal (D k y)) atTop := by
      filter_upwards [ae_restrict_of_ae (ae_differentiableAt_of_convexOn_univ hφ.convexOn),
        ae_restrict_mem isClosed_closedBall.isOpen_compl.measurableSet] with y hd hy
      have hψ_pos := hψ_pos_out y hy
      have hinner_ge : 0 ≤ ⟪y, gradient φ y⟫ := by
        have hfy := legendreTransform_gradient_add_self hφ.convexOn hd
        have h0_le : (-φ 0 : EReal) ≤ legendreTransform φ (gradient φ y) := by
          rw [legendreTransform_apply]
          simpa using le_iSup (fun z : EuclideanSpace ℝ (Fin n) ↦
            ((⟪z, gradient φ y⟫ - φ z : ℝ) : EReal)) 0
        have htop : legendreTransform φ (gradient φ y) ≠ ⊤ := by
          rw [legendreTransform_gradient_eq hφ.convexOn hd]; exact EReal.coe_ne_top _
        have hreal : -φ 0 ≤ (legendreTransform φ (gradient φ y)).toReal :=
          EReal.coe_le_coe_iff.mp (by rwa [EReal.coe_toReal htop (legendreTransform_ne_bot _ _)])
        dsimp [ψ] at hψ_pos
        linarith
      have hnorm_eq : ‖⟪y, gradient φ y⟫ * Real.exp (-φ y)‖ =
          ⟪y, gradient φ y⟫ * Real.exp (-φ y) :=
        Real.norm_of_nonneg (mul_nonneg hinner_ge (Real.exp_pos _).le)
      have hderiv : HasDerivAt (fun s : ℝ ↦ -Real.exp (-φ (s • y)))
          (⟪y, gradient φ y⟫ * Real.exp (-φ y)) 1 := by
        have hc : HasDerivAt (fun s : ℝ ↦ s • y) y 1 := by
          simpa using (hasDerivAt_id (1 : ℝ)).smul_const y
        have hd1 : HasFDerivAt φ (fderiv ℝ φ y) ((1 : ℝ) • y) := by
          simpa [one_smul] using hd.hasFDerivAt
        have hcomp : HasDerivAt (fun s : ℝ ↦ φ (s • y)) (fderiv ℝ φ y y) 1 :=
          hd1.comp_hasDerivAt (1 : ℝ) hc
        have hexp := ((hcomp.neg).exp).neg
        convert hexp using 1
        simp only [Pi.neg_apply, one_smul, ← inner_gradient_left, real_inner_comm]
        ring
      have hseq : Tendsto lam atTop (𝓝[≠] (1 : ℝ)) := by
        have ht0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have ht1 : Tendsto lam atTop (𝓝 (1 : ℝ)) := by
          simpa [lam] using (tendsto_const_nhds (x := (1 : ℝ))).add ht0
        refine tendsto_nhdsWithin_iff.mpr ⟨ht1, Eventually.of_forall fun k ↦ ?_⟩
        exact ne_of_gt (by dsimp [lam]; linarith [show 0 < ((k : ℝ) + 1)⁻¹ by positivity])
      have htend_D : Tendsto (fun k ↦ D k y) atTop
          (𝓝 (⟪y, gradient φ y⟫ * Real.exp (-φ y))) := by
        refine ((hasDerivAt_iff_tendsto_slope.mp hderiv).comp hseq).congr fun k ↦ ?_
        dsimp only [Function.comp_apply, D]
        rw [slope_def_field, one_smul]
        ring
      have htend_enn : Tendsto (fun k ↦ ENNReal.ofReal (D k y)) atTop
          (𝓝 (ENNReal.ofReal (⟪y, gradient φ y⟫ * Real.exp (-φ y)))) :=
        (ENNReal.continuous_ofReal.tendsto _).comp htend_D
      rw [hnorm_eq, htend_enn.liminf_eq]
    have hcont_φ : Continuous φ := continuous_of_convexOn_univ hφ.convexOn
    have hcont_D : ∀ k : ℕ, Continuous (D k) := fun k ↦ by
      dsimp only [D]; fun_prop
    have hD_meas : ∀ k : ℕ, Measurable (fun y ↦ ENNReal.ofReal (D k y)) :=
      fun k ↦ (hcont_D k).measurable.ennreal_ofReal
    calc ∫⁻ y in B₀ᶜ, ENNReal.ofReal ‖⟪y, gradient φ y⟫ * Real.exp (-φ y)‖
        ≤ ∫⁻ y in B₀ᶜ, Filter.liminf (fun k ↦ ENNReal.ofReal (D k y)) atTop :=
          lintegral_mono_ae hlim_ae
      _ ≤ Filter.liminf (fun k ↦ ∫⁻ y in B₀ᶜ, ENNReal.ofReal (D k y)) atTop :=
          lintegral_liminf_le (fun k ↦ hD_meas k)
      _ < ⊤ := by
          -- Uniformly bound `∫⁻ y in B₀ᶜ, ofReal (D k y)` for all `k : ℕ`!
          have hD_int_B₀ : ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ∫ y in B₀, |D k y| ≤ M := by
            obtain ⟨K, hK_ball⟩ :=
              (hφ.convexOn.subset (subset_univ _) (convex_ball 0 (2 * R₀ + 2))
                ).exists_lipschitzOnWith_of_isBounded (r' := 2 * R₀ + 1) (by linarith)
                (((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R₀ + 2)).image
                  hcont_φ).isBounded.subset (Set.image_mono Metric.ball_subset_closedBall))
            have hK_lip : LipschitzOnWith K φ (Metric.closedBall 0 (2 * R₀)) :=
              hK_ball.mono fun z hz ↦ Metric.mem_ball.mpr
                (lt_of_le_of_lt (Metric.mem_closedBall.mp hz) (by linarith))
            obtain ⟨y_min, _, hy_min⟩ :=
              (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R₀)).exists_isMinOn
                ⟨0, Metric.mem_closedBall_self (by
                  have : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
                  positivity)⟩
                hcont_φ.continuousOn
            let C_lip : ℝ := (K : ℝ) * R₀ * Real.exp (-φ y_min)
            refine ⟨C_lip * volume.real B₀, by positivity, fun k ↦ ?_⟩
            have hcont_Dk : Continuous (D k) := hcont_D k
            calc ∫ y in B₀, |D k y|
                ≤ ∫ _ in B₀, C_lip := by
                  refine setIntegral_mono_on
                    (hcont_Dk.abs.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₀))
                    (integrableOn_const (hs := (measure_closedBall_lt_top (x := 0) (r := R₀)).ne))
                    measurableSet_closedBall fun y hy ↦ ?_
                  have hy_norm : ‖y‖ ≤ R₀ := by simpa [B₀] using hy
                  have hR₀_pos : 0 < R₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
                  have hlam_gt : 1 < lam k := by
                    dsimp [lam]; linarith [show 0 < ((k : ℝ) + 1)⁻¹ by positivity]
                  have hlam_le2 : lam k ≤ 2 := by
                    dsimp [lam]
                    linarith [inv_le_one_of_one_le₀ (by linarith : (1 : ℝ) ≤ (k : ℝ) + 1)]
                  have hy2 : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R₀) := by
                    rw [Metric.mem_closedBall, dist_zero_right]; linarith
                  have hlamy2 : lam k • y ∈
                      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (2 * R₀) := by
                    rw [Metric.mem_closedBall, dist_zero_right, norm_smul,
                      Real.norm_of_nonneg (by linarith)]
                    nlinarith [norm_nonneg y]
                  -- Mean-value / convexity bound `|e^{-u} - e^{-v}| ≤ max(e^{-u}, e^{-v}) |u - v|`
                  have hexp_lip : |Real.exp (-φ y) - Real.exp (-φ (lam k • y))| ≤
                      Real.exp (-φ y_min) * |φ (lam k • y) - φ y| := by
                    wlog hle : φ y ≤ φ (lam k • y) generalizing
                    · rw [abs_sub_comm, abs_sub_comm (φ (lam k • y))]
                      have h := Real.add_one_le_exp (φ (lam k • y) - φ y)
                      have h1 : Real.exp (-φ (lam k • y)) - Real.exp (-φ y) =
                          Real.exp (-φ (lam k • y)) * (1 - Real.exp (φ (lam k • y) - φ y)) := by
                        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
                      push Not at hle
                      have hnonneg : 0 ≤ Real.exp (-φ (lam k • y)) - Real.exp (-φ y) :=
                        sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hle.le))
                      -- Use `1 - exp(-d) ≤ d` for `d = φ y - φ (lam k • y) > 0`!
                      have hd_pos : 0 ≤ φ y - φ (lam k • y) := sub_nonneg.mpr hle.le
                      have h_one_sub : 1 - Real.exp (-(φ y - φ (lam k • y))) ≤
                          φ y - φ (lam k • y) := by
                        linarith [Real.add_one_le_exp (-(φ y - φ (lam k • y)))]
                      rw [abs_of_nonneg hnonneg, abs_of_nonneg hd_pos]
                      calc Real.exp (-φ (lam k • y)) - Real.exp (-φ y)
                          = Real.exp (-φ (lam k • y)) *
                              (1 - Real.exp (-(φ y - φ (lam k • y)))) := by
                                rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
                        _ ≤ Real.exp (-φ y_min) * (φ y - φ (lam k • y)) :=
                            mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (hy_min hlamy2)))
                              h_one_sub
                              (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd_pos)))
                              (Real.exp_pos _).le
                    · have hd_pos : 0 ≤ φ (lam k • y) - φ y := sub_nonneg.mpr hle
                      have hnonneg : 0 ≤ Real.exp (-φ y) - Real.exp (-φ (lam k • y)) :=
                        sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hle))
                      have h_one_sub : 1 - Real.exp (-(φ (lam k • y) - φ y)) ≤
                          φ (lam k • y) - φ y := by
                        linarith [Real.add_one_le_exp (-(φ (lam k • y) - φ y))]
                      rw [abs_of_nonneg hnonneg, abs_of_nonneg hd_pos]
                      calc Real.exp (-φ y) - Real.exp (-φ (lam k • y))
                          = Real.exp (-φ y) * (1 - Real.exp (-(φ (lam k • y) - φ y))) := by
                              rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
                        _ ≤ Real.exp (-φ y_min) * (φ (lam k • y) - φ y) :=
                            mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg (hy_min hy2)))
                              h_one_sub
                              (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd_pos)))
                              (Real.exp_pos _).le
                  have hdist := hK_lip.dist_le_mul _ hlamy2 _ hy2
                  rw [Real.dist_eq, dist_eq_norm, show lam k • y - y = (lam k - 1) • y by
                    rw [sub_smul, one_smul], norm_smul,
                    Real.norm_of_nonneg (sub_pos.mpr hlam_gt).le] at hdist
                  dsimp [D, C_lip]
                  rw [abs_div, abs_of_pos (sub_pos.mpr hlam_gt), div_le_iff₀ (sub_pos.mpr hlam_gt)]
                  calc |Real.exp (-φ y) - Real.exp (-φ (lam k • y))|
                      ≤ Real.exp (-φ y_min) * ((K : ℝ) * ((lam k - 1) * ‖y‖)) :=
                        hexp_lip.trans (mul_le_mul_of_nonneg_left hdist (Real.exp_pos _).le)
                    _ ≤ (K : ℝ) * R₀ * Real.exp (-φ y_min) * (lam k - 1) := by
                        have : (K : ℝ) * ((lam k - 1) * ‖y‖) ≤ (K : ℝ) * ((lam k - 1) * R₀) :=
                          mul_le_mul_of_nonneg_left
                            (mul_le_mul_of_nonneg_left hy_norm (sub_pos.mpr hlam_gt).le)
                            K.coe_nonneg
                        nlinarith [Real.exp_pos (-φ y_min)]
              _ = C_lip * volume.real B₀ := by simp [smul_eq_mul, mul_comm]
          obtain ⟨M, hM0, hM⟩ := hD_int_B₀
          let U_bound : ℝ := M + (n : ℝ) * totalMass (fun y ↦ Real.exp (-φ y))
          refine lt_of_le_of_lt
            (liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦ ?_).frequently)
            (ENNReal.ofReal_lt_top (r := U_bound))
          have hlam_pos : 0 < lam k := by
            dsimp [lam]; linarith [show 0 < ((k : ℝ) + 1)⁻¹ by positivity]
          have hlam_gt : 1 < lam k := by
            dsimp [lam]; linarith [show 0 < ((k : ℝ) + 1)⁻¹ by positivity]
          -- Change of variables `∫ exp(-φ(lam k • y)) dy = (lam k)⁻¹ ^ n * J(f)`
          have hscale_int : ∫ y, Real.exp (-φ (lam k • y)) =
              (lam k)⁻¹ ^ n * totalMass (fun y ↦ Real.exp (-φ y)) ∧
              Integrable (fun y ↦ Real.exp (-φ (lam k • y))) volume := by
            have hmap :=
              (volume : Measure (EuclideanSpace ℝ (Fin n))).map_addHaar_smul hlam_pos.ne'
            have hmeas_smul : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦ lam k • y) := by
              fun_prop
            have hf_meas : AEStronglyMeasurable
                (fun z : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-φ z))
                (Measure.map (lam k • ·) (volume : Measure (EuclideanSpace ℝ (Fin n)))) := by
              rw [hmap]
              exact hφ.integrable.smul_measure ENNReal.ofReal_ne_top |>.aestronglyMeasurable
            have hsmul_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
                Real.exp (-φ (lam k • y))) volume :=
              (integrable_map_measure hf_meas hmeas_smul.aemeasurable).mp
                (hmap ▸ hφ.integrable.smul_measure ENNReal.ofReal_ne_top)
            have hint_eq := (integral_map hmeas_smul.aemeasurable hf_meas).symm
            rw [hmap, integral_smul_measure, finrank_euclideanSpace_fin,
              ENNReal.toReal_ofReal (abs_nonneg _),
              abs_of_pos (inv_pos.mpr (pow_pos hlam_pos n)), ← inv_pow, smul_eq_mul,
              ← totalMass_def (fun y ↦ Real.exp (-φ y))] at hint_eq
            exact ⟨hint_eq, hsmul_int⟩
          have hD_int : Integrable (D k) volume :=
            (hφ.integrable.sub hscale_int.2).div_const (lam k - 1)
          rw [← ofReal_integral_eq_lintegral_ofReal hD_int.integrableOn
            (ae_restrict_of_forall_mem isClosed_closedBall.isOpen_compl.measurableSet
              fun y hy ↦ hD_nonneg_out k y hy)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsplit_int : (∫ y in B₀, D k y) + (∫ y in B₀ᶜ, D k y) = ∫ y, D k y :=
            integral_add_compl measurableSet_closedBall hD_int
          have htot_D : ∫ y, D k y =
              ((1 - (lam k)⁻¹ ^ n) / (lam k - 1)) * totalMass (fun y ↦ Real.exp (-φ y)) := by
            dsimp [D]
            rw [integral_div, integral_sub hφ.integrable hscale_int.2, totalMass_def, hscale_int.1,
              totalMass_def]
            ring
          -- Bound `(1 - (lam k)⁻¹ ^ n) / (lam k - 1) ≤ n` via geometric sum!
          have hquot_le : (1 - (lam k)⁻¹ ^ n) / (lam k - 1) ≤ (n : ℝ) := by
            have hinv_le1 : (lam k)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlam_gt.le
            have hinv_pos : 0 ≤ (lam k)⁻¹ := inv_nonneg.mpr hlam_pos.le
            have hgeom : 1 - (lam k)⁻¹ ^ n ≤ (n : ℝ) * (1 - (lam k)⁻¹) := by
              have hsum := geom_sum_mul_neg (lam k)⁻¹ n
              -- `(∑ i ∈ range n, (lam k)⁻¹ ^ i) * (1 - (lam k)⁻¹) = 1 - (lam k)⁻¹ ^ n`
              have h1 : 1 - (lam k)⁻¹ ^ n =
                  (∑ i ∈ Finset.range n, (lam k)⁻¹ ^ i) * (1 - (lam k)⁻¹) := by linarith
              rw [h1]
              refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hinv_le1)
              calc ∑ i ∈ Finset.range n, (lam k)⁻¹ ^ i
                  ≤ ∑ _ ∈ Finset.range n, (1 : ℝ) :=
                    Finset.sum_le_sum fun i _ ↦ pow_le_one₀ hinv_pos hinv_le1
                _ = (n : ℝ) := by simp
            have h1_sub_inv : 1 - (lam k)⁻¹ ≤ lam k - 1 := by
              have : 1 - (lam k)⁻¹ = (lam k - 1) / lam k := by field_simp [hlam_pos.ne']
              rw [this]
              exact div_le_self (sub_nonneg.mpr hlam_gt.le) hlam_gt.le
            rw [div_le_iff₀ (sub_pos.mpr hlam_gt)]
            exact hgeom.trans (mul_le_mul_of_nonneg_left h1_sub_inv (Nat.cast_nonneg n))
          have hB₀_neg : -(∫ y in B₀, D k y) ≤ M := by
            calc -(∫ y in B₀, D k y)
                ≤ |∫ y in B₀, D k y| := neg_le_abs _
              _ ≤ ∫ y in B₀, |D k y| := abs_integral_le_integral_abs
              _ ≤ M := hM k
          have htot_le : ∫ y, D k y ≤ (n : ℝ) * totalMass (fun y ↦ Real.exp (-φ y)) := by
            rw [htot_D]
            exact mul_le_mul_of_nonneg_right hquot_le hφ.totalMass_pos.le
          dsimp [U_bound]
          linarith
  have h_union := hB₀_int.union hout_int
  rw [Set.union_compl_self] at h_union
  exact integrableOn_univ.mp h_union

/-- Integrability of $\varphi^*$ (`toReal`) with respect to the surface area measure $\mu_f$
(`L310`). -/
theorem integrable_legendreTransform_surfaceAreaMeasure {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : IsLogConcavePotential φ) :
    Integrable (fun x ↦ (legendreTransform φ x).toReal) (surfaceAreaMeasure φ) := by
  have hgrad_meas : Measurable (gradient φ) := measurable_gradient φ
  have hw_meas : Measurable (fun y : EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (Real.exp (-φ y))) :=
    (Real.continuous_exp.comp
      (continuous_of_convexOn_univ hφ.convexOn).neg).measurable.ennreal_ofReal
  have hlsc_meas : Measurable (fun x ↦ (legendreTransform φ x).toReal) :=
    (lowerSemicontinuous_legendreTransform φ).measurable.ereal_toReal
  rw [surfaceAreaMeasure_def, integrable_map_measure hlsc_meas.aestronglyMeasurable
    hgrad_meas.aemeasurable, integrable_withDensity_iff hw_meas
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have hint_diff : Integrable (fun y ↦ (⟪y, gradient φ y⟫ - φ y) * Real.exp (-φ y)) volume := by
    have heq : (fun y ↦ (⟪y, gradient φ y⟫ - φ y) * Real.exp (-φ y)) =
        fun y ↦ ⟪y, gradient φ y⟫ * Real.exp (-φ y) - φ y * Real.exp (-φ y) := by
      ext y; ring
    rw [heq]
    exact (integrable_inner_gradient_exp hφ).sub (integrable_mul_exp_neg hφ)
  refine hint_diff.congr ?_
  filter_upwards [ae_differentiableAt_of_convexOn_univ hφ.convexOn] with y hd
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le,
    legendreTransform_gradient_eq hφ.convexOn hd, EReal.toReal_coe]

/-- Non-degeneracy of the gradient of a log-concave potential: if $\varphi$ is a log-concave
potential on $\mathbb{R}^n$ and $\langle v, \nabla \varphi(y) \rangle = 0$ for Lebesgue-almost
every $y \in \mathbb{R}^n$, then $v = 0$. -/
theorem eq_zero_of_ae_inner_gradient_eq_zero {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsLogConcavePotential φ) {v : EuclideanSpace ℝ (Fin n)}
    (hae : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, ⟪v, gradient φ y⟫ = 0) :
    v = 0 := by
  by_contra hv0
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  let e : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
  have he : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have hae_e : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, ⟪e, gradient φ y⟫ = 0 :=
    hae.mono fun y hy ↦ by dsimp [e]; rw [real_inner_smul_left, hy, mul_zero]
  have hd_line : ∀ᵐ z : (ℝ ∙ e)ᗮ ∂volume, ∀ᵐ t : ℝ ∂volume,
      DifferentiableAt ℝ φ ((z : EuclideanSpace ℝ (Fin n)) + t • e) ∧
        ⟪e, gradient φ ((z : EuclideanSpace ℝ (Fin n)) + t • e)⟫ = 0 := by
    have hcomb : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
        DifferentiableAt ℝ φ y ∧ ⟪e, gradient φ y⟫ = 0 :=
      (ae_differentiableAt_of_convexOn_univ hφ.convexOn).and hae_e
    have hprod := (TauCeti.measurePreserving_orthogonalLineEquiv e he).quasiMeasurePreserving.ae
      hcomb
    exact (Measure.ae_ae_of_ae_prod hprod).mono fun z hz ↦
      hz.mono fun t ht ↦ by simpa only [TauCeti.orthogonalLineEquiv_apply] using ht
  have hconst_ae : ∀ᵐ z : (ℝ ∙ e)ᗮ ∂volume, ∀ t : ℝ,
      φ ((z : EuclideanSpace ℝ (Fin n)) + t • e) = φ (z : EuclideanSpace ℝ (Fin n)) := by
    filter_upwards [hd_line] with z hz
    let g : ℝ → ℝ := fun t ↦ φ ((z : EuclideanSpace ℝ (Fin n)) + t • e)
    have hg_conv : ConvexOn ℝ Set.univ g := by
      refine ⟨convex_univ, fun t₁ _ t₂ _ u w hu hw huw ↦ ?_⟩
      have hlin : (z : EuclideanSpace ℝ (Fin n)) + (u * t₁ + w * t₂) • e =
          u • ((z : EuclideanSpace ℝ (Fin n)) + t₁ • e) +
            w • ((z : EuclideanSpace ℝ (Fin n)) + t₂ • e) := by
        calc (z : EuclideanSpace ℝ (Fin n)) + (u * t₁ + w * t₂) • e
            = (u + w) • (z : EuclideanSpace ℝ (Fin n)) + (u * t₁ + w * t₂) • e := by
                rw [huw, one_smul]
          _ = u • ((z : EuclideanSpace ℝ (Fin n)) + t₁ • e) +
                w • ((z : EuclideanSpace ℝ (Fin n)) + t₂ • e) := by module
      dsimp [g, smul_eq_mul]; rw [hlin]; exact hφ.convexOn.2 trivial trivial hu hw huw
    let gR : ℝ → ℝ := fun t ↦ derivWithin g (Ioi t) t
    have hgR_mono : Monotone gR := fun _ _ hst ↦
      hg_conv.monotoneOn_rightDeriv (by simp) (by simp) hst
    have hgR_ae0 : ∀ᵐ t : ℝ ∂volume, gR t = 0 := by
      filter_upwards [hz] with t ⟨hd, hg0⟩
      have hcurve : HasDerivAt (fun s : ℝ ↦ (z : EuclideanSpace ℝ (Fin n)) + s • e) e t := by
        simpa using (hasDerivAt_id t).smul_const e |>.const_add (z : EuclideanSpace ℝ (Fin n))
      have hcomp : HasDerivAt g ⟪gradient φ ((z : EuclideanSpace ℝ (Fin n)) + t • e), e⟫ t := by
        have hf := hd.hasFDerivAt.comp_hasDerivAt t hcurve
        rwa [← inner_gradient_left] at hf
      rw [real_inner_comm, hg0] at hcomp
      exact hcomp.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi t)
    have hgR_all0 : ∀ t : ℝ, gR t = 0 := by
      intro t
      have hex_lt : ∃ s ∈ Ioo (t - 1) t, gR s = 0 := by
        by_contra hall
        push Not at hall
        have hsub : Ioo (t - 1) t ⊆ {s : ℝ | gR s ≠ 0} := fun s hs ↦ hall s hs
        have hpos : 0 < volume (Ioo (t - 1) t) := by simp
        exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hgR_ae0))
      have hex_gt : ∃ u ∈ Ioo t (t + 1), gR u = 0 := by
        by_contra hall
        push Not at hall
        have hsub : Ioo t (t + 1) ⊆ {s : ℝ | gR s ≠ 0} := fun s hs ↦ hall s hs
        have hpos : 0 < volume (Ioo t (t + 1)) := by simp
        exact hpos.ne' (measure_mono_null hsub (ae_iff.mp hgR_ae0))
      obtain ⟨s, hs, hgs⟩ := hex_lt
      obtain ⟨u, hu, hgu⟩ := hex_gt
      exact le_antisymm (hgu ▸ hgR_mono hu.1.le) (hgs ▸ hgR_mono hs.2.le)
    have hg_cont : Continuous g :=
      (continuous_of_convexOn_univ hφ.convexOn).comp
        (continuous_const.add (continuous_id.smul continuous_const))
    have hg_deriv0 : ∀ t : ℝ, HasDerivWithinAt g 0 (Ioi t) t := by
      intro t
      rw [← hgR_all0 t]
      exact hg_conv.hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)
    intro t
    rcases le_total 0 t with ht | ht
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hg_cont.continuousOn
        (fun s _ ↦ hg_deriv0 s) intervalIntegrable_const
      simp only [intervalIntegral.integral_zero] at hftc
      simpa [g] using (sub_eq_zero.mp hftc.symm)
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hg_cont.continuousOn
        (fun s _ ↦ hg_deriv0 s) intervalIntegrable_const
      simp only [intervalIntegral.integral_zero] at hftc
      simpa [g] using (sub_eq_zero.mp hftc.symm).symm
  have hconst_0 : ∀ t : ℝ, φ (t • e) = φ 0 := by
    intro t
    have hopen : IsOpen {z : (ℝ ∙ e)ᗮ |
        φ ((z : EuclideanSpace ℝ (Fin n)) + t • e) ≠ φ (z : EuclideanSpace ℝ (Fin n))} :=
      isOpen_ne_fun
        ((continuous_of_convexOn_univ hφ.convexOn).comp
          (continuous_subtype_val.add continuous_const))
        ((continuous_of_convexOn_univ hφ.convexOn).comp continuous_subtype_val)
    by_contra hne
    have hmem0 : (0 : (ℝ ∙ e)ᗮ) ∈ {z : (ℝ ∙ e)ᗮ |
        φ ((z : EuclideanSpace ℝ (Fin n)) + t • e) ≠ φ (z : EuclideanSpace ℝ (Fin n))} := by
      simpa using hne
    have hpos_meas : 0 < volume {z : (ℝ ∙ e)ᗮ |
        φ ((z : EuclideanSpace ℝ (Fin n)) + t • e) ≠ φ (z : EuclideanSpace ℝ (Fin n))} :=
      hopen.measure_pos volume ⟨0, hmem0⟩
    have hnull : volume {z : (ℝ ∙ e)ᗮ |
        φ ((z : EuclideanSpace ℝ (Fin n)) + t • e) ≠ φ (z : EuclideanSpace ℝ (Fin n))} = 0 :=
      ae_iff.mp (hconst_ae.mono fun z hz ↦ hz t)
    exact hpos_meas.ne' hnull
  obtain ⟨a, b, ha, hcoer⟩ := hφ.exists_linear_lower_bound
  let t₁ : ℝ := (|φ 0| + |b| + 1) / a
  have ht₁_pos : 0 < t₁ := by positivity
  have hc := hcoer (t₁ • e)
  rw [hconst_0 t₁, norm_smul, Real.norm_of_nonneg ht₁_pos.le, he, mul_one] at hc
  have ha_t₁ : a * t₁ = |φ 0| + |b| + 1 := mul_div_cancel₀ _ ha.ne'
  linarith [le_abs_self (φ 0), le_abs_self b]

/-- Strict positivity of the self first variation (`L313`): if $n \ge 1$, $f = e^{-\varphi} \in
\mathrm{LC}_n$, and $\varphi^*(x) > 0$ for every $x \neq 0$, then $0 < \delta J(f, f)$. -/
theorem firstVariation_self_pos {n : ℕ} (hn : 1 ≤ n) {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsLogConcavePotential φ)
    (hpos : ∀ x : EuclideanSpace ℝ (Fin n), x ≠ 0 → 0 < legendreTransform φ x) :
    0 < firstVariation φ φ := by
  have hlsc_meas : Measurable (fun x ↦ (legendreTransform φ x).toReal) :=
    (lowerSemicontinuous_legendreTransform φ).measurable.ereal_toReal
  rw [firstVariation_def, integral_surfaceAreaMeasure_eq hφ hlsc_meas.aestronglyMeasurable]
  have hint : Integrable (fun y ↦ Real.exp (-φ y) * (legendreTransform φ (gradient φ y)).toReal)
      volume := by
    have hint_diff : Integrable (fun y ↦ (⟪y, gradient φ y⟫ - φ y) * Real.exp (-φ y)) volume := by
      have heq : (fun y ↦ (⟪y, gradient φ y⟫ - φ y) * Real.exp (-φ y)) =
          fun y ↦ ⟪y, gradient φ y⟫ * Real.exp (-φ y) - φ y * Real.exp (-φ y) := by ext y; ring
      rw [heq]
      exact (integrable_inner_gradient_exp hφ).sub (integrable_mul_exp_neg hφ)
    refine hint_diff.congr ?_
    filter_upwards [ae_differentiableAt_of_convexOn_univ hφ.convexOn] with y hd
    rw [legendreTransform_gradient_eq hφ.convexOn hd, EReal.toReal_coe, mul_comm]
  have h0_nn : 0 ≤ (legendreTransform φ 0).toReal :=
    EReal.toReal_nonneg (legendreTransform_zero_nonneg_of_pos_ne_zero hn hφ hpos)
  have hae_nn : 0 ≤ᶠ[ae volume]
      fun y ↦ Real.exp (-φ y) * (legendreTransform φ (gradient φ y)).toReal := by
    filter_upwards [ae_differentiableAt_of_convexOn_univ hφ.convexOn] with y _
    refine mul_nonneg (Real.exp_pos _).le ?_
    by_cases hg0 : gradient φ y = 0
    · rw [hg0]; exact h0_nn
    · exact EReal.toReal_nonneg (hpos (gradient φ y) hg0).le
  change 0 < ∫ y, Real.exp (-φ y) * (legendreTransform φ (gradient φ y)).toReal
  rw [(integral_pos_iff_support_of_nonneg_ae hae_nn hint)]
  by_contra hzero
  push Not at hzero
  rw [nonpos_iff_eq_zero] at hzero
  have hae_grad0 : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, gradient φ y = 0 := by
    have hsupp_null : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume,
        Real.exp (-φ y) * (legendreTransform φ (gradient φ y)).toReal = 0 :=
      ae_iff.mpr hzero
    filter_upwards [hsupp_null, ae_differentiableAt_of_convexOn_univ hφ.convexOn] with y hy0 hd
    by_contra hne0
    have hgt : 0 < legendreTransform φ (gradient φ y) := hpos (gradient φ y) hne0
    have htop : legendreTransform φ (gradient φ y) ≠ ⊤ := by
      rw [legendreTransform_gradient_eq hφ.convexOn hd]; exact EReal.coe_ne_top _
    have htr_pos : 0 < (legendreTransform φ (gradient φ y)).toReal :=
      EReal.toReal_pos hgt htop
    have hmul_pos : 0 < Real.exp (-φ y) * (legendreTransform φ (gradient φ y)).toReal :=
      mul_pos (Real.exp_pos _) htr_pos
    exact hmul_pos.ne' hy0
  let e₀ : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_ne : e₀ ≠ 0 := by
    intro h0
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h0
    simp [e₀] at this
  exact he₀_ne (eq_zero_of_ae_inner_gradient_eq_zero hφ
    (hae_grad0.mono fun y hy ↦ by rw [hy, inner_zero_right]))

end Papers.arxiv_2310_12413
