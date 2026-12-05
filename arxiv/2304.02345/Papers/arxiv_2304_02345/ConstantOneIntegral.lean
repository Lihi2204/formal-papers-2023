module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lars Becker, "Sharp Fourier extension for functions with localized support on the circle",
arXiv:2304.02345, https://arxiv.org/abs/2304.02345 (DOI: https://doi.org/10.4171/rmi/1532).
Original paper copyright (c) 2023-2024 Lars Becker, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2304_02345.OctantKernelBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Constant-1 Kernel Integral Lower Bound

Lower bound on the constant-1 integral (`integral_radialKernelWeight_ge`) needed for localized
Step 5 (`\eqref{eq step5}`, Section 2, line 156) of Lars Becker, *Sharp Fourier extension for
functions with localized support on the circle* (`arXiv:2304.02345`).

## Main declarations

- `Papers.arxiv_2304_02345.integral_radialKernelWeight_ge`

## Source correspondence

In `main.tex`:
- Section 2 (`\eqref{eq step5}`, line 156): `integral_radialKernelWeight_ge`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Interval

namespace Papers.arxiv_2304_02345

private lemma sqrt_mul_neg_log_le_two {t : ℝ} (ht0 : 0 < t) :
    Real.sqrt t * (-Real.log t) ≤ 2 := by
  have h1 : -Real.log t = 2 * Real.log (Real.sqrt t)⁻¹ := by
    rw [Real.log_inv, Real.log_sqrt ht0.le]; ring
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr ht0))
  have h3 : Real.sqrt t * ((Real.sqrt t)⁻¹ - 1) ≤ 1 := by
    rw [mul_sub, mul_inv_cancel₀ (Real.sqrt_pos.mpr ht0).ne', mul_one]
    linarith [Real.sqrt_nonneg t]
  have h4 : Real.sqrt t * Real.log (Real.sqrt t)⁻¹ ≤ 1 :=
    (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg t)).trans h3
  have h5 : Real.sqrt t * (-Real.log t) = 2 * (Real.sqrt t * Real.log (Real.sqrt t)⁻¹) := by
    rw [h1]; ring
  linarith

private lemma integral_log_Ioo_zero (b : ℝ) :
    ∫ t in (0 : ℝ)..b, Real.log t = b * Real.log b - b := by
  rw [integral_log]
  ring

private lemma integral_mul_log_Ioo_zero {b : ℝ} (hb : 0 < b) :
    ∫ t in (0 : ℝ)..b, t * Real.log t = b ^ 2 / 2 * Real.log b - b ^ 2 / 4 := by
  have hcont : ContinuousOn (fun t : ℝ ↦ t ^ 2 / 2 * Real.log t - t ^ 2 / 4) (Icc 0 b) := by
    have heq : (fun t : ℝ ↦ t ^ 2 / 2 * Real.log t - t ^ 2 / 4) =
        fun t : ℝ ↦ (t * (t * Real.log t)) / 2 - t ^ 2 / 4 := by ext t; ring
    rw [heq]
    exact (((continuous_id'.mul Real.continuous_mul_log).div_const 2).sub
      ((continuous_id'.pow 2).div_const 4)).continuousOn
  have hd : ∀ t ∈ Ioo (0 : ℝ) b,
      HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 * Real.log s - s ^ 2 / 4) (t * Real.log t) t := by
    intro t ht
    have hlog := Real.hasDerivAt_log ht.1.ne'
    have h1 := (((hasDerivAt_id' t).fun_pow 2).div_const 2).fun_mul hlog
    have h2 := ((hasDerivAt_id' t).fun_pow 2).div_const 4
    convert h1.fun_sub h2 using 1
    field_simp [ht.1.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hcont hd
    (Real.continuous_mul_log.intervalIntegrable 0 b)]
  norm_num

private lemma intervalIntegrable_log_sq {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    IntervalIntegrable (fun t : ℝ ↦ Real.log t ^ 2) volume 0 b := by
  have hbase : IntervalIntegrable (fun t : ℝ ↦ 16 * t ^ (-(1 / 2 : ℝ))) volume 0 b :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2))).const_mul 16
  refine hbase.mono_fun' (Real.measurable_log.pow_const 2).aestronglyMeasurable ?_
  refine (ae_restrict_mem measurableSet_uIoc).mono fun t ht ↦ ?_
  rw [uIoc_of_le hb.le] at ht
  dsimp only
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have ht0 : 0 < t := ht.1
  have ht1 : t ≤ 1 := ht.2.trans hb1
  have hst0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hq_log : Real.sqrt (Real.sqrt t) * (-Real.log t) ≤ 4 := by
    have h1 : Real.sqrt (Real.sqrt t) * (-Real.log t) =
        2 * (Real.sqrt (Real.sqrt t) * (-Real.log (Real.sqrt t))) := by
      rw [Real.log_sqrt ht0.le]; ring
    linarith [sqrt_mul_neg_log_le_two hst0]
  have hnn : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht0.le ht1)
  have hq0 : 0 < Real.sqrt (Real.sqrt t) := Real.sqrt_pos.mpr hst0
  have hlog_le : -Real.log t ≤ 4 * (Real.sqrt (Real.sqrt t))⁻¹ := by
    rw [le_mul_inv_iff₀ hq0, mul_comm]; exact hq_log
  have hsq2 : Real.log t ^ 2 ≤ 16 * (Real.sqrt t)⁻¹ := by
    have h1 : Real.log t ^ 2 = (-Real.log t) ^ 2 := by ring
    have h2 : (-Real.log t) ^ 2 ≤ (4 * (Real.sqrt (Real.sqrt t))⁻¹) ^ 2 :=
      pow_le_pow_left₀ hnn hlog_le 2
    have h3 : (4 * (Real.sqrt (Real.sqrt t))⁻¹) ^ 2 = 16 * (Real.sqrt t)⁻¹ := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hst0.le]
      norm_num
    linarith
  rw [Real.rpow_neg ht0.le, ← Real.sqrt_eq_rpow]
  exact hsq2

private lemma integral_log_sq_Ioo_zero {b : ℝ} (hb : 0 < b) (hb1 : b ≤ 1) :
    ∫ t in (0 : ℝ)..b, Real.log t ^ 2 = b * Real.log b ^ 2 - 2 * b * Real.log b + 2 * b := by
  have hcont_tlog : Continuous (fun t : ℝ ↦ t * Real.log t) := Real.continuous_mul_log
  have hcont_first : ContinuousOn (fun t : ℝ ↦ t * Real.log t ^ 2) (Icc 0 b) := by
    intro t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · have hlim : Tendsto (fun s : ℝ ↦ s * Real.log s ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have heq : ∀ᶠ s : ℝ in nhdsWithin 0 (Ioi 0),
            s * Real.log s ^ 2 = 4 * (Real.sqrt s * Real.log (Real.sqrt s)) ^ 2 := by
          filter_upwards [self_mem_nhdsWithin] with s hs
          have hs0 : 0 < s := hs
          rw [Real.log_sqrt hs0.le, mul_pow, Real.sq_sqrt hs0.le]
          ring
        rw [tendsto_congr' heq]
        have hsq0 : Tendsto Real.sqrt (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
          simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
        have h1 := ((hcont_tlog.tendsto 0).comp hsq0).pow 2 |>.const_mul 4
        simpa using h1
      have hIci : ContinuousWithinAt (fun s : ℝ ↦ s * Real.log s ^ 2) (Ici 0) 0 := by
        rw [ContinuousWithinAt, zero_mul, ← Set.insert_Ioi, nhdsWithin_insert, tendsto_sup]
        refine ⟨?_, hlim⟩
        have hpure := tendsto_pure_nhds (fun s : ℝ ↦ s * Real.log s ^ 2) 0
        rwa [zero_mul] at hpure
      exact hIci.mono Set.Icc_subset_Ici_self
    · exact (continuousAt_id.mul ((Real.continuousAt_log ht0.ne').pow 2)).continuousWithinAt
  have hcont : ContinuousOn (fun t : ℝ ↦ t * Real.log t ^ 2 - 2 * t * Real.log t + 2 * t)
      (Icc 0 b) := by
    have heq : (fun t : ℝ ↦ t * Real.log t ^ 2 - 2 * t * Real.log t + 2 * t) =
        fun t : ℝ ↦ (t * Real.log t ^ 2 - 2 * (t * Real.log t)) + 2 * t := by ext t; ring
    rw [heq]
    exact (hcont_first.sub (continuous_const.mul hcont_tlog).continuousOn).add
      (continuous_const.mul continuous_id).continuousOn
  have hd : ∀ t ∈ Ioo (0 : ℝ) b,
      HasDerivAt (fun s : ℝ ↦ s * Real.log s ^ 2 - 2 * s * Real.log s + 2 * s)
        (Real.log t ^ 2) t := by
    intro t ht
    have hlog := Real.hasDerivAt_log ht.1.ne'
    have h1 := (hasDerivAt_id' t).fun_mul (hlog.fun_pow 2)
    have h2 := ((hasDerivAt_id' t).const_mul 2).fun_mul hlog
    have h3 := (hasDerivAt_id' t).const_mul 2
    convert (h1.fun_sub h2).fun_add h3 using 1
    field_simp [ht.1.ne']
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.le hcont hd
    (intervalIntegrable_log_sq hb hb1)]
  simp

private lemma measurable_rhoFormula : Measurable rhoFormula := by
  have heq : rhoFormula = fun r : ℝ ↦
      if 0 < r ∧ r < 3 ∧ r ≠ 1 then
        (triplePushforwardENNReal (fun _ ↦ 1) (WithLp.toLp 2 ![r, 0])).toReal
      else 0 := by
    ext r; split_ifs with h
    · have hnorm : ‖(WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2))‖ = r := by
        have hsq : ‖(WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = r ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
        nlinarith [norm_nonneg (WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2)), h.1]
      have h2 := triplePushforwardENNReal_one_eq_rhoFormula
        (x := (WithLp.toLp 2 ![r, 0] : EuclideanSpace ℝ (Fin 2)))
        (hnorm.symm ▸ h.1) (hnorm.symm ▸ h.2.1) (hnorm.symm ▸ h.2.2)
      rw [hnorm] at h2
      rw [h2, ENNReal.toReal_ofReal (rhoFormula_nonneg r)]
    · simp [rhoFormula_def, h]
  rw [heq]
  refine Measurable.ite ?_ ((measurable_triplePushforwardENNReal measurable_const).comp
    ((WithLp.measurable_toLp 2 (Fin 2 → ℝ)).comp (measurable_pi_iff.mpr fun i ↦ by
      fin_cases i <;> [exact measurable_id; exact measurable_const]))).ennreal_toReal
    measurable_const
  exact (measurableSet_Ioi (a := (0 : ℝ))).inter
    ((measurableSet_Iio (a := (3 : ℝ))).inter (measurableSet_singleton (1 : ℝ)).compl)

private lemma continuous_complex_polarCoord_symm : Continuous Complex.polarCoord.symm := by
  have heq : (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
      fun p ↦ (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) :=
    funext Complex.polarCoord_symm_apply
  rw [heq]
  fun_prop

private lemma integral_r_mul_rhoFormula_eq :
    IntegrableOn (fun r : ℝ ↦ r * rhoFormula r) (Ioo 0 3) volume ∧
      ∫ r in Ioo (0 : ℝ) 3, r * rhoFormula r = 4 * Real.pi ^ 2 := by
  have h1 := lintegral_radial_rhoFormula_eq (φ := fun _ ↦ (1 : ℝ≥0∞)) measurable_const
  simp only [one_mul] at h1
  have hcube : (∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
      ∫⁻ t₃ in Ioo 0 (2 * Real.pi), (1 : ℝ≥0∞)) = ENNReal.ofReal ((2 * Real.pi) ^ 3) := by
    simp only [setLIntegral_const, Real.volume_Ioo, sub_zero, one_mul]
    rw [← ENNReal.ofReal_mul Real.two_pi_pos.le,
      ← ENNReal.ofReal_mul (mul_nonneg Real.two_pi_pos.le Real.two_pi_pos.le)]
    ring_nf
  rw [hcube] at h1
  let e2ToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm
  have hmp : MeasurePreserving e2ToComplex.symm volume volume := e2ToComplex.symm.measurePreserving
  have hm_r : Measurable rhoFormula := measurable_rhoFormula
  have hmp_eq :
      (∫⁻ z : ℂ, ENNReal.ofReal (rhoFormula ‖e2ToComplex.symm z‖)) =
        ∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (rhoFormula ‖x‖) :=
    hmp.lintegral_comp (ENNReal.measurable_ofReal.comp (hm_r.comp continuous_norm.measurable))
  rw [← hmp_eq, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod ℝ ℝ, setLIntegral_prod] at h1
  · simp only [smul_eq_mul] at h1
    have hrad : ∀ r : ℝ, 0 < r →
        (∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r *
            ENNReal.ofReal (rhoFormula ‖e2ToComplex.symm (Complex.polarCoord.symm (r, φ))‖)) =
        ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (r * rhoFormula r) := by
      intro r hr
      have hcongr : ∀ φ : ℝ,
          ENNReal.ofReal r *
            ENNReal.ofReal (rhoFormula ‖e2ToComplex.symm (Complex.polarCoord.symm (r, φ))‖) =
          ENNReal.ofReal (r * rhoFormula r) := by
        intro φ
        have hn : ‖e2ToComplex.symm (Complex.polarCoord.symm (r, φ))‖ = r := by
          rw [e2ToComplex.symm.norm_map, Complex.norm_polarCoord_symm, abs_of_pos hr]
        rw [hn, ← ENNReal.ofReal_mul hr.le]
      simp_rw [hcongr]
      rw [setLIntegral_const, Real.volume_Ioo,
        show Real.pi - -Real.pi = 2 * Real.pi by ring, mul_comm]
    have hsplit_Ioi : (∫⁻ r in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal r *
          ENNReal.ofReal (rhoFormula ‖e2ToComplex.symm (Complex.polarCoord.symm (r, φ))‖)) =
        ∫⁻ r in Ioo (0 : ℝ) 3,
          ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (r * rhoFormula r) := by
      have hae : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (Ioo 0 3 ∪ Ioi 3 : Set ℝ) := by
        rw [ae_eq_set]; constructor
        · refine measure_mono_null (fun r hr ↦ ?_) (measure_singleton (3 : ℝ))
          simp only [Set.mem_sdiff, mem_Ioi, mem_union, mem_Ioo, not_or, not_and_or,
            not_lt] at hr ⊢
          exact Set.mem_singleton_iff.mpr
            (le_antisymm hr.2.2 (hr.2.1.resolve_left (not_le.mpr hr.1)))
        · refine measure_mono_null (fun r hr ↦ ?_) measure_empty
          simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_Ioi, mem_empty_iff_false] at hr ⊢
          rcases hr with ⟨⟨h0, _⟩ | h3, hnot⟩
          · exact hnot h0
          · exact hnot (by linarith)
      rw [setLIntegral_congr hae, lintegral_union measurableSet_Ioi
        (Set.disjoint_left.mpr fun r (h1 : r ∈ Ioo 0 3) (h2 : r ∈ Ioi 3) ↦ lt_asymm h1.2 h2)]
      have htail : (∫⁻ r in Ioi (3 : ℝ), ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r *
            ENNReal.ofReal
              (rhoFormula ‖e2ToComplex.symm (Complex.polarCoord.symm (r, φ))‖)) = 0 := by
        refine setLIntegral_eq_zero measurableSet_Ioi fun r hr ↦ ?_
        dsimp only [Pi.zero_apply]
        have hr3 : 3 < r := hr
        have hr0 : 0 < r := by linarith
        rw [hrad r hr0, rhoFormula_def, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2.1]),
          mul_zero, ENNReal.ofReal_zero, mul_zero]
      rw [htail, add_zero]
      refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ hrad r hr.1
    have hcm : (∫⁻ r in Ioo (0 : ℝ) 3,
        ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (r * rhoFormula r)) =
        ENNReal.ofReal (2 * Real.pi) *
          ∫⁻ r in Ioo (0 : ℝ) 3, ENNReal.ofReal (r * rhoFormula r) :=
      lintegral_const_mul _ ((measurable_id'.mul hm_r).ennreal_ofReal)
    rw [hsplit_Ioi, hcm] at h1
    have hfin : (∫⁻ r in Ioo (0 : ℝ) 3, ENNReal.ofReal (r * rhoFormula r)) < ⊤ := by
      have hne : ENNReal.ofReal (2 * Real.pi) *
          (∫⁻ r in Ioo (0 : ℝ) 3, ENNReal.ofReal (r * rhoFormula r)) ≠ ⊤ := by
        rw [← h1]; exact ENNReal.ofReal_ne_top
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'] at hne
      exact hne rfl
    have hint : IntegrableOn (fun r : ℝ ↦ r * rhoFormula r) (Ioo 0 3) volume := by
      refine ⟨(measurable_id'.mul hm_r).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : (fun r : ℝ ↦ ‖r * rhoFormula r‖ₑ) =ᵐ[volume.restrict (Ioo 0 3)]
          fun r : ℝ ↦ ENNReal.ofReal (r * rhoFormula r) := by
        refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
        dsimp only
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hr.1.le (rhoFormula_nonneg r))]
      rw [lintegral_congr_ae heq]; exact hfin
    refine ⟨hint, ?_⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hint
          ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
            mul_nonneg hr.1.le (rhoFormula_nonneg r)),
      ← ENNReal.ofReal_mul Real.two_pi_pos.le,
      ENNReal.ofReal_eq_ofReal_iff (by positivity) (mul_nonneg Real.two_pi_pos.le
        (setIntegral_nonneg measurableSet_Ioo fun r hr ↦
          mul_nonneg hr.1.le (rhoFormula_nonneg r)))] at h1
    have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    have hcub : (2 * Real.pi) ^ 3 = (2 * Real.pi) * (4 * Real.pi ^ 2) := by ring
    rw [hcub] at h1
    exact mul_left_cancel₀ h2pi h1.symm
  · exact ((ENNReal.measurable_ofReal.comp continuous_fst.measurable).mul
      (ENNReal.measurable_ofReal.comp (hm_r.comp (continuous_norm.comp
        (e2ToComplex.symm.continuous.comp
          continuous_complex_polarCoord_symm)).measurable))).aemeasurable

private lemma setIntegral_ring_A_eq {F : ℝ → ℝ}
    (hF : IntegrableOn F (Ioo 0 3) volume) :
    IntegrableOn (fun t : ℝ ↦ F (1 - t)) (Ioo 0 (1 / 10)) volume ∧
      IntegrableOn (fun t : ℝ ↦ F (1 + t)) (Ioo 0 (1 / 10)) volume ∧
      (∫ r in Ioo (9 / 10 : ℝ) 1 ∪ Ioo 1 (11 / 10), F r) =
        ∫ t in Ioo (0 : ℝ) (1 / 10), (F (1 - t) + F (1 + t)) := by
  have hdisjA : Disjoint (Ioo (9 / 10 : ℝ) 1) (Ioo 1 (11 / 10)) :=
    Set.disjoint_left.mpr fun r (h1 : r ∈ Ioo (9 / 10) 1) (h2 : r ∈ Ioo 1 (11 / 10)) ↦
      lt_asymm h1.2 h2.1
  have hiA1 : IntegrableOn F (Ioo (9 / 10) 1) volume :=
    hF.mono_set fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hiA2 : IntegrableOn F (Ioo 1 (11 / 10)) volume :=
    hF.mono_set fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hmp_sub : MeasurePreserving (fun t : ℝ ↦ 1 - t) volume volume :=
    Measure.measurePreserving_sub_left volume (1 : ℝ)
  have hemb_sub : MeasurableEmbedding (fun t : ℝ ↦ 1 - t) :=
    (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
  have himg_sub : (fun t : ℝ ↦ 1 - t) '' Ioo (0 : ℝ) (1 / 10) = Ioo (9 / 10) 1 := by
    ext r; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨t, ⟨h0, h1⟩, hr⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h0, h1⟩ ↦ ⟨1 - r, ⟨by linarith, by linarith⟩, sub_sub_cancel 1 r⟩⟩
  have hpre_sub : (fun t : ℝ ↦ 1 - t) ⁻¹' Ioo (9 / 10) 1 = Ioo 0 (1 / 10) := by
    rw [← himg_sub, hemb_sub.injective.preimage_image]
  have hp1 : (∫ r in Ioo (9 / 10 : ℝ) 1, F r) =
      ∫ t in Ioo (0 : ℝ) (1 / 10), F (1 - t) := by
    have h1 : ∫ r in Ioo (9 / 10 : ℝ) 1, F r ∂(Measure.map (fun t : ℝ ↦ 1 - t) volume) =
        ∫ t in (fun t : ℝ ↦ 1 - t) ⁻¹' Ioo (9 / 10) 1, F (1 - t) :=
      hemb_sub.setIntegral_map _ _
    rwa [hmp_sub.map_eq, hpre_sub] at h1
  have hi_t1 : IntegrableOn (fun t : ℝ ↦ F (1 - t)) (Ioo 0 (1 / 10)) volume := by
    have hiA1' : IntegrableOn F (Ioo (9 / 10) 1) (Measure.map (fun t : ℝ ↦ 1 - t) volume) := by
      rwa [hmp_sub.map_eq]
    have h1 := (hemb_sub.integrableOn_map_iff (f := F)).mp hiA1'
    rwa [hpre_sub] at h1
  have hmp_add : MeasurePreserving (fun t : ℝ ↦ 1 + t) volume volume :=
    measurePreserving_add_left volume (1 : ℝ)
  have hemb_add : MeasurableEmbedding (fun t : ℝ ↦ 1 + t) :=
    (Homeomorph.addLeft (1 : ℝ)).measurableEmbedding
  have himg_add : (fun t : ℝ ↦ 1 + t) '' Ioo (0 : ℝ) (1 / 10) = Ioo 1 (11 / 10) := by
    ext r; simp only [mem_image, mem_Ioo]
    exact ⟨fun ⟨t, ⟨h0, h1⟩, hr⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h0, h1⟩ ↦ ⟨r - 1, ⟨by linarith, by linarith⟩, add_sub_cancel 1 r⟩⟩
  have hpre_add : (fun t : ℝ ↦ 1 + t) ⁻¹' Ioo 1 (11 / 10) = Ioo 0 (1 / 10) := by
    rw [← himg_add, hemb_add.injective.preimage_image]
  have hp2 : (∫ r in Ioo (1 : ℝ) (11 / 10), F r) =
      ∫ t in Ioo (0 : ℝ) (1 / 10), F (1 + t) := by
    have h1 : ∫ r in Ioo (1 : ℝ) (11 / 10), F r ∂(Measure.map (fun t : ℝ ↦ 1 + t) volume) =
        ∫ t in (fun t : ℝ ↦ 1 + t) ⁻¹' Ioo 1 (11 / 10), F (1 + t) :=
      hemb_add.setIntegral_map _ _
    rwa [hmp_add.map_eq, hpre_add] at h1
  have hi_t2 : IntegrableOn (fun t : ℝ ↦ F (1 + t)) (Ioo 0 (1 / 10)) volume := by
    have hiA2' : IntegrableOn F (Ioo 1 (11 / 10)) (Measure.map (fun t : ℝ ↦ 1 + t) volume) := by
      rwa [hmp_add.map_eq]
    have h1 := (hemb_add.integrableOn_map_iff (f := F)).mp hiA2'
    rwa [hpre_add] at h1
  refine ⟨hi_t1, hi_t2, ?_⟩
  rw [setIntegral_union hdisjA measurableSet_Ioo hiA1 hiA2, hp1, hp2, ← integral_add hi_t1 hi_t2]

/-- Bounds on the near-singularity ring `A = (9/10, 1) ∪ (1, 11/10)` used in
`integral_radialKernelWeight_ge`. -/
private lemma integral_A_bounds
    (hint_r_rho : IntegrableOn (fun r : ℝ ↦ r * rhoFormula r) (Ioo 0 3) volume)
    (hint_r_rho2 : IntegrableOn (fun r : ℝ ↦ r * rhoFormula r ^ 2) (Ioo 0 3) volume) :
    124 ≤ (∫ r in Ioo (9 / 10 : ℝ) 1 ∪ Ioo 1 (11 / 10), r * rhoFormula r ^ 2) ∧
      (∫ r in Ioo (9 / 10 : ℝ) 1 ∪ Ioo 1 (11 / 10), r * rhoFormula r) ≤ 65 / 10 := by
  have hlog2_ge : 693147 / 1000000 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_le : Real.log 2 ≤ 693148 / 1000000 := by linarith [Real.log_two_lt_d9]
  have hlog10_lo : 2302 / 1000 < Real.log 10 := by
    have h10 : (10 : ℝ) = 2 ^ 3 * (5 / 4) := by norm_num
    rw [h10, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    have h54 : 223 / 1000 < Real.log (5 / 4) := by
      have hp3 : Real.log ((5 / 4 : ℝ) ^ 3) = Real.log 2 + Real.log (125 / 128) := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
      rw [Real.log_pow] at hp3
      have h125 : -(3 / 125 : ℝ) ≤ Real.log (125 / 128) := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 125 / 128)
        linarith
      have h2 := Real.log_two_gt_d9
      push_cast at *; linarith
    have h2 := Real.log_two_gt_d9
    push_cast at *; linarith
  have hlog10_hi : Real.log 10 < 2303 / 1000 := by
    have hp3 : Real.log ((5 / 4 : ℝ) ^ 3) = Real.log 2 + Real.log (125 / 128) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    rw [Real.log_pow] at hp3
    have h125 : Real.log (125 / 128) ≤ -(3 / 128 : ℝ) :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have h10 : (10 : ℝ) = 2 ^ 3 * (5 / 4) := by norm_num
    rw [h10, Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    have h2 := Real.log_two_lt_d9
    push_cast at *; linarith
  have hlog_inv_10 : Real.log (1 / 10) = -Real.log 10 := by rw [one_div, Real.log_inv]
  obtain ⟨hi2_t1, hi2_t2, hA_fold⟩ := setIntegral_ring_A_eq hint_r_rho2
  have hA_lb : 124 ≤ ∫ r in Ioo (9 / 10 : ℝ) 1 ∪ Ioo 1 (11 / 10), r * rhoFormula r ^ 2 := by
    rw [hA_fold, MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    let L : ℝ → ℝ := fun t ↦ -6 * Real.log t + 763 / 100 - (773 / 10) * t
    have hpt_lb : ∀ t ∈ Ioo (0 : ℝ) (1 / 10),
        2 * L t ^ 2 ≤ (1 - t) * rhoFormula (1 - t) ^ 2 + (1 + t) * rhoFormula (1 + t) ^ 2 := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 / 10 := ht.2
      have hL_nn : 0 ≤ L t := by
        dsimp only [L]
        have hlt_log : Real.log t ≤ -Real.log 10 := by
          have h := Real.log_le_log ht0 ht1.le
          rwa [hlog_inv_10] at h
        linarith
      have ht_log_lin : 22 * t * (-Real.log t) ≤ (543 / 10) * t + 11 / 16 := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 32) ht0)
        have hlog32 : Real.log ((1 / 32) / t) = -5 * Real.log 2 - Real.log t := by
          rw [Real.log_div (by norm_num) ht0.ne',
            show (1 / 32 : ℝ) = (2 ^ 5)⁻¹ by norm_num, Real.log_inv, Real.log_pow]
          push_cast; ring
        rw [hlog32] at h1
        have h2 : (22 * t) * (-5 * Real.log 2 - Real.log t) ≤
            (22 * t) * ((1 / 32) / t - 1) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
        have h3 : (22 * t) * ((1 / 32) / t - 1) = 11 / 16 - 22 * t := by
          field_simp [ht0.ne']; ring
        have h4 : (22 * t) * (-5 * Real.log 2 - Real.log t) =
            22 * t * (-Real.log t) - 110 * Real.log 2 * t := by ring
        rw [h3, h4] at h2
        nlinarith
      have hrho_pm : ∀ s : ℝ, |s - 1| = t → L t ≤ rhoFormula s := by
        intro s hs
        have hs1 : s ≠ 1 := fun h ↦ by rw [h, sub_self, abs_zero] at hs; linarith
        have hasy := asymptotics_rhoFormula (by rw [hs]; linarith) hs1
        rw [abs_sub_comm 1 s, hs] at hasy
        have hlow :
            -6 * Real.log t + 12 * Real.log 2 + 22 * t * Real.log t - 23 * t ≤ rhoFormula s := by
          linarith [(abs_le.mp hasy).1]
        have hneg_prod : 22 * t * Real.log t = -(22 * t * (-Real.log t)) := by ring
        dsimp only [L]
        linarith
      have h1 := hrho_pm (1 - t) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos ht0])
      have h2 := hrho_pm (1 + t) (by rw [add_sub_cancel_left, abs_of_pos ht0])
      have hsq1 : L t ^ 2 ≤ rhoFormula (1 - t) ^ 2 := by nlinarith
      have hsq2 : L t ^ 2 ≤ rhoFormula (1 + t) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (rhoFormula (1 - t)), sq_nonneg (rhoFormula (1 + t))]
    have hi_1 : IntervalIntegrable (fun t : ℝ ↦ 72 * Real.log t ^ 2) volume 0 (1 / 10) :=
      (intervalIntegrable_log_sq (by norm_num) (by norm_num)).const_mul 72
    have hi_2 : IntervalIntegrable (fun t : ℝ ↦ (9276 / 5) * (t * Real.log t))
        volume 0 (1 / 10) :=
      (Real.continuous_mul_log.intervalIntegrable 0 (1 / 10)).const_mul (9276 / 5)
    have hi_3 : IntervalIntegrable (fun t : ℝ ↦ -(4578 / 25) * Real.log t) volume 0 (1 / 10) :=
      intervalIntegral.intervalIntegrable_log'.const_mul (-(4578 / 25))
    have hi_4 : IntervalIntegrable (fun t : ℝ ↦ (597529 / 50) * t ^ 2) volume 0 (1 / 10) :=
      ((continuous_pow 2).intervalIntegrable 0 (1 / 10)).const_mul (597529 / 50)
    have hi_5 : IntervalIntegrable (fun t : ℝ ↦ -(589799 / 250) * t) volume 0 (1 / 10) :=
      (continuous_id'.intervalIntegrable 0 (1 / 10)).const_mul (-(589799 / 250))
    have hi_6 : IntervalIntegrable (fun _ : ℝ ↦ (582169 / 5000 : ℝ)) volume 0 (1 / 10) :=
      intervalIntegrable_const
    have hL_eq : (fun t : ℝ ↦ 2 * L t ^ 2) = fun t ↦
        ((((72 * Real.log t ^ 2 + (9276 / 5) * (t * Real.log t)) + -(4578 / 25) * Real.log t) +
          (597529 / 50) * t ^ 2) + -(589799 / 250) * t) + 582169 / 5000 := by
      ext t; dsimp only [L]; ring
    have hint_L : IntervalIntegrable (fun t : ℝ ↦ 2 * L t ^ 2) volume 0 (1 / 10) := by
      rw [hL_eq]
      exact (((((hi_1.add hi_2).add hi_3).add hi_4).add hi_5).add hi_6)
    have hmono : (∫ t in (0 : ℝ)..(1 / 10), 2 * L t ^ 2) ≤
        ∫ t in (0 : ℝ)..(1 / 10),
          ((1 - t) * rhoFormula (1 - t) ^ 2 + (1 + t) * rhoFormula (1 + t) ^ 2) := by
      simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 10),
        ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      exact MeasureTheory.setIntegral_mono_on
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp hint_L)
        (hi2_t1.add hi2_t2) measurableSet_Ioo hpt_lb
    have heval : (∫ t in (0 : ℝ)..(1 / 10), 2 * L t ^ 2) =
        (36 / 5) * Real.log 10 ^ 2 + (5859 / 250) * Real.log 10 + 4785739 / 150000 := by
      rw [hL_eq,
        intervalIntegral.integral_add ((((hi_1.add hi_2).add hi_3).add hi_4).add hi_5) hi_6,
        intervalIntegral.integral_add (((hi_1.add hi_2).add hi_3).add hi_4) hi_5,
        intervalIntegral.integral_add ((hi_1.add hi_2).add hi_3) hi_4,
        intervalIntegral.integral_add (hi_1.add hi_2) hi_3,
        intervalIntegral.integral_add hi_1 hi_2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        smul_eq_mul, sub_zero,
        integral_log_sq_Ioo_zero (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num),
        integral_mul_log_Ioo_zero (by norm_num : (0 : ℝ) < 1 / 10),
        integral_log_Ioo_zero (1 / 10),
        integral_pow, integral_id, hlog_inv_10]
      ring
    rw [heval] at hmono
    nlinarith [sq_nonneg (Real.log 10 - 2302 / 1000)]
  obtain ⟨hi1_t1, hi1_t2, hA1_fold⟩ := setIntegral_ring_A_eq hint_r_rho
  have hA_mass_le : (∫ r in Ioo (9 / 10 : ℝ) 1 ∪ Ioo 1 (11 / 10), r * rhoFormula r) ≤ 65 / 10 := by
    rw [hA1_fold, MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    let U : ℝ → ℝ := fun t ↦ -6 * Real.log t + 12 * Real.log 2 - 22 * t * Real.log t + 23 * t
    have hpt_ub : ∀ t ∈ Ioo (0 : ℝ) (1 / 10),
        (1 - t) * rhoFormula (1 - t) + (1 + t) * rhoFormula (1 + t) ≤ 2 * U t := by
      intro t ht
      have ht0 : 0 < t := ht.1
      have hrho_ub : ∀ s : ℝ, |s - 1| = t → rhoFormula s ≤ U t := by
        intro s hs
        have hs1 : s ≠ 1 := fun h ↦ by rw [h, sub_self, abs_zero] at hs; linarith
        have hasy := asymptotics_rhoFormula (by rw [hs]; linarith [ht.2]) hs1
        rw [abs_sub_comm 1 s, hs] at hasy
        dsimp only [U]
        linarith [(abs_le.mp hasy).2]
      have h1 := hrho_ub (1 - t) (by rw [sub_sub_cancel_left, abs_neg, abs_of_pos ht0])
      have h2 := hrho_ub (1 + t) (by rw [add_sub_cancel_left, abs_of_pos ht0])
      have h1' : (1 - t) * rhoFormula (1 - t) ≤ (1 - t) * U t :=
        mul_le_mul_of_nonneg_left h1 (by linarith [ht.2])
      have h2' : (1 + t) * rhoFormula (1 + t) ≤ (1 + t) * U t :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      linarith
    have hi_a : IntervalIntegrable (fun t : ℝ ↦ -12 * Real.log t) volume 0 (1 / 10) :=
      intervalIntegral.intervalIntegrable_log'.const_mul (-12)
    have hi_b : IntervalIntegrable (fun t : ℝ ↦ -44 * (t * Real.log t)) volume 0 (1 / 10) :=
      (Real.continuous_mul_log.intervalIntegrable 0 (1 / 10)).const_mul (-44)
    have hi_c : IntervalIntegrable (fun t : ℝ ↦ 46 * t) volume 0 (1 / 10) :=
      (continuous_id'.intervalIntegrable 0 (1 / 10)).const_mul 46
    have hi_d : IntervalIntegrable (fun _ : ℝ ↦ 24 * Real.log 2) volume 0 (1 / 10) :=
      intervalIntegrable_const
    have hU_eq : (fun t : ℝ ↦ 2 * U t) =
        fun t ↦ ((-12 * Real.log t + -44 * (t * Real.log t)) + 46 * t) + 24 * Real.log 2 := by
      ext t; dsimp only [U]; ring
    have h_ub_int : IntervalIntegrable (fun t : ℝ ↦ 2 * U t) volume 0 (1 / 10) := by
      rw [hU_eq]
      exact (((hi_a.add hi_b).add hi_c).add hi_d)
    refine (?_ : (∫ t in (0 : ℝ)..(1 / 10),
        ((1 - t) * rhoFormula (1 - t) + (1 + t) * rhoFormula (1 + t))) ≤
        ∫ t in (0 : ℝ)..(1 / 10), 2 * U t).trans ?_
    · simp_rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 10),
        ← MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc]
      exact MeasureTheory.setIntegral_mono_on (hi1_t1.add hi1_t2)
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mp h_ub_int)
        measurableSet_Ioo hpt_ub
    · rw [hU_eq, intervalIntegral.integral_add ((hi_a.add hi_b).add hi_c) hi_d,
        intervalIntegral.integral_add (hi_a.add hi_b) hi_c,
        intervalIntegral.integral_add hi_a hi_b,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
        smul_eq_mul, sub_zero,
        integral_log_Ioo_zero (1 / 10),
        integral_mul_log_Ioo_zero (by norm_num : (0 : ℝ) < 1 / 10),
        integral_id, hlog_inv_10]
      linarith
  exact ⟨hA_lb, hA_mass_le⟩

private lemma weighted_cauchy_schwarz_ge {S : Set ℝ} (hSm : MeasurableSet S)
    (hS : S ⊆ Ioo 0 3)
    (hint_r_rho : IntegrableOn (fun r : ℝ ↦ r * rhoFormula r) (Ioo 0 3) volume)
    (hint_r_rho2 : IntegrableOn (fun r : ℝ ↦ r * rhoFormula r ^ 2) (Ioo 0 3) volume)
    (hSr : 0 < ∫ r in S, r) :
    (∫ r in S, r * rhoFormula r) ^ 2 / (∫ r in S, r) ≤
      ∫ r in S, r * rhoFormula r ^ 2 := by
  let w : ℝ := ∫ r in S, r
  let c : ℝ := (∫ r in S, r * rhoFormula r) / w
  have hw0 : w ≠ 0 := hSr.ne'
  have hcs_nn : 0 ≤ ∫ r in S, r * (rhoFormula r - c) ^ 2 :=
    setIntegral_nonneg hSm fun r hr ↦ mul_nonneg (hS hr).1.le (sq_nonneg _)
  have hiS_r : IntegrableOn (fun r : ℝ ↦ r) S volume :=
    continuous_id'.integrableOn_Icc.mono_set (hS.trans Ioo_subset_Icc_self)
  have hiS_1 : IntegrableOn (fun r : ℝ ↦ r * rhoFormula r) S volume := hint_r_rho.mono_set hS
  have hiS_2 : IntegrableOn (fun r : ℝ ↦ r * rhoFormula r ^ 2) S volume := hint_r_rho2.mono_set hS
  have hexp : (∫ r in S, r * (rhoFormula r - c) ^ 2) =
      (∫ r in S, r * rhoFormula r ^ 2) - 2 * c * (∫ r in S, r * rhoFormula r) +
        c ^ 2 * w := by
    have hcongr : (∫ r in S, r * (rhoFormula r - c) ^ 2) =
        ∫ r in S, (r * rhoFormula r ^ 2 - (2 * c) * (r * rhoFormula r) + (c ^ 2) * r) :=
      setIntegral_congr_fun hSm fun _ _ ↦ by ring
    have hlin := integral_add (hiS_2.sub (hiS_1.const_mul (2 * c))) (hiS_r.const_mul (c ^ 2))
    have hsub := integral_sub hiS_2 (hiS_1.const_mul (2 * c))
    dsimp only [Pi.add_apply, Pi.sub_apply] at hlin hsub
    rw [hcongr, hlin, hsub, integral_const_mul, integral_const_mul]
  rw [hexp] at hcs_nn
  have hc_eq : -2 * c * (∫ r in S, r * rhoFormula r) + c ^ 2 * w =
      -((∫ r in S, r * rhoFormula r) ^ 2 / w) := by
    dsimp only [c]; field_simp [hw0]; ring
  linarith

private lemma integral_B2_mass_le
    (hint_r_rho : IntegrableOn (fun r : ℝ ↦ r * rhoFormula r) (Ioo 0 3) volume) :
    (∫ r in Ioo (5 / 2 : ℝ) 3, r * rhoFormula r) ≤ 71 / 10 := by
  have hae : (Ioo (5 / 2 : ℝ) 3 : Set ℝ) =ᵐ[volume]
      (Ioo (5 / 2) (11 / 4) ∪ Ioo (11 / 4) 3 : Set ℝ) := by
    rw [ae_eq_set]; constructor
    · refine measure_mono_null (fun r hr ↦ ?_) (measure_singleton (11 / 4 : ℝ))
      simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and_or, not_lt] at hr ⊢
      rcases hr with ⟨⟨h1, h2⟩, ha, hb⟩
      exact Set.mem_singleton_iff.mpr
        (le_antisymm (hb.resolve_right (not_le.mpr h2)) (ha.resolve_left (not_le.mpr h1)))
    · refine measure_mono_null (fun r hr ↦ ?_) measure_empty
      simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_empty_iff_false] at hr ⊢
      rcases hr with ⟨⟨h1, h2⟩ | ⟨h1, h2⟩, hnot⟩ <;> exact hnot ⟨by linarith, by linarith⟩
  have hdisj : Disjoint (Ioo (5 / 2 : ℝ) (11 / 4)) (Ioo (11 / 4) 3) :=
    Set.disjoint_left.mpr fun r (h1 : r ∈ Ioo (5 / 2) (11 / 4)) (h2 : r ∈ Ioo (11 / 4) 3) ↦
      lt_asymm h1.2 h2.1
  rw [setIntegral_congr_set hae,
    setIntegral_union hdisj measurableSet_Ioo
      (hint_r_rho.mono_set fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      (hint_r_rho.mono_set fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩)]
  have hnum : 8 * Real.pi ≤ 8 * (31416 / 10000) := by linarith [Real.pi_lt_d4]
  have hp1 : (∫ r in Ioo (5 / 2 : ℝ) (11 / 4), r * rhoFormula r) ≤
      (584 / 100) * ∫ r in Ioo (5 / 2 : ℝ) (11 / 4), r := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (hint_r_rho.mono_set fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      ((continuous_const.mul continuous_id').integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo fun r hr ↦ ?_
    have hrho := rhoFormula_le_of_gt_one (by linarith [hr.1] : 1 < r) (by linarith [hr.2] : r < 3)
    have hsq : 287 / 100 ≤ Real.sqrt ((r - 1) * (3 + r)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 287 / 100)]
      exact Real.sqrt_le_sqrt (by nlinarith [hr.1])
    have hden : (3 / 2) * (287 / 100) ≤ (r - 1) * Real.sqrt ((r - 1) * (3 + r)) :=
      mul_le_mul (by linarith [hr.1]) hsq (by norm_num) (by linarith [hr.1])
    have hub : rhoFormula r ≤ 584 / 100 :=
      (hrho.trans (div_le_div₀ (by positivity) hnum (by norm_num) hden)).trans (by norm_num)
    nlinarith [hr.1]
  have hp2 : (∫ r in Ioo (11 / 4 : ℝ) 3, r * rhoFormula r) ≤
      (454 / 100) * ∫ r in Ioo (11 / 4 : ℝ) 3, r := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (hint_r_rho.mono_set fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      ((continuous_const.mul continuous_id').integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo fun r hr ↦ ?_
    have hrho := rhoFormula_le_of_gt_one (by linarith [hr.1] : 1 < r) hr.2
    have hsq : 317 / 100 ≤ Real.sqrt ((r - 1) * (3 + r)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 317 / 100)]
      exact Real.sqrt_le_sqrt (by nlinarith [hr.1])
    have hden : (7 / 4) * (317 / 100) ≤ (r - 1) * Real.sqrt ((r - 1) * (3 + r)) :=
      mul_le_mul (by linarith [hr.1]) hsq (by norm_num) (by linarith [hr.1])
    have hub : rhoFormula r ≤ 454 / 100 :=
      (hrho.trans (div_le_div₀ (by positivity) hnum (by norm_num) hden)).trans (by norm_num)
    nlinarith [hr.1]
  have hr1 : (∫ r in Ioo (5 / 2 : ℝ) (11 / 4), r) = 21 / 32 := by
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (5 / 2 : ℝ) ≤ 11 / 4), integral_id]
    norm_num
  have hr2 : (∫ r in Ioo (11 / 4 : ℝ) 3, r) = 23 / 32 := by
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (11 / 4 : ℝ) ≤ 3), integral_id]
    norm_num
  rw [hr1] at hp1
  rw [hr2] at hp2
  linarith

/-- **Lower bound on the constant-1 integral**:
`78 / 10 ≤ ((2 * Real.pi) ^ 3)⁻¹ * ∫ θ in cube2Pi3, radialKernelWeight ‖sumThree θ‖`. -/
theorem integral_radialKernelWeight_ge :
    78 / 10 ≤ ((2 * Real.pi) ^ 3)⁻¹ *
      ∫ θ in cube2Pi3, radialKernelWeight ‖sumThree θ‖ := by
  -- 1. Express `∫_{cube2Pi3} radialKernelWeight ‖sumThree θ‖ = (4 / 5) * ∫ x, ρ(‖x‖)^2`
  have hQ_eq := quadraticQ_ofReal_antipodal_tensorCube_eq (u := fun _ : ℝ ↦ (1 : ℝ)) zero_le_one
    measurable_const (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ by norm_num)
  have h1_cube : (fun _ : Fin 3 → ℝ ↦ ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)) =
      fun _ ↦ (1 : ℂ) := by ext; simp
  have h1_wt : (∫ θ in cube2Pi3,
      radialKernelWeight ‖sumThree θ‖ * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2) =
      ∫ θ in cube2Pi3, radialKernelWeight ‖sumThree θ‖ :=
    setIntegral_congr_fun measurableSet_cube2Pi3 fun _ _ ↦ by ring
  rw [h1_cube, quadraticQ_const 1, h1_wt] at hQ_eq
  have hcube_eq : (∫ θ in cube2Pi3, radialKernelWeight ‖sumThree θ‖) =
      (4 / 5 : ℝ) * ∫ x : EuclideanSpace ℝ (Fin 2),
        (triplePushforward (fun _ ↦ (1 : ℂ)) x).re ^ 2 := by linarith
  have hT1_ae : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (triplePushforward (fun _ ↦ (1 : ℂ)) x).re ^ 2) =ᵐ[volume]
      fun x : EuclideanSpace ℝ (Fin 2) ↦ rhoFormula ‖x‖ ^ 2 := by
    have hP1 := integrable_triplePushforward_of_nonneg measurable_const (fun _ ↦ zero_le_one)
      (fun _ _ ↦ rfl) (by
        have hle : ∫⁻ t₁ in Ioo 0 (2 * Real.pi), ∫⁻ t₂ in Ioo 0 (2 * Real.pi),
            ∫⁻ t₃ in Ioo 0 (2 * Real.pi), ENNReal.ofReal 1 < ⊤ := by
          simp only [ENNReal.ofReal_one, setLIntegral_const, Real.volume_Ioo, sub_zero, one_mul]
          exact ENNReal.mul_lt_top
            (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top
        exact hle)
    filter_upwards [hP1.1, triplePushforwardENNReal_one_ae_eq_rhoFormula] with x hx1 hx2
    have h1' : triplePushforward (fun _ ↦ (1 : ℂ)) x =
        ((triplePushforwardENNReal (fun _ ↦ 1) x).toReal : ℂ) := by
      simpa using hx1
    rw [h1', hx2, ENNReal.toReal_ofReal (rhoFormula_nonneg _), Complex.ofReal_re]
  rw [hcube_eq, integral_congr_ae hT1_ae]
  -- 2. Polar coordinates for `∫ x, rhoFormula ‖x‖ ^ 2` and `IntegrableOn` on `Ioo 0 3`
  let e2ToComplex : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ :=
    Complex.orthonormalBasisOneI.repr.symm
  have hmp : MeasurePreserving e2ToComplex.symm volume volume := e2ToComplex.symm.measurePreserving
  have hm_r : Measurable rhoFormula := measurable_rhoFormula
  have hpolar_sq : IntegrableOn (fun r : ℝ ↦ r * rhoFormula r ^ 2) (Ioo 0 3) volume ∧
      (∫ x : EuclideanSpace ℝ (Fin 2), rhoFormula ‖x‖ ^ 2) =
        (2 * Real.pi) * ∫ r in Ioo (0 : ℝ) 3, r * rhoFormula r ^ 2 := by
    have henn := ofReal_integral_eq_lintegral_ofReal integrable_rhoFormula_norm_sq
      (ae_of_all _ fun _ ↦ sq_nonneg _)
    have hmp_eq :
        (∫⁻ z : ℂ, ENNReal.ofReal (rhoFormula ‖e2ToComplex.symm z‖ ^ 2)) =
          ∫⁻ x : EuclideanSpace ℝ (Fin 2), ENNReal.ofReal (rhoFormula ‖x‖ ^ 2) :=
      hmp.lintegral_comp (ENNReal.measurable_ofReal.comp
        ((hm_r.comp continuous_norm.measurable).pow_const 2))
    rw [← hmp_eq, ← Complex.lintegral_comp_polarCoord_symm, polarCoord_target,
      Measure.volume_eq_prod ℝ ℝ, setLIntegral_prod] at henn
    · simp only [smul_eq_mul] at henn
      have hrad : ∀ r : ℝ, 0 < r →
          (∫⁻ φ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal r *
              ENNReal.ofReal
                (rhoFormula ‖e2ToComplex.symm (Complex.polarCoord.symm (r, φ))‖ ^ 2)) =
          ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (r * rhoFormula r ^ 2) := by
        intro r hr
        have hcongr : ∀ φ : ℝ,
            ENNReal.ofReal r *
              ENNReal.ofReal
                (rhoFormula ‖e2ToComplex.symm (Complex.polarCoord.symm (r, φ))‖ ^ 2) =
            ENNReal.ofReal (r * rhoFormula r ^ 2) := by
          intro φ
          have hn : ‖e2ToComplex.symm (Complex.polarCoord.symm (r, φ))‖ = r := by
            rw [e2ToComplex.symm.norm_map, Complex.norm_polarCoord_symm, abs_of_pos hr]
          rw [hn, ← ENNReal.ofReal_mul hr.le]
        simp_rw [hcongr]
        rw [setLIntegral_const, Real.volume_Ioo,
          show Real.pi - -Real.pi = 2 * Real.pi by ring, mul_comm]
      have hsplit_Ioi : (∫⁻ r in Ioi (0 : ℝ), ∫⁻ φ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal r *
            ENNReal.ofReal
              (rhoFormula ‖e2ToComplex.symm (Complex.polarCoord.symm (r, φ))‖ ^ 2)) =
          ∫⁻ r in Ioo (0 : ℝ) 3,
            ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (r * rhoFormula r ^ 2) := by
        have hae : (Ioi (0 : ℝ) : Set ℝ) =ᵐ[volume] (Ioo 0 3 ∪ Ioi 3 : Set ℝ) := by
          rw [ae_eq_set]; constructor
          · refine measure_mono_null (fun r hr ↦ ?_) (measure_singleton (3 : ℝ))
            simp only [Set.mem_sdiff, mem_Ioi, mem_union, mem_Ioo, not_or, not_and_or,
              not_lt] at hr ⊢
            exact Set.mem_singleton_iff.mpr
              (le_antisymm hr.2.2 (hr.2.1.resolve_left (not_le.mpr hr.1)))
          · refine measure_mono_null (fun r hr ↦ ?_) measure_empty
            simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_Ioi, mem_empty_iff_false] at hr ⊢
            rcases hr with ⟨⟨h0, _⟩ | h3, hnot⟩
            · exact hnot h0
            · exact hnot (by linarith)
        rw [setLIntegral_congr hae, lintegral_union measurableSet_Ioi
          (Set.disjoint_left.mpr fun r (h1 : r ∈ Ioo 0 3) (h2 : r ∈ Ioi 3) ↦ lt_asymm h1.2 h2)]
        have htail : (∫⁻ r in Ioi (3 : ℝ), ∫⁻ φ in Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal r *
              ENNReal.ofReal
                (rhoFormula ‖e2ToComplex.symm (Complex.polarCoord.symm (r, φ))‖ ^ 2)) = 0 := by
          refine setLIntegral_eq_zero measurableSet_Ioi fun r hr ↦ ?_
          dsimp only [Pi.zero_apply]
          have hr3 : 3 < r := hr
          have hr0 : 0 < r := by linarith
          rw [hrad r hr0, rhoFormula_def, ite_eq_right_iff.mpr (fun h ↦ by linarith [h.2.1]),
            sq, mul_zero, mul_zero, ENNReal.ofReal_zero, mul_zero]
        rw [htail, add_zero]
        refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ hrad r hr.1
      have hcm : (∫⁻ r in Ioo (0 : ℝ) 3,
          ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (r * rhoFormula r ^ 2)) =
          ENNReal.ofReal (2 * Real.pi) *
            ∫⁻ r in Ioo (0 : ℝ) 3, ENNReal.ofReal (r * rhoFormula r ^ 2) :=
        lintegral_const_mul _ ((measurable_id'.mul (hm_r.pow_const 2)).ennreal_ofReal)
      rw [hsplit_Ioi, hcm] at henn
      have hfin : (∫⁻ r in Ioo (0 : ℝ) 3, ENNReal.ofReal (r * rhoFormula r ^ 2)) < ⊤ := by
        by_contra htop
        rw [not_lt, top_le_iff] at htop
        rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr Real.two_pi_pos).ne'] at henn
        exact ENNReal.ofReal_ne_top henn
      have hint : IntegrableOn (fun r : ℝ ↦ r * rhoFormula r ^ 2) (Ioo 0 3) volume := by
        refine ⟨(measurable_id'.mul (hm_r.pow_const 2)).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_eNorm]
        have heq : (fun r : ℝ ↦ ‖r * rhoFormula r ^ 2‖ₑ) =ᵐ[volume.restrict (Ioo 0 3)]
            fun r : ℝ ↦ ENNReal.ofReal (r * rhoFormula r ^ 2) := by
          refine (ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_
          dsimp only
          rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg hr.1.le (sq_nonneg _))]
        rw [lintegral_congr_ae heq]; exact hfin
      refine ⟨hint, ?_⟩
      rw [← ofReal_integral_eq_lintegral_ofReal hint
            ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
              mul_nonneg hr.1.le (sq_nonneg _)),
        ← ENNReal.ofReal_mul Real.two_pi_pos.le,
        ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
          (mul_nonneg Real.two_pi_pos.le
            (setIntegral_nonneg measurableSet_Ioo fun r hr ↦
              mul_nonneg hr.1.le (sq_nonneg _)))] at henn
      exact henn
    · exact ((ENNReal.measurable_ofReal.comp continuous_fst.measurable).mul
        (ENNReal.measurable_ofReal.comp ((hm_r.comp (continuous_norm.comp
          (e2ToComplex.symm.continuous.comp
            continuous_complex_polarCoord_symm)).measurable).pow_const 2))).aemeasurable
  obtain ⟨hint_r_rho2, hpolar_eq⟩ := hpolar_sq
  rw [hpolar_eq]
  -- 3. Lower bound `∫ r in Ioo 0 3, r * rhoFormula r ^ 2 ≥ 389`
  obtain ⟨hint_r_rho, htot⟩ := integral_r_mul_rhoFormula_eq
  let A : Set ℝ := Ioo (9 / 10) 1 ∪ Ioo 1 (11 / 10)
  let B₁ : Set ℝ := Ioo 0 (9 / 10) ∪ Ioo (11 / 10) (5 / 2)
  let B₂ : Set ℝ := Ioo (5 / 2) 3
  let B : Set ℝ := B₁ ∪ B₂
  have hB1_m : MeasurableSet B₁ := measurableSet_Ioo.union measurableSet_Ioo
  have hB2_m : MeasurableSet B₂ := measurableSet_Ioo
  have hB_m : MeasurableSet B := hB1_m.union hB2_m
  have hB1_sub : B₁ ⊆ Ioo 0 3 := fun r hr ↦ by
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hB2_sub : B₂ ⊆ Ioo 0 3 := fun r hr ↦ ⟨by linarith [hr.1], hr.2⟩
  have hB_sub : B ⊆ Ioo 0 3 := Set.union_subset hB1_sub hB2_sub
  have hA_sub : A ⊆ Ioo 0 3 := fun r hr ↦ by
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]; intro r hA hB
    rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases hB with (⟨h3, h4⟩ | ⟨h3, h4⟩) | ⟨h3, h4⟩ <;> linarith
  have hB12_disj : Disjoint B₁ B₂ := by
    rw [Set.disjoint_left]; intro r h1 h2
    rcases h1 with ⟨_, h1b⟩ | ⟨_, h1b⟩ <;> linarith [h2.1]
  have hAB_ae : (Ioo (0 : ℝ) 3 : Set ℝ) =ᵐ[volume] (A ∪ B : Set ℝ) := by
    rw [ae_eq_set]; constructor
    · refine measure_mono_null (fun r hr ↦ ?_)
        (measure_union_null (measure_singleton (9 / 10 : ℝ))
          (measure_union_null (measure_singleton (1 : ℝ))
            (measure_union_null (measure_singleton (11 / 10 : ℝ))
              (measure_singleton (5 / 2 : ℝ)))))
      simp only [A, B, B₁, B₂, Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and_or,
        not_lt] at hr ⊢
      rcases hr with ⟨⟨h0, h3⟩, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩, hb3⟩
      by_cases h9 : r = 9 / 10
      · exact Or.inl h9
      · by_cases h1 : r = 1
        · exact Or.inr (Or.inl h1)
        · by_cases h11 : r = 11 / 10
          · exact Or.inr (Or.inr (Or.inl h11))
          · by_cases h25 : r = 5 / 2
            · exact Or.inr (Or.inr (Or.inr h25))
            · exfalso
              have hlt9 : 9 / 10 < r :=
                lt_of_le_of_ne (hb1.resolve_left (not_le.mpr h0)) (Ne.symm h9)
              have hlt1 : 1 < r :=
                lt_of_le_of_ne (ha1.resolve_left (not_le.mpr hlt9)) (Ne.symm h1)
              have hlt11 : 11 / 10 < r :=
                lt_of_le_of_ne (ha2.resolve_left (not_le.mpr hlt1)) (Ne.symm h11)
              have hlt25 : 5 / 2 < r :=
                lt_of_le_of_ne (hb2.resolve_left (not_le.mpr hlt11)) (Ne.symm h25)
              linarith [hb3.resolve_left (not_le.mpr hlt25)]
    · refine measure_mono_null (fun r hr ↦ ?_) measure_empty
      simp only [Set.mem_sdiff, mem_union, mem_empty_iff_false] at hr ⊢
      rcases hr with ⟨hA | hB, hnot⟩
      · exact hnot (hA_sub hA)
      · exact hnot (hB_sub hB)
  have hsplit_2 : (∫ r in Ioo (0 : ℝ) 3, r * rhoFormula r ^ 2) =
      (∫ r in A, r * rhoFormula r ^ 2) +
        ((∫ r in B₁, r * rhoFormula r ^ 2) + ∫ r in B₂, r * rhoFormula r ^ 2) := by
    rw [setIntegral_congr_set hAB_ae,
      setIntegral_union hAB_disj hB_m (hint_r_rho2.mono_set hA_sub) (hint_r_rho2.mono_set hB_sub),
      setIntegral_union hB12_disj hB2_m (hint_r_rho2.mono_set hB1_sub)
        (hint_r_rho2.mono_set hB2_sub)]
  have hsplit_1 : (∫ r in Ioo (0 : ℝ) 3, r * rhoFormula r) =
      (∫ r in A, r * rhoFormula r) +
        ((∫ r in B₁, r * rhoFormula r) + ∫ r in B₂, r * rhoFormula r) := by
    rw [setIntegral_congr_set hAB_ae,
      setIntegral_union hAB_disj hB_m (hint_r_rho.mono_set hA_sub) (hint_r_rho.mono_set hB_sub),
      setIntegral_union hB12_disj hB2_m (hint_r_rho.mono_set hB1_sub)
        (hint_r_rho.mono_set hB2_sub)]
  obtain ⟨hA_lb, hA_mass_le⟩ := integral_A_bounds hint_r_rho hint_r_rho2
  have hB2_mass_le : (∫ r in B₂, r * rhoFormula r) ≤ 71 / 10 := integral_B2_mass_le hint_r_rho
  have hB2_mass_nn : 0 ≤ ∫ r in B₂, r * rhoFormula r :=
    setIntegral_nonneg hB2_m fun r hr ↦ mul_nonneg (by linarith [hr.1]) (rhoFormula_nonneg r)
  have hB_mass_ge : 3297 / 100 ≤ (∫ r in B₁, r * rhoFormula r) + ∫ r in B₂, r * rhoFormula r := by
    have hpi_gt : 31415 / 10000 < Real.pi := by linarith [Real.pi_gt_d4]
    have hA_le' : (∫ r in A, r * rhoFormula r) ≤ 65 / 10 := hA_mass_le
    nlinarith [Real.pi_pos]
  have hB1_r : (∫ r in B₁, r) = 117 / 40 := by
    have hdisj1 : Disjoint (Ioo (0 : ℝ) (9 / 10)) (Ioo (11 / 10) (5 / 2)) :=
      Set.disjoint_left.mpr fun r (h1 : r ∈ Ioo 0 (9 / 10)) (h2 : r ∈ Ioo (11 / 10) (5 / 2)) ↦ by
        linarith [h1.2, h2.1]
    dsimp only [B₁]
    rw [setIntegral_union hdisj1 measurableSet_Ioo
        (continuous_id'.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        (continuous_id'.integrableOn_Icc.mono_set Ioo_subset_Icc_self),
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 9 / 10),
      ← intervalIntegral.integral_of_le (by norm_num : (11 / 10 : ℝ) ≤ 5 / 2),
      integral_id, integral_id]
    norm_num
  have hB2_r : (∫ r in B₂, r) = 11 / 8 := by
    dsimp only [B₂]
    rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (5 / 2 : ℝ) ≤ 3), integral_id]
    norm_num
  have hcs1 := weighted_cauchy_schwarz_ge hB1_m hB1_sub hint_r_rho hint_r_rho2
    (by rw [hB1_r]; norm_num)
  have hcs2 := weighted_cauchy_schwarz_ge hB2_m hB2_sub hint_r_rho hint_r_rho2
    (by rw [hB2_r]; norm_num)
  rw [hB1_r] at hcs1
  rw [hB2_r] at hcs2
  have hB_lb : 265 ≤ (∫ r in B₁, r * rhoFormula r ^ 2) + ∫ r in B₂, r * rhoFormula r ^ 2 := by
    nlinarith [sq_nonneg ((∫ r in B₁, r * rhoFormula r) - 2587 / 100),
      sq_nonneg ((∫ r in B₂, r * rhoFormula r) - 71 / 10)]
  have hA_lb' : 124 ≤ ∫ r in A, r * rhoFormula r ^ 2 := hA_lb
  have htot_sq : 389 ≤ ∫ r in Ioo (0 : ℝ) 3, r * rhoFormula r ^ 2 := by linarith
  have hpi_lt : Real.pi < 31416 / 10000 := by linarith [Real.pi_lt_d4]
  have h2pi_ne : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
  have halg : ((2 * Real.pi) ^ 3)⁻¹ * ((4 / 5 : ℝ) * ((2 * Real.pi) *
      ∫ r in Ioo (0 : ℝ) 3, r * rhoFormula r ^ 2)) =
      (∫ r in Ioo (0 : ℝ) 3, r * rhoFormula r ^ 2) / (5 * Real.pi ^ 2) := by
    field_simp [h2pi_ne]; ring
  rw [halg]
  refine (le_div_iff₀ (by positivity)).mpr ?_
  nlinarith [Real.pi_pos]

end Papers.arxiv_2304_02345
