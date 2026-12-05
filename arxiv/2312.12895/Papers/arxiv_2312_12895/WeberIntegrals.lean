module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georg Junker, "On the Path Integral
   Formulation of Wigner-Dunkl Quantum Mechanics", arXiv:2312.12895,
   https://arxiv.org/abs/2312.12895, DOI: https://doi.org/10.1088/1751-8121/ad213d. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.BesselHankel.Kernel
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.FirstKind

import PaperLib.Analysis.Fourier.BesselHankel.HeatKernel
import PaperLib.Analysis.Fourier.BesselHankel.Spectral
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Papers.arxiv_2312_12895.BesselKernel
import TauCeti.Analysis.SpecialFunctions.Pow.Complex

/-!
# Complex Weber's Second Exponential Integral

Formalization of complex Weber's second exponential integral (`\eqref{GR6633/2}`) in both
`MeasureTheory.hankelKernel1D` and `Real.besselJ` forms, used in Section 4 of Georg Junker,
*"On the Path Integral Formulation of Wigner-Dunkl Quantum Mechanics"* (`arXiv:2312.12895v1`),
under standard Lean axioms.

## Main declarations

* `integrableOn_cexp_neg_mul_sq_mul_hankelKernel1D_mul`,
  `integral_cexp_neg_mul_sq_mul_hankelKernel1D_mul`: integrability and exact evaluation of
  complex Weber's second exponential integral for `MeasureTheory.hankelKernel1D`.
* `integrableOn_cexp_neg_mul_sq_mul_besselJ_mul`,
  `integral_cexp_neg_mul_sq_mul_besselJ_mul`: integrability and exact evaluation of complex
  Weber's second exponential integral (`\eqref{GR6633/2}`) for `Real.besselJ`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2312_12895

private lemma integrableOn_rpow_mul_cexp_neg_mul_sq_mul_hankelKernel1D_mul
    {μ : ℝ} (hμ : -1 < μ) {c : ℝ} (hc : 0 < c) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (k : ℕ) :
    IntegrableOn (fun ξ : ℝ ↦ ξ ^ k * Real.exp (-c * ξ ^ 2) *
      |MeasureTheory.hankelKernel1D μ (a * ξ)| * |MeasureTheory.hankelKernel1D μ (b * ξ)| *
      ξ ^ μ) (Set.Ioi 0) volume := by
  obtain ⟨C, hC, hbd⟩ := MeasureTheory.exists_abs_hankelKernel1D_le_one_add_rpow hμ
  have hdom : IntegrableOn (fun ξ : ℝ ↦ C ^ 2 * (ξ ^ (μ + k) * Real.exp (-c * ξ ^ 2) +
      (a + b) * (ξ ^ (μ + k + 1) * Real.exp (-c * ξ ^ 2)) +
      a * b * (ξ ^ (μ + k + 2) * Real.exp (-c * ξ ^ 2)))) (Set.Ioi 0) volume :=
    (((integrableOn_rpow_mul_exp_neg_mul_sq hc (by linarith)).add
      ((integrableOn_rpow_mul_exp_neg_mul_sq hc (by linarith)).const_mul (a + b))).add
      ((integrableOn_rpow_mul_exp_neg_mul_sq hc (by linarith)).const_mul (a * b))).const_mul _
  have hm : Measurable (fun ξ : ℝ ↦ ξ ^ k * Real.exp (-c * ξ ^ 2) *
      |MeasureTheory.hankelKernel1D μ (a * ξ)| * |MeasureTheory.hankelKernel1D μ (b * ξ)| *
      ξ ^ μ) :=
    ((((measurable_id.pow_const k).mul
      (Real.measurable_exp.comp (measurable_const.mul (measurable_id.pow_const 2)))).mul
      (continuous_abs.measurable.comp ((measurable_hankelKernel1D μ).comp
        (measurable_const.mul measurable_id)))).mul
      (continuous_abs.measurable.comp ((measurable_hankelKernel1D μ).comp
        (measurable_const.mul measurable_id)))).mul (measurable_id.pow_const μ)
  refine hdom.mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
  have h1 (u : ℝ) (hu : 0 ≤ u) : (1 + u * ξ) ^ (-μ / 2) ≤ 1 + u * ξ := by
    simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by nlinarith)
      (by linarith : -μ / 2 ≤ 1)
  have hba := (hbd (a * ξ) (mul_nonneg ha hξ.le)).trans (mul_le_mul_of_nonneg_left (h1 a ha) hC.le)
  have hbb := (hbd (b * ξ) (mul_nonneg hb hξ.le)).trans (mul_le_mul_of_nonneg_left (h1 b hb) hC.le)
  have hp0 : ξ ^ (μ + k) = ξ ^ k * ξ ^ μ := by rw [Real.rpow_add hξ, Real.rpow_natCast]; ring
  have hp1 : ξ ^ (μ + k + 1) = ξ * (ξ ^ k * ξ ^ μ) := by
    rw [Real.rpow_add hξ, Real.rpow_one, hp0]; ring
  have hp2 : ξ ^ (μ + k + 2) = ξ ^ 2 * (ξ ^ k * ξ ^ μ) := by
    rw [Real.rpow_add hξ, Real.rpow_two, hp0]; ring
  rw [Real.norm_of_nonneg (by positivity)]
  calc ξ ^ k * Real.exp (-c * ξ ^ 2) * |MeasureTheory.hankelKernel1D μ (a * ξ)| *
        |MeasureTheory.hankelKernel1D μ (b * ξ)| * ξ ^ μ
      ≤ ξ ^ k * Real.exp (-c * ξ ^ 2) * (C * (1 + a * ξ)) * (C * (1 + b * ξ)) * ξ ^ μ := by
        gcongr
    _ = C ^ 2 * (ξ ^ (μ + k) * Real.exp (-c * ξ ^ 2) +
          (a + b) * (ξ ^ (μ + k + 1) * Real.exp (-c * ξ ^ 2)) +
          a * b * (ξ ^ (μ + k + 2) * Real.exp (-c * ξ ^ 2))) := by rw [hp0, hp1, hp2]; ring

/-- Integrability of the complex Weber integrand for `hankelKernel1D` on `(0, ∞)` when
`μ > -1`, `0 < α.re`, and `a, b ≥ 0`. -/
theorem integrableOn_cexp_neg_mul_sq_mul_hankelKernel1D_mul
    {μ : ℝ} (hμ : -1 < μ) {α : ℂ} (hα : 0 < α.re) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntegrableOn (fun ξ : ℝ ↦ Complex.exp (-α * (ξ : ℂ) ^ 2) *
      (MeasureTheory.hankelKernel1D μ (a * ξ) : ℂ) *
      (MeasureTheory.hankelKernel1D μ (b * ξ) : ℂ) * ((ξ ^ μ : ℝ) : ℂ)) (Set.Ioi 0) volume := by
  have hm : Measurable (fun ξ : ℝ ↦ Complex.exp (-α * (ξ : ℂ) ^ 2) *
      (MeasureTheory.hankelKernel1D μ (a * ξ) : ℂ) *
      (MeasureTheory.hankelKernel1D μ (b * ξ) : ℂ) * ((ξ ^ μ : ℝ) : ℂ)) :=
    (((Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.pow_const 2))).mul
      (Complex.continuous_ofReal.measurable.comp ((measurable_hankelKernel1D μ).comp
        (measurable_const.mul measurable_id)))).mul
      (Complex.continuous_ofReal.measurable.comp ((measurable_hankelKernel1D μ).comp
        (measurable_const.mul measurable_id)))).mul
      (Complex.continuous_ofReal.measurable.comp (measurable_id.pow_const μ))
  refine (integrableOn_rpow_mul_cexp_neg_mul_sq_mul_hankelKernel1D_mul hμ hα ha hb 0).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ)
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp,
    show (-α * (ξ : ℂ) ^ 2).re = -α.re * ξ ^ 2 by
      rw [← Complex.ofReal_pow, neg_mul, Complex.neg_re, Complex.re_mul_ofReal, ← neg_mul],
    Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_of_nonneg (Real.rpow_nonneg hξ.le μ), pow_zero, one_mul]

private lemma integral_exp_neg_mul_sq_mul_hankelKernel1D_mul_of_nonneg
    {μ t a b : ℝ} (hμ : -1 < μ) (ht : 0 < t) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-t * ξ ^ 2) * MeasureTheory.hankelKernel1D μ (a * ξ) *
        MeasureTheory.hankelKernel1D μ (b * ξ) * ξ ^ μ =
      (2 : ℝ) ^ (-μ) * t ^ (-(μ + 1) / 2) * Real.exp (-(a ^ 2 + b ^ 2) / (4 * t)) *
        (Complex.regularizedHGFun 0 {(((μ + 1) / 2 : ℝ) : ℂ)}
          (((a * b / (4 * t)) ^ 2 : ℝ) : ℂ)).re := by
  have hzero (u : ℝ) (hu : 0 ≤ u) :
      ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-t * ξ ^ 2) * MeasureTheory.hankelKernel1D μ (0 * ξ) *
          MeasureTheory.hankelKernel1D μ (u * ξ) * ξ ^ μ =
        (2 : ℝ) ^ (-μ) * t ^ (-(μ + 1) / 2) * Real.exp (-(0 ^ 2 + u ^ 2) / (4 * t)) *
          (Complex.regularizedHGFun 0 {(((μ + 1) / 2 : ℝ) : ℂ)}
            (((0 * u / (4 * t)) ^ 2 : ℝ) : ℂ)).re := by
    simp only [zero_mul, MeasureTheory.hankelKernel1D_zero, zero_pow two_ne_zero, zero_add,
      zero_div, Complex.ofReal_zero, Complex.regularizedHGFun_zero_singleton_ofReal_zero_re]
    have hc : ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-t * ξ ^ 2) *
          (2 ^ ((μ - 1) / 2) * Real.Gamma ((μ + 1) / 2))⁻¹ *
          MeasureTheory.hankelKernel1D μ (u * ξ) * ξ ^ μ =
        (2 ^ ((μ - 1) / 2) * Real.Gamma ((μ + 1) / 2))⁻¹ *
          ∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-t * ξ ^ 2) *
            MeasureTheory.hankelKernel1D μ (ξ * u) * ξ ^ μ := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ by rw [mul_comm u ξ]; ring
    rw [hc, MeasureTheory.integral_exp_neg_mul_sq_mul_hankelKernel1D hμ ht hu,
      Real.mul_rpow two_pos.le ht.le, mul_inv,
      show (2 : ℝ) ^ (-μ) = (2 ^ ((μ - 1) / 2))⁻¹ * (2 : ℝ) ^ (-(μ + 1) / 2) by
        rw [← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]; congr 1; ring,
      show t ^ (-(μ + 1) / 2) = (t ^ ((μ + 1) / 2))⁻¹ by
        rw [← Real.rpow_neg ht.le]; congr 1; ring]; ring
  rcases ha.eq_or_lt with rfl | ha0; · exact hzero b hb
  rcases hb.eq_or_lt with rfl | hb0
  · simpa [mul_comm a 0, add_comm (a ^ 2) (0 ^ 2), mul_right_comm] using hzero a ha0.le
  · rw [MeasureTheory.integral_exp_neg_mul_sq_mul_hankelKernel1D_mul hμ ht ha0 hb0,
      MeasureTheory.besselHeatKernel1D_def, Real.besselI_eq_rpow_mul,
      show (μ - 1) / 2 + 1 = (μ + 1) / 2 by ring,
      show a * b / (2 * t) / 2 = a * b / (4 * t) by ring]
    have hab : 0 < a * b := mul_pos ha0 hb0
    have hpow : (2 * t)⁻¹ * (a * b) ^ (-(μ - 1) / 2) * (a * b / (4 * t)) ^ ((μ - 1) / 2) =
        (2 : ℝ) ^ (-μ) * t ^ (-(μ + 1) / 2) := by
      rw [Real.div_rpow hab.le (by positivity), Real.mul_rpow (by norm_num) ht.le,
        show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
      have hcan : (a * b) ^ (-(μ - 1) / 2) * (a * b) ^ ((μ - 1) / 2) = 1 := by
        rw [← Real.rpow_add hab, show -(μ - 1) / 2 + (μ - 1) / 2 = 0 by ring, Real.rpow_zero]
      have h2t : (2 * t)⁻¹ * (2 ^ (2 * ((μ - 1) / 2)) * t ^ ((μ - 1) / 2))⁻¹ =
          (2 : ℝ) ^ (-μ) * t ^ (-(μ + 1) / 2) := by
        rw [mul_inv, mul_inv, ← Real.rpow_neg two_pos.le, ← Real.rpow_neg ht.le,
          ← Real.rpow_neg_one, ← Real.rpow_neg_one, mul_mul_mul_comm, ← Real.rpow_add two_pos,
          ← Real.rpow_add ht]; congr 2 <;> ring
      calc (2 * t)⁻¹ * (a * b) ^ (-(μ - 1) / 2) *
            ((a * b) ^ ((μ - 1) / 2) / (2 ^ (2 * ((μ - 1) / 2)) * t ^ ((μ - 1) / 2)))
          = ((2 * t)⁻¹ * (2 ^ (2 * ((μ - 1) / 2)) * t ^ ((μ - 1) / 2))⁻¹) *
              ((a * b) ^ (-(μ - 1) / 2) * (a * b) ^ ((μ - 1) / 2)) := by ring
        _ = _ := by rw [hcan, mul_one, h2t]
    linear_combination (Complex.regularizedHGFun 0 {(((μ + 1) / 2 : ℝ) : ℂ)}
      (((a * b / (4 * t)) ^ 2 : ℝ) : ℂ)).re * Real.exp (-(a ^ 2 + b ^ 2) / (4 * t)) * hpow

/-- **Complex Weber's second exponential integral** for `hankelKernel1D`: valid for ALL
`μ > -1`, `0 < α.re`, and `0 ≤ a, 0 ≤ b`. -/
theorem integral_cexp_neg_mul_sq_mul_hankelKernel1D_mul
    {μ : ℝ} (hμ : -1 < μ) {α : ℂ} (hα : 0 < α.re) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∫ ξ in Set.Ioi (0 : ℝ), Complex.exp (-α * (ξ : ℂ) ^ 2) *
        (MeasureTheory.hankelKernel1D μ (a * ξ) : ℂ) *
        (MeasureTheory.hankelKernel1D μ (b * ξ) : ℂ) * ((ξ ^ μ : ℝ) : ℂ) =
      (((2 : ℝ) ^ (-μ) : ℝ) : ℂ) * α ^ (-(((μ + 1) / 2 : ℝ) : ℂ)) *
        Complex.exp (-((a ^ 2 + b ^ 2 : ℝ) : ℂ) / (4 * α)) *
        Complex.regularizedHGFun 0 {(((μ + 1) / 2 : ℝ) : ℂ)}
          ((((a * b : ℝ) : ℂ) / (4 * α)) ^ 2) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}
  let F : ℂ → ℝ → ℂ := fun w ξ ↦ Complex.exp (-w * (ξ : ℂ) ^ 2) *
    (MeasureTheory.hankelKernel1D μ (a * ξ) : ℂ) *
    (MeasureTheory.hankelKernel1D μ (b * ξ) : ℂ) * ((ξ ^ μ : ℝ) : ℂ)
  let lhs : ℂ → ℂ := fun w ↦ ∫ ξ in Set.Ioi (0 : ℝ), F w ξ
  let rhs : ℂ → ℂ := fun w ↦ (((2 : ℝ) ^ (-μ) : ℝ) : ℂ) * w ^ (-(((μ + 1) / 2 : ℝ) : ℂ)) *
    Complex.exp (-((a ^ 2 + b ^ 2 : ℝ) : ℂ) / (4 * w)) *
    Complex.regularizedHGFun 0 {(((μ + 1) / 2 : ℝ) : ℂ)} ((((a * b : ℝ) : ℂ) / (4 * w)) ^ 2)
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hlhs_diff : DifferentiableOn ℂ lhs U := fun w₀ hw₀ ↦ by
    have hw₀' : 0 < w₀.re := hw₀
    let c : ℝ := w₀.re / 2
    have hc : 0 < c := half_pos hw₀'
    have hball_re : ∀ w ∈ Metric.ball w₀ c, c ≤ w.re := fun w hw ↦ by
      have hdist : |w₀.re - w.re| < c := by
        simpa [Complex.sub_re] using
          (Complex.abs_re_le_norm (w₀ - w)).trans_lt (mem_ball_iff_norm'.mp hw)
      dsimp [c] at hdist ⊢; linarith [(abs_lt.mp hdist).2]
    let bound : ℝ → ℝ := fun ξ ↦ ξ ^ 2 * Real.exp (-c * ξ ^ 2) *
      |MeasureTheory.hankelKernel1D μ (a * ξ)| * |MeasureTheory.hankelKernel1D μ (b * ξ)| * ξ ^ μ
    let F' : ℂ → ℝ → ℂ := fun w ξ ↦ -(ξ : ℂ) ^ 2 * F w ξ
    have hF_meas : ∀ᶠ w in 𝓝 w₀, AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi 0)) := by
      filter_upwards [Metric.ball_mem_nhds w₀ hc] with w hw
      exact (integrableOn_cexp_neg_mul_sq_mul_hankelKernel1D_mul hμ
        (hc.trans_le (hball_re w hw)) ha hb).1
    have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Set.Ioi 0)) :=
      ((Complex.continuous_ofReal.measurable.pow_const 2).neg.aestronglyMeasurable).mul
        (integrableOn_cexp_neg_mul_sq_mul_hankelKernel1D_mul hμ hw₀' ha hb).1
    have h_bound : ∀ᵐ ξ ∂(volume.restrict (Set.Ioi 0)),
        ∀ w ∈ Metric.ball w₀ c, ‖F' w ξ‖ ≤ bound ξ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ (hξ : 0 < ξ) w hw
      have hw_re : c ≤ w.re := hball_re w hw
      dsimp only [F', F, bound]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hξ.le, Complex.norm_exp,
        show (-w * (ξ : ℂ) ^ 2).re = -w.re * ξ ^ 2 by
          rw [← Complex.ofReal_pow, neg_mul, Complex.neg_re, Complex.re_mul_ofReal, ← neg_mul],
        Complex.norm_real, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_nonneg hξ.le μ)]
      have hexp := Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ξ] : -w.re * ξ ^ 2 ≤ -c * ξ ^ 2)
      simp only [mul_assoc]; gcongr
    have h_diff : ∀ᵐ ξ ∂(volume.restrict (Set.Ioi 0)),
        ∀ w ∈ Metric.ball w₀ c, HasDerivAt (fun z ↦ F z ξ) (F' w ξ) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with ξ _ w _
      exact ((((hasDerivAt_neg w).mul_const ((ξ : ℂ) ^ 2)).cexp.mul_const _).mul_const
        _).mul_const _ |>.congr_deriv (by dsimp only [F', F]; ring)
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hc) hF_meas
      (integrableOn_cexp_neg_mul_sq_mul_hankelKernel1D_mul hμ hw₀' ha hb) hF'_meas h_bound
      (integrableOn_rpow_mul_cexp_neg_mul_sq_mul_hankelKernel1D_mul hμ hc ha hb 2)
      h_diff).2.differentiableAt.differentiableWithinAt
  have hrhs_diff : DifferentiableOn ℂ rhs U := fun w₀ hw₀ ↦ by
    have hw₀_s : w₀ ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inl hw₀)
    have h4w : 4 * w₀ ≠ 0 := mul_ne_zero (by norm_num) (Complex.slitPlane_ne_zero hw₀_s)
    have hpow :=
      ((hasDerivAt_id' w₀).cpow_const (c := -(((μ + 1) / 2 : ℝ) : ℂ)) hw₀_s).differentiableAt
    have hexp := (DifferentiableAt.div (differentiableAt_const (-((a ^ 2 + b ^ 2 : ℝ) : ℂ)))
      ((differentiableAt_const (4 : ℂ)).mul differentiableAt_id) h4w).cexp
    have hhgf := ((Complex.analyticOnNhd_regularizedHGFun_of_card_le (a := (0 : Multiset ℂ))
      (b := {(((μ + 1) / 2 : ℝ) : ℂ)}) (by simp)) _ (Set.mem_univ _)).differentiableAt.comp
      w₀ ((DifferentiableAt.div (differentiableAt_const ((a * b : ℝ) : ℂ))
        ((differentiableAt_const (4 : ℂ)).mul differentiableAt_id) h4w).pow 2)
    exact (((differentiableAt_const _).mul hpow).mul hexp).mul hhgf |>.differentiableWithinAt
  have heq_real : ∀ t : ℝ, 0 < t → lhs (t : ℂ) = rhs (t : ℂ) := fun t ht ↦ by
    have hhgf : (((Complex.regularizedHGFun 0 {(((μ + 1) / 2 : ℝ) : ℂ)}
          (((a * b / (4 * t)) ^ 2 : ℝ) : ℂ)).re : ℝ) : ℂ) =
        Complex.regularizedHGFun 0 {(((μ + 1) / 2 : ℝ) : ℂ)}
          ((((a * b : ℝ) : ℂ) / (4 * (t : ℂ))) ^ 2) := by
      rw [show ((((a * b : ℝ) : ℂ) / (4 * (t : ℂ))) ^ 2) = (((a * b / (4 * t)) ^ 2 : ℝ) : ℂ) by
        push_cast; ring]
      exact Complex.ext rfl (Complex.regularizedHGFun_zero_singleton_ofReal_im _ _).symm
    have hl : lhs (t : ℂ) = ((∫ ξ in Set.Ioi (0 : ℝ), Real.exp (-t * ξ ^ 2) *
        MeasureTheory.hankelKernel1D μ (a * ξ) * MeasureTheory.hankelKernel1D μ (b * ξ) *
        ξ ^ μ : ℝ) : ℂ) := by
      dsimp [lhs, F]; rw [← integral_complex_ofReal]
      exact setIntegral_congr_fun measurableSet_Ioi fun ξ _ ↦ by
        simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
          ← Complex.ofReal_exp]
    rw [hl, integral_exp_neg_mul_sq_mul_hankelKernel1D_mul_of_nonneg hμ ht ha hb]
    dsimp [rhs]; rw [← Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_mul, hhgf, Complex.ofReal_cpow ht.le, Complex.ofReal_exp]; push_cast; ring
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), lhs w = rhs w := by
    rw [Filter.frequently_iff]; intro s hs
    obtain ⟨U₀, hU₀_open, h1U₀, hsub⟩ := mem_nhdsWithin.mp hs
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU₀_open 1 h1U₀
    let ε : ℝ := min (1 / 2) (r / 2)
    have hε : 0 < ε := lt_min (by norm_num) (half_pos hr)
    refine ⟨((1 + ε : ℝ) : ℂ), hsub ⟨hball ?_, fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith⟩, heq_real (1 + ε) (by linarith)⟩
    rw [Metric.mem_ball, dist_eq_norm, show ((1 + ε : ℝ) : ℂ) - 1 = (ε : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg hε.le]
    linarith [min_le_right (1 / 2) (r / 2)]
  exact (hlhs_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hrhs_diff.analyticOnNhd hU_open) (convex_halfSpace_re_gt 0).isPreconnected
    (by simp [U]) hfreq hα

private lemma hankel_besselJ_integrand_eq (μ : ℝ) (α : ℂ) {a b ξ : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hξ : 0 < ξ) :
    (((a * b) ^ μ : ℝ) : ℂ) * (Complex.exp (-α * (ξ : ℂ) ^ 2) *
        (MeasureTheory.hankelKernel1D (2 * μ + 1) (a * ξ) : ℂ) *
        (MeasureTheory.hankelKernel1D (2 * μ + 1) (b * ξ) : ℂ) *
        ((ξ ^ (2 * μ + 1) : ℝ) : ℂ)) =
      (ξ : ℂ) * Complex.exp (-α * (ξ : ℂ) ^ 2) *
        (Real.besselJ μ (a * ξ) : ℂ) * (Real.besselJ μ (b * ξ) : ℂ) := by
  rw [MeasureTheory.hankelKernel1D_of_ne_zero (2 * μ + 1) (mul_pos ha hξ).ne',
    MeasureTheory.hankelKernel1D_of_ne_zero (2 * μ + 1) (mul_pos hb hξ).ne',
    show (2 * μ + 1 - 1) / 2 = μ by ring, show -(2 * μ + 1 - 1) / 2 = -μ by ring]
  have hp : (a * b) ^ μ * ((a * ξ) ^ (-μ) * (b * ξ) ^ (-μ) * ξ ^ (2 * μ + 1)) = ξ := by
    rw [Real.mul_rpow ha.le hb.le, Real.mul_rpow ha.le hξ.le, Real.mul_rpow hb.le hξ.le]
    have ha1 : a ^ μ * a ^ (-μ) = 1 := by rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
    have hb1 : b ^ μ * b ^ (-μ) = 1 := by rw [← Real.rpow_add hb, add_neg_cancel, Real.rpow_zero]
    have hx1 : ξ ^ (-μ) * ξ ^ (-μ) * ξ ^ (2 * μ + 1) = ξ := by
      rw [← Real.rpow_add hξ, ← Real.rpow_add hξ, show -μ + -μ + (2 * μ + 1) = 1 by ring,
        Real.rpow_one]
    calc _
        = (a ^ μ * a ^ (-μ)) * (b ^ μ * b ^ (-μ)) * (ξ ^ (-μ) * ξ ^ (-μ) * ξ ^ (2 * μ + 1)) := by
          ring
      _ = ξ := by rw [ha1, hb1, hx1]; ring
  have hpC : (((a * b) ^ μ : ℝ) : ℂ) * ((((a * ξ) ^ (-μ) : ℝ) : ℂ) *
      (((b * ξ) ^ (-μ) : ℝ) : ℂ) * ((ξ ^ (2 * μ + 1) : ℝ) : ℂ)) = (ξ : ℂ) := by exact_mod_cast hp
  push_cast
  linear_combination Complex.exp (-α * (ξ : ℂ) ^ 2) * (Real.besselJ μ (a * ξ) : ℂ) *
    (Real.besselJ μ (b * ξ) : ℂ) * hpC

/-- Integrability of the complex Weber Bessel-`J` integrand on `(0, ∞)`. -/
theorem integrableOn_cexp_neg_mul_sq_mul_besselJ_mul
    {μ : ℝ} (hμ : -1 < μ) {α : ℂ} (hα : 0 < α.re) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun ξ : ℝ ↦ (ξ : ℂ) * Complex.exp (-α * (ξ : ℂ) ^ 2) *
      (Real.besselJ μ (a * ξ) : ℂ) * (Real.besselJ μ (b * ξ) : ℂ)) (Set.Ioi 0) volume :=
  IntegrableOn.congr_fun
    (Integrable.const_mul
      (integrableOn_cexp_neg_mul_sq_mul_hankelKernel1D_mul (by linarith : -1 < 2 * μ + 1)
        hα ha.le hb.le) (((a * b) ^ μ : ℝ) : ℂ))
    (fun _ hξ ↦ hankel_besselJ_integrand_eq μ α ha hb hξ) measurableSet_Ioi

/-- **Complex Weber's second exponential integral (`\eqref{GR6633/2}`)** for `Real.besselJ`:
for `μ > -1`, `0 < a`, `0 < b`, and `0 < α.re`,
`∫ ξ in Set.Ioi 0, ξ * exp(-α ξ^2) * J_μ(a ξ) * J_μ(b ξ) =
  1 / (2 * α) * exp(-(a^2 + b^2)/(4 * α)) * I_μ((a * b)/(2 * α))`. -/
theorem integral_cexp_neg_mul_sq_mul_besselJ_mul
    {μ : ℝ} (hμ : -1 < μ) {α : ℂ} (hα : 0 < α.re) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ ξ in Set.Ioi (0 : ℝ), (ξ : ℂ) * Complex.exp (-α * (ξ : ℂ) ^ 2) *
        (Real.besselJ μ (a * ξ) : ℂ) * (Real.besselJ μ (b * ξ) : ℂ) =
      1 / (2 * α) * Complex.exp (-((a ^ 2 + b ^ 2 : ℝ) : ℂ) / (4 * α)) *
        Complex.besselI (μ : ℂ) (((a * b : ℝ) : ℂ) / (2 * α)) := by
  have hw := congrArg ((((a * b) ^ μ : ℝ) : ℂ) * ·)
    (integral_cexp_neg_mul_sq_mul_hankelKernel1D_mul (by linarith : -1 < 2 * μ + 1) hα ha.le hb.le)
  rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi
    fun _ hξ ↦ hankel_besselJ_integrand_eq μ α ha hb hξ] at hw
  rw [hw, Complex.besselI_def]
  have hα_ne : α ≠ 0 := fun h ↦ by simp [h] at hα
  have h4α_arg : (4 * α).arg ≠ Real.pi := fun h ↦ by
    have hre := (Complex.arg_eq_pi_iff.mp h).1; simp at hre; linarith
  have hpow_rhs : (((a * b : ℝ) : ℂ) / (2 * α) / 2) ^ (μ : ℂ) =
      (1 / ((4 : ℂ) ^ (μ : ℂ) * α ^ (μ : ℂ))) * (((a * b) ^ μ : ℝ) : ℂ) := by
    rw [show ((a * b : ℝ) : ℂ) / (2 * α) / 2 = ((a * b : ℝ) : ℂ) / (4 * α) by ring,
      ← TauCeti.one_div_cpow_mul_ofReal_rpow h4α_arg (mul_pos ha hb).le μ,
      show (4 : ℂ) * α = ((4 : ℝ) : ℂ) * α by norm_num,
      TauCeti.ofReal_mul_cpow (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have h4pow : (4 : ℂ) ^ (μ : ℂ) = (((2 : ℝ) ^ (2 * μ) : ℝ) : ℂ) := by
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
  have h2pow : (2 : ℝ) ^ (-(2 * μ + 1)) = 2⁻¹ * ((2 : ℝ) ^ (2 * μ))⁻¹ := by
    rw [← Real.rpow_neg_one, ← Real.rpow_neg two_pos.le, ← Real.rpow_add two_pos]; congr 1; ring
  have hα_pow : α ^ (-(((2 * μ + 1 + 1) / 2 : ℝ) : ℂ)) = (α ^ (μ : ℂ) * α)⁻¹ := by
    rw [show -(((2 * μ + 1 + 1) / 2 : ℝ) : ℂ) = -((μ : ℂ) + 1) by push_cast; ring,
      Complex.cpow_neg, Complex.cpow_add _ _ hα_ne, Complex.cpow_one]
  have hα_mu_ne : α ^ (μ : ℂ) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hα_ne)
  have h2_mu_ne : (((2 : ℝ) ^ (2 * μ) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos two_pos _).ne'
  rw [hpow_rhs, h4pow, h2pow, hα_pow,
    show (((2 * μ + 1 + 1) / 2 : ℝ) : ℂ) = (μ : ℂ) + 1 by push_cast; ring,
    show (((a * b : ℝ) : ℂ) / (2 * α) / 2) ^ 2 = (((a * b : ℝ) : ℂ) / (4 * α)) ^ 2 by ring]
  push_cast; field_simp [hα_ne, hα_mu_ne, h2_mu_ne]

end Papers.arxiv_2312_12895

end
