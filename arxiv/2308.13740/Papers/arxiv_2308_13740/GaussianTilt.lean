module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qian-Qian Zhou, Han Zhao, Ze-Chun Hu,
   Renming Song, "Some new results on Gaussian product inequalities", arXiv:2308.13740,
   https://arxiv.org/abs/2308.13740, DOI: https://doi.org/10.1016/j.jmaa.2023.127907. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.Real
import PaperLib.Probability.Moments.GaussianProductBivariate
import Mathlib.Analysis.MeanInequalities
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gamma Representation, Gaussian Tilting, Regularization, and Wei's Inequalities

This module formalizes the core analytic tools used across the proofs in
Qian-Qian Zhou, Han Zhao, Ze-Chun Hu, and Renming Song,
*Some new results on Gaussian product inequalities* (`arXiv:2308.13740`):

* The Gamma integral representation `|u| ^ (-α) = Γ(1 + α / 2)⁻¹ ∫₀^∞ exp(-t^(2/α) u²) dt`
  (equation `p-th-2-a` in `main.tex`) in both Bochner and
  extended-nonnegative (`ℝ≥0∞`) forms, together with its evaluation against the standard normal
  law.
* The multivariate Gaussian quadratic tilting identity (equations `p-th-2-b` and `proo-th-1-a`),
  diagonal covariance regularization `S + (m + 1)⁻¹ • 1 → S`, the closed-form Laplace transform
  `𝔼[exp(-∑ dᵢ Xᵢ²)] = det(I + 2 T S)^(-1/2)`, and integrability of negative-exponent Gaussian
  products.
* Wei's (2014) negative-exponent bivariate Gaussian product inequality (equation `a3`) and
  Cholesky upper bound (used for Remark 1.4(ii) / eq. `(1.12)`).

## Main declarations

* `Papers.arxiv_2308_13740.rpow_neg_eq_integral_exp_neg_rpow` and
  `Papers.arxiv_2308_13740.ennreal_rpow_neg_eq_lintegral_exp_neg_rpow`
* `Papers.arxiv_2308_13740.lintegral_one_add_two_rpow_neg_half`,
  `Papers.arxiv_2308_13740.integrableOn_one_add_two_rpow_neg_half`, and
  `Papers.arxiv_2308_13740.integral_one_add_two_rpow_neg_half`
* `Papers.arxiv_2308_13740.posDef_inv_add_two_smul_diagonal`,
  `Papers.arxiv_2308_13740.det_one_add_two_smul_diagonal_mul_pos`, and
  `Papers.arxiv_2308_13740.det_inv_add_two_smul_diagonal_div`
* `Papers.arxiv_2308_13740.lintegral_exp_neg_quad_mul_multivariateGaussian`,
  `Papers.arxiv_2308_13740.integral_exp_neg_quad_mul_multivariateGaussian`,
  `Papers.arxiv_2308_13740.tendsto_integral_exp_neg_quad_mul_reg`, and
  `Papers.arxiv_2308_13740.integral_exp_neg_quad_multivariateGaussian`
* `Papers.arxiv_2308_13740.lintegral_prod_rpow_neg_multivariateGaussian_eq`,
  `Papers.arxiv_2308_13740.integrable_prod_rpow_neg_of_posDef`, and
  `Papers.arxiv_2308_13740.integrable_abs_rpow_neg_mul_prod_abs_rpow`
* `Papers.arxiv_2308_13740.wei_neg_gpi_two_lintegral`,
  `Papers.arxiv_2308_13740.wei_neg_gpi_two`, and
  `Papers.arxiv_2308_13740.wei_cholesky_upper_bound`

## Source correspondence

Corresponds to `main.tex`, equations `p-th-2-a`, `p-th-2-b`,
`proo-th-1-a`, `a3`, and Remark 1.4(ii) (`arXiv:2308.13740`).

## Axioms

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

open scoped NNReal ENNReal Real RealInnerProductSpace Matrix
open MeasureTheory Filter Topology ProbabilityTheory

namespace Papers.arxiv_2308_13740

/-! ### Part 1: Gamma Integral Representation (`p-th-2-a`) -/

private lemma ae_ne_zero_gaussianReal {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    ∀ᵐ x : ℝ ∂gaussianReal μ v, x ≠ 0 := by
  have : NullSingletonClass (gaussianReal μ v) := nullSingletonClass_gaussianReal hv
  rw [ae_iff]
  simp

private lemma lintegral_ofReal_abs_rpow_gaussianReal {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ∫⁻ x : ℝ, (ENNReal.ofReal |x|) ^ (-α) ∂gaussianReal 0 1 =
      ENNReal.ofReal (∫ x : ℝ, |x| ^ (-α) ∂gaussianReal 0 1) := by
  have hint := integrable_abs_rpow_gaussianReal_of_neg_one_lt one_ne_zero
    (α := -α) (by linarith [hα.2])
  rw [ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg x) _)]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ne_zero_gaussianReal one_ne_zero] with x hx
  exact ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hx)

private lemma integral_Ioi_exp_neg_rpow {α : ℝ} (hα : 0 < α) :
    ∫ w in Set.Ioi (0 : ℝ), Real.exp (-w ^ (2 / α)) = Real.Gamma (1 + α / 2) := by
  have hp : 0 < 2 / α := by positivity
  have h1 := TauCeti.integral_abs_rpow_mul_exp_neg_abs_rpow hp (q := (0 : ℝ)) (by norm_num)
  simp only [Real.rpow_zero, one_mul, zero_add] at h1
  have h2 := integral_comp_abs (f := fun w : ℝ ↦ Real.exp (-w ^ (2 / α)))
  rw [h2] at h1
  have hG : Real.Gamma (1 + α / 2) = (α / 2) * Real.Gamma (α / 2) := by
    rw [add_comm, Real.Gamma_add_one (by positivity)]
  have hdiv : 2 / (2 / α) = α := by field_simp [hα.ne']
  have harg : 1 / (2 / α) = α / 2 := by field_simp [hα.ne']
  rw [hdiv, harg] at h1
  linarith

/-- Gamma integral representation for negative powers of `|u|` (`α > 0`, `u ≠ 0`):
`|u| ^ (-α) = Γ(1 + α / 2)⁻¹ ∫₀^∞ exp(-t^(2 / α) u²) dt`. -/
theorem rpow_neg_eq_integral_exp_neg_rpow {α u : ℝ} (hα : 0 < α) (hu : u ≠ 0) :
    |u| ^ (-α) =
      (Real.Gamma (1 + α / 2))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ (2 / α) * u ^ 2)) := by
  have hu_pos : 0 < |u| := abs_pos.mpr hu
  have hb : 0 < |u| ^ α := Real.rpow_pos_of_pos hu_pos α
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi
    (g := fun w : ℝ ↦ Real.exp (-w ^ (2 / α))) 0 hb
  simp only [mul_zero, smul_eq_mul, integral_Ioi_exp_neg_rpow hα] at hsub
  have hcongr : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(t ^ (2 / α) * u ^ 2)) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(|u| ^ α * t) ^ (2 / α)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have hpow : (|u| ^ α * t) ^ (2 / α) = t ^ (2 / α) * u ^ 2 := by
      rw [Real.mul_rpow hb.le (le_of_lt ht), ← Real.rpow_mul hu_pos.le,
        mul_div_cancel₀ _ hα.ne', show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        sq_abs, mul_comm]
    rw [hpow]
  have hGpos : 0 < Real.Gamma (1 + α / 2) := Real.Gamma_pos_of_pos (by positivity)
  rw [hcongr, hsub, ← Real.rpow_neg hu_pos.le, ← mul_assoc, mul_comm _ (|u| ^ (-α)), mul_assoc,
    inv_mul_cancel₀ hGpos.ne', mul_one]

/-- Extended-nonnegative (`ℝ≥0∞`) Gamma integral representation for negative powers of `|u|`
(`α > 0`), valid for every `u : ℝ` including `u = 0` (where both sides equal `⊤`). -/
theorem ennreal_rpow_neg_eq_lintegral_exp_neg_rpow {α : ℝ} (hα : 0 < α) (u : ℝ) :
    (ENNReal.ofReal |u|) ^ (-α) =
      ENNReal.ofReal ((Real.Gamma (1 + α / 2))⁻¹) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-(t ^ (2 / α) * u ^ 2))) := by
  have hGpos : 0 < Real.Gamma (1 + α / 2) := Real.Gamma_pos_of_pos (by positivity)
  by_cases hu : u = 0
  · subst hu
    simp only [abs_zero, ENNReal.ofReal_zero, sq, mul_zero, neg_zero, Real.exp_zero,
      ENNReal.ofReal_one, lintegral_const, MeasurableSet.univ, Measure.restrict_apply,
      Set.univ_inter, Real.volume_Ioi, one_mul]
    rw [ENNReal.zero_rpow_of_neg (by linarith),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hGpos)).ne']
  · have hu_pos : 0 < |u| := abs_pos.mpr hu
    have hb : 0 < |u| ^ α := Real.rpow_pos_of_pos hu_pos α
    have hp : 0 < 2 / α := by positivity
    have hbase : Integrable (fun w : ℝ ↦ Real.exp (-|w| ^ (2 / α))) volume := by
      have h := (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff hp (q := (0 : ℝ))).mpr
        (by norm_num)
      simpa [Real.rpow_zero] using h
    have hcomp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(t ^ (2 / α) * u ^ 2))) (Set.Ioi 0) := by
      refine (hbase.comp_mul_left' hb.ne').integrableOn.congr_fun (fun t ht ↦ ?_)
        measurableSet_Ioi
      have ht_pos : 0 < t := ht
      have hpow : |(|u| ^ α * t)| ^ (2 / α) = t ^ (2 / α) * u ^ 2 := by
        rw [abs_of_pos (mul_pos hb ht_pos), Real.mul_rpow hb.le ht_pos.le,
          ← Real.rpow_mul hu_pos.le, mul_div_cancel₀ _ hα.ne',
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs, mul_comm]
      dsimp only
      rw [hpow]
    rw [ENNReal.ofReal_rpow_of_pos hu_pos, rpow_neg_eq_integral_exp_neg_rpow hα hu,
      ENNReal.ofReal_mul (inv_nonneg.mpr hGpos.le),
      ofReal_integral_eq_lintegral_ofReal hcomp (.of_forall fun _ ↦ (Real.exp_pos _).le)]

private lemma integral_exp_neg_mul_shift_sq_gaussianReal {a : ℝ} (ha : 0 ≤ a) (μ s : ℝ) :
    ∫ z : ℝ, Real.exp (-(a * (μ + s * z) ^ 2)) ∂gaussianReal 0 1 =
      (1 + 2 * a * s ^ 2) ^ (-(1 : ℝ) / 2) *
        Real.exp (-(a * μ ^ 2 / (1 + 2 * a * s ^ 2))) := by
  set D : ℝ := 1 + 2 * a * s ^ 2 with hD_def
  have hDpos : 0 < D := by
    have : 0 ≤ 2 * a * s ^ 2 := by positivity
    linarith
  set m : ℝ := -(2 * a * s * μ / D) with hm_def
  set v : ℝ≥0 := ⟨D⁻¹, inv_nonneg.mpr hDpos.le⟩
  have hvne : v ≠ 0 := fun h0 ↦ (inv_pos.mpr hDpos).ne' (congr_arg NNReal.toReal h0)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have hpt : ∀ z : ℝ,
      gaussianPDFReal 0 1 z • Real.exp (-(a * (μ + s * z) ^ 2)) =
        (D ^ (-(1 : ℝ) / 2) * Real.exp (-(a * μ ^ 2 / D))) * gaussianPDFReal m v z := by
    intro z
    simp only [gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    have hvcoe : (v : ℝ) = D⁻¹ := rfl
    rw [hvcoe]
    have hsqrt : (√(2 * π))⁻¹ = D ^ (-(1 : ℝ) / 2) * (√(2 * π * D⁻¹))⁻¹ := by
      have h1 : √(2 * π * D⁻¹) = √(2 * π) * (√D)⁻¹ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_inv]
      have h2 : D ^ (-(1 : ℝ) / 2) = (√D)⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hDpos.le]; congr 1; ring
      have hpi : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hsD : √D ≠ 0 := (Real.sqrt_pos.mpr hDpos).ne'
      rw [h1, h2]
      field_simp [hpi, hsD]
    have hexp : -(z ^ 2) / 2 + -(a * (μ + s * z) ^ 2) =
        -(a * μ ^ 2 / D) + -((z - m) ^ 2) / (2 * D⁻¹) := by
      rw [hm_def]
      have hD_eq : D = 1 + 2 * a * s ^ 2 := rfl
      field_simp [hDpos.ne']
      rw [hD_eq]
      ring
    calc
      (√(2 * π))⁻¹ * Real.exp (-(z ^ 2) / 2) * Real.exp (-(a * (μ + s * z) ^ 2))
          = (√(2 * π))⁻¹ * Real.exp (-(z ^ 2) / 2 + -(a * (μ + s * z) ^ 2)) := by
              rw [mul_assoc, ← Real.exp_add]
      _ = (D ^ (-(1 : ℝ) / 2) * (√(2 * π * D⁻¹))⁻¹) *
            (Real.exp (-(a * μ ^ 2 / D)) * Real.exp (-((z - m) ^ 2) / (2 * D⁻¹))) := by
              rw [hsqrt, hexp, Real.exp_add]
      _ = D ^ (-(1 : ℝ) / 2) * Real.exp (-(a * μ ^ 2 / D)) *
            ((√(2 * π * D⁻¹))⁻¹ * Real.exp (-((z - m) ^ 2) / (2 * D⁻¹))) := by ring
  simp_rw [hpt]
  rw [integral_const_mul, integral_gaussianPDFReal_eq_one m hvne, mul_one]

/-- Extended-nonnegative identity equating the Gamma-tilted integral of `(1 + 2 t^(2/α))^(-1/2)`
to the `-α`-th absolute moment of the standard normal distribution (`α ∈ (0, 1)`). -/
theorem lintegral_one_add_two_rpow_neg_half {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    ENNReal.ofReal ((Real.Gamma (1 + α / 2))⁻¹) *
        ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + 2 * t ^ (2 / α)) ^ (-(1 : ℝ) / 2)) =
      ∫⁻ x : ℝ, (ENNReal.ofReal |x|) ^ (-α) ∂gaussianReal 0 1 := by
  have hα0 : 0 < α := hα.1
  simp_rw [ennreal_rpow_neg_eq_lintegral_exp_neg_rpow hα0]
  rw [lintegral_const_mul _ (by fun_prop)]
  congr 1
  have hm : AEMeasurable
      (Function.uncurry fun x t : ℝ ↦ ENNReal.ofReal (Real.exp (-(t ^ (2 / α) * x ^ 2))))
      ((gaussianReal 0 1).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    (by fun_prop : Measurable
      (Function.uncurry fun x t : ℝ ↦
        ENNReal.ofReal (Real.exp (-(t ^ (2 / α) * x ^ 2))))).aemeasurable
  rw [lintegral_lintegral_swap hm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ha : 0 ≤ t ^ (2 / α) := Real.rpow_nonneg (le_of_lt ht) _
  have hint : Integrable (fun x : ℝ ↦ Real.exp (-(t ^ (2 / α) * x ^ 2))) (gaussianReal 0 1) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  have hval := integral_exp_neg_mul_shift_sq_gaussianReal ha 0 1
  simp only [zero_add, one_mul, one_pow, mul_one, zero_pow two_ne_zero, mul_zero, zero_div,
    neg_zero, Real.exp_zero] at hval
  rw [hval]

/-- Integrability of `t ↦ (1 + 2 t^(2/α))^(-1/2)` on `(0, ∞)` for `α ∈ (0, 1)`. -/
theorem integrableOn_one_add_two_rpow_neg_half {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IntegrableOn (fun t : ℝ ↦ (1 + 2 * t ^ (2 / α)) ^ (-(1 : ℝ) / 2)) (Set.Ioi (0 : ℝ)) := by
  have hα0 : 0 < α := hα.1
  have hGpos : 0 < Real.Gamma (1 + α / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hfin_rhs : ∫⁻ x : ℝ, (ENNReal.ofReal |x|) ^ (-α) ∂gaussianReal 0 1 < ⊤ := by
    rw [lintegral_ofReal_abs_rpow_gaussianReal hα]
    exact ENNReal.ofReal_lt_top
  rw [← lintegral_one_add_two_rpow_neg_half hα] at hfin_rhs
  have hfin_lhs :
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + 2 * t ^ (2 / α)) ^ (-(1 : ℝ) / 2)) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (inv_pos.mpr hGpos)).ne'] at hfin_rhs
    exact lt_irrefl _ hfin_rhs
  refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
  have heq : ∫⁻ t in Set.Ioi (0 : ℝ), ‖(1 + 2 * t ^ (2 / α)) ^ (-(1 : ℝ) / 2)‖ₑ =
      ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 + 2 * t ^ (2 / α)) ^ (-(1 : ℝ) / 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ht0 : 0 ≤ t := le_of_lt ht
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  rwa [HasFiniteIntegral, heq]

/-- Bochner identity relating `∫₀^∞ (1 + 2 t^(2/α))^(-1/2) dt` to `𝔼[|Z|^(-α)]` for `Z ~ N(0, 1)`
and `α ∈ (0, 1)`. -/
theorem integral_one_add_two_rpow_neg_half {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    (Real.Gamma (1 + α / 2))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), (1 + 2 * t ^ (2 / α)) ^ (-(1 : ℝ) / 2) =
      ∫ x : ℝ, |x| ^ (-α) ∂gaussianReal 0 1 := by
  have hα0 : 0 < α := hα.1
  have hGpos : 0 < Real.Gamma (1 + α / 2) := Real.Gamma_pos_of_pos (by positivity)
  have hint_l := integrableOn_one_add_two_rpow_neg_half hα
  have hnn_l : 0 ≤ ∫ t in Set.Ioi (0 : ℝ), (1 + 2 * t ^ (2 / α)) ^ (-(1 : ℝ) / 2) :=
    setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
      have ht0 : 0 ≤ t := le_of_lt ht
      exact Real.rpow_nonneg (by positivity) _
  have hnn_r : 0 ≤ ∫ x : ℝ, |x| ^ (-α) ∂gaussianReal 0 1 :=
    integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg x) _
  have hl := lintegral_one_add_two_rpow_neg_half hα
  rw [lintegral_ofReal_abs_rpow_gaussianReal hα,
    ← ofReal_integral_eq_lintegral_ofReal hint_l
      ((ae_restrict_iff' measurableSet_Ioi).mpr (.of_forall fun t ht ↦ by
        have ht0 : 0 ≤ t := le_of_lt ht
        exact Real.rpow_nonneg (by positivity) _)),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hGpos.le)] at hl
  exact (ENNReal.ofReal_eq_ofReal_iff (mul_nonneg (inv_nonneg.mpr hGpos.le) hnn_l) hnn_r).mp hl

/-! ### Part 2: Core Gaussian Tilting Identity and Regularization -/

/-- If `S` is positive definite and `d ≥ 0` entrywise, then `S⁻¹ + 2 • diag(d)` is positive
definite. -/
theorem posDef_inv_add_two_smul_diagonal {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    (S⁻¹ + (2 : ℝ) • Matrix.diagonal d).PosDef :=
  hS.inv.add_posSemidef ((Matrix.posSemidef_diagonal_iff.mpr hd).smul (by norm_num : (0 : ℝ) ≤ 2))

/-- If `S` is positive definite and `d ≥ 0` entrywise, then `(S⁻¹ + 2 • diag(d))⁻¹` is positive
definite. -/
theorem posDef_inv_add_two_smul_diagonal_inv {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ((S⁻¹ + (2 : ℝ) • Matrix.diagonal d)⁻¹).PosDef :=
  (posDef_inv_add_two_smul_diagonal hS hd).inv

/-- For any positive-semidefinite matrix `S` and nonnegative vector `d`,
`0 < det(I + 2 • diag(d) * S)`. -/
theorem det_one_add_two_smul_diagonal_mul_pos {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    0 < (1 + (2 : ℝ) • (Matrix.diagonal d * S)).det := by
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ √(d i))
  have hDD : D * D = Matrix.diagonal d := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    exact Real.mul_self_sqrt (hd i)
  have hsym : Dᵀ = D := Matrix.diagonal_transpose _
  have hcomm : (1 + (2 : ℝ) • (Matrix.diagonal d * S)).det =
      (1 + (2 : ℝ) • (D * S * D)).det := by
    rw [← hDD, Matrix.mul_assoc, ← smul_mul_assoc, Matrix.det_one_add_mul_comm]
    congr 1
    simp only [Matrix.mul_assoc, mul_smul_comm]
  rw [hcomm]
  have hDSD : (D * S * D).PosSemidef := by
    simpa [hsym, Matrix.mul_assoc] using hS.conjTranspose_mul_mul_same D
  have hpd : (1 + (2 : ℝ) • (D * S * D)).PosDef :=
    Matrix.PosDef.one.add_posSemidef (hDSD.smul (by norm_num : (0 : ℝ) ≤ 2))
  exact hpd.det_pos

/-- Determinant identity `det((S⁻¹ + 2 • diag(d))⁻¹) / det(S) = det(I + 2 • diag(d) * S)⁻¹`
for positive definite `S` and arbitrary `d`. -/
theorem det_inv_add_two_smul_diagonal_div {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (d : Fin n → ℝ) :
    ((S⁻¹ + (2 : ℝ) • Matrix.diagonal d)⁻¹).det / S.det =
      ((1 + (2 : ℝ) • (Matrix.diagonal d * S)).det)⁻¹ := by
  have hmul : (S⁻¹ + (2 : ℝ) • Matrix.diagonal d) * S =
      1 + (2 : ℝ) • (Matrix.diagonal d * S) := by
    rw [add_mul, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hS.det_pos.ne'), smul_mul_assoc]
  have hdet := congr_arg Matrix.det hmul
  rw [Matrix.det_mul] at hdet
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', ← hdet, div_eq_mul_inv, mul_inv, mul_comm]

private lemma inner_diagonal_toEuclideanLin {n : ℕ} (d : Fin n → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, (Matrix.diagonal d).toEuclideanLin x⟫ = ∑ i : Fin n, d i * (x i) ^ 2 := by
  simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    Matrix.mulVec_diagonal, RCLike.inner_apply, conj_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma multivariateGaussianPDFReal_tilt {n : ℕ} {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Probability.multivariateGaussianPDFReal 0 S x *
        Real.exp (-∑ i : Fin n, d i * (x i) ^ 2) =
      (1 + (2 : ℝ) • (Matrix.diagonal d * S)).det ^ (-(1 : ℝ) / 2) *
        TauCeti.Probability.multivariateGaussianPDFReal 0
          (S⁻¹ + (2 : ℝ) • Matrix.diagonal d)⁻¹ x := by
  set A : Matrix (Fin n) (Fin n) ℝ := S⁻¹ + (2 : ℝ) • Matrix.diagonal d with hA_def
  have hA : A.PosDef := posDef_inv_add_two_smul_diagonal hS hd
  have hAinv : A⁻¹⁻¹ = A :=
    Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hdet_pos : 0 < (1 + (2 : ℝ) • (Matrix.diagonal d * S)).det :=
    det_one_add_two_smul_diagonal_mul_pos hS.posSemidef hd
  have hdet_eq : S.det = (1 + (2 : ℝ) • (Matrix.diagonal d * S)).det * A⁻¹.det := by
    have hdiv := det_inv_add_two_smul_diagonal_div hS d
    rw [← hA_def] at hdiv
    have h1 : A⁻¹.det * (1 + (2 : ℝ) • (Matrix.diagonal d * S)).det = S.det := by
      have := congr_arg (· * (S.det * (1 + (2 : ℝ) • (Matrix.diagonal d * S)).det)) hdiv
      field_simp [hS.det_pos.ne', hdet_pos.ne'] at this
      linarith
    linarith
  have hdet_rpow : S.det ^ (-(1 : ℝ) / 2) =
      (1 + (2 : ℝ) • (Matrix.diagonal d * S)).det ^ (-(1 : ℝ) / 2) *
        A⁻¹.det ^ (-(1 : ℝ) / 2) := by
    rw [hdet_eq, Real.mul_rpow hdet_pos.le hA.inv.det_pos.le]
  have hquad : ⟪x, A.toEuclideanLin x⟫ =
      ⟪x, S⁻¹.toEuclideanLin x⟫ + 2 * ∑ i : Fin n, d i * (x i) ^ 2 := by
    rw [hA_def, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, inner_add_right,
      inner_smul_right, inner_diagonal_toEuclideanLin]
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  simp only [sub_zero, hAinv, hquad, hdet_rpow]
  have hexp : Real.exp (-⟪x, S⁻¹.toEuclideanLin x⟫ / 2) *
      Real.exp (-∑ i : Fin n, d i * (x i) ^ 2) =
      Real.exp (-(⟪x, S⁻¹.toEuclideanLin x⟫ + 2 * ∑ i : Fin n, d i * (x i) ^ 2) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  calc
    (2 * π) ^ (-(Fintype.card (Fin n) : ℝ) / 2) *
        ((1 + (2 : ℝ) • (Matrix.diagonal d * S)).det ^ (-(1 : ℝ) / 2) *
          A⁻¹.det ^ (-(1 : ℝ) / 2)) *
        Real.exp (-⟪x, S⁻¹.toEuclideanLin x⟫ / 2) *
        Real.exp (-∑ i : Fin n, d i * (x i) ^ 2)
        = (1 + (2 : ℝ) • (Matrix.diagonal d * S)).det ^ (-(1 : ℝ) / 2) *
            ((2 * π) ^ (-(Fintype.card (Fin n) : ℝ) / 2) * A⁻¹.det ^ (-(1 : ℝ) / 2) *
              (Real.exp (-⟪x, S⁻¹.toEuclideanLin x⟫ / 2) *
                Real.exp (-∑ i : Fin n, d i * (x i) ^ 2))) := by ring
    _ = _ := by rw [hexp]

/-- Core `ℝ≥0∞` Gaussian tilting identity: multiplying the density of `multivariateGaussian 0 S`
by `exp(-∑ dᵢ xᵢ²)` produces `det(I + 2 diag(d) S)^(-1/2)` times
`multivariateGaussian 0 (S⁻¹ + 2 diag(d))⁻¹`. -/
theorem lintegral_exp_neg_quad_mul_multivariateGaussian {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    {g : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-∑ i : Fin n, d i * (x i) ^ 2)) * g x
        ∂multivariateGaussian 0 S =
      ENNReal.ofReal ((1 + (2 : ℝ) • (Matrix.diagonal d * S)).det ^ (-(1 : ℝ) / 2)) *
        ∫⁻ y, g y ∂multivariateGaussian 0 (S⁻¹ + (2 : ℝ) • Matrix.diagonal d)⁻¹ := by
  have hS' : ((S⁻¹ + (2 : ℝ) • Matrix.diagonal d)⁻¹).PosDef :=
    posDef_inv_add_two_smul_diagonal_inv hS hd
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS' 0,
    lintegral_withDensity_eq_lintegral_mul volume
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S) (by fun_prop),
    lintegral_withDensity_eq_lintegral_mul volume
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 _) hg,
    ← lintegral_const_mul _
      ((TauCeti.Probability.measurable_multivariateGaussianPDF 0 _).mul hg)]
  refine lintegral_congr fun x ↦ ?_
  simp only [Pi.mul_apply, TauCeti.Probability.multivariateGaussianPDF_def]
  rw [← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S x),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg
      (det_one_add_two_smul_diagonal_mul_pos hS.posSemidef hd).le _),
    multivariateGaussianPDFReal_tilt hS hd x]

/-- Core Bochner Gaussian tilting identity for an arbitrary function
`g : EuclideanSpace ℝ (Fin n) → ℝ`. -/
theorem integral_exp_neg_quad_mul_multivariateGaussian {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x, Real.exp (-∑ i : Fin n, d i * (x i) ^ 2) * g x ∂multivariateGaussian 0 S =
      (1 + (2 : ℝ) • (Matrix.diagonal d * S)).det ^ (-(1 : ℝ) / 2) *
        ∫ y, g y ∂multivariateGaussian 0 (S⁻¹ + (2 : ℝ) • Matrix.diagonal d)⁻¹ := by
  have hS' : ((S⁻¹ + (2 : ℝ) • Matrix.diagonal d)⁻¹).PosDef :=
    posDef_inv_add_two_smul_diagonal_inv hS hd
  rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS' 0,
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S)
      (.of_forall fun x ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0 S x),
    integral_withDensity_eq_integral_toReal_smul
      (TauCeti.Probability.measurable_multivariateGaussianPDF 0 _)
      (.of_forall fun x ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0 _ x),
    ← integral_const_mul]
  congr 1
  ext x
  simp only [TauCeti.Probability.toReal_multivariateGaussianPDF, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, multivariateGaussianPDFReal_tilt hS hd x]

private lemma multivariateGaussian_add_smul_one_eq_map_prod {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {ε : ℝ} (hε : 0 ≤ ε) :
    multivariateGaussian 0 (S + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      ((multivariateGaussian 0 S).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))).map
        (fun p ↦ p.1 + √ε • p.2) := by
  have hSe : (S + ε • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    hS.add (Matrix.PosSemidef.one.smul hε)
  refine Measure.ext_of_charFun ?_
  ext t
  have hmeas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      p.1 + √ε • p.2) := by fun_prop
  rw [charFun_multivariateGaussian hSe, charFun_apply, integral_map hmeas.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (⟪x, t⟫ * Complex.I)) _)]
  have hsplit : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      Complex.exp (⟪p.1 + √ε • p.2, t⟫ * Complex.I) =
        Complex.exp (⟪p.1, t⟫ * Complex.I) *
          Complex.exp (⟪p.2, √ε • t⟫ * Complex.I) := fun p ↦ by
    rw [inner_add_left, inner_smul_left, ← inner_smul_right, Complex.ofReal_add, add_mul,
      Complex.exp_add]
    simp
  simp_rw [hsplit]
  rw [MeasureTheory.integral_prod_mul
      (fun x : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (⟪x, t⟫ * Complex.I))
      (fun z : EuclideanSpace ℝ (Fin n) ↦ Complex.exp (⟪z, √ε • t⟫ * Complex.I)),
    ← charFun_apply, ← charFun_apply, charFun_multivariateGaussian hS, charFun_stdGaussian]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add]
  congr 1
  have hnorm : ‖√ε • t‖ ^ 2 = t ⬝ᵥ (ε • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ t := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg ε), mul_pow,
      Real.sq_sqrt hε, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul,
      EuclideanSpace.norm_sq_eq]
    congr 1
    simp only [dotProduct, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_congr rfl fun i _ ↦ sq _
  have hquad : t ⬝ᵥ (S + ε • (1 : Matrix (Fin n) (Fin n) ℝ)) *ᵥ t =
      t ⬝ᵥ S *ᵥ t + ‖√ε • t‖ ^ 2 := by
    rw [Matrix.add_mulVec, dotProduct_add, hnorm]
  rw [hquad, Complex.ofReal_add]
  push_cast
  ring

private lemma integrable_one_add_norm_pow_gaussian {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) [IsGaussian μ] (k : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖) ^ k) μ := by
  have hk : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ k) μ :=
    (IsGaussian.memLp_id μ k (by simp)).integrable_norm_pow'
  have hbound : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (2 : ℝ) ^ k * (1 + ‖x‖ ^ k)) μ :=
    ((integrable_const (1 : ℝ)).add hk).const_mul _
  refine hbound.mono' (by fun_prop) (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hm : 1 + ‖x‖ ≤ 2 * max 1 ‖x‖ := by
    linarith [le_max_left (1 : ℝ) ‖x‖, le_max_right (1 : ℝ) ‖x‖]
  have hmax : (max (1 : ℝ) ‖x‖) ^ k ≤ 1 + ‖x‖ ^ k := by
    rcases le_total (1 : ℝ) ‖x‖ with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h, one_pow]; linarith [pow_nonneg (norm_nonneg x) k]
  calc
    (1 + ‖x‖) ^ k ≤ (2 * max 1 ‖x‖) ^ k := pow_le_pow_left₀ (by positivity) hm k
    _ = 2 ^ k * (max 1 ‖x‖) ^ k := mul_pow _ _ _
    _ ≤ 2 ^ k * (1 + ‖x‖ ^ k) := mul_le_mul_of_nonneg_left hmax (by positivity)

/-- Regularization limit: for any positive-semidefinite `S`, nonnegative `d`, and continuous
polynomial-growth function `g`, the tilted expectation under
`multivariateGaussian 0 (S + (m+1)⁻¹ • 1)` converges to that under `multivariateGaussian 0 S`. -/
theorem tendsto_integral_exp_neg_quad_mul_reg {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_cont : Continuous g)
    (hg_poly : ∃ (C : ℝ) (k : ℕ), ∀ x, |g x| ≤ C * (1 + ‖x‖) ^ k) :
    Tendsto (fun m : ℕ ↦
      ∫ x, Real.exp (-∑ i : Fin n, d i * (x i) ^ 2) * g x
        ∂multivariateGaussian 0 (S + ((m : ℝ) + 1)⁻¹ • 1))
      atTop
      (𝓝 (∫ x, Real.exp (-∑ i : Fin n, d i * (x i) ^ 2) * g x
        ∂multivariateGaussian 0 S)) := by
  rcases hg_poly with ⟨C, k, hC⟩
  let μ : Measure (EuclideanSpace ℝ (Fin n)) := multivariateGaussian 0 S
  let γ : Measure (EuclideanSpace ℝ (Fin n)) := stdGaussian (EuclideanSpace ℝ (Fin n))
  let h : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ Real.exp (-∑ i : Fin n, d i * (x i) ^ 2) * g x
  have hh_cont : Continuous h := by dsimp only [h]; fun_prop
  have hrew : ∀ m : ℕ,
      ∫ x, h x ∂multivariateGaussian 0 (S + ((m : ℝ) + 1)⁻¹ • 1) =
        ∫ p, h (p.1 + √(((m : ℝ) + 1)⁻¹) • p.2) ∂(μ.prod γ) := fun m ↦ by
    rw [multivariateGaussian_add_smul_one_eq_map_prod hS (by positivity),
      integral_map (by fun_prop) hh_cont.aestronglyMeasurable]
  have hlim : ∫ x, h x ∂μ = ∫ p, h p.1 ∂(μ.prod γ) := by
    have h1 := MeasureTheory.integral_prod_mul (μ := μ) (ν := γ) h (fun _ ↦ (1 : ℝ))
    simp only [mul_one, integral_const, probReal_univ, one_smul] at h1
    exact h1.symm
  change Tendsto (fun m : ℕ ↦ ∫ x, h x ∂multivariateGaussian 0 (S + ((m : ℝ) + 1)⁻¹ • 1))
    atTop (𝓝 (∫ x, h x ∂μ))
  simp_rw [hrew]
  rw [hlim]
  let bound : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun p ↦ |C| * (3 : ℝ) ^ k * (1 + ‖p.1‖ ^ k + ‖p.2‖ ^ k)
  have hbound_int : Integrable bound (μ.prod γ) := by
    have h1 : Integrable (fun _ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ (1 : ℝ))
        (μ.prod γ) := integrable_const 1
    have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖p.1‖ ^ k) (μ.prod γ) := by
      have hk := (IsGaussian.memLp_id μ k (by simp)).integrable_norm_pow'
      simpa using hk.mul_prod (integrable_const (1 : ℝ) : Integrable _ γ)
    have h3 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖p.2‖ ^ k) (μ.prod γ) := by
      have hk := (IsGaussian.memLp_id γ k (by simp)).integrable_norm_pow'
      simpa using (integrable_const (1 : ℝ) : Integrable _ μ).mul_prod hk
    exact ((h1.add h2).add h3).const_mul (|C| * (3 : ℝ) ^ k)
  refine tendsto_integral_of_dominated_convergence bound
    (fun m ↦ (hh_cont.comp (by fun_prop)).aestronglyMeasurable) hbound_int
    (fun m ↦ .of_forall fun p ↦ ?_) (.of_forall fun p ↦ ?_)
  · dsimp only [h, bound]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hexp_le : Real.exp (-∑ i : Fin n, d i * ((p.1 + √((m : ℝ) + 1)⁻¹ • p.2) i) ^ 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr
        (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _)))
    have hr_le : √((m : ℝ) + 1)⁻¹ ≤ 1 :=
      Real.sqrt_le_one.mpr (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]))
    have hnorm_le : 1 + ‖p.1 + √((m : ℝ) + 1)⁻¹ • p.2‖ ≤ 3 * max 1 (max ‖p.1‖ ‖p.2‖) := by
      have htri : ‖p.1 + √((m : ℝ) + 1)⁻¹ • p.2‖ ≤ ‖p.1‖ + ‖p.2‖ := by
        calc
          ‖p.1 + √((m : ℝ) + 1)⁻¹ • p.2‖
              ≤ ‖p.1‖ + ‖√((m : ℝ) + 1)⁻¹ • p.2‖ := norm_add_le _ _
          _ = ‖p.1‖ + √((m : ℝ) + 1)⁻¹ * ‖p.2‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
          _ ≤ ‖p.1‖ + 1 * ‖p.2‖ := by
                linarith [mul_le_mul_of_nonneg_right hr_le (norm_nonneg p.2)]
          _ = ‖p.1‖ + ‖p.2‖ := by rw [one_mul]
      linarith [le_max_left (1 : ℝ) (max ‖p.1‖ ‖p.2‖),
        le_trans (le_max_left ‖p.1‖ ‖p.2‖) (le_max_right (1 : ℝ) (max ‖p.1‖ ‖p.2‖)),
        le_trans (le_max_right ‖p.1‖ ‖p.2‖) (le_max_right (1 : ℝ) (max ‖p.1‖ ‖p.2‖))]
    have hmax_pow : (max (1 : ℝ) (max ‖p.1‖ ‖p.2‖)) ^ k ≤ 1 + ‖p.1‖ ^ k + ‖p.2‖ ^ k := by
      have hn1 : 0 ≤ ‖p.1‖ ^ k := pow_nonneg (norm_nonneg _) k
      have hn2 : 0 ≤ ‖p.2‖ ^ k := pow_nonneg (norm_nonneg _) k
      rcases le_total (1 : ℝ) (max ‖p.1‖ ‖p.2‖) with h1 | h1
      · rw [max_eq_right h1]
        rcases le_total ‖p.1‖ ‖p.2‖ with h2 | h2
        · rw [max_eq_right h2]; linarith
        · rw [max_eq_left h2]; linarith
      · rw [max_eq_left h1, one_pow]; linarith
    calc
      Real.exp (-∑ i : Fin n, d i * ((p.1 + √((m : ℝ) + 1)⁻¹ • p.2) i) ^ 2) *
          |g (p.1 + √((m : ℝ) + 1)⁻¹ • p.2)|
          ≤ 1 * (C * (1 + ‖p.1 + √((m : ℝ) + 1)⁻¹ • p.2‖) ^ k) :=
            mul_le_mul hexp_le (hC _) (abs_nonneg _) zero_le_one
      _ ≤ |C| * (3 * max 1 (max ‖p.1‖ ‖p.2‖)) ^ k := by
            rw [one_mul]
            exact mul_le_mul (le_abs_self C)
              (pow_le_pow_left₀ (by positivity) hnorm_le k) (by positivity) (abs_nonneg C)
      _ = |C| * 3 ^ k * (max 1 (max ‖p.1‖ ‖p.2‖)) ^ k := by rw [mul_pow, mul_assoc]
      _ ≤ |C| * 3 ^ k * (1 + ‖p.1‖ ^ k + ‖p.2‖ ^ k) :=
            mul_le_mul_of_nonneg_left hmax_pow (by positivity)
  · have hsqrt0 : Tendsto (fun m : ℕ ↦ √(((m : ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      rw [← Real.sqrt_zero]
      exact (Real.continuous_sqrt.tendsto 0).comp hinv
    have hpt : Tendsto (fun m : ℕ ↦ p.1 + √(((m : ℝ) + 1)⁻¹) • p.2) atTop (𝓝 p.1) := by
      simpa only [zero_smul, add_zero] using tendsto_const_nhds.add (hsqrt0.smul_const p.2)
    exact (hh_cont.tendsto p.1).comp hpt

/-- Closed-form quadratic Laplace transform for any centered multivariate Gaussian law with
positive-semidefinite covariance `S` and nonnegative weights `d`:
`𝔼[exp(-∑ dᵢ Xᵢ²)] = det(I + 2 diag(d) S)^(-1/2)`. -/
theorem integral_exp_neg_quad_multivariateGaussian {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {d : Fin n → ℝ} (hd : ∀ i, 0 ≤ d i) :
    ∫ x, Real.exp (-∑ i : Fin n, d i * (x i) ^ 2) ∂multivariateGaussian 0 S =
      (1 + (2 : ℝ) • (Matrix.diagonal d * S)).det ^ (-(1 : ℝ) / 2) := by
  have h1 := tendsto_integral_exp_neg_quad_mul_reg hS hd (g := fun _ ↦ (1 : ℝ)) continuous_const
    ⟨1, 0, fun _ ↦ by norm_num⟩
  simp only [mul_one] at h1
  have hval : ∀ m : ℕ,
      ∫ x, Real.exp (-∑ i : Fin n, d i * (x i) ^ 2)
          ∂multivariateGaussian 0 (S + ((m : ℝ) + 1)⁻¹ • 1) =
        (1 + (2 : ℝ) • (Matrix.diagonal d * (S + ((m : ℝ) + 1)⁻¹ • 1))).det ^ (-(1 : ℝ) / 2) := by
    intro m
    have hSm : (S + ((m : ℝ) + 1)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ)).PosDef := by
      rw [add_comm]
      exact (Matrix.PosDef.one.smul (by positivity : (0 : ℝ) < ((m : ℝ) + 1)⁻¹)).add_posSemidef hS
    have hm := integral_exp_neg_quad_mul_multivariateGaussian hSm hd (fun _ ↦ (1 : ℝ))
    simpa [integral_const, probReal_univ] using hm
  simp_rw [hval] at h1
  have hmat : Tendsto (fun m : ℕ ↦ S + ((m : ℝ) + 1)⁻¹ • (1 : Matrix (Fin n) (Fin n) ℝ))
      atTop (𝓝 S) := by
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.add (hinv.smul_const (1 : Matrix (Fin n) (Fin n) ℝ))
  have hdet_tendsto : Tendsto
      (fun m : ℕ ↦ (1 + (2 : ℝ) • (Matrix.diagonal d * (S + ((m : ℝ) + 1)⁻¹ • 1))).det)
      atTop (𝓝 (1 + (2 : ℝ) • (Matrix.diagonal d * S)).det) := by
    have hcont : Continuous (fun A : Matrix (Fin n) (Fin n) ℝ ↦
        (1 + (2 : ℝ) • (Matrix.diagonal d * A)).det) :=
      continuous_id.matrix_det.comp
        (continuous_const.add ((continuous_const.matrix_mul continuous_id).const_smul (2 : ℝ)))
    exact (hcont.tendsto S).comp hmat
  have h2 : Tendsto
      (fun m : ℕ ↦ (1 + (2 : ℝ) • (Matrix.diagonal d * (S + ((m : ℝ) + 1)⁻¹ • 1))).det ^
        (-(1 : ℝ) / 2))
      atTop (𝓝 ((1 + (2 : ℝ) • (Matrix.diagonal d * S)).det ^ (-(1 : ℝ) / 2))) :=
    (ContinuousAt.rpow_const (continuousAt_id)
      (Or.inl (det_one_add_two_smul_diagonal_mul_pos hS hd).ne')).tendsto.comp hdet_tendsto
  exact tendsto_nhds_unique h1 h2

/-- Tonelli representation of the `ℝ≥0∞` expectation of a negative-exponent Gaussian product
`∏ i, |Xᵢ|^(-αᵢ)` for any positive-semidefinite covariance matrix `S` and `αᵢ > 0`. -/
theorem lintegral_prod_rpow_neg_multivariateGaussian_eq {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef)
    {α : Fin n → ℝ} (hα : ∀ i, 0 < α i) :
    ∫⁻ x, (∏ i : Fin n, (ENNReal.ofReal |x i|) ^ (-α i)) ∂multivariateGaussian 0 S =
      ENNReal.ofReal ((∏ i : Fin n, Real.Gamma (1 + α i / 2))⁻¹) *
        ∫⁻ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
          ENNReal.ofReal
            ((1 + (2 : ℝ) • (Matrix.diagonal (fun i ↦ t i ^ (2 / α i)) * S)).det ^
              (-(1 : ℝ) / 2))
          ∂(Measure.pi fun _ : Fin n ↦ volume) := by
  have hGpos : ∀ i : Fin n, 0 < Real.Gamma (1 + α i / 2) := fun i ↦
    Real.Gamma_pos_of_pos (by linarith [hα i])
  have hprod_G : ∏ i : Fin n, ENNReal.ofReal ((Real.Gamma (1 + α i / 2))⁻¹) =
      ENNReal.ofReal ((∏ i : Fin n, Real.Gamma (1 + α i / 2))⁻¹) := by
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ inv_nonneg.mpr (hGpos i).le),
      Finset.prod_inv_distrib]
  have hpt : ∀ x : EuclideanSpace ℝ (Fin n),
      ∏ i : Fin n, (ENNReal.ofReal |x i|) ^ (-α i) =
        ENNReal.ofReal ((∏ i : Fin n, Real.Gamma (1 + α i / 2))⁻¹) *
          ∫⁻ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
            ENNReal.ofReal (Real.exp (-∑ i : Fin n, t i ^ (2 / α i) * (x i) ^ 2))
            ∂(Measure.pi fun _ : Fin n ↦ volume) := by
    intro x
    calc
      ∏ i : Fin n, (ENNReal.ofReal |x i|) ^ (-α i)
          = ∏ i : Fin n, (ENNReal.ofReal ((Real.Gamma (1 + α i / 2))⁻¹) *
              ∫⁻ t in Set.Ioi (0 : ℝ),
                ENNReal.ofReal (Real.exp (-(t ^ (2 / α i) * (x i) ^ 2)))) :=
            Finset.prod_congr rfl fun i _ ↦
              ennreal_rpow_neg_eq_lintegral_exp_neg_rpow (hα i) (x i)
      _ = (∏ i : Fin n, ENNReal.ofReal ((Real.Gamma (1 + α i / 2))⁻¹)) *
            ∏ i : Fin n, ∫⁻ t,
              ENNReal.ofReal (Real.exp (-(t ^ (2 / α i) * (x i) ^ 2)))
              ∂(volume.restrict (Set.Ioi (0 : ℝ))) := Finset.prod_mul_distrib
      _ = ENNReal.ofReal ((∏ i : Fin n, Real.Gamma (1 + α i / 2))⁻¹) *
            ∫⁻ t : Fin n → ℝ,
              ∏ i : Fin n, ENNReal.ofReal (Real.exp (-(t i ^ (2 / α i) * (x i) ^ 2)))
              ∂Measure.pi (fun _ : Fin n ↦ volume.restrict (Set.Ioi (0 : ℝ))) := by
            rw [hprod_G, ← TauCeti.lintegral_fintype_prod_eq_prod _ (fun i ↦ by fun_prop)]
      _ = ENNReal.ofReal ((∏ i : Fin n, Real.Gamma (1 + α i / 2))⁻¹) *
            ∫⁻ t in Set.pi Set.univ (fun _ : Fin n ↦ Set.Ioi (0 : ℝ)),
              ENNReal.ofReal (Real.exp (-∑ i : Fin n, t i ^ (2 / α i) * (x i) ^ 2))
              ∂(Measure.pi fun _ : Fin n ↦ volume) := by
            rw [Measure.restrict_pi_pi]
            congr 1
            refine lintegral_congr fun t ↦ ?_
            rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ (Real.exp_pos _).le), ← Real.exp_sum,
              Finset.sum_neg_distrib]
  simp_rw [hpt]
  rw [lintegral_const_mul _ (by
    have hmeas : Measurable
        (Function.uncurry fun (x : EuclideanSpace ℝ (Fin n)) (t : Fin n → ℝ) ↦
          ENNReal.ofReal (Real.exp (-∑ i : Fin n, t i ^ (2 / α i) * (x i) ^ 2))) := by
      fun_prop
    exact hmeas.lintegral_prod_right')]
  congr 1
  have hm_un : AEMeasurable
      (Function.uncurry fun (x : EuclideanSpace ℝ (Fin n)) (t : Fin n → ℝ) ↦
        ENNReal.ofReal (Real.exp (-∑ i : Fin n, t i ^ (2 / α i) * (x i) ^ 2)))
      ((multivariateGaussian 0 S).prod
        ((Measure.pi fun _ : Fin n ↦ volume).restrict
          (Set.pi Set.univ fun _ : Fin n ↦ Set.Ioi (0 : ℝ)))) :=
    (by fun_prop : Measurable
      (Function.uncurry fun (x : EuclideanSpace ℝ (Fin n)) (t : Fin n → ℝ) ↦
        ENNReal.ofReal (Real.exp (-∑ i : Fin n, t i ^ (2 / α i) * (x i) ^ 2)))).aemeasurable
  rw [lintegral_lintegral_swap hm_un]
  refine setLIntegral_congr_fun
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun t ht ↦ ?_
  have hd : ∀ i : Fin n, 0 ≤ t i ^ (2 / α i) := fun i ↦
    Real.rpow_nonneg (le_of_lt (ht i (Set.mem_univ i))) _
  have hint : Integrable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-∑ i : Fin n, t i ^ (2 / α i) * (x i) ^ 2))
      (multivariateGaussian 0 S) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hd i) (sq_nonneg _)))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_exp_neg_quad_multivariateGaussian hS hd]

private lemma ae_eval_ne_zero_multivariateGaussian {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {i : Fin n} (hSi : 0 < S i i) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂multivariateGaussian 0 S, x i ≠ 0 := by
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin n))) hS (i := i)
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) i = 0 := rfl
  rw [h0] at hmp
  have hvne : (S i i).toNNReal ≠ 0 := fun h0' ↦
    absurd (Real.toNNReal_eq_zero.mp h0') (not_le.mpr hSi)
  have : NullSingletonClass (gaussianReal 0 (S i i).toNNReal) :=
    nullSingletonClass_gaussianReal hvne
  rw [ae_iff]
  have hset : {x : EuclideanSpace ℝ (Fin n) | ¬ x i ≠ 0} =
      (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) ⁻¹' ({0} : Set ℝ) := by ext; simp
  rw [hset, hmp.measure_preimage (MeasurableSet.singleton 0).nullMeasurableSet,
    measure_singleton 0]

private lemma integrable_eval_abs_rpow_multivariateGaussian {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) {i : Fin n} (hSi : 0 < S i i)
    {α : ℝ} (hα : -1 < α) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ |x i| ^ α) (multivariateGaussian 0 S) := by
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin n))) hS (i := i)
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) i = 0 := rfl
  rw [h0] at hmp
  have hvne : (S i i).toNNReal ≠ 0 := fun h0' ↦
    absurd (Real.toNNReal_eq_zero.mp h0') (not_le.mpr hSi)
  exact hmp.integrable_comp_of_integrable
    (integrable_abs_rpow_gaussianReal_of_neg_one_lt hvne hα)

private lemma exists_pos_le_inner_posDef {n : ℕ} [Nonempty (Fin n)]
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace ℝ (Fin n), c * ‖x‖ ^ 2 ≤ ⟪x, A.toEuclideanLin x⟫ := by
  have hcomp : IsCompact (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1).Nonempty :=
    ⟨EuclideanSpace.single (Classical.arbitrary (Fin n)) 1, by simp⟩
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪x, A.toEuclideanLin x⟫) :=
    continuous_id.inner (A.toEuclideanLin.continuous_of_finiteDimensional)
  rcases hcomp.exists_isMinOn hne hcont.continuousOn with ⟨x₀, hx₀, hmin⟩
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hx₀
    norm_num at hx₀
  have hc_pos : 0 < ⟪x₀, A.toEuclideanLin x₀⟫ := by
    have hq := (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 (x := x₀.ofLp) (by
      intro h0; exact hx₀_ne (by ext i; exact congr_fun h0 i))
    have heq : ⟪x₀, A.toEuclideanLin x₀⟫ = star x₀.ofLp ⬝ᵥ A *ᵥ x₀.ofLp := by
      simp only [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        RCLike.inner_apply, conj_trivial, star_trivial, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rwa [heq]
  refine ⟨⟪x₀, A.toEuclideanLin x₀⟫, hc_pos, fun x ↦ ?_⟩
  by_cases hx : x = 0
  · simp [hx]
  · have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let y : EuclideanSpace ℝ (Fin n) := ‖x‖⁻¹ • x
    have hy : y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
    have hle : ⟪x₀, A.toEuclideanLin x₀⟫ ≤ ⟪y, A.toEuclideanLin y⟫ := hmin hy
    have hquad_y : ⟪y, A.toEuclideanLin y⟫ = (‖x‖ ^ 2)⁻¹ * ⟪x, A.toEuclideanLin x⟫ := by
      simp only [y, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      ring
    rw [hquad_y] at hle
    have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)
    rwa [mul_comm ((‖x‖ ^ 2)⁻¹), mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hnx.ne'),
      mul_one] at this

/-- For a positive-definite covariance matrix `S` and exponents `αᵢ ∈ (0, 1)`, the product
`x ↦ ∏ i, |x i| ^ (-α i)` is integrable under `multivariateGaussian 0 S`. -/
theorem integrable_prod_rpow_neg_of_posDef {n : ℕ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    {α : Fin n → ℝ} (hα : ∀ i, α i ∈ Set.Ioo (0 : ℝ) 1) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ∏ i : Fin n, |x i| ^ (-α i))
      (multivariateGaussian 0 S) := by
  cases n with
  | zero => simp
  | succ m =>
    rcases exists_pos_le_inner_posDef hS.inv with ⟨c, hc, hquad⟩
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS 0,
      integrable_withDensity_iff
        (TauCeti.Probability.measurable_multivariateGaussianPDF 0 S)
        (.of_forall fun x ↦ TauCeti.Probability.multivariateGaussianPDF_lt_top 0 S x)]
    simp_rw [TauCeti.Probability.toReal_multivariateGaussianPDF]
    set K : ℝ := (2 * π) ^ (-(Fintype.card (Fin (m + 1)) : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2)
    have hK_nonneg : 0 ≤ K :=
      mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hS.det_pos.le _)
    have h1d : ∀ i : Fin (m + 1),
        Integrable (fun u : ℝ ↦ |u| ^ (-α i) * Real.exp (-(c / 2 * u ^ 2))) volume := by
      intro i
      let v : ℝ≥0 := ⟨c⁻¹, inv_nonneg.mpr hc.le⟩
      have hvne : v ≠ 0 := fun h0 ↦ (inv_pos.mpr hc).ne' (congr_arg NNReal.toReal h0)
      have hgauss := integrable_abs_rpow_gaussianReal_of_neg_one_lt hvne
        (α := -α i) (by linarith [(hα i).2])
      rw [TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hvne]
        at hgauss
      refine (hgauss.const_mul (√(2 * π * c⁻¹))).congr (.of_forall fun u ↦ ?_)
      simp only [gaussianPDFReal_def, sub_zero, smul_eq_mul]
      have hvcoe : (v : ℝ) = c⁻¹ := rfl
      rw [hvcoe]
      have hsq : √(2 * π * c⁻¹) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hexp : -(u ^ 2) / (2 * c⁻¹) = -(c / 2 * u ^ 2) := by field_simp [hc.ne']
      rw [hexp, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hsq, one_mul, mul_comm]
    have hpi : Integrable
        (fun y : Fin (m + 1) → ℝ ↦
          ∏ i : Fin (m + 1), |y i| ^ (-α i) * Real.exp (-(c / 2 * y i ^ 2)))
        volume := by
      rw [volume_pi]
      exact Integrable.fintype_prod h1d
    have hdom : Integrable
        (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
          K * ∏ i : Fin (m + 1), |x i| ^ (-α i) * Real.exp (-(c / 2 * (x i) ^ 2))) volume :=
      ((PiLp.volume_preserving_ofLp (Fin (m + 1))).integrable_comp_of_integrable hpi).const_mul K
    refine hdom.mono' (by
      have hm1 := TauCeti.Probability.measurable_multivariateGaussianPDFReal 0 S
      have hm2 : Measurable (fun x : EuclideanSpace ℝ (Fin (m + 1)) ↦
          ∏ i : Fin (m + 1), |x i| ^ (-α i)) :=
        Finset.measurable_prod _ fun i _ ↦
          (continuous_abs.measurable.comp ((PiLp.continuous_apply 2 _ i).measurable)).pow_const _
      exact (hm2.mul hm1).aestronglyMeasurable) (.of_forall fun x ↦ ?_)
    have hprod_nn : 0 ≤ ∏ i : Fin (m + 1), |x i| ^ (-α i) :=
      Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hprod_nn
      (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 S x)),
      mul_comm (∏ i : Fin (m + 1), |x i| ^ (-α i)),
      TauCeti.Probability.multivariateGaussianPDFReal_def]
    simp only [sub_zero]
    have hexp_le : Real.exp (-⟪x, S⁻¹.toEuclideanLin x⟫ / 2) ≤
        ∏ i : Fin (m + 1), Real.exp (-(c / 2 * (x i) ^ 2)) := by
      rw [← Real.exp_sum]
      refine Real.exp_le_exp.mpr ?_
      have hnorm_sq : ‖x‖ ^ 2 = ∑ i : Fin (m + 1), (x i) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      have hq := hquad x
      rw [hnorm_sq] at hq
      have hsum : ∑ i : Fin (m + 1), -(c / 2 * (x i) ^ 2) =
          -(c * ∑ i : Fin (m + 1), (x i) ^ 2) / 2 := by
        rw [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring
      rw [hsum]
      linarith
    calc
      K * Real.exp (-⟪x, S⁻¹.toEuclideanLin x⟫ / 2) * ∏ i : Fin (m + 1), |x i| ^ (-α i)
          ≤ K * (∏ i : Fin (m + 1), Real.exp (-(c / 2 * (x i) ^ 2))) *
              ∏ i : Fin (m + 1), |x i| ^ (-α i) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le hK_nonneg) hprod_nn
      _ = K * ∏ i : Fin (m + 1), |x i| ^ (-α i) * Real.exp (-(c / 2 * (x i) ^ 2)) := by
            rw [mul_assoc, mul_comm (∏ i, Real.exp _), ← Finset.prod_mul_distrib]

/-- For any positive-semidefinite covariance `S` with `0 < S 0 0`, negative exponent
`α₀ ∈ (0, 1)`, and nonnegative exponents `βᵢ ≥ 0`, the mixed product
`|x 0| ^ (-α₀) * ∏ i, |x i.succ| ^ β i` is integrable under `multivariateGaussian 0 S`. -/
theorem integrable_abs_rpow_neg_mul_prod_abs_rpow {n : ℕ}
    {S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hS : S.PosSemidef)
    (hS0 : 0 < S 0 0) {α₀ : ℝ} (hα₀ : α₀ ∈ Set.Ioo (0 : ℝ) 1)
    {β : Fin n → ℝ} (hβ : ∀ i, 0 ≤ β i) :
    Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
        |x 0| ^ (-α₀) * ∏ i : Fin n, |x i.succ| ^ β i)
      (multivariateGaussian 0 S) := by
  let μ := multivariateGaussian 0 S
  have hα₀_pos : 0 < α₀ := hα₀.1
  have hinv_gt : 1 < α₀⁻¹ := (one_lt_inv₀ hα₀_pos).mpr hα₀.2
  set p : ℝ := (1 + α₀⁻¹) / 2 with hp_def
  have hp1 : 1 < p := by linarith
  have hp_lt : p < α₀⁻¹ := by linarith
  have hpα : p * α₀ < 1 := by
    have := mul_lt_mul_of_pos_right hp_lt hα₀_pos
    rwa [inv_mul_cancel₀ hα₀_pos.ne'] at this
  set q : ℝ := (1 - p⁻¹)⁻¹ with hq_def
  have hp_inv_lt : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp1, ?_⟩
    rw [hq_def, inv_inv]
    ring
  have hq_pos : 0 < q := inv_pos.mpr (sub_pos.mpr hp_inv_lt)
  have hint_a : Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (|x 0| ^ (-α₀)) ^ p / p) μ := by
    have hcomp := (integrable_eval_abs_rpow_multivariateGaussian hS hS0
      (α := -(p * α₀)) (by linarith)).div_const p
    refine hcomp.congr (.of_forall fun x ↦ ?_)
    dsimp only
    rw [← Real.rpow_mul (abs_nonneg _), neg_mul, mul_comm α₀ p]
  set B : ℝ := ∑ i : Fin n, β i
  set K : ℕ := ⌈B * q⌉₊
  have hBq_le : B * q ≤ (K : ℝ) := Nat.le_ceil (B * q)
  have hint_b : Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      (1 + ‖x‖) ^ K / q) μ :=
    (integrable_one_add_norm_pow_gaussian μ K).div_const q
  have hm_prod : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
      |x 0| ^ (-α₀) * ∏ i : Fin n, |x i.succ| ^ β i) := by
    have hm0 : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦ |x 0| ^ (-α₀)) :=
      (continuous_abs.measurable.comp ((PiLp.continuous_apply 2 _ 0).measurable)).pow_const _
    have hm1 : Measurable (fun x : EuclideanSpace ℝ (Fin (n + 1)) ↦
        ∏ i : Fin n, |x i.succ| ^ β i) :=
      Finset.measurable_prod _ fun i _ ↦
        (continuous_abs.measurable.comp
          ((PiLp.continuous_apply 2 _ i.succ).measurable)).pow_const _
    exact hm0.mul hm1
  refine (hint_a.add hint_b).mono' hm_prod.aestronglyMeasurable (.of_forall fun x ↦ ?_)
  have ha_nn : 0 ≤ |x 0| ^ (-α₀) := Real.rpow_nonneg (abs_nonneg _) _
  have hb_nn : 0 ≤ ∏ i : Fin n, |x i.succ| ^ β i :=
    Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha_nn hb_nn)]
  have hyoung := Real.young_inequality_of_nonneg ha_nn hb_nn hpq
  have hb_le : (∏ i : Fin n, |x i.succ| ^ β i) ^ q ≤ (1 + ‖x‖) ^ K := by
    have h1n : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have hprod_le : ∏ i : Fin n, |x i.succ| ^ β i ≤ (1 + ‖x‖) ^ B := by
      calc
        ∏ i : Fin n, |x i.succ| ^ β i
            ≤ ∏ i : Fin n, (1 + ‖x‖) ^ β i := by
              refine Finset.prod_le_prod₀
                (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun i _ ↦ ?_
              have hci : |x i.succ| ≤ ‖x‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i.succ
              exact Real.rpow_le_rpow (abs_nonneg _) (by linarith) (hβ i)
        _ = (1 + ‖x‖) ^ B := by rw [Real.rpow_sum_of_pos (by positivity)]
    calc
      (∏ i : Fin n, |x i.succ| ^ β i) ^ q
          ≤ ((1 + ‖x‖) ^ B) ^ q := Real.rpow_le_rpow hb_nn hprod_le hq_pos.le
      _ = (1 + ‖x‖) ^ (B * q) := (Real.rpow_mul (by positivity) B q).symm
      _ ≤ (1 + ‖x‖) ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le h1n hBq_le
      _ = (1 + ‖x‖) ^ K := Real.rpow_natCast _ _
  calc
    |x 0| ^ (-α₀) * ∏ i : Fin n, |x i.succ| ^ β i
        ≤ (|x 0| ^ (-α₀)) ^ p / p + (∏ i : Fin n, |x i.succ| ^ β i) ^ q / q := hyoung
    _ ≤ (|x 0| ^ (-α₀)) ^ p / p + (1 + ‖x‖) ^ K / q :=
          add_le_add_right (div_le_div_of_nonneg_right hb_le hq_pos.le) _

/-! ### Part 3: Wei (2014) Negative-Exponent GPI (`a3`) and Cholesky Upper Bound -/

private lemma lintegral_abs_rpow_neg_eval_multivariateGaussian_two
    {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef) (i : Fin 2)
    {α : ℝ} (hα : 0 < α) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2), (ENNReal.ofReal |x i|) ^ (-α)
        ∂multivariateGaussian 0 S =
      ENNReal.ofReal ((Real.Gamma (1 + α / 2))⁻¹) *
        ∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((1 + 2 * t ^ (2 / α) * S i i) ^ (-(1 : ℝ) / 2)) := by
  simp_rw [ennreal_rpow_neg_eq_lintegral_exp_neg_rpow hα]
  rw [lintegral_const_mul _ (by fun_prop)]
  congr 1
  have hm : AEMeasurable
      (Function.uncurry fun (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
        ENNReal.ofReal (Real.exp (-(t ^ (2 / α) * (x i) ^ 2))))
      ((multivariateGaussian 0 S).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
    (by fun_prop : Measurable
      (Function.uncurry fun (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) ↦
        ENNReal.ofReal (Real.exp (-(t ^ (2 / α) * (x i) ^ 2))))).aemeasurable
  rw [lintegral_lintegral_swap hm]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have hd : ∀ j : Fin 2, 0 ≤ if j = i then t ^ (2 / α) else 0 := fun j ↦ by
    split_ifs
    · exact Real.rpow_nonneg (le_of_lt ht) _
    · exact le_rfl
  have hsum : ∀ x : EuclideanSpace ℝ (Fin 2),
      t ^ (2 / α) * (x i) ^ 2 = ∑ j : Fin 2, (if j = i then t ^ (2 / α) else 0) * (x j) ^ 2 := by
    intro x
    fin_cases i <;> simp
  simp_rw [hsum]
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Real.exp (-∑ j : Fin 2, (if j = i then t ^ (2 / α) else 0) * (x j) ^ 2))
      (multivariateGaussian 0 S) := by
    refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hd j) (sq_nonneg _)))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le),
    integral_exp_neg_quad_multivariateGaussian hS hd]
  congr 2
  fin_cases i <;>
    simp [Matrix.det_fin_two, Matrix.mul_apply, Matrix.diagonal_apply] <;>
    ring

/-- **Wei's bivariate negative-exponent Gaussian product inequality in `ℝ≥0∞`**:
valid for any positive-semidefinite covariance matrix `S` and arbitrary `α₁, α₂ > 0`. -/
theorem wei_neg_gpi_two_lintegral {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    {α₁ α₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) :
    (∫⁻ x : EuclideanSpace ℝ (Fin 2), (ENNReal.ofReal |x 0|) ^ (-α₁)
        ∂multivariateGaussian 0 S) *
      (∫⁻ x : EuclideanSpace ℝ (Fin 2), (ENNReal.ofReal |x 1|) ^ (-α₂)
        ∂multivariateGaussian 0 S) ≤
      ∫⁻ x : EuclideanSpace ℝ (Fin 2),
        (ENNReal.ofReal |x 0|) ^ (-α₁) * (ENNReal.ofReal |x 1|) ^ (-α₂)
        ∂multivariateGaussian 0 S := by
  let α : Fin 2 → ℝ := ![α₁, α₂]
  have hα : ∀ i : Fin 2, 0 < α i := fun i ↦ by fin_cases i <;> simpa [α]
  have hrhs := lintegral_prod_rpow_neg_multivariateGaussian_eq hS hα
  simp only [Fin.prod_univ_two, α, Matrix.cons_val_zero, Matrix.cons_val_one] at hrhs
  rw [hrhs, lintegral_abs_rpow_neg_eval_multivariateGaussian_two hS 0 hα₁,
    lintegral_abs_rpow_neg_eval_multivariateGaussian_two hS 1 hα₂]
  have hG1 : 0 < Real.Gamma (1 + α₁ / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hconst : ENNReal.ofReal ((Real.Gamma (1 + α₁ / 2))⁻¹) *
      ENNReal.ofReal ((Real.Gamma (1 + α₂ / 2))⁻¹) =
      ENNReal.ofReal ((Real.Gamma (1 + α₁ / 2) * Real.Gamma (1 + α₂ / 2))⁻¹) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hG1.le), mul_inv]
  have hprod_int :
      (∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((1 + 2 * t ^ (2 / α₁) * S 0 0) ^ (-(1 : ℝ) / 2))) *
        (∫⁻ t in Set.Ioi (0 : ℝ),
          ENNReal.ofReal ((1 + 2 * t ^ (2 / α₂) * S 1 1) ^ (-(1 : ℝ) / 2))) =
      ∫⁻ t in Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)),
        ENNReal.ofReal (((1 + 2 * t 0 ^ (2 / α₁) * S 0 0) *
          (1 + 2 * t 1 ^ (2 / α₂) * S 1 1)) ^ (-(1 : ℝ) / 2))
        ∂(Measure.pi fun _ : Fin 2 ↦ volume) := by
    have hf := TauCeti.lintegral_fintype_prod_eq_prod
      (μ := fun _ : Fin 2 ↦ (volume : Measure ℝ).restrict (Set.Ioi (0 : ℝ)))
      (f := fun (i : Fin 2) (t : ℝ) ↦
        ENNReal.ofReal ((1 + 2 * t ^ (2 / α i) * S i i) ^ (-(1 : ℝ) / 2)))
      (fun i ↦ by fun_prop)
    rw [← Measure.restrict_pi_pi] at hf
    simp only [Fin.prod_univ_two, α, Matrix.cons_val_zero, Matrix.cons_val_one] at hf
    rw [← hf]
    refine setLIntegral_congr_fun
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi) fun t ht ↦ ?_
    have h0 : 0 ≤ 1 + 2 * t 0 ^ (2 / α₁) * S 0 0 := by
      have ht0 : 0 ≤ t 0 ^ (2 / α₁) := Real.rpow_nonneg (le_of_lt (ht 0 (Set.mem_univ 0))) _
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht0)
        (hS.diag_nonneg (i := 0))]
    have h1 : 0 ≤ 1 + 2 * t 1 ^ (2 / α₂) * S 1 1 := by
      have ht1 : 0 ≤ t 1 ^ (2 / α₂) := Real.rpow_nonneg (le_of_lt (ht 1 (Set.mem_univ 1))) _
      linarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) ht1)
        (hS.diag_nonneg (i := 1))]
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg h0 _), Real.mul_rpow h0 h1]
  have hlhs_rearr :
      (ENNReal.ofReal ((Real.Gamma (1 + α₁ / 2))⁻¹) *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal ((1 + 2 * t ^ (2 / α₁) * S 0 0) ^ (-(1 : ℝ) / 2))) *
        (ENNReal.ofReal ((Real.Gamma (1 + α₂ / 2))⁻¹) *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal ((1 + 2 * t ^ (2 / α₂) * S 1 1) ^ (-(1 : ℝ) / 2))) =
      ENNReal.ofReal ((Real.Gamma (1 + α₁ / 2) * Real.Gamma (1 + α₂ / 2))⁻¹) *
        ∫⁻ t in Set.pi Set.univ (fun _ : Fin 2 ↦ Set.Ioi (0 : ℝ)),
          ENNReal.ofReal (((1 + 2 * t 0 ^ (2 / α₁) * S 0 0) *
            (1 + 2 * t 1 ^ (2 / α₂) * S 1 1)) ^ (-(1 : ℝ) / 2))
          ∂(Measure.pi fun _ : Fin 2 ↦ volume) := by
    rw [← hconst, ← hprod_int]; ring
  rw [hlhs_rearr]
  refine mul_le_mul_right (setLIntegral_mono' (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi)
    fun t ht ↦ ?_) _
  refine ENNReal.ofReal_le_ofReal ?_
  have hd : ∀ i : Fin 2, 0 ≤ t i ^ (2 / α i) := fun i ↦
    Real.rpow_nonneg (le_of_lt (ht i (Set.mem_univ i))) _
  have hdet_pos :
      0 < (1 + (2 : ℝ) • (Matrix.diagonal (fun i : Fin 2 ↦ t i ^ (2 / α i)) * S)).det :=
    det_one_add_two_smul_diagonal_mul_pos hS hd
  have hSsym : S 1 0 = S 0 1 := by
    have := congr_fun (congr_fun hS.isHermitian.eq 0) 1
    simpa [Matrix.conjTranspose_apply] using this
  have hdet_le : (1 + (2 : ℝ) • (Matrix.diagonal (fun i : Fin 2 ↦ t i ^ (2 / α i)) * S)).det ≤
      (1 + 2 * t 0 ^ (2 / α₁) * S 0 0) * (1 + 2 * t 1 ^ (2 / α₂) * S 1 1) := by
    have hdet_eq : (1 + (2 : ℝ) • (Matrix.diagonal (fun i : Fin 2 ↦ t i ^ (2 / α i)) * S)).det =
        (1 + 2 * t 0 ^ (2 / α₁) * S 0 0) * (1 + 2 * t 1 ^ (2 / α₂) * S 1 1) -
          4 * (t 0 ^ (2 / α₁) * t 1 ^ (2 / α₂)) * S 0 1 ^ 2 := by
      simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_two, smul_eq_mul, hSsym, α,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      norm_num
      ring
    rw [hdet_eq]
    have h0 : 0 ≤ t 0 ^ (2 / α₁) := by simpa [α] using hd 0
    have h1 : 0 ≤ t 1 ^ (2 / α₂) := by simpa [α] using hd 1
    have hsub : 0 ≤ 4 * (t 0 ^ (2 / α₁) * t 1 ^ (2 / α₂)) * S 0 1 ^ 2 := by positivity
    linarith
  exact Real.rpow_le_rpow_of_nonpos hdet_pos hdet_le (by norm_num)

/-- **Wei's bivariate negative-exponent Gaussian product inequality in `ℝ`**:
for a positive-definite `2 × 2` covariance matrix `S` and `α₁, α₂ ∈ (0, 1)`,
`𝔼[|X₀|^(-α₁)] * 𝔼[|X₁|^(-α₂)] ≤ 𝔼[|X₀|^(-α₁) |X₁|^(-α₂)]`. -/
theorem wei_neg_gpi_two {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {α₁ α₂ : ℝ} (hα₁ : α₁ ∈ Set.Ioo (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ (-α₁) ∂multivariateGaussian 0 S) *
        (∫ x : EuclideanSpace ℝ (Fin 2), |x 1| ^ (-α₂) ∂multivariateGaussian 0 S) ≤
      ∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ (-α₁) * |x 1| ^ (-α₂)
        ∂multivariateGaussian 0 S := by
  have hcoord : ∀ (i : Fin 2) {β : ℝ}, β ∈ Set.Ioo (0 : ℝ) 1 →
      ∫⁻ x : EuclideanSpace ℝ (Fin 2), (ENNReal.ofReal |x i|) ^ (-β) ∂multivariateGaussian 0 S =
        ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin 2), |x i| ^ (-β)
          ∂multivariateGaussian 0 S) := fun i {β} hβ ↦ by
    have hint := integrable_eval_abs_rpow_multivariateGaussian hS.posSemidef
      (hS.diag_pos (i := i)) (α := -β) (by linarith [hβ.2])
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_eval_ne_zero_multivariateGaussian hS.posSemidef (hS.diag_pos (i := i))]
      with x hx
    exact ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hx)
  have hint01 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| ^ (-α₁) * |x 1| ^ (-α₂))
      (multivariateGaussian 0 S) := by
    have h := integrable_prod_rpow_neg_of_posDef hS (α := ![α₁, α₂])
      (fun i ↦ by fin_cases i <;> simpa)
    simpa [Fin.prod_univ_two] using h
  have hl01 : ∫⁻ x : EuclideanSpace ℝ (Fin 2),
      (ENNReal.ofReal |x 0|) ^ (-α₁) * (ENNReal.ofReal |x 1|) ^ (-α₂)
      ∂multivariateGaussian 0 S =
      ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin 2), |x 0| ^ (-α₁) * |x 1| ^ (-α₂)
        ∂multivariateGaussian 0 S) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint01 (.of_forall fun x ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_eval_ne_zero_multivariateGaussian hS.posSemidef (hS.diag_pos (i := 0)),
      ae_eval_ne_zero_multivariateGaussian hS.posSemidef (hS.diag_pos (i := 1))] with x hx0 hx1
    rw [ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hx0),
      ENNReal.ofReal_rpow_of_pos (abs_pos.mpr hx1),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (abs_nonneg _) _)]
  have hle := wei_neg_gpi_two_lintegral hS.posSemidef hα₁.1 hα₂.1
  rw [hcoord 0 hα₁, hcoord 1 hα₂, hl01, ← ENNReal.ofReal_mul
    (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)] at hle
  exact (ENNReal.ofReal_le_ofReal_iff
    (integral_nonneg fun x ↦
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg (abs_nonneg _) _))).mp hle

private lemma lintegral_abs_rpow_neg_shift_le {α s : ℝ} (hα : 0 < α) (hs : 0 < s) (μ : ℝ) :
    ∫⁻ z : ℝ, (ENNReal.ofReal |μ + s * z|) ^ (-α) ∂gaussianReal 0 1 ≤
      ENNReal.ofReal (s ^ (-α)) *
        ∫⁻ z : ℝ, (ENNReal.ofReal |z|) ^ (-α) ∂gaussianReal 0 1 := by
  have h1 : ∀ c : ℝ,
      ∫⁻ z : ℝ, (ENNReal.ofReal |c + s * z|) ^ (-α) ∂gaussianReal 0 1 =
        ENNReal.ofReal ((Real.Gamma (1 + α / 2))⁻¹) *
          ∫⁻ t in Set.Ioi (0 : ℝ),
            ENNReal.ofReal ((1 + 2 * t ^ (2 / α) * s ^ 2) ^ (-(1 : ℝ) / 2) *
              Real.exp (-(t ^ (2 / α) * c ^ 2 / (1 + 2 * t ^ (2 / α) * s ^ 2)))) := by
    intro c
    simp_rw [ennreal_rpow_neg_eq_lintegral_exp_neg_rpow hα]
    rw [lintegral_const_mul _ (by fun_prop)]
    congr 1
    have hm : AEMeasurable
        (Function.uncurry fun z t : ℝ ↦
          ENNReal.ofReal (Real.exp (-(t ^ (2 / α) * (c + s * z) ^ 2))))
        ((gaussianReal 0 1).prod (volume.restrict (Set.Ioi (0 : ℝ)))) :=
      (by fun_prop : Measurable
        (Function.uncurry fun z t : ℝ ↦
          ENNReal.ofReal (Real.exp (-(t ^ (2 / α) * (c + s * z) ^ 2))))).aemeasurable
    rw [lintegral_lintegral_swap hm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
    have ha : 0 ≤ t ^ (2 / α) := Real.rpow_nonneg (le_of_lt ht) _
    have hint : Integrable (fun z : ℝ ↦ Real.exp (-(t ^ (2 / α) * (c + s * z) ^ 2)))
        (gaussianReal 0 1) := by
      refine Integrable.mono' (integrable_const (1 : ℝ)) (by fun_prop) (.of_forall fun z ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    rw [← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le),
      integral_exp_neg_mul_shift_sq_gaussianReal ha c s]
  have hle : ∫⁻ z : ℝ, (ENNReal.ofReal |μ + s * z|) ^ (-α) ∂gaussianReal 0 1 ≤
      ∫⁻ z : ℝ, (ENNReal.ofReal |0 + s * z|) ^ (-α) ∂gaussianReal 0 1 := by
    rw [h1 μ, h1 0]
    refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun t ht ↦ ?_) _
    refine ENNReal.ofReal_le_ofReal ?_
    have ha : 0 ≤ t ^ (2 / α) := Real.rpow_nonneg (le_of_lt ht) _
    have hD : 0 < 1 + 2 * t ^ (2 / α) * s ^ 2 := by
      have : 0 ≤ 2 * t ^ (2 / α) * s ^ 2 := by positivity
      linarith
    have hexp : Real.exp (-(t ^ (2 / α) * μ ^ 2 / (1 + 2 * t ^ (2 / α) * s ^ 2))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    simpa [zero_pow two_ne_zero] using
      mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg hD.le _)
  refine hle.trans_eq ?_
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr fun z ↦ ?_
  by_cases hz : z = 0
  · simp [hz, ENNReal.zero_rpow_of_neg (by linarith : -α < 0),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hs _)).ne']
  · rw [zero_add, abs_mul, abs_of_pos hs, ENNReal.ofReal_mul hs.le,
      ENNReal.mul_rpow_of_ne_zero (ENNReal.ofReal_pos.mpr hs).ne'
        (ENNReal.ofReal_pos.mpr (abs_pos.mpr hz)).ne',
      ENNReal.ofReal_rpow_of_pos hs]

private lemma posDef_mul_transpose_of_lowerTriangular {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j : Fin n, i < j → M i j = 0)
    (hdiag : ∀ i : Fin n, 0 < M i i) :
    (M * Mᵀ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have hquad : star x ⬝ᵥ (M * Mᵀ) *ᵥ x = ∑ j : Fin n, ((Mᵀ *ᵥ x) j) ^ 2 := by
    rw [star_trivial, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ (sq _).symm
  rw [hquad]
  have hne : Mᵀ *ᵥ x ≠ 0 := by
    intro h0
    let s : Finset (Fin n) := Finset.univ.filter fun i ↦ x i ≠ 0
    have hs : s.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hx
      ext i
      by_contra hi
      have : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      rw [hempty] at this
      exact Finset.notMem_empty i this
    let i₀ : Fin n := s.max' hs
    have hi₀_ne : x i₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem s hs)).2
    have hzero : (Mᵀ *ᵥ x) i₀ = 0 := congr_fun h0 i₀
    have hsum : (Mᵀ *ᵥ x) i₀ = M i₀ i₀ * x i₀ := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      rw [Finset.sum_eq_single i₀]
      · intro j _ hji
        rcases lt_or_gt_of_ne hji with hlt | hgt
        · rw [hM j i₀ hlt, zero_mul]
        · by_contra hmul
          have hxj : x j ≠ 0 := fun hx0 ↦ hmul (by rw [hx0, mul_zero])
          have hle : j ≤ i₀ := Finset.le_max' s j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hxj⟩)
          exact not_lt.mpr hle hgt
      · intro hnot; exact absurd (Finset.mem_univ i₀) hnot
    rw [hsum] at hzero
    exact mul_ne_zero (hdiag i₀).ne' hi₀_ne hzero
  have hex : ∃ j : Fin n, (Mᵀ *ᵥ x) j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨j₀, hj₀⟩
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, sq_pos_of_ne_zero hj₀⟩

private lemma map_pi_gaussianReal_mulVec_eq_multivariateGaussian {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) :
    (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (fun z : Fin n → ℝ ↦ WithLp.toLp 2 (M *ᵥ z)) =
      multivariateGaussian 0 (M * Mᵀ) := by
  have hS : (M * Mᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose M
  refine Measure.ext_of_charFun ?_
  ext t
  have hmeas : Measurable (fun z : Fin n → ℝ ↦ WithLp.toLp 2 (M *ᵥ z)) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
      (Matrix.mulVecLin M).continuous_of_finiteDimensional).measurable
  rw [charFun_apply, integral_map hmeas.aemeasurable
    (by fun_prop : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Complex.exp (⟪x, t⟫ * Complex.I)) _)]
  have hinner : ∀ z : Fin n → ℝ,
      Complex.exp (⟪WithLp.toLp 2 (M *ᵥ z), t⟫ * Complex.I) =
        ∏ j : Fin n, Complex.exp (((Mᵀ *ᵥ t.ofLp) j * z j : ℝ) * Complex.I) := by
    intro z
    rw [← Complex.exp_sum]
    congr 1
    have hdot : ⟪WithLp.toLp 2 (M *ᵥ z), t⟫ = ∑ j : Fin n, (Mᵀ *ᵥ t.ofLp) j * z j := by
      have h1 : ⟪WithLp.toLp 2 (M *ᵥ z), t⟫ = t.ofLp ⬝ᵥ (M *ᵥ z) := by
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
      rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct]
    rw [hdot, Complex.ofReal_sum, Finset.sum_mul]
  simp_rw [hinner]
  rw [MeasureTheory.integral_fintype_prod_eq_prod
    (fun (j : Fin n) (u : ℝ) ↦ Complex.exp (((Mᵀ *ᵥ t.ofLp) j * u : ℝ) * Complex.I))]
  have h1d : ∀ j : Fin n,
      ∫ u : ℝ, Complex.exp (((Mᵀ *ᵥ t.ofLp) j * u : ℝ) * Complex.I) ∂gaussianReal 0 1 =
        Complex.exp (-(((Mᵀ *ᵥ t.ofLp) j : ℂ) ^ 2) / 2) := by
    intro j
    have hcf : ∫ u : ℝ, Complex.exp (((Mᵀ *ᵥ t.ofLp) j * u : ℝ) * Complex.I) ∂gaussianReal 0 1 =
        charFun (gaussianReal 0 1) ((Mᵀ *ᵥ t.ofLp) j) := by
      rw [charFun_apply_real]
      congr 1; ext u; simp [mul_comm]
    rw [hcf, charFun_gaussianReal]
    simp [neg_div]
  simp_rw [h1d]
  rw [← Complex.exp_sum, charFun_multivariateGaussian hS]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  have hquad : t.ofLp ⬝ᵥ (M * Mᵀ) *ᵥ t.ofLp = ∑ j : Fin n, ((Mᵀ *ᵥ t.ofLp) j) ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ (sq _).symm
  rw [hquad, Complex.ofReal_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  ring

private lemma wei_cholesky_lintegral_pi :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
      (_hM : ∀ i j : Fin n, i < j → M i j = 0)
      (_hdiag : ∀ i : Fin n, 0 < M i i)
      (α : Fin n → ℝ) (_hα : ∀ i : Fin n, 0 < α i),
      ∫⁻ z : Fin n → ℝ, (∏ i : Fin n, (ENNReal.ofReal |(M *ᵥ z) i|) ^ (-α i))
          ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) ≤
        ∏ i : Fin n, (ENNReal.ofReal ((M i i) ^ (-α i)) *
          ∫⁻ u : ℝ, (ENNReal.ofReal |u|) ^ (-α i) ∂gaussianReal 0 1)
  | 0, _, _, _, _, _ => by simp
  | n + 1, M, hM, hdiag, α, hα => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) (Fin.last n)
    have hmp := measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) (Fin.last n)
    let M' : Matrix (Fin n) (Fin n) ℝ := M.submatrix Fin.castSucc Fin.castSucc
    have hM' : ∀ i j : Fin n, i < j → M' i j = 0 := fun i j hij ↦
      hM i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hdiag' : ∀ i : Fin n, 0 < M' i i := fun i ↦ hdiag i.castSucc
    have hα' : ∀ i : Fin n, 0 < α i.castSucc := fun i ↦ hα i.castSucc
    let F : (Fin (n + 1) → ℝ) → ℝ≥0∞ :=
      fun z ↦ ∏ i : Fin (n + 1), (ENNReal.ofReal |(M *ᵥ z) i|) ^ (-α i)
    have hm_prod : Measurable F := by
      refine Finset.measurable_prod _ fun i _ ↦ ?_
      have hcoord : Measurable (fun z : Fin (n + 1) → ℝ ↦ (M *ᵥ z) i) :=
        ((Matrix.mulVecLin M).continuous_of_finiteDimensional.measurable).eval
      exact (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp hcoord)).pow_const _
    have hswap :
        ∫⁻ z : Fin (n + 1) → ℝ, F z ∂Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) =
        ∫⁻ y : Fin n → ℝ, ∫⁻ w : ℝ, F (e.symm (w, y)) ∂gaussianReal 0 1
          ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) := by
      rw [← hmp.symm.lintegral_comp_emb e.symm.measurableEmbedding]
      exact lintegral_prod_symm (fun a ↦ F (e.symm a))
        (hm_prod.comp e.symm.measurable).aemeasurable
    change ∫⁻ z, F z ∂Measure.pi (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) ≤ _
    rw [hswap]
    have hstep : ∀ y : Fin n → ℝ,
        ∫⁻ w : ℝ, F (e.symm (w, y)) ∂gaussianReal 0 1 ≤
          (∏ i : Fin n, (ENNReal.ofReal |(M' *ᵥ y) i|) ^ (-α i.castSucc)) *
            (ENNReal.ofReal ((M (Fin.last n) (Fin.last n)) ^ (-α (Fin.last n))) *
              ∫⁻ u : ℝ, (ENNReal.ofReal |u|) ^ (-α (Fin.last n)) ∂gaussianReal 0 1) := by
      intro y
      have hsplit : ∀ w : ℝ,
          F (e.symm (w, y)) =
            (∏ i : Fin n, (ENNReal.ofReal |(M' *ᵥ y) i|) ^ (-α i.castSucc)) *
              (ENNReal.ofReal |(∑ j : Fin n, M (Fin.last n) j.castSucc * y j) +
                M (Fin.last n) (Fin.last n) * w|) ^ (-α (Fin.last n)) := by
        intro w
        dsimp only [F]
        rw [Fin.prod_univ_castSucc]
        have hlast_eq : e.symm (w, y) (Fin.last n) = w := by simp [e]
        have hcast_eq : ∀ j : Fin n, e.symm (w, y) j.castSucc = y j := fun j ↦ by
          rw [← Fin.succAbove_last]
          simp [e]
        congr 1
        · refine Finset.prod_congr rfl fun i _ ↦ ?_
          congr 2
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hcast_eq, hlast_eq,
            hM i.castSucc (Fin.last n) (Fin.castSucc_lt_last i), zero_mul, add_zero, M',
            Matrix.submatrix_apply]
        · congr 2
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hcast_eq, hlast_eq]
      simp_rw [hsplit]
      rw [lintegral_const_mul _ (by fun_prop)]
      exact mul_le_mul_right
        (lintegral_abs_rpow_neg_shift_le (hα (Fin.last n)) (hdiag (Fin.last n)) _) _
    calc
      ∫⁻ y : Fin n → ℝ, ∫⁻ w : ℝ, F (e.symm (w, y)) ∂gaussianReal 0 1
          ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)
          ≤ ∫⁻ y : Fin n → ℝ,
              (∏ i : Fin n, (ENNReal.ofReal |(M' *ᵥ y) i|) ^ (-α i.castSucc)) *
                (ENNReal.ofReal ((M (Fin.last n) (Fin.last n)) ^ (-α (Fin.last n))) *
                  ∫⁻ u : ℝ, (ENNReal.ofReal |u|) ^ (-α (Fin.last n)) ∂gaussianReal 0 1)
              ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) := lintegral_mono hstep
      _ = (∫⁻ y : Fin n → ℝ, (∏ i : Fin n, (ENNReal.ofReal |(M' *ᵥ y) i|) ^ (-α i.castSucc))
            ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1)) *
            (ENNReal.ofReal ((M (Fin.last n) (Fin.last n)) ^ (-α (Fin.last n))) *
              ∫⁻ u : ℝ, (ENNReal.ofReal |u|) ^ (-α (Fin.last n)) ∂gaussianReal 0 1) := by
            rw [lintegral_mul_const _ (by
              refine Finset.measurable_prod _ fun i _ ↦ ?_
              have hcoord : Measurable (fun y : Fin n → ℝ ↦ (M' *ᵥ y) i) :=
                ((Matrix.mulVecLin M').continuous_of_finiteDimensional.measurable).eval
              exact (ENNReal.measurable_ofReal.comp
                (continuous_abs.measurable.comp hcoord)).pow_const _)]
      _ ≤ (∏ i : Fin n, (ENNReal.ofReal ((M' i i) ^ (-α i.castSucc)) *
            ∫⁻ u : ℝ, (ENNReal.ofReal |u|) ^ (-α i.castSucc) ∂gaussianReal 0 1)) *
            (ENNReal.ofReal ((M (Fin.last n) (Fin.last n)) ^ (-α (Fin.last n))) *
              ∫⁻ u : ℝ, (ENNReal.ofReal |u|) ^ (-α (Fin.last n)) ∂gaussianReal 0 1) :=
            mul_le_mul_left (wei_cholesky_lintegral_pi M' hM' hdiag' (fun i ↦ α i.castSucc) hα') _
      _ = ∏ i : Fin (n + 1), (ENNReal.ofReal ((M i i) ^ (-α i)) *
            ∫⁻ u : ℝ, (ENNReal.ofReal |u|) ^ (-α i) ∂gaussianReal 0 1) := by
            rw [Fin.prod_univ_castSucc]; rfl

/-- **Wei's Cholesky upper bound for negative-exponent Gaussian products**: for a lower
triangular matrix `M` with strictly positive diagonal and exponents `αᵢ ∈ (0, 1)`,
`𝔼[∏ i, |Xᵢ|^(-αᵢ)] ≤ (∏ i, (M i i)^(-αᵢ)) * ∏ i, 𝔼[|Z|^(-αᵢ)]` for `X ~ N(0, M Mᵀ)`. -/
theorem wei_cholesky_upper_bound {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ i j : Fin n, i < j → M i j = 0)
    (hdiag : ∀ i : Fin n, 0 < M i i)
    {α : Fin n → ℝ} (hα : ∀ i : Fin n, α i ∈ Set.Ioo (0 : ℝ) 1) :
    ∫ x : EuclideanSpace ℝ (Fin n), (∏ i : Fin n, |x i| ^ (-α i))
        ∂multivariateGaussian 0 (M * Mᵀ) ≤
      (∏ i : Fin n, (M i i) ^ (-α i)) *
        ∏ i : Fin n, ∫ u : ℝ, |u| ^ (-α i) ∂gaussianReal 0 1 := by
  have hS : (M * Mᵀ).PosDef := posDef_mul_transpose_of_lowerTriangular hM hdiag
  have hint_lhs := integrable_prod_rpow_neg_of_posDef hS hα
  have hle_enn := wei_cholesky_lintegral_pi M hM hdiag α (fun i ↦ (hα i).1)
  have hmap := map_pi_gaussianReal_mulVec_eq_multivariateGaussian M
  have hmeas_mv : Measurable (fun z : Fin n → ℝ ↦ WithLp.toLp 2 (M *ᵥ z)) :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
      (Matrix.mulVecLin M).continuous_of_finiteDimensional).measurable
  have hmeas_prod : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ∏ i : Fin n, (ENNReal.ofReal |x i|) ^ (-α i)) := by fun_prop
  have hlhs_eq :
      ∫⁻ z : Fin n → ℝ, (∏ i : Fin n, (ENNReal.ofReal |(M *ᵥ z) i|) ^ (-α i))
          ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) =
        ENNReal.ofReal (∫ x : EuclideanSpace ℝ (Fin n), (∏ i : Fin n, |x i| ^ (-α i))
          ∂multivariateGaussian 0 (M * Mᵀ)) := by
    have htr : ∫⁻ x : EuclideanSpace ℝ (Fin n), (∏ i : Fin n, (ENNReal.ofReal |x i|) ^ (-α i))
        ∂multivariateGaussian 0 (M * Mᵀ) =
        ∫⁻ z : Fin n → ℝ, (∏ i : Fin n, (ENNReal.ofReal |(M *ᵥ z) i|) ^ (-α i))
          ∂Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) := by
      rw [← hmap, lintegral_map hmeas_prod hmeas_mv]
    rw [← htr, ofReal_integral_eq_lintegral_ofReal hint_lhs
      (.of_forall fun x ↦ Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    have hae : ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂multivariateGaussian 0 (M * Mᵀ),
        ∀ i : Fin n, x i ≠ 0 :=
      ae_all_iff.mpr fun i ↦
        ae_eval_ne_zero_multivariateGaussian hS.posSemidef (hS.diag_pos (i := i))
    refine lintegral_congr_ae ?_
    filter_upwards [hae] with x hx
    rw [ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact Finset.prod_congr rfl fun i _ ↦ ENNReal.ofReal_rpow_of_pos (abs_pos.mpr (hx i))
  have hrhs_eq :
      ∏ i : Fin n, (ENNReal.ofReal ((M i i) ^ (-α i)) *
          ∫⁻ u : ℝ, (ENNReal.ofReal |u|) ^ (-α i) ∂gaussianReal 0 1) =
        ENNReal.ofReal ((∏ i : Fin n, (M i i) ^ (-α i)) *
          ∏ i : Fin n, ∫ u : ℝ, |u| ^ (-α i) ∂gaussianReal 0 1) := by
    simp_rw [fun i ↦ lintegral_ofReal_abs_rpow_gaussianReal (hα i)]
    rw [Finset.prod_mul_distrib,
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦ Real.rpow_nonneg (hdiag i).le _),
      ← ENNReal.ofReal_prod_of_nonneg (fun i _ ↦
        integral_nonneg fun u ↦ Real.rpow_nonneg (abs_nonneg u) _),
      ← ENNReal.ofReal_mul (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hdiag i).le _)]
  rw [hlhs_eq, hrhs_eq] at hle_enn
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hdiag i).le _)
    (Finset.prod_nonneg fun i _ ↦
      integral_nonneg fun u ↦ Real.rpow_nonneg (abs_nonneg u) _))).mp hle_enn

end Papers.arxiv_2308_13740
