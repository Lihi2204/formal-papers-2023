module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihailo Stojnic, "Studying Hopfield models
   via fully lifted random duality theory", arXiv:2312.00071v1,
   https://arxiv.org/abs/2312.00071. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00071.BinaryCascadeOperators

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# 1D Gaussian Convolution Heat Equation and Piecewise Integration by Parts

Under standard Lean axioms, this module establishes the exact 1D Gaussian heat-equation identity
and uniform derivative bounds for log-partition convolutions
`W(v, x) = c⁻¹ log ∫ exp(c f(x + √v z)) dγ(z)` of `1`-Lipschitz, piecewise `C^1` potentials `f`,
used in `DualDerivatives.lean` to prove exact `q_k`-differentiability of `barPsiRd`:

- `gaussConvZ`, `gaussConvZx`, `gaussConvZxx`, `gaussConvZv`, and `gaussConvW` (`W = c⁻¹ log Z`);
- `gaussConvZ_eq_integral_gaussianReal` and `gaussConvW_eq_parisiLogMoment` (Gaussian change of
  variables `y = x + √v z`);
- `gaussConvZx_eq_integral_deriv` (two-sided improper integration by parts over `(-∞, 0]` and
  `(0, ∞)` when `f` is continuous, `1`-Lipschitz, and differentiable on `ℝ \ {0}`);
- `hasDerivAt_gaussConvZ_x`, `hasDerivAt_gaussConvZx_x`, `hasDerivAt_gaussConvZ_v`,
  `hasDerivAt_gaussConvW_x`, `hasDerivAt_gaussConvWx_x`, `hasDerivAt_gaussConvW_v`, and
  `gaussConvWv_eq` (`∂_v W = (1 / 2) ∂_{xx} W + (c / 2) (∂_x W)^2`);
- `abs_gaussConvWx_le_one`, `exists_bound_gaussConvWxx`, `exists_bound_gaussConvWv`, and the
  composite chain rule `hasDerivAt_gaussConvW_comp`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators NNReal Topology

namespace Papers.arxiv_2312_00071

/-! ### 1. Gaussian density integrability and uniform polynomial-exponential domination -/

lemma integrable_exp_mul_abs_gaussianReal_var (v : ℝ≥0) (t : ℝ) :
    Integrable (fun y : ℝ ↦ Real.exp (t * |y|)) (gaussianReal 0 v) := by
  have h1 : Integrable (fun z : ℝ ↦ Real.exp ((t * √(v : ℝ)) * |z|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs_gaussianReal (t * √(v : ℝ))
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ √(v : ℝ) * z) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · ext; simp [Real.sq_sqrt (NNReal.coe_nonneg v)]
  rw [← hmap, integrable_map_measure (by fun_prop) (by fun_prop)]
  refine h1.congr (ae_of_all _ fun z ↦ ?_)
  dsimp only [Function.comp_def]
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]

lemma integrable_exp_neg_div_add_abs (v_hi C : ℝ) (hv : 0 < v_hi) :
    Integrable (fun y : ℝ ↦ Real.exp (-(y ^ 2) / (8 * v_hi) + C * |y|)) := by
  let v4 : ℝ≥0 := (4 * v_hi).toNNReal
  have hv4_pos : 0 < (v4 : ℝ) := by
    rw [Real.coe_toNNReal _ (by positivity)]; positivity
  have hv4_ne : v4 ≠ 0 := (Real.toNNReal_pos.mpr (by positivity)).ne'
  have hv4_eq : (v4 : ℝ) = 4 * v_hi := Real.coe_toNNReal _ (by positivity)
  have hpdf := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    hv4_ne).mp (integrable_exp_mul_abs_gaussianReal_var v4 C)
  have hscaled := hpdf.const_mul (√(2 * π * (v4 : ℝ)))
  refine hscaled.congr (ae_of_all _ fun y ↦ ?_)
  simp only [smul_eq_mul, gaussianPDFReal_def, sub_zero, hv4_eq]
  have hne : √(2 * π * (4 * v_hi)) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  rw [show -(y ^ 2) / (2 * (4 * v_hi)) = -(y ^ 2) / (8 * v_hi) by ring, Real.exp_add]
  field_simp [hne]

private lemma pdf_dom_aux {v_lo v_hi X_hi C : ℝ} (hv_lo : 0 < v_lo) (hv_hi : v_lo ≤ v_hi)
    (hC : 0 ≤ C) {f : ℝ → ℝ} (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|)
    {x v : ℝ} (hx : |x| ≤ X_hi) (hv1 : v_lo ≤ v) (hv2 : v ≤ v_hi) (y : ℝ) :
    (1 + (y - x) ^ 2) * gaussianPDFReal x v.toNNReal y * Real.exp (C * f y) ≤
      ((√(2 * π * v_lo))⁻¹ * ((1 + 2 * X_hi ^ 2) + 16 * v_hi) *
        Real.exp (X_hi ^ 2 / (2 * v_hi) + C * |f 0|)) *
        Real.exp (-(y ^ 2) / (8 * v_hi) + C * |y|) := by
  have hv_pos : 0 < v := lt_of_lt_of_le hv_lo hv1
  have hv_hi_pos : 0 < v_hi := lt_of_lt_of_le hv_lo hv_hi
  have hv_coe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal _ hv_pos.le
  have hsqrt_le : (√(2 * π * v))⁻¹ ≤ (√(2 * π * v_lo))⁻¹ :=
    inv_anti₀ (Real.sqrt_pos.mpr (by positivity))
      (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv1 (by positivity)))
  have hsq_lo : y ^ 2 / 2 - X_hi ^ 2 ≤ (y - x) ^ 2 := by
    have h1 : 0 ≤ (y - 2 * x) ^ 2 := sq_nonneg _
    have hx2 : x ^ 2 ≤ X_hi ^ 2 := by
      rw [← sq_abs x, ← sq_abs X_hi]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx.trans (le_abs_self _)) 2
    linarith
  have hsq_hi : (y - x) ^ 2 ≤ 2 * y ^ 2 + 2 * X_hi ^ 2 := by
    have h1 : 0 ≤ (y + x) ^ 2 := sq_nonneg _
    have hx2 : x ^ 2 ≤ X_hi ^ 2 := by
      rw [← sq_abs x, ← sq_abs X_hi]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx.trans (le_abs_self _)) 2
    linarith
  have hexp_gauss : Real.exp (-(y - x) ^ 2 / (2 * v)) ≤
      Real.exp (X_hi ^ 2 / (2 * v_hi)) *
        Real.exp (-(y ^ 2) / (8 * v_hi)) * Real.exp (-(y ^ 2) / (8 * v_hi)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hdiv1 : -(y - x) ^ 2 / (2 * v) ≤ -(y - x) ^ 2 / (2 * v_hi) := by
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
    have hdiv2 : -(y - x) ^ 2 / (2 * v_hi) ≤ (X_hi ^ 2 - y ^ 2 / 2) / (2 * v_hi) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hring : (X_hi ^ 2 - y ^ 2 / 2) / (2 * v_hi) =
        X_hi ^ 2 / (2 * v_hi) + -(y ^ 2) / (8 * v_hi) + -(y ^ 2) / (8 * v_hi) := by
      field_simp [hv_hi_pos.ne']; ring
    linarith [hdiv1.trans hdiv2]
  have hy2_exp : y ^ 2 * Real.exp (-(y ^ 2) / (8 * v_hi)) ≤ 8 * v_hi := by
    have hle := Real.add_one_le_exp (y ^ 2 / (8 * v_hi))
    have hpos_e : 0 < Real.exp (y ^ 2 / (8 * v_hi)) := Real.exp_pos _
    have h1 : y ^ 2 / (8 * v_hi) ≤ Real.exp (y ^ 2 / (8 * v_hi)) := by linarith
    have h2 : (y ^ 2 / (8 * v_hi)) * Real.exp (-(y ^ 2) / (8 * v_hi)) ≤ 1 := by
      rw [show -(y ^ 2) / (8 * v_hi) = -(y ^ 2 / (8 * v_hi)) by ring, Real.exp_neg]
      exact (mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hpos_e.le)).trans_eq
        (mul_inv_cancel₀ hpos_e.ne')
    calc y ^ 2 * Real.exp (-(y ^ 2) / (8 * v_hi))
        = (8 * v_hi) * ((y ^ 2 / (8 * v_hi)) * Real.exp (-(y ^ 2) / (8 * v_hi))) := by
          field_simp [hv_hi_pos.ne']
      _ ≤ (8 * v_hi) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 8 * v_hi := mul_one _
  have h1_exp : Real.exp (-(y ^ 2) / (8 * v_hi)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
      (by positivity))
  have hpoly_exp : (1 + (y - x) ^ 2) * Real.exp (-(y ^ 2) / (8 * v_hi)) ≤
      (1 + 2 * X_hi ^ 2) + 16 * v_hi := by
    have hx_nn : 0 ≤ 1 + 2 * X_hi ^ 2 := by positivity
    calc (1 + (y - x) ^ 2) * Real.exp (-(y ^ 2) / (8 * v_hi))
        ≤ ((1 + 2 * X_hi ^ 2) + 2 * y ^ 2) * Real.exp (-(y ^ 2) / (8 * v_hi)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = (1 + 2 * X_hi ^ 2) * Real.exp (-(y ^ 2) / (8 * v_hi)) +
            2 * (y ^ 2 * Real.exp (-(y ^ 2) / (8 * v_hi))) := by ring
      _ ≤ (1 + 2 * X_hi ^ 2) * 1 + 2 * (8 * v_hi) :=
          add_le_add (mul_le_mul_of_nonneg_left h1_exp hx_nn)
            (mul_le_mul_of_nonneg_left hy2_exp (by norm_num))
      _ = (1 + 2 * X_hi ^ 2) + 16 * v_hi := by ring
  have hf_le : Real.exp (C * f y) ≤ Real.exp (C * |f 0|) * Real.exp (C * |y|) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := hf_lip y 0
    rw [sub_zero] at h1
    have h2 : f y ≤ |f 0| + |y| := by linarith [(abs_le.mp h1).2, le_abs_self (f 0)]
    nlinarith
  have hpdf_eq : gaussianPDFReal x v.toNNReal y =
      (√(2 * π * v))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * v)) := by
    rw [gaussianPDFReal_def, hv_coe]
  rw [hpdf_eq]
  have hstep1 : (1 + (y - x) ^ 2) * ((√(2 * π * v))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * v))) ≤
      (√(2 * π * v_lo))⁻¹ * ((1 + 2 * X_hi ^ 2) + 16 * v_hi) * Real.exp (X_hi ^ 2 / (2 * v_hi)) *
        Real.exp (-(y ^ 2) / (8 * v_hi)) := by
    have hA : (1 + (y - x) ^ 2) * ((√(2 * π * v))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * v))) ≤
        (√(2 * π * v_lo))⁻¹ * ((1 + (y - x) ^ 2) * Real.exp (-(y - x) ^ 2 / (2 * v))) := by
      rw [← mul_assoc, mul_comm (1 + (y - x) ^ 2) (√(2 * π * v))⁻¹, mul_assoc]
      exact mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
    have hB : (1 + (y - x) ^ 2) * Real.exp (-(y - x) ^ 2 / (2 * v)) ≤
        ((1 + 2 * X_hi ^ 2) + 16 * v_hi) * Real.exp (X_hi ^ 2 / (2 * v_hi)) *
          Real.exp (-(y ^ 2) / (8 * v_hi)) := by
      have hB1 : (1 + (y - x) ^ 2) * Real.exp (-(y - x) ^ 2 / (2 * v)) ≤
          Real.exp (X_hi ^ 2 / (2 * v_hi)) *
            ((1 + (y - x) ^ 2) * Real.exp (-(y ^ 2) / (8 * v_hi))) *
            Real.exp (-(y ^ 2) / (8 * v_hi)) := by
        calc (1 + (y - x) ^ 2) * Real.exp (-(y - x) ^ 2 / (2 * v))
            ≤ (1 + (y - x) ^ 2) * (Real.exp (X_hi ^ 2 / (2 * v_hi)) *
                Real.exp (-(y ^ 2) / (8 * v_hi)) * Real.exp (-(y ^ 2) / (8 * v_hi))) :=
              mul_le_mul_of_nonneg_left hexp_gauss (by positivity)
          _ = _ := by ring
      have hB2 : Real.exp (X_hi ^ 2 / (2 * v_hi)) *
            ((1 + (y - x) ^ 2) * Real.exp (-(y ^ 2) / (8 * v_hi))) *
            Real.exp (-(y ^ 2) / (8 * v_hi)) ≤
          Real.exp (X_hi ^ 2 / (2 * v_hi)) * ((1 + 2 * X_hi ^ 2) + 16 * v_hi) *
            Real.exp (-(y ^ 2) / (8 * v_hi)) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpoly_exp (Real.exp_pos _).le) (Real.exp_pos _).le
      linarith [hB1.trans hB2]
    calc (1 + (y - x) ^ 2) * ((√(2 * π * v))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * v)))
        ≤ (√(2 * π * v_lo))⁻¹ * ((1 + (y - x) ^ 2) * Real.exp (-(y - x) ^ 2 / (2 * v))) := hA
      _ ≤ (√(2 * π * v_lo))⁻¹ * (((1 + 2 * X_hi ^ 2) + 16 * v_hi) *
            Real.exp (X_hi ^ 2 / (2 * v_hi)) * Real.exp (-(y ^ 2) / (8 * v_hi))) :=
          mul_le_mul_of_nonneg_left hB (by positivity)
      _ = _ := by ring
  calc (1 + (y - x) ^ 2) * ((√(2 * π * v))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * v))) *
        Real.exp (C * f y)
      ≤ ((√(2 * π * v_lo))⁻¹ * ((1 + 2 * X_hi ^ 2) + 16 * v_hi) *
          Real.exp (X_hi ^ 2 / (2 * v_hi)) * Real.exp (-(y ^ 2) / (8 * v_hi))) *
          (Real.exp (C * |f 0|) * Real.exp (C * |y|)) :=
        mul_le_mul hstep1 hf_le (Real.exp_pos _).le (by positivity)
    _ = ((√(2 * π * v_lo))⁻¹ * ((1 + 2 * X_hi ^ 2) + 16 * v_hi) *
          Real.exp (X_hi ^ 2 / (2 * v_hi) + C * |f 0|)) *
          Real.exp (-(y ^ 2) / (8 * v_hi) + C * |y|) := by
        rw [Real.exp_add, Real.exp_add]; ring

/-! ### 2. Gaussian convolution operators `Z`, `Z_x`, `Z_{xx}`, `Z_v`, and `W = c⁻¹ log Z` -/

/-- Gaussian convolution partition integral `Z(v, x) = ∫ p(x, v, y) exp(c f(y)) dy`. -/
@[expose] def gaussConvZ (f : ℝ → ℝ) (c v x : ℝ) : ℝ :=
  ∫ y : ℝ, gaussianPDFReal x v.toNNReal y * Real.exp (c * f y)

/-- First `x`-derivative integral `Z_x(v, x) = ∫ ((y - x) / v) p(x, v, y) exp(c f(y)) dy`. -/
@[expose] def gaussConvZx (f : ℝ → ℝ) (c v x : ℝ) : ℝ :=
  ∫ y : ℝ, ((y - x) / v) * gaussianPDFReal x v.toNNReal y * Real.exp (c * f y)

/-- Second `x`-derivative integral
`Z_{xx}(v, x) = ∫ ((y - x)^2 / v^2 - 1 / v) p(x, v, y) exp(c f(y)) dy`. -/
@[expose] def gaussConvZxx (f : ℝ → ℝ) (c v x : ℝ) : ℝ :=
  ∫ y : ℝ, ((y - x) ^ 2 / v ^ 2 - 1 / v) * gaussianPDFReal x v.toNNReal y * Real.exp (c * f y)

/-- Variance derivative `Z_v(v, x) = (1 / 2) Z_{xx}(v, x)`. -/
@[expose] def gaussConvZv (f : ℝ → ℝ) (c v x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * gaussConvZxx f c v x

/-- Log-partition convolution `W(v, x) = c⁻¹ log Z(v, x)`. -/
@[expose] def gaussConvW (f : ℝ → ℝ) (c v x : ℝ) : ℝ :=
  c⁻¹ * Real.log (gaussConvZ f c v x)

/-- First `x`-derivative of `W`. -/
@[expose] def gaussConvWx (f : ℝ → ℝ) (c v x : ℝ) : ℝ :=
  c⁻¹ * (gaussConvZx f c v x / gaussConvZ f c v x)

/-- Second `x`-derivative of `W`. -/
@[expose] def gaussConvWxx (f : ℝ → ℝ) (c v x : ℝ) : ℝ :=
  c⁻¹ * (gaussConvZxx f c v x / gaussConvZ f c v x -
    (gaussConvZx f c v x / gaussConvZ f c v x) ^ 2)

/-- Variance derivative `W_v(v, x) = c⁻¹ Z_v(v, x) / Z(v, x)`. -/
@[expose] def gaussConvWv (f : ℝ → ℝ) (c v x : ℝ) : ℝ :=
  c⁻¹ * (gaussConvZv f c v x / gaussConvZ f c v x)

lemma gaussConvWv_eq (f : ℝ → ℝ) (c v x : ℝ) (hc : c ≠ 0) :
    gaussConvWv f c v x =
      (1 / 2 : ℝ) * gaussConvWxx f c v x + (c / 2) * (gaussConvWx f c v x) ^ 2 := by
  by_cases hZ : gaussConvZ f c v x = 0
  · simp [gaussConvWv, gaussConvZv, gaussConvWxx, gaussConvWx, hZ]
  · rw [gaussConvWv, gaussConvZv, gaussConvWxx, gaussConvWx]
    field_simp [hc, hZ]; ring

lemma gaussConvZ_eq_integral_gaussianReal {f : ℝ → ℝ} (hf_cont : Continuous f) (c : ℝ)
    {v : ℝ} (hv : 0 < v) (x : ℝ) :
    gaussConvZ f c v x = ∫ z : ℝ, Real.exp (c * f (x + √v * z)) ∂(gaussianReal 0 1) := by
  have hv_ne : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have hv_coe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal _ hv.le
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ x + √v * z) = gaussianReal x v.toNNReal := by
    have hcomp : (fun z : ℝ ↦ x + √v * z) = (fun w : ℝ ↦ x + w) ∘ (fun z : ℝ ↦ √v * z) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt hv.le, hv_coe]
  have hm : AEStronglyMeasurable (fun y : ℝ ↦ Real.exp (c * f y))
      ((gaussianReal 0 1).map (fun z : ℝ ↦ x + √v * z)) := by
    rw [hmap]
    exact (Real.continuous_exp.comp (continuous_const.mul hf_cont)).aestronglyMeasurable
  have hint := (integral_map (μ := gaussianReal 0 1) (φ := fun z : ℝ ↦ x + √v * z)
    (by fun_prop) hm).symm
  rw [hmap, integral_gaussianReal_eq_integral_smul hv_ne] at hint
  simpa only [gaussConvZ, smul_eq_mul] using hint.symm

lemma gaussConvW_eq_parisiLogMoment {f : ℝ → ℝ} (hf_cont : Continuous f) (c : ℝ)
    {v : ℝ} (hv : 0 < v) (x : ℝ) :
    gaussConvW f c v x = parisiLogMoment (gaussianReal 0 1) c (fun z ↦ f (x + √v * z)) := by
  rw [gaussConvW, parisiLogMoment_def, gaussConvZ_eq_integral_gaussianReal hf_cont c hv x]

lemma gaussConvZ_pos {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) (c : ℝ) (hc : 0 ≤ c) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    0 < gaussConvZ f c v x := by
  rw [gaussConvZ_eq_integral_gaussianReal hf_cont c hv x]
  have hint : Integrable (fun z : ℝ ↦ Real.exp (c * f (x + √v * z))) (gaussianReal 0 1) := by
    have hf0 := (integrable_exp_mul_abs_gaussianReal (c * √v)).const_mul
      (Real.exp (c * |f x|))
    refine hf0.mono' (Real.continuous_exp.comp (continuous_const.mul
      (hf_cont.comp (by fun_prop)))).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h1 := hf_lip (x + √v * z) x
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    have h2 : f (x + √v * z) ≤ |f x| + √v * |z| := by linarith [(abs_le.mp h1).2, le_abs_self (f x)]
    nlinarith
  rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun z ↦ (Real.exp_pos _).le) hint,
    show Function.support (fun z : ℝ ↦ Real.exp (c * f (x + √v * z))) = Set.univ from by
      ext z; simp [(Real.exp_pos _).ne'], measure_univ]
  exact zero_lt_one

private lemma integrable_pdf_poly {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) {C : ℝ} (hC : 0 ≤ C) {v : ℝ} (hv : 0 < v) (x : ℝ)
    (M : ℝ) (g : ℝ → ℝ) (hg_m : Measurable g) (hg_bd : ∀ y, |g y| ≤ M * (1 + (y - x) ^ 2)) :
    Integrable (fun y : ℝ ↦ g y * gaussianPDFReal x v.toNNReal y * Real.exp (C * f y)) := by
  have hM : 0 ≤ M := by
    have := hg_bd x
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, mul_one] at this
    exact (abs_nonneg _).trans this
  let K : ℝ := (√(2 * π * v))⁻¹ * ((1 + 2 * |x| ^ 2) + 16 * v) *
    Real.exp (|x| ^ 2 / (2 * v) + C * |f 0|)
  refine ((integrable_exp_neg_div_add_abs v C hv).const_mul (M * K)).mono' ?_ ?_
  · have hm : Measurable (fun y : ℝ ↦ g y * gaussianPDFReal x v.toNNReal y * Real.exp (C * f y)) :=
      (hg_m.mul (measurable_gaussianPDFReal x v.toNNReal)).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul hf_cont.measurable))
    exact hm.aestronglyMeasurable
  · refine ae_of_all _ fun y ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
      abs_of_pos (Real.exp_pos _)]
    have hdom := pdf_dom_aux hv le_rfl hC hf_lip (le_rfl : |x| ≤ |x|) le_rfl le_rfl y
    calc |g y| * gaussianPDFReal x v.toNNReal y * Real.exp (C * f y)
        ≤ (M * (1 + (y - x) ^ 2)) * gaussianPDFReal x v.toNNReal y * Real.exp (C * f y) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hg_bd y) (gaussianPDFReal_nonneg _ _ _))
            (Real.exp_pos _).le
      _ = M * ((1 + (y - x) ^ 2) * gaussianPDFReal x v.toNNReal y * Real.exp (C * f y)) := by ring
      _ ≤ M * (K * Real.exp (-(y ^ 2) / (8 * v) + C * |y|)) :=
          mul_le_mul_of_nonneg_left hdom hM
      _ = (M * K) * Real.exp (-(y ^ 2) / (8 * v) + C * |y|) := by ring

private lemma abs_le_one_add_sq (u : ℝ) : |u| ≤ 1 + u ^ 2 := by
  nlinarith [sq_nonneg (|u| - 1), sq_abs u]

lemma continuousOn_gaussConvZ {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) {C : ℝ} (hC : 0 ≤ C) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gaussConvZ f C p.1 p.2) (Ioi 0 ×ˢ univ) := by
  intro ⟨v₀, x₀⟩ hp₀
  have hv₀ : 0 < v₀ := hp₀.1
  let v_lo := v₀ / 2
  let v_hi := v₀ + 1
  let X_hi := |x₀| + 1
  have hv_lo : 0 < v_lo := half_pos hv₀
  let s : Set (ℝ × ℝ) := Ioo v_lo v_hi ×ˢ Ioo (x₀ - 1) (x₀ + 1)
  have hs_nhds : s ∈ 𝓝 (v₀, x₀) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by dsimp [v_lo]; linarith, by dsimp [v_hi]; linarith⟩, ⟨by linarith, by linarith⟩⟩
  let K : ℝ := (√(2 * π * v_lo))⁻¹ * ((1 + 2 * X_hi ^ 2) + 16 * v_hi) *
    Real.exp (X_hi ^ 2 / (2 * v_hi) + C * |f 0|)
  have hcont_s : ContinuousOn (fun p : ℝ × ℝ ↦ gaussConvZ f C p.1 p.2) s := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine MeasureTheory.continuous_of_dominated
      (bound := fun y ↦ K * Real.exp (-(y ^ 2) / (8 * v_hi) + C * |y|))
      (fun p ↦ ?_) (fun p ↦ ae_of_all _ fun y ↦ ?_)
      ((integrable_exp_neg_div_add_abs v_hi C (by dsimp [v_hi]; positivity)).const_mul K)
      (ae_of_all _ fun y ↦ ?_)
    · have hm : Measurable
          (fun y : ℝ ↦ gaussianPDFReal p.1.2 p.1.1.toNNReal y * Real.exp (C * f y)) :=
        (measurable_gaussianPDFReal _ _).mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul hf_cont.measurable))
      exact hm.aestronglyMeasurable
    · have hv1 : v_lo ≤ p.1.1 := p.2.1.1.le
      have hv2 : p.1.1 ≤ v_hi := p.2.1.2.le
      have hx : |p.1.2| ≤ X_hi := by
        have h1 : |p.1.2 - x₀| ≤ 1 := abs_le.mpr
          ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
        dsimp [X_hi]
        linarith [abs_sub_abs_le_abs_sub p.1.2 x₀]
      have hdom := pdf_dom_aux hv_lo (by dsimp [v_lo, v_hi]; linarith) hC hf_lip hx hv1 hv2 y
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
        abs_of_pos (Real.exp_pos _)]
      have h1_le : gaussianPDFReal p.1.2 p.1.1.toNNReal y * Real.exp (C * f y) ≤
          (1 + (y - p.1.2) ^ 2) * gaussianPDFReal p.1.2 p.1.1.toNNReal y * Real.exp (C * f y) :=
        mul_le_mul_of_nonneg_right
          (le_mul_of_one_le_left (gaussianPDFReal_nonneg _ _ _)
            (by linarith [sq_nonneg (y - p.1.2)]))
          (Real.exp_pos _).le
      exact h1_le.trans hdom
    · have hv_cont : Continuous (fun p : s ↦ p.1.1) := continuous_fst.comp continuous_subtype_val
      have hx_cont : Continuous (fun p : s ↦ p.1.2) := continuous_snd.comp continuous_subtype_val
      have hv_pos_s : ∀ p : s, 0 < p.1.1 := fun p ↦ lt_trans hv_lo p.2.1.1
      have hpdf_eq : (fun p : s ↦ gaussianPDFReal p.1.2 p.1.1.toNNReal y * Real.exp (C * f y)) =
          fun p : s ↦ (√(2 * π * p.1.1))⁻¹ *
            Real.exp (-((y - p.1.2) ^ 2) / (2 * p.1.1)) * Real.exp (C * f y) := by
        ext p; rw [gaussianPDFReal_def, Real.coe_toNNReal _ (hv_pos_s p).le]
      rw [hpdf_eq]
      refine Continuous.mul (Continuous.mul ?_ ?_) continuous_const
      · exact (Continuous.sqrt (continuous_const.mul hv_cont)).inv₀ fun p ↦
          Real.sqrt_ne_zero'.mpr (mul_pos (mul_pos two_pos Real.pi_pos) (hv_pos_s p))
      · refine Real.continuous_exp.comp (((continuous_const.sub hx_cont).pow 2).neg.div
          (continuous_const.mul hv_cont) fun p ↦ (mul_pos two_pos (hv_pos_s p)).ne')
  exact (hcont_s.continuousAt hs_nhds).continuousWithinAt

lemma continuousOn_gaussConvZxx {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) {C : ℝ} (hC : 0 ≤ C) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gaussConvZxx f C p.1 p.2) (Ioi 0 ×ˢ univ) := by
  intro ⟨v₀, x₀⟩ hp₀
  have hv₀ : 0 < v₀ := hp₀.1
  let v_lo := v₀ / 2
  let v_hi := v₀ + 1
  let X_hi := |x₀| + 1
  have hv_lo : 0 < v_lo := half_pos hv₀
  let s : Set (ℝ × ℝ) := Ioo v_lo v_hi ×ˢ Ioo (x₀ - 1) (x₀ + 1)
  have hs_nhds : s ∈ 𝓝 (v₀, x₀) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds
      ⟨⟨by dsimp [v_lo]; linarith, by dsimp [v_hi]; linarith⟩, ⟨by linarith, by linarith⟩⟩
  let M : ℝ := v_lo⁻¹ ^ 2 + v_lo⁻¹
  let K : ℝ := (√(2 * π * v_lo))⁻¹ * ((1 + 2 * X_hi ^ 2) + 16 * v_hi) *
    Real.exp (X_hi ^ 2 / (2 * v_hi) + C * |f 0|)
  have hcont_s : ContinuousOn (fun p : ℝ × ℝ ↦ gaussConvZxx f C p.1 p.2) s := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine MeasureTheory.continuous_of_dominated
      (bound := fun y ↦ (M * K) * Real.exp (-(y ^ 2) / (8 * v_hi) + C * |y|))
      (fun p ↦ ?_) (fun p ↦ ae_of_all _ fun y ↦ ?_)
      ((integrable_exp_neg_div_add_abs v_hi C (by dsimp [v_hi]; positivity)).const_mul (M * K))
      (ae_of_all _ fun y ↦ ?_)
    · have hm : Measurable (fun y : ℝ ↦
          ((y - p.1.2) ^ 2 / p.1.1 ^ 2 - 1 / p.1.1) *
            gaussianPDFReal p.1.2 p.1.1.toNNReal y * Real.exp (C * f y)) :=
        (((by fun_prop : Measurable fun y ↦ (y - p.1.2) ^ 2 / p.1.1 ^ 2 - 1 / p.1.1).mul
          (measurable_gaussianPDFReal _ _)).mul
          (Real.continuous_exp.measurable.comp (measurable_const.mul hf_cont.measurable)))
      exact hm.aestronglyMeasurable
    · have hv1 : v_lo ≤ p.1.1 := p.2.1.1.le
      have hv2 : p.1.1 ≤ v_hi := p.2.1.2.le
      have hx : |p.1.2| ≤ X_hi := by
        have h1 : |p.1.2 - x₀| ≤ 1 := abs_le.mpr
          ⟨by linarith [p.2.2.1], by linarith [p.2.2.2]⟩
        dsimp [X_hi]
        linarith [abs_sub_abs_le_abs_sub p.1.2 x₀]
      have hdom := pdf_dom_aux hv_lo (by dsimp [v_lo, v_hi]; linarith) hC hf_lip hx hv1 hv2 y
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
        abs_of_pos (Real.exp_pos _)]
      have hbd_coeff : |(y - p.1.2) ^ 2 / p.1.1 ^ 2 - 1 / p.1.1| ≤ M * (1 + (y - p.1.2) ^ 2) := by
        have hv_pos := lt_of_lt_of_le hv_lo hv1
        have h1 : (y - p.1.2) ^ 2 / p.1.1 ^ 2 ≤ v_lo⁻¹ ^ 2 * (y - p.1.2) ^ 2 := by
          rw [div_eq_mul_inv, mul_comm, ← inv_pow]
          exact mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (inv_nonneg.mpr hv_pos.le)
              (inv_anti₀ hv_lo hv1) 2) (sq_nonneg _)
        have h2 : 1 / p.1.1 ≤ v_lo⁻¹ := by rw [one_div]; exact inv_anti₀ hv_lo hv1
        have hpos1 : |(y - p.1.2) ^ 2 / p.1.1 ^ 2| = (y - p.1.2) ^ 2 / p.1.1 ^ 2 :=
          abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
        have hpos2 : |1 / p.1.1| = 1 / p.1.1 :=
          abs_of_nonneg (one_div_nonneg.mpr hv_pos.le)
        have htri : |(y - p.1.2) ^ 2 / p.1.1 ^ 2 - 1 / p.1.1| ≤
            (y - p.1.2) ^ 2 / p.1.1 ^ 2 + 1 / p.1.1 :=
          (abs_sub ((y - p.1.2) ^ 2 / p.1.1 ^ 2) (1 / p.1.1)).trans_eq (by rw [hpos1, hpos2])
        calc |(y - p.1.2) ^ 2 / p.1.1 ^ 2 - 1 / p.1.1|
            ≤ (y - p.1.2) ^ 2 / p.1.1 ^ 2 + 1 / p.1.1 := htri
          _ ≤ v_lo⁻¹ ^ 2 * (y - p.1.2) ^ 2 + v_lo⁻¹ := add_le_add h1 h2
          _ ≤ M * (1 + (y - p.1.2) ^ 2) := by
              dsimp only [M]
              nlinarith [sq_nonneg (y - p.1.2), pow_pos (inv_pos.mpr hv_lo) 2, inv_pos.mpr hv_lo]
      calc |(y - p.1.2) ^ 2 / p.1.1 ^ 2 - 1 / p.1.1| *
              gaussianPDFReal p.1.2 p.1.1.toNNReal y * Real.exp (C * f y)
          ≤ (M * (1 + (y - p.1.2) ^ 2)) *
              gaussianPDFReal p.1.2 p.1.1.toNNReal y * Real.exp (C * f y) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hbd_coeff (gaussianPDFReal_nonneg _ _ _))
              (Real.exp_pos _).le
        _ = M * ((1 + (y - p.1.2) ^ 2) * gaussianPDFReal p.1.2 p.1.1.toNNReal y *
              Real.exp (C * f y)) := by ring
        _ ≤ M * (K * Real.exp (-(y ^ 2) / (8 * v_hi) + C * |y|)) :=
            mul_le_mul_of_nonneg_left hdom (by dsimp only [M]; positivity)
        _ = (M * K) * Real.exp (-(y ^ 2) / (8 * v_hi) + C * |y|) := by ring
    · have hv_cont : Continuous (fun p : s ↦ p.1.1) := continuous_fst.comp continuous_subtype_val
      have hx_cont : Continuous (fun p : s ↦ p.1.2) := continuous_snd.comp continuous_subtype_val
      have hv_pos_s : ∀ p : s, 0 < p.1.1 := fun p ↦ lt_trans hv_lo p.2.1.1
      have hpdf_eq : (fun p : s ↦ ((y - p.1.2) ^ 2 / p.1.1 ^ 2 - 1 / p.1.1) *
            gaussianPDFReal p.1.2 p.1.1.toNNReal y * Real.exp (C * f y)) =
          fun p : s ↦ ((y - p.1.2) ^ 2 / p.1.1 ^ 2 - 1 / p.1.1) * ((√(2 * π * p.1.1))⁻¹ *
            Real.exp (-((y - p.1.2) ^ 2) / (2 * p.1.1))) * Real.exp (C * f y) := by
        ext p; rw [gaussianPDFReal_def, Real.coe_toNNReal _ (hv_pos_s p).le]
      rw [hpdf_eq]
      refine Continuous.mul (Continuous.mul ?_ (Continuous.mul ?_ ?_)) continuous_const
      · exact ((((continuous_const.sub hx_cont).pow 2).div (hv_cont.pow 2)
          fun p ↦ pow_ne_zero 2 (hv_pos_s p).ne').sub
          (continuous_const.div hv_cont fun p ↦ (hv_pos_s p).ne'))
      · exact (Continuous.sqrt (continuous_const.mul hv_cont)).inv₀ fun p ↦
          Real.sqrt_ne_zero'.mpr (mul_pos (mul_pos two_pos Real.pi_pos) (hv_pos_s p))
      · exact Real.continuous_exp.comp (((continuous_const.sub hx_cont).pow 2).neg.div
          (continuous_const.mul hv_cont) fun p ↦ (mul_pos two_pos (hv_pos_s p)).ne')
  exact (hcont_s.continuousAt hs_nhds).continuousWithinAt

lemma continuousOn_gaussConvWv {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) {C : ℝ} (hC : 0 < C) :
    ContinuousOn (fun p : ℝ × ℝ ↦ gaussConvWv f C p.1 p.2) (Ioi 0 ×ˢ univ) := by
  have hZv : ContinuousOn (fun p : ℝ × ℝ ↦ gaussConvZv f C p.1 p.2) (Ioi 0 ×ˢ univ) :=
    continuousOn_const.mul (continuousOn_gaussConvZxx hf_cont hf_lip hC.le)
  have hZ := continuousOn_gaussConvZ hf_cont hf_lip hC.le
  exact continuousOn_const.mul
    (hZv.div hZ fun p hp ↦ (gaussConvZ_pos hf_cont hf_lip C hC.le hp.1 p.2).ne')

/-! ### 3. Exact `x` and `v` derivatives of `Z`, `Z_x`, and `W` -/

lemma hasDerivAt_gaussConvZ_x {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) {C : ℝ} (hC : 0 ≤ C) {v : ℝ} (hv : 0 < v)
    (x₀ : ℝ) :
    HasDerivAt (gaussConvZ f C v) (gaussConvZx f C v x₀) x₀ := by
  let X_hi := |x₀| + 1
  let s : Set ℝ := Ioo (x₀ - 1) (x₀ + 1)
  have hs : s ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  let M : ℝ := v⁻¹
  let K : ℝ := (√(2 * π * v))⁻¹ * ((1 + 2 * X_hi ^ 2) + 16 * v) *
    Real.exp (X_hi ^ 2 / (2 * v) + C * |f 0|)
  have hv_coe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal _ hv.le
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ) hs
    (F := fun x y ↦ gaussianPDFReal x v.toNNReal y * Real.exp (C * f y))
    (F' := fun x y ↦ ((y - x) / v) * gaussianPDFReal x v.toNNReal y * Real.exp (C * f y))
    (bound := fun y ↦ (M * K) * Real.exp (-(y ^ 2) / (8 * v) + C * |y|))
    ?_ ?_ ?_ ?_ ?_ ?_).2
  · refine Eventually.of_forall fun x ↦ ((measurable_gaussianPDFReal x v.toNNReal).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul hf_cont.measurable))).aestronglyMeasurable
  · exact (integrable_pdf_poly hf_cont hf_lip hC hv x₀ 1 (fun _ ↦ 1) measurable_const
      fun y ↦ by rw [abs_one, one_mul]; linarith [sq_nonneg (y - x₀)]).congr
      (ae_of_all _ fun y ↦ by dsimp only; rw [one_mul])
  · refine (((by fun_prop : Measurable fun y ↦ (y - x₀) / v).mul
      (measurable_gaussianPDFReal x₀ v.toNNReal)).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul hf_cont.measurable))).aestronglyMeasurable
  · refine ae_of_all _ fun y x hx ↦ ?_
    have hx_bd : |x| ≤ X_hi := by
      have h1 : |x - x₀| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      dsimp [X_hi]; linarith [abs_sub_abs_le_abs_sub x x₀]
    have hdom := pdf_dom_aux hv le_rfl hC hf_lip hx_bd le_rfl le_rfl y
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
      abs_of_pos (Real.exp_pos _), abs_div, abs_of_pos hv]
    have hbd : |y - x| / v ≤ M * (1 + (y - x) ^ 2) := by
      rw [div_eq_mul_inv, mul_comm]
      exact mul_le_mul_of_nonneg_left (abs_le_one_add_sq _) (by positivity)
    calc (|y - x| / v) * gaussianPDFReal x v.toNNReal y * Real.exp (C * f y)
        ≤ (M * (1 + (y - x) ^ 2)) * gaussianPDFReal x v.toNNReal y * Real.exp (C * f y) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbd (gaussianPDFReal_nonneg _ _ _)) (Real.exp_pos _).le
      _ = M * ((1 + (y - x) ^ 2) * gaussianPDFReal x v.toNNReal y * Real.exp (C * f y)) := by ring
      _ ≤ M * (K * Real.exp (-(y ^ 2) / (8 * v) + C * |y|)) :=
          mul_le_mul_of_nonneg_left hdom (by dsimp [M]; positivity)
      _ = (M * K) * Real.exp (-(y ^ 2) / (8 * v) + C * |y|) := by ring
  · exact (integrable_exp_neg_div_add_abs v C hv).const_mul (M * K)
  · refine ae_of_all _ fun y x _ ↦ ?_
    have hpdf : HasDerivAt (fun t ↦ gaussianPDFReal t v.toNNReal y)
        (((y - x) / v) * gaussianPDFReal x v.toNNReal y) x := by
      simp_rw [← TauCeti.Probability.gaussianPDFRealEReal_coe]
      refine (TauCeti.Probability.hasDerivAt_gaussianPDFRealEReal v.toNNReal (y : EReal)
        x).congr_deriv ?_
      simp only [TauCeti.Probability.gaussianPDFRealEReal_coe, EReal.toReal_coe, hv_coe]
      ring
    exact hpdf.mul_const _

lemma hasDerivAt_gaussConvZx_x {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) {C : ℝ} (hC : 0 ≤ C) {v : ℝ} (hv : 0 < v)
    (x₀ : ℝ) :
    HasDerivAt (gaussConvZx f C v) (gaussConvZxx f C v x₀) x₀ := by
  let X_hi := |x₀| + 1
  let s : Set ℝ := Ioo (x₀ - 1) (x₀ + 1)
  have hs : s ∈ 𝓝 x₀ := Ioo_mem_nhds (by linarith) (by linarith)
  let M : ℝ := v⁻¹ ^ 2 + v⁻¹
  let K : ℝ := (√(2 * π * v))⁻¹ * ((1 + 2 * X_hi ^ 2) + 16 * v) *
    Real.exp (X_hi ^ 2 / (2 * v) + C * |f 0|)
  have hv_coe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal _ hv.le
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ) hs
    (F := fun x y ↦ ((y - x) / v) * gaussianPDFReal x v.toNNReal y * Real.exp (C * f y))
    (F' := fun x y ↦ ((y - x) ^ 2 / v ^ 2 - 1 / v) * gaussianPDFReal x v.toNNReal y *
      Real.exp (C * f y))
    (bound := fun y ↦ (M * K) * Real.exp (-(y ^ 2) / (8 * v) + C * |y|))
    ?_ ?_ ?_ ?_ ?_ ?_).2
  · refine Eventually.of_forall fun x ↦ (((by fun_prop : Measurable fun y ↦ (y - x) / v).mul
      (measurable_gaussianPDFReal x v.toNNReal)).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul hf_cont.measurable))).aestronglyMeasurable
  · exact integrable_pdf_poly hf_cont hf_lip hC hv x₀ v⁻¹ (fun y ↦ (y - x₀) / v) (by fun_prop)
      fun y ↦ by
        rw [abs_div, abs_of_pos hv, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (abs_le_one_add_sq _) (by positivity)
  · refine (((by fun_prop : Measurable fun y ↦ (y - x₀) ^ 2 / v ^ 2 - 1 / v).mul
      (measurable_gaussianPDFReal x₀ v.toNNReal)).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul hf_cont.measurable))).aestronglyMeasurable
  · refine ae_of_all _ fun y x hx ↦ ?_
    have hx_bd : |x| ≤ X_hi := by
      have h1 : |x - x₀| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
      dsimp [X_hi]; linarith [abs_sub_abs_le_abs_sub x x₀]
    have hdom := pdf_dom_aux hv le_rfl hC hf_lip hx_bd le_rfl le_rfl y
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
      abs_of_pos (Real.exp_pos _)]
    have hbd : |(y - x) ^ 2 / v ^ 2 - 1 / v| ≤ M * (1 + (y - x) ^ 2) := by
      have hpos1 : |(y - x) ^ 2 / v ^ 2| = (y - x) ^ 2 / v ^ 2 :=
        abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
      have hpos2 : |1 / v| = 1 / v := abs_of_nonneg (one_div_nonneg.mpr hv.le)
      have htri : |(y - x) ^ 2 / v ^ 2 - 1 / v| ≤ (y - x) ^ 2 / v ^ 2 + 1 / v :=
        (abs_sub ((y - x) ^ 2 / v ^ 2) (1 / v)).trans_eq (by rw [hpos1, hpos2])
      calc |(y - x) ^ 2 / v ^ 2 - 1 / v|
          ≤ (y - x) ^ 2 / v ^ 2 + 1 / v := htri
        _ = v⁻¹ ^ 2 * (y - x) ^ 2 + v⁻¹ := by rw [div_eq_mul_inv, ← inv_pow, one_div, mul_comm]
        _ ≤ M * (1 + (y - x) ^ 2) := by
            dsimp only [M]
            nlinarith [sq_nonneg (y - x), inv_nonneg.mpr hv.le, sq_nonneg v⁻¹]
    calc |(y - x) ^ 2 / v ^ 2 - 1 / v| * gaussianPDFReal x v.toNNReal y * Real.exp (C * f y)
        ≤ (M * (1 + (y - x) ^ 2)) * gaussianPDFReal x v.toNNReal y * Real.exp (C * f y) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbd (gaussianPDFReal_nonneg _ _ _)) (Real.exp_pos _).le
      _ = M * ((1 + (y - x) ^ 2) * gaussianPDFReal x v.toNNReal y * Real.exp (C * f y)) := by ring
      _ ≤ M * (K * Real.exp (-(y ^ 2) / (8 * v) + C * |y|)) :=
          mul_le_mul_of_nonneg_left hdom (by dsimp [M]; positivity)
      _ = (M * K) * Real.exp (-(y ^ 2) / (8 * v) + C * |y|) := by ring
  · exact (integrable_exp_neg_div_add_abs v C hv).const_mul (M * K)
  · refine ae_of_all _ fun y x _ ↦ ?_
    have hlin : HasDerivAt (fun t : ℝ ↦ (y - t) / v) (-1 / v) x := by
      have hd := ((hasDerivAt_const x y).sub (hasDerivAt_id x)).div_const v
      exact hd.congr_deriv (by ring)
    have hpdf : HasDerivAt (fun t ↦ gaussianPDFReal t v.toNNReal y)
        (((y - x) / v) * gaussianPDFReal x v.toNNReal y) x := by
      simp_rw [← TauCeti.Probability.gaussianPDFRealEReal_coe]
      refine (TauCeti.Probability.hasDerivAt_gaussianPDFRealEReal v.toNNReal (y : EReal)
        x).congr_deriv ?_
      simp only [TauCeti.Probability.gaussianPDFRealEReal_coe, EReal.toReal_coe, hv_coe]
      ring
    exact ((hlin.mul hpdf).mul_const _).congr_deriv (by ring)

lemma hasDerivAt_gaussConvZ_v {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) {C : ℝ} (hC : 0 ≤ C) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (x : ℝ) :
    HasDerivAt (fun v ↦ gaussConvZ f C v x) (gaussConvZv f C v₀ x) v₀ := by
  let v_lo := v₀ / 2
  let v_hi := v₀ + 1
  have hv_lo : 0 < v_lo := half_pos hv₀
  let s : Set ℝ := Ioo v_lo v_hi
  have hs : s ∈ 𝓝 v₀ := Ioo_mem_nhds (by dsimp [v_lo]; linarith) (by dsimp [v_hi]; linarith)
  let M : ℝ := (1 / 2 : ℝ) * (v_lo⁻¹ ^ 2 + v_lo⁻¹)
  let K : ℝ := (√(2 * π * v_lo))⁻¹ * ((1 + 2 * |x| ^ 2) + 16 * v_hi) *
    Real.exp (|x| ^ 2 / (2 * v_hi) + C * |f 0|)
  have hdrv : HasDerivAt
      (fun v ↦ ∫ y : ℝ, gaussianPDFReal x v.toNNReal y * Real.exp (C * f y))
      (∫ y : ℝ, (1 / 2 : ℝ) * ((y - x) ^ 2 / v₀ ^ 2 - 1 / v₀) *
        gaussianPDFReal x v₀.toNNReal y * Real.exp (C * f y)) v₀ :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (E := ℝ) (μ := volume) hs
      (F := fun v y ↦ gaussianPDFReal x v.toNNReal y * Real.exp (C * f y))
      (F' := fun v y ↦ (1 / 2 : ℝ) * ((y - x) ^ 2 / v ^ 2 - 1 / v) *
        gaussianPDFReal x v.toNNReal y * Real.exp (C * f y))
      (bound := fun y ↦ (M * K) * Real.exp (-(y ^ 2) / (8 * v_hi) + C * |y|))
      ?_ ?_ ?_ ?_ ?_ ?_).2
  · refine hdrv.congr_deriv ?_
    dsimp only [gaussConvZv, gaussConvZxx]
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by ring)
  · filter_upwards [hs] with v _
    exact ((measurable_gaussianPDFReal x v.toNNReal).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul hf_cont.measurable))).aestronglyMeasurable
  · exact (integrable_pdf_poly hf_cont hf_lip hC hv₀ x 1 (fun _ ↦ 1) measurable_const
      fun y ↦ by rw [abs_one, one_mul]; linarith [sq_nonneg (y - x)]).congr
      (ae_of_all _ fun y ↦ by dsimp only; rw [one_mul])
  · refine (((by fun_prop : Measurable fun y ↦ (1 / 2 : ℝ) * ((y - x) ^ 2 / v₀ ^ 2 - 1 / v₀)).mul
      (measurable_gaussianPDFReal x v₀.toNNReal)).mul
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul hf_cont.measurable))).aestronglyMeasurable
  · refine ae_of_all _ fun y v hv ↦ ?_
    have hv1 : v_lo ≤ v := hv.1.le
    have hv2 : v ≤ v_hi := hv.2.le
    have hdom := pdf_dom_aux hv_lo (by dsimp [v_lo, v_hi]; linarith) hC hf_lip
      (le_rfl : |x| ≤ |x|) hv1 hv2 y
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _),
      abs_of_pos (Real.exp_pos _)]
    have hbd : |(1 / 2 : ℝ) * ((y - x) ^ 2 / v ^ 2 - 1 / v)| ≤ M * (1 + (y - x) ^ 2) := by
      have hv_pos := lt_of_lt_of_le hv_lo hv1
      have h1 : (y - x) ^ 2 / v ^ 2 ≤ v_lo⁻¹ ^ 2 * (y - x) ^ 2 := by
        rw [div_eq_mul_inv, mul_comm, ← inv_pow]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (inv_nonneg.mpr hv_pos.le) (inv_anti₀ hv_lo hv1) 2) (sq_nonneg _)
      have h2 : 1 / v ≤ v_lo⁻¹ := by rw [one_div]; exact inv_anti₀ hv_lo hv1
      have hpos1 : |(y - x) ^ 2 / v ^ 2| = (y - x) ^ 2 / v ^ 2 :=
        abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _))
      have hpos2 : |1 / v| = 1 / v := abs_of_nonneg (one_div_nonneg.mpr hv_pos.le)
      have htri : |(y - x) ^ 2 / v ^ 2 - 1 / v| ≤ (y - x) ^ 2 / v ^ 2 + 1 / v :=
        (abs_sub ((y - x) ^ 2 / v ^ 2) (1 / v)).trans_eq (by rw [hpos1, hpos2])
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2 : ℝ) * |(y - x) ^ 2 / v ^ 2 - 1 / v|
          ≤ (1 / 2 : ℝ) * ((y - x) ^ 2 / v ^ 2 + 1 / v) := by linarith
        _ ≤ (1 / 2 : ℝ) * (v_lo⁻¹ ^ 2 * (y - x) ^ 2 + v_lo⁻¹) := by linarith
        _ ≤ M * (1 + (y - x) ^ 2) := by
            dsimp only [M]
            nlinarith [sq_nonneg (y - x), pow_pos (inv_pos.mpr hv_lo) 2, inv_pos.mpr hv_lo]
    calc |(1 / 2 : ℝ) * ((y - x) ^ 2 / v ^ 2 - 1 / v)| *
            gaussianPDFReal x v.toNNReal y * Real.exp (C * f y)
        ≤ (M * (1 + (y - x) ^ 2)) * gaussianPDFReal x v.toNNReal y * Real.exp (C * f y) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hbd (gaussianPDFReal_nonneg _ _ _)) (Real.exp_pos _).le
      _ = M * ((1 + (y - x) ^ 2) * gaussianPDFReal x v.toNNReal y * Real.exp (C * f y)) := by ring
      _ ≤ M * (K * Real.exp (-(y ^ 2) / (8 * v_hi) + C * |y|)) :=
          mul_le_mul_of_nonneg_left hdom (by dsimp [M]; positivity)
      _ = (M * K) * Real.exp (-(y ^ 2) / (8 * v_hi) + C * |y|) := by ring
  · exact (integrable_exp_neg_div_add_abs v_hi C (by dsimp [v_hi]; positivity)).const_mul (M * K)
  · refine ae_of_all _ fun y v hv ↦ ?_
    have hv_pos : 0 < v := lt_trans hv_lo hv.1
    have hev : (fun t : ℝ ↦ gaussianPDFReal x t.toNNReal y * Real.exp (C * f y)) =ᶠ[𝓝 v]
        fun t ↦ (2 * π * t) ^ (-1 / 2 : ℝ) * Real.exp ((-(y - x) ^ 2) * (2 * t)⁻¹) *
          Real.exp (C * f y) := by
      filter_upwards [Ioi_mem_nhds hv_pos] with t ht
      have ht_pos : 0 < t := mem_Ioi.mp ht
      rw [gaussianPDFReal_def]
      dsimp only
      rw [Real.coe_toNNReal _ ht_pos.le, Real.sqrt_eq_rpow,
        ← Real.rpow_neg (by positivity), show -(1 / 2 : ℝ) = -1 / 2 by ring,
        show -((y - x) ^ 2) / (2 * t) = (-(y - x) ^ 2) * (2 * t)⁻¹ by ring]
    have hpow : HasDerivAt (fun t : ℝ ↦ (2 * π * t) ^ (-1 / 2 : ℝ))
        ((-1 / 2 : ℝ) * (2 * π * v) ^ (-1 / 2 - 1 : ℝ) * (2 * π)) v := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ (2 * π * t) ^ (-1 / 2 : ℝ))
          ((2 * π * 1) * (-1 / 2 : ℝ) * (2 * π * v) ^ (-1 / 2 - 1 : ℝ)) v :=
        ((hasDerivAt_id v).const_mul (2 * π)).rpow_const
          (p := (-1 / 2 : ℝ)) (Or.inl (by dsimp only [id_eq]; positivity))
      exact hd1.congr_deriv (by ring)
    have hexp_arg : HasDerivAt (fun t : ℝ ↦ (-(y - x) ^ 2) * (2 * t)⁻¹)
        ((-(y - x) ^ 2) * (-(2 * v ^ 2)⁻¹)) v := by
      have hd_inv := ((hasDerivAt_id v).const_mul (2 : ℝ)).inv
        (by dsimp only [id_eq]; positivity : 2 * id v ≠ 0)
      refine (hd_inv.const_mul (-(y - x) ^ 2)).congr_deriv ?_
      dsimp only [id_eq]
      field_simp [hv_pos.ne']
    refine (((hpow.mul hexp_arg.exp).mul_const (Real.exp (C * f y))).congr_of_eventuallyEq
      hev).congr_deriv ?_
    have hv_coe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal _ hv_pos.le
    rw [gaussianPDFReal_def]
    dsimp only
    rw [hv_coe]
    have h12 : (2 * π * v) ^ (-1 / 2 - 1 : ℝ) =
        (2 * π * v) ^ (-1 / 2 : ℝ) * (2 * π * v)⁻¹ := by
      rw [Real.rpow_sub (by positivity), Real.rpow_one, div_eq_mul_inv]
    have hr : (2 * π * v) ^ (-1 / 2 : ℝ) = (√(2 * π * v))⁻¹ := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow]
    rw [h12, hr, show -((y - x) ^ 2) / (2 * v) = (-(y - x) ^ 2) * (2 * v)⁻¹ by ring]
    field_simp [hv_pos.ne', Real.pi_ne_zero]; ring

lemma hasDerivAt_gaussConvZ_v_eq {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) {C : ℝ} (hC : 0 ≤ C) {v₀ : ℝ} (hv₀ : 0 < v₀)
    (x : ℝ) :
    HasDerivAt (fun v ↦ gaussConvZ f C v x) (gaussConvZv f C v₀ x) v₀ ∧
      gaussConvZv f C v₀ x = (1 / 2 : ℝ) * gaussConvZxx f C v₀ x :=
  ⟨hasDerivAt_gaussConvZ_v hf_cont hf_lip hC hv₀ x, rfl⟩

lemma hasDerivAt_gaussConvW_x {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) {c : ℝ} (hc : 0 < c) {v : ℝ} (hv : 0 < v)
    (x : ℝ) :
    HasDerivAt (gaussConvW f c v) (gaussConvWx f c v x) x := by
  have hZ := hasDerivAt_gaussConvZ_x hf_cont hf_lip hc.le hv x
  have hZ_pos := gaussConvZ_pos hf_cont hf_lip c hc.le hv x
  exact ((hZ.log hZ_pos.ne').const_mul c⁻¹).congr_deriv rfl

lemma hasDerivAt_gaussConvWx_x {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) {c : ℝ} (hc : 0 < c) {v : ℝ} (hv : 0 < v)
    (x : ℝ) :
    HasDerivAt (gaussConvWx f c v) (gaussConvWxx f c v x) x := by
  have hZx := hasDerivAt_gaussConvZx_x hf_cont hf_lip hc.le hv x
  have hZ := hasDerivAt_gaussConvZ_x hf_cont hf_lip hc.le hv x
  have hZ_pos := gaussConvZ_pos hf_cont hf_lip c hc.le hv x
  refine ((hZx.div hZ hZ_pos.ne').const_mul c⁻¹).congr_deriv ?_
  rw [gaussConvWxx]
  field_simp [hc.ne', hZ_pos.ne']

lemma hasDerivAt_gaussConvW_v {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) {c : ℝ} (hc : 0 < c) {v : ℝ} (hv : 0 < v)
    (x : ℝ) :
    HasDerivAt (fun u ↦ gaussConvW f c u x) (gaussConvWv f c v x) v := by
  have hZv := hasDerivAt_gaussConvZ_v hf_cont hf_lip hc.le hv x
  have hZ_pos := gaussConvZ_pos hf_cont hf_lip c hc.le hv x
  exact ((hZv.log hZ_pos.ne').const_mul c⁻¹).congr_deriv rfl

/-! ### 4. Two-sided piecewise integration by parts for `Z_x` and uniform `W_{xx}, W_v` bounds -/

private lemma tendsto_exp_mul_gaussianPDF_atTop_atBot {f : ℝ → ℝ}
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) {c : ℝ} (hc : 0 ≤ c) {v : ℝ} (hv : 0 < v) (x : ℝ) :
    Tendsto (fun y : ℝ ↦ Real.exp (c * f y) * gaussianPDFReal x v.toNNReal y) atTop (𝓝 0) ∧
      Tendsto (fun y : ℝ ↦ Real.exp (c * f y) * gaussianPDFReal x v.toNNReal y) atBot (𝓝 0) := by
  let K : ℝ := (√(2 * π * v))⁻¹ * Real.exp (x ^ 2 / (2 * v) + c * |f 0|)
  have hbd (y : ℝ) : 0 ≤ Real.exp (c * f y) * gaussianPDFReal x v.toNNReal y ∧
      Real.exp (c * f y) * gaussianPDFReal x v.toNNReal y ≤
        K * Real.exp (-(y ^ 2 / (4 * v) - c * |y|)) := by
    refine ⟨mul_nonneg (Real.exp_pos _).le (gaussianPDFReal_nonneg _ _ _), ?_⟩
    have hv_coe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal _ hv.le
    rw [gaussianPDFReal_def, hv_coe]
    have hsq : y ^ 2 / 2 - x ^ 2 ≤ (y - x) ^ 2 := by nlinarith [sq_nonneg (y - 2 * x)]
    have hf_le : f y ≤ |f 0| + |y| := by
      have h1 := hf_lip y 0; rw [sub_zero] at h1
      linarith [(abs_le.mp h1).2, le_abs_self (f 0)]
    have h1 : Real.exp (c * f y) ≤ Real.exp (c * |f 0|) * Real.exp (c * |y|) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have h2 : Real.exp (-(y - x) ^ 2 / (2 * v)) ≤
        Real.exp (x ^ 2 / (2 * v)) * Real.exp (-(y ^ 2 / (4 * v))) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have hdiv : -(y - x) ^ 2 / (2 * v) ≤ (x ^ 2 - y ^ 2 / 2) / (2 * v) :=
        div_le_div_of_nonneg_right (by linarith) (by positivity)
      have hring : (x ^ 2 - y ^ 2 / 2) / (2 * v) = x ^ 2 / (2 * v) + -(y ^ 2 / (4 * v)) := by
        field_simp [hv.ne']; ring
      linarith
    calc Real.exp (c * f y) * ((√(2 * π * v))⁻¹ * Real.exp (-(y - x) ^ 2 / (2 * v)))
        ≤ (Real.exp (c * |f 0|) * Real.exp (c * |y|)) *
            ((√(2 * π * v))⁻¹ * (Real.exp (x ^ 2 / (2 * v)) * Real.exp (-(y ^ 2 / (4 * v))))) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_left h2 (by positivity)) (by positivity)
            (by positivity)
      _ = K * Real.exp (-(y ^ 2 / (4 * v) - c * |y|)) := by
          rw [show -(y ^ 2 / (4 * v) - c * |y|) = -(y ^ 2 / (4 * v)) + c * |y| by ring,
            Real.exp_add]; dsimp only [K]; rw [Real.exp_add]; ring
  let B : ℝ := 4 * v * (c + 1)
  have htop_ev : ∀ᶠ y : ℝ in atTop,
      Real.exp (c * f y) * gaussianPDFReal x v.toNNReal y ≤ K * Real.exp (-y) := by
    filter_upwards [eventually_ge_atTop (max 0 B)] with y hy
    have hy0 : 0 ≤ y := le_trans (le_max_left _ _) hy
    have hyB : B ≤ y := le_trans (le_max_right _ _) hy
    have hquad : y ≤ y ^ 2 / (4 * v) - c * |y| := by
      rw [abs_of_nonneg hy0]
      have hdiv : c + 1 ≤ y / (4 * v) :=
        (le_div_iff₀ (by positivity)).mpr (by dsimp [B] at hyB; linarith)
      nlinarith [mul_le_mul_of_nonneg_left hdiv hy0,
        show y ^ 2 / (4 * v) = y * (y / (4 * v)) by ring]
    exact (hbd y).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (by dsimp [K]; positivity))
  have hbot_ev : ∀ᶠ y : ℝ in atBot,
      Real.exp (c * f y) * gaussianPDFReal x v.toNNReal y ≤ K * Real.exp y := by
    filter_upwards [eventually_le_atBot (-max 0 B)] with y hy
    have hy0 : y ≤ 0 := by linarith [le_max_left (0 : ℝ) B]
    have hyB : B ≤ -y := by linarith [le_max_right (0 : ℝ) B]
    have hquad : -y ≤ y ^ 2 / (4 * v) - c * |y| := by
      rw [abs_of_nonpos hy0]
      have hdiv : c + 1 ≤ (-y) / (4 * v) :=
        (le_div_iff₀ (by positivity)).mpr (by dsimp [B] at hyB; linarith)
      nlinarith [mul_le_mul_of_nonneg_left hdiv (neg_nonneg.mpr hy0),
        show y ^ 2 / (4 * v) = (-y) * ((-y) / (4 * v)) by ring]
    exact (hbd y).2.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (by dsimp [K]; positivity))
  have hlim_top : Tendsto (fun y : ℝ ↦ K * Real.exp (-y)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_const_nhds (x := K)).mul (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  have hlim_bot : Tendsto (fun y : ℝ ↦ K * Real.exp y) atBot (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := K)).mul Real.tendsto_exp_atBot
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_top
      (Eventually.of_forall fun y ↦ (hbd y).1) htop_ev,
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_bot
      (Eventually.of_forall fun y ↦ (hbd y).1) hbot_ev⟩

lemma gaussConvZx_eq_integral_deriv {f f' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) (hf'_m : Measurable f') (hf'_bd : ∀ y, |f' y| ≤ 1)
    (hf_deriv : ∀ y ≠ 0, HasDerivAt f (f' y) y) {c : ℝ} (hc : 0 ≤ c) {v : ℝ} (hv : 0 < v)
    (x : ℝ) :
    gaussConvZx f c v x =
      c * ∫ y : ℝ, gaussianPDFReal x v.toNNReal y * Real.exp (c * f y) * f' y := by
  let u : ℝ → ℝ := fun y ↦ Real.exp (c * f y)
  let u' : ℝ → ℝ := fun y ↦ c * Real.exp (c * f y) * f' y
  let p : ℝ → ℝ := gaussianPDFReal x v.toNNReal
  let p' : ℝ → ℝ := fun y ↦ -((y - x) / v) * gaussianPDFReal x v.toNNReal y
  have hv_coe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal _ hv.le
  have hp_der : ∀ y : ℝ, HasDerivAt p (p' y) y := fun y ↦ by
    have hd := TauCeti.Probability.hasDerivAt_gaussianPDFReal x v.toNNReal y
    exact hd.congr_deriv (by dsimp only [p']; rw [hv_coe]; ring)
  have hu_der : ∀ y ≠ 0, HasDerivAt u (u' y) y := fun y hy ↦ by
    have h1 := ((hf_deriv y hy).const_mul c).exp
    convert h1 using 1; dsimp only [u']; ring
  have hup'_int : Integrable (u * p') := by
    have hint := integrable_pdf_poly hf_cont hf_lip hc hv x v⁻¹ (fun y ↦ -((y - x) / v))
      (by fun_prop) fun y ↦ by
        rw [abs_neg, abs_div, abs_of_pos hv, div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left (abs_le_one_add_sq _) (by positivity)
    exact hint.congr (ae_of_all _ fun y ↦ by dsimp only [Pi.mul_apply, u, p']; ring)
  have hu'p_int : Integrable (u' * p) := by
    have hint := integrable_pdf_poly hf_cont hf_lip hc hv x c (fun y ↦ c * f' y)
      (measurable_const.mul hf'_m) fun y ↦ by
        rw [abs_mul, abs_of_nonneg hc]
        calc c * |f' y| ≤ c * 1 := mul_le_mul_of_nonneg_left (hf'_bd y) hc
          _ ≤ c * (1 + (y - x) ^ 2) :=
              mul_le_mul_of_nonneg_left (by linarith [sq_nonneg (y - x)]) hc
    exact hint.congr (ae_of_all _ fun y ↦ by dsimp only [Pi.mul_apply, u', p]; ring)
  have hp_cont0 : ContinuousAt p 0 :=
    (TauCeti.Probability.hasDerivAt_gaussianPDFReal x v.toNNReal 0).continuousAt
  have hlim0 : ContinuousAt (fun y ↦ u y * p y) 0 :=
    (Real.continuous_exp.comp (continuous_const.mul hf_cont)).continuousAt.mul hp_cont0
  obtain ⟨htop, hbot⟩ := tendsto_exp_mul_gaussianPDF_atTop_atBot hf_lip hc hv x
  have hIoi := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul (a := 0)
    (fun y hy ↦ hu_der y (ne_of_gt (mem_Ioi.mp hy))) (fun y _ ↦ hp_der y)
    hup'_int.integrableOn hu'p_int.integrableOn
    (hlim0.tendsto.mono_left nhdsWithin_le_nhds) htop
  have hIic := MeasureTheory.integral_Iic_mul_deriv_eq_deriv_mul (a := 0)
    (fun y hy ↦ hu_der y (ne_of_lt (mem_Iio.mp hy))) (fun y _ ↦ hp_der y)
    hup'_int.integrableOn hu'p_int.integrableOn
    (hlim0.tendsto.mono_left nhdsWithin_le_nhds) hbot
  have hup'_int' : Integrable (fun y : ℝ ↦ u y * p' y) := hup'_int
  have hu'p_int' : Integrable (fun y : ℝ ↦ u' y * p y) := hu'p_int
  have htot_neg : ∫ y : ℝ, u y * p' y = - ∫ y : ℝ, u' y * p y := by
    rw [← intervalIntegral.integral_Iic_add_Ioi hup'_int'.integrableOn hup'_int'.integrableOn,
      ← intervalIntegral.integral_Iic_add_Ioi hu'p_int'.integrableOn hu'p_int'.integrableOn]
    linarith
  have hlhs : ∫ y : ℝ, u y * p' y = -gaussConvZx f c v x := by
    rw [gaussConvZx, ← integral_neg]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [u, p']; ring)
  have hrhs : ∫ y : ℝ, u' y * p y =
      c * ∫ y : ℝ, gaussianPDFReal x v.toNNReal y * Real.exp (c * f y) * f' y := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [u', p]; ring)
  linarith

lemma abs_gaussConvWx_le_one {f f' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) (hf'_m : Measurable f') (hf'_bd : ∀ y, |f' y| ≤ 1)
    (hf_deriv : ∀ y ≠ 0, HasDerivAt f (f' y) y) {c : ℝ} (hc : 0 < c) {v : ℝ} (hv : 0 < v)
    (x : ℝ) :
    |gaussConvWx f c v x| ≤ 1 := by
  have hZ_pos := gaussConvZ_pos hf_cont hf_lip c hc.le hv x
  have hZx := gaussConvZx_eq_integral_deriv hf_cont hf_lip hf'_m hf'_bd hf_deriv hc.le hv x
  rw [gaussConvWx, hZx]
  have hrew : c⁻¹ * ((c * ∫ y : ℝ, gaussianPDFReal x v.toNNReal y * Real.exp (c * f y) * f' y) /
      gaussConvZ f c v x) =
      ∫ y : ℝ, (gaussianPDFReal x v.toNNReal y * Real.exp (c * f y) / gaussConvZ f c v x) *
        f' y := by
    rw [← integral_const_mul, ← integral_div, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    field_simp [hc.ne', hZ_pos.ne']
  rw [hrew]
  have hint_Z := integrable_pdf_poly hf_cont hf_lip hc.le hv x 1 (fun _ ↦ 1) measurable_const
    fun y ↦ by rw [abs_one, one_mul]; linarith [sq_nonneg (y - x)]
  have hint_w : Integrable (fun y : ℝ ↦
      gaussianPDFReal x v.toNNReal y * Real.exp (c * f y) / gaussConvZ f c v x) :=
    (hint_Z.congr (ae_of_all _ fun y ↦ by dsimp only; rw [one_mul])).div_const _
  have hint_wf' : Integrable (fun y : ℝ ↦
      (gaussianPDFReal x v.toNNReal y * Real.exp (c * f y) / gaussConvZ f c v x) * f' y) := by
    refine hint_w.mono' ?_ (ae_of_all _ fun y ↦ ?_)
    · exact (((measurable_gaussianPDFReal _ _).mul
        (Real.continuous_exp.measurable.comp (measurable_const.mul hf_cont.measurable))).div_const
        _).mul hf'_m |>.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg
        (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le) hZ_pos.le)]
      exact mul_le_of_le_one_right (div_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
        (Real.exp_pos _).le) hZ_pos.le) (hf'_bd y)
  have hw_sum : ∫ y : ℝ,
      gaussianPDFReal x v.toNNReal y * Real.exp (c * f y) / gaussConvZ f c v x = 1 := by
    rw [integral_div, ← gaussConvZ, div_self hZ_pos.ne']
  have hle : |∫ y : ℝ, (gaussianPDFReal x v.toNNReal y * Real.exp (c * f y) /
      gaussConvZ f c v x) * f' y| ≤
      ∫ y : ℝ, ‖(gaussianPDFReal x v.toNNReal y * Real.exp (c * f y) /
        gaussConvZ f c v x) * f' y‖ := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun y : ℝ ↦ (gaussianPDFReal x v.toNNReal y * Real.exp (c * f y) /
        gaussConvZ f c v x) * f' y)
  refine hle.trans ?_
  calc ∫ y : ℝ, ‖(gaussianPDFReal x v.toNNReal y * Real.exp (c * f y) /
          gaussConvZ f c v x) * f' y‖
      ≤ ∫ y : ℝ, gaussianPDFReal x v.toNNReal y * Real.exp (c * f y) / gaussConvZ f c v x := by
        refine integral_mono hint_wf'.norm hint_w fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg
          (gaussianPDFReal_nonneg _ _ _) (Real.exp_pos _).le) hZ_pos.le)]
        exact mul_le_of_le_one_right (div_nonneg (mul_nonneg (gaussianPDFReal_nonneg _ _ _)
          (Real.exp_pos _).le) hZ_pos.le) (hf'_bd y)
    _ = 1 := hw_sum

lemma gaussConvWx_eq_integral_gaussianReal {f f' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) (hf'_m : Measurable f') (hf'_bd : ∀ y, |f' y| ≤ 1)
    (hf_deriv : ∀ y ≠ 0, HasDerivAt f (f' y) y) {c : ℝ} (hc : 0 < c) {v : ℝ} (hv : 0 < v)
    (x : ℝ) :
    gaussConvWx f c v x = ∫ z : ℝ, (Real.exp (c * f (x + √v * z)) / gaussConvZ f c v x) *
      f' (x + √v * z) ∂(gaussianReal 0 1) := by
  have hZ_pos := gaussConvZ_pos hf_cont hf_lip c hc.le hv x
  have hZx := gaussConvZx_eq_integral_deriv hf_cont hf_lip hf'_m hf'_bd hf_deriv hc.le hv x
  have hv_ne : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv).ne'
  have hv_coe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal _ hv.le
  have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ x + √v * z) = gaussianReal x v.toNNReal := by
    have hcomp : (fun z : ℝ ↦ x + √v * z) = (fun w : ℝ ↦ x + w) ∘ (fun z : ℝ ↦ √v * z) := rfl
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_const_add]
    congr 1
    · simp
    · ext; simp [Real.sq_sqrt hv.le, hv_coe]
  have hm : AEStronglyMeasurable
      (fun y : ℝ ↦ (Real.exp (c * f y) / gaussConvZ f c v x) * f' y)
      ((gaussianReal 0 1).map (fun z : ℝ ↦ x + √v * z)) := by
    rw [hmap]
    exact (((Real.continuous_exp.measurable.comp
      (measurable_const.mul hf_cont.measurable)).div_const _).mul hf'_m).aestronglyMeasurable
  have hint := (integral_map (μ := gaussianReal 0 1) (φ := fun z : ℝ ↦ x + √v * z)
    (by fun_prop) hm).symm
  rw [hmap, integral_gaussianReal_eq_integral_smul hv_ne] at hint
  rw [gaussConvWx, hZx]
  have hconst : c⁻¹ * ((c * ∫ y : ℝ, gaussianPDFReal x v.toNNReal y * Real.exp (c * f y) * f' y) /
      gaussConvZ f c v x) = ∫ y : ℝ,
      gaussianPDFReal x v.toNNReal y * ((Real.exp (c * f y) / gaussConvZ f c v x) * f' y) := by
    rw [← integral_const_mul, ← integral_div, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    field_simp [hc.ne', hZ_pos.ne']
  exact hconst.trans (by simpa only [smul_eq_mul] using hint.symm)

lemma exists_bound_gaussConvWxx {f f' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) (hf'_m : Measurable f') (hf'_bd : ∀ y, |f' y| ≤ 1)
    (hf_deriv : ∀ y ≠ 0, HasDerivAt f (f' y) y) {c v_lo v_hi : ℝ} (hc : 0 < c)
    (hv_lo : 0 < v_lo) (_hv_hi : v_lo ≤ v_hi) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ∀ v ∈ Icc v_lo v_hi, |gaussConvWxx f c v x| ≤ M := by
  let A_hi : ℝ := √v_hi
  let K_den : ℝ := ∫ w : ℝ, Real.exp (-(c * A_hi) * |w|) ∂(gaussianReal 0 1)
  have hint_lo : Integrable (fun w : ℝ ↦ Real.exp (-(c * A_hi) * |w|)) (gaussianReal 0 1) :=
    integrable_exp_mul_abs_gaussianReal (-(c * A_hi))
  have hK_pos : 0 < K_den := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg (fun w ↦ (Real.exp_pos _).le) hint_lo,
      show Function.support (fun w : ℝ ↦ Real.exp (-(c * A_hi) * |w|)) = Set.univ from by
        ext w; simp [(Real.exp_pos _).ne'], measure_univ]
    exact zero_lt_one
  have hint_bd : Integrable (fun z : ℝ ↦ (z ^ 2 + 1) * Real.exp ((c * A_hi) * |z|))
      (gaussianReal 0 1) := by
    refine ((integrable_exp_mul_abs_gaussianReal (c * A_hi + 1)).const_mul 2).mono'
      (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (mul_pos (by positivity) (Real.exp_pos _))]
    have hpoly : z ^ 2 + 1 ≤ 2 * Real.exp |z| := by
      have h3 := Real.sum_le_exp_of_nonneg (abs_nonneg z) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at h3
      rw [sq_abs] at h3; linarith [abs_nonneg z]
    calc (z ^ 2 + 1) * Real.exp ((c * A_hi) * |z|)
        ≤ (2 * Real.exp |z|) * Real.exp ((c * A_hi) * |z|) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = 2 * Real.exp ((c * A_hi + 1) * |z|) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  let I_bd : ℝ := ∫ z : ℝ, (z ^ 2 + 1) * Real.exp ((c * A_hi) * |z|) ∂(gaussianReal 0 1)
  let M : ℝ := c⁻¹ * (K_den⁻¹ * v_lo⁻¹ * I_bd) + c
  refine ⟨M, by positivity, fun x v hv ↦ ?_⟩
  have hv_pos : 0 < v := lt_of_lt_of_le hv_lo hv.1
  have hv_ne : v.toNNReal ≠ 0 := (Real.toNNReal_pos.mpr hv_pos).ne'
  have hv_coe : (v.toNNReal : ℝ) = v := Real.coe_toNNReal _ hv_pos.le
  have hWx_bd := abs_gaussConvWx_le_one hf_cont hf_lip hf'_m hf'_bd hf_deriv hc hv_pos x
  have hZxx_ratio : gaussConvZxx f c v x / gaussConvZ f c v x =
      ∫ z : ℝ, ((z ^ 2 - 1) / v) * (Real.exp (c * (f (x + √v * z) - f x)) /
        ∫ w : ℝ, Real.exp (c * (f (x + √v * w) - f x))
          ∂(gaussianReal 0 1)) ∂(gaussianReal 0 1) := by
    have hmap : (gaussianReal 0 1).map (fun z : ℝ ↦ x + √v * z) = gaussianReal x v.toNNReal := by
      have hcomp : (fun z : ℝ ↦ x + √v * z) = (fun w : ℝ ↦ x + w) ∘ (fun z : ℝ ↦ √v * z) := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
        gaussianReal_map_const_add]
      congr 1
      · simp
      · ext; simp [Real.sq_sqrt hv_pos.le, hv_coe]
    have hden_eq : gaussConvZ f c v x = Real.exp (c * f x) *
        ∫ w : ℝ, Real.exp (c * (f (x + √v * w) - f x)) ∂(gaussianReal 0 1) := by
      rw [gaussConvZ_eq_integral_gaussianReal hf_cont c hv_pos x, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; ring
    have hnum_eq : gaussConvZxx f c v x = Real.exp (c * f x) *
        ∫ z : ℝ, ((z ^ 2 - 1) / v) * Real.exp (c * (f (x + √v * z) - f x)) ∂(gaussianReal 0 1) := by
      have hm : AEStronglyMeasurable
          (fun y : ℝ ↦ ((y - x) ^ 2 / v ^ 2 - 1 / v) * Real.exp (c * f y))
          ((gaussianReal 0 1).map (fun z : ℝ ↦ x + √v * z)) := by
        rw [hmap]
        exact ((by fun_prop : Measurable fun y ↦ (y - x) ^ 2 / v ^ 2 - 1 / v).mul
          (Real.continuous_exp.measurable.comp
            (measurable_const.mul hf_cont.measurable))).aestronglyMeasurable
      have hint_map := integral_map (μ := gaussianReal 0 1) (φ := fun z ↦ x + √v * z)
        (by fun_prop) hm
      rw [hmap, integral_gaussianReal_eq_integral_smul hv_ne] at hint_map
      have hnum1 : gaussConvZxx f c v x =
          ∫ z : ℝ, ((z ^ 2 - 1) / v) * Real.exp (c * f (x + √v * z)) ∂(gaussianReal 0 1) := by
        rw [gaussConvZxx]
        calc ∫ y : ℝ, ((y - x) ^ 2 / v ^ 2 - 1 / v) * gaussianPDFReal x v.toNNReal y *
                Real.exp (c * f y)
            = ∫ y : ℝ, gaussianPDFReal x v.toNNReal y •
                (((y - x) ^ 2 / v ^ 2 - 1 / v) * Real.exp (c * f y)) :=
              integral_congr_ae (ae_of_all _ fun y ↦ by simp only [smul_eq_mul]; ring)
          _ = ∫ z : ℝ, ((x + √v * z - x) ^ 2 / v ^ 2 - 1 / v) *
                Real.exp (c * f (x + √v * z)) ∂(gaussianReal 0 1) := hint_map
          _ = ∫ z : ℝ, ((z ^ 2 - 1) / v) * Real.exp (c * f (x + √v * z)) ∂(gaussianReal 0 1) := by
              refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
              have hsq : ((x + √v * z - x) ^ 2 / v ^ 2 - 1 / v) = (z ^ 2 - 1) / v := by
                rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt hv_pos.le]
                field_simp [hv_pos.ne']
              dsimp only; rw [hsq]
      rw [hnum1, ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun z ↦ by
        dsimp only; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
    rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (Real.exp_ne_zero _), ← integral_div]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by ring)
  have hdiff (w : ℝ) : |f (x + √v * w) - f x| ≤ A_hi * |w| := by
    have h1 := hf_lip (x + √v * w) x
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hv.2) (abs_nonneg _))
  have hden_ge : K_den ≤ ∫ w : ℝ, Real.exp (c * (f (x + √v * w) - f x)) ∂(gaussianReal 0 1) := by
    have hint_hi : Integrable (fun w : ℝ ↦ Real.exp (c * (f (x + √v * w) - f x)))
        (gaussianReal 0 1) := by
      refine (integrable_exp_mul_abs_gaussianReal (c * A_hi)).mono'
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          ((hf_cont.measurable.comp (by fun_prop)).sub measurable_const))).aestronglyMeasurable
        (ae_of_all _ fun w ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (hdiff w)).2, hc.le])
    refine integral_mono hint_lo hint_hi fun w ↦ Real.exp_le_exp.mpr ?_
    nlinarith [(abs_le.mp (hdiff w)).1, hc.le]
  have hr_bd : |gaussConvZxx f c v x / gaussConvZ f c v x| ≤ K_den⁻¹ * v_lo⁻¹ * I_bd := by
    rw [hZxx_ratio]
    have hpt (z : ℝ) : ‖((z ^ 2 - 1) / v) *
        (Real.exp (c * (f (x + √v * z) - f x)) /
          ∫ w : ℝ, Real.exp (c * (f (x + √v * w) - f x)) ∂(gaussianReal 0 1))‖ ≤
        (K_den⁻¹ * v_lo⁻¹) * ((z ^ 2 + 1) * Real.exp ((c * A_hi) * |z|)) := by
      have hden_pos : 0 < ∫ w : ℝ, Real.exp (c * (f (x + √v * w) - f x)) ∂(gaussianReal 0 1) :=
        lt_of_lt_of_le hK_pos hden_ge
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_div, abs_of_pos hv_pos,
        abs_of_pos (Real.exp_pos _), abs_of_pos hden_pos]
      have hnum_le : Real.exp (c * (f (x + √v * z) - f x)) ≤ Real.exp ((c * A_hi) * |z|) :=
        Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (hdiff z)).2, hc.le])
      have hsub_le : |z ^ 2 - 1| / v ≤ v_lo⁻¹ * (z ^ 2 + 1) := by
        have htri : |z ^ 2 - 1| ≤ z ^ 2 + 1 := by
          have := abs_sub (z ^ 2) 1
          rwa [abs_of_nonneg (sq_nonneg z), abs_one] at this
        rw [div_eq_inv_mul]
        exact mul_le_mul (inv_anti₀ hv_lo hv.1) htri (abs_nonneg _) (by positivity)
      have hratio_le : Real.exp (c * (f (x + √v * z) - f x)) /
            ∫ w : ℝ, Real.exp (c * (f (x + √v * w) - f x)) ∂(gaussianReal 0 1) ≤
          K_den⁻¹ * Real.exp ((c * A_hi) * |z|) := by
        rw [div_eq_mul_inv, mul_comm]
        exact mul_le_mul (inv_anti₀ hK_pos hden_ge) hnum_le (Real.exp_pos _).le (by positivity)
      calc (|z ^ 2 - 1| / v) * (Real.exp (c * (f (x + √v * z) - f x)) /
              ∫ w : ℝ, Real.exp (c * (f (x + √v * w) - f x)) ∂(gaussianReal 0 1))
          ≤ (v_lo⁻¹ * (z ^ 2 + 1)) * (K_den⁻¹ * Real.exp ((c * A_hi) * |z|)) :=
            mul_le_mul hsub_le hratio_le
              (div_nonneg (Real.exp_pos _).le hden_pos.le) (by positivity)
        _ = (K_den⁻¹ * v_lo⁻¹) * ((z ^ 2 + 1) * Real.exp ((c * A_hi) * |z|)) := by ring
    have hint_norm : Integrable (fun z : ℝ ↦ ‖((z ^ 2 - 1) / v) *
        (Real.exp (c * (f (x + √v * z) - f x)) /
          ∫ w : ℝ, Real.exp (c * (f (x + √v * w) - f x)) ∂(gaussianReal 0 1))‖)
        (gaussianReal 0 1) := by
      refine ((hint_bd.const_mul (K_den⁻¹ * v_lo⁻¹)).mono'
        (by fun_prop) (ae_of_all _ fun z ↦ ?_)).norm
      simpa only [Real.norm_eq_abs] using hpt z
    have hnorm_int := norm_integral_le_integral_norm
      (μ := gaussianReal 0 1) (fun z : ℝ ↦ ((z ^ 2 - 1) / v) *
        (Real.exp (c * (f (x + √v * z) - f x)) /
          ∫ w : ℝ, Real.exp (c * (f (x + √v * w) - f x)) ∂(gaussianReal 0 1)))
    rw [Real.norm_eq_abs] at hnorm_int
    refine hnorm_int.trans ?_
    calc ∫ z : ℝ, ‖((z ^ 2 - 1) / v) * (Real.exp (c * (f (x + √v * z) - f x)) /
            ∫ w : ℝ, Real.exp (c * (f (x + √v * w) - f x)) ∂(gaussianReal 0 1))‖ ∂(gaussianReal 0 1)
        ≤ ∫ z : ℝ, (K_den⁻¹ * v_lo⁻¹) * ((z ^ 2 + 1) * Real.exp ((c * A_hi) * |z|))
            ∂(gaussianReal 0 1) :=
          integral_mono hint_norm (hint_bd.const_mul _) hpt
      _ = K_den⁻¹ * v_lo⁻¹ * I_bd := integral_const_mul _ _
  have hwx_sq : (gaussConvZx f c v x / gaussConvZ f c v x) ^ 2 ≤ c ^ 2 := by
    have h1 : |gaussConvZx f c v x / gaussConvZ f c v x| ≤ c := by
      have h2 : c * |gaussConvWx f c v x| ≤ c * 1 := mul_le_mul_of_nonneg_left hWx_bd hc.le
      rw [gaussConvWx, abs_mul, abs_of_pos (inv_pos.mpr hc), ← mul_assoc,
        mul_inv_cancel₀ hc.ne', one_mul] at h2
      linarith
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [gaussConvWxx, abs_mul, abs_of_pos (inv_pos.mpr hc)]
  have htri : |gaussConvZxx f c v x / gaussConvZ f c v x -
      (gaussConvZx f c v x / gaussConvZ f c v x) ^ 2| ≤ K_den⁻¹ * v_lo⁻¹ * I_bd + c ^ 2 :=
    (abs_sub _ _).trans (by
      rw [abs_of_nonneg (sq_nonneg (gaussConvZx f c v x / gaussConvZ f c v x))]
      exact add_le_add hr_bd hwx_sq)
  calc c⁻¹ * |gaussConvZxx f c v x / gaussConvZ f c v x -
          (gaussConvZx f c v x / gaussConvZ f c v x) ^ 2|
      ≤ c⁻¹ * (K_den⁻¹ * v_lo⁻¹ * I_bd + c ^ 2) := mul_le_mul_of_nonneg_left htri (by positivity)
    _ = M := by dsimp only [M]; field_simp [hc.ne']

lemma exists_bound_gaussConvWv {f f' : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) (hf'_m : Measurable f') (hf'_bd : ∀ y, |f' y| ≤ 1)
    (hf_deriv : ∀ y ≠ 0, HasDerivAt f (f' y) y) {c v_lo v_hi : ℝ} (hc : 0 < c)
    (hv_lo : 0 < v_lo) (hv_hi : v_lo ≤ v_hi) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ∀ v ∈ Icc v_lo v_hi, |gaussConvWv f c v x| ≤ M := by
  obtain ⟨Mxx, hMxx, hbd_xx⟩ := exists_bound_gaussConvWxx hf_cont hf_lip hf'_m hf'_bd hf_deriv
    hc hv_lo hv_hi
  refine ⟨(1 / 2 : ℝ) * Mxx + c / 2, by positivity, fun x v hv ↦ ?_⟩
  have hv_pos : 0 < v := lt_of_lt_of_le hv_lo hv.1
  have hwx := abs_gaussConvWx_le_one hf_cont hf_lip hf'_m hf'_bd hf_deriv hc hv_pos x
  have hwx2 : (gaussConvWx f c v x) ^ 2 ≤ 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg (gaussConvWx f c v x)]
  rw [gaussConvWv_eq f c v x hc.ne']
  calc |(1 / 2 : ℝ) * gaussConvWxx f c v x + (c / 2) * (gaussConvWx f c v x) ^ 2|
      ≤ |(1 / 2 : ℝ) * gaussConvWxx f c v x| + |(c / 2) * (gaussConvWx f c v x) ^ 2| :=
        abs_add_le _ _
    _ = (1 / 2 : ℝ) * |gaussConvWxx f c v x| + (c / 2) * (gaussConvWx f c v x) ^ 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_mul,
          abs_of_pos (by positivity : 0 < c / 2),
          abs_of_nonneg (sq_nonneg (gaussConvWx f c v x))]
    _ ≤ (1 / 2 : ℝ) * Mxx + (c / 2) * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left (hbd_xx x v hv) (by norm_num))
          (mul_le_mul_of_nonneg_left hwx2 (by positivity))
    _ = (1 / 2 : ℝ) * Mxx + c / 2 := by ring

lemma hasDerivAt_gaussConvW_comp {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_lip : ∀ x y, |f x - f y| ≤ |x - y|) {c : ℝ} (hc : 0 < c)
    {v w : ℝ → ℝ} {v' w' t₀ : ℝ} (hv : HasDerivAt v v' t₀) (hw : HasDerivAt w w' t₀)
    (hv_loc : ∀ᶠ t in 𝓝 t₀, 0 < v t) :
    HasDerivAt (fun t ↦ gaussConvW f c (v t) (w t))
      (gaussConvWv f c (v t₀) (w t₀) * v' + gaussConvWx f c (v t₀) (w t₀) * w') t₀ := by
  have hv₀ : 0 < v t₀ := hv_loc.self_of_nhds
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Tendsto (fun t ↦ slope (fun u ↦ gaussConvW f c (v t₀) (w u)) t₀ t) (𝓝[≠] t₀)
      (𝓝 (gaussConvWx f c (v t₀) (w t₀) * w')) := by
    rw [← hasDerivAt_iff_tendsto_slope]
    exact (hasDerivAt_gaussConvW_x hf_cont hf_lip hc hv₀ (w t₀)).comp t₀ hw
  have hWv_cont : ContinuousAt (fun p : ℝ × ℝ ↦ gaussConvWv f c p.1 p.2) (v t₀, w t₀) :=
    (continuousOn_gaussConvWv hf_cont hf_lip hc).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hv₀, trivial⟩)
  have hslope_v : Tendsto (slope v t₀) (𝓝[≠] t₀) (𝓝 v') :=
    hasDerivAt_iff_tendsto_slope.mp hv
  have hmean : ∀ᶠ t in 𝓝[≠] t₀, ∃ ξ ∈ uIcc (v t₀) (v t),
      gaussConvW f c (v t) (w t) - gaussConvW f c (v t₀) (w t) =
        gaussConvWv f c ξ (w t) * (v t - v t₀) := by
    filter_upwards [hv_loc.filter_mono nhdsWithin_le_nhds] with t hvt
    rcases lt_trichotomy (v t₀) (v t) with hlt | heq | hgt
    · have hcont : ContinuousOn (fun u ↦ gaussConvW f c u (w t)) (Icc (v t₀) (v t)) := fun u hu ↦
        (hasDerivAt_gaussConvW_v hf_cont hf_lip hc
          (lt_of_lt_of_le hv₀ hu.1) (w t)).continuousAt.continuousWithinAt
      have hdiff : ∀ u ∈ Ioo (v t₀) (v t),
          HasDerivAt (fun s ↦ gaussConvW f c s (w t)) (gaussConvWv f c u (w t)) u := fun u hu ↦
        hasDerivAt_gaussConvW_v hf_cont hf_lip hc (lt_trans hv₀ hu.1) (w t)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hlt hcont hdiff
      refine ⟨ξ, (Set.uIcc_of_le hlt.le).symm ▸ Ioo_subset_Icc_self hξ, ?_⟩
      exact (div_eq_iff (sub_ne_zero.mpr hlt.ne')).mp hslope.symm
    · exact ⟨v t₀, Set.left_mem_uIcc, by rw [heq, sub_self, sub_self, mul_zero]⟩
    · have hcont : ContinuousOn (fun u ↦ gaussConvW f c u (w t)) (Icc (v t) (v t₀)) := fun u hu ↦
        (hasDerivAt_gaussConvW_v hf_cont hf_lip hc
          (lt_of_lt_of_le hvt hu.1) (w t)).continuousAt.continuousWithinAt
      have hdiff : ∀ u ∈ Ioo (v t) (v t₀),
          HasDerivAt (fun s ↦ gaussConvW f c s (w t)) (gaussConvWv f c u (w t)) u := fun u hu ↦
        hasDerivAt_gaussConvW_v hf_cont hf_lip hc (lt_trans hvt hu.1) (w t)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope _ _ hgt hcont hdiff
      refine ⟨ξ, (Set.uIcc_of_ge hgt.le).symm ▸ Ioo_subset_Icc_self hξ, ?_⟩
      have hmul : gaussConvW f c (v t₀) (w t) - gaussConvW f c (v t) (w t) =
          gaussConvWv f c ξ (w t) * (v t₀ - v t) :=
        (div_eq_iff (sub_ne_zero.mpr hgt.ne')).mp hslope.symm
      linarith
  have h2_lim : Tendsto (fun t ↦ (t - t₀)⁻¹ *
      (gaussConvW f c (v t) (w t) - gaussConvW f c (v t₀) (w t))) (𝓝[≠] t₀)
      (𝓝 (gaussConvWv f c (v t₀) (w t₀) * v')) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hW_ball⟩ := Metric.continuousAt_iff.mp hWv_cont (ε / (2 * (|v'| + 1))) (by
      positivity)
    have hV_near : ∀ᶠ t in 𝓝[≠] t₀,
        dist (v t) (v t₀) < δ₁ / 2 ∧ dist (w t) (w t₀) < δ₁ / 2 ∧
        |slope v t₀ t| ≤ |v'| + 1 ∧
        |gaussConvWv f c (v t₀) (w t₀) * slope v t₀ t -
          gaussConvWv f c (v t₀) (w t₀) * v'| < ε / 2 := by
      refine (((hv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (Metric.ball_mem_nhds _ (half_pos hδ₁))).and
        (((hw.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
          (Metric.ball_mem_nhds _ (half_pos hδ₁))).and
        ((hslope_v.eventually (Metric.ball_mem_nhds v' one_pos)).and
        (((tendsto_const_nhds (x := gaussConvWv f c (v t₀) (w t₀))).mul hslope_v).eventually
          (Metric.ball_mem_nhds _ (half_pos hε)))))).mono ?_
      rintro t ⟨hv_b, hw_b, hs_b, hprod_b⟩
      refine ⟨hv_b, hw_b, ?_, hprod_b⟩
      rw [Real.dist_eq] at hs_b
      linarith [abs_sub_abs_le_abs_sub (slope v t₀ t) v']
    filter_upwards [hmean, hV_near] with t ⟨ξ, hξ, hmv⟩ ⟨hv_b, hw_b, hs_bd, hprod_b⟩
    rw [Real.dist_eq]
    have hdist_ξ : dist (ξ, w t) (v t₀, w t₀) < δ₁ := by
      have hξ_d : dist ξ (v t₀) ≤ dist (v t) (v t₀) := by
        rw [Real.dist_eq, Real.dist_eq]
        rcases le_total (v t₀) (v t) with hle | hge
        · rw [Set.uIcc_of_le hle] at hξ
          rw [abs_of_nonneg (sub_nonneg.mpr hξ.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hξ.2]
        · rw [Set.uIcc_of_ge hge] at hξ
          rw [abs_sub_comm ξ (v t₀), abs_of_nonneg (sub_nonneg.mpr hξ.2),
            abs_sub_comm (v t) (v t₀), abs_of_nonneg (sub_nonneg.mpr hge)]
          linarith [hξ.1]
      exact max_lt (lt_of_le_of_lt hξ_d (by linarith)) (by linarith)
    have hW_diff := hW_ball hdist_ξ
    rw [Real.dist_eq] at hW_diff
    have hrew : (t - t₀)⁻¹ * (gaussConvW f c (v t) (w t) - gaussConvW f c (v t₀) (w t)) =
        gaussConvWv f c ξ (w t) * slope v t₀ t := by
      rw [hmv, slope_def_field]; ring
    rw [hrew]
    have htri := abs_sub_le (gaussConvWv f c ξ (w t) * slope v t₀ t)
      (gaussConvWv f c (v t₀) (w t₀) * slope v t₀ t) (gaussConvWv f c (v t₀) (w t₀) * v')
    have ht1 : |gaussConvWv f c ξ (w t) * slope v t₀ t -
        gaussConvWv f c (v t₀) (w t₀) * slope v t₀ t| < ε / 2 := by
      rw [← sub_mul, abs_mul]
      calc |gaussConvWv f c ξ (w t) - gaussConvWv f c (v t₀) (w t₀)| * |slope v t₀ t|
          ≤ |gaussConvWv f c ξ (w t) - gaussConvWv f c (v t₀) (w t₀)| * (|v'| + 1) :=
            mul_le_mul_of_nonneg_left hs_bd (abs_nonneg _)
        _ < (ε / (2 * (|v'| + 1))) * (|v'| + 1) :=
            mul_lt_mul_of_pos_right hW_diff (by positivity)
        _ = ε / 2 := by field_simp [show |v'| + 1 ≠ 0 by positivity]
    linarith
  have hsum := h2_lim.add h1
  refine hsum.congr' (Eventually.of_forall fun t ↦ ?_)
  simp only [slope_def_field]; ring

end Papers.arxiv_2312_00071
