module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander D. Kolesnik, "Series
   representations for the characteristic function of the multidimensional Markov random
   flight", arXiv:2311.08102 (v1), https://arxiv.org/abs/2311.08102, DOI:
   https://doi.org/10.1007/s10955-024-03290-z. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_08102/README.md.
-/

public import PaperLib.Analysis.Fourier.SphereFourier.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import TauCeti.Analysis.Complex.LaplaceTransform
import TauCeti.Probability.Distributions.Beta.Reflection
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Spherical Fourier Laplace Kernels, Volterra Resolvent, and Pfaff's Transformation

This module develops the damped spherical Fourier kernel, its complex right-half-plane Laplace
transform and Gauss hypergeometric evaluation, the Volterra renewal Laplace resolvent identity, and
Pfaff's hypergeometric transformation for A. D. Kolesnik, *Series representations for the
characteristic function of the multidimensional Markov random flight* (`arXiv:2311.08102v1`).

## Main declarations

* **Damped spherical Fourier kernel**:
  * `Papers.arxiv_2311_08102.dampedSphereFourierKernel`,
    `Papers.arxiv_2311_08102.dampedSphereFourierKernel_eq_integral_cos`,
    `Papers.arxiv_2311_08102.integrableOn_cexp_neg_mul_dampedSphereFourierKernel`,
    `Papers.arxiv_2311_08102.differentiableOn_integral_cexp_neg_mul_dampedSphereFourierKernel`,
    `Papers.arxiv_2311_08102.norm_mul_integral_cexp_neg_mul_dampedSphereFourierKernel_lt_one`,
    `Papers.arxiv_2311_08102.one_sub_mul_integral_cexp_neg_mul_dampedSphereFourierKernel_ne_zero`,
    `Papers.arxiv_2311_08102.integral_exp_neg_mul_dampedSphereFourierKernel`.
* **Volterra renewal Laplace bridge**:
  * `Papers.arxiv_2311_08102.differentiableOn_integral_cexp_neg_mul_of_bound`,
    `Papers.arxiv_2311_08102.integral_cexp_neg_mul_eq_of_volterra`,
    `Papers.arxiv_2311_08102.sqrt_sub_mul_ordinaryHypergeometric_pos`,
    `Papers.arxiv_2311_08102.integral_exp_neg_mul_eq_ordinaryHypergeometric_div_of_volterra`.
* **Pfaff's hypergeometric transformation**:
  * `Papers.arxiv_2311_08102.inv_sqrt_sq_add_sq_mul_ordinaryHypergeometric_eq`.

## Source correspondence

Correspondence with `main.tex` (`arXiv:2311.08102v1`):

* Section 2 (`\label{eq01}`, `\label{eq001}`): `dampedSphereFourierKernel`,
  `differentiableOn_integral_cexp_neg_mul_of_bound`, `integral_cexp_neg_mul_eq_of_volterra`,
  `sqrt_sub_mul_ordinaryHypergeometric_pos`,
  `integral_exp_neg_mul_eq_ordinaryHypergeometric_div_of_volterra`.
* Section 4 (`\label{eq22}`, Gradshteyn–Ryzhik `9.131(1)`):
  `inv_sqrt_sq_add_sq_mul_ordinaryHypergeometric_eq`.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_08102

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Real InnerProductSpace Polynomial

/-! ### 1. Damped spherical Fourier kernel and right-half-plane Laplace transform -/

section DampedSphereFourierKernel

/-- Damped spherical Fourier kernel
`exp (-lam * t) * (sphereMeasureFourier m ((c * t / (2 * π)) • α)).re`. -/
def dampedSphereFourierKernel (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) (t : ℝ) : ℝ :=
  Real.exp (-lam * t) * (MeasureTheory.sphereMeasureFourier m ((c * t / (2 * Real.pi)) • α)).re

/-- Definitional equation for `dampedSphereFourierKernel`. -/
theorem dampedSphereFourierKernel_def (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    dampedSphereFourierKernel m c lam α t = Real.exp (-lam * t) *
      (MeasureTheory.sphereMeasureFourier m ((c * t / (2 * Real.pi)) • α)).re := by
  rw [dampedSphereFourierKernel]

/-- Complex coercion of `dampedSphereFourierKernel` in terms of `sphereMeasureFourier`. -/
theorem ofReal_dampedSphereFourierKernel (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m))
    (t : ℝ) : (dampedSphereFourierKernel m c lam α t : ℂ) = (Real.exp (-lam * t) : ℂ) *
      MeasureTheory.sphereMeasureFourier m ((c * t / (2 * Real.pi)) • α) := by
  rw [dampedSphereFourierKernel_def, Complex.ofReal_mul,
    MeasureTheory.ofReal_re_sphereMeasureFourier]

/-- Cosine integral representation of `dampedSphereFourierKernel` over the unit sphere. -/
theorem dampedSphereFourierKernel_eq_integral_cos (m : ℕ) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    dampedSphereFourierKernel m c lam α t = Real.exp (-lam * t) *
      ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1,
        Real.cos (c * t * ⟪α, (y : EuclideanSpace ℝ (Fin m))⟫_ℝ)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m)) := by
  have hcos := congrArg Complex.re
    (MeasureTheory.sphereMeasureFourier_eq_integral_cos m ((c * t / (2 * Real.pi)) • α))
  rw [Complex.ofReal_re] at hcos; rw [dampedSphereFourierKernel_def, hcos]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  dsimp only; congr 1; rw [inner_smul_left, RCLike.conj_to_real]; field_simp [Real.pi_ne_zero]

@[simp, grind =]
theorem dampedSphereFourierKernel_zero_dim (c lam : ℝ) (α : EuclideanSpace ℝ (Fin 0)) (t : ℝ) :
    dampedSphereFourierKernel 0 c lam α t = 0 := by simp [dampedSphereFourierKernel_def]

/-- At `t = 0`, `dampedSphereFourierKernel m c lam α 0 = 1` for `0 < m`. -/
theorem dampedSphereFourierKernel_zero_time {m : ℕ} (hm : 0 < m) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) : dampedSphereFourierKernel m c lam α 0 = 1 := by
  simp [dampedSphereFourierKernel_def, MeasureTheory.sphereMeasureFourier_zero hm]

@[simp, grind =]
theorem dampedSphereFourierKernel_succ_zero_time (m : ℕ) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin (m + 1))) : dampedSphereFourierKernel (m + 1) c lam α 0 = 1 :=
  dampedSphereFourierKernel_zero_time (Nat.succ_pos m) c lam α

/-- At `α = 0`, `dampedSphereFourierKernel m c lam 0 t = exp (-lam * t)` for `0 < m`. -/
theorem dampedSphereFourierKernel_zero_freq {m : ℕ} (hm : 0 < m) (c lam t : ℝ) :
    dampedSphereFourierKernel m c lam 0 t = Real.exp (-lam * t) := by
  simp [dampedSphereFourierKernel_def, MeasureTheory.sphereMeasureFourier_zero hm]

@[simp, grind =]
theorem dampedSphereFourierKernel_succ_zero_freq (m : ℕ) (c lam t : ℝ) :
    dampedSphereFourierKernel (m + 1) c lam 0 t = Real.exp (-lam * t) :=
  dampedSphereFourierKernel_zero_freq (Nat.succ_pos m) c lam t

@[simp, grind =]
theorem dampedSphereFourierKernel_neg (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    dampedSphereFourierKernel m c lam (-α) t = dampedSphereFourierKernel m c lam α t := by
  simp [dampedSphereFourierKernel_def, smul_neg]

@[simp, grind =]
theorem dampedSphereFourierKernel_comp_linearIsometryEquiv {m : ℕ} (c lam : ℝ)
    (U : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m))
    (α : EuclideanSpace ℝ (Fin m)) (t : ℝ) :
    dampedSphereFourierKernel m c lam (U α) t = dampedSphereFourierKernel m c lam α t := by
  rw [dampedSphereFourierKernel_def, ← map_smul U,
    MeasureTheory.sphereMeasureFourier_comp_linearIsometryEquiv, ← dampedSphereFourierKernel_def]

/-- Radial invariance of `dampedSphereFourierKernel` with respect to `‖α‖`. -/
theorem dampedSphereFourierKernel_eq_of_norm_eq {m : ℕ} (c lam : ℝ)
    {α β : EuclideanSpace ℝ (Fin m)} (h : ‖α‖ = ‖β‖) (t : ℝ) :
    dampedSphereFourierKernel m c lam α t = dampedSphereFourierKernel m c lam β t := by
  have hsmul : ‖(c * t / (2 * Real.pi)) • α‖ = ‖(c * t / (2 * Real.pi)) • β‖ := by
    simp [norm_smul, h]
  rw [dampedSphereFourierKernel_def, dampedSphereFourierKernel_def,
    MeasureTheory.sphereMeasureFourier_eq_of_norm_eq hsmul]

/-- Continuity of `dampedSphereFourierKernel m c lam α` on `ℝ`. -/
@[fun_prop]
theorem continuous_dampedSphereFourierKernel (m : ℕ) (c lam : ℝ)
    (α : EuclideanSpace ℝ (Fin m)) : Continuous (dampedSphereFourierKernel m c lam α) := by
  rw [funext (dampedSphereFourierKernel_def m c lam α)]; fun_prop

/-- Exponential amplitude bound `|dampedSphereFourierKernel m c lam α t| ≤ exp (-lam * t)`. -/
theorem abs_dampedSphereFourierKernel_le_exp (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m))
    (t : ℝ) : |dampedSphereFourierKernel m c lam α t| ≤ Real.exp (-lam * t) := by
  rw [dampedSphereFourierKernel_def, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le
    ((Complex.abs_re_le_norm _).trans (MeasureTheory.norm_sphereMeasureFourier_le_one _ _))

/-- Contraction bound `|dampedSphereFourierKernel m c lam α t| ≤ 1` for `0 ≤ lam` and `0 ≤ t`. -/
theorem abs_dampedSphereFourierKernel_le_one (m : ℕ) (c : ℝ) {lam t : ℝ} (hlam : 0 ≤ lam)
    (ht : 0 ≤ t) (α : EuclideanSpace ℝ (Fin m)) : |dampedSphereFourierKernel m c lam α t| ≤ 1 :=
  (abs_dampedSphereFourierKernel_le_exp m c lam α t).trans
    (Real.exp_le_one_iff.mpr (by nlinarith))

private lemma norm_cexp_mul_kernel_le (m : ℕ) (c lam : ℝ) (α : EuclideanSpace ℝ (Fin m))
    (s : ℂ) (t : ℝ) : ‖Complex.exp (-s * t) * (dampedSphereFourierKernel m c lam α t : ℂ)‖ ≤
      Real.exp (-(s.re + lam) * t) := by
  rw [norm_mul, Complex.norm_exp, Complex.re_mul_ofReal, Complex.neg_re, Complex.norm_real,
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (abs_dampedSphereFourierKernel_le_exp m c lam α t)
    (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; ring_nf)

/-- Integrability of the complex Laplace integrand of `dampedSphereFourierKernel` on `(0, ∞)` for
`0 < lam` and `0 < s.re`. -/
theorem integrableOn_cexp_neg_mul_dampedSphereFourierKernel (m : ℕ) (c : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (α : EuclideanSpace ℝ (Fin m)) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn
      (fun t : ℝ ↦ Complex.exp (-s * t) * (dampedSphereFourierKernel m c lam α t : ℂ)) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (by linarith : -(s.re + lam) < 0) 0).mono'
    ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-s * t) * (dampedSphereFourierKernel m c lam α t : ℂ)).aestronglyMeasurable)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ norm_cexp_mul_kernel_le m c lam α s t)

/-- Right-half-plane holomorphy of the Laplace transform of `dampedSphereFourierKernel` for
`0 < lam`. -/
theorem differentiableOn_integral_cexp_neg_mul_dampedSphereFourierKernel (m : ℕ) (c : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (α : EuclideanSpace ℝ (Fin m)) :
    DifferentiableOn ℂ (fun s : ℂ ↦
      ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (dampedSphereFourierKernel m c lam α t : ℂ))
      {s : ℂ | 0 < s.re} := by
  have hbound : ∀ t ∈ Ici (0 : ℝ), ‖(dampedSphereFourierKernel m c lam α t : ℂ)‖ ≤ 1 :=
    fun t ht ↦ by
      rw [Complex.norm_real, Real.norm_eq_abs]
      exact abs_dampedSphereFourierKernel_le_one m c hlam.le ht α
  refine (TauCeti.differentiableOn_integral_mul_cexp_neg_mul hbound).congr fun s _ ↦ ?_
  rw [integral_Ici_eq_integral_Ioi]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ mul_comm _ _

/-- Norm bound `‖G(s)‖ ≤ (s.re + lam)⁻¹` on the Laplace transform of `dampedSphereFourierKernel`
for `0 < lam` and `0 < s.re`. -/
theorem norm_integral_cexp_neg_mul_dampedSphereFourierKernel_le (m : ℕ) (c : ℝ) {lam : ℝ}
    (hlam : 0 < lam) (α : EuclideanSpace ℝ (Fin m)) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (dampedSphereFourierKernel m c lam α t : ℂ)‖ ≤
      (s.re + lam)⁻¹ := by
  have hsl_neg : -(s.re + lam) < 0 := neg_lt_zero.mpr (add_pos hs hlam)
  refine (norm_integral_le_of_norm_le (integrableOn_exp_mul_Ioi hsl_neg 0)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦
      norm_cexp_mul_kernel_le m c lam α s t)).trans_eq ?_
  rw [integral_exp_mul_Ioi hsl_neg 0]; simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

/-- Strict right-half-plane contraction `‖(lam : ℂ) * G(s)‖ < 1` for `0 < lam` and `0 < s.re`. -/
theorem norm_mul_integral_cexp_neg_mul_dampedSphereFourierKernel_lt_one (m : ℕ) (c : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (α : EuclideanSpace ℝ (Fin m)) {s : ℂ} (hs : 0 < s.re) :
    ‖(lam : ℂ) *
      ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (dampedSphereFourierKernel m c lam α t : ℂ)‖ <
      1 := by
  have hsl : 0 < s.re + lam := add_pos hs hlam
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam]
  exact (mul_le_mul_of_nonneg_left
    (norm_integral_cexp_neg_mul_dampedSphereFourierKernel_le m c hlam α hs) hlam.le).trans_lt
    ((mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hsl)).trans_eq (mul_inv_cancel₀ hsl.ne'))

/-- Nonvanishing `1 - (lam : ℂ) * G(s) ≠ 0` on `{s : ℂ | 0 < s.re}` for `0 < lam`. -/
theorem one_sub_mul_integral_cexp_neg_mul_dampedSphereFourierKernel_ne_zero (m : ℕ) (c : ℝ)
    {lam : ℝ} (hlam : 0 < lam) (α : EuclideanSpace ℝ (Fin m)) {s : ℂ} (hs : 0 < s.re) :
    1 - (lam : ℂ) * (∫ t in Ioi (0 : ℝ),
      Complex.exp (-s * t) * (dampedSphereFourierKernel m c lam α t : ℂ)) ≠ 0 := fun h0 ↦ by
  have heq : (lam : ℂ) *
      (∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (dampedSphereFourierKernel m c lam α t : ℂ)) =
      1 := by linear_combination -h0
  have hlt := norm_mul_integral_cexp_neg_mul_dampedSphereFourierKernel_lt_one m c hlam α hs
  rw [heq, norm_one] at hlt; exact lt_irrefl 1 hlt

private lemma integral_exp_neg_mul_cos {w : ℝ} (hw : 0 < w) (b : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * Real.cos (b * t) = w / (w ^ 2 + b ^ 2) := by
  let z : ℂ := -w + b * Complex.I
  have hz : z.re < 0 := by simpa [z] using hw
  calc ∫ t in Ioi (0 : ℝ), Real.exp (-(w * t)) * Real.cos (b * t)
      = ∫ t in Ioi (0 : ℝ), (Complex.exp (z * t)).re :=
        setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [Complex.exp_re]; simp [z, mul_comm]
    _ = (∫ t in Ioi (0 : ℝ), Complex.exp (z * t)).re :=
        integral_re (integrableOn_exp_mul_complex_Ioi hz 0)
    _ = w / (w ^ 2 + b ^ 2) := by
        rw [integral_exp_mul_complex_Ioi hz 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
          Complex.div_re]
        simp only [show z.re = -w by simp [z], show z.im = b by simp [z], Complex.neg_re,
          Complex.one_re, Complex.neg_im, Complex.one_im, neg_one_mul, Complex.normSq_apply]
        field_simp [show w ^ 2 + b ^ 2 ≠ 0 by positivity]; ring

private lemma measurable_div_sq_add_sq_mul (w c : ℝ) :
    Measurable fun x : ℝ ↦ w / (w ^ 2 + c ^ 2 * x) :=
  measurable_const.div (measurable_const.add (measurable_const.mul measurable_id))

private lemma integral_betaMeasure_div_sq_add_sq {m : ℕ} (hm : 2 ≤ m) {w : ℝ} (hw : 0 < w)
    (A : ℝ) : ∫ x : ℝ, w / (w ^ 2 + A ^ 2 * x)
      ∂betaMeasure (1 / 2) (((m : ℝ) - 1) / 2) =
      (Real.sqrt (w ^ 2 + A ^ 2))⁻¹ * ordinaryHypergeometric (1 / 2) (((m : ℝ) - 2) / 2)
        ((m : ℝ) / 2) (A ^ 2 / (w ^ 2 + A ^ 2)) := by
  set a : ℝ := ((m : ℝ) - 1) / 2; set c_hg : ℝ := (m : ℝ) / 2
  set D : ℝ := w ^ 2 + A ^ 2; set z : ℝ := A ^ 2 / D
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ha : 0 < a := by dsimp [a]; linarith
  have hac : a < c_hg := by dsimp [a, c_hg]; linarith
  have hD : 0 < D := by dsimp [D]; positivity
  have hz_nn : 0 ≤ z := by dsimp [z]; positivity
  have hz_abs : |z| < 1 := by
    rw [abs_of_nonneg hz_nn]; dsimp [z, D]; rw [div_lt_one hD]; linarith [sq_pos_of_pos hw]
  rw [(TauCeti.Probability.betaMeasure_map_one_sub a (1 / 2)).symm,
    integral_map (by fun_prop) (measurable_div_sq_add_sq_mul w A).aestronglyMeasurable,
    TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul ha (by norm_num), smul_eq_mul]
  have hcongr : ∫ u in Ioo (0 : ℝ) 1,
        (u ^ (a - 1) * (1 - u) ^ ((1 / 2 : ℝ) - 1)) • (w / (w ^ 2 + A ^ 2 * (1 - u))) =
      (w / D) * ∫ u in (0 : ℝ)..1,
        u ^ (a - 1) * (1 - u) ^ (c_hg - a - 1) * (1 - z * u) ^ (-1 : ℝ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
    have hzu_pos : 0 < 1 - z * u := by
      have : z * u < 1 := (mul_le_of_le_one_right hz_nn hu.2.le).trans_lt
        (by simpa [abs_of_nonneg hz_nn] using hz_abs)
      linarith
    simp only [smul_eq_mul, Real.rpow_neg_one, show c_hg - a = 1 / 2 by dsimp [a, c_hg]; ring,
      show w ^ 2 + A ^ 2 * (1 - u) = D * (1 - z * u) by dsimp [z, D]; field_simp [hD.ne']; ring]
    field_simp [hD.ne', hzu_pos.ne']
  have hbeta_inv : 1 / beta a (1 / 2) =
      Real.Gamma c_hg / (Real.Gamma a * Real.Gamma (c_hg - a)) := by
    rw [beta, one_div_div, show a + 1 / 2 = c_hg by dsimp [a, c_hg]; ring,
      show c_hg - a = 1 / 2 by dsimp [a, c_hg]; ring]
  have h1 : 1 / beta a (1 / 2) * (w / D * ∫ u in (0 : ℝ)..1,
      u ^ (a - 1) * (1 - u) ^ (c_hg - a - 1) * (1 - z * u) ^ (-1 : ℝ)) =
      (w / D) * ordinaryHypergeometric a 1 c_hg z := by
    rw [Real.ordinaryHypergeometric_eq_euler_integral 1 ha hac hz_abs, hbeta_inv]; ring
  have hc_ne : ∀ n : ℕ, c_hg + (n : ℝ) ≠ 0 := fun n ↦
    (by dsimp [c_hg]; positivity : 0 < c_hg + (n : ℝ)).ne'
  rw [hcongr, h1, Real.ordinaryHypergeometric_euler_transform a 1 hc_ne hz_abs,
    show c_hg - a - 1 = -(1 / 2 : ℝ) by dsimp [a, c_hg]; ring,
    show c_hg - a = 1 / 2 by dsimp [a, c_hg]; ring,
    show c_hg - 1 = ((m : ℝ) - 2) / 2 by dsimp [c_hg]; ring,
    show 1 - z = w ^ 2 / D by dsimp [z, D]; field_simp [hD.ne']; ring,
    show (w ^ 2 / D) ^ (-(1 / 2 : ℝ)) = Real.sqrt D / w by
      rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div (by positivity),
        Real.sqrt_sq hw.le, inv_div], ← mul_assoc]
  congr 1; field_simp [hw.ne', hD.ne', (Real.sqrt_pos.mpr hD).ne']
  linarith [Real.mul_self_sqrt hD.le]

private lemma cexp_neg_ofReal_mul_ofReal (s t y : ℝ) :
    Complex.exp (-(s : ℂ) * (t : ℂ)) * (y : ℂ) = ((Real.exp (-(s * t)) * y : ℝ) : ℂ) := by
  rw [Complex.ofReal_mul, Complex.ofReal_exp]; congr 2; push_cast; ring

private lemma integral_cexp_neg_ofReal_mul_eq_ofReal (s : ℝ) (f : ℝ → ℝ) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-(s : ℂ) * t) * (f t : ℂ) =
      ((∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * f t : ℝ) : ℂ) :=
  (setIntegral_congr_fun measurableSet_Ioi fun t _ ↦
    cexp_neg_ofReal_mul_ofReal s t (f t)).trans integral_ofReal

/-- Integrability of the real Laplace integrand of `dampedSphereFourierKernel` on `(0, ∞)` for
`0 < lam` and `0 < s`. -/
theorem integrableOn_exp_neg_mul_dampedSphereFourierKernel (m : ℕ) (c : ℝ) {lam s : ℝ}
    (hlam : 0 < lam) (hs : 0 < s) (α : EuclideanSpace ℝ (Fin m)) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) * dampedSphereFourierKernel m c lam α t)
      (Ioi 0) := by
  refine (integrableOn_cexp_neg_mul_dampedSphereFourierKernel m c hlam α
    (s := (s : ℂ)) (by simpa using hs)).re.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  dsimp only; rw [RCLike.re_to_complex, cexp_neg_ofReal_mul_ofReal, Complex.ofReal_re]

/-- Exact Gauss hypergeometric evaluation of the Laplace transform of `dampedSphereFourierKernel`
for `2 ≤ m`, `0 < lam`, and `0 < s`. -/
theorem integral_exp_neg_mul_dampedSphereFourierKernel {m : ℕ} (hm : 2 ≤ m) (c : ℝ)
    {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) (α : EuclideanSpace ℝ (Fin m)) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * dampedSphereFourierKernel m c lam α t =
      (Real.sqrt ((s + lam) ^ 2 + (c * ‖α‖) ^ 2))⁻¹ *
        ordinaryHypergeometric (1 / 2) (((m : ℝ) - 2) / 2) ((m : ℝ) / 2)
          ((c * ‖α‖) ^ 2 / ((s + lam) ^ 2 + (c * ‖α‖) ^ 2)) := by
  set w : ℝ := s + lam; have hw : 0 < w := add_pos hs hlam
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin m))
  have : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := inferInstance
  let F : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin m)) 1 → ℝ :=
    fun t y ↦ Real.exp (-(w * t)) * Real.cos ((c * ⟪α, (y : EuclideanSpace ℝ (Fin m))⟫_ℝ) * t)
  have hstep1 : ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * dampedSphereFourierKernel m c lam α t =
      ∫ t in Ioi (0 : ℝ), ∫ y, F t y ∂σ :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      rw [dampedSphereFourierKernel_eq_integral_cos, ← mul_assoc, ← Real.exp_add,
        ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only [F, w]; congr 2 <;> ring)
  have hprod_int : Integrable (Function.uncurry F) ((volume.restrict (Ioi (0 : ℝ))).prod σ) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hw) 0).mul_prod
      (integrable_const (1 : ℝ) (μ := σ))).mono' (by fun_prop) (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.uncurry, F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), mul_one, neg_mul]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hinner : ∫ y, (∫ t in Ioi (0 : ℝ), F t y) ∂σ =
      ∫ y, w / (w ^ 2 + c ^ 2 * ⟪α, (y : EuclideanSpace ℝ (Fin m))⟫_ℝ ^ 2) ∂σ :=
    integral_congr_ae (Eventually.of_forall fun y ↦ by
      dsimp only [F]
      rw [integral_exp_neg_mul_cos hw (c * ⟪α, (y : EuclideanSpace ℝ (Fin m))⟫_ℝ), mul_pow])
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  have hmap := TauCeti.Probability.map_sq_inner_uniformSphereMeasure
    (E := EuclideanSpace ℝ (Fin m)) (hdim.symm ▸ hm) α
  rw [hdim] at hmap
  have hpush : ∫ y, w / (w ^ 2 + c ^ 2 * ⟪α, (y : EuclideanSpace ℝ (Fin m))⟫_ℝ ^ 2) ∂σ =
      ∫ x : ℝ, w / (w ^ 2 + (c * ‖α‖) ^ 2 * x)
        ∂betaMeasure (1 / 2) (((m : ℝ) - 1) / 2) := by
    rw [(integral_map (by fun_prop) (measurable_div_sq_add_sq_mul w c).aestronglyMeasurable).symm,
      hmap, integral_map (by fun_prop) (measurable_div_sq_add_sq_mul w c).aestronglyMeasurable]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; ring_nf)
  rw [hstep1, integral_integral_swap hprod_int, hinner, hpush,
    integral_betaMeasure_div_sq_add_sq hm hw (c * ‖α‖)]

end DampedSphereFourierKernel

/-! ### 2. Volterra renewal Laplace bridge -/

section VolterraLaplaceBridge

/-- Integrability of `t ↦ exp (-s * t) * H t` on `(0, ∞)` for continuous `H` bounded by `1` on
`[0, ∞)` and `0 < s.re`. -/
theorem integrableOn_cexp_neg_mul_of_continuousOn_bound {H : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Ici 0)) (hH_bound : ∀ t ≥ 0, |H t| ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ Complex.exp (-s * t) * (H t : ℂ)) (Ioi 0) := by
  have hf_meas : AEStronglyMeasurable (fun t : ℝ ↦ (H t : ℂ)) (volume.restrict (Ici 0)) :=
    (Complex.continuous_ofReal.comp_continuousOn hH_cont).aestronglyMeasurable measurableSet_Ici
  have hf_bound : ∀ t ∈ Ici (0 : ℝ), ‖(H t : ℂ)‖ ≤ 1 := fun t ht ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hH_bound t ht
  exact ((integrableOn_Ici_iff_integrableOn_Ioi).mp
    (TauCeti.integrableOn_mul_cexp_neg_mul hf_meas hf_bound hs)).congr_fun
    (fun t _ ↦ mul_comm _ _) measurableSet_Ioi

/-- Right-half-plane holomorphy of `s ↦ ∫_{0}^{∞} exp (-s * t) * H t dt` for `H` bounded by `1`
on `[0, ∞)`. -/
theorem differentiableOn_integral_cexp_neg_mul_of_bound {H : ℝ → ℝ}
    (hH_bound : ∀ t ≥ 0, |H t| ≤ 1) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (H t : ℂ))
      {s : ℂ | 0 < s.re} := by
  have hf_bound : ∀ t ∈ Ici (0 : ℝ), ‖(H t : ℂ)‖ ≤ 1 := fun t ht ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hH_bound t ht
  refine (TauCeti.differentiableOn_integral_mul_cexp_neg_mul hf_bound).congr fun s _ ↦ ?_
  rw [integral_Ici_eq_integral_Ioi]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ mul_comm _ _

private lemma integral_cexp_neg_mul_volterra_conv (m : ℕ) (c : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (α : EuclideanSpace ℝ (Fin m)) {H : ℝ → ℝ} (hH_cont : ContinuousOn H (Ici 0))
    (hH_bound : ∀ t ≥ 0, |H t| ≤ 1) {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) *
      ((∫ u in (0 : ℝ)..t, dampedSphereFourierKernel m c lam α u * H (t - u) : ℝ) : ℂ) =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (dampedSphereFourierKernel m c lam α t : ℂ)) *
        ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (H t : ℂ) := by
  let K : ℝ → ℝ := dampedSphereFourierKernel m c lam α
  let H_ext : ℝ → ℝ := fun x ↦ H (max x 0)
  have hH_ext_cont : Continuous H_ext :=
    hH_cont.comp_continuous (continuous_id.max continuous_const) fun x ↦ le_max_right x 0
  let f₁ : ℝ → ℂ := (Ioi (0 : ℝ)).indicator fun u ↦ Complex.exp (-s * u) * (K u : ℂ)
  let f₂ : ℝ → ℂ := (Ioi (0 : ℝ)).indicator fun v ↦ Complex.exp (-s * v) * (H_ext v : ℂ)
  have hf₁_meas : Measurable f₁ := Measurable.indicator
    ((by fun_prop : Continuous fun u : ℝ ↦ Complex.exp (-s * u) * (K u : ℂ)).measurable)
    measurableSet_Ioi
  have hf₂_meas : Measurable f₂ := Measurable.indicator
    ((by fun_prop : Continuous fun v : ℝ ↦ Complex.exp (-s * v) * (H_ext v : ℂ)).measurable)
    measurableSet_Ioi
  have hf₁_int : Integrable f₁ volume := (integrable_indicator_iff measurableSet_Ioi).mpr
    (integrableOn_cexp_neg_mul_dampedSphereFourierKernel m c hlam α hs)
  have hf₂_int : Integrable f₂ volume := (integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_cexp_neg_mul_of_continuousOn_bound hH_cont hH_bound hs).congr_fun
      (fun v hv ↦ by dsimp only [H_ext]; rw [max_eq_left hv.le]) measurableSet_Ioi)
  have hG : ∫ u : ℝ, f₁ u = ∫ u in Ioi (0 : ℝ), Complex.exp (-s * u) * (K u : ℂ) :=
    integral_indicator measurableSet_Ioi
  have hL : ∫ v : ℝ, f₂ v = ∫ v in Ioi (0 : ℝ), Complex.exp (-s * v) * (H v : ℂ) :=
    (integral_indicator measurableSet_Ioi).trans (setIntegral_congr_fun measurableSet_Ioi
      fun v hv ↦ by dsimp only [H_ext]; rw [max_eq_left hv.le])
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ (p.2 - p.1))
      (volume.prod volume) := ((hf₁_meas.comp measurable_fst).mul
      (hf₂_meas.comp (measurable_snd.sub measurable_fst))).aestronglyMeasurable
  have hprod_int : Integrable (fun p : ℝ × ℝ ↦ f₁ p.1 * f₂ (p.2 - p.1)) (volume.prod volume) := by
    rw [integrable_prod_iff hmeas]
    refine ⟨Eventually.of_forall fun u ↦ (hf₂_int.comp_sub_right u).const_mul (f₁ u), ?_⟩
    refine (hf₁_int.norm.mul_const (∫ v : ℝ, ‖f₂ v‖)).congr (Eventually.of_forall fun u ↦ ?_)
    simp_rw [norm_mul]; rw [integral_const_mul, integral_sub_right_eq_self (fun v ↦ ‖f₂ v‖) u]
  symm
  calc (∫ u in Ioi (0 : ℝ), Complex.exp (-s * u) * (K u : ℂ)) *
        (∫ v in Ioi (0 : ℝ), Complex.exp (-s * v) * (H v : ℂ))
      = ∫ u : ℝ, ∫ v : ℝ, f₁ u * f₂ v := by
        rw [← hG, ← hL]; simp_rw [integral_const_mul, ← integral_mul_const]
    _ = ∫ u : ℝ, ∫ t : ℝ, f₁ u * f₂ (t - u) :=
        integral_congr_ae (Eventually.of_forall fun u ↦
          (integral_sub_right_eq_self (fun v ↦ f₁ u * f₂ v) u).symm)
    _ = ∫ t : ℝ, ∫ u : ℝ, f₁ u * f₂ (t - u) := integral_integral_swap hprod_int
    _ = ∫ t in Ioi (0 : ℝ), ∫ u : ℝ, f₁ u * f₂ (t - u) := by
        symm; refine setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_
        have ht_le : t ≤ 0 := not_lt.mp ht
        refine integral_eq_zero_of_ae (Eventually.of_forall fun u ↦ ?_)
        dsimp only; by_cases hu : u ∈ Ioi (0 : ℝ)
        · have htu : t - u ∉ Ioi (0 : ℝ) := by simp only [mem_Ioi, not_lt] at hu ⊢; linarith
          have h0 : f₂ (t - u) = 0 := indicator_of_notMem htu _
          rw [h0, mul_zero]; rfl
        · have h0 : f₁ u = 0 := indicator_of_notMem hu _
          rw [h0, zero_mul]; rfl
    _ = ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) *
          ((∫ u in (0 : ℝ)..t, K u * H (t - u) : ℝ) : ℂ) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
        have hind : (fun u : ℝ ↦ f₁ u * f₂ (t - u)) = (Ioo (0 : ℝ) t).indicator
            (fun u ↦ Complex.exp (-s * t) * ((K u * H (t - u) : ℝ) : ℂ)) := by
          ext u; by_cases hu : u ∈ Ioo (0 : ℝ) t
          · have hu1 : u ∈ Ioi (0 : ℝ) := hu.1; have hu2 : t - u ∈ Ioi (0 : ℝ) := sub_pos.mpr hu.2
            rw [indicator_of_mem hu]
            simp only [f₁, f₂, indicator_of_mem hu1, indicator_of_mem hu2, H_ext,
              max_eq_left hu2.le]
            rw [← mul_assoc, mul_right_comm (Complex.exp (-s * u)), ← Complex.exp_add,
              mul_assoc, ← Complex.ofReal_mul]; congr 2; push_cast; ring
          · rw [indicator_of_notMem hu]; rw [mem_Ioo, not_and_or] at hu
            rcases hu with hu1 | hu2
            · have hu1' : u ∉ Ioi (0 : ℝ) := hu1
              have h0 : f₁ u = 0 := indicator_of_notMem hu1' _; rw [h0, zero_mul]
            · have htu : t - u ∉ Ioi (0 : ℝ) := by simp only [mem_Ioi, not_lt] at hu2 ⊢; linarith
              have h0 : f₂ (t - u) = 0 := indicator_of_notMem htu _; rw [h0, mul_zero]
        rw [hind, integral_indicator measurableSet_Ioo, integral_const_mul,
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le,
          intervalIntegral.integral_ofReal]

/-- Complex right-half-plane Volterra renewal Laplace identity: for `H` continuous and bounded by
`1` on `[0, ∞)` satisfying `H t = K t + lam * ∫_{0}^{t} K u * H (t - u) du` (`0 < lam`), its
Laplace transform on `{s : ℂ | 0 < s.re}` equals `G(s) / (1 - lam * G(s))`. -/
theorem integral_cexp_neg_mul_eq_of_volterra (m : ℕ) (c : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (α : EuclideanSpace ℝ (Fin m)) {H : ℝ → ℝ} (hH_cont : ContinuousOn H (Ici 0))
    (hH_bound : ∀ t ≥ 0, |H t| ≤ 1)
    (hH_volterra : ∀ t ≥ 0, H t = dampedSphereFourierKernel m c lam α t +
      lam * ∫ u in (0 : ℝ)..t, dampedSphereFourierKernel m c lam α u * H (t - u))
    {s : ℂ} (hs : 0 < s.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (H t : ℂ) =
      (∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (dampedSphereFourierKernel m c lam α t : ℂ)) /
        (1 - (lam : ℂ) * ∫ t in Ioi (0 : ℝ),
          Complex.exp (-s * t) * (dampedSphereFourierKernel m c lam α t : ℂ)) := by
  let K : ℝ → ℝ := dampedSphereFourierKernel m c lam α
  let G : ℂ := ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (K t : ℂ)
  let L : ℂ := ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) * (H t : ℂ)
  have hL_int := integrableOn_cexp_neg_mul_of_continuousOn_bound hH_cont hH_bound hs
  have hG_int := integrableOn_cexp_neg_mul_dampedSphereFourierKernel m c hlam α hs
  have hconv_eq : ∀ t ∈ Ioi (0 : ℝ),
      Complex.exp (-s * t) * ((lam : ℂ) * ((∫ u in (0 : ℝ)..t, K u * H (t - u) : ℝ) : ℂ)) =
      Complex.exp (-s * t) * (H t : ℂ) - Complex.exp (-s * t) * (K t : ℂ) := fun t ht ↦ by
    have hvC : (H t : ℂ) = (K t : ℂ) + (lam : ℂ) * ((∫ u in (0 : ℝ)..t, K u * H (t - u) : ℝ) : ℂ) :=
      by exact_mod_cast hH_volterra t (le_of_lt ht)
    rw [hvC]; ring
  have hconv_int := (hL_int.sub hG_int).congr_fun (fun t ht ↦ (hconv_eq t ht).symm)
    measurableSet_Ioi
  have hsplit : L = G + (lam : ℂ) * (G * L) := by
    calc L = ∫ t in Ioi (0 : ℝ), (Complex.exp (-s * t) * (K t : ℂ) + Complex.exp (-s * t) *
            ((lam : ℂ) * ((∫ u in (0 : ℝ)..t, K u * H (t - u) : ℝ) : ℂ))) :=
          setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by linear_combination -(hconv_eq t ht)
      _ = G + ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) *
            ((lam : ℂ) * ((∫ u in (0 : ℝ)..t, K u * H (t - u) : ℝ) : ℂ)) :=
          integral_add hG_int hconv_int
      _ = G + (lam : ℂ) * ∫ t in Ioi (0 : ℝ), Complex.exp (-s * t) *
            ((∫ u in (0 : ℝ)..t, K u * H (t - u) : ℝ) : ℂ) := by
          congr 1; rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
      _ = G + (lam : ℂ) * (G * L) := by
          rw [integral_cexp_neg_mul_volterra_conv m c hlam α hH_cont hH_bound hs]
  have hne := one_sub_mul_integral_cexp_neg_mul_dampedSphereFourierKernel_ne_zero m c hlam α hs
  change L = G / (1 - (lam : ℂ) * G); rw [eq_div_iff hne]; linear_combination hsplit

/-- Strict positivity of the Gauss hypergeometric denominator
`√((s + lam)^2 + (c * ‖α‖)^2) - lam * ₂F₁(1/2, (m - 2)/2; m/2; ...)` for `2 ≤ m`, `0 < lam`, and
`0 < s`. -/
theorem sqrt_sub_mul_ordinaryHypergeometric_pos {m : ℕ} (hm : 2 ≤ m) (c : ℝ) {lam s : ℝ}
    (hlam : 0 < lam) (hs : 0 < s) (α : EuclideanSpace ℝ (Fin m)) :
    0 < Real.sqrt ((s + lam) ^ 2 + (c * ‖α‖) ^ 2) - lam * ordinaryHypergeometric (1 / 2)
      (((m : ℝ) - 2) / 2) ((m : ℝ) / 2) ((c * ‖α‖) ^ 2 / ((s + lam) ^ 2 + (c * ‖α‖) ^ 2)) := by
  let R : ℝ := Real.sqrt ((s + lam) ^ 2 + (c * ‖α‖) ^ 2)
  let F : ℝ := ordinaryHypergeometric (1 / 2) (((m : ℝ) - 2) / 2) ((m : ℝ) / 2)
    ((c * ‖α‖) ^ 2 / ((s + lam) ^ 2 + (c * ‖α‖) ^ 2))
  have hsl : 0 < s + lam := add_pos hs hlam
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hG : ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * dampedSphereFourierKernel m c lam α t =
      R⁻¹ * F := integral_exp_neg_mul_dampedSphereFourierKernel hm c hlam hs α
  have hlt := norm_mul_integral_cexp_neg_mul_dampedSphereFourierKernel_lt_one m c hlam α
    (s := (s : ℂ)) (by simpa using hs)
  rw [integral_cexp_neg_ofReal_mul_eq_ofReal, hG, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_eq_abs] at hlt
  have hmul : lam * F < R := by
    have h := mul_lt_mul_of_pos_right ((le_abs_self _).trans_lt hlt) hR
    rwa [one_mul, show lam * (R⁻¹ * F) * R = lam * F * (R⁻¹ * R) by ring,
      inv_mul_cancel₀ hR.ne', mul_one] at h
  change 0 < R - lam * F; linarith

/-- Real Gauss hypergeometric Laplace transform formula for solutions of the spherical Volterra
renewal equation: for `2 ≤ m`, `0 < lam`, `0 < s`, and any continuous `H` on `[0, ∞)` bounded by
`1` satisfying the renewal Volterra equation,
`∫_{0}^{∞} e^{-s t} H(t) dt = F / (√((s + lam)^2 + (c ‖α‖)^2) - lam * F)`. -/
theorem integral_exp_neg_mul_eq_ordinaryHypergeometric_div_of_volterra {m : ℕ} (hm : 2 ≤ m)
    (c : ℝ) {lam s : ℝ} (hlam : 0 < lam) (hs : 0 < s) (α : EuclideanSpace ℝ (Fin m)) {H : ℝ → ℝ}
    (hH_cont : ContinuousOn H (Ici 0)) (hH_bound : ∀ t ≥ 0, |H t| ≤ 1)
    (hH_volterra : ∀ t ≥ 0, H t = dampedSphereFourierKernel m c lam α t +
      lam * ∫ u in (0 : ℝ)..t, dampedSphereFourierKernel m c lam α u * H (t - u)) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * H t =
      ordinaryHypergeometric (1 / 2) (((m : ℝ) - 2) / 2) ((m : ℝ) / 2)
          ((c * ‖α‖) ^ 2 / ((s + lam) ^ 2 + (c * ‖α‖) ^ 2)) /
        (Real.sqrt ((s + lam) ^ 2 + (c * ‖α‖) ^ 2) - lam * ordinaryHypergeometric (1 / 2)
          (((m : ℝ) - 2) / 2) ((m : ℝ) / 2) ((c * ‖α‖) ^ 2 / ((s + lam) ^ 2 + (c * ‖α‖) ^ 2))) := by
  let R : ℝ := Real.sqrt ((s + lam) ^ 2 + (c * ‖α‖) ^ 2)
  let F : ℝ := ordinaryHypergeometric (1 / 2) (((m : ℝ) - 2) / 2) ((m : ℝ) / 2)
    ((c * ‖α‖) ^ 2 / ((s + lam) ^ 2 + (c * ‖α‖) ^ 2))
  have hsl : 0 < s + lam := add_pos hs hlam
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hden_pos : 0 < R - lam * F := sqrt_sub_mul_ordinaryHypergeometric_pos hm c hlam hs α
  have hG : ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * dampedSphereFourierKernel m c lam α t =
      R⁻¹ * F := integral_exp_neg_mul_dampedSphereFourierKernel hm c hlam hs α
  have hvol := congrArg Complex.re
    (integral_cexp_neg_mul_eq_of_volterra m c hlam α hH_cont hH_bound hH_volterra
      (s := (s : ℂ)) (by simpa using hs))
  rw [integral_cexp_neg_ofReal_mul_eq_ofReal, Complex.ofReal_re,
    integral_cexp_neg_ofReal_mul_eq_ofReal, hG,
    show (1 : ℂ) - (lam : ℂ) * ((R⁻¹ * F : ℝ) : ℂ) = ((1 - lam * (R⁻¹ * F) : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_div, Complex.ofReal_re] at hvol
  have h1 : 1 - lam * (R⁻¹ * F) ≠ 0 := fun h0 ↦ hden_pos.ne'
    (by calc R - lam * F = R * (1 - lam * (R⁻¹ * F)) := by field_simp [hR.ne']
      _ = 0 := by rw [h0, mul_zero])
  change ∫ t in Ioi (0 : ℝ), Real.exp (-(s * t)) * H t = F / (R - lam * F)
  rw [hvol]; field_simp [hR.ne', hden_pos.ne', h1]

end VolterraLaplaceBridge

/-! ### 3. Pfaff's hypergeometric transformation -/

section PfaffTransformation

/-- Pfaff's hypergeometric transformation: for `2 ≤ m`, `0 < w`, and `|A| < w`,
`(√(w^2 + A^2))⁻¹ * ₂F₁(1/2, (m - 2)/2; m/2; A^2 / (w^2 + A^2))`
equals `w⁻¹ * ₂F₁(1/2, 1; m/2; -(A^2 / w^2))`. -/
theorem inv_sqrt_sq_add_sq_mul_ordinaryHypergeometric_eq {m : ℕ} (hm : 2 ≤ m) {w A : ℝ}
    (hw : 0 < w) (hAw : |A| < w) :
    (Real.sqrt (w ^ 2 + A ^ 2))⁻¹ * ordinaryHypergeometric (1 / 2) (((m : ℝ) - 2) / 2)
        ((m : ℝ) / 2) (A ^ 2 / (w ^ 2 + A ^ 2)) =
      w⁻¹ * ordinaryHypergeometric (1 / 2) 1 ((m : ℝ) / 2) (-(A ^ 2 / w ^ 2)) := by
  rw [← integral_betaMeasure_div_sq_add_sq hm hw A]
  set b_beta : ℝ := ((m : ℝ) - 1) / 2; set c_hg : ℝ := (m : ℝ) / 2; set z : ℝ := -(A ^ 2 / w ^ 2)
  have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hb : 0 < b_beta := by dsimp [b_beta]; linarith
  have hac : (1 / 2 : ℝ) < c_hg := by dsimp [c_hg]; linarith
  have hz_abs : |z| < 1 := by
    dsimp [z]; rw [abs_neg, abs_of_nonneg (by positivity), div_lt_one (sq_pos_of_pos hw)]
    nlinarith [abs_nonneg A, sq_abs A]
  rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul (by norm_num) hb, smul_eq_mul]
  have hcongr : ∫ x in Ioo (0 : ℝ) 1,
        (x ^ ((1 / 2 : ℝ) - 1) * (1 - x) ^ (b_beta - 1)) • (w / (w ^ 2 + A ^ 2 * x)) =
      w⁻¹ * ∫ x in (0 : ℝ)..1,
        x ^ ((1 / 2 : ℝ) - 1) * (1 - x) ^ (c_hg - 1 / 2 - 1) * (1 - z * x) ^ (-1 : ℝ) := by
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hzx_pos : 0 < 1 - z * x := by
      have hx0 : 0 < x := hx.1; have hnn : 0 ≤ A ^ 2 / w ^ 2 * x := by positivity
      dsimp [z]; linarith
    simp only [smul_eq_mul, Real.rpow_neg_one,
      show c_hg - 1 / 2 = b_beta by dsimp [b_beta, c_hg]; ring,
      show w ^ 2 + A ^ 2 * x = w ^ 2 * (1 - z * x) by dsimp [z]; field_simp [hw.ne']; ring]
    field_simp [hw.ne', hzx_pos.ne']
  have hbeta_inv : 1 / beta (1 / 2) b_beta =
      Real.Gamma c_hg / (Real.Gamma (1 / 2) * Real.Gamma (c_hg - 1 / 2)) := by
    rw [beta, one_div_div,
      show (1 / 2 : ℝ) + b_beta = c_hg by dsimp [b_beta, c_hg]; ring,
      show c_hg - 1 / 2 = b_beta by dsimp [b_beta, c_hg]; ring]
  rw [hcongr, Real.ordinaryHypergeometric_eq_euler_integral 1 (by norm_num : (0 : ℝ) < 1 / 2)
    hac hz_abs, hbeta_inv]; ring

end PfaffTransformation

end Papers.arxiv_2311_08102

end
