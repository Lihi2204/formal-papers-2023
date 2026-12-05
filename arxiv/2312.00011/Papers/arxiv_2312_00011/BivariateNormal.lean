module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janez Komelj, "The Bivariate Normal
   Integral via Owen's T Function as a Modified Euler's Arctangent Series", arXiv:2312.00011
   (v2), https://arxiv.org/abs/2312.00011, DOI: https://doi.org/10.4236/ajcm.2023.134026.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00011.BivariateNormalBase
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Plackett's Identity and Reductions of the Bivariate Normal CDF to Owen's T Function

This module proves Owen's $T$ representations for $\Phi_\varrho^2(h, 0)$, the dual-correlation
functional equation, Plackett's partial differential equation
$\partial \Phi_\varrho^2(x, y) / \partial \varrho = \varphi_\varrho^2(x, y)$, correlation integral
representations, and the general reductions of $\Phi_\varrho^2(x, y)$ to
$\Phi_{\varrho_x}^2(x, 0) + \Phi_{\varrho_y}^2(y, 0) - \beta(x, y)$ and extended Owen's $T$
functions under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.00011».bivariateNormalCDF_zero_right_eq_owensT`:
  $\Phi_\varrho^2(h, 0) = \frac{1}{2}\Phi(h) + T(h, \varrho / \sqrt{1 - \varrho^2})$.
* `Papers.«arxiv-2312.00011».bivariateNormalCDF_zero_zero`: Sheppard's quadrant probability
  $\Phi_\varrho^2(0, 0) = \frac{1}{4} + \arcsin\varrho / (2\pi)$.
* `Papers.«arxiv-2312.00011».owensT_add_owensT_inv`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_add_dualCorr`: Owen's reciprocal slope identity and
  the dual-correlation equation.
* `Papers.«arxiv-2312.00011».hasDerivAt_bivariateNormalCDF_corr`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_add_intervalIntegral_pdf`: Plackett's identity
  and correlation-integral representations.
* `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_owensT_sub`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_auxCorr`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_owensTEReal`: full two-term reductions of
  $\Phi_\varrho^2(x, y)$.

## Source correspondence

* `OwenTjk.tex` (`arXiv:2312.00011v2`), Section 1 (Introduction,
  equation `(4)`) and Section 2 (Background results, equations `(10)`–`(17)` and line 229).
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory TauCeti.Probability
open scoped Topology NNReal Real

namespace Papers.arxiv_2312_00011

/-! ### Owen's $T$ bridge and functional equations -/

/-- Representation of $\Phi_\varrho^2(h, 0)$ via Owen's $T$ function for $|\varrho| < 1$. -/
theorem bivariateNormalCDF_zero_right_eq_owensT {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    bivariateNormalCDF ρ h 0 =
      1 / 2 * cdf (gaussianReal 0 1) h + Real.owensT h (corrToSlope ρ) := by
  have key := integral_Iic_two_mul_gaussianPDFReal_mul_cdf_gaussianReal (-corrToSlope ρ) h
  have h1 : bivariateNormalCDF ρ h 0 = (1 / 2 : ℝ) * ∫ t in Set.Iic h,
      2 * gaussianPDFReal 0 1 t * cdf (gaussianReal 0 1) (-corrToSlope ρ * t) := by
    rw [bivariateNormalCDF_eq_integral_cdf hρ, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Iic fun t _ ↦ ?_
    have harg : (0 - ρ * t) / √(1 - ρ ^ 2) = -corrToSlope ρ * t := by rw [corrToSlope_def]; ring
    rw [harg]; ring
  rw [h1, key, Real.owensT_neg_right]; ring

/-- Quadrant probability $\Phi_\varrho^2(0, 0) = 1 / 4 + \arcsin\varrho / (2\pi)$ for
$|\varrho| \le 1$. -/
theorem bivariateNormalCDF_zero_zero {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    bivariateNormalCDF ρ 0 0 = 1 / 4 + Real.arcsin ρ / (2 * Real.pi) := by
  rcases lt_or_eq_of_le hρ with hlt | habs
  · rw [bivariateNormalCDF_zero_right_eq_owensT hlt 0, cdf_gaussianReal_self 0 one_ne_zero,
      Real.owensT_zero_left, arcsin_eq_arctan_corrToSlope hlt]; ring
  · rcases (abs_eq (zero_le_one' ℝ)).1 habs with rfl | rfl
    · rw [bivariateNormalCDF_one, min_self, cdf_gaussianReal_self 0 one_ne_zero, Real.arcsin_one]
      field_simp; ring
    · rw [bivariateNormalCDF_neg_one, cdf_gaussianReal_self 0 one_ne_zero, Real.arcsin_neg_one]
      norm_num; field_simp; ring

theorem bivariateNormalCDF_zero_zero_eq_arctan {ρ : ℝ} (hρ : |ρ| < 1) :
    bivariateNormalCDF ρ 0 0 = 1 / 4 + Real.arctan (corrToSlope ρ) / (2 * Real.pi) := by
  rw [bivariateNormalCDF_zero_zero hρ.le, arcsin_eq_arctan_corrToSlope hρ]

/-- Product identity $\varphi(h)\,T_a(-h^2 / 2) = T(h, a)$. -/
theorem gaussianPDFReal_mul_owensAuxT (h a : ℝ) :
    gaussianPDFReal 0 1 h * owensAuxT a (-1 / 2 * h ^ 2) = Real.owensT h a := by
  have hc : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [gaussianPDFReal_zero_one, owensAuxT_def, Real.owensT_def,
    ← mul_assoc, mul_comm ((√(2 * Real.pi))⁻¹ * _), ← mul_assoc, hc, mul_assoc,
    ← intervalIntegral.integral_const_mul]
  congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
  rw [← mul_div_assoc, ← Real.exp_add]; congr 2; ring

/-- Change-of-variables formula expressing $T_{\mathrm{corrToSlope}\,\varrho}(w)$ as a correlation
integral over $[0, \varrho]$ for $|\varrho| < 1$. -/
theorem owensAuxT_eq_corr_integral {ρ : ℝ} (hρ : |ρ| < 1) (w : ℝ) :
    owensAuxT (corrToSlope ρ) w = (√(2 * Real.pi))⁻¹ *
      ∫ s in (0 : ℝ)..ρ, (√(1 - s ^ 2))⁻¹ * Real.exp (w * s ^ 2 / (1 - s ^ 2)) := by
  have hderiv (x : ℝ) : HasDerivAt slopeToCorr (1 / ((1 + x ^ 2) * √(1 + x ^ 2))) x := by
    have hpos : 0 < 1 + x ^ 2 := by positivity
    have hsqrt0 : √(1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hsq : HasDerivAt (fun u : ℝ ↦ √(1 + u ^ 2)) (x / √(1 + x ^ 2)) x := by
      refine (HasDerivAt.sqrt ((hasDerivAt_pow 2 x).const_add 1) hpos.ne').congr_deriv ?_
      field_simp; ring
    have hdiv : HasDerivAt (fun u : ℝ ↦ u / √(1 + u ^ 2))
        (1 / ((1 + x ^ 2) * √(1 + x ^ 2))) x := by
      refine ((hasDerivAt_id' x).div hsq hsqrt0).congr_deriv ?_
      have hsq_eq : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hpos.le
      calc (1 * √(1 + x ^ 2) - x * (x / √(1 + x ^ 2))) / √(1 + x ^ 2) ^ 2
          = ((1 + x ^ 2) - x ^ 2) / ((1 + x ^ 2) * √(1 + x ^ 2)) := by
              field_simp; rw [hsq_eq]
        _ = 1 / ((1 + x ^ 2) * √(1 + x ^ 2)) := by ring
    simpa only [← slopeToCorr_def] using hdiv
  have hcont : Continuous slopeToCorr :=
    continuous_iff_continuousAt.2 fun x ↦ (hderiv x).continuousAt
  have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := 0) (b := corrToSlope ρ)
    (g := fun s : ℝ ↦ (√(1 - s ^ 2))⁻¹ * Real.exp (w * s ^ 2 / (1 - s ^ 2)))
    hcont.continuousOn (fun x _ ↦ hderiv x) (fun x _ ↦ by positivity)
  rw [slopeToCorr_zero, slopeToCorr_corrToSlope hρ] at hsub
  rw [owensAuxT_def, ← hsub]
  congr 1; refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hsqrt : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 hpos
  simp only [Function.comp_apply, one_sub_slopeToCorr_sq, one_div, Real.sqrt_inv, inv_inv]
  have hexp : w * slopeToCorr x ^ 2 / (1 + x ^ 2)⁻¹ = w * x ^ 2 := by
    rw [slopeToCorr_def, div_pow, Real.sq_sqrt hpos.le]; field_simp
  rw [hexp]; field_simp

/-- Owen's reciprocal slope identity
$T(h, r) + T(r h, 1 / r) = \frac{1}{2}(\Phi(h) + \Phi(r h)) - \Phi(h)\,\Phi(r h) - \beta(r)$
for $r \ne 0$. -/
theorem owensT_add_owensT_inv (h : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Real.owensT h r + Real.owensT (r * h) (1 / r) =
      1 / 2 * (cdf (gaussianReal 0 1) h + cdf (gaussianReal 0 1) (r * h)) -
        cdf (gaussianReal 0 1) h * cdf (gaussianReal 0 1) (r * h) - signBeta r := by
  set F : ℝ → ℝ := fun u ↦ Real.owensT u r + Real.owensT (r * u) (1 / r) -
    (1 / 2 * (cdf (gaussianReal 0 1) u + cdf (gaussianReal 0 1) (r * u)) -
      cdf (gaussianReal 0 1) u * cdf (gaussianReal 0 1) (r * u) - signBeta r)
  have hF' (u : ℝ) : HasDerivAt F 0 u := by
    have h1 := Real.hasDerivAt_owensT_left u r
    have h2 : HasDerivAt (fun x ↦ Real.owensT (r * x) (1 / r))
        (-(gaussianPDFReal 0 1 (r * u) * (cdf (gaussianReal 0 1) u - 1 / 2)) * (r * 1)) u := by
      have hc := (Real.hasDerivAt_owensT_left (r * u) (1 / r)).comp u
        ((hasDerivAt_id' u).const_mul r)
      have hr' : 1 / r * (r * u) = u := by field_simp
      rwa [hr'] at hc
    have h3 := hasDerivAt_cdf_gaussianReal 0 one_ne_zero u
    have h4 : HasDerivAt (fun x ↦ cdf (gaussianReal 0 1) (r * x))
        (gaussianPDFReal 0 1 (r * u) * (r * 1)) u :=
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero (r * u)).comp u ((hasDerivAt_id' u).const_mul r)
    refine ((h1.add h2).sub
      ((((h3.add h4).const_mul (1 / 2)).sub (h3.mul h4)).sub_const (signBeta r))).congr_deriv ?_
    ring
  have hconst : F h = F 0 := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := h)
      (fun u _ ↦ hF' u) intervalIntegrable_const
    simp at hint; linarith
  have hF0 : F 0 = 0 := by
    simp only [F, mul_zero, Real.owensT_zero_left, cdf_gaussianReal_self 0 one_ne_zero, one_div]
    rcases lt_trichotomy r 0 with hlt | rfl | hgt
    · rw [Real.arctan_inv_of_neg hlt, signBeta_of_neg hlt]
      have := Real.pi_ne_zero; field_simp; ring
    · exact absurd rfl hr
    · rw [Real.arctan_inv_of_pos hgt, signBeta_of_nonneg hgt.le]
      have := Real.pi_ne_zero; field_simp; ring
  have hres : F h = 0 := hconst.trans hF0
  dsimp only [F] at hres; linarith

/-- Special value $T(h, 1) = \frac{1}{2}\,\Phi(h)\,(1 - \Phi(h))$. -/
@[scoped simp, scoped grind =] theorem owensT_one (h : ℝ) :
    Real.owensT h 1 = 1 / 2 * cdf (gaussianReal 0 1) h * (1 - cdf (gaussianReal 0 1) h) := by
  have key := owensT_add_owensT_inv h one_ne_zero
  simp only [one_mul, div_one, signBeta_of_nonneg zero_le_one] at key; linarith

/-- Limit $\lim_{a \to +\infty} T(h, a) = (1 - \Phi(|h|)) / 2$. -/
theorem tendsto_owensT_right_atTop (h : ℝ) :
    Tendsto (Real.owensT h) atTop (𝓝 ((1 - cdf (gaussianReal 0 1) |h|) / 2)) := by
  have hrem : Tendsto (fun a : ℝ ↦ Real.owensT (a * h) (1 / a)) atTop (𝓝 0) := by
    have hbound : Tendsto (fun a : ℝ ↦ |Real.arctan (1 / a)| / (2 * Real.pi)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun a : ℝ ↦ (1 : ℝ) / a) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using ((Real.continuous_arctan.tendsto 0).comp h1).abs.div_const (2 * Real.pi)
    refine squeeze_zero_norm' (Eventually.of_forall fun a ↦ ?_) hbound
    rw [Real.norm_eq_abs]
    refine (Real.abs_owensT_le (a * h) (1 / a)).trans ?_
    have hexp : Real.exp (-(a * h) ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (a * h)])
    have : |Real.arctan (1 / a)| * Real.exp (-(a * h) ^ 2 / 2) ≤ |Real.arctan (1 / a)| :=
      mul_le_of_le_one_right (abs_nonneg _) hexp
    gcongr
  have heq : (fun a : ℝ ↦ Real.owensT h a) =ᶠ[atTop] fun a ↦
      1 / 2 * (cdf (gaussianReal 0 1) h + cdf (gaussianReal 0 1) (a * h)) -
        cdf (gaussianReal 0 1) h * cdf (gaussianReal 0 1) (a * h) -
        Real.owensT (a * h) (1 / a) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have key := owensT_add_owensT_inv h ha.ne'; rw [signBeta_of_nonneg ha.le] at key; linarith
  rw [tendsto_congr' heq]
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · have hcdf := (tendsto_cdf_atBot (gaussianReal 0 1)).comp
      (Tendsto.atTop_mul_const_of_neg hh tendsto_id)
    have hlim : Tendsto (fun x : ℝ ↦
        1 / 2 * (cdf (gaussianReal 0 1) h + cdf (gaussianReal 0 1) (x * h)) -
          cdf (gaussianReal 0 1) h * cdf (gaussianReal 0 1) (x * h) -
          Real.owensT (x * h) (1 / x)) atTop
        (𝓝 (1 / 2 * (cdf (gaussianReal 0 1) h + 0) - cdf (gaussianReal 0 1) h * 0 - 0)) :=
      (((tendsto_const_nhds (x := (cdf (gaussianReal 0 1) h : ℝ))).add hcdf).const_mul
        (1 / 2)).sub ((tendsto_const_nhds (x := (cdf (gaussianReal 0 1) h : ℝ))).mul hcdf) |>.sub
        hrem
    rw [abs_of_neg hh, cdf_gaussianReal_zero_one_neg]
    convert hlim using 2; ring
  · have hlim := (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub hrem
    simp only [sub_zero] at hlim
    rw [abs_zero, cdf_gaussianReal_self 0 one_ne_zero]
    convert hlim using 2
    · simp only [mul_zero, cdf_gaussianReal_self 0 one_ne_zero]; ring
    · ring
  · have hcdf := (tendsto_cdf_atTop (gaussianReal 0 1)).comp (Tendsto.atTop_mul_const hh tendsto_id)
    have hlim : Tendsto (fun x : ℝ ↦
        1 / 2 * (cdf (gaussianReal 0 1) h + cdf (gaussianReal 0 1) (x * h)) -
          cdf (gaussianReal 0 1) h * cdf (gaussianReal 0 1) (x * h) -
          Real.owensT (x * h) (1 / x)) atTop
        (𝓝 (1 / 2 * (cdf (gaussianReal 0 1) h + 1) - cdf (gaussianReal 0 1) h * 1 - 0)) :=
      (((tendsto_const_nhds (x := (cdf (gaussianReal 0 1) h : ℝ))).add hcdf).const_mul
        (1 / 2)).sub ((tendsto_const_nhds (x := (cdf (gaussianReal 0 1) h : ℝ))).mul hcdf) |>.sub
        hrem
    rw [abs_of_pos hh]
    convert hlim using 2; ring

/-- First auxiliary integral formula
$\Phi_\varrho^2(h, 0) = \frac{1}{2}\Phi(h) + \varphi(h)\,T_r(-h^2 / 2)$ for $|\varrho| < 1$. -/
theorem bivariateNormalCDF_zero_right_eq_owensAuxT {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    bivariateNormalCDF ρ h 0 = 1 / 2 * cdf (gaussianReal 0 1) h +
      gaussianPDFReal 0 1 h * owensAuxT (corrToSlope ρ) (-1 / 2 * h ^ 2) := by
  rw [gaussianPDFReal_mul_owensAuxT, bivariateNormalCDF_zero_right_eq_owensT hρ]

/-- Product identity $\varphi(h)\,\widetilde{T}_r(-h^2 / 2) = (1 - \Phi(|h|)) / 2 - T(h, r)$. -/
theorem gaussianPDFReal_mul_owensAuxTUpper (h r : ℝ) :
    gaussianPDFReal 0 1 h * owensAuxTUpper r (-1 / 2 * h ^ 2) =
      (1 - cdf (gaussianReal 0 1) |h|) / 2 - Real.owensT h r := by
  have hc : (√(2 * Real.pi))⁻¹ * (√(2 * Real.pi))⁻¹ = (2 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have hrewrite : gaussianPDFReal 0 1 h * owensAuxTUpper r (-1 / 2 * h ^ 2) =
      ∫ x in Set.Ioi r, Real.exp (-h ^ 2 * (1 + x ^ 2) / 2) / (2 * Real.pi * (1 + x ^ 2)) := by
    rw [gaussianPDFReal_zero_one, owensAuxTUpper_def, ← mul_assoc,
      mul_comm ((√(2 * Real.pi))⁻¹ * Real.exp (-(h ^ 2 / 2))), ← mul_assoc, hc, mul_assoc,
      ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    rw [inv_mul_eq_div, ← mul_div_assoc, div_div, ← Real.exp_add]
    congr 1; · congr 1; ring
    · ring
  rw [hrewrite, integral_Ioi_of_hasDerivAt_of_nonneg
    (Real.hasDerivAt_owensT_right h r).continuousAt.continuousWithinAt
    (fun x _ ↦ Real.hasDerivAt_owensT_right h x) (fun x _ ↦ by positivity)
    (tendsto_owensT_right_atTop h)]

/-- Second auxiliary integral formula
$\Phi_\varrho^2(h, 0) = \min\{\Phi(h), 1 / 2\} - \varphi(h)\,\widetilde{T}_r(-h^2 / 2)$ for
$|\varrho| < 1$. -/
theorem bivariateNormalCDF_zero_right_eq_owensAuxTUpper {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    bivariateNormalCDF ρ h 0 = min (cdf (gaussianReal 0 1) h) (1 / 2) -
      gaussianPDFReal 0 1 h * owensAuxTUpper (corrToSlope ρ) (-1 / 2 * h ^ 2) := by
  rw [gaussianPDFReal_mul_owensAuxTUpper, bivariateNormalCDF_zero_right_eq_owensT hρ]
  rcases le_or_gt 0 h with hh | hh
  · rw [min_eq_right (by simpa using monotone_cdf (gaussianReal 0 1) hh), abs_of_nonneg hh]; ring
  · rw [min_eq_left (by simpa using monotone_cdf (gaussianReal 0 1) hh.le),
      abs_of_neg hh, cdf_gaussianReal_zero_one_neg]; ring

/-- Third auxiliary integral formula
$\Phi_\varrho^2(h, 0) = \max\{\Phi(h) - 1 / 2, 0\} + \varphi(h)\,\overline{T}_r(-h^2 / 2)$ for
$|\varrho| < 1$. -/
theorem bivariateNormalCDF_zero_right_eq_owensAuxTLower {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    bivariateNormalCDF ρ h 0 = max (cdf (gaussianReal 0 1) h - 1 / 2) 0 +
      gaussianPDFReal 0 1 h * owensAuxTLower (corrToSlope ρ) (-1 / 2 * h ^ 2) := by
  rw [owensAuxTLower_eq_owensAuxTUpper_neg, gaussianPDFReal_mul_owensAuxTUpper,
    Real.owensT_neg_right, bivariateNormalCDF_zero_right_eq_owensT hρ]
  rcases le_or_gt 0 h with hh | hh
  · have hge : 0 ≤ cdf (gaussianReal 0 1) h - 1 / 2 := by
      have := monotone_cdf (gaussianReal 0 1) hh
      simp only [cdf_gaussianReal_self 0 one_ne_zero] at this; linarith
    rw [max_eq_left hge, abs_of_nonneg hh]; ring
  · have hle : cdf (gaussianReal 0 1) h - 1 / 2 ≤ 0 := by
      have := monotone_cdf (gaussianReal 0 1) hh.le
      simp only [cdf_gaussianReal_self 0 one_ne_zero] at this; linarith
    rw [max_eq_right hle, abs_of_neg hh, cdf_gaussianReal_zero_one_neg]; ring

private theorem hasDerivAt_slopeToCorr (x : ℝ) :
    HasDerivAt slopeToCorr (1 / ((1 + x ^ 2) * √(1 + x ^ 2))) x := by
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hsqrt0 : √(1 + x ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hsq : HasDerivAt (fun u : ℝ ↦ √(1 + u ^ 2)) (x / √(1 + x ^ 2)) x := by
    refine (HasDerivAt.sqrt ((hasDerivAt_pow 2 x).const_add 1) hpos.ne').congr_deriv ?_
    field_simp; ring
  have hdiv : HasDerivAt (fun u : ℝ ↦ u / √(1 + u ^ 2))
      (1 / ((1 + x ^ 2) * √(1 + x ^ 2))) x := by
    refine ((hasDerivAt_id' x).div hsq hsqrt0).congr_deriv ?_
    have hsq_eq : √(1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt hpos.le
    calc (1 * √(1 + x ^ 2) - x * (x / √(1 + x ^ 2))) / √(1 + x ^ 2) ^ 2
        = ((1 + x ^ 2) - x ^ 2) / ((1 + x ^ 2) * √(1 + x ^ 2)) := by
            field_simp; rw [hsq_eq]
      _ = 1 / ((1 + x ^ 2) * √(1 + x ^ 2)) := by ring
  simpa only [← slopeToCorr_def] using hdiv

private theorem strictMono_slopeToCorr : StrictMono slopeToCorr :=
  strictMono_of_deriv_pos fun x ↦ by rw [(hasDerivAt_slopeToCorr x).deriv]; positivity

/-- Integrability of the upper auxiliary integrand $e^{w x^2} / (1 + x^2)$ on $(r, \infty)$ for
$w \le 0$. -/
theorem integrableOn_owensAuxTUpper {w : ℝ} (hw : w ≤ 0) (r : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (w * x ^ 2) / (1 + x ^ 2)) (Set.Ioi r) volume := by
  have hdom : IntegrableOn (fun x : ℝ ↦ 1 / (1 + x ^ 2)) (Set.Ioi r) volume :=
    integrableOn_Ioi_deriv_of_nonneg Real.continuous_arctan.continuousAt.continuousWithinAt
      (fun x _ ↦ Real.hasDerivAt_arctan x) (fun x _ ↦ by positivity)
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
  have hcont : Continuous (fun x : ℝ ↦ Real.exp (w * x ^ 2) / (1 + x ^ 2)) :=
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (w * x ^ 2)).div (by fun_prop)
      fun _ ↦ by positivity
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (div_pos (Real.exp_pos _) (by positivity))]
  exact div_le_div_of_nonneg_right
    (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg hw (sq_nonneg x))) (by positivity)

/-- Non-integrability of the upper auxiliary integrand $e^{w x^2} / (1 + x^2)$ on $(r, \infty)$
whenever $w > 0$. -/
theorem not_integrableOn_owensAuxTUpper {w : ℝ} (hw : 0 < w) (r : ℝ) :
    ¬ IntegrableOn (fun x : ℝ ↦ Real.exp (w * x ^ 2) / (1 + x ^ 2)) (Set.Ioi r) volume := by
  intro hint
  set M : ℝ := max r (max 1 (2 / w))
  have hintM : IntegrableOn (fun x : ℝ ↦ Real.exp (w * x ^ 2) / (1 + x ^ 2)) (Set.Ioi M) volume :=
    hint.mono_set (Set.Ioi_subset_Ioi (le_max_left _ _))
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi M) volume := by
    refine hintM.mono' aestronglyMeasurable_const
      ((ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦ ?_)
    have hx1 : 1 ≤ x := (le_max_left 1 (2 / w)).trans ((le_max_right r _).trans hx.out.le)
    have hxw : 2 / w ≤ x := (le_max_right 1 (2 / w)).trans ((le_max_right r _).trans hx.out.le)
    have hwx : 2 ≤ w * x := by rwa [div_le_iff₀ hw, mul_comm] at hxw
    have hx0 : 0 ≤ x := by linarith [hx1]
    set u : ℝ := w * x ^ 2
    have hu_ge : 2 * x ≤ u := by
      calc 2 * x ≤ (w * x) * x := mul_le_mul_of_nonneg_right hwx hx0
        _ = u := by dsimp [u]; ring
    have hu0 : 0 ≤ u := by linarith
    have hu2 : 4 * x ^ 2 ≤ u ^ 2 := by nlinarith [hu_ge, hx0]
    have hsum := Real.sum_le_exp_of_nonneg hu0 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, Nat.factorial,
      Nat.succ_eq_add_one, zero_add, Nat.cast_one, div_one, pow_one] at hsum
    have hexp : 1 + x ^ 2 ≤ Real.exp u := by norm_num at hsum; linarith [sq_nonneg x]
    rw [Real.norm_eq_abs, abs_one, le_div_iff₀ (by positivity), one_mul]
    exact hexp
  rw [integrableOn_const_iff] at hconst
  simp [Real.volume_Ioi] at hconst

/-- Integrability of the lower auxiliary integrand $e^{w x^2} / (1 + x ^ 2)$ on $(-\infty, r)$ for
$w \le 0$. -/
theorem integrableOn_owensAuxTLower {w : ℝ} (hw : w ≤ 0) (r : ℝ) :
    IntegrableOn (fun x : ℝ ↦ Real.exp (w * x ^ 2) / (1 + x ^ 2)) (Set.Iio r) volume := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (measurableEmbedding_neg (α := ℝ))
    (f := fun x : ℝ ↦ Real.exp (w * x ^ 2) / (1 + x ^ 2)) (s := Set.Ioi (-r))
  have hpre : Neg.neg ⁻¹' Set.Ioi (-r) = Set.Iio r := by ext x; simp
  rw [hpre] at h
  exact (h.2 (integrableOn_owensAuxTUpper hw (-r))).congr_fun
    (fun x _ ↦ by simp [Function.comp_apply]) measurableSet_Iio

/-- Non-integrability of the lower auxiliary integrand $e^{w x^2} / (1 + x^2)$ on $(-\infty, r)$
whenever $w > 0$. -/
theorem not_integrableOn_owensAuxTLower {w : ℝ} (hw : 0 < w) (r : ℝ) :
    ¬ IntegrableOn (fun x : ℝ ↦ Real.exp (w * x ^ 2) / (1 + x ^ 2)) (Set.Iio r) volume := by
  intro hint
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
    (measurableEmbedding_neg (α := ℝ))
    (f := fun x : ℝ ↦ Real.exp (w * x ^ 2) / (1 + x ^ 2)) (s := Set.Iio r)
  have hpre : Neg.neg ⁻¹' Set.Iio r = Set.Ioi (-r) := by ext x; simp
  rw [hpre] at h
  exact not_integrableOn_owensAuxTUpper hw (-r)
    ((h.2 hint).congr_fun (fun x _ ↦ by simp [Function.comp_apply]) measurableSet_Ioi)

/-- Change-of-variables formula expressing $\widetilde{T}_{\mathrm{corrToSlope}\,\varrho}(w)$ as a
correlation integral over $(\varrho, 1)$ for $|\varrho| < 1$ and $w \le 0$. -/
theorem owensAuxTUpper_eq_corr_integral {ρ : ℝ} (hρ : |ρ| < 1) {w : ℝ} (hw : w ≤ 0) :
    owensAuxTUpper (corrToSlope ρ) w = (√(2 * Real.pi))⁻¹ *
      ∫ s in Set.Ioo ρ 1, (√(1 - s ^ 2))⁻¹ * Real.exp (w * s ^ 2 / (1 - s ^ 2)) ∧
    IntegrableOn (fun x : ℝ ↦ Real.exp (w * x ^ 2) / (1 + x ^ 2))
      (Set.Ioi (corrToSlope ρ)) volume := by
  refine ⟨?_, integrableOn_owensAuxTUpper hw (corrToSlope ρ)⟩
  have himg : slopeToCorr '' Set.Ioi (corrToSlope ρ) = Set.Ioo ρ 1 := by
    ext s; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨by simpa [slopeToCorr_corrToSlope hρ] using strictMono_slopeToCorr hx,
        (abs_lt.1 (abs_slopeToCorr_lt_one x)).2⟩
    · rintro ⟨h1, h2⟩
      have hs : |s| < 1 := abs_lt.2 ⟨lt_trans (abs_lt.1 hρ).1 h1, h2⟩
      refine ⟨corrToSlope s, ?_, slopeToCorr_corrToSlope hs⟩
      rw [Set.mem_Ioi, ← strictMono_slopeToCorr.lt_iff_lt, slopeToCorr_corrToSlope hρ,
        slopeToCorr_corrToSlope hs]
      exact h1
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioi (corrToSlope ρ)) measurableSet_Ioi
    (fun x _ ↦ (hasDerivAt_slopeToCorr x).hasDerivWithinAt)
    strictMono_slopeToCorr.injective.injOn
    (fun s : ℝ ↦ (√(1 - s ^ 2))⁻¹ * Real.exp (w * s ^ 2 / (1 - s ^ 2)))
  rw [himg] at hsub
  rw [owensAuxTUpper_def, hsub]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hsqrt : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 hpos
  have hdpos : 0 < 1 / ((1 + x ^ 2) * √(1 + x ^ 2)) := by positivity
  rw [smul_eq_mul, abs_of_pos hdpos]
  simp only [one_sub_slopeToCorr_sq, one_div, Real.sqrt_inv, inv_inv]
  have hexp : w * slopeToCorr x ^ 2 / (1 + x ^ 2)⁻¹ = w * x ^ 2 := by
    rw [slopeToCorr_def, div_pow, Real.sq_sqrt hpos.le]; field_simp
  rw [hexp]; field_simp

/-- Change-of-variables formula expressing $\overline{T}_{\mathrm{corrToSlope}\,\varrho}(w)$ as a
correlation integral over $(-1, \varrho)$ for $|\varrho| < 1$ and $w \le 0$. -/
theorem owensAuxTLower_eq_corr_integral {ρ : ℝ} (hρ : |ρ| < 1) {w : ℝ} (hw : w ≤ 0) :
    owensAuxTLower (corrToSlope ρ) w = (√(2 * Real.pi))⁻¹ *
      ∫ s in Set.Ioo (-1) ρ, (√(1 - s ^ 2))⁻¹ * Real.exp (w * s ^ 2 / (1 - s ^ 2)) ∧
    IntegrableOn (fun x : ℝ ↦ Real.exp (w * x ^ 2) / (1 + x ^ 2))
      (Set.Iio (corrToSlope ρ)) volume := by
  refine ⟨?_, integrableOn_owensAuxTLower hw (corrToSlope ρ)⟩
  have himg : slopeToCorr '' Set.Iio (corrToSlope ρ) = Set.Ioo (-1) ρ := by
    ext s; constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(abs_lt.1 (abs_slopeToCorr_lt_one x)).1,
        by simpa [slopeToCorr_corrToSlope hρ] using strictMono_slopeToCorr hx⟩
    · rintro ⟨h1, h2⟩
      have hs : |s| < 1 := abs_lt.2 ⟨h1, lt_trans h2 (abs_lt.1 hρ).2⟩
      refine ⟨corrToSlope s, ?_, slopeToCorr_corrToSlope hs⟩
      rw [Set.mem_Iio, ← strictMono_slopeToCorr.lt_iff_lt, slopeToCorr_corrToSlope hs,
        slopeToCorr_corrToSlope hρ]
      exact h2
  have hsub := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Iio (corrToSlope ρ)) measurableSet_Iio
    (fun x _ ↦ (hasDerivAt_slopeToCorr x).hasDerivWithinAt)
    strictMono_slopeToCorr.injective.injOn
    (fun s : ℝ ↦ (√(1 - s ^ 2))⁻¹ * Real.exp (w * s ^ 2 / (1 - s ^ 2)))
  rw [himg] at hsub
  rw [owensAuxTLower_def, hsub]
  congr 1
  refine setIntegral_congr_fun measurableSet_Iio fun x _ ↦ ?_
  have hpos : 0 < 1 + x ^ 2 := by positivity
  have hsqrt : 0 < √(1 + x ^ 2) := Real.sqrt_pos.2 hpos
  have hdpos : 0 < 1 / ((1 + x ^ 2) * √(1 + x ^ 2)) := by positivity
  rw [smul_eq_mul, abs_of_pos hdpos]
  simp only [one_sub_slopeToCorr_sq, one_div, Real.sqrt_inv, inv_inv]
  have hexp : w * slopeToCorr x ^ 2 / (1 + x ^ 2)⁻¹ = w * x ^ 2 := by
    rw [slopeToCorr_def, div_pow, Real.sq_sqrt hpos.le]; field_simp
  rw [hexp]; field_simp

private theorem abs_sqrt_two_div_two_lt_one : |(√2 / 2 : ℝ)| < 1 := by
  rw [abs_of_pos (by positivity)]
  have hpos : (0 : ℝ) < √2 := by positivity
  nlinarith [Real.sq_sqrt zero_le_two]

/-- Closed form $\Phi_{\sqrt{2}/2}^2(h, 0) = \Phi(h)\,(1 - \frac{1}{2}\Phi(h))$. -/
theorem bivariateNormalCDF_sqrt_two_div_two_zero (h : ℝ) :
    bivariateNormalCDF (√2 / 2) h 0 =
      cdf (gaussianReal 0 1) h * (1 - 1 / 2 * cdf (gaussianReal 0 1) h) := by
  rw [bivariateNormalCDF_zero_right_eq_owensT abs_sqrt_two_div_two_lt_one,
    corrToSlope_sqrt_two_div_two, owensT_one]; ring

/-- Closed form $\Phi_{-\sqrt{2}/2}^2(h, 0) = \frac{1}{2}\,\Phi(h)^2$. -/
theorem bivariateNormalCDF_neg_sqrt_two_div_two_zero (h : ℝ) :
    bivariateNormalCDF (-√2 / 2) h 0 = 1 / 2 * cdf (gaussianReal 0 1) h ^ 2 := by
  have h1 : (-√2 / 2 : ℝ) = -(√2 / 2) := by ring
  rw [h1, bivariateNormalCDF_neg_corr_zero_right abs_sqrt_two_div_two_lt_one.le,
    bivariateNormalCDF_sqrt_two_div_two_zero]; ring

/-- Dual-correlation functional equation
$\Phi_\varrho^2(h, 0) + \Phi_{\overline{\varrho}}^2(r h, 0) = \Phi(h) + \Phi(r h) -
\Phi(h)\,\Phi(r h) - \beta(r)$ for all $|\varrho| < 1$ (including $\varrho = 0$). -/
theorem bivariateNormalCDF_add_dualCorr {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    bivariateNormalCDF ρ h 0 + bivariateNormalCDF (dualCorr ρ) (corrToSlope ρ * h) 0 =
      cdf (gaussianReal 0 1) h + cdf (gaussianReal 0 1) (corrToSlope ρ * h) -
        cdf (gaussianReal 0 1) h * cdf (gaussianReal 0 1) (corrToSlope ρ * h) -
        signBeta (corrToSlope ρ) := by
  rcases eq_or_ne ρ 0 with rfl | hρ0
  · simp only [corrToSlope_zero, zero_mul, dualCorr_zero, bivariateNormalCDF_zero,
      bivariateNormalCDF_one, min_self, cdf_gaussianReal_self 0 one_ne_zero, signBeta_zero]; ring
  · have hr : corrToSlope ρ ≠ 0 := by
      rw [corrToSlope_def]
      exact div_ne_zero hρ0 (Real.sqrt_pos.2 (by nlinarith [sq_abs ρ, abs_nonneg ρ])).ne'
    rw [bivariateNormalCDF_zero_right_eq_owensT hρ,
      bivariateNormalCDF_zero_right_eq_owensT (abs_dualCorr_lt_one hρ hρ0),
      corrToSlope_dualCorr hρ hρ0]
    linarith [owensT_add_owensT_inv h hr]

/-! ### Plackett's identity and correlation integral representations -/

private theorem hasDerivAt_condArg {s : ℝ} (hs : |s| < 1) (y t : ℝ) :
    HasDerivAt (fun u ↦ (y - u * t) / √(1 - u ^ 2))
      ((s * y - t) / ((1 - s ^ 2) * √(1 - s ^ 2))) s := by
  have hpos : 0 < 1 - s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
  have hsub : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * s) s := by
    have h := (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_pow 2 s)
    exact h.congr_deriv (by ring)
  have hsq : HasDerivAt (fun u ↦ √(1 - u ^ 2)) (-s / √(1 - s ^ 2)) s := by
    refine (HasDerivAt.sqrt hsub hpos.ne').congr_deriv ?_
    ring
  have hnum : HasDerivAt (fun u : ℝ ↦ y - u * t) (-t) s := by
    have h := (hasDerivAt_const s y).sub ((hasDerivAt_id' s).mul_const t)
    exact h.congr_deriv (by ring)
  refine (hnum.div hsq (Real.sqrt_pos.2 hpos).ne').congr_deriv ?_
  have hsqrt0 : √(1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have hpos0 : 1 - s ^ 2 ≠ 0 := hpos.ne'
  have hsq_eq : √(1 - s ^ 2) ^ 2 = 1 - s ^ 2 := Real.sq_sqrt hpos.le
  calc (-t * √(1 - s ^ 2) - (y - s * t) * (-s / √(1 - s ^ 2))) / √(1 - s ^ 2) ^ 2
      = (-t * (1 - s ^ 2) + s * (y - s * t)) / ((1 - s ^ 2) * √(1 - s ^ 2)) := by
          field_simp; rw [hsq_eq]; ring
    _ = (s * y - t) / ((1 - s ^ 2) * √(1 - s ^ 2)) := by ring

/-- Plackett's partial differential equation
$\partial \Phi_\varrho^2(x, y) / \partial \varrho = \varphi_\varrho^2(x, y)$ for $|\varrho| < 1$.
-/
theorem hasDerivAt_bivariateNormalCDF_corr {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    HasDerivAt (fun s ↦ bivariateNormalCDF s x y) (bivariateNormalPDF ρ x y) ρ := by
  set δ : ℝ := (1 - |ρ|) / 2 with hδ_def
  set R₀ : ℝ := (1 + |ρ|) / 2 with hR₀_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  have hR₀_lt : R₀ < 1 := by rw [hR₀_def]; linarith
  have hR₀_sq : 0 < 1 - R₀ ^ 2 := by rw [hR₀_def]; nlinarith [abs_nonneg ρ]
  set σ₀ : ℝ := √(1 - R₀ ^ 2)
  have hσ₀ : 0 < σ₀ := Real.sqrt_pos.2 hR₀_sq
  have hσ₀_sq : σ₀ ^ 2 = 1 - R₀ ^ 2 := Real.sq_sqrt hR₀_sq.le
  let F : ℝ → ℝ → ℝ := fun s t ↦
    gaussianPDFReal 0 1 t * cdf (gaussianReal 0 1) ((y - s * t) / √(1 - s ^ 2))
  let F' : ℝ → ℝ → ℝ := fun s t ↦ bivariateNormalPDF s t y * ((s * y - t) / (1 - s ^ 2))
  let bound : ℝ → ℝ := fun t ↦
    gaussianPDFReal 0 1 t * (√(2 * Real.pi))⁻¹ * ((|y| + |t|) / (σ₀ ^ 2 * σ₀))
  have hball_lt {s : ℝ} (hs : s ∈ Metric.ball ρ δ) : |s| < R₀ := by
    have hd : |s - ρ| < (1 - |ρ|) / 2 := by simpa [Real.dist_eq, hδ_def] using hs
    linarith [abs_sub_abs_le_abs_sub s ρ, hR₀_def]
  have hcdf_cont := continuous_cdf_gaussianReal_zero_one
  have hpdf_cont := continuous_gaussianPDFReal 0 1
  have hF_meas : ∀ᶠ s in 𝓝 ρ, AEStronglyMeasurable (F s) (volume.restrict (Set.Iic x)) :=
    Eventually.of_forall fun s ↦ Continuous.aestronglyMeasurable (by unfold F; fun_prop)
  have hF_int : IntegrableOn (F ρ) (Set.Iic x) :=
    (integrable_gaussianPDFReal 0 1).integrableOn.mono'
      (Continuous.aestronglyMeasurable (by unfold F; fun_prop))
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 t) (cdf_nonneg _ _))]
        exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 t) (cdf_le_one _ _))
  have hF'_meas : AEStronglyMeasurable (F' ρ) (volume.restrict (Set.Iic x)) :=
    Continuous.aestronglyMeasurable
      ((continuous_bivariateNormalPDF_left ρ y).mul (by fun_prop))
  have hdom : IntegrableOn bound (Set.Iic x) := by
    have hid : Integrable (fun t : ℝ ↦ ‖t‖) (gaussianReal 0 1) :=
      ((memLp_id_gaussianReal (μ := 0) (v := 1) 1).integrable le_rfl).norm
    have habs : Integrable (fun t : ℝ ↦ gaussianPDFReal 0 1 t * |t|) := by
      simpa [Real.norm_eq_abs] using
        (integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul one_ne_zero).1 hid
    have hsum : Integrable fun t : ℝ ↦
        (gaussianPDFReal 0 1 t * |y| + gaussianPDFReal 0 1 t * |t|) *
          ((√(2 * Real.pi))⁻¹ / (σ₀ ^ 2 * σ₀)) :=
      (((integrable_gaussianPDFReal 0 1).mul_const |y|).add habs).mul_const _
    refine (hsum.congr (ae_of_all _ fun t ↦ ?_)).integrableOn; dsimp [bound]; ring
  have hbound : ∀ᵐ t ∂volume.restrict (Set.Iic x), ∀ s ∈ Metric.ball ρ δ, ‖F' s t‖ ≤ bound t := by
    refine ae_of_all _ fun t s hs ↦ ?_
    have hs1 : |s| < 1 := (hball_lt hs).trans hR₀_lt
    have hs_lt_R0 : |s| < R₀ := hball_lt hs
    have hs_sq : σ₀ ^ 2 ≤ 1 - s ^ 2 := by
      rw [hσ₀_sq]; nlinarith [sq_abs s, sq_abs R₀, abs_nonneg s, abs_nonneg R₀]
    have hs_sqrt : σ₀ ≤ √(1 - s ^ 2) := by
      rw [← Real.sqrt_sq hσ₀.le]; exact Real.sqrt_le_sqrt hs_sq
    have h0pos : 0 < 1 - s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
    have hden_le : σ₀ ^ 2 * σ₀ ≤ (1 - s ^ 2) * √(1 - s ^ 2) :=
      mul_le_mul hs_sq hs_sqrt hσ₀.le h0pos.le
    have hnum_le : |s * y - t| ≤ |y| + |t| := by
      have hsy : |s * y| ≤ |y| := by
        rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg y) hs1.le
      linarith [abs_sub (s * y) t]
    have hpdf_le := bivariateNormalPDF_le_mul_std hs1 t y
    have h1 : ‖F' s t‖ = bivariateNormalPDF s t y * (|s * y - t| / (1 - s ^ 2)) := by
      change |bivariateNormalPDF s t y * ((s * y - t) / (1 - s ^ 2))| = _
      rw [abs_mul, abs_of_nonneg (bivariateNormalPDF_nonneg s t y),
        abs_div, abs_of_pos h0pos]
    have hσ0_den : 0 < σ₀ ^ 2 * σ₀ := by positivity
    have hsqrt_pos : 0 < √(1 - s ^ 2) := Real.sqrt_pos.2 h0pos
    have hpdf_nonneg := gaussianPDFReal_nonneg 0 1 t
    rw [h1]
    calc bivariateNormalPDF s t y * (|s * y - t| / (1 - s ^ 2))
        ≤ (gaussianPDFReal 0 1 t * (√(2 * Real.pi))⁻¹ / √(1 - s ^ 2)) *
            ((|y| + |t|) / (1 - s ^ 2)) :=
          mul_le_mul hpdf_le (div_le_div_of_nonneg_right hnum_le h0pos.le)
            (div_nonneg (abs_nonneg _) h0pos.le)
            (div_nonneg (mul_nonneg hpdf_nonneg (by positivity)) hsqrt_pos.le)
      _ = gaussianPDFReal 0 1 t * (√(2 * Real.pi))⁻¹ *
            ((|y| + |t|) / ((1 - s ^ 2) * √(1 - s ^ 2))) := by
          rw [div_mul_div_comm, mul_div_assoc]; ring_nf
      _ ≤ bound t := by
          dsimp [bound]
          exact mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by positivity) hσ0_den hden_le)
            (mul_nonneg hpdf_nonneg (by positivity))
  have hpt : ∀ᵐ t ∂volume.restrict (Set.Iic x), ∀ s ∈ Metric.ball ρ δ,
      HasDerivAt (fun u ↦ F u t) (F' s t) s := by
    refine ae_of_all _ fun t s hs ↦ ?_
    have hs1 : |s| < 1 := (hball_lt hs).trans hR₀_lt
    have hpos : 0 < 1 - s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
    refine (((hasDerivAt_cdf_gaussianReal 0 one_ne_zero _).comp s
      (hasDerivAt_condArg hs1 y t)).const_mul (gaussianPDFReal 0 1 t)).congr_deriv ?_
    dsimp [F']; rw [bivariateNormalPDF_eq_mul_std hs1 t y]
    have hsqrt0 : √(1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    field_simp
  have hleib := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds ρ hδ) hF_meas hF_int hF'_meas hbound hdom hpt).2
  have heval : ∫ t in Set.Iic x, F' ρ t = bivariateNormalPDF ρ x y := by
    have hpos : 0 < 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
    have ht_deriv (t : ℝ) : HasDerivAt (fun u ↦ bivariateNormalPDF ρ u y) (F' ρ t) t := by
      have hexp : HasDerivAt (fun u ↦ -(u ^ 2 - 2 * ρ * u * y + y ^ 2) / (2 * (1 - ρ ^ 2)))
          ((ρ * y - t) / (1 - ρ ^ 2)) t := by
        refine (((((hasDerivAt_pow 2 t).sub
          (((hasDerivAt_id' t).const_mul (2 * ρ)).mul_const y)).add_const
          (y ^ 2)).neg).div_const (2 * (1 - ρ ^ 2))).congr_deriv ?_
        field_simp; ring
      have hexp' := (hexp.exp.const_mul (2 * Real.pi * √(1 - ρ ^ 2))⁻¹).congr_deriv (by
        have h' : (2 * Real.pi * √(1 - ρ ^ 2))⁻¹ *
            (Real.exp (-(t ^ 2 - 2 * ρ * t * y + y ^ 2) / (2 * (1 - ρ ^ 2))) *
              ((ρ * y - t) / (1 - ρ ^ 2))) = F' ρ t := by
          dsimp [F']; rw [bivariateNormalPDF_def]; ring
        exact h')
      simpa only [← bivariateNormalPDF_def] using hexp'
    have ht_int : IntegrableOn (F' ρ) (Set.Iic x) :=
      hdom.mono' hF'_meas (hbound.mono fun t ht ↦ ht ρ (Metric.mem_ball_self hδ))
    have ht_bot : Tendsto (fun u ↦ bivariateNormalPDF ρ u y) atBot (𝓝 0) := by
      have hsq : Tendsto (fun u : ℝ ↦ u ^ 2 / 2) atBot atTop :=
        (((tendsto_pow_atTop two_ne_zero).comp tendsto_neg_atBot_atTop).atTop_div_const
          two_pos).congr fun u ↦ by simp
      have hφ : Tendsto (gaussianPDFReal 0 1) atBot (𝓝 0) := by
        have h0 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq).const_mul (√(2 * Real.pi))⁻¹
        rw [mul_zero] at h0
        exact h0.congr fun u ↦ (gaussianPDFReal_zero_one u).symm
      exact squeeze_zero (fun u ↦ bivariateNormalPDF_nonneg ρ u y)
        (fun u ↦ bivariateNormalPDF_le_mul_std hρ u y)
        (by simpa using (hφ.mul_const (√(2 * Real.pi))⁻¹).div_const √(1 - ρ ^ 2))
    rw [integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ ↦ ht_deriv t) ht_int ht_bot, sub_zero]
  rw [← heval]
  exact hleib.congr_of_eventuallyEq <| by
    filter_upwards [Metric.ball_mem_nhds ρ hδ] with s hs
    exact bivariateNormalCDF_eq_integral_cdf ((hball_lt hs).trans hR₀_lt) x y

theorem deriv_bivariateNormalCDF_corr {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    deriv (fun s ↦ bivariateNormalCDF s x y) ρ = bivariateNormalPDF ρ x y :=
  (hasDerivAt_bivariateNormalCDF_corr hρ x y).deriv

private theorem tendsto_bivariateNormalCDF_corr_one (x y : ℝ) :
    Tendsto (fun s ↦ bivariateNormalCDF s x y) (𝓝[<] 1) (𝓝 (bivariateNormalCDF 1 x y)) := by
  let F : ℝ → ℝ → ℝ := fun s t ↦
    gaussianPDFReal 0 1 t * cdf (gaussianReal 0 1) ((y - s * t) / √(1 - s ^ 2))
  let f : ℝ → ℝ := fun t ↦ gaussianPDFReal 0 1 t * if t < y then 1 else 0
  have hcdf_cont := continuous_cdf_gaussianReal_zero_one
  have hpdf_cont := continuous_gaussianPDFReal 0 1
  have hIoo : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
  have hF_meas : ∀ᶠ s in 𝓝[<] (1 : ℝ),
      AEStronglyMeasurable (F s) (volume.restrict (Set.Iic x)) :=
    Eventually.of_forall fun s ↦ Continuous.aestronglyMeasurable (by unfold F; fun_prop)
  have hbound : ∀ᶠ s in 𝓝[<] (1 : ℝ), ∀ᵐ t ∂volume.restrict (Set.Iic x),
      ‖F s t‖ ≤ gaussianPDFReal 0 1 t :=
    Eventually.of_forall fun s ↦ ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (gaussianPDFReal_nonneg 0 1 t) (cdf_nonneg _ _))]
      exact mul_le_of_le_one_right (gaussianPDFReal_nonneg 0 1 t) (cdf_le_one _ _)
  have hinv : Tendsto (fun s : ℝ ↦ (√(1 - s ^ 2))⁻¹) (𝓝[<] 1) atTop := by
    refine Tendsto.inv_tendsto_nhdsGT_zero <| tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : Continuous fun s : ℝ ↦ √(1 - s ^ 2) := by fun_prop
      simpa using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [hIoo] with s hs
      exact Real.sqrt_pos.2 (by nlinarith [hs.1, hs.2])
  have hlim : ∀ᵐ t ∂volume.restrict (Set.Iic x), Tendsto (fun s ↦ F s t) (𝓝[<] 1) (𝓝 (f t)) := by
    filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton y))] with t hty
    have hnum : Tendsto (fun s : ℝ ↦ y - s * t) (𝓝[<] 1) (𝓝 (y - t)) := by
      have hc : Continuous fun s : ℝ ↦ y - s * t := by fun_prop
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    rcases lt_or_gt_of_ne hty with hlt | hgt
    · have htop : Tendsto (fun s : ℝ ↦ (y - s * t) / √(1 - s ^ 2)) (𝓝[<] 1) atTop := by
        simpa [div_eq_mul_inv] using Filter.Tendsto.pos_mul_atTop (sub_pos.2 hlt) hnum hinv
      simpa [F, f, hlt] using
        ((tendsto_cdf_atTop (gaussianReal 0 1)).comp htop).const_mul (gaussianPDFReal 0 1 t)
    · have hbot : Tendsto (fun s : ℝ ↦ (y - s * t) / √(1 - s ^ 2)) (𝓝[<] 1) atBot := by
        simpa [div_eq_mul_inv] using Filter.Tendsto.neg_mul_atTop (sub_neg.2 hgt) hnum hinv
      simpa [F, f, not_lt.2 hgt.le] using
        ((tendsto_cdf_atBot (gaussianReal 0 1)).comp hbot).const_mul (gaussianPDFReal 0 1 t)
  have hdct := tendsto_integral_filter_of_dominated_convergence
    (gaussianPDFReal 0 1) hF_meas hbound (integrable_gaussianPDFReal 0 1).integrableOn hlim
  have hf_int : ∫ t in Set.Iic x, f t = bivariateNormalCDF 1 x y := by
    have hae : f =ᵐ[volume.restrict (Set.Iic x)] (Set.Iic y).indicator (gaussianPDFReal 0 1) := by
      filter_upwards [ae_restrict_of_ae (compl_mem_ae_iff.2 (measure_singleton y))] with t hty
      by_cases ht : t ∈ Set.Iic y
      · simp [f, Set.indicator_of_mem ht, lt_of_le_of_ne ht hty]
      · simp [f, Set.indicator_of_notMem ht, not_lt.2 (le_of_not_ge ht)]
    have hmin : Set.Iic y ∩ Set.Iic x = Set.Iic (min x y) := by ext t; simp [and_comm]
    rw [integral_congr_ae hae, integral_indicator measurableSet_Iic, Measure.restrict_restrict
      measurableSet_Iic, hmin, ← ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic
      fun t _ ↦ gaussianPDFReal_nonneg 0 1 t), ← gaussianReal_apply_eq_integral 0 one_ne_zero,
      ← measureReal_def, ← cdf_eq_real, (monotone_cdf (gaussianReal 0 1)).map_min,
      bivariateNormalCDF_one]
  rw [← hf_int]
  exact hdct.congr' <| by
    filter_upwards [hIoo] with s hs
    exact (bivariateNormalCDF_eq_integral_cdf (abs_lt.2 hs) x y).symm

/-- Continuity of $\varrho \mapsto \Phi_\varrho^2(x, y)$ on $[-1, 1]$. -/
theorem continuousOn_bivariateNormalCDF_corr (x y : ℝ) :
    ContinuousOn (fun s ↦ bivariateNormalCDF s x y) (Set.Icc (-1) 1) := by
  intro ρ hρ
  rcases eq_or_lt_of_le hρ.1 with rfl | hgt
  · have hneg_lim : Tendsto (fun s : ℝ ↦ -s) (𝓝[>] (-1 : ℝ)) (𝓝[<] 1) :=
      tendsto_nhdsWithin_iff.2
        ⟨by simpa using (continuous_neg.tendsto (-1 : ℝ)).mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with s hs; simp at hs ⊢; linarith⟩
    have h1 : Tendsto (fun s ↦ bivariateNormalCDF s x y) (𝓝[>] (-1))
        (𝓝 (cdf (gaussianReal 0 1) x - bivariateNormalCDF 1 x (-y))) :=
      ((tendsto_const_nhds (x := cdf (gaussianReal 0 1) x)).sub
        ((tendsto_bivariateNormalCDF_corr_one x (-y)).comp hneg_lim)).congr' <| by
          filter_upwards [Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)] with s hs
          have key := bivariateNormalCDF_add_neg_corr_neg_right (abs_lt.2 hs).le x y
          dsimp; linarith
    have hval : cdf (gaussianReal 0 1) x - bivariateNormalCDF 1 x (-y) =
        bivariateNormalCDF (-1) x y := by
      rw [bivariateNormalCDF_one, bivariateNormalCDF_neg_one, cdf_gaussianReal_zero_one_neg]
      rcases le_total (cdf (gaussianReal 0 1) x) (1 - cdf (gaussianReal 0 1) y) with hle | hge
      · rw [min_eq_left hle, max_eq_right (by linarith)]; ring
      · rw [min_eq_right hge, max_eq_left (by linarith)]; ring
    rw [hval] at h1
    exact (continuousWithinAt_Ioi_iff_Ici.1 h1).mono Icc_subset_Ici_self
  · rcases eq_or_lt_of_le hρ.2 with rfl | hlt
    · exact (continuousWithinAt_Iio_iff_Iic.1 (tendsto_bivariateNormalCDF_corr_one x y)).mono
        Icc_subset_Iic_self
    · exact (hasDerivAt_bivariateNormalCDF_corr (abs_lt.2 ⟨hgt, hlt⟩) x y)
        |>.continuousAt.continuousWithinAt

theorem intervalIntegrable_bivariateNormalPDF_corr {a b : ℝ}
    (ha : a ∈ Set.Icc (-1) 1) (hb : b ∈ Set.Icc (-1) 1) (x y : ℝ) :
    IntervalIntegrable (fun s ↦ bivariateNormalPDF s x y) volume a b := by
  have hsub : Set.uIcc a b ⊆ Set.Icc (-1) 1 :=
    Icc_subset_Icc (by simp [ha.1, hb.1]) (by simp [ha.2, hb.2])
  have hsub' : Set.Ioo (min a b) (max a b) ⊆ Set.Ioo (-1) 1 := fun s hs ↦
    ⟨lt_of_le_of_lt (le_min ha.1 hb.1) hs.1, lt_of_lt_of_le hs.2 (max_le ha.2 hb.2)⟩
  exact intervalIntegral.intervalIntegrable_deriv_of_nonneg
    ((continuousOn_bivariateNormalCDF_corr x y).mono hsub)
    (fun s hs ↦ hasDerivAt_bivariateNormalCDF_corr (abs_lt.2 (hsub' hs)) x y)
    (fun s _ ↦ bivariateNormalPDF_nonneg s x y)

/-- First correlation-integral representation
$\Phi_\varrho^2(x, y) = \Phi(x)\,\Phi(y) + \int_0^\varrho \varphi_s^2(x, y)\,\mathrm{d}s$ for
$|\varrho| \le 1$. -/
theorem bivariateNormalCDF_eq_add_intervalIntegral_pdf {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : ℝ) :
    bivariateNormalCDF ρ x y = cdf (gaussianReal 0 1) x * cdf (gaussianReal 0 1) y +
      ∫ s in (0 : ℝ)..ρ, bivariateNormalPDF s x y := by
  have h0 : (0 : ℝ) ∈ Set.Icc (-1) 1 := by norm_num
  have hρ' : ρ ∈ Set.Icc (-1) 1 := abs_le.1 hρ
  have hsub : Set.uIcc 0 ρ ⊆ Set.Icc (-1) 1 :=
    Icc_subset_Icc (by simp [hρ'.1]) (by simp [hρ'.2])
  have hftc : ∫ s in (0 : ℝ)..ρ, bivariateNormalPDF s x y =
      bivariateNormalCDF ρ x y - bivariateNormalCDF 0 x y := by
    rcases le_total 0 ρ with hle | hge
    · exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle
        ((continuousOn_bivariateNormalCDF_corr x y).mono (by simpa [uIcc_of_le hle] using hsub))
        (fun s hs ↦ hasDerivAt_bivariateNormalCDF_corr
          (abs_lt.2 ⟨by linarith [hs.1], lt_of_lt_of_le hs.2 hρ'.2⟩) x y)
        (intervalIntegrable_bivariateNormalPDF_corr h0 hρ' x y)
    · rw [intervalIntegral.integral_symm, intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hge
        ((continuousOn_bivariateNormalCDF_corr x y).mono (by simpa [uIcc_of_ge hge] using hsub))
        (fun s hs ↦ hasDerivAt_bivariateNormalCDF_corr
          (abs_lt.2 ⟨lt_of_le_of_lt hρ'.1 hs.1, by linarith [hs.2]⟩) x y)
        (intervalIntegrable_bivariateNormalPDF_corr hρ' h0 x y), neg_sub]
  rw [hftc, bivariateNormalCDF_zero]; ring

/-- Second correlation-integral representation
$\Phi_\varrho^2(x, y) = \min\{\Phi(x), \Phi(y)\} - \int_\varrho^1 \varphi_s^2(x, y)\,\mathrm{d}s$
for $|\varrho| \le 1$. -/
theorem bivariateNormalCDF_eq_min_sub_integral_Ioc_pdf {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : ℝ) :
    bivariateNormalCDF ρ x y = min (cdf (gaussianReal 0 1) x) (cdf (gaussianReal 0 1) y) -
      ∫ s in Set.Ioc ρ 1, bivariateNormalPDF s x y := by
  have hρ' : ρ ∈ Set.Icc (-1) 1 := abs_le.1 hρ
  rw [← intervalIntegral.integral_of_le hρ'.2,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ'.2
      ((continuousOn_bivariateNormalCDF_corr x y).mono (Icc_subset_Icc hρ'.1 le_rfl))
      (fun s hs ↦ hasDerivAt_bivariateNormalCDF_corr
        (abs_lt.2 ⟨lt_of_le_of_lt hρ'.1 hs.1, hs.2⟩) x y)
      (intervalIntegrable_bivariateNormalPDF_corr hρ' (by norm_num) x y),
    bivariateNormalCDF_one]; ring

/-- Third correlation-integral representation
$\Phi_\varrho^2(x, y) = \max\{\Phi(x) + \Phi(y) - 1, 0\} +
\int_{-1}^\varrho \varphi_s^2(x, y)\,\mathrm{d}s$ for $|\varrho| \le 1$. -/
theorem bivariateNormalCDF_eq_max_add_integral_Ioc_pdf {ρ : ℝ} (hρ : |ρ| ≤ 1) (x y : ℝ) :
    bivariateNormalCDF ρ x y = max (cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y - 1) 0 +
      ∫ s in Set.Ioc (-1) ρ, bivariateNormalPDF s x y := by
  have hρ' : ρ ∈ Set.Icc (-1) 1 := abs_le.1 hρ
  rw [← intervalIntegral.integral_of_le hρ'.1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ'.1
      ((continuousOn_bivariateNormalCDF_corr x y).mono (Icc_subset_Icc le_rfl hρ'.2))
      (fun s hs ↦ hasDerivAt_bivariateNormalCDF_corr
        (abs_lt.2 ⟨hs.1, lt_of_lt_of_le hs.2 hρ'.2⟩) x y)
      (intervalIntegrable_bivariateNormalPDF_corr (by norm_num) hρ' x y),
    bivariateNormalCDF_neg_one]; ring

/-! ### Reductions to Owen's $T$ function and single-argument $\Phi_\varrho^2(h, 0)$ -/

/-- Owen's two-term reduction of $\Phi_\varrho^2(x, y)$ for $|\varrho| < 1$, $x \ne 0$, and
$y \ne 0$. -/
theorem bivariateNormalCDF_eq_owensT_sub {ρ x y : ℝ} (hρ : |ρ| < 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    bivariateNormalCDF ρ x y =
      1 / 2 * (cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y) -
        Real.owensT x (auxSlopeX ρ x y) - Real.owensT y (auxSlopeY ρ x y) - quadrantBeta x y := by
  set F : ℝ → ℝ := fun s ↦ bivariateNormalCDF s x y -
    (1 / 2 * (cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y) -
      Real.owensT x ((y - s * x) / (x * √(1 - s ^ 2))) -
      Real.owensT y ((x - s * y) / (y * √(1 - s ^ 2))) - quadrantBeta x y)
  have hslope {u v s : ℝ} (hu : u ≠ 0) (hs : |s| < 1) :
      HasDerivAt (fun w ↦ (v - w * u) / (u * √(1 - w ^ 2)))
        ((s * v - u) / (u * (1 - s ^ 2) * √(1 - s ^ 2))) s := by
    refine ((hasDerivAt_condArg hs v u).div_const u).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by dsimp; ring) |>.congr_deriv ?_
    have h1 : 0 < 1 - s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
    have hpos := h1.ne'
    have hs0 := (Real.sqrt_pos.2 h1).ne'
    field_simp
  have hF' {s : ℝ} (hs : s ∈ Set.Ioo (-1) 1) : HasDerivAt F 0 s := by
    have hs' : |s| < 1 := abs_lt.2 hs
    have hpos : 0 < 1 - s ^ 2 := by nlinarith [sq_abs s, abs_nonneg s]
    have hD := quad_pos_of_abs_lt_one hs' (y := y) (Or.inl hx)
    have h1 := hasDerivAt_bivariateNormalCDF_corr hs' x y
    have h2 := (Real.hasDerivAt_owensT_right x ((y - s * x) / (x * √(1 - s ^ 2)))).comp s
      (hslope hx hs')
    have h3 := (Real.hasDerivAt_owensT_right y ((x - s * y) / (y * √(1 - s ^ 2)))).comp s
      (hslope hy hs')
    have hqx : 1 + ((y - s * x) / (x * √(1 - s ^ 2))) ^ 2 =
        (x ^ 2 - 2 * s * x * y + y ^ 2) / (x ^ 2 * (1 - s ^ 2)) := by
      rw [← auxSlopeX_of_abs_lt_one hs', one_add_auxSlopeX_sq hs' hx]
    have hqy : 1 + ((x - s * y) / (y * √(1 - s ^ 2))) ^ 2 =
        (x ^ 2 - 2 * s * x * y + y ^ 2) / (y ^ 2 * (1 - s ^ 2)) := by
      rw [← auxSlopeY_of_abs_lt_one hs', one_add_auxSlopeY_sq hs' hy]
    have hexp_x : -x ^ 2 * (1 + ((y - s * x) / (x * √(1 - s ^ 2))) ^ 2) / 2 =
        -(x ^ 2 - 2 * s * x * y + y ^ 2) / (2 * (1 - s ^ 2)) := by
      rw [hqx]; have := hpos.ne'; field_simp
    have hexp_y : -y ^ 2 * (1 + ((x - s * y) / (y * √(1 - s ^ 2))) ^ 2) / 2 =
        -(x ^ 2 - 2 * s * x * y + y ^ 2) / (2 * (1 - s ^ 2)) := by
      rw [hqy]; have := hpos.ne'; field_simp
    refine (h1.sub (((((hasDerivAt_const s (1 / 2 * (cdf (gaussianReal 0 1) x +
      cdf (gaussianReal 0 1) y))).sub h2).sub h3).sub_const
      (quadrantBeta x y)))).congr_deriv ?_
    rw [hexp_x, hexp_y, hqx, hqy, bivariateNormalPDF_def]
    set E := Real.exp (-(x ^ 2 - 2 * s * x * y + y ^ 2) / (2 * (1 - s ^ 2)))
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hs0 : √(1 - s ^ 2) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    have hD0 : x ^ 2 - 2 * s * x * y + y ^ 2 ≠ 0 := hD.ne'
    have hpos0 : 1 - s ^ 2 ≠ 0 := hpos.ne'
    have hxy0 : x * y ≠ 0 := mul_ne_zero hx hy
    have hterm_x : E / (2 * Real.pi * ((x ^ 2 - 2 * s * x * y + y ^ 2) / (x ^ 2 * (1 - s ^ 2)))) *
        ((s * y - x) / (x * (1 - s ^ 2) * √(1 - s ^ 2))) =
        E * x * (s * y - x) / (2 * Real.pi * √(1 - s ^ 2) * (x ^ 2 - 2 * s * x * y + y ^ 2)) := by
      field_simp
    have hterm_y : E / (2 * Real.pi * ((x ^ 2 - 2 * s * x * y + y ^ 2) / (y ^ 2 * (1 - s ^ 2)))) *
        ((s * x - y) / (y * (1 - s ^ 2) * √(1 - s ^ 2))) =
        E * y * (s * x - y) / (2 * Real.pi * √(1 - s ^ 2) * (x ^ 2 - 2 * s * x * y + y ^ 2)) := by
      field_simp
    rw [hterm_x, hterm_y]
    have hden_ne : 2 * Real.pi * √(1 - s ^ 2) * (x ^ 2 - 2 * s * x * y + y ^ 2) ≠ 0 := by positivity
    rw [zero_sub]
    calc (2 * Real.pi * √(1 - s ^ 2))⁻¹ * E -
            (-(E * x * (s * y - x) /
                (2 * Real.pi * √(1 - s ^ 2) * (x ^ 2 - 2 * s * x * y + y ^ 2))) -
              E * y * (s * x - y) /
                (2 * Real.pi * √(1 - s ^ 2) * (x ^ 2 - 2 * s * x * y + y ^ 2)))
        = E * (x ^ 2 - 2 * s * x * y + y ^ 2) /
              (2 * Real.pi * √(1 - s ^ 2) * (x ^ 2 - 2 * s * x * y + y ^ 2)) +
            E * x * (s * y - x) /
              (2 * Real.pi * √(1 - s ^ 2) * (x ^ 2 - 2 * s * x * y + y ^ 2)) +
            E * y * (s * x - y) /
              (2 * Real.pi * √(1 - s ^ 2) * (x ^ 2 - 2 * s * x * y + y ^ 2)) := by
          rw [mul_div_mul_right E (2 * Real.pi * √(1 - s ^ 2)) hD0, div_eq_inv_mul]
          ring
      _ = (E * (x ^ 2 - 2 * s * x * y + y ^ 2) + E * x * (s * y - x) + E * y * (s * x - y)) /
            (2 * Real.pi * √(1 - s ^ 2) * (x ^ 2 - 2 * s * x * y + y ^ 2)) := by ring
      _ = 0 := by
          have hzero : E * (x ^ 2 - 2 * s * x * y + y ^ 2) +
              E * x * (s * y - x) + E * y * (s * x - y) = 0 := by ring
          rw [hzero, zero_div]
  have hconst : F ρ = F 0 := by
    have hsub : Set.uIcc 0 ρ ⊆ Set.Ioo (-1) 1 := fun s hs ↦ by
      have hρ' := abs_lt.1 hρ
      rcases le_total 0 ρ with hle | hge
      · rw [uIcc_of_le hle] at hs; exact ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 hρ'.2⟩
      · rw [uIcc_of_ge hge] at hs; exact ⟨lt_of_lt_of_le hρ'.1 hs.1, by linarith [hs.2]⟩
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := ρ)
      (fun s hs ↦ hF' (hsub hs)) intervalIntegrable_const
    simp at hint; linarith
  have hF0 : F 0 = 0 := by
    have hkey := owensT_add_owensT_inv x (div_ne_zero hy hx)
    rw [div_mul_cancel₀ y hx, one_div_div y x, ← quadrantBeta_eq_signBeta_div hx hy] at hkey
    simp only [F, zero_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      Real.sqrt_one, mul_one, bivariateNormalCDF_zero]
    linarith
  have hres : F ρ = 0 := hconst.trans hF0
  dsimp only [F] at hres; rw [auxSlopeX_of_abs_lt_one hρ, auxSlopeY_of_abs_lt_one hρ]; linarith

private theorem bivariateNormalCDF_one_zero (u : ℝ) :
    bivariateNormalCDF 1 u 0 = if u ≤ 0 then cdf (gaussianReal 0 1) u else 1 / 2 := by
  rw [bivariateNormalCDF_one, cdf_gaussianReal_self 0 one_ne_zero]; split_ifs with hu
  · exact min_eq_left (by simpa using monotone_cdf (gaussianReal 0 1) hu)
  · exact min_eq_right (by simpa using monotone_cdf (gaussianReal 0 1) (le_of_not_ge hu))

private theorem bivariateNormalCDF_neg_one_zero (u : ℝ) :
    bivariateNormalCDF (-1) u 0 = if 0 ≤ u then cdf (gaussianReal 0 1) u - 1 / 2 else 0 := by
  rw [bivariateNormalCDF_neg_one, cdf_gaussianReal_self 0 one_ne_zero]; split_ifs with hu
  · have hge : 0 ≤ cdf (gaussianReal 0 1) u + 1 / 2 - 1 := by
      have := monotone_cdf (gaussianReal 0 1) hu
      simp only [cdf_gaussianReal_self 0 one_ne_zero] at this; linarith
    rw [max_eq_left hge]; ring
  · have hle : cdf (gaussianReal 0 1) u + 1 / 2 - 1 ≤ 0 := by
      have := monotone_cdf (gaussianReal 0 1) (le_of_not_ge hu)
      simp only [cdf_gaussianReal_self 0 one_ne_zero] at this; linarith
    exact max_eq_right hle

private theorem bivariateNormalCDF_one_eq_auxCorr {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    bivariateNormalCDF 1 x y = bivariateNormalCDF (auxCorrX 1 x y) x 0 +
      bivariateNormalCDF (auxCorrY 1 x y) y 0 - quadrantBeta x y := by
  have hlt_case {u v : ℝ} (hu : u ≠ 0) (hv : v ≠ 0) (huv : u < v) :
      bivariateNormalCDF 1 u v = bivariateNormalCDF (auxCorrX 1 u v) u 0 +
        bivariateNormalCDF (auxCorrY 1 u v) v 0 - quadrantBeta u v := by
    have hguard : ¬(|(1 : ℝ)| = 1 ∧ u ≠ 0 ∧ u - v * sgn 1 = 0) := by
      simp [sgn_of_pos one_pos, sub_ne_zero.2 huv.ne]
    have hsq : u ^ 2 - 2 * 1 * u * v + v ^ 2 = (v - u) ^ 2 := by ring
    have hv_sub : 0 < v - u := sub_pos.2 huv
    have hcx : auxCorrX 1 u v = -sgn u := by
      rw [auxCorrX_def, ite_eq_right hguard, hsq, Real.sqrt_sq hv_sub.le]
      have := hv_sub.ne'; field_simp; ring
    have hcy : auxCorrY 1 u v = sgn v := by
      rw [auxCorrY_def, ite_eq_right hguard, hsq, Real.sqrt_sq hv_sub.le]
      have := hv_sub.ne'; field_simp
    rw [hcx, hcy, bivariateNormalCDF_one, min_eq_left (monotone_cdf (gaussianReal 0 1) huv.le)]
    rcases lt_or_gt_of_ne hu with hu' | hu' <;> rcases lt_or_gt_of_ne hv with hv' | hv'
    · rw [sgn_of_neg hu', neg_neg, sgn_of_neg hv', bivariateNormalCDF_one_zero,
        bivariateNormalCDF_neg_one_zero, ite_eq_left hu'.le, ite_eq_right (not_le.2 hv'),
        quadrantBeta_def, ite_eq_left (Or.inl (mul_pos_of_neg_of_neg hu' hv'))]; ring
    · have hmul : u * v < 0 := mul_neg_of_neg_of_pos hu' hv'
      rw [sgn_of_neg hu', neg_neg, sgn_of_pos hv', bivariateNormalCDF_one_zero,
        bivariateNormalCDF_one_zero, ite_eq_left hu'.le, ite_eq_right (not_le.2 hv'),
        quadrantBeta_def, ite_eq_right (by simp [not_lt.2 hmul.le, hmul.ne])]; ring
    · linarith
    · rw [sgn_of_pos hu', sgn_of_pos hv', bivariateNormalCDF_neg_one_zero,
        bivariateNormalCDF_one_zero, ite_eq_left hu'.le, ite_eq_right (not_le.2 hv'),
        quadrantBeta_def, ite_eq_left (Or.inl (mul_pos hu' hv'))]; ring
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact hlt_case hx hy hlt
  · have hdiag : |(1 : ℝ)| = 1 ∧ x ≠ 0 ∧ x - x * sgn 1 = 0 := by simp [hx, sgn_of_pos one_pos]
    rw [auxCorrX_def, ite_eq_left hdiag, auxCorrY_def, ite_eq_left hdiag, bivariateNormalCDF_one,
      min_self, bivariateNormalCDF_zero, cdf_gaussianReal_self 0 one_ne_zero, quadrantBeta_def,
      ite_eq_left (Or.inl (mul_self_pos.2 hx))]; ring
  · rw [bivariateNormalCDF_comm (by norm_num) x y, hlt_case hy hx hgt,
      auxCorrY_eq_auxCorrX_swap 1 y x, ← auxCorrY_eq_auxCorrX_swap 1 x y, quadrantBeta_comm]; ring

/-- Reduction of $\Phi_\varrho^2(x, y)$ to $\Phi_{\varrho_x}^2(x, 0) + \Phi_{\varrho_y}^2(y, 0) -
\beta(x, y)$ for all $\varrho \in [-1, 1]$ and all $x, y \in \mathbb{R}$. -/
theorem bivariateNormalCDF_eq_auxCorr {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1) 1) (x y : ℝ) :
    bivariateNormalCDF ρ x y =
      if x = 0 ∧ y = 0 then 1 / 4 + Real.arcsin ρ / (2 * Real.pi)
      else bivariateNormalCDF (auxCorrX ρ x y) x 0 +
        bivariateNormalCDF (auxCorrY ρ x y) y 0 - quadrantBeta x y := by
  have habs : |ρ| ≤ 1 := abs_le.2 hρ
  by_cases h00 : x = 0 ∧ y = 0
  · rcases h00 with ⟨rfl, rfl⟩; simp [bivariateNormalCDF_zero_zero habs]
  rw [ite_eq_right h00]
  have haxis {u : ℝ} (hu : u ≠ 0) : bivariateNormalCDF ρ 0 u =
      bivariateNormalCDF (auxCorrX ρ 0 u) 0 0 +
        bivariateNormalCDF (auxCorrY ρ 0 u) u 0 - quadrantBeta 0 u := by
    have huabs : |u| ≠ 0 := abs_ne_zero.2 hu
    have hsq : (0 : ℝ) ^ 2 - 2 * ρ * 0 * u + u ^ 2 = u ^ 2 := by ring
    have hcx : auxCorrX ρ 0 u = -sgn u := by
      rw [auxCorrX_def, ite_eq_right (by simp), hsq, Real.sqrt_sq_eq_abs]
      simp only [mul_zero, zero_sub, sgn_zero, mul_one]
      rw [div_eq_iff huabs, neg_mul, sgn_mul_abs]
    have hcy : auxCorrY ρ 0 u = ρ := by
      rw [auxCorrY_def, ite_eq_right (by simp), hsq, Real.sqrt_sq_eq_abs, sub_zero,
        mul_assoc, self_mul_sgn, mul_div_cancel_right₀ ρ huabs]
    rw [hcx, hcy, quadrantBeta_zero_left, bivariateNormalCDF_comm habs 0 u]
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · rw [sgn_of_neg hlt, neg_neg, signBeta_of_neg hlt, bivariateNormalCDF_one_zero,
        ite_eq_left le_rfl, cdf_gaussianReal_self 0 one_ne_zero]; ring
    · rw [sgn_of_pos hgt, signBeta_of_nonneg hgt.le, bivariateNormalCDF_neg_one_zero,
        ite_eq_left le_rfl, cdf_gaussianReal_self 0 one_ne_zero]; ring
  by_cases hx : x = 0
  · subst hx; exact haxis fun hy ↦ h00 ⟨rfl, hy⟩
  by_cases hy : y = 0
  · subst hy
    rw [bivariateNormalCDF_comm habs x 0, haxis hx, auxCorrY_eq_auxCorrX_swap ρ 0 x,
      ← auxCorrY_eq_auxCorrX_swap ρ x 0, quadrantBeta_comm]; ring
  rcases lt_or_eq_of_le habs with hlt | heq
  · rw [bivariateNormalCDF_zero_right_eq_owensT (abs_auxCorrX_lt_one hlt hx y),
      bivariateNormalCDF_zero_right_eq_owensT (abs_auxCorrY_lt_one hlt hy x),
      corrToSlope_auxCorrX hlt hx, corrToSlope_auxCorrY hlt hy, Real.owensT_neg_right,
      Real.owensT_neg_right, bivariateNormalCDF_eq_owensT_sub hlt hx hy]; ring
  · rcases (abs_eq (zero_le_one' ℝ)).1 heq with rfl | rfl
    · exact bivariateNormalCDF_one_eq_auxCorr hx hy
    · have hdiag : (|(-1 : ℝ)| = 1 ∧ x ≠ 0 ∧ x - y * sgn (-1) = 0) ↔
          (|(1 : ℝ)| = 1 ∧ x ≠ 0 ∧ x - (-y) * sgn 1 = 0) := by
        simp [sgn_of_neg (by norm_num : (-1 : ℝ) < 0), sgn_of_pos one_pos, sub_neg_eq_add]
      have hq : x ^ 2 - 2 * (-1) * x * y + y ^ 2 = x ^ 2 - 2 * 1 * x * (-y) + (-y) ^ 2 := by ring
      have hcx : auxCorrX (-1) x y = -auxCorrX 1 x (-y) := by
        simp only [auxCorrX_def, hdiag, hq]; split_ifs
        · norm_num
        · ring
      have hcy : auxCorrY (-1) x y = -auxCorrY 1 x (-y) := by
        simp only [auxCorrY_def, hdiag, hq, sgn_neg_of_ne_zero hy]; split_ifs
        · norm_num
        · ring
      have h1 := bivariateNormalCDF_one_eq_auxCorr hx (neg_ne_zero.2 hy)
      have h2 := bivariateNormalCDF_add_neg_corr_neg_right (by norm_num : |(1 : ℝ)| ≤ 1) x (-y)
      have h3 := bivariateNormalCDF_neg_corr_zero_right
        (abs_auxCorrX_le_one (by norm_num : |(1 : ℝ)| ≤ 1) x (-y)) x
      have h4 := bivariateNormalCDF_neg_corr_neg_left_zero
        (abs_auxCorrY_le_one (by norm_num : |(1 : ℝ)| ≤ 1) x (-y)) (-y)
      rw [neg_neg] at h2 h4
      rw [hcx, hcy, h3, h4]
      linarith [quadrantBeta_add_neg_right hx hy]

private theorem bivariateNormalCDF_auxCorrX_eq_owensTEReal {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1) 1)
    {x y : ℝ} (h00 : ¬(x = 0 ∧ y = 0)) :
    bivariateNormalCDF (auxCorrX ρ x y) x 0 =
      1 / 2 * cdf (gaussianReal 0 1) x - owensTEReal x (auxSlopeXEReal ρ x y) := by
  by_cases hdiag : |ρ| = 1 ∧ x ≠ 0 ∧ x - y * sgn ρ = 0
  · rw [auxCorrX_def, ite_eq_left hdiag, auxSlopeXEReal_def, ite_eq_left hdiag,
      bivariateNormalCDF_zero, cdf_gaussianReal_self 0 one_ne_zero,
      show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, owensTEReal_coe, Real.owensT_zero_right]; ring
  by_cases hden : x * √(1 - ρ ^ 2) = 0
  · have hcases : x = 0 ∨ |ρ| = 1 := by
      rcases mul_eq_zero.1 hden with hx0 | hs0
      · exact Or.inl hx0
      · right
        have hnonneg : 0 ≤ 1 - ρ ^ 2 := by
          have := hρ.1; have := hρ.2; nlinarith
        have hsq0 := (Real.sqrt_eq_zero hnonneg).1 hs0
        rcases sq_eq_one_iff.1 (by linarith : ρ ^ 2 = 1) with rfl | rfl <;> norm_num
    set t := (y - ρ * x) * sgn x
    have ht_ne : t ≠ 0 := by
      refine mul_ne_zero ?_ (sgn_ne_zero x)
      rcases hcases with rfl | habs1
      · simpa using fun hy ↦ h00 ⟨rfl, hy⟩
      · intro hsub
        have hx0 : x ≠ 0 := fun hx0 ↦ h00 ⟨hx0, by subst hx0; simpa using hsub⟩
        apply hdiag; refine ⟨habs1, hx0, ?_⟩
        rcases (abs_eq (zero_le_one' ℝ)).1 habs1 with rfl | rfl
        · simp [sgn_of_pos one_pos]; linarith
        · simp [sgn_of_neg (by norm_num : (-1 : ℝ) < 0)]; linarith
    have hD : x ^ 2 - 2 * ρ * x * y + y ^ 2 = t ^ 2 := by
      have ht2 : t ^ 2 = (ρ * x - y) ^ 2 := by
        dsimp [t]; rw [mul_pow, sgn_sq, mul_one]; ring
      rw [ht2]
      rcases hcases with rfl | habs1
      · ring
      · have hρ2 : ρ ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq (zero_le_one' ℝ)).1 habs1)
        linear_combination -x ^ 2 * hρ2
    have hcx : auxCorrX ρ x y = if 0 ≤ t then -1 else 1 := by
      have hnum : (ρ * x - y) * sgn x = -t := by dsimp [t]; ring
      rw [auxCorrX_def, ite_eq_right hdiag, hD, Real.sqrt_sq_eq_abs, hnum]
      split_ifs with hge
      · rw [abs_of_pos (lt_of_le_of_ne' hge ht_ne), neg_div, div_self ht_ne]
      · rw [abs_of_neg (lt_of_not_ge hge), div_neg, neg_div, neg_neg, div_self ht_ne]
    rw [auxSlopeXEReal_def, ite_eq_right hdiag, ite_eq_left hden, hcx]
    split_ifs with hge
    · rw [bivariateNormalCDF_neg_one_zero, owensTEReal_top]
      rcases le_or_gt 0 x with hx' | hx'
      · simp [hx', abs_of_nonneg hx']; ring
      · simp [not_le.2 hx', abs_of_neg hx', cdf_gaussianReal_zero_one_neg]; ring
    · rw [bivariateNormalCDF_one_zero, owensTEReal_bot]
      rcases le_or_gt x 0 with hx' | hx'
      · simp [hx', abs_of_nonpos hx', cdf_gaussianReal_zero_one_neg]; ring
      · simp [not_le.2 hx', abs_of_pos hx']; ring
  · have hx : x ≠ 0 := left_ne_zero_of_mul hden
    have hs : √(1 - ρ ^ 2) ≠ 0 := right_ne_zero_of_mul hden
    have hlt : |ρ| < 1 := lt_of_le_of_ne (abs_le.2 hρ) fun h1 ↦ hs <| by
      have : ρ ^ 2 = 1 := sq_eq_one_iff.2 ((abs_eq (zero_le_one' ℝ)).1 h1)
      simp [this]
    rw [auxSlopeXEReal_of_abs_lt_one_of_ne_zero hlt hx, owensTEReal_coe,
      bivariateNormalCDF_zero_right_eq_owensT (abs_auxCorrX_lt_one hlt hx y),
      corrToSlope_auxCorrX hlt hx, Real.owensT_neg_right]; ring

/-- Extended Owen's $T$ reduction of $\Phi_\varrho^2(x, y)$ valid for all
$\varrho \in [-1, 1]$ and all $x, y \in \mathbb{R}$ (including $x = 0$, $y = 0$, and
$|\varrho| = 1$). -/
theorem bivariateNormalCDF_eq_owensTEReal {ρ : ℝ} (hρ : ρ ∈ Set.Icc (-1) 1) (x y : ℝ) :
    bivariateNormalCDF ρ x y =
      if x = 0 ∧ y = 0 then 1 / 4 + Real.arcsin ρ / (2 * Real.pi)
      else 1 / 2 * (cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y) -
        owensTEReal x (auxSlopeXEReal ρ x y) -
        owensTEReal y (auxSlopeYEReal ρ x y) - quadrantBeta x y := by
  by_cases h00 : x = 0 ∧ y = 0
  · rcases h00 with ⟨rfl, rfl⟩; simp [bivariateNormalCDF_zero_zero (abs_le.2 hρ)]
  have h00' : ¬(y = 0 ∧ x = 0) := fun ⟨hy0, hx0⟩ ↦ h00 ⟨hx0, hy0⟩
  rw [bivariateNormalCDF_eq_auxCorr hρ x y, ite_eq_right h00, ite_eq_right h00,
    bivariateNormalCDF_auxCorrX_eq_owensTEReal hρ h00, auxCorrY_eq_auxCorrX_swap,
    auxSlopeYEReal_eq_auxSlopeXEReal_swap, bivariateNormalCDF_auxCorrX_eq_owensTEReal hρ h00']
  ring

end Papers.arxiv_2312_00011
