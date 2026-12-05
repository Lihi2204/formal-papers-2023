module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav V. Saenko, "The calculation of
   the probability density of a strictly stable law at large $X$", arXiv:2303.03016,
   https://arxiv.org/abs/2303.03016v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03016.ContourDeformation
public import PaperLib.Analysis.SpecialFunctions.GammaRotatedIntegral

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Zolotarev Integral Representations and Positivity of Strictly Stable Densities

Proves Appendix Theorem `\ref{theorem:SSL_pdf}` Items 1–2 of `arXiv:2303.03016`
(`pdf_x2inf_eng.tex:852-865`) under standard Lean axioms, together with positivity of
`stdStableDensity α θ x`:

1. `stdStableDensity_zero_eq`: `g(0, α, θ) = π⁻¹ cos(π θ / 2) Γ(α⁻¹ + 1)` for non-degenerate
   `(α, θ)`.
2. `zolotarevU` (`eq:U_func`): positivity, continuity, and integrability on `(-π θ / 2, π / 2)`.
3. `stdStableDensity_eq_zolotarevIntegral` (`eq:g(x)_int`): stationary-phase contour integral
   representation for all admissible `α ≠ 1` and `x ≠ 0` (including extremal `θ = 1` for `α < 1`
   and `θ = 2 / α - 1` for `1 < α ≤ 2`).
4. `stdStableDensity_pos_of_one_lt`, `stdStableDensity_pos_of_lt_one_of_abs_lt_one`: positivity.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set
open scoped Interval Real Topology

namespace Papers.arxiv_2303_03016

/-! ### Appendix Theorem `\ref{theorem:SSL_pdf}`, Item 2: Value at `x = 0` -/

/-- **Appendix Theorem `\ref{theorem:SSL_pdf}`, Item 2 (`g(0, α, θ)`)**:
for all non-degenerate admissible parameters `(α, θ)`,
`g(0, α, θ) = π⁻¹ cos(π θ / 2) Γ(α⁻¹ + 1)`. -/
theorem stdStableDensity_zero_eq {α θ : ℝ} (h : IsNonDegenerate α θ) :
    stdStableDensity α θ 0 = π⁻¹ * Real.cos (π * θ / 2) * Real.Gamma (α⁻¹ + 1) := by
  have hα : 0 < α := h.isAdmissible.alpha_pos
  have hα_inv : 0 < α⁻¹ := inv_pos.mpr hα
  have hβ := abs_lt.mp h.abs_phase_lt
  set β : ℝ := π / 2 * α * θ
  rw [stdStableDensity_eq_pos_integral_neg_theta h 0]
  have hsub1 : (∫ t in Ioi (0 : ℝ), cexp (I * (t : ℂ) * ((0 : ℝ) : ℂ)) *
        stdStableCharFun α (-θ) t) =
      ∫ t in Ioi (0 : ℝ), cexp (-(((1 : ℝ) : ℂ) * cexp (I * (β : ℂ))) * ((t ^ α : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, stdStableCharFun_of_pos ht]
    congr 1
    have hexp : -(I * ((π / 2 * α * -θ : ℝ) : ℂ)) = I * (β : ℂ) := by
      dsimp only [β]; push_cast; ring
    rw [hexp, Complex.ofReal_one]; ring
  have hcomp := MeasureTheory.integral_comp_rpow_Ioi_of_pos
    (g := fun t : ℝ ↦ cexp (-(((1 : ℝ) : ℂ) * cexp (I * (β : ℂ))) * ((t ^ α : ℝ) : ℂ))) hα_inv
  have hsub2 : (∫ u in Ioi (0 : ℝ), (α⁻¹ * u ^ (α⁻¹ - 1)) •
        cexp (-(((1 : ℝ) : ℂ) * cexp (I * (β : ℂ))) * (((u ^ α⁻¹) ^ α : ℝ) : ℂ))) =
      (α⁻¹ : ℂ) * ∫ u in Ioi (0 : ℝ), (u : ℂ) ^ ((α⁻¹ : ℂ) - 1) *
        cexp (-(((1 : ℝ) : ℂ) * cexp (I * (β : ℂ))) * (u : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    rw [← Real.rpow_mul hu.le, inv_mul_cancel₀ hα.ne', Real.rpow_one, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_cpow hu.le, Complex.ofReal_sub, Complex.ofReal_inv,
      Complex.ofReal_one, mul_assoc]
  have hgam := Complex.integral_cpow_mul_exp_neg_mul_exp_I_mul (c := 1) (β := β) zero_lt_one
    hβ.1 hβ.2 (γ := (α⁻¹ : ℂ)) (by simpa using hα_inv)
  rw [hsub1, ← hcomp, hsub2, hgam, Complex.ofReal_one, Complex.one_cpow, mul_one,
    ← Complex.ofReal_inv, Complex.Gamma_ofReal, ← mul_assoc, ← Complex.ofReal_mul,
    ← Real.Gamma_add_one hα_inv.ne', Complex.re_ofReal_mul]
  have hexp_re : (cexp (-I * ((α⁻¹ : ℝ) : ℂ) * (β : ℂ))).re = Real.cos (π * θ / 2) := by
    have heq : -I * ((α⁻¹ : ℝ) : ℂ) * (β : ℂ) = ((-(π * θ / 2) : ℝ) : ℂ) * I := by
      dsimp only [β]; push_cast; field_simp [hα.ne']
    rw [heq, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  rw [hexp_re]
  ring

/-! ### Zolotarev's auxiliary function `U(φ, α, θ)` (`eq:U_func`) -/

/-- Zolotarev's auxiliary function `U(φ, α, θ)` (`eq:U_func`). -/
def zolotarevU (φ α θ : ℝ) : ℝ :=
  (Real.sin (α * (φ + π / 2 * θ)) / Real.cos φ) ^ (α / (1 - α)) *
    (Real.cos (φ * (1 - α) - π / 2 * α * θ) / Real.cos φ)

/-- Unapplied definitional equality for `zolotarevU`. -/
theorem zolotarevU_def :
    zolotarevU = fun φ α θ : ℝ ↦
      (Real.sin (α * (φ + π / 2 * θ)) / Real.cos φ) ^ (α / (1 - α)) *
        (Real.cos (φ * (1 - α) - π / 2 * α * θ) / Real.cos φ) := by
  funext φ α θ; rw [zolotarevU]

/-- Applied unfolding of `zolotarevU`. -/
@[simp]
theorem zolotarevU_apply (φ α θ : ℝ) :
    zolotarevU φ α θ =
      (Real.sin (α * (φ + π / 2 * θ)) / Real.cos φ) ^ (α / (1 - α)) *
        (Real.cos (φ * (1 - α) - π / 2 * α * θ) / Real.cos φ) := by
  rw [zolotarevU]

private lemma zolotarev_angle_bounds {α θ φ : ℝ} (h : IsAdmissible α θ) (hα1 : α ≠ 1)
    (hφ : φ ∈ Ioo (-π * θ / 2) (π / 2)) :
    φ ∈ Ioo (-(π / 2)) (π / 2) ∧ α * (φ + π / 2 * θ) ∈ Ioo 0 π ∧
      φ * (1 - α) - π / 2 * α * θ ∈ Ioo (-(π / 2)) (π / 2) := by
  have hα0 : 0 < α := h.alpha_pos
  have hθ1 : θ ≤ 1 := h.theta_le_one
  have hθ_gt : -1 < θ := by nlinarith [pi_pos, hφ.1, hφ.2]
  have hφ_mem : φ ∈ Ioo (-(π / 2)) (π / 2) := ⟨by nlinarith [pi_pos, hφ.1, hθ1], hφ.2⟩
  have hsin_pos : 0 < α * (φ + π / 2 * θ) := mul_pos hα0 (by linarith [hφ.1])
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have hsin_lt : α * (φ + π / 2 * θ) < π := by
      have h1 : φ + π / 2 * θ < π := by nlinarith [pi_pos, hφ.2, hθ1]
      nlinarith [pi_pos, hα0, hlt, hφ.1]
    have hψ1 : -(π / 2) < φ * (1 - α) - π / 2 * α * θ := by
      have := mul_lt_mul_of_pos_right hφ.1 (sub_pos.mpr hlt); nlinarith [pi_pos, hθ1]
    have hψ2 : φ * (1 - α) - π / 2 * α * θ < π / 2 := by
      have := mul_lt_mul_of_pos_right hφ.2 (sub_pos.mpr hlt)
      have hpos : 0 < π / 2 * α * (1 + θ) := mul_pos (mul_pos (by positivity) hα0) (by linarith)
      linarith
    exact ⟨hφ_mem, ⟨hsin_pos, hsin_lt⟩, ⟨hψ1, hψ2⟩⟩
  · have h2 : |θ| ≤ 2 / α - 1 := h.abs_theta_le_two_div_sub_one
    have hαθ : α * |θ| ≤ 2 - α :=
      (mul_le_mul_of_nonneg_left h2 hα0.le).trans_eq (by field_simp [hα0.ne'])
    have hαθ_le : α * θ ≤ 2 - α :=
      (mul_le_mul_of_nonneg_left (le_abs_self θ) hα0.le).trans hαθ
    have hsin_lt : α * (φ + π / 2 * θ) < π := by
      have := mul_lt_mul_of_pos_left hφ.2 hα0; nlinarith [pi_pos, hαθ_le]
    have hψ1 : -(π / 2) < φ * (1 - α) - π / 2 * α * θ := by
      have := mul_lt_mul_of_neg_right hφ.2 (sub_neg.mpr hgt); nlinarith [pi_pos, hαθ_le]
    have hψ2 : φ * (1 - α) - π / 2 * α * θ < π / 2 := by
      have := mul_lt_mul_of_neg_right hφ.1 (sub_neg.mpr hgt)
      have h2lt : 2 / α - 1 < 1 := by
        rw [sub_lt_iff_lt_add, one_add_one_eq_two, div_lt_iff₀ hα0]; linarith
      have hneg_lt : -θ < 1 := (neg_le_abs θ).trans_lt (h2.trans_lt h2lt)
      nlinarith [pi_pos]
    exact ⟨hφ_mem, ⟨hsin_pos, hsin_lt⟩, ⟨hψ1, hψ2⟩⟩

private lemma sAngle_pos {α θ φ : ℝ} (h : IsAdmissible α θ) (hα1 : α ≠ 1)
    (hφ : φ ∈ Ioo (-π * θ / 2) (π / 2)) :
    0 < Real.sin (α * (φ + π / 2 * θ)) / Real.cos φ := by
  obtain ⟨h1, h2, _⟩ := zolotarev_angle_bounds h hα1 hφ
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi h2.1 h2.2) (Real.cos_pos_of_mem_Ioo h1)

/-- Positivity of `zolotarevU` on `(-π θ / 2, π / 2)` for admissible `α ≠ 1`. -/
theorem zolotarevU_pos {α θ φ : ℝ} (h : IsAdmissible α θ) (hα1 : α ≠ 1)
    (hφ : φ ∈ Ioo (-π * θ / 2) (π / 2)) : 0 < zolotarevU φ α θ := by
  obtain ⟨h1, _, h3⟩ := zolotarev_angle_bounds h hα1 hφ
  rw [zolotarevU_apply]
  exact mul_pos (Real.rpow_pos_of_pos (sAngle_pos h hα1 hφ) _)
    (div_pos (Real.cos_pos_of_mem_Ioo h3) (Real.cos_pos_of_mem_Ioo h1))

/-- Continuity of `zolotarevU (·) α θ` on `(-π θ / 2, π / 2)` for admissible `α ≠ 1`. -/
theorem continuousOn_zolotarevU {α θ : ℝ} (h : IsAdmissible α θ) (hα1 : α ≠ 1) :
    ContinuousOn (fun φ ↦ zolotarevU φ α θ) (Ioo (-π * θ / 2) (π / 2)) := by
  rw [zolotarevU_def]
  refine ContinuousOn.mul (ContinuousOn.rpow_const ?_ fun φ hφ ↦ Or.inl
    (sAngle_pos h hα1 hφ).ne') ?_
  · exact (by fun_prop : Continuous fun φ ↦ Real.sin (α * (φ + π / 2 * θ))).continuousOn.div
      Real.continuous_cos.continuousOn fun φ hφ ↦
        (Real.cos_pos_of_mem_Ioo (zolotarev_angle_bounds h hα1 hφ).1).ne'
  · exact (by fun_prop : Continuous fun φ ↦
        Real.cos (φ * (1 - α) - π / 2 * α * θ)).continuousOn.div
      Real.continuous_cos.continuousOn fun φ hφ ↦
        (Real.cos_pos_of_mem_Ioo (zolotarev_angle_bounds h hα1 hφ).1).ne'

/-! ### Stationary-phase contour curve and exact derivative identity -/

private def sAngle (φ α θ : ℝ) : ℝ := Real.sin (α * (φ + π / 2 * θ)) / Real.cos φ
private def rCurve (α θ x φ : ℝ) : ℝ := x ^ (α / (α - 1)) * (sAngle φ α θ) ^ (1 / (1 - α))
private def wCurve (α θ x φ : ℝ) : ℂ := (Real.log (rCurve α θ x φ) : ℂ) + I * (φ : ℂ)
private def contourH (α θ x : ℝ) (w : ℂ) : ℂ :=
  cexp (w + I * cexp w - cexp ((α : ℂ) * (w - (Real.log x : ℂ))) *
    cexp (I * ((π / 2 * α * θ : ℝ) : ℂ)))
private def sDeriv (φ α θ : ℝ) : ℝ :=
  (α * Real.cos (α * (φ + π / 2 * θ)) * Real.cos φ +
    Real.sin (α * (φ + π / 2 * θ)) * Real.sin φ) / (Real.cos φ) ^ 2
private def rDeriv (α θ x φ : ℝ) : ℝ :=
  x ^ (α / (α - 1)) * (1 / (1 - α)) * (sAngle φ α θ) ^ (α / (1 - α)) * sDeriv φ α θ

private lemma rCurve_pos {α θ x φ : ℝ} (h : IsAdmissible α θ) (hα1 : α ≠ 1) (hx : 0 < x)
    (hφ : φ ∈ Ioo (-π * θ / 2) (π / 2)) : 0 < rCurve α θ x φ :=
  mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos (sAngle_pos h hα1 hφ) _)

private lemma rCurve_eq (α θ x : ℝ) :
    rCurve α θ x = fun φ ↦ x ^ (α / (α - 1)) * (sAngle φ α θ) ^ (1 / (1 - α)) :=
  funext fun _ ↦ rfl

private lemma continuous_contourH (α θ x : ℝ) : Continuous (contourH α θ x) := by
  change Continuous fun w : ℂ ↦ cexp (w + I * cexp w -
    cexp ((α : ℂ) * (w - (Real.log x : ℂ))) * cexp (I * ((π / 2 * α * θ : ℝ) : ℂ)))
  fun_prop

private lemma continuous_loopIntRHS' {α : ℝ} (hα : 0 < α) (θ x φ : ℝ) :
    Continuous (loopIntRHS α θ x φ) := by
  rw [loopIntRHS_def]
  exact .cexp (.add (.sub (by fun_prop) (.mul (Complex.continuous_ofReal.comp
    ((continuous_id.div_const x).rpow_const fun _ ↦ Or.inr hα.le)) continuous_const))
    (by fun_prop))

private lemma continuous_loopIntLHS' {α : ℝ} (hα : 0 < α) (θ x : ℝ) :
    Continuous (loopIntLHS α θ x) := by
  have heq : loopIntLHS α θ x = loopIntRHS α θ x 0 := (funext (loopIntRHS_zero α θ x)).symm
  rw [heq]; exact continuous_loopIntRHS' hα θ x 0

private lemma hasDerivAt_wCurve {α θ x φ : ℝ} (h : IsAdmissible α θ) (hα1 : α ≠ 1)
    (hx : 0 < x) (hφ : φ ∈ Ioo (-π * θ / 2) (π / 2)) :
    HasDerivAt (wCurve α θ x) ((rDeriv α θ x φ / rCurve α θ x φ : ℝ) + I) φ := by
  have hcos_ne : Real.cos φ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (zolotarev_angle_bounds h hα1 hφ).1).ne'
  have hs_pos : 0 < sAngle φ α θ := sAngle_pos h hα1 hφ
  have hr_pos : 0 < rCurve α θ x φ := rCurve_pos h hα1 hx hφ
  have hnum : HasDerivAt (fun ψ ↦ Real.sin (α * (ψ + π / 2 * θ)))
      (Real.cos (α * (φ + π / 2 * θ)) * α) φ :=
    (((hasDerivAt_id' φ).add_const (π / 2 * θ)).const_mul α).sin.congr_deriv (by ring)
  have hs : HasDerivAt (fun ψ ↦ sAngle ψ α θ) (sDeriv φ α θ) φ := by
    refine (hnum.div (Real.hasDerivAt_cos φ) hcos_ne).congr_deriv ?_
    rw [sDeriv]; ring
  have hexp : 1 / (1 - α) - 1 = α / (1 - α) := by
    field_simp [sub_ne_zero.mpr hα1.symm]; ring
  have hr : HasDerivAt (rCurve α θ x) (rDeriv α θ x φ) φ := by
    refine ((hs.rpow_const (Or.inl hs_pos.ne')).const_mul (x ^ (α / (α - 1)))).congr_deriv ?_
    rw [rDeriv, hexp]; ring
  have hlog : HasDerivAt (fun ψ ↦ Real.log (rCurve α θ x ψ))
      (rDeriv α θ x φ / rCurve α θ x φ) φ := by
    refine ((Real.hasDerivAt_log hr_pos.ne').comp φ hr).congr_deriv ?_
    ring
  have hlogC : HasDerivAt (fun ψ ↦ (Real.log (rCurve α θ x ψ) : ℂ))
      ((rDeriv α θ x φ / rCurve α θ x φ : ℝ) : ℂ) φ := by
    refine ((Complex.ofRealCLM.hasDerivAt (x := Real.log (rCurve α θ x φ))).scomp φ
      hlog).congr_deriv ?_
    simp [Complex.real_smul]
  have him : HasDerivAt (fun ψ : ℝ ↦ I * (ψ : ℂ)) I φ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul I
  exact hlogC.add him

private lemma cexp_alpha_sub_log_of_pos {α θ x r : ℝ} (hx : 0 < x) (hr : 0 < r) (φ : ℝ) :
    cexp ((α : ℂ) * (((Real.log r : ℂ) + I * (φ : ℂ)) - (Real.log x : ℂ))) *
        cexp (I * ((π / 2 * α * θ : ℝ) : ℂ)) =
      (((r / x : ℝ) ^ α : ℝ) : ℂ) * cexp (I * ((α * (φ + π / 2 * θ) : ℝ) : ℂ)) := by
  have h1 : (α : ℂ) * (((Real.log r : ℂ) + I * (φ : ℂ)) - (Real.log x : ℂ)) =
      ((α * (Real.log r - Real.log x) : ℝ) : ℂ) + I * ((α * φ : ℝ) : ℂ) := by push_cast; ring
  rw [h1, Complex.exp_add, ← Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
  congr 2
  · rw [Real.rpow_def_of_pos (div_pos hr hx), Real.log_div hr.ne' hx.ne', mul_comm]
  · push_cast; ring

private lemma contourH_wCurve_mul_re {α θ x φ : ℝ} (h : IsAdmissible α θ) (hα1 : α ≠ 1)
    (hx : 0 < x) (hφ : φ ∈ Ioo (-π * θ / 2) (π / 2)) :
    (contourH α θ x (wCurve α θ x φ) * ((rDeriv α θ x φ / rCurve α θ x φ : ℝ) + I)).re =
      α / (1 - α) * Real.exp (-(x ^ (α / (α - 1)) * zolotarevU φ α θ)) *
        zolotarevU φ α θ * x ^ (α / (α - 1)) := by
  have hα_sub : α - 1 ≠ 0 := sub_ne_zero.mpr hα1
  have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hs_pos : 0 < sAngle φ α θ := sAngle_pos h hα1 hφ
  have hr_pos : 0 < rCurve α θ x φ := rCurve_pos h hα1 hx hφ
  have hcos_ne : Real.cos φ ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo (zolotarev_angle_bounds h hα1 hφ).1).ne'
  set r := rCurve α θ x φ; set s := sAngle φ α θ
  have hs1 : s ^ (1 / (1 - α)) = s ^ (α / (1 - α)) * s := by
    rw [show (1 / (1 - α) : ℝ) = α / (1 - α) + 1 by field_simp [h1α]; ring,
      Real.rpow_add hs_pos, Real.rpow_one]
  have hcos_id : Real.cos (α * (φ + π / 2 * θ)) * Real.cos φ +
      Real.sin (α * (φ + π / 2 * θ)) * Real.sin φ =
      Real.cos (φ * (1 - α) - π / 2 * α * θ) := by
    rw [← Real.cos_sub, ← Real.cos_neg (φ * (1 - α) - π / 2 * α * θ)]; congr 1; ring
  have hr_div_pow : (r / x) ^ α = x ^ (α / (α - 1)) * s ^ (α / (1 - α)) := by
    have hrx : r / x = x ^ (1 / (α - 1)) * s ^ (1 / (1 - α)) := by
      rw [show r = x ^ (α / (α - 1)) * s ^ (1 / (1 - α)) by rfl, mul_div_right_comm,
        ← Real.rpow_sub_one hx.ne', show α / (α - 1) - 1 = 1 / (α - 1) by
          field_simp [hα_sub]; ring]
    rw [hrx, Real.mul_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hs_pos.le _),
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hs_pos.le,
      show 1 / (α - 1) * α = α / (α - 1) by ring,
      show 1 / (1 - α) * α = α / (1 - α) by ring]
  have him_zero : r * Real.cos φ - (r / x) ^ α * Real.sin (α * (φ + π / 2 * θ)) = 0 := by
    rw [hr_div_pow, show r = x ^ (α / (α - 1)) * s ^ (1 / (1 - α)) by rfl, hs1]
    simp only [s, sAngle]; field_simp [hcos_ne]; ring
  have hre_val : -(r * Real.sin φ) - (r / x) ^ α * Real.cos (α * (φ + π / 2 * θ)) =
      -(x ^ (α / (α - 1)) * zolotarevU φ α θ) := by
    rw [hr_div_pow, show r = x ^ (α / (α - 1)) * s ^ (1 / (1 - α)) by rfl, hs1, zolotarevU_apply]
    simp only [s, sAngle]
    have htrig : -(x ^ (α / (α - 1)) * ((Real.sin (α * (φ + π / 2 * θ)) / Real.cos φ) ^
          (α / (1 - α)) * (Real.sin (α * (φ + π / 2 * θ)) / Real.cos φ)) * Real.sin φ) -
          x ^ (α / (α - 1)) * (Real.sin (α * (φ + π / 2 * θ)) / Real.cos φ) ^ (α / (1 - α)) *
            Real.cos (α * (φ + π / 2 * θ)) =
        -(x ^ (α / (α - 1)) * ((Real.sin (α * (φ + π / 2 * θ)) / Real.cos φ) ^ (α / (1 - α)) *
          ((Real.cos (α * (φ + π / 2 * θ)) * Real.cos φ +
            Real.sin (α * (φ + π / 2 * θ)) * Real.sin φ) / Real.cos φ))) := by
      field_simp [hcos_ne]; ring
    rwa [hcos_id] at htrig
  have hcw : cexp (wCurve α θ x φ) = (r : ℂ) * cexp (I * (φ : ℂ)) := by
    rw [wCurve, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr_pos]
  have hphase : I * cexp (wCurve α θ x φ) -
      cexp ((α : ℂ) * (wCurve α θ x φ - (Real.log x : ℂ))) *
        cexp (I * ((π / 2 * α * θ : ℝ) : ℂ)) =
      ((-(x ^ (α / (α - 1)) * zolotarevU φ α θ) : ℝ) : ℂ) := by
    rw [wCurve, cexp_alpha_sub_log_of_pos hx hr_pos φ, ← wCurve, hcw]
    apply Complex.ext
    · rw [Complex.sub_re, Complex.I_mul_re, Complex.im_ofReal_mul,
        mul_comm I (φ : ℂ), Complex.exp_ofReal_mul_I_im, Complex.re_ofReal_mul,
        mul_comm I ((α * (φ + π / 2 * θ) : ℝ) : ℂ), Complex.exp_ofReal_mul_I_re, Complex.ofReal_re]
      exact hre_val
    · rw [Complex.sub_im, Complex.I_mul_im, Complex.re_ofReal_mul,
        mul_comm I (φ : ℂ), Complex.exp_ofReal_mul_I_re, Complex.im_ofReal_mul,
        mul_comm I ((α * (φ + π / 2 * θ) : ℝ) : ℂ), Complex.exp_ofReal_mul_I_im, Complex.ofReal_im]
      exact him_zero
  have hH : contourH α θ x (wCurve α θ x φ) =
      cexp (wCurve α θ x φ) * (Real.exp (-(x ^ (α / (α - 1)) * zolotarevU φ α θ)) : ℂ) := by
    rw [contourH, add_sub_assoc, Complex.exp_add, hphase, ← Complex.ofReal_exp]
  rw [hH, mul_right_comm, Complex.re_mul_ofReal, hcw]
  have hre : (((r : ℂ) * cexp (I * (φ : ℂ))) *
      ((rDeriv α θ x φ / r : ℝ) + I)).re = rDeriv α θ x φ * Real.cos φ - r * Real.sin φ := by
    have hsplit : (r : ℂ) * cexp (I * (φ : ℂ)) * ((rDeriv α θ x φ / r : ℝ) + I) =
        ((rDeriv α θ x φ : ℝ) : ℂ) * cexp (I * (φ : ℂ)) +
          (r : ℂ) * (I * cexp (I * (φ : ℂ))) := by
      rw [mul_add, ← mul_assoc, mul_right_comm (r : ℂ) (cexp _), ← Complex.ofReal_mul,
        mul_div_cancel₀ _ hr_pos.ne']
      ring
    rw [hsplit, Complex.add_re, mul_comm I (φ : ℂ), Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re, Complex.re_ofReal_mul, Complex.I_mul_re,
      Complex.exp_ofReal_mul_I_im]
    ring
  have hrd : rDeriv α θ x φ * Real.cos φ - r * Real.sin φ =
      α / (1 - α) * x ^ (α / (α - 1)) * zolotarevU φ α θ := by
    rw [rDeriv, show r = x ^ (α / (α - 1)) * s ^ (1 / (1 - α)) by rfl, hs1, zolotarevU_apply]
    simp only [s, sAngle, sDeriv]
    have halg : x ^ (α / (α - 1)) * (1 / (1 - α)) * (Real.sin (α * (φ + π / 2 * θ)) /
          Real.cos φ) ^ (α / (1 - α)) * ((α * Real.cos (α * (φ + π / 2 * θ)) * Real.cos φ +
          Real.sin (α * (φ + π / 2 * θ)) * Real.sin φ) / (Real.cos φ) ^ 2) * Real.cos φ -
        x ^ (α / (α - 1)) * ((Real.sin (α * (φ + π / 2 * θ)) / Real.cos φ) ^ (α / (1 - α)) *
          (Real.sin (α * (φ + π / 2 * θ)) / Real.cos φ)) * Real.sin φ =
        α / (1 - α) * x ^ (α / (α - 1)) * ((Real.sin (α * (φ + π / 2 * θ)) / Real.cos φ) ^
          (α / (1 - α)) * ((Real.cos (α * (φ + π / 2 * θ)) * Real.cos φ +
            Real.sin (α * (φ + π / 2 * θ)) * Real.sin φ) / Real.cos φ)) := by
      field_simp [hcos_ne, h1α]; ring
    rwa [hcos_id] at halg
  rw [hre, hrd]; ring

private lemma zolotarev_interval_eq_G {α θ x φ₁ φ₂ : ℝ} (h : IsAdmissible α θ) (hα1 : α ≠ 1)
    (hx : 0 < x) (hφ₁ : φ₁ ∈ Ioo (-π * θ / 2) (π / 2)) (hφ₂ : φ₂ ∈ Ioo (-π * θ / 2) (π / 2))
    (hφ : φ₁ ≤ φ₂) {G : ℂ → ℂ} (hG : ∀ w : ℂ, HasDerivAt G (contourH α θ x w) w) :
    (((π * x : ℝ) : ℂ)⁻¹ * (G (wCurve α θ x φ₂) - G (wCurve α θ x φ₁))).re =
      α / (π * (1 - α)) * ∫ φ in φ₁..φ₂,
        Real.exp (-(x ^ (α / (α - 1)) * zolotarevU φ α θ)) * zolotarevU φ α θ *
          x ^ (1 / (α - 1)) := by
  have hsub : uIcc φ₁ φ₂ ⊆ Ioo (-π * θ / 2) (π / 2) := by
    rw [uIcc_of_le hφ]; exact Icc_subset_Ioo hφ₁.1 hφ₂.2
  let f : ℝ → ℂ := fun φ ↦
    contourH α θ x (wCurve α θ x φ) * ((rDeriv α θ x φ / rCurve α θ x φ : ℝ) + I)
  have hf_cont : ContinuousOn f (Icc φ₁ φ₂) := by
    have hs : ContinuousOn (fun φ ↦ sAngle φ α θ) (Ioo (-π * θ / 2) (π / 2)) :=
      (by fun_prop : Continuous fun φ ↦ Real.sin (α * (φ + π / 2 * θ))).continuousOn.div
        Real.continuous_cos.continuousOn fun φ hφ' ↦
          (Real.cos_pos_of_mem_Ioo (zolotarev_angle_bounds h hα1 hφ').1).ne'
    have hr : ContinuousOn (rCurve α θ x) (Ioo (-π * θ / 2) (π / 2)) :=
      continuousOn_const.mul (hs.rpow_const fun φ hφ' ↦ Or.inl (sAngle_pos h hα1 hφ').ne')
    have hsd : ContinuousOn (fun φ ↦ sDeriv φ α θ) (Ioo (-π * θ / 2) (π / 2)) :=
      (by fun_prop : Continuous fun φ ↦ α * Real.cos (α * (φ + π / 2 * θ)) * Real.cos φ +
        Real.sin (α * (φ + π / 2 * θ)) * Real.sin φ).continuousOn.div
        (by fun_prop : Continuous fun φ ↦ (Real.cos φ) ^ 2).continuousOn fun φ hφ' ↦
          pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo (zolotarev_angle_bounds h hα1 hφ').1).ne'
    have hrd : ContinuousOn (rDeriv α θ x) (Ioo (-π * θ / 2) (π / 2)) :=
      (continuousOn_const.mul (hs.rpow_const fun φ hφ' ↦
        Or.inl (sAngle_pos h hα1 hφ').ne')).mul hsd
    have hw : ContinuousOn (wCurve α θ x) (Ioo (-π * θ / 2) (π / 2)) :=
      (Complex.continuous_ofReal.continuousOn.comp
        (hr.log fun φ hφ' ↦ (rCurve_pos h hα1 hx hφ').ne') (fun _ _ ↦ Set.mem_univ _)).add
        (continuousOn_const.mul Complex.continuous_ofReal.continuousOn)
    have hq : ContinuousOn (fun φ ↦ ((rDeriv α θ x φ / rCurve α θ x φ : ℝ) : ℂ) + I)
        (Ioo (-π * θ / 2) (π / 2)) :=
      (Complex.continuous_ofReal.continuousOn.comp
        (hrd.div hr fun φ hφ' ↦ (rCurve_pos h hα1 hx hφ').ne') (fun _ _ ↦ Set.mem_univ _)).add
        continuousOn_const
    exact (((continuous_contourH α θ x).continuousOn.comp hw (fun _ _ ↦ Set.mem_univ _)).mul
      hq).mono (Icc_subset_Ioo hφ₁.1 hφ₂.2)
  have hint : IntervalIntegrable f volume φ₁ φ₂ := hf_cont.intervalIntegrable_of_Icc hφ
  have hftc : ∫ φ in φ₁..φ₂, f φ = G (wCurve α θ x φ₂) - G (wCurve α θ x φ₁) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun φ hφ' ↦ (hG _).comp φ (hasDerivAt_wCurve h hα1 hx (hsub hφ'))) hint
  have hre_int : (∫ φ in φ₁..φ₂, f φ).re = ∫ φ in φ₁..φ₂, (f φ).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hint).symm
  rw [← hftc, ← Complex.ofReal_inv, Complex.re_ofReal_mul, hre_int]
  have hcongr : ∫ φ in φ₁..φ₂, (f φ).re = ∫ φ in φ₁..φ₂, (α / (1 - α) * x) *
      (Real.exp (-(x ^ (α / (α - 1)) * zolotarevU φ α θ)) * zolotarevU φ α θ *
        x ^ (1 / (α - 1))) := by
    refine intervalIntegral.integral_congr fun φ hφ' ↦ ?_
    dsimp only [f]
    rw [contourH_wCurve_mul_re h hα1 hx (hsub hφ')]
    have hxpow : x * x ^ (1 / (α - 1)) = x ^ (α / (α - 1)) := by
      conv_lhs => lhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx, show 1 + 1 / (α - 1) = α / (α - 1) by
        field_simp [sub_ne_zero.mpr hα1]; ring]
    rw [← hxpow]; ring
  rw [hcongr, intervalIntegral.integral_const_mul, ← mul_assoc]
  congr 1; field_simp [pi_ne_zero, hx.ne', sub_ne_zero.mpr hα1.symm]

/-! ### Log-polar primitives and endpoint limits -/

private lemma integral_contourH_horiz {α θ x r₁ r₂ φ : ℝ} (hα : 0 < α) (hx : 0 < x)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    ∫ u in Real.log r₁..Real.log r₂, contourH α θ x ((u : ℂ) + I * (φ : ℂ)) =
      ∫ τ in r₁..r₂, loopIntRHS α θ x φ τ := by
  have hc := intervalIntegral.integral_deriv_smul_comp (a := Real.log r₁) (b := Real.log r₂)
    (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn
    (continuous_loopIntRHS' hα θ x φ)
  rw [Real.exp_log hr₁, Real.exp_log hr₂] at hc
  refine (intervalIntegral.integral_congr fun u _ ↦ ?_).trans hc
  simp only [Function.comp_def, Complex.real_smul, loopIntRHS_apply, contourH]
  have hexp_u : cexp ((u : ℂ) + I * (φ : ℂ)) = (Real.exp u : ℂ) * cexp (I * (φ : ℂ)) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp]
  have hpow : cexp ((α : ℂ) * (((u : ℂ) + I * (φ : ℂ)) - (Real.log x : ℂ))) *
      cexp (I * ((π / 2 * α * θ : ℝ) : ℂ)) =
      (((Real.exp u / x : ℝ) ^ α : ℝ) : ℂ) * cexp (I * ((α * (φ + π / 2 * θ) : ℝ) : ℂ)) := by
    have h1 : (α : ℂ) * (((u : ℂ) + I * (φ : ℂ)) - (Real.log x : ℂ)) =
        ((α * (u - Real.log x) : ℝ) : ℂ) + I * ((α * φ : ℝ) : ℂ) := by push_cast; ring
    rw [h1, Complex.exp_add, ← Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
    congr 2
    · rw [Real.rpow_def_of_pos (div_pos (Real.exp_pos u) hx),
        Real.log_div (Real.exp_pos u).ne' hx.ne', Real.log_exp, mul_comm]
    · push_cast; ring
  rw [add_sub_assoc, Complex.exp_add, hexp_u, hpow, mul_assoc I (Real.exp u : ℂ)]
  conv_rhs => rw [Complex.exp_add]
  ring

private lemma G_sub_G0_eq {α θ x R : ℝ} (hα : 0 < α) (hx : 0 < x) (hR : 0 < R) (φ : ℝ)
    {G : ℂ → ℂ} (hG : ∀ w : ℂ, HasDerivAt G (contourH α θ x w) w) :
    ((π * x : ℝ) : ℂ)⁻¹ * (G ((Real.log R : ℂ) + I * (φ : ℂ)) -
        (G 0 - ∫ τ in (0 : ℝ)..1, loopIntLHS α θ x τ)) =
      ((π * x : ℝ) : ℂ)⁻¹ * (∫ τ in (0 : ℝ)..R, loopIntLHS α θ x τ) +
        arcIntegral α θ x R 0 φ := by
  have hhoriz : G (Real.log R : ℂ) - G 0 = ∫ τ in (1 : ℝ)..R, loopIntLHS α θ x τ := by
    have hftc : ∫ u in (0 : ℝ)..Real.log R, contourH α θ x (u : ℂ) =
        G (Real.log R : ℂ) - G 0 := by
      simpa [Complex.ofReal_zero] using
        intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := Real.log R)
          (fun u _ ↦ (hG (u : ℂ)).comp_ofReal)
          (((continuous_contourH α θ x).comp Complex.continuous_ofReal).intervalIntegrable _ _)
    have hh := integral_contourH_horiz (θ := θ) hα hx zero_lt_one hR (φ := 0)
    simp only [Real.log_one, Complex.ofReal_zero, mul_zero, add_zero] at hh
    rw [← hftc, hh]
    exact intervalIntegral.integral_congr fun τ _ ↦ loopIntRHS_zero α θ x τ
  have hvert : G ((Real.log R : ℂ) + I * (φ : ℂ)) - G (Real.log R : ℂ) =
      ((π * x : ℝ) : ℂ) * arcIntegral α θ x R 0 φ := by
    have hftc : ∫ θ' in (0 : ℝ)..φ, contourH α θ x ((Real.log R : ℂ) + I * (θ' : ℂ)) * I =
        G ((Real.log R : ℂ) + I * (φ : ℂ)) - G (Real.log R : ℂ) := by
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := φ)
        (f := fun s : ℝ ↦ G ((Real.log R : ℂ) + I * (s : ℂ)))
        (f' := fun s : ℝ ↦ contourH α θ x ((Real.log R : ℂ) + I * (s : ℂ)) * I)
        (fun θ' _ ↦ (hG _).comp θ' <| by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ')).const_mul I).const_add
            (Real.log R : ℂ))
        ((((continuous_contourH α θ x).comp (continuous_const.add (continuous_const.mul
          Complex.continuous_ofReal))).mul continuous_const).intervalIntegrable _ _)
    rw [← hftc, arcIntegral_def, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr
      (mul_pos pi_pos hx).ne')]
    refine intervalIntegral.integral_congr fun θ' _ ↦ ?_
    have hexp_r : cexp ((Real.log R : ℂ) + I * (θ' : ℂ)) = (R : ℂ) * cexp (I * (θ' : ℂ)) := by
      rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hR]
    rw [contourH, arcIntegrand_def, add_sub_assoc, Complex.exp_add, hexp_r,
      cexp_alpha_sub_log_of_pos hx hR θ', mul_assoc I (R : ℂ)]
    ring
  have hLHS_cont := continuous_loopIntLHS' hα θ x
  have hsplit : (∫ τ in (0 : ℝ)..1, loopIntLHS α θ x τ) +
      (∫ τ in (1 : ℝ)..R, loopIntLHS α θ x τ) = ∫ τ in (0 : ℝ)..R, loopIntLHS α θ x τ :=
    intervalIntegral.integral_add_adjacent_intervals
      (hLHS_cont.intervalIntegrable 0 1) (hLHS_cont.intervalIntegrable 1 R)
  have hsum : G ((Real.log R : ℂ) + I * (φ : ℂ)) -
      (G 0 - ∫ τ in (0 : ℝ)..1, loopIntLHS α θ x τ) =
      (∫ τ in (0 : ℝ)..R, loopIntLHS α θ x τ) + ((π * x : ℝ) : ℂ) * arcIntegral α θ x R 0 φ := by
    rw [← hsplit, ← hhoriz, ← hvert]; ring
  rw [hsum, mul_add, ← mul_assoc, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
    (mul_pos pi_pos hx).ne'), one_mul]

private lemma tendsto_G_sub_G0_zero_of_r_tendsto_zero {ι : Type*} {l : Filter ι} {α θ x B : ℝ}
    (hα : 0 < α) (hx : 0 < x) {r φ : ι → ℝ} (hr_pos : ∀ᶠ i in l, 0 < r i)
    (hr_lim : Tendsto r l (𝓝 0)) (hφ_bd : ∀ᶠ i in l, |φ i| ≤ B) {G : ℂ → ℂ}
    (hG : ∀ w : ℂ, HasDerivAt G (contourH α θ x w) w) :
    Tendsto (fun i ↦ ((π * x : ℝ) : ℂ)⁻¹ * (G ((Real.log (r i) : ℂ) + I * (φ i : ℂ)) -
      (G 0 - ∫ τ in (0 : ℝ)..1, loopIntLHS α θ x τ))) l (𝓝 0) := by
  have ht1 : Tendsto (fun i ↦ ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..r i, loopIntLHS α θ x τ)
      l (𝓝 0) := by
    have hp := (intervalIntegral.continuous_primitive (μ := volume)
      (fun a b ↦ (continuous_loopIntLHS' hα θ x).intervalIntegrable a b) 0).continuousAt (x := 0)
    simpa [intervalIntegral.integral_same, mul_zero] using
      ((hp.tendsto.comp hr_lim).const_mul ((π * x : ℝ) : ℂ)⁻¹)
  have ht2 : Tendsto (fun i ↦ arcIntegral α θ x (r i) 0 (φ i)) l (𝓝 0) := by
    set C : ℝ := B * ((π * x)⁻¹ * Real.exp (1 + x ^ (-α)))
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa [zero_mul] using hr_lim.mul_const C)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [hr_pos, hr_lim.eventually (gt_mem_nhds zero_lt_one), hφ_bd] with i hri hri1 hφi
    rw [arcIntegral_def, ← intervalIntegral.integral_const_mul]
    have hbd : ‖∫ ψ in (0 : ℝ)..φ i, ((π * x : ℝ) : ℂ)⁻¹ * arcIntegrand α θ x (r i) ψ‖ ≤
        (r i * (π * x)⁻¹ * Real.exp (1 + x ^ (-α))) * |φ i - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun ψ _ ↦ ?_
      rw [norm_inv_pi_mul_arcIntegrand hri hx, arcMajorant_def, div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (mul_nonneg hri.le (inv_nonneg.mpr (mul_pos pi_pos hx).le))
      have hpow : (r i / x) ^ α ≤ x ^ (-α) := by
        rw [Real.div_rpow hri.le hx.le, Real.rpow_neg hx.le, ← one_div]
        exact div_le_div_of_nonneg_right (Real.rpow_le_one hri.le hri1.le hα.le)
          (Real.rpow_nonneg hx.le _)
      nlinarith [hri.le, hri1.le, Real.neg_one_le_sin ψ, Real.neg_one_le_cos (α * (ψ +
        π / 2 * θ)), Real.rpow_nonneg (div_nonneg hri.le hx.le) α]
    exact hbd.trans (by
      rw [sub_zero]
      exact (mul_le_mul_of_nonneg_left hφi (by positivity)).trans_eq
        (by dsimp only [C]; ring))
  have ht12 : Tendsto (fun i ↦ (((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..r i, loopIntLHS α θ x τ) +
      arcIntegral α θ x (r i) 0 (φ i)) l (𝓝 0) := by
    simpa only [add_zero] using ht1.add ht2
  refine ht12.congr' ?_
  filter_upwards [hr_pos] with i hri
  exact (G_sub_G0_eq hα hx hri (φ i) hG).symm

private lemma tendsto_G_sub_G0_re_zero_of_extremal {ι : Type*} {l : Filter ι} {α θ x r₀ φ₀ : ℝ}
    (hα : 0 < α) (hx : 0 < x) (hr₀ : 0 < r₀) {r φ : ι → ℝ} (hr_lim : Tendsto r l (𝓝 r₀))
    (hφ_lim : Tendsto φ l (𝓝 φ₀)) (him : ∀ τ : ℝ, (loopIntRHS α θ x φ₀ τ).re = 0)
    {G : ℂ → ℂ} (hG : ∀ w : ℂ, HasDerivAt G (contourH α θ x w) w) :
    Tendsto (fun i ↦ (((π * x : ℝ) : ℂ)⁻¹ * (G ((Real.log (r i) : ℂ) + I * (φ i : ℂ)) -
      (G 0 - ∫ τ in (0 : ℝ)..1, loopIntLHS α θ x τ))).re) l (𝓝 0) := by
  set G₀ : ℂ := G 0 - ∫ τ in (0 : ℝ)..1, loopIntLHS α θ x τ
  have hRHS_cont := continuous_loopIntRHS' hα θ x φ₀
  have hG_cont : Continuous G := Differentiable.continuous fun w ↦ (hG w).differentiableAt
  have hlim_eps : Tendsto (fun ε : ℝ ↦
      G ((Real.log r₀ : ℂ) + I * (φ₀ : ℂ)) - G ((Real.log ε : ℂ) + I * (φ₀ : ℂ)))
      (𝓝[>] 0) (𝓝 (G ((Real.log r₀ : ℂ) + I * (φ₀ : ℂ)) - G₀)) := by
    have ht := tendsto_G_sub_G0_zero_of_r_tendsto_zero (l := 𝓝[>] (0 : ℝ)) hα hx
      (r := id) (φ := fun _ ↦ φ₀) eventually_mem_nhdsWithin
      (tendsto_id.mono_left nhdsWithin_le_nhds) (Eventually.of_forall fun _ ↦ le_rfl) hG
    have ht0 : Tendsto (fun ε : ℝ ↦ G ((Real.log ε : ℂ) + I * (φ₀ : ℂ)) - G₀)
        (𝓝[>] 0) (𝓝 0) := by
      have hmul := ht.const_mul ((π * x : ℝ) : ℂ)
      rw [mul_zero] at hmul
      refine hmul.congr fun ε ↦ ?_
      dsimp only [id, G₀]
      rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (mul_pos pi_pos hx).ne'),
        one_mul]
    have hG_eps : Tendsto (fun ε : ℝ ↦ G ((Real.log ε : ℂ) + I * (φ₀ : ℂ))) (𝓝[>] 0) (𝓝 G₀) := by
      simpa only [sub_add_cancel, zero_add] using ht0.add_const G₀
    exact tendsto_const_nhds.sub hG_eps
  have hlim_int : Tendsto (fun ε : ℝ ↦
      G ((Real.log r₀ : ℂ) + I * (φ₀ : ℂ)) - G ((Real.log ε : ℂ) + I * (φ₀ : ℂ)))
      (𝓝[>] 0) (𝓝 (∫ τ in (0 : ℝ)..r₀, loopIntRHS α θ x φ₀ τ)) := by
    have hp : Tendsto (fun ε : ℝ ↦ ∫ τ in ε..r₀, loopIntRHS α θ x φ₀ τ)
        (𝓝[>] 0) (𝓝 (∫ τ in (0 : ℝ)..r₀, loopIntRHS α θ x φ₀ τ)) := by
      simpa only [← intervalIntegral.integral_symm] using
        ((intervalIntegral.continuous_primitive (fun a b ↦ hRHS_cont.intervalIntegrable a b)
          r₀).continuousAt (x := 0)).tendsto.neg.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    refine hp.congr' ?_
    filter_upwards [eventually_mem_nhdsWithin] with ε (hε : 0 < ε)
    have hftc : ∫ u in Real.log ε..Real.log r₀, contourH α θ x ((u : ℂ) + I * (φ₀ : ℂ)) =
        G ((Real.log r₀ : ℂ) + I * (φ₀ : ℂ)) - G ((Real.log ε : ℂ) + I * (φ₀ : ℂ)) := by
      have hd : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ (s : ℂ) + I * (φ₀ : ℂ)) 1 u := fun u ↦ by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const (I * (φ₀ : ℂ))
      have hint_u : IntervalIntegrable (fun u : ℝ ↦ contourH α θ x ((u : ℂ) + I * (φ₀ : ℂ)))
          volume (Real.log ε) (Real.log r₀) :=
        ((continuous_contourH α θ x).comp
          (by fun_prop : Continuous fun u : ℝ ↦ (u : ℂ) + I * (φ₀ : ℂ))).intervalIntegrable _ _
      simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ ((hG _).comp u (hd u)).congr_deriv (mul_one _)) hint_u
    rw [← hftc, integral_contourH_horiz hα hx hε hr₀]
  have hval : G ((Real.log r₀ : ℂ) + I * (φ₀ : ℂ)) - G₀ =
      ∫ τ in (0 : ℝ)..r₀, loopIntRHS α θ x φ₀ τ :=
    tendsto_nhds_unique hlim_eps hlim_int
  have hre0 : (((π * x : ℝ) : ℂ)⁻¹ * (G ((Real.log r₀ : ℂ) + I * (φ₀ : ℂ)) - G₀)).re = 0 := by
    have hre_int : (∫ τ in (0 : ℝ)..r₀, loopIntRHS α θ x φ₀ τ).re =
        ∫ τ in (0 : ℝ)..r₀, (loopIntRHS α θ x φ₀ τ).re :=
      (Complex.reCLM.intervalIntegral_comp_comm (hRHS_cont.intervalIntegrable 0 r₀)).symm
    rw [hval, ← Complex.ofReal_inv, Complex.re_ofReal_mul, hre_int,
      intervalIntegral.integral_congr (fun τ _ ↦ him τ), intervalIntegral.integral_zero, mul_zero]
  have hw_lim : Tendsto (fun i ↦ (Real.log (r i) : ℂ) + I * (φ i : ℂ)) l
      (𝓝 ((Real.log r₀ : ℂ) + I * (φ₀ : ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp
      ((Real.continuousAt_log hr₀.ne').tendsto.comp hr_lim)).add
      (tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp hφ_lim))
  have hfin : Tendsto (fun i ↦ (((π * x : ℝ) : ℂ)⁻¹ * (G ((Real.log (r i) : ℂ) + I * (φ i : ℂ)) -
      G₀)).re) l (𝓝 0) := by
    rw [← hre0]
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul ((hG_cont.continuousAt.tendsto.comp hw_lim).sub tendsto_const_nhds))
  exact hfin

private lemma tendsto_G_sub_G0_re_of_arc_zero {ι : Type*} {l : Filter ι} {α θ x : ℝ}
    (hnd : IsNonDegenerate α θ) (hx : 0 < x) {r φ : ι → ℝ} (hr_pos : ∀ᶠ i in l, 0 < r i)
    (hr_top : Tendsto r l atTop)
    (harc : Tendsto (fun i ↦ arcIntegral α θ x (r i) 0 (φ i)) l (𝓝 0)) {G : ℂ → ℂ}
    (hG : ∀ w : ℂ, HasDerivAt G (contourH α θ x w) w) :
    Tendsto (fun i ↦ (((π * x : ℝ) : ℂ)⁻¹ * (G ((Real.log (r i) : ℂ) + I * (φ i : ℂ)) -
      (G 0 - ∫ τ in (0 : ℝ)..1, loopIntLHS α θ x τ))).re) l
      (𝓝 (stdStableDensity α θ x)) := by
  have hint : Tendsto (fun i ↦ ((π * x : ℝ) : ℂ)⁻¹ *
      ∫ τ in (0 : ℝ)..r i, loopIntLHS α θ x τ) l
      (𝓝 (((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntLHS α θ x τ)) :=
    ((intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_loopIntLHS hnd hx)
      tendsto_id).comp hr_top).const_mul _
  have hsum : Tendsto (fun i ↦ ((π * x : ℝ) : ℂ)⁻¹ * (G ((Real.log (r i) : ℂ) + I * (φ i : ℂ)) -
      (G 0 - ∫ τ in (0 : ℝ)..1, loopIntLHS α θ x τ))) l
      (𝓝 (((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntLHS α θ x τ)) := by
    have hsum0 : Tendsto (fun i ↦ (((π * x : ℝ) : ℂ)⁻¹ *
        ∫ τ in (0 : ℝ)..r i, loopIntLHS α θ x τ) + arcIntegral α θ x (r i) 0 (φ i)) l
        (𝓝 (((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntLHS α θ x τ)) := by
      simpa only [add_zero] using hint.add harc
    refine hsum0.congr' ?_
    filter_upwards [hr_pos] with i hri
    exact (G_sub_G0_eq hnd.isAdmissible.alpha_pos hx hri (φ i) hG).symm
  have hd := stdStableDensity_eq_scaled_integral hnd hx
  simp only [← loopIntLHS_apply] at hd
  have hre : (((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntLHS α θ x τ).re =
      stdStableDensity α θ x := by
    rw [hd, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
  have hcomp := Complex.continuous_re.continuousAt.tendsto.comp hsum
  rw [hre] at hcomp
  exact hcomp

private lemma tendsto_r_div_x_mul_exp_neg {ι : Type*} {l : Filter ι} {α x c : ℝ} (hα : 0 < α)
    (hc : 0 < c) {r : ι → ℝ} (hrx : Tendsto (fun i ↦ r i / x) l atTop) :
    Tendsto (fun i ↦ (r i / x) * Real.exp (-(c * (r i / x) ^ α))) l (𝓝 0) := by
  have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / α) c hc).comp
    ((tendsto_rpow_atTop hα).comp hrx)
  refine ht.congr' ?_
  filter_upwards [hrx.eventually_gt_atTop 0] with i hi
  dsimp only [Function.comp_def]
  rw [← Real.rpow_mul hi.le, mul_one_div_cancel hα.ne', Real.rpow_one, neg_mul]

private lemma tendsto_sin_mul_div_sin (α : ℝ) :
    Tendsto (fun u : ℝ ↦ Real.sin (α * u) / Real.sin u) (𝓝[>] 0) (𝓝 α) := by
  have hd1 : HasDerivAt (fun u : ℝ ↦ Real.sin (α * u)) α 0 := by
    simpa [Real.cos_zero] using ((hasDerivAt_id (0 : ℝ)).const_mul α).sin
  have hsub : Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun _ hx ↦ hx.ne'
  have h1 : Tendsto (fun u : ℝ ↦ Real.sin (α * u) / u) (𝓝[>] 0) (𝓝 α) := by
    have ts := hd1.tendsto_slope_zero.mono_left (nhdsWithin_mono (0 : ℝ) hsub)
    simpa [slope_def_field, Real.sin_zero, sub_zero, div_eq_mul_inv, mul_comm] using ts
  have h2 : Tendsto (fun u : ℝ ↦ Real.sin u / u) (𝓝[>] 0) (𝓝 1) := by
    have ts := (Real.hasDerivAt_sin 0).tendsto_slope_zero.mono_left
      (nhdsWithin_mono (0 : ℝ) hsub)
    simpa [slope_def_field, Real.sin_zero, sub_zero, Real.cos_zero,
      div_eq_mul_inv, mul_comm] using ts
  have h12 : Tendsto ((fun u : ℝ ↦ Real.sin (α * u) / u) / (fun u : ℝ ↦ Real.sin u / u))
      (𝓝[>] 0) (𝓝 α) := by
    simpa only [div_one] using h1.div h2 one_ne_zero
  refine h12.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with u (hu : 0 < u)
  dsimp only [Pi.div_apply]
  rw [div_div_div_cancel_right₀ hu.ne']

private lemma tendsto_G_sub_G0_re_upper_lt_one {α θ x : ℝ} (h : IsAdmissible α θ) (hα0 : 0 < α)
    (hα1 : α < 1) (hθ : -1 < θ) (hx : 0 < x) {G : ℂ → ℂ}
    (hG : ∀ w : ℂ, HasDerivAt G (contourH α θ x w) w) :
    Tendsto (fun φ ↦ (((π * x : ℝ) : ℂ)⁻¹ * (G (wCurve α θ x φ) -
      (G 0 - ∫ τ in (0 : ℝ)..1, loopIntLHS α θ x τ))).re) (𝓝[<] (π / 2))
      (𝓝 (stdStableDensity α θ x)) := by
  have hnd : IsNonDegenerate α θ := (isNonDegenerate_iff α θ).mpr ⟨h, fun h1 ↦ hα1.ne h1.1⟩
  have hr_pos : ∀ᶠ φ in 𝓝[<] (π / 2), 0 < rCurve α θ x φ :=
    Filter.Eventually.mono (Ioo_mem_nhdsLT (by nlinarith [pi_pos, hθ] : -π * θ / 2 < π / 2))
      fun _ hφ ↦ rCurve_pos h hα1.ne hx hφ
  have hr_top : Tendsto (rCurve α θ x) (𝓝[<] (π / 2)) atTop := by
    set β : ℝ := α * (π / 2 + π / 2 * θ)
    have h1 : π / 2 + π / 2 * θ ≤ π := by nlinarith [pi_pos, h.theta_le_one]
    have hβ_pos : 0 < β := mul_pos hα0 (by nlinarith [pi_pos, hθ])
    have hβ_lt : β < π := by dsimp only [β]; nlinarith [pi_pos, hα0, hα1, h1]
    have hsin : Tendsto (fun φ : ℝ ↦ Real.sin (α * (φ + π / 2 * θ))) (𝓝[<] (π / 2))
        (𝓝 (Real.sin β)) :=
      ((by fun_prop : Continuous fun φ : ℝ ↦
        Real.sin (α * (φ + π / 2 * θ))).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hcos_lim : Tendsto Real.cos (𝓝[<] (π / 2)) (𝓝[>] 0) := by
      have hcos0 : Tendsto Real.cos (𝓝 (π / 2)) (𝓝 0) := by
        simpa [Real.cos_pi_div_two] using (Real.continuous_cos.continuousAt (x := π / 2)).tendsto
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hcos0.mono_left nhdsWithin_le_nhds)
        (Filter.Eventually.mono (Ioo_mem_nhdsLT (by linarith [pi_pos] : -(π / 2) < π / 2))
          fun _ hφ ↦ Real.cos_pos_of_mem_Ioo hφ)
    have hs_top : Tendsto (fun φ : ℝ ↦ sAngle φ α θ) (𝓝[<] (π / 2)) atTop := by
      simpa [sAngle, div_eq_mul_inv] using hsin.pos_mul_atTop
        (Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt) (tendsto_inv_nhdsGT_zero.comp hcos_lim)
    exact ((tendsto_rpow_atTop (div_pos one_pos (sub_pos.mpr hα1))).comp hs_top).const_mul_atTop
      (Real.rpow_pos_of_pos hx _)
  have harc : Tendsto (fun φ : ℝ ↦ arcIntegral α θ x (rCurve α θ x φ) 0 φ) (𝓝[<] (π / 2))
      (𝓝 0) := by
    set δ := min (π / 2) (π * (1 - α) / (4 * α))
    set s₀ := min (Real.sin δ) (Real.sin (π / 4))
    have hδ0 : 0 < δ :=
      lt_min (by positivity) (div_pos (mul_pos pi_pos (sub_pos.mpr hα1)) (by positivity))
    have hs₀ : 0 < s₀ := lt_min
      (Real.sin_pos_of_pos_of_lt_pi hδ0 ((min_le_left _ _).trans_lt (by linarith [pi_pos])))
      (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [pi_pos]))
    have hc₁ : 0 < Real.cos (π / 4 * (1 + α)) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    have hratio : ∀ᶠ φ in 𝓝[<] (π / 2), x ^ (-α) * (rCurve α θ x φ) ^ (α - 1) ≤ s₀ / 2 := by
      have hrat0 : Tendsto (fun r : ℝ ↦ x ^ (-α) * r ^ (α - 1)) atTop (𝓝 0) := by
        simpa [mul_zero, neg_sub] using (tendsto_rpow_neg_atTop
          (sub_pos.mpr hα1)).const_mul (x ^ (-α))
      exact (hrat0.comp hr_top).eventually (ge_mem_nhds (half_pos hs₀))
    have h1 := (tendsto_r_div_x_mul_exp_neg hα0 hc₁ (hr_top.atTop_div_const hx)).const_mul π⁻¹
    have h2 : Tendsto (fun φ : ℝ ↦ (π * x)⁻¹ *
        (rCurve α θ x φ * Real.exp (-(s₀ / 2 * rCurve α θ x φ)))) (𝓝[<] (π / 2)) (𝓝 0) := by
      have ht := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (s₀ / 2) (half_pos hs₀)).comp
        hr_top
      simpa [Real.rpow_one, mul_zero, neg_mul] using ht.const_mul (π * x)⁻¹
    have h12 : Tendsto (fun φ : ℝ ↦ (π / 2) * (π⁻¹ * ((rCurve α θ x φ / x) *
        Real.exp (-(Real.cos (π / 4 * (1 + α)) * (rCurve α θ x φ / x) ^ α))) + (π * x)⁻¹ *
          (rCurve α θ x φ * Real.exp (-(s₀ / 2 * rCurve α θ x φ))))) (𝓝[<] (π / 2)) (𝓝 0) := by
      simpa [mul_zero, add_zero] using (h1.add h2).const_mul (π / 2)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        h12 (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [Ioo_mem_nhdsLT (by linarith [pi_pos] : π / 4 < π / 2), hr_pos, hratio]
      with φ hφ hrφ hrat
    have hbd := norm_arcIntegral_le_of_lt_one hα0 hα1 h.abs_theta_le_one le_rfl
      (by linarith [pi_pos, hφ.1]) (hφ.2.trans (by linarith [pi_pos])) hrφ hx
    have hsin_le : s₀ ≤ min (Real.sin δ) (Real.sin φ) :=
      le_min (min_le_left _ _) ((min_le_right _ _).trans
        (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hφ.2.le hφ.1.le))
    have hrx_pow : (rCurve α θ x φ / x) ^ α ≤ s₀ / 2 * rCurve α θ x φ := by
      have : (rCurve α θ x φ / x) ^ α =
        rCurve α θ x φ * (x ^ (-α) * (rCurve α θ x φ) ^ (α - 1)) := by
        rw [Real.div_rpow hrφ.le hx.le, Real.rpow_neg hx.le, Real.rpow_sub hrφ, Real.rpow_one]
        field_simp [hrφ.ne']
      nlinarith [mul_le_mul_of_nonneg_left hrat hrφ.le]
    have hexp1 : Real.exp (-(rCurve α θ x φ * min (Real.sin δ) (Real.sin φ)) +
        (rCurve α θ x φ / x) ^ α) ≤ Real.exp (-(s₀ / 2 * rCurve α θ x φ)) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hsin_le hrφ.le])
    refine hbd.trans (le_trans (mul_le_mul (by linarith [hφ.2] : φ - 0 ≤ π / 2)
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hexp1) (by positivity))
      (by positivity) (by positivity)) ?_)
    apply le_of_eq; ring
  exact tendsto_G_sub_G0_re_of_arc_zero hnd hx hr_pos hr_top harc hG

private lemma tendsto_G_sub_G0_re_lower_lt_one {α θ x : ℝ} (h : IsAdmissible α θ) (hα0 : 0 < α)
    (hα1 : α < 1) (hθ : -1 < θ) (hx : 0 < x) {G : ℂ → ℂ}
    (hG : ∀ w : ℂ, HasDerivAt G (contourH α θ x w) w) :
    Tendsto (fun φ ↦ (((π * x : ℝ) : ℂ)⁻¹ * (G (wCurve α θ x φ) -
      (G 0 - ∫ τ in (0 : ℝ)..1, loopIntLHS α θ x τ))).re) (𝓝[>] (-π * θ / 2)) (𝓝 0) := by
  rcases lt_or_eq_of_le h.theta_le_one with hθ_lt | rfl
  · have hcos_pos : 0 < Real.cos (-π * θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    have hs_lim : Tendsto (fun φ : ℝ ↦ sAngle φ α θ) (𝓝[>] (-π * θ / 2)) (𝓝 0) := by
      have hcont : Continuous fun φ : ℝ ↦ Real.sin (α * (φ + π / 2 * θ)) := by fun_prop
      have hnum0 : Tendsto (fun φ : ℝ ↦ Real.sin (α * (φ + π / 2 * θ)))
          (𝓝 (-π * θ / 2)) (𝓝 0) := by
        simpa [show α * (-(π * θ) / 2 + π / 2 * θ) = 0 by ring, Real.sin_zero] using
          (hcont.continuousAt (x := -π * θ / 2)).tendsto
      have hden : Tendsto Real.cos (𝓝[>] (-π * θ / 2)) (𝓝 (Real.cos (-π * θ / 2))) :=
        Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hdiv : Tendsto (fun φ : ℝ ↦ Real.sin (α * (φ + π / 2 * θ)) / Real.cos φ)
          (𝓝[>] (-π * θ / 2)) (𝓝 0) := by
        simpa only [Pi.div_def, zero_div] using
          (hnum0.mono_left nhdsWithin_le_nhds).div hden hcos_pos.ne'
      exact hdiv
    have hr_lim : Tendsto (rCurve α θ x) (𝓝[>] (-π * θ / 2)) (𝓝 0) := by
      have hrp := (Real.continuousAt_rpow_const 0 (1 / (1 - α))
        (Or.inr (div_pos one_pos (sub_pos.mpr hα1)).le)).tendsto.comp hs_lim
      rw [Real.zero_rpow (div_pos one_pos (sub_pos.mpr hα1)).ne'] at hrp
      rw [rCurve_eq]
      simpa only [Function.comp_def, mul_zero] using hrp.const_mul (x ^ (α / (α - 1)))
    have hmem : ∀ᶠ φ in 𝓝[>] (-π * θ / 2), φ ∈ Ioo (-π * θ / 2) (π / 2) :=
      Ioo_mem_nhdsGT (by nlinarith [pi_pos])
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_G_sub_G0_zero_of_r_tendsto_zero hα0 hx
        (hmem.mono fun _ hφ ↦ rCurve_pos h hα1.ne hx hφ) hr_lim
        (hmem.mono fun _ hφ ↦ abs_le.mpr
          ⟨(zolotarev_angle_bounds h hα1.ne hφ).1.1.le,
            (zolotarev_angle_bounds h hα1.ne hφ).1.2.le⟩) hG)
  · rw [show -π * (1 : ℝ) / 2 = -(π / 2) by ring]
    have hshift : Tendsto (fun φ : ℝ ↦ φ + π / 2) (𝓝[>] (-(π / 2))) (𝓝[>] 0) := by
      have hcont : Continuous fun φ : ℝ ↦ φ + π / 2 := by fun_prop
      have ht0 : Tendsto (fun φ : ℝ ↦ φ + π / 2) (𝓝 (-(π / 2))) (𝓝 0) := by
        simpa using (hcont.continuousAt (x := -(π / 2))).tendsto
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (ht0.mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun φ (hφ : -(π / 2) < φ) ↦ by
          change 0 < φ + π / 2; linarith)
    have hs_lim : Tendsto (fun φ : ℝ ↦ sAngle φ α 1) (𝓝[>] (-(π / 2))) (𝓝 α) := by
      have heq : (fun φ : ℝ ↦ sAngle φ α 1) =
          fun φ : ℝ ↦ Real.sin (α * (φ + π / 2)) / Real.sin (φ + π / 2) := by
        funext φ; rw [sAngle, mul_one, ← Real.cos_sub_pi_div_two (φ + π / 2)]; congr 2; ring
      rw [heq]; exact (tendsto_sin_mul_div_sin α).comp hshift
    have hr₀ : 0 < x ^ (α / (α - 1)) * α ^ (1 / (1 - α)) := by positivity
    have him : ∀ τ : ℝ, (loopIntRHS α 1 x (-(π / 2)) τ).re = 0 := fun τ ↦ by
      rw [loopIntRHS_apply]
      have hcexp : cexp (I * ((-(π / 2) : ℝ) : ℂ)) = -I := by
        rw [mul_comm, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat, neg_mul,
          Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
      have hI : I * (τ : ℂ) * (-I) = (τ : ℂ) := by
        rw [mul_neg, mul_right_comm, Complex.I_mul_I]; ring
      rw [hcexp, show α * (-(π / 2) + π / 2 * 1) = 0 by ring, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one, hI, add_comm _ (I * _), Complex.exp_add, hcexp,
        show (τ : ℂ) - (((τ / x : ℝ) ^ α : ℝ) : ℂ) = ((τ - (τ / x) ^ α : ℝ) : ℂ) by
          push_cast; ring, ← Complex.ofReal_exp]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
        Complex.I_re]
      ring
    have hr_lim : Tendsto (rCurve α 1 x) (𝓝[>] (-(π / 2)))
        (𝓝 (x ^ (α / (α - 1)) * α ^ (1 / (1 - α)))) := by
      rw [rCurve_eq]
      exact tendsto_const_nhds.mul ((Real.continuousAt_rpow_const α (1 / (1 - α))
        (Or.inl hα0.ne')).tendsto.comp hs_lim)
    exact tendsto_G_sub_G0_re_zero_of_extremal hα0 hx hr₀ hr_lim
      (tendsto_id.mono_left nhdsWithin_le_nhds) him hG

private lemma cos_ge_min_endpoints_Icc {a b u : ℝ} (ha : -(π / 2) ≤ a) (hau : a ≤ u)
    (hub : u ≤ b) (hb : b ≤ π / 2) : min (Real.cos a) (Real.cos b) ≤ Real.cos u := by
  rcases le_total u 0 with hu0 | hu0
  · rw [← Real.cos_neg a, ← Real.cos_neg u]
    exact (min_le_left _ _).trans
      (Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith))
  · exact (min_le_right _ _).trans
      (Real.cos_le_cos_of_nonneg_of_le_pi hu0 (by linarith [pi_pos]) hub)

private lemma tendsto_G_sub_G0_re_lower_gt_one {α θ x : ℝ} (h : IsAdmissible α θ) (hα1 : 1 < α)
    (hx : 0 < x) {G : ℂ → ℂ} (hG : ∀ w : ℂ, HasDerivAt G (contourH α θ x w) w) :
    Tendsto (fun φ ↦ (((π * x : ℝ) : ℂ)⁻¹ * (G (wCurve α θ x φ) -
      (G 0 - ∫ τ in (0 : ℝ)..1, loopIntLHS α θ x τ))).re) (𝓝[>] (-π * θ / 2))
      (𝓝 (stdStableDensity α θ x)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hnd : IsNonDegenerate α θ := (isNonDegenerate_iff α θ).mpr ⟨h, fun h1 ↦ hα1.ne' h1.1⟩
  have hθ2 : |θ| ≤ 2 / α - 1 := h.abs_theta_le_two_div_sub_one
  have h2_lt : 2 / α - 1 < 1 := by
    rw [sub_lt_iff_lt_add, one_add_one_eq_two, div_lt_iff₀ hα0]; linarith
  have hθ_lt : |θ| < 1 := hθ2.trans_lt h2_lt
  have hmem : ∀ᶠ φ in 𝓝[>] (-π * θ / 2), φ ∈ Ioo (-π * θ / 2) (π / 2) :=
    Ioo_mem_nhdsGT (by nlinarith [pi_pos, (abs_lt.mp hθ_lt).1])
  have hr_pos : ∀ᶠ φ in 𝓝[>] (-π * θ / 2), 0 < rCurve α θ x φ :=
    hmem.mono fun _ hφ ↦ rCurve_pos h hα1.ne' hx hφ
  have hr_top : Tendsto (rCurve α θ x) (𝓝[>] (-π * θ / 2)) atTop := by
    have hcos_pos : 0 < Real.cos (-π * θ / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos, (abs_lt.mp hθ_lt).2],
        by nlinarith [pi_pos, (abs_lt.mp hθ_lt).1]⟩
    have hs_lim : Tendsto (fun φ : ℝ ↦ sAngle φ α θ) (𝓝[>] (-π * θ / 2)) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (hmem.mono fun _ hφ ↦ sAngle_pos h hα1.ne' hφ)
      have hcont : Continuous fun φ : ℝ ↦ Real.sin (α * (φ + π / 2 * θ)) := by fun_prop
      have hnum0 : Tendsto (fun φ : ℝ ↦ Real.sin (α * (φ + π / 2 * θ)))
          (𝓝 (-π * θ / 2)) (𝓝 0) := by
        simpa [show α * (-(π * θ) / 2 + π / 2 * θ) = 0 by ring, Real.sin_zero] using
          (hcont.continuousAt (x := -π * θ / 2)).tendsto
      have hdiv : Tendsto (fun φ : ℝ ↦ Real.sin (α * (φ + π / 2 * θ)) / Real.cos φ)
          (𝓝[>] (-π * θ / 2)) (𝓝 0) := by
        simpa only [Pi.div_def, zero_div] using (hnum0.mono_left nhdsWithin_le_nhds).div
          (Real.continuous_cos.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hcos_pos.ne'
      exact hdiv
    have hpow : Tendsto (fun φ : ℝ ↦ (sAngle φ α θ) ^ (1 / (1 - α)))
        (𝓝[>] (-π * θ / 2)) atTop := by
      refine ((tendsto_rpow_atTop (div_pos one_pos (sub_pos.mpr hα1))).comp
        (tendsto_inv_nhdsGT_zero.comp hs_lim)).congr' (hmem.mono fun φ hφ ↦ ?_)
      dsimp only [Function.comp_def]
      have hs_nonneg : 0 ≤ sAngle φ α θ := (sAngle_pos h hα1.ne' hφ).le
      rw [one_div, Real.inv_rpow hs_nonneg, ← Real.rpow_neg hs_nonneg]
      congr 1; field_simp [sub_ne_zero.mpr hα1.ne, sub_ne_zero.mpr hα1.ne']; ring
    exact hpow.const_mul_atTop (Real.rpow_pos_of_pos hx _)
  have harc : Tendsto (fun φ : ℝ ↦ arcIntegral α θ x (rCurve α θ x φ) 0 φ) (𝓝[>] (-π * θ / 2))
      (𝓝 0) := by
    set a₀ : ℝ := min 0 (-π * θ / 2); set m : ℝ := max 0 (-π * θ / 2)
    set b_lim : ℝ := π / (2 * α) - π / 2 * θ; set b₀ : ℝ := (m + b_lim) / 2
    have hαθ_abs : α * |θ| ≤ 2 - α :=
      (mul_le_mul_of_nonneg_left hθ2 hα0.le).trans_eq (by field_simp [hα0.ne'])
    have hαθ_ge : -(2 - α) ≤ α * θ := by
      have := mul_le_mul_of_nonneg_left (neg_le_abs θ) hα0.le; linarith
    have hαθ_le : α * θ ≤ 2 - α :=
      (mul_le_mul_of_nonneg_left (le_abs_self θ) hα0.le).trans hαθ_abs
    have hb_pos : 0 < b_lim := by
      have : α * b_lim = π / 2 - π / 2 * (α * θ) := by simp only [b_lim]; field_simp [hα0.ne']
      exact pos_of_mul_pos_right (by nlinarith [pi_pos]) hα0.le
    have hθ_blim : -π * θ / 2 < b_lim := by
      have : b_lim - (-π * θ / 2) = π / (2 * α) := by simp only [b_lim]; ring
      linarith [div_pos pi_pos (mul_pos two_pos hα0)]
    have hm_lt_b₀ : m < b₀ := by dsimp only [b₀]; linarith [max_lt hb_pos hθ_blim]
    have hb₀_lt : b₀ < b_lim := by dsimp only [b₀]; linarith [max_lt hb_pos hθ_blim]
    have ha₀_gt : -π / (2 * α) - π / 2 * θ < a₀ := by
      have hdiff : -π * θ / 2 - (-π / (2 * α) - π / 2 * θ) = π / (2 * α) := by ring
      have hmul : α * (-π / (2 * α) - π / 2 * θ) = -π / 2 - π / 2 * (α * θ) := by
        field_simp [hα0.ne']
      exact lt_min (neg_of_mul_neg_right (by nlinarith [pi_pos]) hα0.le)
        (by linarith [div_pos pi_pos (mul_pos two_pos hα0)])
    have hαa₀ : -(π / 2) < α * (a₀ + π / 2 * θ) := by
      have : α * (-π / (2 * α) - π / 2 * θ + π / 2 * θ) = -(π / 2) := by
        field_simp [hα0.ne']; ring
      nlinarith [mul_lt_mul_of_pos_left ha₀_gt hα0]
    have hαb₀ : α * (b₀ + π / 2 * θ) < π / 2 := by
      have : α * (b_lim + π / 2 * θ) = π / 2 := by
        simp only [b_lim]; field_simp [hα0.ne']; ring
      nlinarith [mul_lt_mul_of_pos_left hb₀_lt hα0]
    have ha₀_le_b₀ : a₀ ≤ b₀ := (min_le_left 0 _).trans ((le_max_left 0 _).trans hm_lt_b₀.le)
    set c₀ : ℝ := min (Real.cos (α * (a₀ + π / 2 * θ))) (Real.cos (α * (b₀ + π / 2 * θ)))
    have hc₀ : 0 < c₀ := lt_min
      (Real.cos_pos_of_mem_Ioo ⟨hαa₀, by linarith [mul_le_mul_of_nonneg_left ha₀_le_b₀ hα0.le]⟩)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_le_mul_of_nonneg_left ha₀_le_b₀ hα0.le], hαb₀⟩)
    have hrec : ∀ᶠ φ in 𝓝[>] (-π * θ / 2),
        rCurve α θ x φ / (rCurve α θ x φ / x) ^ α ≤ c₀ / 2 := by
      have ht : Tendsto (fun r : ℝ ↦ x ^ α * r ^ (1 - α)) atTop (𝓝 0) := by
        simpa [mul_zero, neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hα1)).const_mul
          (x ^ α)
      refine (((ht.comp hr_top).eventually (ge_mem_nhds (half_pos hc₀))).and hr_pos).mono
        fun φ ⟨hle, hrφ⟩ ↦ ?_
      refine le_trans (le_of_eq ?_) hle
      dsimp only [Function.comp_def]
      rw [Real.div_rpow hrφ.le hx.le, Real.rpow_sub hrφ, Real.rpow_one]
      field_simp [hrφ.ne', (Real.rpow_pos_of_pos hx α).ne']
    have ht_lim := ((tendsto_r_div_x_mul_exp_neg hα0 (half_pos hc₀)
      (hr_top.atTop_div_const hx)).const_mul π⁻¹).const_mul (b₀ - a₀)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa [mul_zero] using ht_lim) (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [Ioo_mem_nhdsGT (lt_of_le_of_lt (le_max_right 0 _) hm_lt_b₀), hr_pos, hrec]
      with φ hφ hrφ hrec_φ
    have hmem_φ : φ ∈ Icc a₀ b₀ := ⟨(min_le_right 0 _).trans hφ.1.le, hφ.2.le⟩
    have hmem_0 : (0 : ℝ) ∈ Icc a₀ b₀ := ⟨min_le_left 0 _, (le_max_left 0 _).trans hm_lt_b₀.le⟩
    have hnorm_eq : ‖arcIntegral α θ x (rCurve α θ x φ) 0 φ‖ =
        ‖arcIntegral α θ x (rCurve α θ x φ) (min 0 φ) (max 0 φ)‖ := by
      rcases le_total 0 φ with hle | hge
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hge, max_eq_left hge, arcIntegral_swap, norm_neg]
    rw [hnorm_eq]
    have hmin_le : min 0 φ ≤ max 0 φ := min_le_max
    have hbd_int : ‖arcIntegral α θ x (rCurve α θ x φ) (min 0 φ) (max 0 φ)‖ ≤
        (max 0 φ - min 0 φ) * (π⁻¹ * ((rCurve α θ x φ / x) *
          Real.exp (-(c₀ / 2 * (rCurve α θ x φ / x) ^ α)))) := by
      refine (norm_arcIntegral_le hrφ hx hmin_le).trans ?_
      refine (intervalIntegral.integral_mono_on hmin_le
        (Continuous.intervalIntegrable (by simp only [arcMajorant_def]; fun_prop) _ _)
        (intervalIntegrable_const (c := π⁻¹ * ((rCurve α θ x φ / x) *
          Real.exp (-(c₀ / 2 * (rCurve α θ x φ / x) ^ α))))) fun ψ hψ ↦ ?_).trans_eq
        (by simp [smul_eq_mul]; ring)
      have hψ_mem : ψ ∈ Icc a₀ b₀ :=
        ⟨(le_min hmem_0.1 hmem_φ.1).trans hψ.1, hψ.2.trans (max_le hmem_0.2 hmem_φ.2)⟩
      have hcos_ψ : c₀ ≤ Real.cos (α * (ψ + π / 2 * θ)) :=
        cos_ge_min_endpoints_Icc hαa₀.le (by nlinarith [hψ_mem.1]) (by nlinarith [hψ_mem.2])
          hαb₀.le
      have hrxp : 0 < (rCurve α θ x φ / x) ^ α := Real.rpow_pos_of_pos (div_pos hrφ hx) α
      have h1 : -(rCurve α θ x φ * Real.sin ψ) ≤ rCurve α θ x φ := by
        nlinarith [hrφ.le, Real.neg_one_le_sin ψ]
      have h2 : c₀ * (rCurve α θ x φ / x) ^ α ≤
          (rCurve α θ x φ / x) ^ α * Real.cos (α * (ψ + π / 2 * θ)) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left hcos_ψ hrxp.le
      have h3 : rCurve α θ x φ ≤ c₀ / 2 * (rCurve α θ x φ / x) ^ α :=
        calc rCurve α θ x φ = rCurve α θ x φ / (rCurve α θ x φ / x) ^ α *
              (rCurve α θ x φ / x) ^ α := by field_simp [hrxp.ne']
          _ ≤ c₀ / 2 * (rCurve α θ x φ / x) ^ α := mul_le_mul_of_nonneg_right hrec_φ hrxp.le
      calc arcMajorant ψ (rCurve α θ x φ) x α θ
          = rCurve α θ x φ / (π * x) * Real.exp (-(rCurve α θ x φ * Real.sin ψ) -
              (rCurve α θ x φ / x) ^ α * Real.cos (α * (ψ + π / 2 * θ))) :=
            arcMajorant_def _ _ _ _ _
        _ ≤ rCurve α θ x φ / (π * x) * Real.exp (-(c₀ / 2 * (rCurve α θ x φ / x) ^ α)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
              (div_nonneg hrφ.le (mul_pos pi_pos hx).le)
        _ = π⁻¹ * (rCurve α θ x φ / x * Real.exp (-(c₀ / 2 * (rCurve α θ x φ / x) ^ α))) := by
            ring
    exact hbd_int.trans (mul_le_mul_of_nonneg_right
      (by linarith [le_min hmem_0.1 hmem_φ.1, max_le hmem_0.2 hmem_φ.2]) (by positivity))
  exact tendsto_G_sub_G0_re_of_arc_zero hnd hx hr_pos hr_top harc hG

private lemma tendsto_G_sub_G0_re_upper_gt_one {α θ x : ℝ} (h : IsAdmissible α θ) (hα1 : 1 < α)
    (hx : 0 < x) {G : ℂ → ℂ} (hG : ∀ w : ℂ, HasDerivAt G (contourH α θ x w) w) :
    Tendsto (fun φ ↦ (((π * x : ℝ) : ℂ)⁻¹ * (G (wCurve α θ x φ) -
      (G 0 - ∫ τ in (0 : ℝ)..1, loopIntLHS α θ x τ))).re) (𝓝[<] (π / 2)) (𝓝 0) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hθ2 : θ ≤ 2 / α - 1 := (abs_le.mp h.abs_theta_le_two_div_sub_one).2
  have hθ_ge : -(2 / α - 1) ≤ θ := (abs_le.mp h.abs_theta_le_two_div_sub_one).1
  rcases lt_or_eq_of_le hθ2 with hθ_lt | rfl
  · set β : ℝ := α * (π / 2 + π / 2 * θ)
    have h1 : 2 - 2 / α ≤ 1 + θ := by linarith
    have h2 : 0 < 2 - 2 / α := by rw [sub_pos, div_lt_iff₀ hα0]; linarith
    have hβ_pos : 0 < β := by
      dsimp only [β]
      rw [show π / 2 + π / 2 * θ = π / 2 * (1 + θ) by ring]
      exact mul_pos hα0 (mul_pos pi_div_two_pos (by linarith))
    have hβ_lt : β < π := by
      have hα_mul : α * (1 + θ) < 2 := by
        have := mul_lt_mul_of_pos_left (show 1 + θ < 2 / α by linarith) hα0
        rwa [mul_div_cancel₀ _ hα0.ne'] at this
      dsimp only [β]; nlinarith [pi_pos]
    have hsin : Tendsto (fun φ : ℝ ↦ Real.sin (α * (φ + π / 2 * θ))) (𝓝[<] (π / 2))
        (𝓝 (Real.sin β)) :=
      ((by fun_prop : Continuous fun φ : ℝ ↦
        Real.sin (α * (φ + π / 2 * θ))).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hcos_lim : Tendsto Real.cos (𝓝[<] (π / 2)) (𝓝[>] 0) := by
      have hcos0 : Tendsto Real.cos (𝓝 (π / 2)) (𝓝 0) := by
        simpa [Real.cos_pi_div_two] using (Real.continuous_cos.continuousAt (x := π / 2)).tendsto
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hcos0.mono_left nhdsWithin_le_nhds)
        (Filter.Eventually.mono (Ioo_mem_nhdsLT (by linarith [pi_pos] : -(π / 2) < π / 2))
          fun _ hφ ↦ Real.cos_pos_of_mem_Ioo hφ)
    have hs_top : Tendsto (fun φ : ℝ ↦ sAngle φ α θ) (𝓝[<] (π / 2)) atTop := by
      simpa [sAngle, div_eq_mul_inv] using hsin.pos_mul_atTop
        (Real.sin_pos_of_pos_of_lt_pi hβ_pos hβ_lt) (tendsto_inv_nhdsGT_zero.comp hcos_lim)
    have hr_lim : Tendsto (rCurve α θ x) (𝓝[<] (π / 2)) (𝓝 0) := by
      have ht : Tendsto (fun φ : ℝ ↦ (sAngle φ α θ) ^ (1 / (1 - α))) (𝓝[<] (π / 2)) (𝓝 0) := by
        refine ((tendsto_rpow_neg_atTop (div_pos one_pos (sub_pos.mpr hα1))).comp hs_top).congr
          fun φ ↦ ?_
        dsimp only [Function.comp_def]
        have hexp : -(1 / (α - 1)) = 1 / (1 - α) := by
          field_simp [sub_ne_zero.mpr hα1.ne', sub_ne_zero.mpr hα1.ne]
          ring
        rw [hexp]
      rw [rCurve_eq]
      simpa only [mul_zero] using ht.const_mul (x ^ (α / (α - 1)))
    have hmem : ∀ᶠ φ in 𝓝[<] (π / 2), φ ∈ Ioo (-π * θ / 2) (π / 2) :=
      Ioo_mem_nhdsLT (by
        have h2lt : 2 / α - 1 < 1 := by
          rw [sub_lt_iff_lt_add, one_add_one_eq_two, div_lt_iff₀ hα0]; linarith
        nlinarith [pi_pos, hθ_ge])
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (tendsto_G_sub_G0_zero_of_r_tendsto_zero hα0 hx
        (hmem.mono fun _ hφ ↦ rCurve_pos h hα1.ne' hx hφ) hr_lim
        (hmem.mono fun _ hφ ↦ abs_le.mpr
          ⟨(zolotarev_angle_bounds h hα1.ne' hφ).1.1.le,
            (zolotarev_angle_bounds h hα1.ne' hφ).1.2.le⟩) hG)
  · have hshift : Tendsto (fun φ : ℝ ↦ π / 2 - φ) (𝓝[<] (π / 2)) (𝓝[>] 0) := by
      have hcont : Continuous fun φ : ℝ ↦ π / 2 - φ := by fun_prop
      have ht0 : Tendsto (fun φ : ℝ ↦ π / 2 - φ) (𝓝 (π / 2)) (𝓝 0) := by
        simpa using (hcont.continuousAt (x := π / 2)).tendsto
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (ht0.mono_left nhdsWithin_le_nhds)
        (eventually_mem_nhdsWithin.mono fun φ (hφ : φ < π / 2) ↦ by change 0 < π / 2 - φ; linarith)
    have hs_lim : Tendsto (fun φ : ℝ ↦ sAngle φ α (2 / α - 1)) (𝓝[<] (π / 2)) (𝓝 α) := by
      have heq : (fun φ : ℝ ↦ sAngle φ α (2 / α - 1)) =
          fun φ : ℝ ↦ Real.sin (α * (π / 2 - φ)) / Real.sin (π / 2 - φ) := by
        funext φ
        rw [sAngle, ← Real.sin_pi_sub (α * (π / 2 - φ)), ← Real.cos_pi_div_two_sub (π / 2 - φ)]
        congr 2
        · field_simp [hα0.ne']; ring
        · ring
      rw [heq]; exact (tendsto_sin_mul_div_sin α).comp hshift
    have hr₀ : 0 < x ^ (α / (α - 1)) * α ^ (1 / (1 - α)) := by positivity
    have him : ∀ τ : ℝ, (loopIntRHS α (2 / α - 1) x (π / 2) τ).re = 0 := fun τ ↦ by
      rw [loopIntRHS_apply]
      have hpi2 : cexp (I * ((π / 2 : ℝ) : ℂ)) = I := by
        rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]
      have hαpi : cexp (I * ((α * (π / 2 + π / 2 * (2 / α - 1)) : ℝ) : ℂ)) = -1 := by
        rw [show α * (π / 2 + π / 2 * (2 / α - 1)) = π by field_simp [hα0.ne']; ring,
          mul_comm, Complex.exp_pi_mul_I]
      have hI : I * (τ : ℂ) * I = -(τ : ℂ) := by rw [mul_right_comm, Complex.I_mul_I]; ring
      rw [hpi2, hαpi, hI, add_comm, Complex.exp_add, hpi2,
        show -(τ : ℂ) - (((τ / x : ℝ) ^ α : ℝ) : ℂ) * -1 = (((τ / x) ^ α - τ : ℝ) : ℂ) by
          push_cast; ring, ← Complex.ofReal_exp]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        zero_mul]
      ring
    have hr_lim : Tendsto (rCurve α (2 / α - 1) x) (𝓝[<] (π / 2))
        (𝓝 (x ^ (α / (α - 1)) * α ^ (1 / (1 - α)))) := by
      rw [rCurve_eq]
      exact tendsto_const_nhds.mul ((Real.continuousAt_rpow_const α (1 / (1 - α))
        (Or.inl hα0.ne')).tendsto.comp hs_lim)
    exact tendsto_G_sub_G0_re_zero_of_extremal hα0 hx hr₀ hr_lim
      (tendsto_id.mono_left nhdsWithin_le_nhds) him hG

/-! ### Appendix Theorem `\ref{theorem:SSL_pdf}`, Item 1 and Integrability -/

private lemma zolotarev_pos_x_and_integrable {α θ x : ℝ} (h : IsAdmissible α θ) (hα1 : α ≠ 1)
    (hθ : -1 < θ) (hx : 0 < x) :
    IntegrableOn (fun φ ↦ Real.exp (-(x ^ (α / (α - 1)) * zolotarevU φ α θ)) *
      zolotarevU φ α θ * x ^ (1 / (α - 1))) (Ioc (-π * θ / 2) (π / 2)) ∧
      stdStableDensity α θ x = α / (π * |α - 1|) *
        ∫ φ in (-π * θ / 2)..(π / 2),
          Real.exp (-(x ^ (α / (α - 1)) * zolotarevU φ α θ)) *
            zolotarevU φ α θ * x ^ (1 / (α - 1)) := by
  have hα0 : 0 < α := h.alpha_pos
  set a : ℝ := -π * θ / 2; set b : ℝ := π / 2
  have hab : a < b := by dsimp only [a, b]; nlinarith [pi_pos, hθ]
  have hH_diff : Differentiable ℂ (contourH α θ x) := by
    change Differentiable ℂ fun w : ℂ ↦ cexp (w + I * cexp w -
      cexp ((α : ℂ) * (w - (Real.log x : ℂ))) * cexp (I * ((π / 2 * α * θ : ℝ) : ℂ)))
    fun_prop
  obtain ⟨G, hG_exact⟩ := hH_diff.isExactOn_univ
  have hG : ∀ w : ℂ, HasDerivAt G (contourH α θ x w) w := fun w ↦ hG_exact w (mem_univ w)
  let φ₁ : ℕ → ℝ := fun n ↦ a + (b - a) / (3 + n : ℝ)
  let φ₂ : ℕ → ℝ := fun n ↦ b - (b - a) / (3 + n : ℝ)
  have hbd_step : ∀ n : ℕ, 0 < (b - a) / (3 + n : ℝ) ∧ (b - a) / (3 + n : ℝ) ≤ (b - a) / 3 :=
    fun n ↦ ⟨div_pos (sub_pos.mpr hab) (by positivity),
      div_le_div_of_nonneg_left (sub_nonneg.mpr hab.le) (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
  have hφ₁_mem : ∀ n : ℕ, φ₁ n ∈ Ioo a b := fun n ↦
    ⟨by dsimp [φ₁]; linarith [(hbd_step n).1], by dsimp [φ₁]; linarith [(hbd_step n).2]⟩
  have hφ₂_mem : ∀ n : ℕ, φ₂ n ∈ Ioo a b := fun n ↦
    ⟨by dsimp [φ₂]; linarith [(hbd_step n).2], by dsimp [φ₂]; linarith [(hbd_step n).1]⟩
  have hφ₁₂ : ∀ n : ℕ, φ₁ n ≤ φ₂ n := fun n ↦ by dsimp [φ₁, φ₂]; linarith [(hbd_step n).2]
  have hfrac : Tendsto (fun n : ℕ ↦ (b - a) / (3 + n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hφ₁_lim : Tendsto φ₁ atTop (𝓝[>] a) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    _ (by simpa [add_zero] using tendsto_const_nhds.add hfrac)
    (Eventually.of_forall fun n ↦ (hφ₁_mem n).1)
  have hφ₂_lim : Tendsto φ₂ atTop (𝓝[<] b) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    _ (by simpa [sub_zero] using tendsto_const_nhds.sub hfrac)
    (Eventually.of_forall fun n ↦ (hφ₂_mem n).2)
  let f : ℝ → ℝ := fun φ ↦
    Real.exp (-(x ^ (α / (α - 1)) * zolotarevU φ α θ)) * zolotarevU φ α θ * x ^ (1 / (α - 1))
  have hf_cont : ContinuousOn f (Ioo a b) := by
    have hu := continuousOn_zolotarevU h hα1
    exact ((Real.continuous_exp.continuousOn.comp (continuousOn_const.mul hu).neg
      (fun _ _ ↦ Set.mem_univ _)).mul hu).mul continuousOn_const
  have hfi : ∀ n : ℕ, IntegrableOn f (Ioc (φ₁ n) (φ₂ n)) (volume.restrict (Ioc a b)) := fun n ↦ by
    rw [IntegrableOn, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr (Ioc_subset_Ioc (hφ₁_mem n).1.le (hφ₂_mem n).2.le)]
    exact (hf_cont.mono (Icc_subset_Ioo (hφ₁_mem n).1 (hφ₂_mem n).2)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc a b)] f := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    exact ae_restrict_of_forall_mem measurableSet_Ioo fun φ hφ ↦
      (mul_pos (mul_pos (Real.exp_pos _) (zolotarevU_pos h hα1 hφ))
        (Real.rpow_pos_of_pos hx _)).le
  have hcov : AECover (volume.restrict (Ioc a b)) atTop (fun n ↦ Ioc (φ₁ n) (φ₂ n)) :=
    aecover_Ioc_of_Ioc (hφ₁_lim.mono_right nhdsWithin_le_nhds)
      (hφ₂_lim.mono_right nhdsWithin_le_nhds)
  set c : ℝ := α / (π * |α - 1|)
  have hc : 0 < c := div_pos hα0 (mul_pos pi_pos (abs_pos.mpr (sub_ne_zero.mpr hα1)))
  have ht_mul : Tendsto (fun n : ℕ ↦ c * ∫ φ in (φ₁ n)..(φ₂ n), f φ) atTop
      (𝓝 (stdStableDensity α θ x)) := by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · have hc_eq : c = α / (π * (1 - α)) := by simp only [c, abs_of_neg (sub_neg.mpr hlt), neg_sub]
      have hdiff : Tendsto (fun n : ℕ ↦ (((π * x : ℝ) : ℂ)⁻¹ * (G (wCurve α θ x (φ₂ n)) -
          (G 0 - ∫ τ in (0 : ℝ)..1, loopIntLHS α θ x τ))).re -
          (((π * x : ℝ) : ℂ)⁻¹ * (G (wCurve α θ x (φ₁ n)) -
            (G 0 - ∫ τ in (0 : ℝ)..1, loopIntLHS α θ x τ))).re)
          atTop (𝓝 (stdStableDensity α θ x)) := by
        simpa only [Function.comp_def, sub_zero] using
          ((tendsto_G_sub_G0_re_upper_lt_one h hα0 hlt hθ hx hG).comp hφ₂_lim).sub
            ((tendsto_G_sub_G0_re_lower_lt_one h hα0 hlt hθ hx hG).comp hφ₁_lim)
      refine hdiff.congr fun n ↦ ?_
      rw [hc_eq, ← zolotarev_interval_eq_G h hα1 hx (hφ₁_mem n) (hφ₂_mem n) (hφ₁₂ n) hG,
        ← Complex.sub_re, ← mul_sub]
      congr 2; ring
    · have hc_eq : c = -(α / (π * (1 - α))) := by
        simp only [c, abs_of_pos (sub_pos.mpr hgt)]
        field_simp [sub_ne_zero.mpr hgt.ne', sub_ne_zero.mpr hgt.ne, pi_ne_zero]
        ring
      have hdiff : Tendsto (fun n : ℕ ↦ (((π * x : ℝ) : ℂ)⁻¹ * (G (wCurve α θ x (φ₁ n)) -
          (G 0 - ∫ τ in (0 : ℝ)..1, loopIntLHS α θ x τ))).re -
          (((π * x : ℝ) : ℂ)⁻¹ * (G (wCurve α θ x (φ₂ n)) -
            (G 0 - ∫ τ in (0 : ℝ)..1, loopIntLHS α θ x τ))).re)
          atTop (𝓝 (stdStableDensity α θ x)) := by
        simpa only [Function.comp_def, sub_zero] using
          ((tendsto_G_sub_G0_re_lower_gt_one h hgt hx hG).comp hφ₁_lim).sub
            ((tendsto_G_sub_G0_re_upper_gt_one h hgt hx hG).comp hφ₂_lim)
      refine hdiff.congr fun n ↦ ?_
      rw [hc_eq, neg_mul, ← zolotarev_interval_eq_G h hα1 hx (hφ₁_mem n) (hφ₂_mem n) (hφ₁₂ n) hG,
        ← Complex.neg_re, ← Complex.sub_re, ← mul_neg, ← mul_sub]
      congr 2; ring
  have ht_int : Tendsto (fun n : ℕ ↦ ∫ φ in Ioc (φ₁ n) (φ₂ n), f φ ∂(volume.restrict (Ioc a b)))
      atTop (𝓝 (c⁻¹ * stdStableDensity α θ x)) := by
    refine (ht_mul.const_mul c⁻¹).congr fun n ↦ ?_
    rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr (Ioc_subset_Ioc
      (hφ₁_mem n).1.le (hφ₂_mem n).2.le), ← intervalIntegral.integral_of_le (hφ₁₂ n),
      ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  refine ⟨hcov.integrable_of_integral_tendsto_of_nonneg_ae (c⁻¹ * stdStableDensity α θ x) hfi
    hnonneg ht_int, ?_⟩
  rw [intervalIntegral.integral_of_le hab.le,
    hcov.integral_eq_of_tendsto_of_nonneg_ae (c⁻¹ * stdStableDensity α θ x) hnonneg hfi ht_int,
    ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- Integrability of `exp (-(c U(φ, α, θ))) U(φ, α, θ)` on `(-π θ / 2, π / 2)` for `c > 0`
and admissible `α ≠ 1`. -/
theorem integrableOn_exp_mul_zolotarevU {α θ c : ℝ} (h : IsAdmissible α θ) (hα1 : α ≠ 1)
    (hc : 0 < c) :
    IntegrableOn (fun φ ↦ Real.exp (-(c * zolotarevU φ α θ)) * zolotarevU φ α θ)
      (Ioo (-π * θ / 2) (π / 2)) := by
  by_cases hθ : -1 < θ
  · set x : ℝ := c ^ ((α - 1) / α)
    have hx : 0 < x := Real.rpow_pos_of_pos hc _
    have hx1 : x ^ (α / (α - 1)) = c := by
      dsimp only [x]
      rw [← Real.rpow_mul hc.le, show (α - 1) / α * (α / (α - 1)) = 1 by
        field_simp [h.alpha_pos.ne', sub_ne_zero.mpr hα1], Real.rpow_one]
    have hint := (zolotarev_pos_x_and_integrable h hα1 hθ hx).1.mono_set Ioo_subset_Ioc_self
    refine (hint.const_mul (x ^ (1 / (α - 1)))⁻¹).congr (Eventually.of_forall fun φ ↦ ?_)
    dsimp only
    rw [hx1]; field_simp [(Real.rpow_pos_of_pos hx _).ne']
  · have hθ_eq : θ = -1 := le_antisymm (not_lt.mp hθ) h.theta_ge_neg_one
    rw [hθ_eq, show -π * (-1 : ℝ) / 2 = π / 2 by ring]; simp

/-- Interval integrability of the Zolotarev integrand on `(-π θ* / 2)..(π / 2)` for all
admissible `α ≠ 1` and `x ≠ 0`. -/
theorem intervalIntegrable_zolotarevIntegrand {α θ x : ℝ} (h : IsAdmissible α θ) (hα1 : α ≠ 1)
    (hx : x ≠ 0) :
    IntervalIntegrable (fun φ ↦ Real.exp (-(|x| ^ (α / (α - 1)) *
      zolotarevU φ α (thetaStar θ x))) * zolotarevU φ α (thetaStar θ x) *
      |x| ^ (1 / (α - 1))) volume (-π * thetaStar θ x / 2) (π / 2) := by
  have hadm : IsAdmissible α (thetaStar θ x) := by
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · simpa [thetaStar_of_neg hlt] using h.neg_theta
    · simpa [thetaStar_of_pos hgt] using h
  rcases eq_or_lt_of_le hadm.theta_ge_neg_one with h_eq | h_gt
  · rw [← h_eq, show -π * (-1 : ℝ) / 2 = π / 2 by ring]
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
      (by nlinarith [pi_pos, hadm.theta_ge_neg_one])).mpr
      (zolotarev_pos_x_and_integrable hadm hα1 h_gt (abs_pos.mpr hx)).1

/-- **Appendix Theorem `\ref{theorem:SSL_pdf}`, Item 1 (`eq:g(x)_int`)**:
for all admissible `(α, θ)` with `α ≠ 1` and all `x ≠ 0`, `g(x, α, θ)` equals
`α / (π |α - 1|) ∫_{-π θ* / 2}^{π / 2} exp(-|x|^{α/(α-1)} U(φ, α, θ*)) U(φ, α,
  θ*) |x|^{1/(α-1)} dφ`. -/
theorem stdStableDensity_eq_zolotarevIntegral {α θ x : ℝ} (h : IsAdmissible α θ) (hα1 : α ≠ 1)
    (hx : x ≠ 0) :
    stdStableDensity α θ x =
      α / (π * |α - 1|) *
        ∫ φ in (-π * thetaStar θ x / 2)..(π / 2),
          Real.exp (-(|x| ^ (α / (α - 1)) * zolotarevU φ α (thetaStar θ x))) *
            zolotarevU φ α (thetaStar θ x) * |x| ^ (1 / (α - 1)) := by
  wlog hx_pos : 0 < x generalizing θ x
  · have hx_neg : x < 0 := lt_of_le_of_ne (not_lt.mp hx_pos) hx
    have hy_pos : 0 < -x := neg_pos.mpr hx_neg
    have hneg := this h.neg_theta hy_pos.ne' hy_pos
    rw [show x = -(-x) by ring, stdStableDensity_neg_arg h (-x), hneg]
    have hts : thetaStar θ (-(-x)) = thetaStar (-θ) (-x) := by
      rw [neg_neg, thetaStar_of_neg hx_neg, thetaStar_of_pos hy_pos]
    simp only [abs_neg, hts]
  · simp only [abs_of_pos hx_pos, thetaStar_of_pos hx_pos]
    rcases eq_or_lt_of_le h.theta_ge_neg_one with h_eq | h_gt
    · rw [← h_eq]
      have hα_lt : α < 1 := by
        by_contra hge
        have hgt : 1 < α := lt_of_le_of_ne (not_lt.mp hge) hα1.symm
        have h2 := h.abs_theta_le_two_div_sub_one
        rw [← h_eq, abs_neg, abs_one] at h2
        have hmul : α ≤ α * (2 / α - 1) := by
          simpa using mul_le_mul_of_nonneg_left h2 h.alpha_pos.le
        have h2sub : α ≤ 2 - α := by
          refine hmul.trans_eq ?_; field_simp [h.alpha_pos.ne']
        linarith
      rw [stdStableDensity_lt_one_neg_one_of_pos h.alpha_pos hα_lt hx_pos,
        show -π * (-1 : ℝ) / 2 = π / 2 by ring, intervalIntegral.integral_same, mul_zero]
    · exact (zolotarev_pos_x_and_integrable h hα1 h_gt hx_pos).2

/-! ### Positivity of `stdStableDensity` -/

private theorem stdStableDensity_pos_of_abs_lt_one {α θ : ℝ} (h : IsAdmissible α θ) (hα1 : α ≠ 1)
    (hθ : |θ| < 1) (x : ℝ) : 0 < stdStableDensity α θ x := by
  have hnd : IsNonDegenerate α θ := (isNonDegenerate_iff α θ).mpr ⟨h, fun h1 ↦ hα1 h1.1⟩
  rcases eq_or_ne x 0 with rfl | hx
  · rw [stdStableDensity_zero_eq hnd]
    have hcos : 0 < Real.cos (π * θ / 2) := by
      obtain ⟨h1, h2⟩ := abs_lt.mp hθ
      exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
    have hgam : 0 < Real.Gamma (α⁻¹ + 1) :=
      Real.Gamma_pos_of_pos (by linarith [inv_pos.mpr h.alpha_pos])
    positivity
  · rw [stdStableDensity_eq_zolotarevIntegral h hα1 hx]
    set a : ℝ := -π * thetaStar θ x / 2; set b : ℝ := π / 2
    have hadm : IsAdmissible α (thetaStar θ x) := by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · simpa [thetaStar_of_neg hlt] using h.neg_theta
      · simpa [thetaStar_of_pos hgt] using h
    have habs : |thetaStar θ x| < 1 := by
      rcases lt_or_gt_of_ne hx with hlt | hgt
      · simpa [thetaStar_of_neg hlt] using hθ
      · simpa [thetaStar_of_pos hgt] using hθ
    have hab : a < b := by dsimp only [a, b]; nlinarith [pi_pos, (abs_lt.mp habs).1]
    set f : ℝ → ℝ := fun φ ↦ Real.exp (-(|x| ^ (α / (α - 1)) * zolotarevU φ α (thetaStar θ x))) *
      zolotarevU φ α (thetaStar θ x) * |x| ^ (1 / (α - 1))
    have hf_pos : ∀ φ ∈ Ioo a b, 0 < f φ := fun φ hφ ↦
      mul_pos (mul_pos (Real.exp_pos _) (zolotarevU_pos hadm hα1 hφ))
        (Real.rpow_pos_of_pos (abs_pos.mpr hx) _)
    have hnonneg : 0 ≤ᵐ[volume.restrict (Ι a b)] f := by
      rw [uIoc_of_le hab.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun φ hφ ↦ (hf_pos φ hφ).le
    have hvol : 0 < volume (Function.support f ∩ Ioc a b) := by
      refine lt_of_lt_of_le
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hab))
        (measure_mono fun φ hφ ↦ ⟨Function.mem_support.mpr (hf_pos φ hφ).ne',
          Ioo_subset_Ioc_self hφ⟩)
    exact mul_pos (div_pos h.alpha_pos (mul_pos pi_pos (abs_pos.mpr (sub_ne_zero.mpr hα1))))
      ((intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hnonneg
        (intervalIntegrable_zolotarevIntegrand h hα1 hx)).mpr ⟨hab, hvol⟩)

/-- Strict positivity everywhere on `ℝ` in the superlinear regime `1 < α ≤ 2`, `|θ| ≤ 2 / α - 1`. -/
theorem stdStableDensity_pos_of_one_lt {α θ : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hθ : |θ| ≤ 2 / α - 1) (x : ℝ) : 0 < stdStableDensity α θ x := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have h2_lt : 2 / α - 1 < 1 := by
    rw [sub_lt_iff_lt_add, one_add_one_eq_two, div_lt_iff₀ hα0]; linarith
  have hadm : IsAdmissible α θ := (isAdmissible_iff α θ).mpr
    ⟨hα0, hα2, le_min (hθ.trans h2_lt.le) hθ⟩
  exact stdStableDensity_pos_of_abs_lt_one hadm hα1.ne' (hθ.trans_lt h2_lt) x

/-- Strict positivity everywhere on `ℝ` in the sublinear non-extremal regime
`0 < α < 1`, `|θ| < 1`. -/
theorem stdStableDensity_pos_of_lt_one_of_abs_lt_one {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : |θ| < 1) (x : ℝ) : 0 < stdStableDensity α θ x := by
  have h2_ge : 1 ≤ 2 / α - 1 := by
    rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hα0]; linarith
  have hadm : IsAdmissible α θ := (isAdmissible_iff α θ).mpr
    ⟨hα0, hα1.le.trans (by norm_num), le_min hθ.le (hθ.le.trans h2_ge)⟩
  exact stdStableDensity_pos_of_abs_lt_one hadm hα1.ne hθ x

end Papers.arxiv_2303_03016

end
