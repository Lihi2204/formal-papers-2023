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

public import Papers.arxiv_2303_03016.ArcBounds
public import PaperLib.Analysis.SpecialFunctions.GammaRotatedIntegral

import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Contour Deformation and Rotated-Ray Density Representations

Formalizes Lemma `\ref{lem:LoopInt}` (`eq:loopInt_eq`), rotated-ray density formulas
(`eq:pdfExpan_tmp1`, `eq:varphi0`), and counterexamples refuting Items 4–5 of Lemma
`\ref{lem:LoopInt}` (`pdf_x2inf_eng.tex:277-358, 383-396`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Real Set
open scoped Real Topology

namespace Papers.arxiv_2303_03016

/-! ### Loop integrands and log-polar contour identities -/

/-- Positive-real-axis integrand (`φ = 0`) in Lemma `\ref{lem:LoopInt}` (`eq:loopInt_eq`). -/
def loopIntLHS (α θ x τ : ℝ) : ℂ :=
  cexp (I * (τ : ℂ) - (((τ / x : ℝ) ^ α : ℝ) : ℂ) * cexp (I * (π / 2 * α * θ : ℝ)))

/-- Unapplied definitional equality for `loopIntLHS`. -/
theorem loopIntLHS_def : loopIntLHS = fun α θ x τ : ℝ ↦ cexp (I * (τ : ℂ) -
    (((τ / x : ℝ) ^ α : ℝ) : ℂ) * cexp (I * (π / 2 * α * θ : ℝ))) := by
  funext α θ x τ; rw [loopIntLHS]

/-- Applied unfolding of `loopIntLHS`. -/
@[simp] theorem loopIntLHS_apply (α θ x τ : ℝ) : loopIntLHS α θ x τ = cexp (I * (τ : ℂ) -
    (((τ / x : ℝ) ^ α : ℝ) : ℂ) * cexp (I * (π / 2 * α * θ : ℝ))) := by rw [loopIntLHS]

/-- Rotated-ray integrand at angle `φ` in Lemma `\ref{lem:LoopInt}` (`eq:loopInt_eq`). -/
def loopIntRHS (α θ x φ τ : ℝ) : ℂ := cexp (I * (τ : ℂ) * cexp (I * (φ : ℂ)) -
  (((τ / x : ℝ) ^ α : ℝ) : ℂ) * cexp (I * (α * (φ + π / 2 * θ) : ℝ)) + I * (φ : ℂ))

/-- Unapplied definitional equality for `loopIntRHS`. -/
theorem loopIntRHS_def : loopIntRHS = fun α θ x φ τ : ℝ ↦ cexp (I * (τ : ℂ) * cexp (I * (φ : ℂ)) -
    (((τ / x : ℝ) ^ α : ℝ) : ℂ) * cexp (I * (α * (φ + π / 2 * θ) : ℝ)) + I * (φ : ℂ)) := by
  funext α θ x φ τ; rw [loopIntRHS]

/-- Applied unfolding of `loopIntRHS`. -/
@[simp] theorem loopIntRHS_apply (α θ x φ τ : ℝ) : loopIntRHS α θ x φ τ = cexp (I * (τ : ℂ) *
    cexp (I * (φ : ℂ)) - (((τ / x : ℝ) ^ α : ℝ) : ℂ) *
      cexp (I * (α * (φ + π / 2 * θ) : ℝ)) + I * (φ : ℂ)) := by rw [loopIntRHS]

/-- At `φ = 0`, `loopIntRHS` coincides with `loopIntLHS`. -/
theorem loopIntRHS_zero (α θ x τ : ℝ) : loopIntRHS α θ x 0 τ = loopIntLHS α θ x τ := by
  simp only [loopIntRHS_apply, loopIntLHS_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    mul_one, zero_add, add_zero]
  rw [show ((α * (π / 2 * θ) : ℝ) : ℂ) = ((π / 2 * α * θ : ℝ) : ℂ) by push_cast; ring]

/-- Reversing the angular endpoints negates `arcIntegral`. -/
theorem arcIntegral_swap (α θ x R φ₁ φ₂ : ℝ) :
    arcIntegral α θ x R φ₁ φ₂ = -arcIntegral α θ x R φ₂ φ₁ := by
  rw [arcIntegral_def, arcIntegral_def, intervalIntegral.integral_symm, mul_neg]

private lemma continuous_loopIntRHS {α : ℝ} (hα : 0 < α) (θ x φ : ℝ) :
    Continuous (loopIntRHS α θ x φ) := by
  rw [loopIntRHS_def]
  exact .cexp (.add (.sub (by fun_prop) (.mul (Complex.continuous_ofReal.comp
    ((continuous_id.div_const x).rpow_const fun _ ↦ Or.inr hα.le)) continuous_const))
    (by fun_prop))

private lemma norm_loopIntRHS (α θ x φ τ : ℝ) : ‖loopIntRHS α θ x φ τ‖ =
    Real.exp (-(τ * Real.sin φ) - (τ / x) ^ α * Real.cos (α * (φ + π / 2 * θ))) := by
  rw [loopIntRHS_apply, Complex.norm_exp, Complex.add_re, Complex.sub_re, Complex.I_mul_re,
    Complex.ofReal_im, neg_zero, add_zero, mul_comm I (φ : ℂ), show I * (τ : ℂ) *
      cexp ((φ : ℂ) * I) = (τ : ℂ) * (I * cexp ((φ : ℂ) * I)) by ring, Complex.re_ofReal_mul,
    Complex.I_mul_re, Complex.exp_ofReal_mul_I_im, mul_neg, Complex.re_ofReal_mul,
    mul_comm I ((α * (φ + π / 2 * θ) : ℝ) : ℂ), Complex.exp_ofReal_mul_I_re]

private lemma cexp_alpha_sub_log {α x u φ : ℝ} (hx : 0 < x) :
    cexp ((α : ℂ) * (((u : ℂ) + I * (φ : ℂ)) - (Real.log x : ℂ))) =
      (((Real.exp u / x : ℝ) ^ α : ℝ) : ℂ) * cexp (I * ((α * φ : ℝ) : ℂ)) := by
  rw [show (α : ℂ) * (((u : ℂ) + I * (φ : ℂ)) - (Real.log x : ℂ)) = ((α * (u - Real.log x) :
    ℝ) : ℂ) + I * ((α * φ : ℝ) : ℂ) by push_cast; ring, Complex.exp_add, ← Complex.ofReal_exp]
  congr 2; rw [Real.rpow_def_of_pos (div_pos (Real.exp_pos u) hx),
    Real.log_div (Real.exp_pos u).ne' hx.ne', Real.log_exp, mul_comm]

private lemma cexp_alpha_phase (α θ φ : ℝ) : cexp (I * ((α * φ : ℝ) : ℂ)) *
    cexp (I * ((π / 2 * α * θ : ℝ) : ℂ)) = cexp (I * ((α * (φ + π / 2 * θ) : ℝ) : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma integral_H_horiz {α θ x ε R : ℝ} (hx : 0 < x) (hε : 0 < ε) (hR : 0 < R) (φ : ℝ) :
    ∫ u in Real.log ε..Real.log R, cexp (((u : ℂ) + I * (φ : ℂ)) +
      I * cexp ((u : ℂ) + I * (φ : ℂ)) - cexp ((α : ℂ) * (((u : ℂ) + I * (φ : ℂ)) -
        (Real.log x : ℂ))) * cexp (I * (π / 2 * α * θ : ℝ))) =
      ∫ τ in ε..R, loopIntRHS α θ x φ τ := by
  have hg : ContinuousOn (loopIntRHS α θ x φ) (Real.exp '' uIcc (Real.log ε) (Real.log R)) :=
    .cexp (.add (.sub (by fun_prop) (.mul (Complex.continuous_ofReal.comp_continuousOn
      (.rpow_const (continuousOn_id.div_const x) fun _ ⟨u, _, hu⟩ ↦
        Or.inl (hu ▸ div_pos (Real.exp_pos u) hx).ne')) continuousOn_const)) (by fun_prop))
  have hc := intervalIntegral.integral_deriv_smul_comp' (a := Real.log ε) (b := Real.log R)
    (fun u _ ↦ Real.hasDerivAt_exp u) Real.continuous_exp.continuousOn hg
  rw [Real.exp_log hε, Real.exp_log hR] at hc
  refine (intervalIntegral.integral_congr fun u _ ↦ ?_).trans hc
  simp only [Function.comp_def, Complex.real_smul]; rw [loopIntRHS_apply, show cexp ((u : ℂ) +
    I * (φ : ℂ)) = (Real.exp u : ℂ) * cexp (I * (φ : ℂ)) by rw [Complex.exp_add,
      ← Complex.ofReal_exp], cexp_alpha_sub_log hx, mul_assoc, cexp_alpha_phase,
    Complex.ofReal_exp u]
  conv_rhs => rw [← Complex.exp_add]
  congr 1; ring

/-- Entire log-polar rectangle contour identity (`fig:loopC`) for `x, ε, R > 0` and `φ₀ : ℝ`. -/
theorem exp_contour_rect_identity {α θ x ε R : ℝ} (hx : 0 < x) (hε : 0 < ε) (hR : 0 < R)
    (φ₀ : ℝ) : ((π * x : ℝ) : ℂ)⁻¹ * (∫ τ in ε..R, loopIntLHS α θ x τ) -
      ((π * x : ℝ) : ℂ)⁻¹ * (∫ τ in ε..R, loopIntRHS α θ x φ₀ τ) =
      arcIntegral α θ x ε 0 φ₀ - arcIntegral α θ x R 0 φ₀ := by
  let H : ℂ → ℂ := fun w ↦ cexp (w + I * cexp w -
    cexp ((α : ℂ) * (w - (Real.log x : ℂ))) * cexp (I * ((π / 2 * α * θ : ℝ) : ℂ)))
  obtain ⟨G, hG⟩ := (by fun_prop : Differentiable ℂ H).isExactOn_univ
  set u₁ := Real.log ε; set u₂ := Real.log R
  have hh (φ : ℝ) : ∫ u in u₁..u₂, H ((u : ℂ) + I * (φ : ℂ)) =
      G ((u₂ : ℂ) + I * (φ : ℂ)) - G ((u₁ : ℂ) + I * (φ : ℂ)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + I * (φ : ℂ)) 1 u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const (I * (φ : ℂ))
      simpa using (hG _ (mem_univ _)).comp u hd)
      ((by fun_prop : Continuous fun u : ℝ ↦ H ((u : ℂ) + I * (φ : ℂ))).intervalIntegrable _ _)
  have hv (u : ℝ) : ∫ θ' in (0 : ℝ)..φ₀, H ((u : ℂ) + I * (θ' : ℂ)) * I =
      G ((u : ℂ) + I * (φ₀ : ℂ)) - G (u : ℂ) := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := φ₀)
      (f := fun s : ℝ ↦ G ((u : ℂ) + I * (s : ℂ)))
      (f' := fun s : ℝ ↦ H ((u : ℂ) + I * (s : ℂ)) * I)
      (fun θ' _ ↦ (hG _ (mem_univ _)).comp θ' <| by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ')).const_mul I).const_add (u : ℂ))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  have ha {r : ℝ} (hr : 0 < r) : ∫ θ' in (0 : ℝ)..φ₀, H ((Real.log r : ℂ) + I * (θ' : ℂ)) * I =
      ∫ θ' in (0 : ℝ)..φ₀, arcIntegrand α θ x r θ' :=
    intervalIntegral.integral_congr fun θ' _ ↦ by
      have hce : cexp ((Real.log r : ℂ) + I * (θ' : ℂ)) = (r : ℂ) * cexp (I * (θ' : ℂ)) := by
        rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
      dsimp [H]; rw [arcIntegrand_def, hce, cexp_alpha_sub_log hx, Real.exp_log hr, mul_assoc,
        cexp_alpha_phase, ← hce, add_sub_assoc, Complex.exp_add, hce, mul_assoc I (r : ℂ)]; ring
  rw [← mul_sub, arcIntegral_def, arcIntegral_def, ← mul_sub]; congr 1
  rw [intervalIntegral.integral_congr (a := ε) (b := R) fun _ _ ↦ (loopIntRHS_zero α θ x _).symm,
    ← integral_H_horiz (α := α) (θ := θ) hx hε hR 0,
    ← integral_H_horiz (α := α) (θ := θ) hx hε hR φ₀, ← ha hε, ← ha hR]
  have h0 := hh 0; simp only [u₁, u₂, Complex.ofReal_zero, mul_zero, add_zero] at h0 ⊢
  rw [h0, hh φ₀, hv u₁, hv u₂]; ring

private lemma tendsto_arcIntegral_nhdsGT_zero {α θ x : ℝ} (hα : 0 < α) (hx : 0 < x) (φ : ℝ) :
    Tendsto (fun ε : ℝ ↦ arcIntegral α θ x ε 0 φ) (𝓝[>] 0) (𝓝 0) := by
  set C := |φ - 0| * ((π * x)⁻¹ * Real.exp (1 + x ^ (-α)))
  have hlim : Tendsto (fun ε : ℝ ↦ ε * C) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_mul] using ((tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0)).mono_left
      nhdsWithin_le_nhds).mul_const C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds hlim (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [arcIntegral_def, ← intervalIntegral.integral_const_mul]
  calc ‖∫ ψ in (0 : ℝ)..φ, ((π * x : ℝ) : ℂ)⁻¹ * arcIntegrand α θ x ε ψ‖
      ≤ (ε * (π * x)⁻¹ * Real.exp (1 + x ^ (-α))) * |φ - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun ψ _ ↦ by
            rw [norm_inv_pi_mul_arcIntegrand hε.1 hx, arcMajorant_def, div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
              (mul_nonneg hε.1.le (inv_nonneg.mpr (mul_pos pi_pos hx).le))
            have hpow : (ε / x) ^ α ≤ x ^ (-α) := by
              rw [Real.div_rpow hε.1.le hx.le, Real.rpow_neg hx.le, ← one_div]
              exact div_le_div_of_nonneg_right (Real.rpow_le_one hε.1.le hε.2.le hα.le)
                (Real.rpow_nonneg hx.le _)
            nlinarith [hε.1.le, hε.2.le, Real.neg_one_le_sin ψ, Real.neg_one_le_cos (α * (ψ +
              π / 2 * θ)), Real.rpow_nonneg (div_nonneg hε.1.le hx.le) α]
    _ = ε * C := by simp [C]; ring

/-- Contour identity from `0` to `R > 0`: passing `ε → 0⁺` in `exp_contour_rect_identity`. -/
theorem contour_zero_to_R_identity {α θ x R : ℝ} (hα : 0 < α) (hx : 0 < x) (hR : 0 < R)
    (φ₀ : ℝ) : ((π * x : ℝ) : ℂ)⁻¹ * (∫ τ in (0 : ℝ)..R, loopIntLHS α θ x τ) -
      ((π * x : ℝ) : ℂ)⁻¹ * (∫ τ in (0 : ℝ)..R, loopIntRHS α θ x φ₀ τ) =
      -arcIntegral α θ x R 0 φ₀ := by
  have ht (f : ℝ → ℂ) (hf : Continuous f) : Tendsto (fun ε : ℝ ↦ ∫ τ in ε..R, f τ)
      (𝓝[>] 0) (𝓝 (∫ τ in (0 : ℝ)..R, f τ)) := by
    simpa only [← intervalIntegral.integral_symm] using (((intervalIntegral.continuous_primitive
      (fun a b ↦ hf.intervalIntegrable a b) R).continuousAt (x := 0)).tendsto.neg).mono_left
      nhdsWithin_le_nhds
  have hc0 : Continuous (loopIntLHS α θ x) :=
    (show loopIntLHS α θ x = loopIntRHS α θ x 0 from (funext (loopIntRHS_zero α θ x)).symm) ▸
      continuous_loopIntRHS hα θ x 0
  have hrhs : Tendsto (fun ε : ℝ ↦ arcIntegral α θ x ε 0 φ₀ - arcIntegral α θ x R 0 φ₀)
      (𝓝[>] 0) (𝓝 (-arcIntegral α θ x R 0 φ₀)) := by
    simpa [zero_sub] using (tendsto_arcIntegral_nhdsGT_zero hα hx φ₀).sub tendsto_const_nhds
  refine tendsto_nhds_unique (((ht _ hc0).const_mul _).sub
    ((ht _ (continuous_loopIntRHS hα θ x φ₀)).const_mul _)) (hrhs.congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hR] with ε hε
  exact (exp_contour_rect_identity hx hε.1 hR φ₀).symm

/-! ### Integrability of `loopIntLHS` and `loopIntRHS` on `Ioi 0` -/

private lemma integrableOn_of_continuousOn_of_exp_bound {f : ℝ → ℂ} (hf : ContinuousOn f (Ici 0))
    {c : ℝ} (hc : 0 < c) (hbd : ∀ᶠ τ in atTop, ‖f τ‖ ≤ Real.exp (-(c * τ))) :
    IntegrableOn f (Ioi 0) := by
  rcases eventually_atTop.mp hbd with ⟨τ₀, hτ₀⟩; set M := max τ₀ 1
  have hM0 : 0 ≤ M := le_max_of_le_right zero_le_one
  have hdom : IntegrableOn (fun τ : ℝ ↦ Real.exp (-(c * τ))) (Ioi M) := by
    simpa using (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi zero_lt_one hc).mono_set
      (Ioi_subset_Ioi hM0)
  rw [← Set.Ioc_union_Ioi_eq_Ioi hM0]
  refine ((hf.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set Ioc_subset_Icc_self).union
    (hdom.mono' ((hf.mono (Ioi_subset_Ici hM0)).aestronglyMeasurable measurableSet_Ioi) ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
  exact hτ₀ τ ((le_max_left τ₀ 1).trans hτ.le)

private lemma eventually_mul_le_rpow_div {α x : ℝ} (hα : 1 < α) (hx : 0 < x) {M : ℝ}
    (hM : 0 < M) : ∀ᶠ τ in atTop, M * τ ≤ (τ / x) ^ α := by
  have hlim : Tendsto (fun τ : ℝ ↦ x ^ α * τ ^ (1 - α)) atTop (𝓝 0) := by
    simpa [mul_zero, neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).const_mul (x ^ α)
  filter_upwards [eventually_gt_atTop 0, hlim.eventually (ge_mem_nhds (inv_pos.mpr hM))]
    with τ hτ hrat
  refine (le_div_iff₀ hτ).mp (((le_inv_comm₀ (by positivity) hM).mp hrat).trans_eq ?_)
  rw [mul_inv, ← Real.rpow_neg hx.le, ← Real.rpow_neg hτ.le, neg_sub, Real.div_rpow hτ.le hx.le,
    Real.rpow_neg hx.le, Real.rpow_sub hτ, Real.rpow_one]; ring

/-- `loopIntLHS α θ x` is integrable on `Ioi 0` for non-degenerate `(α, θ)` and `x > 0`. -/
theorem integrableOn_loopIntLHS {α θ x : ℝ} (h : IsNonDegenerate α θ) (hx : 0 < x) :
    IntegrableOn (loopIntLHS α θ x) (Ioi 0) := by
  have hα := h.isAdmissible.alpha_pos
  have hc : Continuous (loopIntLHS α θ x) :=
    (show loopIntLHS α θ x = loopIntRHS α θ x 0 from (funext (loopIntRHS_zero α θ x)).symm) ▸
      continuous_loopIntRHS hα θ x 0
  have hdom : IntegrableOn (fun τ : ℝ ↦
      Real.exp (-(x ^ (-α) * Real.cos (π / 2 * α * θ)) * τ ^ α)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (p := α) (s := 0) (b := x ^ (-α) *
      Real.cos (π / 2 * α * θ)) (by norm_num) hα (mul_pos (Real.rpow_pos_of_pos hx _)
        h.cos_phase_pos)
  refine hdom.mono' (hc.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ (hτ : 0 < τ)
  rw [← loopIntRHS_zero, norm_loopIntRHS, Real.sin_zero, mul_zero, neg_zero, zero_sub, zero_add,
    show α * (π / 2 * θ) = π / 2 * α * θ by ring, Real.exp_le_exp, Real.div_rpow hτ.le hx.le,
    Real.rpow_neg hx.le]; exact le_of_eq (by ring)

private lemma isNonDegenerate_of_lt_one {α θ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : |θ| ≤ 1) :
    IsNonDegenerate α θ := by
  rw [isNonDegenerate_iff, isAdmissible_iff]
  refine ⟨⟨hα0, hα1.le.trans (by norm_num), le_min hθ (hθ.trans ?_)⟩, fun h1 ↦ hα1.ne h1.1⟩
  rw [le_sub_iff_add_le, one_add_one_eq_two, le_div_iff₀ hα0]; linarith

private lemma isNonDegenerate_of_one {θ : ℝ} (hθ : |θ| < 1) : IsNonDegenerate 1 θ := by
  rw [isNonDegenerate_iff, isAdmissible_iff]
  exact ⟨⟨zero_lt_one, by norm_num, by norm_num; exact hθ.le⟩, fun h1 ↦ hθ.ne h1.2⟩

private lemma isNonDegenerate_of_gt_one {α θ : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hθ : |θ| ≤ 2 / α - 1) : IsNonDegenerate α θ := by
  have hα0 := zero_lt_one.trans hα1; rw [isNonDegenerate_iff, isAdmissible_iff]
  refine ⟨⟨hα0, hα2, le_min (hθ.trans ?_) hθ⟩, fun h1 ↦ hα1.ne' h1.1⟩
  rw [sub_le_iff_le_add, one_add_one_eq_two, div_le_iff₀ hα0]; linarith

private lemma item3_theta_bounds {α θ : ℝ} (hα1 : 1 < α) (hθ : |θ| ≤ 2 / α - 1) :
    -π / (2 * α) - π / 2 * θ < 0 ∧ 0 < π / (2 * α) - π / 2 * θ ∧ π / (2 * α) - π / 2 * θ < π := by
  have hα0 := zero_lt_one.trans hα1
  have habs : |α * θ| ≤ 2 - α := by
    rw [abs_mul, abs_of_pos hα0]
    exact (mul_le_mul_of_nonneg_left hθ hα0.le).trans_eq (by field_simp [hα0.ne'])
  obtain ⟨hge, hle⟩ := abs_le.mp habs
  have ha : α * (-π / (2 * α) - π / 2 * θ) = -π / 2 - π / 2 * (α * θ) := by field_simp [hα0.ne']
  have hb : α * (π / (2 * α) - π / 2 * θ) = π / 2 - π / 2 * (α * θ) := by field_simp [hα0.ne']
  exact ⟨neg_of_mul_neg_right (by nlinarith [pi_pos]) hα0.le, pos_of_mul_pos_right
    (by nlinarith [pi_pos]) hα0.le, lt_of_mul_lt_mul_left (by nlinarith [pi_pos]) hα0.le⟩

/-- Integrability of `loopIntRHS 1 θ x φ` on `Ioi 0` whenever `sin φ + x⁻¹ cos (φ + π/2 θ) > 0`. -/
theorem integrableOn_loopIntRHS_one_of_pos_coeff {θ x φ : ℝ}
    (hc : 0 < Real.sin φ + x⁻¹ * Real.cos (φ + π / 2 * θ)) :
    IntegrableOn (loopIntRHS 1 θ x φ) (Ioi 0) := by
  refine integrableOn_of_continuousOn_of_exp_bound
    (continuous_loopIntRHS zero_lt_one θ x φ).continuousOn hc ?_
  filter_upwards [eventually_gt_atTop 0] with τ _
  rw [norm_loopIntRHS, Real.rpow_one, one_mul, Real.exp_le_exp, div_eq_mul_inv]; nlinarith

/-! ### Lemma `\ref{lem:LoopInt}`: Contour deformation equalities -/

private lemma tendsto_loopInt_of_arc {α θ x φ : ℝ} (h : IsNonDegenerate α θ) (hx : 0 < x)
    (harc : Tendsto (fun R : ℝ ↦ arcIntegral α θ x R 0 φ) atTop (𝓝 0)) :
    Tendsto (fun R : ℝ ↦ ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..R, loopIntRHS α θ x φ τ)
      atTop (𝓝 (((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntLHS α θ x τ)) := by
  have ht : Tendsto (fun R : ℝ ↦ ((π * x : ℝ) : ℂ)⁻¹ * (∫ τ in (0 : ℝ)..R, loopIntLHS α θ x τ) +
      arcIntegral α θ x R 0 φ) atTop
      (𝓝 (((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntLHS α θ x τ)) := by
    simpa only [id_eq, add_zero] using ((intervalIntegral_tendsto_integral_Ioi 0
      (integrableOn_loopIntLHS h hx) tendsto_id).const_mul (((π * x : ℝ) : ℂ)⁻¹)).add harc
  refine ht.congr' ?_; filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [sub_eq_iff_eq_add.mp (contour_zero_to_R_identity (θ := θ) h.isAdmissible.alpha_pos hx hR φ)]
  ring

private lemma loopInt_eq_of_tendsto {α θ x φ : ℝ}
    (ht : Tendsto (fun R : ℝ ↦ ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..R, loopIntRHS α θ x φ τ)
      atTop (𝓝 (((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntLHS α θ x τ)))
    (hi : IntegrableOn (loopIntRHS α θ x φ) (Ioi 0)) :
    ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntLHS α θ x τ =
      ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntRHS α θ x φ τ :=
  tendsto_nhds_unique ht ((intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id).const_mul _)

/-- Improper-integral equality in Lemma `\ref{lem:LoopInt}`, Item 1 (`0 < α < 1`, `|θ| ≤ 1`). -/
theorem tendsto_loopInt_item1 {α θ x φ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : |θ| ≤ 1)
    (hφ0 : 0 ≤ φ) (hφπ : φ < π) (hx : 0 < x) :
    Tendsto (fun R : ℝ ↦ ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..R, loopIntRHS α θ x φ τ)
      atTop (𝓝 (((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntLHS α θ x τ)) :=
  tendsto_loopInt_of_arc (isNonDegenerate_of_lt_one hα0 hα1 hθ) hx
    (tendsto_arcIntegral_item1_of_le hα0 hα1 hθ le_rfl hφ0 hφπ tendsto_id
      ⟨x, hx, Eventually.of_forall fun _ ↦ le_rfl⟩ (tendsto_id.atTop_div_const hx))

/-- Lebesgue `Ioi 0` equality in Lemma `\ref{lem:LoopInt}`, Item 1 (`0 < α < 1`, `|θ| ≤ 1`). -/
theorem loopInt_eq_item1 {α θ x φ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hθ : |θ| ≤ 1)
    (hφ0 : 0 ≤ φ) (hφπ : φ < π) (hx : 0 < x) :
    ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntLHS α θ x τ =
      ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntRHS α θ x φ τ := by
  refine loopInt_eq_of_tendsto (tendsto_loopInt_item1 hα0 hα1 hθ hφ0 hφπ hx) ?_
  rcases eq_or_lt_of_le hφ0 with rfl | hφ_pos
  · rw [show loopIntRHS α θ x 0 = loopIntLHS α θ x from funext (loopIntRHS_zero α θ x)]
    exact integrableOn_loopIntLHS (isNonDegenerate_of_lt_one hα0 hα1 hθ) hx
  · have hs := Real.sin_pos_of_pos_of_lt_pi hφ_pos hφπ
    have hlim : Tendsto (fun τ : ℝ ↦ x ^ (-α) * τ ^ (α - 1)) atTop (𝓝 0) := by
      simpa [mul_zero, neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr hα1)).const_mul _
    refine integrableOn_of_continuousOn_of_exp_bound
      (continuous_loopIntRHS hα0 θ x φ).continuousOn (half_pos hs) ?_
    filter_upwards [eventually_gt_atTop 0, hlim.eventually (ge_mem_nhds (half_pos hs))]
      with τ hτ hrat
    have heq : (τ / x) ^ α = τ * (x ^ (-α) * τ ^ (α - 1)) := by
      rw [Real.div_rpow hτ.le hx.le, Real.rpow_neg hx.le, Real.rpow_sub hτ, Real.rpow_one]
      field_simp [hτ.ne']
    have hpow : (τ / x) ^ α ≤ Real.sin φ / 2 * τ :=
      heq.trans_le (by nlinarith [mul_le_mul_of_nonneg_left hrat hτ.le])
    rw [norm_loopIntRHS, Real.exp_le_exp]
    nlinarith [Real.neg_one_le_cos (α * (φ + π / 2 * θ)),
      Real.rpow_nonneg (div_nonneg hτ.le hx.le) α]

/-- Improper-integral equality in Lemma `\ref{lem:LoopInt}`, Item 2 (`α = 1`, sub-critical `φ`). -/
theorem tendsto_loopInt_item2_of_le {θ x φ : ℝ} (hθ : |θ| < 1) (hφ0 : 0 ≤ φ)
    (hφ : φ ≤ π / 2 - π / 2 * θ) (hx : 0 < x) :
    Tendsto (fun R : ℝ ↦ ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..R, loopIntRHS 1 θ x φ τ)
      atTop (𝓝 (((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntLHS 1 θ x τ)) :=
  tendsto_loopInt_of_arc (isNonDegenerate_of_one hθ) hx
    (tendsto_arcIntegral_item2_fixed_x_of_le hθ hx hφ0 hφ tendsto_id)

/-- Lebesgue `Ioi 0` equality in Lemma `\ref{lem:LoopInt}`, Item 2 (`α = 1`, sub-critical `φ`). -/
theorem loopInt_eq_item2_of_le {θ x φ : ℝ} (hθ : |θ| < 1) (hφ0 : 0 ≤ φ)
    (hφ : φ ≤ π / 2 - π / 2 * θ) (hx : 0 < x) :
    ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntLHS 1 θ x τ =
      ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntRHS 1 θ x φ τ := by
  refine loopInt_eq_of_tendsto (tendsto_loopInt_item2_of_le hθ hφ0 hφ hx)
    (integrableOn_loopIntRHS_one_of_pos_coeff ?_)
  have hθ_lt := abs_lt.mp hθ
  rcases eq_or_lt_of_le hφ0 with rfl | hφ_pos
  · rw [Real.sin_zero, zero_add]; exact mul_pos (inv_pos.mpr hx) (Real.cos_pos_of_mem_Ioo
      ⟨by nlinarith [pi_pos, hθ_lt.1], by nlinarith [pi_pos, hθ_lt.2]⟩)
  · exact add_pos_of_pos_of_nonneg (Real.sin_pos_of_pos_of_lt_pi hφ_pos
      (hφ.trans_lt (by nlinarith [pi_pos, hθ_lt.1]))) (mul_nonneg (inv_nonneg.mpr hx.le)
      (Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos, hθ_lt.1, hφ0], by linarith⟩))

/-- Improper-integral equality in Lemma `\ref{lem:LoopInt}`, Item 2 (`α = 1`, wide `φ ≤ π - ε`). -/
theorem tendsto_loopInt_item2_of_gt {θ ε x φ : ℝ} (hθ : |θ| < 1) (hε0 : 0 < ε) (hεπ : ε < π)
    (hφ0 : 0 < φ) (hφε : φ ≤ π - ε)
    (hx : (min (Real.sin (π / 4 * (1 - θ))) (Real.sin ε))⁻¹ < x) :
    Tendsto (fun R : ℝ ↦ ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..R, loopIntRHS 1 θ x φ τ)
      atTop (𝓝 (((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntLHS 1 θ x τ)) :=
  have hθ_lt := abs_lt.mp hθ
  have hx_pos : 0 < x := lt_trans (inv_pos.mpr (lt_min (Real.sin_pos_of_pos_of_lt_pi (mul_pos
    (by positivity) (sub_pos.mpr hθ_lt.2)) (by nlinarith [pi_pos, hθ_lt.1]))
    (Real.sin_pos_of_pos_of_lt_pi hε0 hεπ))) hx
  tendsto_loopInt_of_arc (isNonDegenerate_of_one hθ) hx_pos
    (tendsto_arcIntegral_item2_of_gt hθ hε0 hεπ le_rfl hφ0.le hφε tendsto_id
      ⟨x, hx, Eventually.of_forall fun _ ↦ le_rfl⟩ (tendsto_id.atTop_div_const hx_pos))

/-- Lebesgue `Ioi 0` equality in Lemma `\ref{lem:LoopInt}`, Item 2 (`α = 1`, wide `φ ≤ π - ε`). -/
theorem loopInt_eq_item2_of_gt {θ ε x φ : ℝ} (hθ : |θ| < 1) (hε0 : 0 < ε) (hεπ : ε < π)
    (hφ0 : 0 < φ) (hφε : φ ≤ π - ε)
    (hx : (min (Real.sin (π / 4 * (1 - θ))) (Real.sin ε))⁻¹ < x) :
    ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntLHS 1 θ x τ =
      ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntRHS 1 θ x φ τ := by
  refine loopInt_eq_of_tendsto (tendsto_loopInt_item2_of_gt hθ hε0 hεπ hφ0 hφε hx)
    (integrableOn_loopIntRHS_one_of_pos_coeff ?_)
  set δ := π / 4 * (1 - θ); set s₁ := min (Real.sin δ) (Real.sin ε); have hθ_lt := abs_lt.mp hθ
  have hδ0 : 0 < δ := mul_pos (by positivity) (sub_pos.mpr hθ_lt.2)
  have hδπ : δ < π := by dsimp [δ]; nlinarith [pi_pos, hθ_lt.1]
  have hs₁ := lt_min (Real.sin_pos_of_pos_of_lt_pi hδ0 hδπ) (Real.sin_pos_of_pos_of_lt_pi hε0 hεπ)
  have hx_pos := lt_trans (inv_pos.mpr hs₁) hx
  rcases le_or_gt φ δ with hle | hgt
  · exact add_pos (Real.sin_pos_of_pos_of_lt_pi hφ0 (hle.trans_lt hδπ)) (mul_pos
      (inv_pos.mpr hx_pos) (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos, hθ_lt.1, hφ0],
        by dsimp [δ] at hle; nlinarith [pi_pos, hθ_lt.2, hle]⟩))
  · have hsin : s₁ ≤ Real.sin φ := by
      dsimp [s₁]; rcases le_total φ (π / 2) with h2 | h2
      · exact (min_le_left _ _).trans (Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [pi_pos]) h2 hgt.le)
      · rw [← Real.sin_pi_sub φ]; exact (min_le_right _ _).trans
          (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos, hε0]) (by linarith)
            (by linarith))
    have hinv : x⁻¹ < s₁ := (inv_lt_comm₀ hs₁ hx_pos).mp hx
    nlinarith [inv_pos.mpr hx_pos, Real.neg_one_le_cos (φ + π / 2 * θ)]

/-- Improper-integral equality in Lemma `\ref{lem:LoopInt}`, Item 3 (`1 < α ≤ 2`). -/
theorem tendsto_loopInt_item3 {α θ x φ : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) (hθ : |θ| ≤ 2 / α - 1)
    (hφ1 : -π / (2 * α) - π / 2 * θ < φ) (hφ2 : φ ≤ π / (2 * α) - π / 2 * θ) (hx : 0 < x) :
    Tendsto (fun R : ℝ ↦ ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..R, loopIntRHS α θ x φ τ)
      atTop (𝓝 (((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntLHS α θ x τ)) := by
  refine tendsto_loopInt_of_arc (isNonDegenerate_of_gt_one hα1 hα2 hθ) hx ?_
  obtain ⟨ha_neg, hb_pos, _⟩ := item3_theta_bounds hα1 hθ
  rcases le_total 0 φ with h0φ | hφ0
  · exact tendsto_arcIntegral_item3_fixed_x hα1 hα2 hθ hx ha_neg h0φ hφ2 tendsto_id
  · simp only [show (fun R : ℝ ↦ arcIntegral α θ x R 0 φ) = fun R ↦ -arcIntegral α θ x R φ 0 from
      funext fun R ↦ arcIntegral_swap α θ x R 0 φ]
    simpa only [neg_zero, id_eq] using
      (tendsto_arcIntegral_item3_fixed_x hα1 hα2 hθ hx hφ1 hφ0 hb_pos.le tendsto_id).neg

/-- Lebesgue `Ioi 0` equality in Lemma `\ref{lem:LoopInt}`, Item 3 (`1 < α ≤ 2`). -/
theorem loopInt_eq_item3 {α θ x φ : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2) (hθ : |θ| ≤ 2 / α - 1)
    (hφ1 : -π / (2 * α) - π / 2 * θ < φ) (hφ2 : φ ≤ π / (2 * α) - π / 2 * θ) (hx : 0 < x) :
    ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntLHS α θ x τ =
      ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntRHS α θ x φ τ := by
  refine loopInt_eq_of_tendsto (tendsto_loopInt_item3 hα1 hα2 hθ hφ1 hφ2 hx) ?_
  have hα0 := zero_lt_one.trans hα1; obtain ⟨_, hb0, hbπ⟩ := item3_theta_bounds hα1 hθ
  rcases eq_or_lt_of_le hφ2 with rfl | hφ_lt
  · refine integrableOn_of_continuousOn_of_exp_bound
      (continuous_loopIntRHS hα0 θ x _).continuousOn (Real.sin_pos_of_pos_of_lt_pi hb0 hbπ) ?_
    filter_upwards [eventually_gt_atTop 0] with τ _
    rw [norm_loopIntRHS, show α * (π / (2 * α) - π / 2 * θ + π / 2 * θ) = π / 2 by
      field_simp [hα0.ne']; ring, Real.cos_pi_div_two, mul_zero, sub_zero, mul_comm τ]
  · have h1 : -(π / 2) < α * (φ + π / 2 * θ) := by
      have := mul_lt_mul_of_pos_left hφ1 hα0; field_simp [hα0.ne'] at this; linarith
    have h2 : α * (φ + π / 2 * θ) < π / 2 := by
      have := mul_lt_mul_of_pos_left hφ_lt hα0; field_simp [hα0.ne'] at this; linarith
    have hcos := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩; set c := Real.cos (α * (φ + π / 2 * θ))
    refine integrableOn_of_continuousOn_of_exp_bound
      (continuous_loopIntRHS hα0 θ x φ).continuousOn zero_lt_one ?_
    filter_upwards [eventually_gt_atTop 0,
      eventually_mul_le_rpow_div hα1 hx (div_pos two_pos hcos)] with τ hτ hpow
    have hbd : 2 * τ ≤ c * (τ / x) ^ α :=
      (mul_le_mul_of_nonneg_left hpow hcos.le).trans_eq' (by field_simp [hcos.ne'])
    rw [norm_loopIntRHS, one_mul]; dsimp [c] at hbd
    exact Real.exp_le_exp.mpr (by nlinarith [hτ.le, Real.neg_one_le_sin φ])

/-! ### Rotated-ray integral formulas for `stdStableDensity` (`x > 0`) -/

private lemma cexp_I_mul_pi_div_two : cexp (I * ((π / 2 : ℝ) : ℂ)) = I := by
  rw [mul_comm, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

private lemma stdStableDensity_eq_ray_aux {α θ x φ : ℝ} (hnd : IsNonDegenerate α θ)
    (hx : 0 < x) (hloop : ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntLHS α θ x τ =
      ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntRHS α θ x φ τ) (c : ℂ)
    (g : ℝ → ℂ) (hg : ∀ τ : ℝ, loopIntRHS α θ x φ τ = c * g τ) :
    stdStableDensity α θ x = (π * x)⁻¹ * (c * ∫ τ in Ioi (0 : ℝ), g τ).re := by
  have hd := stdStableDensity_eq_scaled_integral hnd hx; simp only [← loopIntLHS_apply] at hd
  rw [hd, ← Complex.re_ofReal_mul, Complex.ofReal_inv, hloop, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, ← integral_const_mul]
  congr 2; exact setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ hg τ

/-- Rotated-ray integral formula for `stdStableDensity` (`0 < α < 1`, `|θ| < 1`, `x > 0`). -/
theorem stdStableDensity_eq_ray_integral_lt_one {α θ x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hθ : |θ| < 1) (hx : 0 < x) : stdStableDensity α θ x = (π * x)⁻¹ *
      (I * cexp (-(I * (π / 2 * θ))) * ∫ τ in Ioi (0 : ℝ), cexp (-((τ : ℂ) * cexp (-(I *
        (π / 2 * θ)))) - (((τ / x : ℝ) ^ α : ℝ) : ℂ) * cexp (I * (α * π / 2 : ℝ)))).re := by
  have hθ_lt := abs_lt.mp hθ; set φ₀ := π / 2 - π / 2 * θ
  refine stdStableDensity_eq_ray_aux (φ := φ₀) (isNonDegenerate_of_lt_one hα0 hα1 hθ.le) hx
    (loopInt_eq_item1 hα0 hα1 hθ.le (by dsimp [φ₀]; nlinarith [pi_pos, hθ_lt.2])
      (by dsimp [φ₀]; nlinarith [pi_pos, hθ_lt.1]) hx) _ _ fun τ ↦ ?_
  have hf : cexp (I * (φ₀ : ℂ)) = I * cexp (-(I * (π / 2 * θ))) := by
    rw [show I * (φ₀ : ℂ) = I * ((π / 2 : ℝ) : ℂ) + -(I * ((π : ℂ) / 2 * θ)) by
      dsimp [φ₀]; push_cast; ring, Complex.exp_add, cexp_I_mul_pi_div_two]
  rw [loopIntRHS_apply, ← hf, ← Complex.exp_add]; congr 1
  rw [hf, show α * (φ₀ + π / 2 * θ) = α * π / 2 by dsimp [φ₀]; ring, mul_assoc I (τ : ℂ),
    mul_left_comm (τ : ℂ) I, ← mul_assoc I I, Complex.I_mul_I]; ring

/-- Vanishing on `(0, ∞)` at the negative extremal asymmetry `θ = -1` for `0 < α < 1`. -/
theorem stdStableDensity_lt_one_neg_one_of_pos {α x : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hx : 0 < x) : stdStableDensity α (-1) x = 0 := by
  have h1 : |(-1 : ℝ)| ≤ 1 := by norm_num
  have haux := stdStableDensity_eq_ray_aux (φ := π / 2) (isNonDegenerate_of_lt_one hα0 hα1 h1) hx
    (loopInt_eq_item1 hα0 hα1 h1 Real.pi_div_two_pos.le (by linarith [pi_pos]) hx)
    I (fun τ : ℝ ↦ ((Real.exp (-τ - (τ / x) ^ α) : ℝ) : ℂ)) fun τ ↦ by
      have hI : I * (τ : ℂ) * I = -(τ : ℂ) := by rw [mul_right_comm, Complex.I_mul_I]; ring
      rw [loopIntRHS_apply, cexp_I_mul_pi_div_two, show α * (π / 2 + π / 2 * (-1 : ℝ)) = 0 by
        ring, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, hI, add_comm,
        Complex.exp_add, cexp_I_mul_pi_div_two, show -(τ : ℂ) - (((τ / x : ℝ) ^ α : ℝ) : ℂ) =
          ((-τ - (τ / x) ^ α : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp]
  rw [haux, show (∫ τ in Ioi (0 : ℝ), ((Real.exp (-τ - (τ / x) ^ α) : ℝ) : ℂ)) =
      ((∫ τ in Ioi (0 : ℝ), Real.exp (-τ - (τ / x) ^ α) : ℝ) : ℂ) from integral_ofReal,
    Complex.I_mul_re, Complex.ofReal_im, neg_zero, mul_zero]

/-- Rotated-ray integral formula for `stdStableDensity` (`1 < α ≤ 2`, `|θ| ≤ 2 / α - 1`). -/
theorem stdStableDensity_eq_ray_integral_gt_one {α θ x : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hθ : |θ| ≤ 2 / α - 1) (hx : 0 < x) : stdStableDensity α θ x = (π * x)⁻¹ *
      (cexp (I * (π / (2 * α) - π / 2 * θ : ℝ)) * ∫ τ in Ioi (0 : ℝ), cexp (-((τ : ℂ) *
        cexp (I * ((π / (2 * α) - π / 2 * θ - π / 2 : ℝ)))) -
          I * (((τ / x : ℝ) ^ α : ℝ) : ℂ))).re := by
  have hα0 := zero_lt_one.trans hα1; set φ₁ := π / (2 * α) - π / 2 * θ
  have hlt : -π / (2 * α) - π / 2 * θ < φ₁ := by
    have := div_pos pi_pos hα0; dsimp [φ₁]; linarith [show π / (2 * α) - -π / (2 * α) = π / α by
      ring]
  refine stdStableDensity_eq_ray_aux (φ := φ₁) (isNonDegenerate_of_gt_one hα1 hα2 hθ) hx
    (loopInt_eq_item3 hα1 hα2 hθ hlt le_rfl hx) _ _ fun τ ↦ ?_
  have hrot : I * cexp (I * (φ₁ : ℂ)) = -cexp (I * ((φ₁ - π / 2 : ℝ) : ℂ)) := by
    rw [show I * ((φ₁ - π / 2 : ℝ) : ℂ) = I * (φ₁ : ℂ) - I * ((π / 2 : ℝ) : ℂ) by
      push_cast; ring, Complex.exp_sub, cexp_I_mul_pi_div_two, div_I]; ring
  rw [loopIntRHS_apply, ← Complex.exp_add]; congr 1
  rw [mul_right_comm I (τ : ℂ), hrot, show α * (φ₁ + π / 2 * θ) = π / 2 by
    dsimp [φ₁]; field_simp [hα0.ne']; ring, cexp_I_mul_pi_div_two]; ring

/-! ### Refutation of Lemma `\ref{lem:LoopInt}` Items 4–5 (`pdf_x2inf_eng.tex:283-284`) -/

private lemma not_integrableOn_of_norm_ge_one {f : ℝ → ℂ} (hge : ∀ᶠ τ in atTop, 1 ≤ ‖f τ‖) :
    ¬ IntegrableOn f (Ioi 0) := by
  intro hint; rcases eventually_atTop.mp hge with ⟨τ₀, hτ₀⟩
  have hconst : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioi (max τ₀ 0)) := by
    refine (hint.mono_set (Ioi_subset_Ioi (le_max_right _ 0))).norm.mono'
      aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [Real.norm_of_nonneg zero_le_one]; exact hτ₀ τ ((le_max_left τ₀ 0).trans hτ.le)
  rcases (integrableOn_const_iff (C := (1 : ℝ))).mp hconst with h0 | hvol <;> simp_all [volume_Ioi]

/-- At `φ = π / 2 - π / 2 * θ` (`1 < α ≤ 2`), `loopIntRHS` is not `IntegrableOn` `Ioi 0`. -/
theorem not_integrableOn_loopInt_rhs_gt_one {α θ x : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (_hθ : |θ| ≤ 2 / α - 1) (hx : 0 < x) :
    ¬ IntegrableOn (loopIntRHS α θ x (π / 2 - π / 2 * θ)) (Ioi 0) := by
  have hcos : Real.cos (α * (π / 2 - π / 2 * θ + π / 2 * θ)) < 0 := by
    rw [show α * (π / 2 - π / 2 * θ + π / 2 * θ) = α * (π / 2) by ring]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [pi_pos]) (by nlinarith [pi_pos])
  set c := -Real.cos (α * (π / 2 - π / 2 * θ + π / 2 * θ)); have hc : 0 < c := neg_pos.mpr hcos
  refine not_integrableOn_of_norm_ge_one ?_
  filter_upwards [eventually_gt_atTop 0, eventually_mul_le_rpow_div hα1 hx (inv_pos.mpr hc)]
    with τ _ hpow
  have hmc : τ ≤ c * (τ / x) ^ α :=
    (mul_le_mul_of_nonneg_left hpow hc.le).trans_eq' (by field_simp [hc.ne'])
  rw [norm_loopIntRHS, Real.one_le_exp_iff]; dsimp [c] at hmc
  nlinarith [Real.sin_le_one (π / 2 - π / 2 * θ)]

/-- At `φ = π`, whenever `cos (α (π + π / 2 θ)) ≤ 0`, `loopIntRHS` is not `IntegrableOn` `Ioi 0`. -/
theorem not_integrableOn_loopInt_rhs_pi_of_cos_nonpos {α θ x : ℝ} (_hα : 0 < α) (hx : 0 < x)
    (hcos : Real.cos (α * (π + π / 2 * θ)) ≤ 0) : ¬ IntegrableOn (loopIntRHS α θ x π) (Ioi 0) := by
  refine not_integrableOn_of_norm_ge_one ?_; filter_upwards [eventually_gt_atTop 0] with τ hτ
  rw [norm_loopIntRHS, Real.sin_pi, mul_zero, neg_zero, zero_sub, Real.one_le_exp_iff]
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
    (Real.rpow_nonneg (div_nonneg hτ.le hx.le) _) hcos)

/-- Specialization of `not_integrableOn_loopInt_rhs_pi_of_cos_nonpos` at `α = 1, |θ| < 1`. -/
theorem not_integrableOn_loopInt_rhs_pi_one {θ x : ℝ} (hθ : |θ| < 1) (hx : 0 < x) :
    ¬ IntegrableOn (loopIntRHS 1 θ x π) (Ioi 0) := by
  refine not_integrableOn_loopInt_rhs_pi_of_cos_nonpos zero_lt_one hx ?_; have hθ_lt := abs_lt.mp hθ
  rw [one_mul, Real.cos_add, Real.cos_pi, Real.sin_pi, neg_one_mul, zero_mul, sub_zero]
  exact neg_nonpos.mpr (Real.cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos, hθ_lt.1],
    by nlinarith [pi_pos, hθ_lt.2]⟩).le

/-- At `α = 2, θ = 0, φ = π`, both integrals on `Ioi 0` converge, yet `eq:loopInt_eq` fails. -/
theorem loopInt_ne_at_two_zero_pi {x : ℝ} (hx : 0 < x) :
    ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntLHS 2 0 x τ ≠
      ((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in Ioi (0 : ℝ), loopIntRHS 2 0 x π τ := by
  have hexp_pi : cexp (I * (π : ℂ)) = -1 := by rw [mul_comm, Complex.exp_pi_mul_I]
  have hint_eq : ∫ τ in Ioi (0 : ℝ), loopIntRHS 2 0 x π τ =
      -starRingEnd ℂ (∫ τ in Ioi (0 : ℝ), loopIntLHS 2 0 x τ) := by
    rw [← integral_conj, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioi fun τ _ ↦ ?_
    have h2pi : cexp (I * ((2 * (π + π / 2 * 0) : ℝ) : ℂ)) = 1 := by
      rw [show I * ((2 * (π + π / 2 * 0) : ℝ) : ℂ) = (2 : ℕ) * ((π : ℂ) * I) by
        push_cast; ring, Complex.exp_nat_mul, Complex.exp_pi_mul_I]; norm_num
    rw [loopIntRHS_apply, loopIntLHS_apply, ← Complex.exp_conj, hexp_pi, h2pi,
      show cexp (I * ((π / 2 * 2 * 0 : ℝ) : ℂ)) = 1 by simp]
    simp only [mul_neg, mul_one, map_sub, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [add_comm, Complex.exp_add, hexp_pi, neg_one_mul]; congr 2; ring
  have hre_pos : 0 < (π * x)⁻¹ * (∫ τ in Ioi (0 : ℝ), loopIntLHS 2 0 x τ).re := by
    have hd := stdStableDensity_eq_scaled_integral
      (isNonDegenerate_of_gt_one one_lt_two le_rfl (by norm_num : |(0 : ℝ)| ≤ 2 / 2 - 1)) hx
    simp only [← loopIntLHS_apply] at hd; rw [← hd, stdStableDensity_two_eq_gaussianPDFReal]
    exact ProbabilityTheory.gaussianPDFReal_pos 0 2 x (by norm_num)
  intro heq; have hre := congrArg Complex.re heq
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, hint_eq, mul_neg, Complex.neg_re,
    Complex.re_ofReal_mul, Complex.conj_re] at hre; linarith

/-- Exact closed form of the truncated integral at `α = 2, θ = 0, φ = π / 2`. -/
theorem integral_loopInt_rhs_two_zero_pi_div_two (x R : ℝ) :
    ∫ τ in (0 : ℝ)..R, loopIntRHS 2 0 x (π / 2) τ =
      I * ((∫ τ in (0 : ℝ)..R, Real.exp ((τ / x) ^ 2 - τ) : ℝ) : ℂ) := by
  have hpi : cexp (I * ((2 * (π / 2 + π / 2 * 0) : ℝ) : ℂ)) = -1 := by
    rw [show ((2 * (π / 2 + π / 2 * 0) : ℝ) : ℂ) = (π : ℂ) by push_cast; ring, mul_comm,
      Complex.exp_pi_mul_I]
  rw [← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hI : I * (τ : ℂ) * I = -(τ : ℂ) := by rw [mul_right_comm, Complex.I_mul_I]; ring
  rw [loopIntRHS_apply, cexp_I_mul_pi_div_two, hpi, show (((τ / x : ℝ) ^ (2 : ℝ) : ℝ) : ℂ) =
    (((τ / x) ^ 2 : ℝ) : ℂ) by norm_cast, hI, add_comm, Complex.exp_add, cexp_I_mul_pi_div_two,
    show -(τ : ℂ) - (((τ / x) ^ 2 : ℝ) : ℂ) * -1 = (((τ / x) ^ 2 - τ : ℝ) : ℂ) by
      push_cast; ring, ← Complex.ofReal_exp]

/-- Divergence of `(∫ τ in 0..R, loopIntRHS 2 0 x (π / 2) τ).im` to `+∞`. -/
theorem tendsto_im_loopInt_rhs_two_zero_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ ↦ (∫ τ in (0 : ℝ)..R, loopIntRHS 2 0 x (π / 2) τ).im) atTop atTop := by
  have hc : Continuous fun τ : ℝ ↦ Real.exp ((τ / x) ^ 2 - τ) := by fun_prop
  suffices h : Tendsto (fun R : ℝ ↦ ∫ τ in (0 : ℝ)..R, Real.exp ((τ / x) ^ 2 - τ)) atTop atTop by
    simpa only [integral_loopInt_rhs_two_zero_pi_div_two, Complex.I_mul_im, Complex.ofReal_re]
      using h
  set a := 2 * x ^ 2
  refine tendsto_atTop_mono' atTop ?_ (tendsto_id.atTop_add (tendsto_const_nhds (x := -a)))
  filter_upwards [eventually_ge_atTop a] with R hR
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 a) (hc.intervalIntegrable a R)
  have h1 : 0 ≤ ∫ τ in (0 : ℝ)..a, Real.exp ((τ / x) ^ 2 - τ) :=
    intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ (Real.exp_pos _).le
  have h2 : R - a ≤ ∫ τ in a..R, Real.exp ((τ / x) ^ 2 - τ) := by
    refine (intervalIntegral.integral_mono_on hR intervalIntegrable_const
      (hc.intervalIntegrable a R) fun τ hτ ↦ Real.one_le_exp_iff.mpr (sub_nonneg.mpr ?_))
      |>.trans_eq' (by simp [smul_eq_mul])
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hx)]; nlinarith [hτ.1, sq_nonneg x]
  dsimp [id_eq]; linarith

/-- Divergence of `‖((π x)⁻¹ ∫ τ in 0..R, loopIntRHS 2 0 x (π / 2))‖` to `+∞` as `R → ∞`. -/
theorem tendsto_integral_loopInt_rhs_two_zero_atTop {x : ℝ} (hx : 0 < x) :
    Tendsto (fun R : ℝ ↦
      ‖((π * x : ℝ) : ℂ)⁻¹ * ∫ τ in (0 : ℝ)..R, loopIntRHS 2 0 x (π / 2) τ‖) atTop atTop := by
  have hev := (tendsto_im_loopInt_rhs_two_zero_atTop hx).eventually_ge_atTop 0
  have hn : Tendsto (fun R : ℝ ↦ ‖∫ τ in (0 : ℝ)..R, loopIntRHS 2 0 x (π / 2) τ‖) atTop atTop :=
    tendsto_atTop_mono (fun R ↦ Complex.abs_im_le_norm _)
      ((tendsto_im_loopInt_rhs_two_zero_atTop hx).congr'
        (by filter_upwards [hev] with R hR; exact (abs_of_nonneg hR).symm))
  refine (hn.const_mul_atTop (inv_pos.mpr (mul_pos pi_pos hx))).congr fun R ↦ ?_
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (mul_pos pi_pos hx)]

/-- The improper integral at `α = 2, θ = 0, φ = π / 2` fails to converge to any complex limit. -/
theorem not_tendsto_loopInt_rhs_two_zero {x : ℝ} (hx : 0 < x) :
    ¬ ∃ L : ℂ, Tendsto (fun R : ℝ ↦ ((π * x : ℝ) : ℂ)⁻¹ *
      ∫ τ in (0 : ℝ)..R, loopIntRHS 2 0 x (π / 2) τ) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  rcases ((hL.norm.eventually (Iio_mem_nhds (lt_add_one ‖L‖))).and
    ((tendsto_integral_loopInt_rhs_two_zero_atTop hx).eventually_ge_atTop (‖L‖ + 1))).exists
    with ⟨_, h1, h2⟩; linarith

end Papers.arxiv_2303_03016

end
