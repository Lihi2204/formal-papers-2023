module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Costabel, "Convergence of a simple
   discretization of the finite Hilbert transformation", arXiv:2303.13693,
   https://arxiv.org/abs/2303.13693v2, DOI: https://doi.org/10.1016/j.camwa.2023.09.004. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13693.NumericalRangeResolvent

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.RieszTransform.Kernel

/-!
# Mellin Transform and Contour Evaluation for the Finite Hilbert Spectrum

Helper Mellin-transform integrals, dominated-convergence limits, and rectangular contour
evaluation of hyperbolic-secant integrals used in proving Proposition 2.1
of Martin Costabel's *Convergence of a simple discretization of the finite Hilbert transformation*
(`arXiv:2303.13693v2`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Interval FourierTransform Real
open MeasureTheory Set Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2303_13693

/-- Mellin exponent $s = -1/2 + \delta + i\gamma$. -/
def mellinExp (δ γ : ℝ) : ℂ :=
  -1 / 2 + (δ : ℂ) + Complex.I * γ

@[simp] theorem mellinExp_def (δ γ : ℝ) :
    mellinExp δ γ = -1 / 2 + (δ : ℂ) + Complex.I * γ := rfl

/-- Mellin integrand $s^{-1/2 + \delta + i\gamma} (c + \sigma i s)^{-1}$ for $s > 0$. -/
def mellinKernel (c σ δ γ s : ℝ) : ℂ :=
  ((s : ℝ) : ℂ) ^ mellinExp δ γ * ((c : ℂ) + (σ : ℂ) * Complex.I * s)⁻¹

@[simp] theorem mellinKernel_apply (c σ δ γ s : ℝ) :
    mellinKernel c σ δ γ s =
      ((s : ℝ) : ℂ) ^ mellinExp δ γ * ((c : ℂ) + (σ : ℂ) * Complex.I * s)⁻¹ :=
  rfl

/-- Improper Mellin integral
$\int_0^\infty s^{-1/2 + \delta + i\gamma} (c + \sigma i s)^{-1}\,ds$. -/
def mellinIntegral (c σ δ γ : ℝ) : ℂ :=
  ∫ s in Ioi (0 : ℝ), mellinKernel c σ δ γ s

theorem mellinIntegral_def (c σ δ γ : ℝ) :
    mellinIntegral c σ δ γ = ∫ s in Ioi (0 : ℝ), mellinKernel c σ δ γ s := rfl

private lemma norm_inv_sign_add_I_mul_le {c σ s : ℝ} (hc : c ^ 2 = 1) (hσ : σ ^ 2 = 1)
    (hs : 0 < s) :
    ‖((c : ℂ) + (σ : ℂ) * Complex.I * s)⁻¹‖ ≤ if s ≤ 1 then 1 else s⁻¹ := by
  have hre : (((c : ℂ) + (σ : ℂ) * Complex.I * s)).re = c := by simp
  have him : (((c : ℂ) + (σ : ℂ) * Complex.I * s)).im = σ * s := by simp
  have hnsq : ‖(c : ℂ) + (σ : ℂ) * Complex.I * s‖ ^ 2 = 1 + s ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
    calc c * c + σ * s * (σ * s) = c ^ 2 + σ ^ 2 * s ^ 2 := by ring
      _ = 1 + 1 * s ^ 2 := by rw [hc, hσ]
      _ = 1 + s ^ 2 := by ring
  rw [norm_inv]
  by_cases hs1 : s ≤ 1
  · simp only [hs1, ↓reduceIte]
    have hge1 : 1 ≤ ‖(c : ℂ) + (σ : ℂ) * Complex.I * s‖ := by
      nlinarith [norm_nonneg ((c : ℂ) + (σ : ℂ) * Complex.I * s), sq_nonneg s]
    exact inv_le_one_of_one_le₀ hge1
  · simp only [hs1, ↓reduceIte]
    have hges : s ≤ ‖(c : ℂ) + (σ : ℂ) * Complex.I * s‖ := by
      nlinarith [norm_nonneg ((c : ℂ) + (σ : ℂ) * Complex.I * s)]
    exact inv_anti₀ hs hges

/-- Integrable dominating function $\mathbf{1}_{s \le 1} s^{-1/2} + \mathbf{1}_{s > 1} s^{-5/4}$ on
$(0, \infty)$ for Mellin kernels with $0 \le \delta \le 1/4$. -/
def mellinDomFun (s : ℝ) : ℝ :=
  if s ≤ 1 then s ^ (-1 / 2 : ℝ) else s ^ (-5 / 4 : ℝ)

@[simp] theorem mellinDomFun_apply (s : ℝ) :
    mellinDomFun s = if s ≤ 1 then s ^ (-1 / 2 : ℝ) else s ^ (-5 / 4 : ℝ) := rfl

theorem integrableOn_mellinDomFun : IntegrableOn mellinDomFun (Ioi (0 : ℝ)) volume := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ)), integrableOn_union]
  refine ⟨?_, ?_⟩
  · have hint : IntervalIntegrable (fun s : ℝ ↦ s ^ (-1 / 2 : ℝ)) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
    refine hint.congr_fun (fun s hs ↦ ?_) measurableSet_Ioc
    simp [mellinDomFun, hs.2]
  · have hint : IntegrableOn (fun s : ℝ ↦ s ^ (-5 / 4 : ℝ)) (Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
    refine hint.congr_fun (fun s hs ↦ ?_) measurableSet_Ioi
    simp [mellinDomFun, not_le.mpr hs]

theorem norm_mellinKernel_le_mellinDomFun {c σ δ γ s : ℝ} (hc : c ^ 2 = 1) (hσ : σ ^ 2 = 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) (hs : 0 < s) :
    ‖mellinKernel c σ δ γ s‖ ≤ mellinDomFun s := by
  rw [mellinKernel, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hs]
  have hre : (mellinExp δ γ).re = -1 / 2 + δ := by simp [mellinExp]
  rw [hre]
  have hinv := norm_inv_sign_add_I_mul_le hc hσ hs
  by_cases hs1 : s ≤ 1
  · simp only [hs1, ↓reduceIte, mellinDomFun] at hinv ⊢
    have hrp : s ^ (-1 / 2 + δ) ≤ s ^ (-1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hs hs1 (by linarith)
    calc s ^ (-1 / 2 + δ) * ‖((c : ℂ) + (σ : ℂ) * Complex.I * s)⁻¹‖
        ≤ s ^ (-1 / 2 + δ) * 1 :=
          mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hs.le _)
      _ = s ^ (-1 / 2 + δ) := mul_one _
      _ ≤ s ^ (-1 / 2 : ℝ) := hrp
  · simp only [hs1, ↓reduceIte, mellinDomFun] at hinv ⊢
    have hs1' : 1 ≤ s := (not_le.mp hs1).le
    have hrp : s ^ (-3 / 2 + δ) ≤ s ^ (-5 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hs1' (by linarith)
    calc s ^ (-1 / 2 + δ) * ‖((c : ℂ) + (σ : ℂ) * Complex.I * s)⁻¹‖
        ≤ s ^ (-1 / 2 + δ) * s⁻¹ :=
          mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hs.le _)
      _ = s ^ (-1 / 2 + δ) * s ^ (-1 : ℝ) := by rw [Real.rpow_neg_one]
      _ = s ^ (-3 / 2 + δ) := by
          rw [← Real.rpow_add hs]; congr 1; ring
      _ ≤ s ^ (-5 / 4 : ℝ) := hrp

private lemma aestronglyMeasurable_mellinKernel (c σ δ γ : ℝ) (hc : c ^ 2 = 1) :
    AEStronglyMeasurable (mellinKernel c σ δ γ) (volume.restrict (Ioi (0 : ℝ))) := by
  refine ContinuousOn.aestronglyMeasurable (fun s hs ↦ ?_) measurableSet_Ioi
  have hs_pos : 0 < s := hs
  have hcpow : ContinuousAt (fun t : ℝ ↦ ((t : ℝ) : ℂ) ^ mellinExp δ γ) s :=
    (Complex.continuousAt_ofReal_cpow_const s (mellinExp δ γ) (Or.inr hs_pos.ne')).comp
      continuous_id.continuousAt
  have hden : (c : ℂ) + (σ : ℂ) * Complex.I * s ≠ 0 := by
    intro h0
    have hre : ((c : ℂ) + (σ : ℂ) * Complex.I * s).re = c := by simp
    rw [h0, Complex.zero_re] at hre
    rw [← hre] at hc
    norm_num at hc
  have hinv : ContinuousAt (fun t : ℝ ↦ ((c : ℂ) + (σ : ℂ) * Complex.I * t)⁻¹) s :=
    ((continuousAt_const.add (continuousAt_const.mul Complex.continuous_ofReal.continuousAt)).inv₀
      hden)
  exact (hcpow.mul hinv).continuousWithinAt

theorem integrableOn_mellinKernel {c σ δ γ : ℝ} (hc : c ^ 2 = 1) (hσ : σ ^ 2 = 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) :
    IntegrableOn (mellinKernel c σ δ γ) (Ioi (0 : ℝ)) volume := by
  refine integrableOn_mellinDomFun.mono' (aestronglyMeasurable_mellinKernel c σ δ γ hc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact norm_mellinKernel_le_mellinDomFun hc hσ hδ0 hδ1 hs

theorem tendsto_mellinIntegral_zero {c σ γ : ℝ} (hc : c ^ 2 = 1) (hσ : σ ^ 2 = 1) :
    Tendsto (fun δ : ℝ ↦ mellinIntegral c σ δ γ) (𝓝[>] 0) (𝓝 (mellinIntegral c σ 0 γ)) := by
  refine tendsto_integral_filter_of_dominated_convergence mellinDomFun ?_ ?_
    integrableOn_mellinDomFun ?_
  · filter_upwards [self_mem_nhdsWithin] with δ _
    exact aestronglyMeasurable_mellinKernel c σ δ γ hc
  · have hmem : Ioc (0 : ℝ) (1 / 4) ∈ 𝓝[>] (0 : ℝ) := Ioc_mem_nhdsGT (by norm_num)
    filter_upwards [hmem] with δ hδ
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact norm_mellinKernel_le_mellinDomFun hc hσ hδ.1.le hδ.2 hs
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs_pos : 0 < s := hs
    have hcont_exp : Continuous (fun δ : ℝ ↦ mellinExp δ γ) := by
      unfold mellinExp; fun_prop
    have hcont : Continuous (fun δ : ℝ ↦ mellinKernel c σ δ γ s) := by
      unfold mellinKernel
      exact (Continuous.const_cpow hcont_exp
        (Or.inl (Complex.ofReal_ne_zero.mpr hs_pos.ne'))).mul continuous_const
    exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

/-- Hyperbolic-secant Fourier integral
$\int_{\mathbb{R}} \frac{e^{i\gamma u + u/2}}{e^u + e^{-u}}\,du$. -/
def sechPlusIntegral (γ : ℝ) : ℂ :=
  ∫ u : ℝ, Complex.exp (Complex.I * γ * u + (u : ℂ) / 2) / (Complex.exp u + Complex.exp (-u))

/-- Hyperbolic-secant Fourier integral
$\int_{\mathbb{R}} \frac{e^{i\gamma u - u/2}}{e^u + e^{-u}}\,du$. -/
def sechMinusIntegral (γ : ℝ) : ℂ :=
  ∫ u : ℝ, Complex.exp (Complex.I * γ * u - (u : ℂ) / 2) / (Complex.exp u + Complex.exp (-u))

private lemma integrable_sechPlusIntegrand (γ : ℝ) :
    Integrable (fun u : ℝ ↦
      Complex.exp (Complex.I * γ * u + (u : ℂ) / 2) / (Complex.exp u + Complex.exp (-u))) := by
  have hdom : Integrable (fun u : ℝ ↦ Real.exp (-|u| / 2)) volume := by
    have hpos : 0 < (1 / 2 : ℝ) := by norm_num
    exact (TauCeti.integrable_exp_neg_mul_abs hpos).congr (.of_forall fun u ↦ by
      dsimp only; congr 1; ring)
  have hcont : Continuous (fun u : ℝ ↦
      Complex.exp (Complex.I * γ * u + (u : ℂ) / 2) / (Complex.exp u + Complex.exp (-u))) := by
    refine Continuous.div₀ (by fun_prop) (by fun_prop) fun u ↦ ?_
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by positivity)
  refine hdom.mono' hcont.aestronglyMeasurable (.of_forall fun u ↦ ?_)
  have hden_pos : 0 < Real.exp u + Real.exp (-u) := by positivity
  have hden_eq : ‖Complex.exp u + Complex.exp (-u)‖ = Real.exp u + Real.exp (-u) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  have hnum_re : (Complex.I * γ * u + (u : ℂ) / 2).re = u / 2 := by simp
  rw [norm_div, Complex.norm_exp, hnum_re, hden_eq, div_le_iff₀ hden_pos]
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]
    have h1 : Real.exp (u / 2) = Real.exp (-u / 2) * Real.exp u := by
      rw [← Real.exp_add]; congr 1; ring
    nlinarith [Real.exp_pos (-u / 2), Real.exp_pos (-u)]
  · have hlt : u < 0 := not_le.mp hu
    rw [abs_of_neg hlt]
    have h1 : Real.exp (u / 2) ≤ Real.exp (-(-u) / 2) * Real.exp (-u) := by
      have heq : Real.exp (-(-u) / 2) * Real.exp (-u) = Real.exp (-u / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [heq]
      exact Real.exp_le_exp.mpr (by linarith)
    nlinarith [Real.exp_pos (-(-u) / 2), Real.exp_pos u]

theorem mellinIntegral_zero_eq_exp_integral (c σ γ : ℝ) (hc : c ^ 2 = 1) (hσ : σ ^ 2 = 1) :
    mellinIntegral c σ 0 γ =
      (c : ℂ) * sechMinusIntegral γ - (σ : ℂ) * Complex.I * sechPlusIntegral γ := by
  unfold mellinIntegral
  rw [← Real.range_exp, ← Set.image_univ,
    MeasureTheory.integral_image_eq_integral_deriv_smul_of_monotoneOn MeasurableSet.univ
      (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) (Real.exp_monotone.monotoneOn univ)]
  have hpoint : ∀ u : ℝ,
      Real.exp u • mellinKernel c σ 0 γ (Real.exp u) =
        (c : ℂ) * (Complex.exp (Complex.I * γ * u - (u : ℂ) / 2) /
          (Complex.exp u + Complex.exp (-u))) -
        (σ : ℂ) * Complex.I * (Complex.exp (Complex.I * γ * u + (u : ℂ) / 2) /
          (Complex.exp u + Complex.exp (-u))) := by
    intro u
    rw [Complex.real_smul, mellinKernel]
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have hcpow : ((Real.exp u : ℝ) : ℂ) ^ mellinExp 0 γ =
        Complex.exp (-(u : ℂ) / 2 + Complex.I * γ * u) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne'),
        ← Complex.ofReal_log hexp_pos.le, Real.log_exp]
      congr 1; simp [mellinExp]; ring
    rw [hcpow]
    have hden1 : (c : ℂ) + (σ : ℂ) * Complex.I * ((Real.exp u : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have hre : ((c : ℂ) + (σ : ℂ) * Complex.I * ((Real.exp u : ℝ) : ℂ)).re = c := by simp
      rw [h0, Complex.zero_re] at hre
      rw [← hre] at hc
      norm_num at hc
    have hden2 : ((Real.exp u : ℝ) : ℂ) + Complex.exp (-u) ≠ 0 := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_add]
      exact Complex.ofReal_ne_zero.mpr (by positivity)
    have hnum_id :
        ((Real.exp u : ℝ) : ℂ) * Complex.exp (-(u : ℂ) / 2 + Complex.I * γ * u) *
          (((Real.exp u : ℝ) : ℂ) + Complex.exp (-u)) =
        ((c : ℂ) * Complex.exp (Complex.I * γ * u - (u : ℂ) / 2) -
          (σ : ℂ) * Complex.I * Complex.exp (Complex.I * γ * u + (u : ℂ) / 2)) *
          ((c : ℂ) + (σ : ℂ) * Complex.I * ((Real.exp u : ℝ) : ℂ)) := by
      rw [Complex.ofReal_exp]
      have hc2 : (c : ℂ) ^ 2 = 1 := by exact_mod_cast hc
      have hσ2 : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
      have h1 : Complex.exp u * Complex.exp (-(u : ℂ) / 2 + Complex.I * γ * u) *
          Complex.exp u = Complex.exp (Complex.I * γ * u + (u : ℂ) / 2) * Complex.exp u := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      have h2 : Complex.exp u * Complex.exp (-(u : ℂ) / 2 + Complex.I * γ * u) *
          Complex.exp (-u) = Complex.exp (Complex.I * γ * u - (u : ℂ) / 2) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      have h3 : Complex.exp (Complex.I * γ * u - (u : ℂ) / 2) * Complex.exp u =
          Complex.exp (Complex.I * γ * u + (u : ℂ) / 2) := by
        rw [← Complex.exp_add]; congr 1; ring
      calc Complex.exp u * Complex.exp (-(u : ℂ) / 2 + Complex.I * γ * u) *
            (Complex.exp u + Complex.exp (-u))
          = Complex.exp u * Complex.exp (-(u : ℂ) / 2 + Complex.I * γ * u) * Complex.exp u +
            Complex.exp u * Complex.exp (-(u : ℂ) / 2 + Complex.I * γ * u) * Complex.exp (-u) := by
              ring
        _ = Complex.exp (Complex.I * γ * u + (u : ℂ) / 2) * Complex.exp u +
            Complex.exp (Complex.I * γ * u - (u : ℂ) / 2) := by rw [h1, h2]
        _ = ((c : ℂ) ^ 2) * Complex.exp (Complex.I * γ * u - (u : ℂ) / 2) +
            ((σ : ℂ) ^ 2) * Complex.exp (Complex.I * γ * u + (u : ℂ) / 2) * Complex.exp u := by
              rw [hc2, hσ2]; ring
        _ = ((c : ℂ) * Complex.exp (Complex.I * γ * u - (u : ℂ) / 2) -
              (σ : ℂ) * Complex.I * Complex.exp (Complex.I * γ * u + (u : ℂ) / 2)) *
              ((c : ℂ) + (σ : ℂ) * Complex.I * Complex.exp u) := by
              rw [← h3]
              ring_nf
              rw [Complex.I_sq]
              ring
    have hcalc : ((Real.exp u : ℝ) : ℂ) *
          (Complex.exp (-(u : ℂ) / 2 + Complex.I * γ * u) *
            ((c : ℂ) + (σ : ℂ) * Complex.I * ((Real.exp u : ℝ) : ℂ))⁻¹) =
        (c : ℂ) * (Complex.exp (Complex.I * γ * u - (u : ℂ) / 2) /
            (((Real.exp u : ℝ) : ℂ) + Complex.exp (-u))) -
          (σ : ℂ) * Complex.I * (Complex.exp (Complex.I * γ * u + (u : ℂ) / 2) /
            (((Real.exp u : ℝ) : ℂ) + Complex.exp (-u))) := by
      calc ((Real.exp u : ℝ) : ℂ) *
            (Complex.exp (-(u : ℂ) / 2 + Complex.I * γ * u) *
              ((c : ℂ) + (σ : ℂ) * Complex.I * ((Real.exp u : ℝ) : ℂ))⁻¹)
          = (((Real.exp u : ℝ) : ℂ) * Complex.exp (-(u : ℂ) / 2 + Complex.I * γ * u) *
              (((Real.exp u : ℝ) : ℂ) + Complex.exp (-u))) /
              (((c : ℂ) + (σ : ℂ) * Complex.I * ((Real.exp u : ℝ) : ℂ)) *
                (((Real.exp u : ℝ) : ℂ) + Complex.exp (-u))) := by
            field_simp [hden1, hden2]
        _ = (((c : ℂ) * Complex.exp (Complex.I * γ * u - (u : ℂ) / 2) -
              (σ : ℂ) * Complex.I * Complex.exp (Complex.I * γ * u + (u : ℂ) / 2)) *
              ((c : ℂ) + (σ : ℂ) * Complex.I * ((Real.exp u : ℝ) : ℂ))) /
              (((c : ℂ) + (σ : ℂ) * Complex.I * ((Real.exp u : ℝ) : ℂ)) *
                (((Real.exp u : ℝ) : ℂ) + Complex.exp (-u))) := by rw [hnum_id]
        _ = (c : ℂ) * (Complex.exp (Complex.I * γ * u - (u : ℂ) / 2) /
              (((Real.exp u : ℝ) : ℂ) + Complex.exp (-u))) -
            (σ : ℂ) * Complex.I * (Complex.exp (Complex.I * γ * u + (u : ℂ) / 2) /
              (((Real.exp u : ℝ) : ℂ) + Complex.exp (-u))) := by
            field_simp [hden1, hden2]
            exact mul_div_cancel_right₀ _ (by convert hden1 using 1; ring)
    simpa only [Complex.ofReal_exp] using hcalc
  simp_rw [hpoint]
  have hint_plus := integrable_sechPlusIntegrand γ
  have hint_minus : Integrable (fun u : ℝ ↦
      Complex.exp (Complex.I * γ * u - (u : ℂ) / 2) / (Complex.exp u + Complex.exp (-u))) := by
    have hcomp := (integrable_sechPlusIntegrand (-γ)).comp_neg
    refine hcomp.congr (.of_forall fun u ↦ ?_)
    dsimp only [Function.comp_apply]
    push_cast
    rw [neg_neg, add_comm (Complex.exp (-u))]
    congr 2
    ring
  rw [MeasureTheory.setIntegral_univ,
    integral_sub (hint_minus.const_mul _) (hint_plus.const_mul _),
    integral_const_mul, integral_const_mul]
  rfl

private def sechNumer (γ : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (Complex.I * γ * w + w / 2)

private def sechDenom (w : ℂ) : ℂ :=
  Complex.exp w + Complex.exp (-w)

private def sechPole : ℂ :=
  ((Real.pi / 2 : ℝ) : ℂ) * Complex.I

private lemma sechDenom_sechPole : sechDenom sechPole = 0 := by
  unfold sechDenom sechPole
  push_cast
  have h1 : Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) = Complex.I :=
    Complex.exp_pi_div_two_mul_I
  have h2 : Complex.exp (-((Real.pi : ℂ) / 2 * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, h1, Complex.inv_I]
  rw [h1, h2]
  ring

private lemma deriv_sechDenom_sechPole : deriv sechDenom sechPole = 2 * Complex.I := by
  have hd : HasDerivAt sechDenom (Complex.exp sechPole - Complex.exp (-sechPole)) sechPole := by
    change HasDerivAt (Complex.exp + Complex.exp ∘ Neg.neg)
      (Complex.exp sechPole - Complex.exp (-sechPole)) sechPole
    have h1 := (Complex.hasDerivAt_exp sechPole).add
      ((Complex.hasDerivAt_exp (-sechPole)).comp sechPole (hasDerivAt_neg sechPole))
    simpa [sub_eq_add_neg] using h1
  rw [hd.deriv]
  unfold sechPole
  push_cast
  have h1 : Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) = Complex.I :=
    Complex.exp_pi_div_two_mul_I
  have h2 : Complex.exp (-((Real.pi : ℂ) / 2 * Complex.I)) = -Complex.I := by
    rw [Complex.exp_neg, h1, Complex.inv_I]
  rw [h1, h2]
  ring

private lemma sechDenom_ne_zero_on_strip {w : ℂ} (hw0 : 0 ≤ w.im) (hwpi : w.im ≤ Real.pi)
    (hne : w ≠ sechPole) : sechDenom w ≠ 0 := by
  intro h0
  have hexp_eq : Complex.exp (2 * w) = Complex.exp ((Real.pi : ℂ) * Complex.I) := by
    have hmul : Complex.exp w * (Complex.exp w + Complex.exp (-w)) = 0 := by
      rw [← sechDenom, h0, mul_zero]
    have h2w : Complex.exp (2 * w) = Complex.exp w * Complex.exp w := by
      rw [two_mul, Complex.exp_add]
    have hexp_one : Complex.exp w * Complex.exp (-w) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [h2w, Complex.exp_pi_mul_I]
    linear_combination hmul - hexp_one
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp_eq
  have him := congrArg Complex.im hk
  have him_lhs : (2 * w).im = 2 * w.im := by simp
  have him_rhs : ((Real.pi : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im =
      Real.pi * (1 + 2 * (k : ℝ)) := by
    simp [Complex.mul_im]
    ring
  rw [him_lhs, him_rhs] at him
  have hk_low : -1 ≤ 2 * (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk_high : 2 * (k : ℝ) ≤ 1 := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have hk_low' : (-1 : ℤ) ≤ 2 * k := by exact_mod_cast hk_low
    have hk_high' : 2 * k ≤ (1 : ℤ) := by exact_mod_cast hk_high
    omega
  apply hne
  rw [hk0, Int.cast_zero, zero_mul, add_zero] at hk
  unfold sechPole
  push_cast
  linear_combination (1 / 2 : ℂ) * hk

private def sechRegPart (γ : ℝ) (w : ℂ) : ℂ :=
  (2 * Complex.I * dslope (sechNumer γ) sechPole w -
    sechNumer γ sechPole * dslope (dslope sechDenom sechPole) sechPole w) /
  ((2 * Complex.I) *
    (2 * Complex.I + (w - sechPole) * dslope (dslope sechDenom sechPole) sechPole w))

private lemma sechRegPart_denom_ne_zero {w : ℂ} (hw0 : 0 ≤ w.im) (hwpi : w.im ≤ Real.pi) :
    (2 * Complex.I) *
      (2 * Complex.I + (w - sechPole) * dslope (dslope sechDenom sechPole) sechPole w) ≠ 0 := by
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  refine mul_ne_zero h2i ?_
  rcases eq_or_ne w sechPole with rfl | hne
  · simp [h2i]
  · have hd2 : (w - sechPole) * dslope (dslope sechDenom sechPole) sechPole w =
        dslope sechDenom sechPole w - 2 * Complex.I := by
      have hsub := sub_smul_dslope (dslope sechDenom sechPole) sechPole w
      rw [smul_eq_mul, dslope_same, deriv_sechDenom_sechPole] at hsub
      exact hsub
    rw [hd2, add_sub_cancel, dslope_of_ne _ hne, slope_def_field, sechDenom_sechPole, sub_zero]
    exact div_ne_zero (sechDenom_ne_zero_on_strip hw0 hwpi hne) (sub_ne_zero.mpr hne)

private lemma differentiableAt_sechRegPart (γ : ℝ) {w : ℂ} (hw0 : 0 ≤ w.im)
    (hwpi : w.im ≤ Real.pi) : DifferentiableAt ℂ (sechRegPart γ) w := by
  have hnum_diff : Differentiable ℂ (sechNumer γ) := by
    unfold sechNumer; fun_prop
  have hden_diff : Differentiable ℂ sechDenom := by
    unfold sechDenom; fun_prop
  have hd1 : AnalyticAt ℂ (dslope (sechNumer γ) sechPole) w :=
    (hnum_diff.analyticAt w).dslope sechPole
  have hd2 : AnalyticAt ℂ (dslope (dslope sechDenom sechPole) sechPole) w :=
    ((hden_diff.analyticAt w).dslope sechPole).dslope sechPole
  unfold sechRegPart
  refine DifferentiableAt.div ?_ ?_ (sechRegPart_denom_ne_zero hw0 hwpi)
  · exact (hd1.differentiableAt.const_mul _).sub (hd2.differentiableAt.const_mul _)
  · exact (((differentiableAt_id.sub (differentiableAt_const _)).mul
      hd2.differentiableAt).const_add _).const_mul _

private lemma sechRegPart_eq_sub {γ : ℝ} {w : ℂ} (hne : w ≠ sechPole) (hden : sechDenom w ≠ 0) :
    sechRegPart γ w =
      sechNumer γ w / sechDenom w -
        (sechNumer γ sechPole / (2 * Complex.I)) * (w - sechPole)⁻¹ := by
  have h2i : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
  have hw0 : w - sechPole ≠ 0 := sub_ne_zero.mpr hne
  have hd1 : dslope (sechNumer γ) sechPole w =
      (sechNumer γ w - sechNumer γ sechPole) / (w - sechPole) := by
    rw [dslope_of_ne _ hne, slope_def_field]
  have hd2 : dslope (dslope sechDenom sechPole) sechPole w =
      (sechDenom w / (w - sechPole) - 2 * Complex.I) / (w - sechPole) := by
    rw [dslope_of_ne _ hne, slope_def_field, dslope_of_ne _ hne, slope_def_field,
      dslope_same, deriv_sechDenom_sechPole, sechDenom_sechPole, sub_zero]
  unfold sechRegPart
  rw [hd1, hd2]
  field_simp [h2i, hw0, hden]
  ring

private lemma rect_boundary_inv_sub_tendsto :
    Tendsto (fun R : ℝ ↦
      (∫ x : ℝ in (-R)..R, ((x : ℂ) - sechPole)⁻¹) -
      (∫ x : ℝ in (-R)..R, ((x : ℂ) + (Real.pi : ℂ) * Complex.I - sechPole)⁻¹) +
      Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi, ((R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹) -
      Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi, ((-R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹))
      atTop (𝓝 (2 * Real.pi * Complex.I)) := by
  have hpi2_pos : 0 < Real.pi / 2 := by positivity
  have hhoriz : Tendsto (fun R : ℝ ↦
      (∫ x : ℝ in (-R)..R, ((x : ℂ) - sechPole)⁻¹) -
      (∫ x : ℝ in (-R)..R, ((x : ℂ) + (Real.pi : ℂ) * Complex.I - sechPole)⁻¹))
      atTop (𝓝 (2 * Real.pi * Complex.I)) := by
    have heq : ∀ R : ℝ,
        (∫ x : ℝ in (-R)..R, ((x : ℂ) - sechPole)⁻¹) -
        (∫ x : ℝ in (-R)..R, ((x : ℂ) + (Real.pi : ℂ) * Complex.I - sechPole)⁻¹) =
        (2 * Complex.I) *
          ((Real.arctan (R / (Real.pi / 2)) - Real.arctan (-R / (Real.pi / 2)) : ℝ) : ℂ) := by
      intro R
      have hint1 : IntervalIntegrable (fun x : ℝ ↦ ((x : ℂ) - sechPole)⁻¹) volume (-R) R := by
        refine Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop) fun x h0 ↦ ?_) _ _
        have him := congrArg Complex.im h0
        simp [sechPole] at him
      have hint2 : IntervalIntegrable
          (fun x : ℝ ↦ ((x : ℂ) + (Real.pi : ℂ) * Complex.I - sechPole)⁻¹) volume (-R) R := by
        refine Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop) fun x h0 ↦ ?_) _ _
        have him := congrArg Complex.im h0
        simp [sechPole] at him
        linarith
      rw [← intervalIntegral.integral_sub hint1 hint2]
      have hpt : ∀ x : ℝ,
          ((x : ℂ) - sechPole)⁻¹ - ((x : ℂ) + (Real.pi : ℂ) * Complex.I - sechPole)⁻¹ =
          (2 * Complex.I) * (((Real.pi / 2) / (x ^ 2 + (Real.pi / 2) ^ 2) : ℝ) : ℂ) := by
        intro x
        unfold sechPole
        push_cast
        have h2a : (x : ℂ) * 2 - (Real.pi : ℂ) * Complex.I ≠ 0 := by
          intro h; have := congrArg Complex.im h; simp at this
        have h2b : (x : ℂ) * 2 + (Real.pi : ℂ) * Complex.I ≠ 0 := by
          intro h; have := congrArg Complex.im h; simp at this
        have h1 : ((x : ℂ) - (Real.pi : ℂ) / 2 * Complex.I)⁻¹ =
            2 / ((x : ℂ) * 2 - (Real.pi : ℂ) * Complex.I) := by
          rw [inv_eq_one_div,
            div_eq_div_iff (by intro h; have := congrArg Complex.im h; simp at this) h2a]
          ring
        have h2 : ((x : ℂ) + (Real.pi : ℂ) * Complex.I - (Real.pi : ℂ) / 2 * Complex.I)⁻¹ =
            2 / ((x : ℂ) * 2 + (Real.pi : ℂ) * Complex.I) := by
          rw [inv_eq_one_div, div_eq_div_iff
            (by intro h; have := congrArg Complex.im h; simp at this; linarith [Real.pi_pos]) h2b]
          ring
        have h2c : (x : ℂ) ^ 2 * 4 + (Real.pi : ℂ) ^ 2 ≠ 0 := by
          intro h; norm_cast at h; exact absurd h (by positivity)
        have hd3 : (x : ℂ) ^ 2 + ((Real.pi : ℂ) / 2) ^ 2 ≠ 0 := by
          intro h; norm_cast at h; exact absurd h (by positivity)
        have hprod : ((x : ℂ) * 2 - (Real.pi : ℂ) * Complex.I) *
            ((x : ℂ) * 2 + (Real.pi : ℂ) * Complex.I) =
            (x : ℂ) ^ 2 * 4 + (Real.pi : ℂ) ^ 2 := by
          ring_nf; rw [Complex.I_sq]; ring
        rw [h1, h2, div_sub_div _ _ h2a h2b, hprod, mul_div_assoc', div_eq_div_iff h2c hd3]
        ring
      simp_rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      congr 2
      have hderiv : ∀ x ∈ uIcc (-R) R,
          HasDerivAt (fun t : ℝ ↦ Real.arctan (t / (Real.pi / 2)))
            ((Real.pi / 2) / (x ^ 2 + (Real.pi / 2) ^ 2)) x := by
        intro x _
        have hcomp := (Real.hasDerivAt_arctan (x / (Real.pi / 2))).comp x
          ((hasDerivAt_id x).div_const (Real.pi / 2))
        refine hcomp.congr_deriv ?_
        field_simp [hpi2_pos.ne']
        ring
      have hint_real : IntervalIntegrable
          (fun x : ℝ ↦ (Real.pi / 2) / (x ^ 2 + (Real.pi / 2) ^ 2)) volume (-R) R :=
        (Continuous.div₀ continuous_const (by fun_prop) (fun x ↦ by positivity)).intervalIntegrable
          _ _
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_real
    simp_rw [heq]
    have hlim_top : Tendsto (fun R : ℝ ↦ Real.arctan (R / (Real.pi / 2)))
        atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (tendsto_id.atTop_div_const hpi2_pos)
    have hlim_bot : Tendsto (fun R : ℝ ↦ Real.arctan (-R / (Real.pi / 2)))
        atTop (𝓝 (-(Real.pi / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
        ((Filter.tendsto_neg_atTop_atBot.comp tendsto_id).atBot_div_const hpi2_pos)
    have hdiff : Tendsto (fun R : ℝ ↦
        (2 * Complex.I) *
          ((Real.arctan (R / (Real.pi / 2)) - Real.arctan (-R / (Real.pi / 2)) : ℝ) : ℂ))
        atTop (𝓝 ((2 * Complex.I) * (((Real.pi / 2) - (-(Real.pi / 2)) : ℝ) : ℂ))) :=
      tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hlim_top.sub hlim_bot))
    have hval : (2 * Complex.I) * (((Real.pi / 2) - (-(Real.pi / 2)) : ℝ) : ℂ) =
        2 * Real.pi * Complex.I := by
      push_cast; ring
    rwa [hval] at hdiff
  have hvert_plus : Tendsto (fun R : ℝ ↦
      Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi, ((R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_const_nhds (x := Real.pi)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ)))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbound : ∀ y ∈ Ioc (0 : ℝ) Real.pi,
        ‖((R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹‖ ≤ R⁻¹ := by
      intro y _
      rw [norm_inv]
      refine inv_anti₀ hR ?_
      have hre : ((R : ℂ) + (y : ℂ) * Complex.I - sechPole).re = R := by simp [sechPole]
      calc R = |((R : ℂ) + (y : ℂ) * Complex.I - sechPole).re| := by
            rw [hre, abs_of_pos hR]
        _ ≤ ‖(R : ℂ) + (y : ℂ) * Complex.I - sechPole‖ := Complex.abs_re_le_norm _
    have hle : ‖∫ y : ℝ in (0 : ℝ)..Real.pi, ((R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹‖ ≤
        R⁻¹ * |Real.pi - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
        rw [uIoc_of_le Real.pi_pos.le] at hy
        exact hbound y hy
    simpa [Real.norm_of_nonneg Real.pi_pos.le, mul_comm] using hle
  have hvert_minus : Tendsto (fun R : ℝ ↦
      Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi, ((-R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_
      (by simpa using (tendsto_const_nhds (x := Real.pi)).mul (tendsto_inv_atTop_zero (𝕜 := ℝ)))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbound : ∀ y ∈ Ioc (0 : ℝ) Real.pi,
        ‖((-R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹‖ ≤ R⁻¹ := by
      intro y _
      rw [norm_inv]
      refine inv_anti₀ hR ?_
      have hre : ((-R : ℂ) + (y : ℂ) * Complex.I - sechPole).re = -R := by simp [sechPole]
      calc R = |((-R : ℂ) + (y : ℂ) * Complex.I - sechPole).re| := by
            rw [hre, abs_neg, abs_of_pos hR]
        _ ≤ ‖(-R : ℂ) + (y : ℂ) * Complex.I - sechPole‖ := Complex.abs_re_le_norm _
    have hle : ‖∫ y : ℝ in (0 : ℝ)..Real.pi, ((-R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹‖ ≤
        R⁻¹ * |Real.pi - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ by
        rw [uIoc_of_le Real.pi_pos.le] at hy
        exact hbound y hy
    simpa [Real.norm_of_nonneg Real.pi_pos.le, mul_comm] using hle
  simpa using (hhoriz.add hvert_plus).sub hvert_minus

private lemma sechPlusIntegral_eq (γ : ℝ) :
    sechPlusIntegral γ =
      (Real.pi / Real.sqrt 2) *
        (((Real.cosh (Real.pi * γ / 2) : ℂ) + Complex.I * (Real.sinh (Real.pi * γ / 2) : ℂ)) /
          (Real.cosh (Real.pi * γ) : ℂ)) := by
  let c₀ : ℂ := sechNumer γ sechPole / (2 * Complex.I)
  have hrect : ∀ R : ℝ, 0 < R →
      (1 + Complex.I * Complex.exp (-Real.pi * γ)) *
        (∫ x : ℝ in (-R)..R, sechNumer γ x / sechDenom x) +
      Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi,
        sechNumer γ ((R : ℂ) + y * Complex.I) / sechDenom ((R : ℂ) + y * Complex.I)) -
      Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi,
        sechNumer γ ((-R : ℂ) + y * Complex.I) / sechDenom ((-R : ℂ) + y * Complex.I)) =
      c₀ * ((∫ x : ℝ in (-R)..R, ((x : ℂ) - sechPole)⁻¹) -
        (∫ x : ℝ in (-R)..R, ((x : ℂ) + (Real.pi : ℂ) * Complex.I - sechPole)⁻¹) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi, ((R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹) -
        Complex.I *
          (∫ y : ℝ in (0 : ℝ)..Real.pi, ((-R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹)) := by
    intro R hR
    let z₁ : ℂ := (-R : ℂ)
    let z₂ : ℂ := (R : ℂ) + (Real.pi : ℂ) * Complex.I
    have hdiff : DifferentiableOn ℂ (sechRegPart γ) ([[z₁.re, z₂.re]] ×ℂ [[z₁.im, z₂.im]]) := by
      intro w hw
      have hw_im : w.im ∈ [[z₁.im, z₂.im]] := hw.2
      have hz1_im : z₁.im = 0 := by simp [z₁]
      have hz2_im : z₂.im = Real.pi := by simp [z₂]
      rw [hz1_im, hz2_im, uIcc_of_le Real.pi_pos.le] at hw_im
      exact (differentiableAt_sechRegPart γ hw_im.1 hw_im.2).differentiableWithinAt
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (sechRegPart γ) z₁ z₂ hdiff
    have hz1_re : z₁.re = -R := by simp [z₁]
    have hz2_re : z₂.re = R := by simp [z₂]
    have hz1_im : z₁.im = 0 := by simp [z₁]
    have hz2_im : z₂.im = Real.pi := by simp [z₂]
    rw [hz1_re, hz2_re, hz1_im, hz2_im] at hcauchy
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hcauchy
    have hbot_eq : (∫ x : ℝ in (-R)..R, sechRegPart γ x) =
        (∫ x : ℝ in (-R)..R, sechNumer γ x / sechDenom x) -
        c₀ * (∫ x : ℝ in (-R)..R, ((x : ℂ) - sechPole)⁻¹) := by
      have hcongr : ∀ x : ℝ, sechRegPart γ x =
          sechNumer γ x / sechDenom x - c₀ * ((x : ℂ) - sechPole)⁻¹ := by
        intro x
        have hne : (x : ℂ) ≠ sechPole := by
          intro h0; have him := congrArg Complex.im h0; simp [sechPole] at him
          linarith [Real.pi_pos]
        exact sechRegPart_eq_sub hne
          (sechDenom_ne_zero_on_strip (by simp) (by simp [Real.pi_pos.le]) hne)
      simp_rw [hcongr]
      have hi1 : IntervalIntegrable (fun x : ℝ ↦ sechNumer γ x / sechDenom x) volume (-R) R :=
        (integrable_sechPlusIntegrand γ).intervalIntegrable
      have hi2 : IntervalIntegrable (fun x : ℝ ↦ c₀ * ((x : ℂ) - sechPole)⁻¹) volume (-R) R := by
        refine (Continuous.intervalIntegrable
          (Continuous.inv₀ (by fun_prop) fun x h0 ↦ ?_) _ _).const_mul _
        have him := congrArg Complex.im h0; simp [sechPole] at him
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    have htop_eq : (∫ x : ℝ in (-R)..R, sechRegPart γ ((x : ℂ) + (Real.pi : ℂ) * Complex.I)) =
        (-Complex.I * Complex.exp (-Real.pi * γ)) *
          (∫ x : ℝ in (-R)..R, sechNumer γ x / sechDenom x) -
        c₀ * (∫ x : ℝ in (-R)..R, ((x : ℂ) + (Real.pi : ℂ) * Complex.I - sechPole)⁻¹) := by
      have hcongr : ∀ x : ℝ,
          sechRegPart γ ((x : ℂ) + (Real.pi : ℂ) * Complex.I) =
          (-Complex.I * Complex.exp (-Real.pi * γ)) * (sechNumer γ x / sechDenom x) -
            c₀ * ((x : ℂ) + (Real.pi : ℂ) * Complex.I - sechPole)⁻¹ := by
        intro x
        have hne : (x : ℂ) + (Real.pi : ℂ) * Complex.I ≠ sechPole := by
          intro h0; have him := congrArg Complex.im h0; simp [sechPole] at him
          linarith [Real.pi_pos]
        have hden : sechDenom ((x : ℂ) + (Real.pi : ℂ) * Complex.I) ≠ 0 :=
          sechDenom_ne_zero_on_strip (by simp [Real.pi_pos.le]) (by simp) hne
        rw [sechRegPart_eq_sub hne hden]
        congr 1
        unfold sechNumer sechDenom
        have hnum_shift : Complex.exp (Complex.I * γ * ((x : ℂ) + (Real.pi : ℂ) * Complex.I) +
            ((x : ℂ) + (Real.pi : ℂ) * Complex.I) / 2) =
            Complex.I * Complex.exp (-Real.pi * γ) *
              Complex.exp (Complex.I * γ * x + (x : ℂ) / 2) := by
          have hexp_pi2 : Complex.exp ((Real.pi : ℂ) / 2 * Complex.I) = Complex.I :=
            Complex.exp_pi_div_two_mul_I
          conv_rhs => arg 1; arg 1; rw [← hexp_pi2]
          rw [← Complex.exp_add, ← Complex.exp_add]
          congr 1
          ring_nf
          rw [Complex.I_sq]
          ring
        have hden_shift : Complex.exp ((x : ℂ) + (Real.pi : ℂ) * Complex.I) +
            Complex.exp (-((x : ℂ) + (Real.pi : ℂ) * Complex.I)) =
            -(Complex.exp x + Complex.exp (-x)) := by
          have hpiI : Complex.exp (-((Real.pi : ℂ) * Complex.I)) = -1 := by
            rw [Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
          rw [Complex.exp_add, neg_add, Complex.exp_add, Complex.exp_pi_mul_I, hpiI]
          ring
        rw [hnum_shift, hden_shift]
        have hden0 : Complex.exp x + Complex.exp (-x) ≠ 0 := by
          rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
            ← Complex.ofReal_add]
          exact Complex.ofReal_ne_zero.mpr (by positivity)
        field_simp [hden0]
      simp_rw [hcongr]
      have hi1 : IntervalIntegrable
          (fun x : ℝ ↦ (-Complex.I * Complex.exp (-Real.pi * γ)) * (sechNumer γ x / sechDenom x))
          volume (-R) R :=
        (integrable_sechPlusIntegrand γ).intervalIntegrable.const_mul _
      have hi2 : IntervalIntegrable
          (fun x : ℝ ↦ c₀ * ((x : ℂ) + (Real.pi : ℂ) * Complex.I - sechPole)⁻¹) volume (-R) R := by
        refine (Continuous.intervalIntegrable
          (Continuous.inv₀ (by fun_prop) fun x h0 ↦ ?_) _ _).const_mul _
        have him := congrArg Complex.im h0; simp [sechPole] at him; linarith [Real.pi_pos]
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hright_eq : (∫ y : ℝ in (0 : ℝ)..Real.pi, sechRegPart γ ((R : ℂ) + y * Complex.I)) =
        (∫ y : ℝ in (0 : ℝ)..Real.pi,
          sechNumer γ ((R : ℂ) + y * Complex.I) / sechDenom ((R : ℂ) + y * Complex.I)) -
        c₀ * (∫ y : ℝ in (0 : ℝ)..Real.pi, ((R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹) := by
      have hcongr : ∀ y : ℝ,
          sechRegPart γ ((R : ℂ) + y * Complex.I) =
          sechNumer γ ((R : ℂ) + y * Complex.I) / sechDenom ((R : ℂ) + y * Complex.I) -
            c₀ * ((R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹ := by
        intro y
        have hne : (R : ℂ) + (y : ℂ) * Complex.I ≠ sechPole := by
          intro h0; have hre := congrArg Complex.re h0; simp [sechPole] at hre; linarith
        have hden : sechDenom ((R : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
          intro h0
          have hmul : Complex.exp ((R : ℂ) + y * Complex.I) *
              sechDenom ((R : ℂ) + y * Complex.I) = 0 := by
            rw [h0, mul_zero]
          have hexp_one : Complex.exp ((R : ℂ) + y * Complex.I) *
              Complex.exp (-((R : ℂ) + y * Complex.I)) = 1 := by
            rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
          have hnorm : ‖Complex.exp ((R : ℂ) + y * Complex.I) *
              Complex.exp ((R : ℂ) + y * Complex.I)‖ = Real.exp (2 * R) := by
            rw [norm_mul, Complex.norm_exp, ← Real.exp_add]
            simp [two_mul]
          have heq1 : Complex.exp ((R : ℂ) + y * Complex.I) *
              Complex.exp ((R : ℂ) + y * Complex.I) = -1 := by
            unfold sechDenom at hmul
            linear_combination hmul - hexp_one
          rw [heq1, norm_neg, norm_one] at hnorm
          have hgt : 1 < Real.exp (2 * R) := Real.one_lt_exp_iff.mpr (by linarith)
          linarith
        exact sechRegPart_eq_sub hne hden
      simp_rw [hcongr]
      have hcont_den : ∀ y : ℝ, sechDenom ((R : ℂ) + y * Complex.I) ≠ 0 := by
        intro y h0
        have hmul : Complex.exp ((R : ℂ) + y * Complex.I) *
            sechDenom ((R : ℂ) + y * Complex.I) = 0 := by
          rw [h0, mul_zero]
        have hexp_one : Complex.exp ((R : ℂ) + y * Complex.I) *
            Complex.exp (-((R : ℂ) + y * Complex.I)) = 1 := by
          rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
        have hnorm : ‖Complex.exp ((R : ℂ) + y * Complex.I) *
            Complex.exp ((R : ℂ) + y * Complex.I)‖ = Real.exp (2 * R) := by
          rw [norm_mul, Complex.norm_exp, ← Real.exp_add]
          simp [two_mul]
        have heq1 : Complex.exp ((R : ℂ) + y * Complex.I) *
            Complex.exp ((R : ℂ) + y * Complex.I) = -1 := by
          unfold sechDenom at hmul
          linear_combination hmul - hexp_one
        rw [heq1, norm_neg, norm_one] at hnorm
        have hgt : 1 < Real.exp (2 * R) := Real.one_lt_exp_iff.mpr (by linarith)
        linarith
      have hi1 : IntervalIntegrable
          (fun y : ℝ ↦ sechNumer γ ((R : ℂ) + y * Complex.I) / sechDenom ((R : ℂ) + y * Complex.I))
          volume 0 Real.pi :=
        (Continuous.div₀ (by unfold sechNumer; fun_prop) (by unfold sechDenom; fun_prop)
          hcont_den).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun y : ℝ ↦ c₀ * ((R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹) volume 0 Real.pi := by
        refine (Continuous.intervalIntegrable
          (Continuous.inv₀ (by fun_prop) fun y h0 ↦ ?_) _ _).const_mul _
        have hre := congrArg Complex.re h0; simp [sechPole] at hre; linarith
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    have hleft_eq : (∫ y : ℝ in (0 : ℝ)..Real.pi, sechRegPart γ ((-R : ℂ) + y * Complex.I)) =
        (∫ y : ℝ in (0 : ℝ)..Real.pi,
          sechNumer γ ((-R : ℂ) + y * Complex.I) / sechDenom ((-R : ℂ) + y * Complex.I)) -
        c₀ * (∫ y : ℝ in (0 : ℝ)..Real.pi, ((-R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹) := by
      have hcont_den : ∀ y : ℝ, sechDenom ((-R : ℂ) + y * Complex.I) ≠ 0 := by
        intro y h0
        have hmul : Complex.exp (-((-R : ℂ) + y * Complex.I)) *
            sechDenom ((-R : ℂ) + y * Complex.I) = 0 := by
          rw [h0, mul_zero]
        have hexp_one : Complex.exp (-((-R : ℂ) + y * Complex.I)) *
            Complex.exp ((-R : ℂ) + y * Complex.I) = 1 := by
          rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
        have hnorm : ‖Complex.exp (-((-R : ℂ) + y * Complex.I)) *
            Complex.exp (-((-R : ℂ) + y * Complex.I))‖ = Real.exp (2 * R) := by
          rw [norm_mul, Complex.norm_exp, ← Real.exp_add]
          simp [two_mul]
        have heq1 : Complex.exp (-((-R : ℂ) + y * Complex.I)) *
            Complex.exp (-((-R : ℂ) + y * Complex.I)) = -1 := by
          unfold sechDenom at hmul
          linear_combination hmul - hexp_one
        rw [heq1, norm_neg, norm_one] at hnorm
        have hgt : 1 < Real.exp (2 * R) := Real.one_lt_exp_iff.mpr (by linarith)
        linarith
      have hcongr : ∀ y : ℝ,
          sechRegPart γ ((-R : ℂ) + y * Complex.I) =
          sechNumer γ ((-R : ℂ) + y * Complex.I) / sechDenom ((-R : ℂ) + y * Complex.I) -
            c₀ * ((-R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹ := by
        intro y
        have hne : (-R : ℂ) + (y : ℂ) * Complex.I ≠ sechPole := by
          intro h0; have hre := congrArg Complex.re h0; simp [sechPole] at hre; linarith
        exact sechRegPart_eq_sub hne (hcont_den y)
      simp_rw [hcongr]
      have hi1 : IntervalIntegrable
          (fun y : ℝ ↦
            sechNumer γ ((-R : ℂ) + y * Complex.I) / sechDenom ((-R : ℂ) + y * Complex.I))
          volume 0 Real.pi :=
        (Continuous.div₀ (by unfold sechNumer; fun_prop) (by unfold sechDenom; fun_prop)
          hcont_den).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun y : ℝ ↦ c₀ * ((-R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹) volume 0 Real.pi := by
        refine (Continuous.intervalIntegrable
          (Continuous.inv₀ (by fun_prop) fun y h0 ↦ ?_) _ _).const_mul _
        have hre := congrArg Complex.re h0; simp [sechPole] at hre; linarith
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul]
    simp only [Complex.ofReal_neg] at hcauchy
    rw [hbot_eq, htop_eq, hright_eq, hleft_eq] at hcauchy
    linear_combination hcauchy
  have hlim_int : Tendsto (fun R : ℝ ↦ ∫ x : ℝ in (-R)..R, sechNumer γ x / sechDenom x)
      atTop (𝓝 (sechPlusIntegral γ)) :=
    intervalIntegral_tendsto_integral (integrable_sechPlusIntegrand γ)
      tendsto_neg_atTop_atBot tendsto_id
  have hvert_bound : ∀ (s : ℝ) (_ : s ^ 2 = 1) {R : ℝ}, 1 ≤ R → ∀ y ∈ uIoc (0 : ℝ) Real.pi,
      ‖sechNumer γ ((s * R : ℝ) + y * Complex.I) / sechDenom ((s * R : ℝ) + y * Complex.I)‖ ≤
        Real.exp (Real.pi * |γ|) * (Real.exp R - 1)⁻¹ * Real.exp (R / 2) := by
    intro s hs2 R hR y _
    have hs_abs : |s| = 1 := by
      rcases sq_eq_one_iff.mp hs2 with rfl | rfl <;> simp
    have hnum_re : (Complex.I * γ * ((s * R : ℝ) + (y : ℂ) * Complex.I) +
        ((s * R : ℝ) + (y : ℂ) * Complex.I) / 2).re = -γ * y + s * R / 2 := by
      simp [Complex.mul_re]
    have hnum_norm : ‖sechNumer γ ((s * R : ℝ) + y * Complex.I)‖ ≤
        Real.exp (Real.pi * |γ|) * Real.exp (R / 2) := by
      rw [sechNumer, Complex.norm_exp, hnum_re, Real.exp_add]
      refine mul_le_mul ?_ ?_ (Real.exp_pos _).le (Real.exp_pos _).le
      · refine Real.exp_le_exp.mpr ?_
        have h1 : -γ * y ≤ |γ * y| := by simpa [neg_mul] using neg_le_abs (γ * y)
        rw [abs_mul] at h1
        have hy_abs : |y| ≤ Real.pi := by
          rw [uIoc_of_le Real.pi_pos.le] at *
          rw [abs_of_pos ‹y ∈ Ioc 0 Real.pi›.1]
          exact ‹y ∈ Ioc 0 Real.pi›.2
        nlinarith [abs_nonneg γ]
      · refine Real.exp_le_exp.mpr ?_
        have hsr : s * R ≤ |s * R| := le_abs_self _
        rw [abs_mul, hs_abs, one_mul, abs_of_pos (by linarith)] at hsr
        linarith
    have hden_norm : Real.exp R - 1 ≤ ‖sechDenom ((s * R : ℝ) + y * Complex.I)‖ := by
      have hexp1 : ‖Complex.exp ((s * R : ℝ) + y * Complex.I)‖ = Real.exp (s * R) := by
        rw [Complex.norm_exp]; simp
      have hexp2 : ‖Complex.exp (-((s * R : ℝ) + y * Complex.I))‖ = Real.exp (-(s * R)) := by
        rw [Complex.norm_exp]; simp
      have hsub := norm_sub_norm_le (Complex.exp ((s * R : ℝ) + y * Complex.I))
        (-Complex.exp (-((s * R : ℝ) + y * Complex.I)))
      rw [sub_neg_eq_add, norm_neg, hexp1, hexp2] at hsub
      rcases sq_eq_one_iff.mp hs2 with rfl | rfl
      · unfold sechDenom
        simp only [one_mul] at hsub ⊢
        have hlt1 : Real.exp (-R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        linarith
      · set z : ℂ := (-R : ℂ) + y * Complex.I
        have hre1 : (-z).re = R := by simp [z]
        have hre2 : z.re = -R := by simp [z]
        have hsub' := norm_sub_norm_le (Complex.exp (-z)) (-Complex.exp z)
        rw [sub_neg_eq_add, add_comm, norm_neg, Complex.norm_exp, Complex.norm_exp,
          hre1, hre2] at hsub'
        have hlt1 : Real.exp (-R) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        unfold sechDenom
        simp only [neg_one_mul, Complex.ofReal_neg]
        exact le_trans (by linarith) hsub'
    have hpos_den : 0 < Real.exp R - 1 := by
      have : 1 < Real.exp R := Real.one_lt_exp_iff.mpr (by linarith)
      linarith
    rw [norm_div]
    calc ‖sechNumer γ ((s * R : ℝ) + y * Complex.I)‖ /
          ‖sechDenom ((s * R : ℝ) + y * Complex.I)‖
        ≤ (Real.exp (Real.pi * |γ|) * Real.exp (R / 2)) / (Real.exp R - 1) :=
          div_le_div₀ (by positivity) hnum_norm hpos_den hden_norm
      _ = Real.exp (Real.pi * |γ|) * (Real.exp R - 1)⁻¹ * Real.exp (R / 2) := by
          ring
  have hvert_tendsto_zero : ∀ s : ℝ, s ^ 2 = 1 →
      Tendsto (fun R : ℝ ↦ Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi,
        sechNumer γ ((s * R : ℝ) + y * Complex.I) / sechDenom ((s * R : ℝ) + y * Complex.I)))
        atTop (𝓝 0) := by
    intro s hs2
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim_rhs : Tendsto (fun R : ℝ ↦
        Real.pi * (Real.exp (Real.pi * |γ|) * (Real.exp R - 1)⁻¹ * Real.exp (R / 2)))
        atTop (𝓝 0) := by
      have hrew : ∀ᶠ R : ℝ in atTop,
          Real.pi * (Real.exp (Real.pi * |γ|) * (Real.exp R - 1)⁻¹ * Real.exp (R / 2)) =
          (Real.pi * Real.exp (Real.pi * |γ|)) *
            ((1 - Real.exp (-R))⁻¹ * Real.exp (-R / 2)) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
        have hexp_zero : Real.exp R * Real.exp (-R) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        have hfac : Real.exp R - 1 = Real.exp R * (1 - Real.exp (-R)) := by
          calc Real.exp R - 1 = Real.exp R - Real.exp R * Real.exp (-R) := by rw [hexp_zero]
            _ = Real.exp R * (1 - Real.exp (-R)) := by ring
        have hinv_eq : (Real.exp R - 1)⁻¹ = Real.exp (-R) * (1 - Real.exp (-R))⁻¹ := by
          rw [hfac, mul_inv, Real.exp_neg]
        have hexp_comb : Real.exp (-R) * Real.exp (R / 2) = Real.exp (-R / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [hinv_eq]
        calc Real.pi * (Real.exp (Real.pi * |γ|) *
              (Real.exp (-R) * (1 - Real.exp (-R))⁻¹) * Real.exp (R / 2))
            = (Real.pi * Real.exp (Real.pi * |γ|)) *
                ((1 - Real.exp (-R))⁻¹ * (Real.exp (-R) * Real.exp (R / 2))) := by ring
          _ = (Real.pi * Real.exp (Real.pi * |γ|)) *
                ((1 - Real.exp (-R))⁻¹ * Real.exp (-R / 2)) := by rw [hexp_comb]
      rw [tendsto_congr' hrew]
      have h1 : Tendsto (fun R : ℝ ↦ (1 - Real.exp (-R))⁻¹) atTop (𝓝 ((1 - 0)⁻¹)) :=
        (tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp
          (Filter.tendsto_neg_atTop_atBot.comp tendsto_id))).inv₀ (by norm_num)
      have h2 : Tendsto (fun R : ℝ ↦ Real.exp (-R / 2)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((Filter.tendsto_neg_atTop_atBot.comp tendsto_id).atBot_div_const zero_lt_two)
      simpa using tendsto_const_nhds.mul (h1.mul h2)
    refine squeeze_zero_norm' ?_ hlim_rhs
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    rw [norm_mul, Complex.norm_I, one_mul]
    simpa [Real.norm_of_nonneg Real.pi_pos.le, mul_comm _ Real.pi] using
      intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := Real.pi)
        (C := Real.exp (Real.pi * |γ|) * (Real.exp R - 1)⁻¹ * Real.exp (R / 2))
        (hvert_bound s hs2 hR)
  have hlim_lhs : Tendsto (fun R : ℝ ↦
      (1 + Complex.I * Complex.exp (-Real.pi * γ)) *
        (∫ x : ℝ in (-R)..R, sechNumer γ x / sechDenom x) +
      Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi,
        sechNumer γ ((R : ℂ) + y * Complex.I) / sechDenom ((R : ℂ) + y * Complex.I)) -
      Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi,
        sechNumer γ ((-R : ℂ) + y * Complex.I) / sechDenom ((-R : ℂ) + y * Complex.I)))
      atTop (𝓝 ((1 + Complex.I * Complex.exp (-Real.pi * γ)) * sechPlusIntegral γ)) := by
    have hp := hvert_tendsto_zero 1 (by norm_num)
    have hm := hvert_tendsto_zero (-1) (by norm_num)
    simp only [one_mul, neg_one_mul, Complex.ofReal_neg] at hp hm
    simpa using ((tendsto_const_nhds.mul hlim_int).add hp).sub hm
  have hlim_rhs : Tendsto (fun R : ℝ ↦
      c₀ * ((∫ x : ℝ in (-R)..R, ((x : ℂ) - sechPole)⁻¹) -
        (∫ x : ℝ in (-R)..R, ((x : ℂ) + (Real.pi : ℂ) * Complex.I - sechPole)⁻¹) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi, ((R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹) -
        Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi, ((-R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹)))
      atTop (𝓝 (c₀ * (2 * Real.pi * Complex.I))) :=
    tendsto_const_nhds.mul rect_boundary_inv_sub_tendsto
  have hev : (fun R : ℝ ↦
      (1 + Complex.I * Complex.exp (-Real.pi * γ)) *
        (∫ x : ℝ in (-R)..R, sechNumer γ x / sechDenom x) +
      Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi,
        sechNumer γ ((R : ℂ) + y * Complex.I) / sechDenom ((R : ℂ) + y * Complex.I)) -
      Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi,
        sechNumer γ ((-R : ℂ) + y * Complex.I) / sechDenom ((-R : ℂ) + y * Complex.I))) =ᶠ[atTop]
      (fun R : ℝ ↦
      c₀ * ((∫ x : ℝ in (-R)..R, ((x : ℂ) - sechPole)⁻¹) -
        (∫ x : ℝ in (-R)..R, ((x : ℂ) + (Real.pi : ℂ) * Complex.I - sechPole)⁻¹) +
        Complex.I * (∫ y : ℝ in (0 : ℝ)..Real.pi, ((R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹) -
        Complex.I *
          (∫ y : ℝ in (0 : ℝ)..Real.pi,
            ((-R : ℂ) + (y : ℂ) * Complex.I - sechPole)⁻¹))) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    exact hrect R hR
  have heq_lim := tendsto_nhds_unique (hlim_lhs.congr' hev) hlim_rhs
  have hc₀_val : c₀ * (2 * Real.pi * Complex.I) =
      Real.pi * Complex.exp (-Real.pi * γ / 2 + (Real.pi / 4 : ℝ) * Complex.I) := by
    dsimp [c₀, sechNumer, sechPole]
    have h2i : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    field_simp [h2i]
    congr 2
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hc₀_val] at heq_lim
  have hcosh_pos : (Real.cosh (Real.pi * γ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hfac_ne : (1 + Complex.I * Complex.exp (-Real.pi * γ)) ≠ 0 := by
    intro h0
    have heq1 : Complex.I * Complex.exp (-Real.pi * γ) = -1 := by linear_combination h0
    have hcexp : Complex.exp (-Real.pi * γ) = ((Real.exp (-Real.pi * γ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast
      rfl
    rw [hcexp] at heq1
    have hre := congrArg Complex.re heq1
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub,
      Complex.ofReal_im, neg_zero, Complex.neg_re, Complex.one_re] at hre
    norm_num at hre
  have h_alg :
      (1 + Complex.I * Complex.exp (-Real.pi * γ)) *
        ((Real.pi / Real.sqrt 2) *
          (((Real.cosh (Real.pi * γ / 2) : ℂ) + Complex.I * (Real.sinh (Real.pi * γ / 2) : ℂ)) /
            (Real.cosh (Real.pi * γ) : ℂ))) =
      Real.pi * Complex.exp (-Real.pi * γ / 2 + (Real.pi / 4 : ℝ) * Complex.I) := by
    have heuler : Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) =
        (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_four, Real.sin_pi_div_four]
      have hsq2' : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
        exact_mod_cast Real.sq_sqrt zero_le_two
      push_cast
      field_simp [hsqrt2]
      linear_combination (1 + Complex.I) * hsq2'
    have hcosh_half : (Real.cosh (Real.pi * γ / 2) : ℂ) =
        (Complex.exp ((Real.pi : ℂ) * γ / 2) + Complex.exp (-((Real.pi : ℂ) * γ / 2))) / 2 := by
      rw [Real.cosh_eq]; push_cast; ring
    have hsinh_half : (Real.sinh (Real.pi * γ / 2) : ℂ) =
        (Complex.exp ((Real.pi : ℂ) * γ / 2) - Complex.exp (-((Real.pi : ℂ) * γ / 2))) / 2 := by
      rw [Real.sinh_eq]; push_cast; ring
    have hcosh_full : (Real.cosh (Real.pi * γ) : ℂ) =
        (Complex.exp ((Real.pi : ℂ) * γ / 2) ^ 2 +
          Complex.exp (-((Real.pi : ℂ) * γ / 2)) ^ 2) / 2 := by
      rw [Real.cosh_eq]
      push_cast
      have h1 : Complex.exp ((Real.pi : ℂ) * γ) = Complex.exp ((Real.pi : ℂ) * γ / 2) ^ 2 := by
        rw [sq, ← Complex.exp_add]; congr 1; ring
      have h2 : Complex.exp (-((Real.pi : ℂ) * γ)) =
          Complex.exp (-((Real.pi : ℂ) * γ / 2)) ^ 2 := by
        rw [sq, ← Complex.exp_add]; congr 1; ring
      rw [h1, h2]
    have hexp_neg : Complex.exp (-Real.pi * γ) =
        Complex.exp (-((Real.pi : ℂ) * γ / 2)) ^ 2 := by
      rw [sq, ← Complex.exp_add]; congr 1; ring
    have hexp_one : Complex.exp ((Real.pi : ℂ) * γ / 2) *
        Complex.exp (-((Real.pi : ℂ) * γ / 2)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [Complex.exp_add, heuler, hcosh_half, hsinh_half, hcosh_full, hexp_neg]
    have hab2 : Complex.exp ((Real.pi : ℂ) * γ / 2) ^ 2 +
        Complex.exp (-((Real.pi : ℂ) * γ / 2)) ^ 2 ≠ 0 := by
      intro h0
      rw [h0, zero_div] at hcosh_full
      exact hcosh_pos hcosh_full
    field_simp [hcosh_pos, hsqrt2, hab2]
    set a := Complex.exp ((Real.pi : ℂ) * γ / 2)
    set b := Complex.exp (-((Real.pi : ℂ) * γ / 2))
    have ha_ne : a ≠ 0 := Complex.exp_ne_zero _
    have hb_eq : b = a⁻¹ := eq_inv_of_mul_eq_one_right hexp_one
    rw [hb_eq]
    field_simp [ha_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  exact mul_left_cancel₀ hfac_ne (heq_lim.trans h_alg.symm)

private lemma sechMinusIntegral_eq (γ : ℝ) :
    sechMinusIntegral γ = sechPlusIntegral (-γ) := by
  unfold sechMinusIntegral sechPlusIntegral
  rw [← MeasureTheory.integral_neg_eq_self]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  push_cast
  rw [neg_neg, add_comm (Complex.exp (-u))]
  congr 2
  ring

theorem mellin_det_and_num_eq {μ : ℝ} (hμ : μ ∈ Ioo (-1 : ℝ) 1) :
    let γ := Real.log ((1 + μ) / (1 - μ)) / (2 * Real.pi)
    let D₀ := mellinIntegral (-1) (-1) 0 γ * mellinIntegral 1 1 0 γ -
      mellinIntegral (-1) 1 0 γ * mellinIntegral 1 (-1) 0 γ
    let N₀ := mellinIntegral (-1) (-1) 0 γ * mellinIntegral 1 1 0 γ +
      mellinIntegral (-1) 1 0 γ * mellinIntegral 1 (-1) 0 γ
    D₀ ≠ 0 ∧ N₀ = (μ : ℂ) * D₀ := by
  intro γ D₀ N₀
  have h1p : 0 < 1 + μ := by linarith [hμ.1]
  have h1m : 0 < 1 - μ := by linarith [hμ.2]
  have hexp : Real.exp (2 * Real.pi * γ) = (1 + μ) / (1 - μ) := by
    have h2pi : 2 * Real.pi ≠ 0 := by positivity
    have harg : 2 * Real.pi * γ = Real.log ((1 + μ) / (1 - μ)) := by
      dsimp [γ]; field_simp [h2pi]
    rw [harg, Real.exp_log (div_pos h1p h1m)]
  have htanh : Real.tanh (Real.pi * γ) = μ := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
    have hpos : 0 < Real.exp (Real.pi * γ) := Real.exp_pos _
    have hsq : Real.exp (Real.pi * γ) ^ 2 = (1 + μ) / (1 - μ) := by
      rw [sq, ← Real.exp_add, show Real.pi * γ + Real.pi * γ = 2 * Real.pi * γ by ring, hexp]
    have hsq' : (1 - μ) * Real.exp (Real.pi * γ) ^ 2 = 1 + μ := by
      rw [hsq]; field_simp [h1m.ne']
    have hneg : Real.exp (-(Real.pi * γ)) = (Real.exp (Real.pi * γ))⁻¹ := Real.exp_neg _
    rw [hneg]
    have hden : Real.exp (Real.pi * γ) + (Real.exp (Real.pi * γ))⁻¹ ≠ 0 := by positivity
    field_simp [hpos.ne', hden]
    linear_combination hsq'
  have hsp := sechPlusIntegral_eq γ
  have hsm := sechMinusIntegral_eq γ
  rw [sechPlusIntegral_eq (-γ)] at hsm
  have hcosh_even : Real.cosh (Real.pi * -γ / 2) = Real.cosh (Real.pi * γ / 2) := by
    rw [show Real.pi * -γ / 2 = -(Real.pi * γ / 2) by ring, Real.cosh_neg]
  have hsinh_odd : Real.sinh (Real.pi * -γ / 2) = -Real.sinh (Real.pi * γ / 2) := by
    rw [show Real.pi * -γ / 2 = -(Real.pi * γ / 2) by ring, Real.sinh_neg]
  have hcosh_even2 : Real.cosh (Real.pi * -γ) = Real.cosh (Real.pi * γ) := by
    rw [show Real.pi * -γ = -(Real.pi * γ) by ring, Real.cosh_neg]
  rw [hcosh_even, hsinh_odd, hcosh_even2] at hsm
  set A : ℂ := (Real.cosh (Real.pi * γ / 2) : ℂ)
  set B : ℂ := (Real.sinh (Real.pi * γ / 2) : ℂ)
  set α : ℂ := (((Real.pi / Real.sqrt 2) / Real.cosh (Real.pi * γ) : ℝ) : ℂ)
  have hα_pos : 0 < (Real.pi / Real.sqrt 2) / Real.cosh (Real.pi * γ) := by
    have := Real.cosh_pos (Real.pi * γ)
    positivity
  have hα_ne : α ≠ 0 := Complex.ofReal_ne_zero.mpr hα_pos.ne'
  have hsp' : sechPlusIntegral γ = α * (A + Complex.I * B) := by
    rw [hsp]; dsimp [α, A, B]; push_cast; ring
  have hsm' : sechMinusIntegral γ = α * (A - Complex.I * B) := by
    rw [hsm]; dsimp [α, A, B]; push_cast; ring
  have hm11 : mellinIntegral (-1) (-1) 0 γ = -α * (A + B) * (1 - Complex.I) := by
    rw [mellinIntegral_zero_eq_exp_integral (-1) (-1) γ (by norm_num) (by norm_num), hsp', hsm']
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hp11 : mellinIntegral 1 1 0 γ = α * (A + B) * (1 - Complex.I) := by
    rw [mellinIntegral_zero_eq_exp_integral 1 1 γ (by norm_num) (by norm_num), hsp', hsm']
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hm1p : mellinIntegral (-1) 1 0 γ = -α * (A - B) * (1 + Complex.I) := by
    rw [mellinIntegral_zero_eq_exp_integral (-1) 1 γ (by norm_num) (by norm_num), hsp', hsm']
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hp1m : mellinIntegral 1 (-1) 0 γ = α * (A - B) * (1 + Complex.I) := by
    rw [mellinIntegral_zero_eq_exp_integral 1 (-1) γ (by norm_num) (by norm_num), hsp', hsm']
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hD₀ : D₀ = 4 * Complex.I * α ^ 2 * (A ^ 2 + B ^ 2) := by
    dsimp [D₀]
    rw [hm11, hp11, hm1p, hp1m]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hN₀ : N₀ = 8 * Complex.I * α ^ 2 * A * B := by
    dsimp [N₀]
    rw [hm11, hp11, hm1p, hp1m]
    ring_nf
    rw [Complex.I_sq]
    ring
  have hAB_pos : 0 < Real.cosh (Real.pi * γ / 2) ^ 2 + Real.sinh (Real.pi * γ / 2) ^ 2 := by
    nlinarith [Real.cosh_pos (Real.pi * γ / 2), sq_nonneg (Real.sinh (Real.pi * γ / 2))]
  have hAB_ne : A ^ 2 + B ^ 2 ≠ 0 := by
    have : ((Real.cosh (Real.pi * γ / 2) ^ 2 + Real.sinh (Real.pi * γ / 2) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hAB_pos.ne'
    simpa [A, B] using this
  refine ⟨?_, ?_⟩
  · rw [hD₀]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
      (pow_ne_zero 2 hα_ne)) hAB_ne
  · rw [hN₀, hD₀, ← htanh, Real.tanh_eq_sinh_div_cosh]
    have hsinh2 : Real.sinh (Real.pi * γ) =
        2 * Real.sinh (Real.pi * γ / 2) * Real.cosh (Real.pi * γ / 2) := by
      have h := Real.sinh_two_mul (Real.pi * γ / 2)
      rwa [show 2 * (Real.pi * γ / 2) = Real.pi * γ by ring] at h
    have hcosh2 : Real.cosh (Real.pi * γ) =
        Real.cosh (Real.pi * γ / 2) ^ 2 + Real.sinh (Real.pi * γ / 2) ^ 2 := by
      have h := Real.cosh_two_mul (Real.pi * γ / 2)
      rwa [show 2 * (Real.pi * γ / 2) = Real.pi * γ by ring] at h
    dsimp [A, B]
    rw [hsinh2, hcosh2]
    push_cast
    have hAB_ne' :
        (Complex.cosh (↑Real.pi * ↑γ / 2)) ^ 2 + (Complex.sinh (↑Real.pi * ↑γ / 2)) ^ 2 ≠ 0 := by
      simpa [A, B] using hAB_ne
    field_simp [hAB_ne']
    ring

end Papers.arxiv_2303_13693
