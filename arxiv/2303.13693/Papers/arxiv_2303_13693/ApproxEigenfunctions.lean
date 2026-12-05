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

public import Papers.arxiv_2303_13693.MellinContour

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
# Approximate Eigenfunctions for the Finite Hilbert Transformation

Constructs the singular-endpoint approximate eigenfunction family `approxFun` in
$L^2(\mathbb{R}; \mathbb{C})$ and establishes its local Mellin expansion, $L^2$-integrability,
and action under `wholeLineHilbertOp` for Proposition 2.1 of Martin
Costabel's *Convergence of a simple discretization of the finite Hilbert transformation*
(`arXiv:2303.13693v2`).
-/

@[expose] public section

noncomputable section

open scoped ENNReal NNReal InnerProductSpace ComplexConjugate Interval FourierTransform Real
open MeasureTheory Set Filter Topology ContinuousLinearMap

namespace Papers.arxiv_2303_13693

/-- Singular-endpoint approximate eigenfunction kernel integral
$\Psi_{\delta,\gamma}(x) = \int_0^1 t^{-1/2 + \delta + i\gamma}
(c_1 g_t^+(x) + c_2 g_t^-(x))\,dt$. -/
def approxFun (a δ γ x : ℝ) (c₁ c₂ : ℂ) : ℂ :=
  ∫ t in Ioc (0 : ℝ) 1, ((t : ℝ) : ℂ) ^ mellinExp δ γ *
    (c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x)

private lemma integral_Ioc_rpow_neg_half :
    (∫ t in Ioc (0 : ℝ) 1, t ^ (-1 / 2 : ℝ)) = 2 := by
  rw [← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -1 / 2))]
  norm_num

private lemma integrableOn_approxIntegrand {a δ γ x : ℝ} (c₁ c₂ : ℂ) (hδ0 : 0 ≤ δ) (hx : x ≠ a) :
    IntegrableOn (fun t : ℝ ↦ ((t : ℝ) : ℂ) ^ mellinExp δ γ *
      (c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x)) (Ioc (0 : ℝ) 1) volume := by
  have hint_half : IntegrableOn (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) (Ioc (0 : ℝ) 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hdom : IntegrableOn (fun t : ℝ ↦ ((‖c₁‖ + ‖c₂‖) * |x - a|⁻¹) * t ^ (-1 / 2 : ℝ))
      (Ioc (0 : ℝ) 1) volume := hint_half.const_mul _
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ((t : ℝ) : ℂ) ^ mellinExp δ γ *
      (c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x))
      (volume.restrict (Ioc (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioc
    have ht_pos : 0 < t := ht.1
    have h1 : ContinuousAt (fun s : ℝ ↦ ((s : ℝ) : ℂ) ^ mellinExp δ γ) t :=
      (Complex.continuousAt_ofReal_cpow_const t (mellinExp δ γ) (Or.inr ht_pos.ne')).comp
        continuous_id.continuousAt
    have h2 : ContinuousAt (fun s : ℝ ↦ cauchyUpperFun a s x) t := by
      have hrew : (fun s : ℝ ↦ cauchyUpperFun a s x) =
          fun s : ℝ ↦ ((x : ℂ) - a + Complex.I * s)⁻¹ :=
        funext fun s ↦ cauchyUpperFun_apply a s x
      rw [hrew]
      refine ContinuousAt.inv₀ ?_ fun h0 ↦ ?_
      · exact (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt
      · have him := congrArg Complex.im h0; simp at him; linarith
    have h3 : ContinuousAt (fun s : ℝ ↦ cauchyLowerFun a s x) t := by
      have hrew : (fun s : ℝ ↦ cauchyLowerFun a s x) =
          fun s : ℝ ↦ ((x : ℂ) - a - Complex.I * s)⁻¹ :=
        funext fun s ↦ cauchyLowerFun_apply a s x
      rw [hrew]
      refine ContinuousAt.inv₀ ?_ fun h0 ↦ ?_
      · exact (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousAt
      · have him := congrArg Complex.im h0; simp at him; linarith
    exact (h1.mul ((continuousAt_const.mul h2).add (continuousAt_const.mul h3))).continuousWithinAt
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht_pos : 0 < t := ht.1
  have habs_pos : 0 < |x - a| := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hu : ‖cauchyUpperFun a t x‖ ≤ |x - a|⁻¹ := by
    rw [cauchyUpperFun_apply, norm_inv]
    refine inv_anti₀ habs_pos ?_
    have hre : (((x : ℂ) - a + Complex.I * t)).re = x - a := by simp
    calc |x - a| = |(((x : ℂ) - a + Complex.I * t)).re| := by rw [hre]
      _ ≤ ‖(x : ℂ) - a + Complex.I * t‖ := Complex.abs_re_le_norm _
  have hl : ‖cauchyLowerFun a t x‖ ≤ |x - a|⁻¹ := by
    rw [cauchyLowerFun_apply, norm_inv]
    refine inv_anti₀ habs_pos ?_
    have hre : (((x : ℂ) - a - Complex.I * t)).re = x - a := by simp
    calc |x - a| = |(((x : ℂ) - a - Complex.I * t)).re| := by rw [hre]
      _ ≤ ‖(x : ℂ) - a - Complex.I * t‖ := Complex.abs_re_le_norm _
  have hcpow : ‖((t : ℝ) : ℂ) ^ mellinExp δ γ‖ ≤ t ^ (-1 / 2 : ℝ) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    have hre : (mellinExp δ γ).re = -1 / 2 + δ := by simp [mellinExp_def]
    rw [hre]
    exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht.2 (by linarith)
  have hsum : ‖c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x‖ ≤
      (‖c₁‖ + ‖c₂‖) * |x - a|⁻¹ := by
    calc ‖c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x‖
        ≤ ‖c₁ * cauchyUpperFun a t x‖ + ‖c₂ * cauchyLowerFun a t x‖ := norm_add_le _ _
      _ = ‖c₁‖ * ‖cauchyUpperFun a t x‖ + ‖c₂‖ * ‖cauchyLowerFun a t x‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖c₁‖ * |x - a|⁻¹ + ‖c₂‖ * |x - a|⁻¹ :=
          add_le_add (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
            (mul_le_mul_of_nonneg_left hl (norm_nonneg _))
      _ = (‖c₁‖ + ‖c₂‖) * |x - a|⁻¹ := by ring
  rw [norm_mul]
  calc ‖((t : ℝ) : ℂ) ^ mellinExp δ γ‖ * ‖c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x‖
      ≤ t ^ (-1 / 2 : ℝ) * ((‖c₁‖ + ‖c₂‖) * |x - a|⁻¹) :=
        mul_le_mul hcpow hsum (norm_nonneg _) (Real.rpow_nonneg ht_pos.le _)
    _ = ((‖c₁‖ + ‖c₂‖) * |x - a|⁻¹) * t ^ (-1 / 2 : ℝ) := by ring

theorem norm_approxFun_le_inv_abs {a δ γ x : ℝ} {c₁ c₂ : ℂ} (hδ0 : 0 ≤ δ) (hx : x ≠ a) :
    ‖approxFun a δ γ x c₁ c₂‖ ≤ 2 * (‖c₁‖ + ‖c₂‖) * |x - a|⁻¹ := by
  have hint_half : IntegrableOn (fun t : ℝ ↦ t ^ (-1 / 2 : ℝ)) (Ioc (0 : ℝ) 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hle : ‖approxFun a δ γ x c₁ c₂‖ ≤
      ∫ t in Ioc (0 : ℝ) 1, ((‖c₁‖ + ‖c₂‖) * |x - a|⁻¹) * t ^ (-1 / 2 : ℝ) := by
    refine norm_integral_le_of_norm_le (hint_half.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht_pos : 0 < t := ht.1
    have habs_pos : 0 < |x - a| := abs_pos.mpr (sub_ne_zero.mpr hx)
    have hu : ‖cauchyUpperFun a t x‖ ≤ |x - a|⁻¹ := by
      rw [cauchyUpperFun_apply, norm_inv]
      refine inv_anti₀ habs_pos ?_
      have hre : (((x : ℂ) - a + Complex.I * t)).re = x - a := by simp
      calc |x - a| = |(((x : ℂ) - a + Complex.I * t)).re| := by rw [hre]
        _ ≤ ‖(x : ℂ) - a + Complex.I * t‖ := Complex.abs_re_le_norm _
    have hl : ‖cauchyLowerFun a t x‖ ≤ |x - a|⁻¹ := by
      rw [cauchyLowerFun_apply, norm_inv]
      refine inv_anti₀ habs_pos ?_
      have hre : (((x : ℂ) - a - Complex.I * t)).re = x - a := by simp
      calc |x - a| = |(((x : ℂ) - a - Complex.I * t)).re| := by rw [hre]
        _ ≤ ‖(x : ℂ) - a - Complex.I * t‖ := Complex.abs_re_le_norm _
    have hcpow : ‖((t : ℝ) : ℂ) ^ mellinExp δ γ‖ ≤ t ^ (-1 / 2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hre : (mellinExp δ γ).re = -1 / 2 + δ := by simp [mellinExp_def]
      rw [hre]
      exact Real.rpow_le_rpow_of_exponent_ge ht_pos ht.2 (by linarith)
    rw [norm_mul]
    calc ‖((t : ℝ) : ℂ) ^ mellinExp δ γ‖ * ‖c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x‖
        ≤ t ^ (-1 / 2 : ℝ) * (‖c₁‖ * |x - a|⁻¹ + ‖c₂‖ * |x - a|⁻¹) := by
          refine mul_le_mul hcpow ?_ (norm_nonneg _) (Real.rpow_nonneg ht_pos.le _)
          calc ‖c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x‖
              ≤ ‖c₁‖ * ‖cauchyUpperFun a t x‖ + ‖c₂‖ * ‖cauchyLowerFun a t x‖ :=
                (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
            _ ≤ ‖c₁‖ * |x - a|⁻¹ + ‖c₂‖ * |x - a|⁻¹ :=
                add_le_add (mul_le_mul_of_nonneg_left hu (norm_nonneg _))
                  (mul_le_mul_of_nonneg_left hl (norm_nonneg _))
      _ = ((‖c₁‖ + ‖c₂‖) * |x - a|⁻¹) * t ^ (-1 / 2 : ℝ) := by ring
  rw [integral_const_mul, integral_Ioc_rpow_neg_half] at hle
  linarith

theorem approxFun_eq_mellin {a δ γ x : ℝ} {c₁ c₂ : ℂ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (hx : x ≠ a) :
    approxFun a δ γ x c₁ c₂ =
      let r := |x - a|
      let σ₀ : ℝ := if a < x then 1 else -1
      ((r : ℝ) : ℂ) ^ mellinExp δ γ *
        (c₁ * (∫ s in Ioc (0 : ℝ) r⁻¹, mellinKernel σ₀ 1 δ γ s) +
         c₂ * (∫ s in Ioc (0 : ℝ) r⁻¹, mellinKernel σ₀ (-1) δ γ s)) := by
  dsimp only
  set r := |x - a|
  set σ₀ : ℝ := if a < x then 1 else -1
  have hr_pos : 0 < r := abs_pos.mpr (sub_ne_zero.mpr hx)
  have hσ₀_sq : σ₀ ^ 2 = 1 := by
    dsimp [σ₀]; split_ifs <;> norm_num
  have hx_sub : x - a = σ₀ * r := by
    dsimp [r, σ₀]
    split_ifs with hlt
    · rw [abs_of_pos (sub_pos.mpr hlt), one_mul]
    · have hle : x ≤ a := not_lt.mp hlt
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
  unfold approxFun
  rw [← integral_indicator measurableSet_Ioc]
  have hscale := Measure.integral_comp_mul_left
    (fun t : ℝ ↦ (Ioc (0 : ℝ) 1).indicator (fun t : ℝ ↦ ((t : ℝ) : ℂ) ^ mellinExp δ γ *
      (c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x)) t) r
  rw [abs_inv, abs_of_pos hr_pos, Complex.real_smul] at hscale
  have hleft : (∫ t : ℝ, (Ioc (0 : ℝ) 1).indicator (fun t : ℝ ↦ ((t : ℝ) : ℂ) ^ mellinExp δ γ *
      (c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x)) t) =
      (r : ℂ) * ∫ s : ℝ, (Ioc (0 : ℝ) r⁻¹).indicator (fun s : ℝ ↦
        ((r * s : ℝ) : ℂ) ^ mellinExp δ γ *
          (c₁ * cauchyUpperFun a (r * s) x + c₂ * cauchyLowerFun a (r * s) x)) s := by
    have hmul : (r : ℂ) * (∫ s : ℝ, (Ioc (0 : ℝ) 1).indicator
        (fun t : ℝ ↦ ((t : ℝ) : ℂ) ^ mellinExp δ γ *
          (c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x)) (r * s)) =
        ∫ t : ℝ, (Ioc (0 : ℝ) 1).indicator (fun t : ℝ ↦ ((t : ℝ) : ℂ) ^ mellinExp δ γ *
          (c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x)) t := by
      rw [hscale, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr_pos.ne',
        Complex.ofReal_one, one_mul]
    rw [← hmul]
    congr 1
    refine integral_congr_ae (.of_forall fun s ↦ ?_)
    dsimp only
    have hmem_iff : r * s ∈ Ioc (0 : ℝ) 1 ↔ s ∈ Ioc (0 : ℝ) r⁻¹ := by
      simp only [mem_Ioc, mul_pos_iff_of_pos_left hr_pos]
      refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · nlinarith [mul_inv_cancel₀ hr_pos.ne', inv_pos.mpr hr_pos]
      · calc r * s ≤ r * r⁻¹ := mul_le_mul_of_nonneg_left h hr_pos.le
          _ = 1 := mul_inv_cancel₀ hr_pos.ne'
    by_cases hs : s ∈ Ioc (0 : ℝ) r⁻¹
    · rw [indicator_of_mem (hmem_iff.mpr hs), indicator_of_mem hs]
    · rw [indicator_of_notMem (fun h ↦ hs (hmem_iff.mp h)), indicator_of_notMem hs]
  rw [hleft, integral_indicator measurableSet_Ioc, ← integral_const_mul]
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr_pos.ne'
  have hpoint : ∀ s ∈ Ioc (0 : ℝ) r⁻¹,
      (r : ℂ) * (((r * s : ℝ) : ℂ) ^ mellinExp δ γ *
        (c₁ * cauchyUpperFun a (r * s) x + c₂ * cauchyLowerFun a (r * s) x)) =
      ((r : ℝ) : ℂ) ^ mellinExp δ γ *
        (c₁ * mellinKernel σ₀ 1 δ γ s + c₂ * mellinKernel σ₀ (-1) δ γ s) := by
    intro s hs
    have hs_pos : 0 < s := hs.1
    have hcpow : ((r * s : ℝ) : ℂ) ^ mellinExp δ γ =
        ((r : ℝ) : ℂ) ^ mellinExp δ γ * ((s : ℝ) : ℂ) ^ mellinExp δ γ := by
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hr_pos.le hs_pos.le]
    have hu : cauchyUpperFun a (r * s) x =
        (r : ℂ)⁻¹ * ((σ₀ : ℂ) + (1 : ℝ) * Complex.I * s)⁻¹ := by
      rw [cauchyUpperFun_apply, ← mul_inv, ← Complex.ofReal_sub, hx_sub]
      congr 1
      push_cast
      ring
    have hl : cauchyLowerFun a (r * s) x =
        (r : ℂ)⁻¹ * ((σ₀ : ℂ) + (-1 : ℝ) * Complex.I * s)⁻¹ := by
      rw [cauchyLowerFun_apply, ← mul_inv, ← Complex.ofReal_sub, hx_sub]
      congr 1
      push_cast
      ring
    rw [hcpow, hu, hl, mellinKernel_apply, mellinKernel_apply]
    calc (r : ℂ) * (((r : ℝ) : ℂ) ^ mellinExp δ γ * ((s : ℝ) : ℂ) ^ mellinExp δ γ *
          (c₁ * ((r : ℂ)⁻¹ * ((σ₀ : ℂ) + (1 : ℝ) * Complex.I * s)⁻¹) +
           c₂ * ((r : ℂ)⁻¹ * ((σ₀ : ℂ) + (-1 : ℝ) * Complex.I * s)⁻¹)))
        = ((r : ℂ) * (r : ℂ)⁻¹) * (((r : ℝ) : ℂ) ^ mellinExp δ γ *
            (c₁ * (((s : ℝ) : ℂ) ^ mellinExp δ γ * ((σ₀ : ℂ) + (1 : ℝ) * Complex.I * s)⁻¹) +
             c₂ * (((s : ℝ) : ℂ) ^ mellinExp δ γ * ((σ₀ : ℂ) + (-1 : ℝ) * Complex.I * s)⁻¹))) := by
          ring
      _ = ((r : ℝ) : ℂ) ^ mellinExp δ γ *
            (c₁ * (((s : ℝ) : ℂ) ^ mellinExp δ γ * ((σ₀ : ℂ) + (1 : ℝ) * Complex.I * s)⁻¹) +
             c₂ * (((s : ℝ) : ℂ) ^ mellinExp δ γ * ((σ₀ : ℂ) + (-1 : ℝ) * Complex.I * s)⁻¹)) := by
          rw [mul_inv_cancel₀ hr_ne, one_mul]
  rw [setIntegral_congr_fun measurableSet_Ioc hpoint]
  have hi1 : IntegrableOn (mellinKernel σ₀ 1 δ γ) (Ioc (0 : ℝ) r⁻¹) volume :=
    (integrableOn_mellinKernel hσ₀_sq (by norm_num) hδ0 hδ1).mono_set Ioc_subset_Ioi_self
  have hi2 : IntegrableOn (mellinKernel σ₀ (-1) δ γ) (Ioc (0 : ℝ) r⁻¹) volume :=
    (integrableOn_mellinKernel hσ₀_sq (by norm_num) hδ0 hδ1).mono_set Ioc_subset_Ioi_self
  rw [integral_const_mul (((r : ℝ) : ℂ) ^ mellinExp δ γ),
    integral_add (hi1.const_mul c₁) (hi2.const_mul c₂),
    integral_const_mul c₁, integral_const_mul c₂]

theorem norm_mellinIntegral_le_integral_dom {c σ δ γ : ℝ} (hc : c ^ 2 = 1) (hσ : σ ^ 2 = 1)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4) :
    ‖mellinIntegral c σ δ γ‖ ≤ ∫ s in Ioi (0 : ℝ), mellinDomFun s := by
  refine norm_integral_le_of_norm_le integrableOn_mellinDomFun ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact norm_mellinKernel_le_mellinDomFun hc hσ hδ0 hδ1 hs

theorem norm_approxFun_sub_main_le {a δ γ x : ℝ} {c₁ c₂ : ℂ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 4)
    (hx0 : 0 < |x - a|) (hx1 : |x - a| ≤ 1) :
    let r := |x - a|
    let σ₀ : ℝ := if a < x then 1 else -1
    ‖approxFun a δ γ x c₁ c₂ -
      ((r : ℝ) : ℂ) ^ mellinExp δ γ *
        (c₁ * mellinIntegral σ₀ 1 δ γ + c₂ * mellinIntegral σ₀ (-1) δ γ)‖ ≤
      4 * (‖c₁‖ + ‖c₂‖) * r ^ (-1 / 4 : ℝ) := by
  dsimp only
  set r := |x - a|
  set σ₀ : ℝ := if a < x then 1 else -1
  have hx : x ≠ a := sub_ne_zero.mp (abs_pos.mp hx0)
  have hσ₀_sq : σ₀ ^ 2 = 1 := by
    dsimp [σ₀]; split_ifs <;> norm_num
  have h1le : 1 ≤ r⁻¹ := one_le_inv₀ hx0 |>.mpr hx1
  have htail_bound : ∀ σ : ℝ, σ ^ 2 = 1 →
      ‖mellinIntegral σ₀ σ δ γ - ∫ s in Ioc (0 : ℝ) r⁻¹, mellinKernel σ₀ σ δ γ s‖ ≤
        4 * r ^ (1 / 4 : ℝ) := by
    intro σ hσ
    have hint_all := integrableOn_mellinKernel (γ := γ) hσ₀_sq hσ hδ0 hδ1
    have hsplit : mellinIntegral σ₀ σ δ γ =
        (∫ s in Ioc (0 : ℝ) r⁻¹, mellinKernel σ₀ σ δ γ s) +
        (∫ s in Ioi r⁻¹, mellinKernel σ₀ σ δ γ s) := by
      rw [mellinIntegral_def]
      rw [← Ioc_union_Ioi_eq_Ioi (inv_nonneg.mpr hx0.le),
        setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
          (hint_all.mono_set Ioc_subset_Ioi_self)
          (hint_all.mono_set (Ioi_subset_Ioi (inv_nonneg.mpr hx0.le)))]
    have hdiff : mellinIntegral σ₀ σ δ γ - ∫ s in Ioc (0 : ℝ) r⁻¹, mellinKernel σ₀ σ δ γ s =
        ∫ s in Ioi r⁻¹, mellinKernel σ₀ σ δ γ s := by
      linear_combination hsplit
    rw [hdiff]
    have hint_rpow : IntegrableOn (fun s : ℝ ↦ s ^ (-5 / 4 : ℝ)) (Ioi r⁻¹) volume :=
      integrableOn_Ioi_rpow_of_lt (by norm_num) (inv_pos.mpr hx0)
    have hle : ‖∫ s in Ioi r⁻¹, mellinKernel σ₀ σ δ γ s‖ ≤
        ∫ s in Ioi r⁻¹, (s : ℝ) ^ (-5 / 4 : ℝ) :=
      norm_integral_le_of_norm_le hint_rpow ?_
    · rw [integral_Ioi_rpow_of_lt (by norm_num) (inv_pos.mpr hx0),
        Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le] at hle
      calc ‖∫ s in Ioi r⁻¹, mellinKernel σ₀ σ δ γ s‖
          ≤ -r ^ (-(-5 / 4 + 1 : ℝ)) / (-5 / 4 + 1) := hle
        _ = 4 * r ^ (1 / 4 : ℝ) := by
            have hexp : -(-5 / 4 + 1 : ℝ) = 1 / 4 := by norm_num
            rw [hexp]; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs1 : 1 < s := lt_of_le_of_lt h1le hs
      have hdom := norm_mellinKernel_le_mellinDomFun (γ := γ) hσ₀_sq hσ hδ0 hδ1
        (lt_trans zero_lt_one hs1)
      simpa [mellinDomFun_apply, not_le.mpr hs1] using hdom
  rw [approxFun_eq_mellin hδ0 hδ1 hx]
  dsimp only
  dsimp only [r, σ₀] at *
  have halg : ((|x - a| : ℝ) : ℂ) ^ mellinExp δ γ *
        (c₁ * (∫ s in Ioc (0 : ℝ) |x - a|⁻¹, mellinKernel (if a < x then 1 else -1) 1 δ γ s) +
         c₂ * (∫ s in Ioc (0 : ℝ) |x - a|⁻¹, mellinKernel (if a < x then 1 else -1) (-1) δ γ s)) -
      ((|x - a| : ℝ) : ℂ) ^ mellinExp δ γ *
        (c₁ * mellinIntegral (if a < x then 1 else -1) 1 δ γ +
         c₂ * mellinIntegral (if a < x then 1 else -1) (-1) δ γ) =
      -((|x - a| : ℝ) : ℂ) ^ mellinExp δ γ *
        (c₁ * (mellinIntegral (if a < x then 1 else -1) 1 δ γ -
           ∫ s in Ioc (0 : ℝ) |x - a|⁻¹, mellinKernel (if a < x then 1 else -1) 1 δ γ s) +
         c₂ * (mellinIntegral (if a < x then 1 else -1) (-1) δ γ -
           ∫ s in Ioc (0 : ℝ) |x - a|⁻¹, mellinKernel (if a < x then 1 else -1) (-1) δ γ s)) := by
    ring
  rw [halg, norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
  have hre : (mellinExp δ γ).re = -1 / 2 + δ := by simp [mellinExp_def]
  rw [hre]
  have hrp1 : r ^ (-1 / 2 + δ) ≤ r ^ (-1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
  have ht1 := htail_bound 1 (by norm_num)
  have ht2 := htail_bound (-1) (by norm_num)
  have hsum : ‖c₁ * (mellinIntegral σ₀ 1 δ γ - ∫ s in Ioc (0 : ℝ) r⁻¹, mellinKernel σ₀ 1 δ γ s) +
      c₂ * (mellinIntegral σ₀ (-1) δ γ - ∫ s in Ioc (0 : ℝ) r⁻¹, mellinKernel σ₀ (-1) δ γ s)‖ ≤
      (‖c₁‖ + ‖c₂‖) * (4 * r ^ (1 / 4 : ℝ)) := by
    calc ‖c₁ * (mellinIntegral σ₀ 1 δ γ - ∫ s in Ioc (0 : ℝ) r⁻¹, mellinKernel σ₀ 1 δ γ s) +
          c₂ * (mellinIntegral σ₀ (-1) δ γ - ∫ s in Ioc (0 : ℝ) r⁻¹, mellinKernel σ₀ (-1) δ γ s)‖
        ≤ ‖c₁‖ * ‖mellinIntegral σ₀ 1 δ γ - ∫ s in Ioc (0 : ℝ) r⁻¹, mellinKernel σ₀ 1 δ γ s‖ +
          ‖c₂‖ *
            ‖mellinIntegral σ₀ (-1) δ γ - ∫ s in Ioc (0 : ℝ) r⁻¹, mellinKernel σ₀ (-1) δ γ s‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
      _ ≤ ‖c₁‖ * (4 * r ^ (1 / 4 : ℝ)) + ‖c₂‖ * (4 * r ^ (1 / 4 : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left ht1 (norm_nonneg _))
            (mul_le_mul_of_nonneg_left ht2 (norm_nonneg _))
      _ = (‖c₁‖ + ‖c₂‖) * (4 * r ^ (1 / 4 : ℝ)) := by ring
  calc r ^ (-1 / 2 + δ) *
        ‖c₁ * (mellinIntegral σ₀ 1 δ γ - ∫ s in Ioc (0 : ℝ) r⁻¹, mellinKernel σ₀ 1 δ γ s) +
         c₂ * (mellinIntegral σ₀ (-1) δ γ - ∫ s in Ioc (0 : ℝ) r⁻¹, mellinKernel σ₀ (-1) δ γ s)‖
      ≤ r ^ (-1 / 2 : ℝ) * ((‖c₁‖ + ‖c₂‖) * (4 * r ^ (1 / 4 : ℝ))) :=
        mul_le_mul hrp1 hsum (norm_nonneg _) (Real.rpow_nonneg hx0.le _)
    _ = 4 * (‖c₁‖ + ‖c₂‖) * (r ^ (-1 / 2 : ℝ) * r ^ (1 / 4 : ℝ)) := by ring
    _ = 4 * (‖c₁‖ + ‖c₂‖) * r ^ (-1 / 4 : ℝ) := by
        rw [← Real.rpow_add hx0]; congr 2; ring

private lemma aestronglyMeasurable_approxFun (a δ γ : ℝ) (c₁ c₂ : ℂ) :
    AEStronglyMeasurable (fun x : ℝ ↦ approxFun a δ γ x c₁ c₂) volume := by
  have hS_open : IsOpen (({x : ℝ | x ≠ a} : Set ℝ) ×ˢ Ioo (0 : ℝ) 2) :=
    (isOpen_ne (x := a)).prod isOpen_Ioo
  have hae_meas : AEStronglyMeasurable
      ((({x : ℝ | x ≠ a} : Set ℝ) ×ˢ Ioo (0 : ℝ) 2).indicator
        (fun p : ℝ × ℝ ↦ ((p.2 : ℝ) : ℂ) ^ mellinExp δ γ *
          (c₁ * cauchyUpperFun a p.2 p.1 + c₂ * cauchyLowerFun a p.2 p.1)))
      ((volume : Measure ℝ).prod ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))) := by
    rw [aestronglyMeasurable_indicator_iff hS_open.measurableSet]
    refine ContinuousOn.aestronglyMeasurable (fun p hp ↦ ?_) hS_open.measurableSet
    have ht_pos : 0 < p.2 := hp.2.1
    have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ ((q.2 : ℝ) : ℂ) ^ mellinExp δ γ) p :=
      (Complex.continuousAt_ofReal_cpow_const p.2 (mellinExp δ γ) (Or.inr ht_pos.ne')).comp
        (continuous_snd (X := ℝ) (Y := ℝ)).continuousAt
    have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ cauchyUpperFun a q.2 q.1) p := by
      have hrew : (fun q : ℝ × ℝ ↦ cauchyUpperFun a q.2 q.1) =
          fun q : ℝ × ℝ ↦ ((q.1 : ℂ) - a + Complex.I * q.2)⁻¹ :=
        funext fun q ↦ cauchyUpperFun_apply a q.2 q.1
      rw [hrew]
      refine ContinuousAt.inv₀ ?_ fun h0 ↦ ?_
      · exact (((Complex.continuous_ofReal.comp continuous_fst).sub continuous_const).add
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).continuousAt
      · have him := congrArg Complex.im h0; simp at him; linarith
    have h3 : ContinuousAt (fun q : ℝ × ℝ ↦ cauchyLowerFun a q.2 q.1) p := by
      have hrew : (fun q : ℝ × ℝ ↦ cauchyLowerFun a q.2 q.1) =
          fun q : ℝ × ℝ ↦ ((q.1 : ℂ) - a - Complex.I * q.2)⁻¹ :=
        funext fun q ↦ cauchyLowerFun_apply a q.2 q.1
      rw [hrew]
      refine ContinuousAt.inv₀ ?_ fun h0 ↦ ?_
      · exact (((Complex.continuous_ofReal.comp continuous_fst).sub continuous_const).sub
          (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).continuousAt
      · have him := congrArg Complex.im h0; simp at him; linarith
    exact (h1.mul ((continuousAt_const.mul h2).add (continuousAt_const.mul h3))).continuousWithinAt
  have hint_meas := hae_meas.stronglyMeasurable_mk.integral_prod_right'
    (ν := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1))
  refine hint_meas.aestronglyMeasurable.congr ?_
  have hae_cur : ∀ᵐ x ∂volume, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1),
      (({x : ℝ | x ≠ a} : Set ℝ) ×ˢ Ioo (0 : ℝ) 2).indicator
        (fun p : ℝ × ℝ ↦ ((p.2 : ℝ) : ℂ) ^ mellinExp δ γ *
          (c₁ * cauchyUpperFun a p.2 p.1 + c₂ * cauchyLowerFun a p.2 p.1)) (x, t) =
      hae_meas.mk _ (x, t) :=
    Measure.ae_ae_of_ae_prod hae_meas.ae_eq_mk
  filter_upwards [Measure.ae_ne volume a, hae_cur] with x hx ht_ae
  unfold approxFun
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  refine ((ae_restrict_iff' measurableSet_Ioc).mp ht_ae).mono fun t ht_eq ht_mem ↦ ?_
  have hmemS : (x, t) ∈ (({x : ℝ | x ≠ a} : Set ℝ) ×ˢ Ioo (0 : ℝ) 2) :=
    ⟨hx, ht_mem.1, lt_of_le_of_lt ht_mem.2 (by norm_num)⟩
  rw [← ht_eq ht_mem, indicator_of_mem hmemS]

theorem integrableOn_abs_sub_rpow_Ioo {a p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun x : ℝ ↦ |x - a| ^ p) (Ioo (a - 1) (a + 1)) volume := by
  have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1
  have hpos : IntegrableOn (fun u : ℝ ↦ |u| ^ p) (Ioo 0 1) volume := by
    refine (h1.mono_set Ioo_subset_Ioc_self).congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    rw [abs_of_pos hu.1]
  have hneg : IntegrableOn (fun u : ℝ ↦ |u| ^ p) (Ioo (-1) 0) volume := by
    have hcomp := hpos.comp_neg
    rw [Set.neg_Ioo, neg_zero] at hcomp
    refine hcomp.congr_fun (fun u hu ↦ ?_) measurableSet_Ioo
    simp [abs_of_neg hu.2]
  have hunion : IntegrableOn (fun u : ℝ ↦ |u| ^ p) (Ioo (-1) 1) volume := by
    have hae : (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1 : Set ℝ) =ᵐ[volume] Ioo (-1 : ℝ) 1 := by
      refine ae_eq_set.mpr ⟨?_, ?_⟩
      · have hemp : (Ioo (-1 : ℝ) 0 ∪ Ioo 0 1) \ Ioo (-1 : ℝ) 1 = ∅ := by
          ext u; simp only [Set.mem_sdiff, mem_union, mem_Ioo, mem_empty_iff_false, iff_false,
            not_and]
          intro hu h1; rcases hu with h | h <;> exact h1 (by linarith [h.1]) (by linarith [h.2])
        rw [hemp]; simp
      · refine measure_mono_null (fun u hu ↦ ?_) (measure_singleton (0 : ℝ))
        simp only [Set.mem_sdiff, mem_Ioo, mem_union, not_or, not_and_or, not_lt] at hu
        rcases lt_trichotomy u 0 with h1 | rfl | h2
        · rcases hu.2.1 with h | h <;> linarith [hu.1.1]
        · rfl
        · rcases hu.2.2 with h | h <;> linarith [hu.1.2]
    rw [IntegrableOn, ← Measure.restrict_congr_set hae]
    exact hneg.union hpos
  have hshift := ((integrable_indicator_iff measurableSet_Ioo).mpr hunion).comp_sub_right a
  rw [← integrable_indicator_iff measurableSet_Ioo]
  refine hshift.congr (.of_forall fun x ↦ ?_)
  dsimp only
  have hmem_iff : x - a ∈ Ioo (-1 : ℝ) 1 ↔ x ∈ Ioo (a - 1) (a + 1) := by
    simp only [mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
  by_cases hx : x ∈ Ioo (a - 1) (a + 1)
  · rw [indicator_of_mem (hmem_iff.mpr hx), indicator_of_mem hx]
  · rw [indicator_of_notMem (fun h ↦ hx (hmem_iff.mp h)), indicator_of_notMem hx]

theorem integrableOn_inv_abs_sub_sq_Ioi {a : ℝ} :
    IntegrableOn (fun x : ℝ ↦ (|x - a|⁻¹) ^ 2) (Ioi (a + 1)) volume := by
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have h2 : IntegrableOn (fun u : ℝ ↦ (|u|⁻¹) ^ 2) (Ioi 1) volume := by
    refine h1.congr_fun (fun u hu ↦ ?_) measurableSet_Ioi
    have hu_pos : 0 < u := lt_trans zero_lt_one hu
    change u ^ (-2 : ℝ) = (|u|⁻¹) ^ (2 : ℕ)
    rw [abs_of_pos hu_pos, ← Real.rpow_natCast, ← Real.rpow_neg_one,
      ← Real.rpow_mul hu_pos.le]
    norm_num
  have hshift := ((integrable_indicator_iff measurableSet_Ioi).mpr h2).comp_sub_right a
  rw [← integrable_indicator_iff measurableSet_Ioi]
  refine hshift.congr (.of_forall fun x ↦ ?_)
  dsimp only
  have hmem_iff : x - a ∈ Ioi (1 : ℝ) ↔ x ∈ Ioi (a + 1) := by
    simp only [mem_Ioi]; constructor <;> intro h <;> linarith
  by_cases hx : x ∈ Ioi (a + 1)
  · rw [indicator_of_mem (hmem_iff.mpr hx), indicator_of_mem hx]
  · rw [indicator_of_notMem (fun h ↦ hx (hmem_iff.mp h)), indicator_of_notMem hx]

theorem integrableOn_inv_abs_sub_sq_Iio {a : ℝ} :
    IntegrableOn (fun x : ℝ ↦ (|x - a|⁻¹) ^ 2) (Iio (a - 1)) volume := by
  have h1 : IntegrableOn (fun u : ℝ ↦ u ^ (-2 : ℝ)) (Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one
  have h2 : IntegrableOn (fun u : ℝ ↦ (|u|⁻¹) ^ 2) (Iio (-1)) volume := by
    have hcomp := h1.comp_neg
    rw [Set.neg_Ioi] at hcomp
    refine hcomp.congr_fun (fun u hu ↦ ?_) measurableSet_Iio
    have hu_neg : u < 0 := lt_trans hu (by norm_num)
    change (-u) ^ (-2 : ℝ) = (|u|⁻¹) ^ (2 : ℕ)
    rw [abs_of_neg hu_neg, ← Real.rpow_natCast, ← Real.rpow_neg_one,
      ← Real.rpow_mul (neg_pos.mpr hu_neg).le]
    norm_num
  have hshift := ((integrable_indicator_iff measurableSet_Iio).mpr h2).comp_sub_right a
  rw [← integrable_indicator_iff measurableSet_Iio]
  refine hshift.congr (.of_forall fun x ↦ ?_)
  dsimp only
  have hmem_iff : x - a ∈ Iio (-1 : ℝ) ↔ x ∈ Iio (a - 1) := by
    simp only [mem_Iio]; constructor <;> intro h <;> linarith
  by_cases hx : x ∈ Iio (a - 1)
  · rw [indicator_of_mem (hmem_iff.mpr hx), indicator_of_mem hx]
  · rw [indicator_of_notMem (fun h ↦ hx (hmem_iff.mp h)), indicator_of_notMem hx]

theorem memLp_approxFun {a δ γ : ℝ} {c₁ c₂ : ℂ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    MemLp (fun x : ℝ ↦ approxFun a δ γ x c₁ c₂) 2 volume := by
  have hmeas := aestronglyMeasurable_approxFun a δ γ c₁ c₂
  refine (memLp_two_iff_integrable_sq_norm hmeas).mpr ?_
  set M_dom := ∫ s in Ioi (0 : ℝ), mellinDomFun s
  set K := (‖c₁‖ + ‖c₂‖) * M_dom + 4 * (‖c₁‖ + ‖c₂‖)
  set B := 2 * (‖c₁‖ + ‖c₂‖)
  have hM_nonneg : 0 ≤ M_dom := setIntegral_nonneg measurableSet_Ioi fun s hs ↦ by
    simp only [mellinDomFun_apply]; split_ifs <;> exact Real.rpow_nonneg hs.le _
  have hK_nonneg : 0 ≤ K := by positivity
  have hB_nonneg : 0 ≤ B := by positivity
  have h_inner : IntegrableOn (fun x : ℝ ↦ ‖approxFun a δ γ x c₁ c₂‖ ^ 2)
      (Ioo (a - 1) (a + 1)) volume := by
    have hdom := (integrableOn_abs_sub_rpow_Ioo (a := a) (p := -1 + 2 * δ) (by linarith)).const_mul
      (K ^ 2)
    refine hdom.mono' (hmeas.norm.pow 2).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (Measure.ae_ne volume a)] with x hx hxa
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hx0 : 0 < |x - a| := abs_pos.mpr (sub_ne_zero.mpr hxa)
    have hx1 : |x - a| ≤ 1 := abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩
    set σ₀ : ℝ := if a < x then 1 else -1
    have hσ₀_sq : σ₀ ^ 2 = 1 := by dsimp [σ₀]; split_ifs <;> norm_num
    have hsub := norm_approxFun_sub_main_le (a := a) (γ := γ) (c₁ := c₁) (c₂ := c₂)
      hδ0.le hδ1 hx0 hx1
    dsimp only at hsub
    have hm1 : ‖mellinIntegral σ₀ 1 δ γ‖ ≤ M_dom :=
      norm_mellinIntegral_le_integral_dom hσ₀_sq (by norm_num) hδ0.le hδ1
    have hm2 : ‖mellinIntegral σ₀ (-1) δ γ‖ ≤ M_dom :=
      norm_mellinIntegral_le_integral_dom hσ₀_sq (by norm_num) hδ0.le hδ1
    have hmain_norm : ‖((|x - a| : ℝ) : ℂ) ^ mellinExp δ γ *
        (c₁ * mellinIntegral σ₀ 1 δ γ + c₂ * mellinIntegral σ₀ (-1) δ γ)‖ ≤
        ((‖c₁‖ + ‖c₂‖) * M_dom) * |x - a| ^ (-1 / 2 + δ) := by
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0]
      have hre : (mellinExp δ γ).re = -1 / 2 + δ := by simp [mellinExp_def]
      rw [hre, mul_comm (|x - a| ^ (-1 / 2 + δ))]
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hx0.le _)
      calc ‖c₁ * mellinIntegral σ₀ 1 δ γ + c₂ * mellinIntegral σ₀ (-1) δ γ‖
          ≤ ‖c₁‖ * ‖mellinIntegral σ₀ 1 δ γ‖ + ‖c₂‖ * ‖mellinIntegral σ₀ (-1) δ γ‖ :=
            (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
        _ ≤ ‖c₁‖ * M_dom + ‖c₂‖ * M_dom :=
            add_le_add (mul_le_mul_of_nonneg_left hm1 (norm_nonneg _))
              (mul_le_mul_of_nonneg_left hm2 (norm_nonneg _))
        _ = (‖c₁‖ + ‖c₂‖) * M_dom := by ring
    have hrp_cmp : |x - a| ^ (-1 / 4 : ℝ) ≤ |x - a| ^ (-1 / 2 + δ) :=
      Real.rpow_le_rpow_of_exponent_ge hx0 hx1 (by linarith)
    have hpt : ‖approxFun a δ γ x c₁ c₂‖ ≤ K * |x - a| ^ (-1 / 2 + δ) := by
      have htri : ‖approxFun a δ γ x c₁ c₂‖ ≤
          ‖((|x - a| : ℝ) : ℂ) ^ mellinExp δ γ *
            (c₁ * mellinIntegral σ₀ 1 δ γ + c₂ * mellinIntegral σ₀ (-1) δ γ)‖ +
          ‖approxFun a δ γ x c₁ c₂ - ((|x - a| : ℝ) : ℂ) ^ mellinExp δ γ *
            (c₁ * mellinIntegral σ₀ 1 δ γ + c₂ * mellinIntegral σ₀ (-1) δ γ)‖ := by
        simpa using norm_add_le
          (((|x - a| : ℝ) : ℂ) ^ mellinExp δ γ *
            (c₁ * mellinIntegral σ₀ 1 δ γ + c₂ * mellinIntegral σ₀ (-1) δ γ))
          (approxFun a δ γ x c₁ c₂ - ((|x - a| : ℝ) : ℂ) ^ mellinExp δ γ *
            (c₁ * mellinIntegral σ₀ 1 δ γ + c₂ * mellinIntegral σ₀ (-1) δ γ))
      calc ‖approxFun a δ γ x c₁ c₂‖
          ≤ ((‖c₁‖ + ‖c₂‖) * M_dom) * |x - a| ^ (-1 / 2 + δ) +
              4 * (‖c₁‖ + ‖c₂‖) * |x - a| ^ (-1 / 4 : ℝ) := by linarith
        _ ≤ ((‖c₁‖ + ‖c₂‖) * M_dom) * |x - a| ^ (-1 / 2 + δ) +
              4 * (‖c₁‖ + ‖c₂‖) * |x - a| ^ (-1 / 2 + δ) := by
            gcongr
        _ = K * |x - a| ^ (-1 / 2 + δ) := by dsimp [K]; ring
    calc ‖approxFun a δ γ x c₁ c₂‖ ^ 2
        ≤ (K * |x - a| ^ (-1 / 2 + δ)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hpt 2
      _ = K ^ 2 * (|x - a| ^ (-1 / 2 + δ)) ^ 2 := by ring
      _ = K ^ 2 * |x - a| ^ (-1 + 2 * δ) := by
          congr 1
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
          congr 1; ring
  have h_right : IntegrableOn (fun x : ℝ ↦ ‖approxFun a δ γ x c₁ c₂‖ ^ 2)
      (Ioi (a + 1)) volume := by
    have hdom := (integrableOn_inv_abs_sub_sq_Ioi (a := a)).const_mul (B ^ 2)
    refine hdom.mono' (hmeas.norm.pow 2).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hxa : x ≠ a := by linarith [show a + 1 < x from hx]
    have hpt := norm_approxFun_le_inv_abs (a := a) (δ := δ) (γ := γ) (c₁ := c₁) (c₂ := c₂)
      hδ0.le hxa
    calc ‖approxFun a δ γ x c₁ c₂‖ ^ 2
        ≤ (B * |x - a|⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpt 2
      _ = B ^ 2 * (|x - a|⁻¹) ^ 2 := by ring
  have h_left : IntegrableOn (fun x : ℝ ↦ ‖approxFun a δ γ x c₁ c₂‖ ^ 2)
      (Iio (a - 1)) volume := by
    have hdom := (integrableOn_inv_abs_sub_sq_Iio (a := a)).const_mul (B ^ 2)
    refine hdom.mono' (hmeas.norm.pow 2).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Iio] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hxa : x ≠ a := by linarith [show x < a - 1 from hx]
    have hpt := norm_approxFun_le_inv_abs (a := a) (δ := δ) (γ := γ) (c₁ := c₁) (c₂ := c₂)
      hδ0.le hxa
    calc ‖approxFun a δ γ x c₁ c₂‖ ^ 2
        ≤ (B * |x - a|⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hpt 2
      _ = B ^ 2 * (|x - a|⁻¹) ^ 2 := by ring
  have huniv_ae : (Iio (a - 1) ∪ (Ioo (a - 1) (a + 1) ∪ Ioi (a + 1)) : Set ℝ) =ᵐ[volume] univ := by
    refine ae_eq_set.mpr ⟨?_, ?_⟩
    · rw [Set.sdiff_univ]; exact measure_empty
    · refine measure_mono_null (fun x hx ↦ ?_)
        ((Set.toFinite ({a - 1, a + 1} : Set ℝ)).measure_zero volume)
      simp only [Set.mem_sdiff, mem_univ, true_and, mem_union, mem_Iio, mem_Ioo, mem_Ioi,
        not_or, not_and_or, not_lt] at hx
      rcases lt_trichotomy x (a - 1) with h1 | rfl | h2
      · linarith [hx.1]
      · exact Or.inl rfl
      · rcases lt_trichotomy x (a + 1) with h3 | rfl | h4
        · rcases hx.2.1 with h | h <;> linarith
        · exact Or.inr rfl
        · linarith [hx.2.2]
  rw [← integrableOn_univ, IntegrableOn, ← Measure.restrict_congr_set huniv_ae]
  exact h_left.union (h_inner.union h_right)

private lemma inner_with_approxFunLp (g : L2Real) {a δ γ : ℝ} {c₁ c₂ : ℂ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    ⟪g, (memLp_approxFun hδ0 hδ1 (a := a) (γ := γ) (c₁ := c₁) (c₂ := c₂)).toLp
      (fun x ↦ approxFun a δ γ x c₁ c₂)⟫_ℂ =
    ∫ t in Ioc (0 : ℝ) 1, ((t : ℝ) : ℂ) ^ mellinExp δ γ *
      (∫ x : ℝ, star ((g : L2Real) x) *
        (c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x)) := by
  rw [MeasureTheory.L2.inner_def]
  have h1 : (∫ x : ℝ, ⟪(g : L2Real) x,
      ((memLp_approxFun hδ0 hδ1 (a := a) (γ := γ) (c₁ := c₁) (c₂ := c₂)).toLp
        (fun x ↦ approxFun a δ γ x c₁ c₂) : L2Real) x⟫_ℂ) =
      ∫ x : ℝ, ∫ t in Ioc (0 : ℝ) 1,
        star ((g : L2Real) x) * (((t : ℝ) : ℂ) ^ mellinExp δ γ *
          (c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x)) := by
    refine integral_congr_ae ?_
    filter_upwards [(memLp_approxFun hδ0 hδ1 (a := a) (γ := γ) (c₁ := c₁) (c₂ := c₂)).coeFn_toLp]
      with x hx
    rw [hx, RCLike.inner_apply', starRingEnd_apply, approxFun, ← integral_const_mul]
  rw [h1]
  have hfub : Integrable (Function.uncurry fun (x t : ℝ) ↦
      star ((g : L2Real) x) * (((t : ℝ) : ℂ) ^ mellinExp δ γ *
        (c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x)))
      (volume.prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    suffices hswap : Integrable (Function.uncurry fun (t x : ℝ) ↦
        star ((g : L2Real) x) * (((t : ℝ) : ℂ) ^ mellinExp δ γ *
          (c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x)))
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) from hswap.swap
    have hmeas : AEStronglyMeasurable (Function.uncurry fun (t x : ℝ) ↦
        star ((g : L2Real) x) * (((t : ℝ) : ℂ) ^ mellinExp δ γ *
          (c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x)))
        ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
      refine ((Lp.aestronglyMeasurable g).star.comp_snd).mul ?_
      have hcont : ContinuousOn (fun p : ℝ × ℝ ↦ ((p.1 : ℝ) : ℂ) ^ mellinExp δ γ *
          (c₁ * cauchyUpperFun a p.1 p.2 + c₂ * cauchyLowerFun a p.1 p.2))
          (Ioo (0 : ℝ) 1 ×ˢ univ) := by
        rintro ⟨t, x⟩ ⟨ht, _⟩
        have ht_pos : 0 < t := ht.1
        have hcp : ContinuousAt (fun p : ℝ × ℝ ↦ ((p.1 : ℝ) : ℂ) ^ mellinExp δ γ) (t, x) :=
          ContinuousAt.comp (g := fun s : ℝ ↦ ((s : ℝ) : ℂ) ^ mellinExp δ γ)
            (f := fun p : ℝ × ℝ ↦ p.1)
            (Complex.continuousAt_ofReal_cpow_const t (mellinExp δ γ) (Or.inr ht_pos.ne'))
            continuous_fst.continuousAt
        have hu : ContinuousAt (fun p : ℝ × ℝ ↦ cauchyUpperFun a p.1 p.2) (t, x) := by
          have hrew : (fun p : ℝ × ℝ ↦ cauchyUpperFun a p.1 p.2) =
              fun p : ℝ × ℝ ↦ ((p.2 : ℂ) - a + Complex.I * p.1)⁻¹ :=
            funext fun p ↦ cauchyUpperFun_apply a p.1 p.2
          rw [hrew]
          refine ContinuousAt.inv₀ ?_ fun h0 ↦ ?_
          · exact (((Complex.continuous_ofReal.comp continuous_snd).sub continuous_const).add
              (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).continuousAt
          · have him := congrArg Complex.im h0; simp at him; linarith
        have hl : ContinuousAt (fun p : ℝ × ℝ ↦ cauchyLowerFun a p.1 p.2) (t, x) := by
          have hrew : (fun p : ℝ × ℝ ↦ cauchyLowerFun a p.1 p.2) =
              fun p : ℝ × ℝ ↦ ((p.2 : ℂ) - a - Complex.I * p.1)⁻¹ :=
            funext fun p ↦ cauchyLowerFun_apply a p.1 p.2
          rw [hrew]
          refine ContinuousAt.inv₀ ?_ fun h0 ↦ ?_
          · exact (((Complex.continuous_ofReal.comp continuous_snd).sub continuous_const).sub
              (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).continuousAt
          · have him := congrArg Complex.im h0; simp at him; linarith
        exact (hcp.mul ((continuousAt_const.mul hu).add
          (continuousAt_const.mul hl))).continuousWithinAt
      have hae_set : ((Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) : Set (ℝ × ℝ)) =ᵐ[
          (volume.restrict (Ioc (0 : ℝ) 1)).prod volume]
          (Ioc (0 : ℝ) 1 ×ˢ univ) := by
        refine ae_eq_set.mpr ⟨?_, ?_⟩
        · have hemp : ((Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) \ (Ioc (0 : ℝ) 1 ×ˢ univ)) = ∅ := by
            ext ⟨t, x⟩
            simp only [Set.mem_sdiff, mem_prod, mem_Ioo, mem_univ, and_true, mem_Ioc,
              mem_empty_iff_false, iff_false]
            rintro ⟨ht, hnot⟩
            exact hnot ⟨ht.1, ht.2.le⟩
          rw [hemp]; simp
        · have hnull :
              (volume.restrict (Ioc (0 : ℝ) 1)).prod volume ({1} ×ˢ (univ : Set ℝ)) = 0 := by
            rw [Measure.prod_prod]
            simp
          refine measure_mono_null (fun p hp ↦ ?_) hnull
          simp only [Set.mem_sdiff, mem_prod, mem_Ioc, mem_univ, and_true, mem_Ioo, not_and,
            not_lt] at hp
          exact ⟨le_antisymm hp.1.2 (hp.2 hp.1.1), trivial⟩
      have hmeas_ioo : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ ((p.1 : ℝ) : ℂ) ^ mellinExp δ γ *
          (c₁ * cauchyUpperFun a p.1 p.2 + c₂ * cauchyLowerFun a p.1 p.2))
          (((volume.restrict (Ioc (0 : ℝ) 1)).prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ univ)) :=
        hcont.aestronglyMeasurable (isOpen_Ioo.prod isOpen_univ).measurableSet
      rw [Measure.restrict_congr_set hae_set,
        Measure.restrict_eq_self_of_ae_mem
          ((Measure.ae_prod_iff_ae_ae (measurableSet_Ioc.prod MeasurableSet.univ)).mpr
            ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
              Eventually.of_forall fun x ↦ ⟨ht, trivial⟩))] at hmeas_ioo
      exact hmeas_ioo
    rw [integrable_prod_iff hmeas]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht_pos : 0 < t := ht.1
      have hL2_sum : MemLp (fun x : ℝ ↦
          c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x) 2 volume :=
        ((memLp_cauchyUpperFun a t ht_pos).const_mul c₁).add
          ((memLp_cauchyLowerFun a t ht_pos).const_mul c₂)
      have hint_x : Integrable (fun x : ℝ ↦ star ((g : L2Real) x) *
          (c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x)) volume :=
        (Lp.memLp g).star.integrable_mul hL2_sum
      exact (hint_x.const_mul (((t : ℝ) : ℂ) ^ mellinExp δ γ)).congr (.of_forall fun x ↦ by
        dsimp only [Function.uncurry]; ring)
    · have hint_t : IntegrableOn (fun t : ℝ ↦
          ((‖c₁‖ + ‖c₂‖) * ((‖g‖ ^ 2 + Real.pi) / 2)) * t ^ (-1 + δ)) (Ioc (0 : ℝ) 1) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _
      refine hint_t.mono' ?_ ?_
      · have hmk_meas := hmeas.norm.stronglyMeasurable_mk.integral_prod_right' (ν := volume)
        refine hmk_meas.aestronglyMeasurable.restrict.congr ?_
        filter_upwards [Measure.ae_ae_of_ae_prod (μ := volume.restrict (Ioc (0 : ℝ) 1))
          (ν := volume) hmeas.norm.ae_eq_mk] with t ht
        exact integral_congr_ae (ht.mono fun y hy ↦ hy.symm)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have ht_pos : 0 < t := ht.1
        dsimp only [Function.uncurry]
        have hnorm_eq : ‖∫ y : ℝ, ‖star ((g : L2Real) y) * (((t : ℝ) : ℂ) ^ mellinExp δ γ *
            (c₁ * cauchyUpperFun a t y + c₂ * cauchyLowerFun a t y))‖‖ =
            ∫ y : ℝ, ‖star ((g : L2Real) y) * (((t : ℝ) : ℂ) ^ mellinExp δ γ *
              (c₁ * cauchyUpperFun a t y + c₂ * cauchyLowerFun a t y))‖ :=
          Real.norm_of_nonneg (integral_nonneg fun y : ℝ ↦
            norm_nonneg (star ((g : L2Real) y) * (((t : ℝ) : ℂ) ^ mellinExp δ γ *
              (c₁ * cauchyUpperFun a t y + c₂ * cauchyLowerFun a t y))))
        rw [hnorm_eq]
        have hdom_x : Integrable (fun x : ℝ ↦
            ((‖c₁‖ + ‖c₂‖) * t ^ (-1 + δ)) *
              ((‖(g : L2Real) x‖ ^ 2 + t * ((x - a) ^ 2 + t ^ 2)⁻¹) / 2)) volume := by
          have hg2 : Integrable (fun x : ℝ ↦ ‖(g : L2Real) x‖ ^ 2) volume :=
            (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
          exact ((hg2.add ((integrable_inv_sub_sq_add_sq a t ht_pos).const_mul t)).div_const
            2).const_mul _
        have hg_norm : ∫ x : ℝ, ‖(g : L2Real) x‖ ^ 2 = ‖g‖ ^ 2 := by
          have h1 : ⟪g, g⟫_ℂ = ((∫ x : ℝ, ‖(g : L2Real) x‖ ^ 2 : ℝ) : ℂ) := by
            rw [MeasureTheory.L2.inner_def]
            have hpt : (fun x : ℝ ↦ ⟪(g : L2Real) x, (g : L2Real) x⟫_ℂ) =
                fun x : ℝ ↦ ((‖(g : L2Real) x‖ ^ 2 : ℝ) : ℂ) :=
              funext fun x ↦ by
                rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) ((g : L2Real) x), Complex.ofReal_pow]
                rfl
            rw [hpt, integral_complex_ofReal]
          have h2 : ⟪g, g⟫_ℂ = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) g, Complex.ofReal_pow]
            rfl
          exact Complex.ofReal_injective (h1.symm.trans h2)
        have hle_x : (∫ x : ℝ, ‖star ((g : L2Real) x) * (((t : ℝ) : ℂ) ^ mellinExp δ γ *
              (c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x))‖) ≤
            ∫ x : ℝ, ((‖c₁‖ + ‖c₂‖) * t ^ (-1 + δ)) *
              ((‖(g : L2Real) x‖ ^ 2 + t * ((x - a) ^ 2 + t ^ 2)⁻¹) / 2) :=
          integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) hdom_x ?_
        · rw [integral_const_mul, integral_div, integral_add
            ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g))
            ((integrable_inv_sub_sq_add_sq a t ht_pos).const_mul t),
            integral_const_mul, integral_inv_sub_sq_add_sq a t ht_pos,
            hg_norm, mul_div_cancel₀ _ ht_pos.ne'] at hle_x
          calc ∫ x : ℝ, ‖star ((g : L2Real) x) * (((t : ℝ) : ℂ) ^ mellinExp δ γ *
                  (c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x))‖
              ≤ (‖c₁‖ + ‖c₂‖) * t ^ (-1 + δ) * ((‖g‖ ^ 2 + Real.pi) / 2) := hle_x
            _ = (‖c₁‖ + ‖c₂‖) * ((‖g‖ ^ 2 + Real.pi) / 2) * t ^ (-1 + δ) := by ring
        · filter_upwards with x
          have hcp : ‖((t : ℝ) : ℂ) ^ mellinExp δ γ‖ = t ^ (-1 / 2 + δ) := by
            rw [Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
            have hre : (mellinExp δ γ).re = -1 / 2 + δ := by simp [mellinExp_def]
            rw [hre]
          have hsq_u : ‖cauchyUpperFun a t x‖ = ((x - a) ^ 2 + t ^ 2) ^ (-1 / 2 : ℝ) := by
            have h1 := norm_sq_cauchyUpperFun a t x
            have h2 := congrArg Real.sqrt h1
            rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow,
              ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity)] at h2
            simpa [neg_div] using h2
          have hsq_l : ‖cauchyLowerFun a t x‖ = ((x - a) ^ 2 + t ^ 2) ^ (-1 / 2 : ℝ) := by
            have h1 := norm_sq_cauchyLowerFun a t x
            have h2 := congrArg Real.sqrt h1
            rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_eq_rpow,
              ← Real.rpow_neg_one, ← Real.rpow_mul (by positivity)] at h2
            simpa [neg_div] using h2
          have hsum_ul : ‖c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x‖ ≤
              (‖c₁‖ + ‖c₂‖) * ((x - a) ^ 2 + t ^ 2) ^ (-1 / 2 : ℝ) := by
            calc ‖c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x‖
                ≤ ‖c₁‖ * ‖cauchyUpperFun a t x‖ + ‖c₂‖ * ‖cauchyLowerFun a t x‖ :=
                  (norm_add_le _ _).trans (by rw [norm_mul, norm_mul])
              _ = (‖c₁‖ + ‖c₂‖) * ((x - a) ^ 2 + t ^ 2) ^ (-1 / 2 : ℝ) := by
                  rw [hsq_u, hsq_l]; ring
          have hamgm : ‖(g : L2Real) x‖ * ((x - a) ^ 2 + t ^ 2) ^ (-1 / 2 : ℝ) ≤
              t ^ (-1 / 2 : ℝ) * ((‖(g : L2Real) x‖ ^ 2 + t * ((x - a) ^ 2 + t ^ 2)⁻¹) / 2) := by
            have h2ab := two_mul_le_add_sq (‖(g : L2Real) x‖)
              (t ^ (1 / 2 : ℝ) * ((x - a) ^ 2 + t ^ 2) ^ (-1 / 2 : ℝ))
            have hsq_rhs : (t ^ (1 / 2 : ℝ) * ((x - a) ^ 2 + t ^ 2) ^ (-1 / 2 : ℝ)) ^ 2 =
                t * ((x - a) ^ 2 + t ^ 2)⁻¹ := by
              rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le,
                ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
              norm_num
              exact Or.inl (Real.rpow_neg_one _)
            rw [hsq_rhs] at h2ab
            have hcancel : t ^ (-1 / 2 : ℝ) * t ^ (1 / 2 : ℝ) = 1 := by
              rw [← Real.rpow_add ht_pos]
              norm_num
            calc ‖(g : L2Real) x‖ * ((x - a) ^ 2 + t ^ 2) ^ (-1 / 2 : ℝ)
                = t ^ (-1 / 2 : ℝ) *
                    (‖(g : L2Real) x‖ *
                      (t ^ (1 / 2 : ℝ) * ((x - a) ^ 2 + t ^ 2) ^ (-1 / 2 : ℝ))) := by
                  calc ‖(g : L2Real) x‖ * ((x - a) ^ 2 + t ^ 2) ^ (-1 / 2 : ℝ)
                      = (t ^ (-1 / 2 : ℝ) * t ^ (1 / 2 : ℝ)) *
                          (‖(g : L2Real) x‖ * ((x - a) ^ 2 + t ^ 2) ^ (-1 / 2 : ℝ)) := by
                        rw [hcancel, one_mul]
                    _ = t ^ (-1 / 2 : ℝ) *
                          (‖(g : L2Real) x‖ *
                            (t ^ (1 / 2 : ℝ) * ((x - a) ^ 2 + t ^ 2) ^ (-1 / 2 : ℝ))) := by
                        ring
              _ ≤ t ^ (-1 / 2 : ℝ) *
                    ((‖(g : L2Real) x‖ ^ 2 + t * ((x - a) ^ 2 + t ^ 2)⁻¹) / 2) := by
                  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg ht_pos.le _)
                  linarith
          have ht_exp : t ^ (-1 / 2 + δ) * t ^ (-1 / 2 : ℝ) = t ^ (-1 + δ) := by
            rw [← Real.rpow_add ht_pos]; congr 1; ring
          calc ‖star ((g : L2Real) x) * (((t : ℝ) : ℂ) ^ mellinExp δ γ *
                  (c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x))‖
              = ‖(g : L2Real) x‖ * (‖((t : ℝ) : ℂ) ^ mellinExp δ γ‖ *
                  ‖c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x‖) := by
                rw [norm_mul, norm_mul, norm_star]
            _ ≤ ‖(g : L2Real) x‖ * (t ^ (-1 / 2 + δ) *
                  ((‖c₁‖ + ‖c₂‖) * ((x - a) ^ 2 + t ^ 2) ^ (-1 / 2 : ℝ))) := by
                rw [hcp]
                exact mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hsum_ul (Real.rpow_nonneg ht_pos.le _))
                  (norm_nonneg _)
            _ = (‖c₁‖ + ‖c₂‖) * t ^ (-1 / 2 + δ) *
                  (‖(g : L2Real) x‖ * ((x - a) ^ 2 + t ^ 2) ^ (-1 / 2 : ℝ)) := by ring
            _ ≤ (‖c₁‖ + ‖c₂‖) * t ^ (-1 / 2 + δ) *
                  (t ^ (-1 / 2 : ℝ) * ((‖(g : L2Real) x‖ ^ 2 + t * ((x - a) ^ 2 + t ^ 2)⁻¹) / 2)) :=
                mul_le_mul_of_nonneg_left hamgm (by positivity)
            _ = (‖c₁‖ + ‖c₂‖) * t ^ (-1 + δ) *
                  ((‖(g : L2Real) x‖ ^ 2 + t * ((x - a) ^ 2 + t ^ 2)⁻¹) / 2) := by
                rw [← ht_exp]; ring
  rw [MeasureTheory.integral_integral_swap hfub]
  refine setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  ring

theorem wholeLineHilbertOp_approxFunLp {a δ γ : ℝ} {c₁ c₂ : ℂ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    wholeLineHilbertOp
      ((memLp_approxFun hδ0 hδ1 (a := a) (γ := γ) (c₁ := c₁) (c₂ := c₂)).toLp
        (fun x ↦ approxFun a δ γ x c₁ c₂)) =
      (memLp_approxFun hδ0 hδ1 (a := a) (γ := γ) (c₁ := c₁) (c₂ := -c₂)).toLp
        (fun x ↦ approxFun a δ γ x c₁ (-c₂)) := by
  refine ext_inner_left ℂ fun g ↦ ?_
  have hsym0 := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    isSelfAdjoint_wholeLineHilbertOp g
    ((memLp_approxFun hδ0 hδ1 (a := a) (γ := γ) (c₁ := c₁) (c₂ := c₂)).toLp
      (fun x ↦ approxFun a δ γ x c₁ c₂))
  refine hsym0.symm.trans ?_
  change ⟪wholeLineHilbertOp g,
    (memLp_approxFun hδ0 hδ1 (a := a) (γ := γ) (c₁ := c₁) (c₂ := c₂)).toLp
      (fun x ↦ approxFun a δ γ x c₁ c₂)⟫_ℂ = _
  rw [inner_with_approxFunLp (wholeLineHilbertOp g) hδ0 hδ1,
    inner_with_approxFunLp g hδ0 hδ1]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  congr 1
  set U := (memLp_cauchyUpperFun a t ht.1).toLp (cauchyUpperFun a t)
  set L := (memLp_cauchyLowerFun a t ht.1).toLp (cauchyLowerFun a t)
  have hint_u : Integrable (fun x : ℝ ↦ star ((wholeLineHilbertOp g : L2Real) x) *
      cauchyUpperFun a t x) volume :=
    (Lp.memLp (wholeLineHilbertOp g)).star.integrable_mul (memLp_cauchyUpperFun a t ht.1)
  have hint_l : Integrable (fun x : ℝ ↦ star ((wholeLineHilbertOp g : L2Real) x) *
      cauchyLowerFun a t x) volume :=
    (Lp.memLp (wholeLineHilbertOp g)).star.integrable_mul (memLp_cauchyLowerFun a t ht.1)
  have hint_ug : Integrable (fun x : ℝ ↦ star ((g : L2Real) x) *
      cauchyUpperFun a t x) volume :=
    (Lp.memLp g).star.integrable_mul (memLp_cauchyUpperFun a t ht.1)
  have hint_lg : Integrable (fun x : ℝ ↦ star ((g : L2Real) x) *
      cauchyLowerFun a t x) volume :=
    (Lp.memLp g).star.integrable_mul (memLp_cauchyLowerFun a t ht.1)
  have h1 : (∫ x : ℝ, star ((wholeLineHilbertOp g : L2Real) x) *
      (c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x)) =
      c₁ * ⟪wholeLineHilbertOp g, U⟫_ℂ + c₂ * ⟪wholeLineHilbertOp g, L⟫_ℂ := by
    have hrew : (fun x : ℝ ↦ star ((wholeLineHilbertOp g : L2Real) x) *
        (c₁ * cauchyUpperFun a t x + c₂ * cauchyLowerFun a t x)) =
        fun x : ℝ ↦ c₁ * (star ((wholeLineHilbertOp g : L2Real) x) * cauchyUpperFun a t x) +
          c₂ * (star ((wholeLineHilbertOp g : L2Real) x) * cauchyLowerFun a t x) := by
      ext x; ring
    rw [hrew, integral_add (hint_u.const_mul c₁) (hint_l.const_mul c₂),
      integral_const_mul, integral_const_mul]
    congr 2
    · rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_cauchyUpperFun a t ht.1).coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply', starRingEnd_apply]
    · rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_cauchyLowerFun a t ht.1).coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply', starRingEnd_apply]
  have h2 : (∫ x : ℝ, star ((g : L2Real) x) *
      (c₁ * cauchyUpperFun a t x + (-c₂) * cauchyLowerFun a t x)) =
      c₁ * ⟪g, U⟫_ℂ + (-c₂) * ⟪g, L⟫_ℂ := by
    have hrew : (fun x : ℝ ↦ star ((g : L2Real) x) *
        (c₁ * cauchyUpperFun a t x + (-c₂) * cauchyLowerFun a t x)) =
        fun x : ℝ ↦ c₁ * (star ((g : L2Real) x) * cauchyUpperFun a t x) +
          (-c₂) * (star ((g : L2Real) x) * cauchyLowerFun a t x) := by
      ext x; ring
    rw [hrew, integral_add (hint_ug.const_mul c₁) (hint_lg.const_mul (-c₂)),
      integral_const_mul, integral_const_mul]
    congr 2
    · rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_cauchyUpperFun a t ht.1).coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply', starRingEnd_apply]
    · rw [MeasureTheory.L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_cauchyLowerFun a t ht.1).coeFn_toLp] with x hx
      rw [hx, RCLike.inner_apply', starRingEnd_apply]
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp isSelfAdjoint_wholeLineHilbertOp
  have hsymU : ⟪wholeLineHilbertOp g, U⟫_ℂ = ⟪g, wholeLineHilbertOp U⟫_ℂ := hsym g U
  have hsymL : ⟪wholeLineHilbertOp g, L⟫_ℂ = ⟪g, wholeLineHilbertOp L⟫_ℂ := hsym g L
  rw [h1, h2, hsymU, hsymL, wholeLineHilbertOp_cauchyUpperLp a t ht.1,
    wholeLineHilbertOp_cauchyLowerLp a t ht.1, inner_neg_right]
  ring

theorem l2_norm_sq_eq_integral {μ : Measure ℝ} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2 ∂μ := by
  have h1 : (⟪f, f⟫_ℂ : ℂ) = ((‖f‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : (⟪f, f⟫_ℂ : ℂ) = ((∫ x : ℝ, ‖(f : ℝ → ℂ) x‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    rw [MeasureTheory.L2.inner_def]
    have hcongr : (∫ x : ℝ, ⟪(f : ℝ → ℂ) x, (f : ℝ → ℂ) x⟫_ℂ ∂μ) =
        ∫ x : ℝ, ((‖(f : ℝ → ℂ) x‖ ^ 2 : ℝ) : ℂ) ∂μ := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hcongr]
    exact integral_ofReal (𝕜 := ℂ) (f := fun x : ℝ ↦ ‖(f : ℝ → ℂ) x‖ ^ 2)
  exact Complex.ofReal_injective (h1.symm.trans h2)

end Papers.arxiv_2303_13693
