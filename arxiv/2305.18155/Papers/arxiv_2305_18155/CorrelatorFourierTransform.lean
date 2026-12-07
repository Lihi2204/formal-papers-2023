module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov, "Dynamical
   symmetries in the non-equilibrium dynamics of the directed spherical model", arXiv:2305.18155
   (v2), https://arxiv.org/abs/2305.18155v2, DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.ResponseFourierInversion
import PaperLib.Analysis.FractionalCalculus.PrabhakarKernel
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Distributional Fourier Transform of $|q_1|^\alpha$ (`arXiv:2305.18155v2`, Sec. 3.2)

Formalization of the direct-space distributional Fourier transform of $|q_1|^\alpha$ for
$-1 < \alpha < 0$ and normalization constant $C_{(0)}$ from Section 3 (`sec:reponse-corr`,
L574–580) of Henkel and Stoimenov, *Dynamical symmetries in the non-equilibrium dynamics of the
directed spherical model* (`arXiv:2305.18155v2`, *Nucl. Phys. B* **997**, 116379 (2023)).

All declarations live strictly in `namespace Papers.arxiv_2305_18155`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Filter MeasureTheory Set
open scoped Topology FourierTransform RealInnerProductSpace SchwartzMap

section CorrelatorFourierDistribution

/-- Direct-space normalization constant
$C_{(0)} = -\frac{c_\alpha}{\pi g_\infty} \Gamma(\alpha + 1) \sin(\alpha\pi/2)$
for the initial-noise correlator (L577–579). -/
def corrInitDirectNormConst (α cAlpha gInf : ℝ) : ℝ :=
  cAlpha / (2 * Real.pi * gInf) * (-2 * Real.Gamma (α + 1) * Real.sin (α * Real.pi / 2))

theorem corrInitDirectNormConst_def (α cAlpha gInf : ℝ) :
    corrInitDirectNormConst α cAlpha gInf =
      cAlpha / (2 * Real.pi * gInf) * (-2 * Real.Gamma (α + 1) * Real.sin (α * Real.pi / 2)) := by
  unfold corrInitDirectNormConst; rfl

/-- Positivity $C_{(0)} > 0$ for $-1 < \alpha < 0$, $c_\alpha > 0$, and $g_\infty > 0$. -/
theorem corrInitDirectNormConst_pos {α cAlpha gInf : ℝ} (hα1 : -1 < α) (hα0 : α < 0)
    (hc : 0 < cAlpha) (hg : 0 < gInf) : 0 < corrInitDirectNormConst α cAlpha gInf := by
  rw [corrInitDirectNormConst_def]
  have hsin : Real.sin (α * Real.pi / 2) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hgam : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hfac : 0 < -2 * Real.Gamma (α + 1) * Real.sin (α * Real.pi / 2) := by
    nlinarith
  exact mul_pos (div_pos hc (by positivity)) hfac

/-- Exact Gamma-ratio evaluation of $C_{(0)}$ when
$c_\alpha = \Gamma(1+\alpha/2)^2 / \Gamma(1+\alpha)$:
$C_{(0)} = \Gamma(1 + \alpha/2) / (g_\infty \Gamma(-\alpha/2))$ (L577–579, eq. (A.5)). -/
theorem corrInitDirectNormConst_eq_gamma_ratio {α gInf : ℝ} (hα1 : -1 < α) (hα0 : α < 0)
    (hg : 0 < gInf) :
    corrInitDirectNormConst α (kummerInitCoeff α) gInf =
      Real.Gamma (1 + α / 2) / (gInf * Real.Gamma (-α / 2)) := by
  rw [corrInitDirectNormConst_def, kummerInitCoeff_def]
  have href := Real.Gamma_mul_Gamma_one_sub (-α / 2)
  rw [show 1 - -α / 2 = 1 + α / 2 by ring,
    show Real.pi * (-α / 2) = -(α * Real.pi / 2) by ring, Real.sin_neg] at href
  have hsin : Real.sin (α * Real.pi / 2) < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  have hg1 : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hg2 : 0 < Real.Gamma (1 + α / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hg3 : 0 < Real.Gamma (-α / 2) := Real.Gamma_pos_of_pos (by linarith)
  rw [show (1 + α : ℝ) = α + 1 by ring]
  rw [show (Real.Gamma (1 + α / 2) ^ 2 / Real.Gamma (α + 1)) / (2 * Real.pi * gInf) *
        (-2 * Real.Gamma (α + 1) * Real.sin (α * Real.pi / 2)) =
      Real.Gamma (1 + α / 2) ^ 2 * (-Real.sin (α * Real.pi / 2)) / (Real.pi * gInf) by
    field_simp [hg.ne', hg1.ne', Real.pi_ne_zero]]
  rw [div_eq_div_iff (mul_ne_zero Real.pi_ne_zero hg.ne') (mul_ne_zero hg.ne' hg3.ne')]
  have href' : Real.Gamma (-α / 2) * Real.Gamma (1 + α / 2) * (-Real.sin (α * Real.pi / 2)) =
      Real.pi := by
    rw [href, div_mul_cancel₀ _ (neg_ne_zero.mpr hsin.ne)]
  calc Real.Gamma (1 + α / 2) ^ 2 * (-Real.sin (α * Real.pi / 2)) * (gInf * Real.Gamma (-α / 2))
    _ = Real.Gamma (1 + α / 2) * gInf *
          (Real.Gamma (-α / 2) * Real.Gamma (1 + α / 2) * (-Real.sin (α * Real.pi / 2))) := by
        ring
    _ = Real.Gamma (1 + α / 2) * (Real.pi * gInf) := by rw [href']; ring

private lemma integrable_abs_rpow_Icc {β : ℝ} (hβ : -1 < β) :
    IntegrableOn (fun t : ℝ => |t| ^ β) (Set.Icc (-1) 1) := by
  have hp : IntervalIntegrable (fun t : ℝ => t ^ β) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hβ
  have hpos : IntegrableOn (fun t : ℝ => |t| ^ β) (Set.Ioc 0 1) :=
    (hp.1).congr_fun (fun t ht => by rw [abs_of_pos ht.1]) measurableSet_Ioc
  have hneg : IntegrableOn (fun t : ℝ => |t| ^ β) (Set.Ioc (-1) 0) := by
    have hp' : IntervalIntegrable (fun t : ℝ => (-t) ^ β) volume (-1) 0 := by
      have h := (hp.comp_sub_left 0).symm
      simpa using h
    refine (hp'.1).congr_fun (fun t ht => by rw [abs_of_nonpos ht.2]) measurableSet_Ioc
  rw [integrableOn_Icc_iff_integrableOn_Ioc,
    ← Set.Ioc_union_Ioc_eq_Ioc (by norm_num : (-1 : ℝ) ≤ 0) zero_le_one]
  exact hneg.union hpos

private lemma integrable_abs_rpow_mul_norm_schwartz {β : ℝ} (hβ1 : -1 < β) (hβ0 : β < 0)
    (ψ : 𝓢(ℝ, ℂ)) : Integrable (fun t : ℝ => |t| ^ β * ‖ψ t‖) := by
  obtain ⟨C, _, hC⟩ := ψ.decay 0 0
  have hC0 : ∀ t : ℝ, ‖ψ t‖ ≤ C := fun t => by simpa using hC t
  have hmeas : AEStronglyMeasurable (fun t : ℝ => |t| ^ β * ‖ψ t‖) volume :=
    Measurable.aestronglyMeasurable
      ((continuous_abs.measurable.pow_const β).mul ψ.continuous.norm.measurable)
  have h1 : IntegrableOn (fun t : ℝ => |t| ^ β * ‖ψ t‖) (Set.Icc (-1) 1) :=
    ((integrable_abs_rpow_Icc hβ1).const_mul C).mono' hmeas.restrict
      (ae_restrict_of_forall_mem measurableSet_Icc fun t _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg t) _)
          (norm_nonneg _)), mul_comm C]
        exact mul_le_mul_of_nonneg_left (hC0 t) (Real.rpow_nonneg (abs_nonneg t) _))
  have h2 : IntegrableOn (fun t : ℝ => |t| ^ β * ‖ψ t‖) (Set.Icc (-1) 1)ᶜ :=
    ψ.integrable.norm.integrableOn.mono' hmeas.restrict
      (ae_restrict_of_forall_mem measurableSet_Icc.compl fun t ht => by
        have hgt : 1 < |t| := by
          by_contra hle; push Not at hle; exact ht (abs_le.mp hle)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (abs_nonneg t) _)
          (norm_nonneg _))]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos hgt.le hβ0.le))
  rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-1 : ℝ) 1)]
  exact h1.union h2

private lemma integrable_exp_neg_mul_abs_rpow {α ε : ℝ} (hα1 : -1 < α) (hε : 0 < ε) :
    Integrable (fun q : ℝ => Real.exp (-ε * |q|) * |q| ^ α) := by
  have hIoi_c := Complex.integrableOn_cexp_neg_mul_cpow_Ioi
    (μ := ((α + 1 : ℝ) : ℂ)) (s := (ε : ℂ)) (by simpa using by linarith : 0 < ((α + 1 : ℝ) : ℂ).re)
    (by simpa using hε)
  have hIoi : IntegrableOn (fun q : ℝ => Real.exp (-ε * |q|) * |q| ^ α) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun hIoi_c.norm (fun q (hq : 0 < q) => ?_) measurableSet_Ioi
    rw [norm_mul, Complex.norm_exp, show (-(ε : ℂ) * (q : ℂ)).re = -ε * q by simp,
      Complex.norm_cpow_eq_rpow_re_of_pos hq, Complex.sub_re, Complex.ofReal_re,
      Complex.one_re, add_sub_cancel_right, abs_of_pos hq]
  have hIio : IntegrableOn (fun q : ℝ => Real.exp (-ε * |q|) * |q| ^ α) (Set.Iio 0) := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ioi 0)
      (f := fun q : ℝ => Real.exp (-ε * |q|) * |q| ^ α) |>.mpr hIoi
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext q; simp
    rw [hpre] at hcomp
    exact hcomp.congr_fun (fun q _ => by simp [abs_neg]) measurableSet_Iio
  have hIic : IntegrableOn (fun q : ℝ => Real.exp (-ε * |q|) * |q| ^ α) (Set.Iic 0) :=
    hIio.congr_set_ae Iio_ae_eq_Iic.symm
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi]
  exact hIic.union hIoi

private lemma integral_exp_neg_abs_rpow_mul_cexp {α ε x : ℝ} (hα1 : -1 < α) (hε : 0 < ε) :
    (∫ q₁ : ℝ, ((Real.exp (-ε * |q₁|) * |q₁| ^ α : ℝ) : ℂ) *
        Complex.exp (Complex.I * (q₁ : ℂ) * (x : ℂ))) =
      ((Real.Gamma (α + 1) : ℝ) : ℂ) *
        ((((ε : ℂ) - Complex.I * (x : ℂ)) ^ (-((α + 1 : ℝ) : ℂ))) +
          (((ε : ℂ) + Complex.I * (x : ℂ)) ^ (-((α + 1 : ℝ) : ℂ)))) := by
  have hint : Integrable (fun q₁ : ℝ => ((Real.exp (-ε * |q₁|) * |q₁| ^ α : ℝ) : ℂ) *
        Complex.exp (Complex.I * (q₁ : ℂ) * (x : ℂ))) := by
    refine (integrable_exp_neg_mul_abs_rpow hα1 hε).mono' ?_ ?_
    · exact Measurable.aestronglyMeasurable ((Complex.continuous_ofReal.measurable.comp
        ((Real.continuous_exp.measurable.comp (continuous_const.mul continuous_abs).measurable).mul
          (continuous_abs.measurable.pow_const α))).mul
        (Complex.continuous_exp.measurable.comp (by fun_prop : Continuous fun q₁ : ℝ =>
          Complex.I * (q₁ : ℂ) * (x : ℂ)).measurable))
    · refine Eventually.of_forall fun q₁ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _)),
        show Complex.I * (q₁ : ℂ) * (x : ℂ) = ((q₁ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsplit : (∫ q₁ : ℝ, ((Real.exp (-ε * |q₁|) * |q₁| ^ α : ℝ) : ℂ) *
        Complex.exp (Complex.I * (q₁ : ℂ) * (x : ℂ))) =
      (∫ q₁ in Set.Iio (0 : ℝ), ((Real.exp (-ε * |q₁|) * |q₁| ^ α : ℝ) : ℂ) *
        Complex.exp (Complex.I * (q₁ : ℂ) * (x : ℂ))) +
      (∫ q₁ in Set.Ioi (0 : ℝ), ((Real.exp (-ε * |q₁|) * |q₁| ^ α : ℝ) : ℂ) *
        Complex.exp (Complex.I * (q₁ : ℂ) * (x : ℂ))) := by
    rw [← integral_add_compl measurableSet_Ioi hint, add_comm]
    congr 1
    rw [Set.compl_Ioi, integral_Iic_eq_integral_Iio]
  have hpos := Complex.integral_cexp_neg_mul_cpow_Ioi (μ := ((α + 1 : ℝ) : ℂ))
    (s := (ε : ℂ) - Complex.I * (x : ℂ)) (by simpa using by linarith : 0 < ((α + 1 : ℝ) : ℂ).re)
    (by simp [hε])
  have hneg := Complex.integral_cexp_neg_mul_cpow_Ioi (μ := ((α + 1 : ℝ) : ℂ))
    (s := (ε : ℂ) + Complex.I * (x : ℂ)) (by simpa using by linarith : 0 < ((α + 1 : ℝ) : ℂ).re)
    (by simp [hε])
  have hIoi_eq : (∫ q₁ in Set.Ioi (0 : ℝ), ((Real.exp (-ε * |q₁|) * |q₁| ^ α : ℝ) : ℂ) *
        Complex.exp (Complex.I * (q₁ : ℂ) * (x : ℂ))) =
      Complex.Gamma ((α + 1 : ℝ) : ℂ) *
        ((ε : ℂ) - Complex.I * (x : ℂ)) ^ (-((α + 1 : ℝ) : ℂ)) := by
    rw [← hpos]
    refine setIntegral_congr_fun measurableSet_Ioi fun q₁ (hq : 0 < q₁) => ?_
    rw [abs_of_pos hq, Complex.ofReal_mul, Complex.ofReal_exp,
      show ((α + 1 : ℝ) : ℂ) - 1 = (α : ℂ) by push_cast; ring, ← Complex.ofReal_cpow hq.le,
      mul_assoc _ _ (Complex.exp _), mul_comm _ (Complex.exp _), ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  have hIio_eq : (∫ q₁ in Set.Iio (0 : ℝ), ((Real.exp (-ε * |q₁|) * |q₁| ^ α : ℝ) : ℂ) *
        Complex.exp (Complex.I * (q₁ : ℂ) * (x : ℂ))) =
      Complex.Gamma ((α + 1 : ℝ) : ℂ) *
        ((ε : ℂ) + Complex.I * (x : ℂ)) ^ (-((α + 1 : ℝ) : ℂ)) := by
    let g : ℝ → ℂ := fun u =>
      Complex.exp (-((ε : ℂ) + Complex.I * (x : ℂ)) * (u : ℂ)) *
        (u : ℂ) ^ (((α + 1 : ℝ) : ℂ) - 1)
    have hm := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding g (Set.Ioi 0)
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by ext q; simp
    rw [hpre] at hm
    have hcongr : (∫ q₁ in Set.Iio (0 : ℝ), ((Real.exp (-ε * |q₁|) * |q₁| ^ α : ℝ) : ℂ) *
        Complex.exp (Complex.I * (q₁ : ℂ) * (x : ℂ))) =
        ∫ q₁ in Set.Iio (0 : ℝ), g (-q₁) := by
      refine setIntegral_congr_fun measurableSet_Iio fun q₁ (hq : q₁ < 0) => ?_
      dsimp only [g]
      have hqp : 0 < -q₁ := neg_pos.mpr hq
      rw [abs_of_neg hq, Complex.ofReal_mul, Complex.ofReal_exp,
        show ((α + 1 : ℝ) : ℂ) - 1 = (α : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hqp.le, mul_assoc _ _ (Complex.exp _), mul_comm _ (Complex.exp _),
        ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hcongr, hm]; exact hneg
  rw [hsplit, hIio_eq, hIoi_eq, Complex.Gamma_ofReal, add_comm]
  ring

private lemma cpow_ofReal_mul_unit {α r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ≠ 0) :
    ((r : ℂ) * w) ^ (-((α + 1 : ℝ) : ℂ)) =
      ((r ^ (-α - 1) : ℝ) : ℂ) * w ^ (-((α + 1 : ℝ) : ℂ)) := by
  have hrw : (r : ℂ) * w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hw
  rw [Complex.cpow_def_of_ne_zero hrw, Complex.cpow_def_of_ne_zero hw,
    Complex.log_ofReal_mul hr hw, add_mul, Complex.exp_add,
    show (↑(Real.log r) : ℂ) * -((α + 1 : ℝ) : ℂ) = ((Real.log r * (-α - 1) : ℝ) : ℂ) by
      push_cast; ring,
    ← Complex.ofReal_exp, ← Real.rpow_def_of_pos hr]

private lemma cpow_neg_I_add_I_eq {α x : ℝ} (hx : x ≠ 0) :
    ((-Complex.I * (x : ℂ)) ^ (-((α + 1 : ℝ) : ℂ)) +
        (Complex.I * (x : ℂ)) ^ (-((α + 1 : ℝ) : ℂ))) =
      (((-2 * Real.sin (α * Real.pi / 2)) * |x| ^ (-α - 1) : ℝ) : ℂ) := by
  have hsum_I : Complex.I ^ (-((α + 1 : ℝ) : ℂ)) + (-Complex.I) ^ (-((α + 1 : ℝ) : ℂ)) =
      ((-2 * Real.sin (α * Real.pi / 2) : ℝ) : ℂ) := by
    rw [Complex.cpow_def_of_ne_zero Complex.I_ne_zero,
      Complex.cpow_def_of_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero),
      Complex.log_I, Complex.log_neg_I,
      show (↑Real.pi / 2 * Complex.I) * -((α + 1 : ℝ) : ℂ) =
        ((-(α + 1) * Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show -(↑Real.pi / 2) * Complex.I * -((α + 1 : ℝ) : ℂ) =
        (((α + 1) * Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin]
    have hcos_neg : Real.cos (-(α + 1) * Real.pi / 2) = Real.cos ((α + 1) * Real.pi / 2) := by
      rw [← Real.cos_neg]; congr 1; ring
    have hsin_neg : Real.sin (-(α + 1) * Real.pi / 2) = -Real.sin ((α + 1) * Real.pi / 2) := by
      rw [← Real.sin_neg]; congr 1; ring
    rw [hcos_neg, hsin_neg]
    have htrig : Real.cos ((α + 1) * Real.pi / 2) = -Real.sin (α * Real.pi / 2) := by
      rw [show (α + 1) * Real.pi / 2 = α * Real.pi / 2 + Real.pi / 2 by ring]
      exact Real.cos_add_pi_div_two _
    rw [htrig]; push_cast; ring
  rcases lt_trichotomy x 0 with hxlt | rfl | hxgt
  · have hpos : 0 < -x := neg_pos.mpr hxlt
    rw [abs_of_neg hxlt,
      show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      show Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * (-Complex.I) by push_cast; ring,
      cpow_ofReal_mul_unit hpos Complex.I_ne_zero,
      cpow_ofReal_mul_unit hpos (neg_ne_zero.mpr Complex.I_ne_zero),
      ← mul_add, hsum_I, ← Complex.ofReal_mul, mul_comm]
  · exact absurd rfl hx
  · rw [abs_of_pos hxgt,
      show -Complex.I * (x : ℂ) = (x : ℂ) * (-Complex.I) by ring,
      show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring,
      cpow_ofReal_mul_unit hxgt (neg_ne_zero.mpr Complex.I_ne_zero),
      cpow_ofReal_mul_unit hxgt Complex.I_ne_zero,
      ← mul_add, add_comm ((-Complex.I) ^ _), hsum_I, ← Complex.ofReal_mul, mul_comm]

/-- Distributional Fourier transform of $|q_1|^\alpha$ for $-1 < \alpha < 0$ paired against any
Schwartz test function $\varphi \in \mathcal{S}(\mathbb{R}, \mathbb{C})$ (L574–580). -/
theorem schwartz_rpow_abs_fourier_pairing {α : ℝ} (hα1 : -1 < α) (hα0 : α < 0) (φ : 𝓢(ℝ, ℂ)) :
    ∫ q₁ : ℝ, ((|q₁| ^ α : ℝ) : ℂ) * (∫ x : ℝ, Complex.exp (Complex.I * q₁ * x) * φ x) =
      ((-2 * Real.Gamma (α + 1) * Real.sin (α * Real.pi / 2) : ℝ) : ℂ) *
        ∫ x : ℝ, ((|x| ^ (-α - 1) : ℝ) : ℂ) * φ x := by
  let χ : 𝓢(ℝ, ℂ) := 𝓕⁻ φ
  have hinner : ∀ q₁ : ℝ,
      (∫ x : ℝ, Complex.exp (Complex.I * (q₁ : ℂ) * (x : ℂ)) * φ x) =
        χ ((2 * Real.pi)⁻¹ * q₁) := fun q₁ => by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    congr 1 with x
    rw [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2; push_cast; field_simp [Real.pi_ne_zero]
  have hH_int : Integrable (fun q₁ : ℝ => |q₁| ^ α * ‖χ ((2 * Real.pi)⁻¹ * q₁)‖) := by
    have h0 := (integrable_abs_rpow_mul_norm_schwartz hα1 hα0 χ).comp_mul_left'
      (inv_ne_zero (by positivity : 2 * Real.pi ≠ 0))
    refine (h0.const_mul ((2 * Real.pi) ^ α)).congr (Eventually.of_forall fun q₁ => ?_)
    dsimp only [Function.comp_apply]
    rw [abs_mul, abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi)),
      Real.mul_rpow (inv_nonneg.mpr (by positivity)) (abs_nonneg q₁),
      Real.inv_rpow (by positivity), ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ (Real.rpow_pos_of_pos (by positivity) α).ne', one_mul]
  let ε : ℕ → ℝ := fun n => ((n : ℝ) + 1)⁻¹
  have hε_pos (n : ℕ) : 0 < ε n := inv_pos.mpr (by positivity)
  have hε_lim : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let I : ℕ → ℂ := fun n =>
    ∫ q₁ : ℝ, ((Real.exp (-ε n * |q₁|) * |q₁| ^ α : ℝ) : ℂ) * χ ((2 * Real.pi)⁻¹ * q₁)
  have hLHS : Tendsto I atTop
      (𝓝 (∫ q₁ : ℝ, ((|q₁| ^ α : ℝ) : ℂ) * (∫ x : ℝ, Complex.exp (Complex.I * q₁ * x) * φ x))) := by
    simp_rw [hinner]
    refine tendsto_integral_of_dominated_convergence
      (fun q₁ => |q₁| ^ α * ‖χ ((2 * Real.pi)⁻¹ * q₁)‖) (fun n => ?_) hH_int (fun n => ?_) ?_
    · exact Measurable.aestronglyMeasurable ((Complex.continuous_ofReal.measurable.comp
        ((Real.continuous_exp.measurable.comp (continuous_const.mul continuous_abs).measurable).mul
          (continuous_abs.measurable.pow_const α))).mul
        (χ.continuous.measurable.comp (continuous_const.mul continuous_id).measurable))
    · refine Eventually.of_forall fun q₁ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _)),
        mul_assoc]
      exact mul_le_of_le_one_left (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (norm_nonneg _))
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (hε_pos n).le) (abs_nonneg q₁)))
    · refine Eventually.of_forall fun q₁ => ?_
      have hexp : Tendsto (fun n : ℕ => Real.exp (-ε n * |q₁|)) atTop (𝓝 1) := by
        simpa [Function.comp_def] using (Real.continuous_exp.continuousAt.tendsto.comp
          ((hε_lim.neg).mul_const |q₁|))
      simpa using ((Complex.continuous_ofReal.continuousAt.tendsto.comp
        (hexp.mul_const (|q₁| ^ α))).mul_const (χ ((2 * Real.pi)⁻¹ * q₁)))
  let K : ℝ → ℝ → ℂ := fun e x =>
    ((Real.Gamma (α + 1) : ℝ) : ℂ) *
      ((((e : ℂ) - Complex.I * (x : ℂ)) ^ (-((α + 1 : ℝ) : ℂ))) +
        (((e : ℂ) + Complex.I * (x : ℂ)) ^ (-((α + 1 : ℝ) : ℂ))))
  have hFub (n : ℕ) : I n = ∫ x : ℝ, K (ε n) x * φ x := by
    dsimp only [I]
    simp_rw [← hinner]
    have heq1 : (fun q₁ : ℝ => ((Real.exp (-ε n * |q₁|) * |q₁| ^ α : ℝ) : ℂ) *
        ∫ x : ℝ, Complex.exp (Complex.I * (q₁ : ℂ) * (x : ℂ)) * φ x) =
        fun q₁ => ∫ x : ℝ, ((Real.exp (-ε n * |q₁|) * |q₁| ^ α : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (q₁ : ℂ) * (x : ℂ)) * φ x) := by
      ext q₁; rw [integral_const_mul]
    rw [heq1]
    have hprod : Integrable (Function.uncurry fun q₁ x : ℝ =>
        ((Real.exp (-ε n * |q₁|) * |q₁| ^ α : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (q₁ : ℂ) * (x : ℂ)) * φ x)) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      refine ((integrable_exp_neg_mul_abs_rpow hα1 (hε_pos n)).mul_prod
        φ.integrable.norm).mono' ?_ ?_
      · exact Measurable.aestronglyMeasurable
          ((Complex.continuous_ofReal.measurable.comp ((Real.continuous_exp.measurable.comp
            (continuous_const.mul continuous_abs).measurable).mul
            (continuous_abs.measurable.pow_const α))).comp measurable_fst |>.mul
          ((Complex.continuous_exp.measurable.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
            Complex.I * (p.1 : ℂ) * (p.2 : ℂ)).measurable).mul
            (φ.continuous.measurable.comp measurable_snd)))
      · refine Eventually.of_forall fun ⟨q₁, x⟩ => ?_
        dsimp only [Function.uncurry]
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (abs_nonneg _) _)),
          show Complex.I * (q₁ : ℂ) * (x : ℂ) = ((q₁ * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [integral_integral_swap hprod]
    congr 1 with x
    simp_rw [← mul_assoc]
    rw [integral_mul_const, integral_exp_neg_abs_rpow_mul_cexp hα1 (hε_pos n)]
  have hRHS_lim : Tendsto (fun n : ℕ => ∫ x : ℝ, K (ε n) x * φ x) atTop
      (𝓝 (((-2 * Real.Gamma (α + 1) * Real.sin (α * Real.pi / 2) : ℝ) : ℂ) *
        ∫ x : ℝ, ((|x| ^ (-α - 1) : ℝ) : ℂ) * φ x)) := by
    rw [← integral_const_mul]
    refine tendsto_integral_of_dominated_convergence
      (fun x : ℝ => (2 * Real.Gamma (α + 1)) * (|x| ^ (-α - 1) * ‖φ x‖)) (fun n => ?_)
      ((integrable_abs_rpow_mul_norm_schwartz (by linarith) (by linarith) φ).const_mul _)
      (fun n => ?_) ?_
    · have hcont : Continuous (fun x : ℝ => K (ε n) x * φ x) := by
        have hc1 : Continuous (fun x : ℝ =>
            ((ε n : ℂ) - Complex.I * (x : ℂ)) ^ (-((α + 1 : ℝ) : ℂ))) :=
          continuous_iff_continuousAt.mpr fun x =>
            (continuousAt_cpow_const (Or.inl (by simp [hε_pos n]))).comp
              (by fun_prop : Continuous fun x : ℝ => (ε n : ℂ) - Complex.I * (x : ℂ)).continuousAt
        have hc2 : Continuous (fun x : ℝ =>
            ((ε n : ℂ) + Complex.I * (x : ℂ)) ^ (-((α + 1 : ℝ) : ℂ))) :=
          continuous_iff_continuousAt.mpr fun x =>
            (continuousAt_cpow_const (Or.inl (by simp [hε_pos n]))).comp
              (by fun_prop : Continuous fun x : ℝ => (ε n : ℂ) + Complex.I * (x : ℂ)).continuousAt
        exact (continuous_const.mul (hc1.add hc2)).mul φ.continuous
      exact hcont.aestronglyMeasurable
    · filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 0} = 0)] with x hx
      have hx0 : x ≠ 0 := by simpa using hx
      have hre_le : ∀ (s : ℝ), s = 1 ∨ s = -1 →
          ‖((ε n : ℂ) + (s : ℂ) * Complex.I * (x : ℂ)) ^ (-((α + 1 : ℝ) : ℂ))‖ ≤
            |x| ^ (-α - 1) := fun s hs => by
        let z : ℂ := (ε n : ℂ) + (s : ℂ) * Complex.I * (x : ℂ)
        have hz_re : z.re = ε n := by simp [z]
        have hz_ne : z ≠ 0 := fun h => by simp [h] at hz_re; exact (hε_pos n).ne' hz_re.symm
        have hnorm_sq : |x| ^ 2 ≤ ‖z‖ ^ 2 := by
          rw [sq_abs, Complex.sq_norm, Complex.normSq_apply]
          have hz_im : z.im = s * x := by simp [z]
          rw [hz_re, hz_im]
          rcases hs with rfl | rfl <;> nlinarith [sq_nonneg (ε n)]
        have hx_le : |x| ≤ ‖z‖ := le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg z) hnorm_sq
        rw [Complex.norm_cpow_of_ne_zero hz_ne, Complex.neg_re, Complex.ofReal_re,
          Complex.neg_im, Complex.ofReal_im, neg_zero, mul_zero, Real.exp_zero, div_one,
          show -(α + 1) = -α - 1 by ring]
        exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hx0) hx_le (by linarith)
      have h1 := hre_le (-1) (Or.inr rfl)
      have h2 := hre_le 1 (Or.inl rfl)
      simp only [Complex.ofReal_neg, Complex.ofReal_one, neg_mul, one_mul] at h1 h2
      dsimp only [K]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.Gamma_pos_of_pos (by linarith))]
      calc Real.Gamma (α + 1) * ‖((ε n : ℂ) - Complex.I * (x : ℂ)) ^ (-((α + 1 : ℝ) : ℂ)) +
              ((ε n : ℂ) + Complex.I * (x : ℂ)) ^ (-((α + 1 : ℝ) : ℂ))‖ * ‖φ x‖
        _ ≤ Real.Gamma (α + 1) * (|x| ^ (-α - 1) + |x| ^ (-α - 1)) * ‖φ x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h1 h2))
                (Real.Gamma_pos_of_pos (by linarith)).le)
              (norm_nonneg _)
        _ = (2 * Real.Gamma (α + 1)) * (|x| ^ (-α - 1) * ‖φ x‖) := by ring
    · filter_upwards [ae_iff.mpr (by simp : volume {x : ℝ | ¬x ≠ 0} = 0)] with x hx
      have hx0 : x ≠ 0 := by simpa using hx
      have hc1 : ContinuousAt (fun z : ℂ => z ^ (-((α + 1 : ℝ) : ℂ))) (-Complex.I * (x : ℂ)) :=
        continuousAt_cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hx0])))
      have hc2 : ContinuousAt (fun z : ℂ => z ^ (-((α + 1 : ℝ) : ℂ))) (Complex.I * (x : ℂ)) :=
        continuousAt_cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [hx0])))
      have hε_c : Tendsto (fun n : ℕ => (ε n : ℂ)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hε_lim
      have ht1 : Tendsto (fun n : ℕ =>
          ((ε n : ℂ) - Complex.I * (x : ℂ)) ^ (-((α + 1 : ℝ) : ℂ))) atTop
          (𝓝 ((-Complex.I * (x : ℂ)) ^ (-((α + 1 : ℝ) : ℂ)))) :=
        hc1.tendsto.comp (by simpa using hε_c.sub tendsto_const_nhds)
      have ht2 : Tendsto (fun n : ℕ =>
          ((ε n : ℂ) + Complex.I * (x : ℂ)) ^ (-((α + 1 : ℝ) : ℂ))) atTop
          (𝓝 ((Complex.I * (x : ℂ)) ^ (-((α + 1 : ℝ) : ℂ)))) :=
        hc2.tendsto.comp (by simpa using hε_c.add tendsto_const_nhds)
      refine ((tendsto_const_nhds.mul (ht1.add ht2)).mul_const (φ x)).congr'
        (Eventually.of_forall fun _ => rfl) |>.trans_eq ?_
      rw [cpow_neg_I_add_I_eq hx0, ← mul_assoc _ (((|x| ^ (-α - 1) : ℝ) : ℂ)) (φ x),
        ← Complex.ofReal_mul, ← Complex.ofReal_mul]
      exact congrArg 𝓝 (congrArg (· * φ x) (congrArg Complex.ofReal (by ring)))
  exact tendsto_nhds_unique hLHS (hRHS_lim.congr fun n => (hFub n).symm)

end CorrelatorFourierDistribution

end Papers.arxiv_2305_18155

end
