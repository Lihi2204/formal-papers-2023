module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mokhtar Bouteggui, Fatiha Merazka, Gunes
   Karabulut Kurt, "Effective Capacity Analysis of H-ARQ Assisted Cooperative Communication
   Systems", arXiv:2304.13503 (v1), https://arxiv.org/abs/2304.13503. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2304.13503/README.md.
-/

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import PaperLib.Analysis.MellinTransform.Convolution
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Cdf
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Shifted Exponential Distributions and Multiplicative Mellin Convolution Laws

Formalizes the shifted exponential distribution $\mathrm{ShE}(\mu, \alpha)$, the complex
upper incomplete Gamma function $\Gamma(s, a)$, Mellin transforms of products of shifted
exponential random variables (`MelShiftE`, `MelProduct`), and the induced product probability
laws from Section IV-C and Appendix B (`\label{App3}`) of Bouteggui, Merazka, and Karabulut
Kurt (`arXiv:2304.13503v1`), proved under standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Set
open scoped Topology Interval ENNReal

namespace Papers.arxiv_2304_13503

/-! ### 1. Shifted exponential distribution $\mathrm{ShE}(\mu, \alpha)$ -/

/-- The shifted exponential distribution $\mathrm{ShE}(\mu, \alpha)$ obtained by translating
`ProbabilityTheory.expMeasure μ` by `+ α`. -/
def shiftedExpMeasure (μ α : ℝ) : Measure ℝ := (expMeasure μ).map (fun x : ℝ ↦ x + α)

/-- Unfolding lemma for `shiftedExpMeasure`. -/
theorem shiftedExpMeasure_def (μ α : ℝ) :
    shiftedExpMeasure μ α = (expMeasure μ).map (fun x : ℝ ↦ x + α) := by
  unfold shiftedExpMeasure; rfl

/-- Probability density function of $\mathrm{ShE}(\mu, \alpha)$: `μ * exp(-(z - α) * μ)` for
`α ≤ z` and `0` otherwise. -/
def shiftedExpPDF (μ α z : ℝ) : ℝ := if α ≤ z then μ * Real.exp (-(z - α) * μ) else 0

/-- Unfolding lemma for `shiftedExpPDF`. -/
theorem shiftedExpPDF_def (μ α z : ℝ) :
    shiftedExpPDF μ α z = if α ≤ z then μ * Real.exp (-(z - α) * μ) else 0 := by
  unfold shiftedExpPDF; rfl

/-- On `[α, ∞)`, `shiftedExpPDF μ α z = μ * Real.exp (-(z - α) * μ)`. -/
@[simp] theorem shiftedExpPDF_of_le {μ α z : ℝ} (hz : α ≤ z) :
    shiftedExpPDF μ α z = μ * Real.exp (-(z - α) * μ) := by
  rw [shiftedExpPDF_def, ite_eq_left_iff.mpr fun h ↦ False.elim (h hz)]

/-- Below `α`, `shiftedExpPDF μ α z = 0`. -/
@[simp] theorem shiftedExpPDF_of_lt {μ α z : ℝ} (hz : z < α) : shiftedExpPDF μ α z = 0 := by
  rw [shiftedExpPDF_def, ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt hz h)]

/-- `shiftedExpPDF μ α z` is nonnegative whenever `0 ≤ μ`. -/
theorem shiftedExpPDF_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (α z : ℝ) : 0 ≤ shiftedExpPDF μ α z := by
  by_cases hz : α ≤ z
  · rw [shiftedExpPDF_of_le hz]; exact mul_nonneg hμ (Real.exp_nonneg _)
  · rw [shiftedExpPDF_of_lt (not_le.mp hz)]

private abbrev shEPDFC (μ α : ℝ) : ℝ → ℂ := fun z ↦ (shiftedExpPDF μ α z : ℂ)

private lemma shiftedExpPDF_le {μ : ℝ} (hμ : 0 ≤ μ) (α z : ℝ) : shiftedExpPDF μ α z ≤ μ := by
  by_cases hz : α ≤ z
  · rw [shiftedExpPDF_of_le hz]
    nlinarith [Real.exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr hz] : -(z - α) * μ ≤ 0)]
  · rw [shiftedExpPDF_of_lt (not_le.mp hz)]; exact hμ

private lemma measurable_shiftedExpPDF (μ α : ℝ) : Measurable (shiftedExpPDF μ α) := by
  rw [funext (shiftedExpPDF_def μ α)]
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

private lemma ofReal_shiftedExpPDF_eq (μ α z : ℝ) :
    ENNReal.ofReal (shiftedExpPDF μ α z) = exponentialPDF μ (z - α) := by
  rw [shiftedExpPDF_def, exponentialPDF_eq]
  by_cases hz : α ≤ z
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hz),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (sub_nonneg.mpr hz))]; ring_nf
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hz h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hz (sub_nonneg.mp h))]

/-- For `0 < μ`, `shiftedExpMeasure μ α` is a probability measure. -/
theorem isProbabilityMeasure_shiftedExpMeasure {μ : ℝ} (hμ : 0 < μ) (α : ℝ) :
    IsProbabilityMeasure (shiftedExpMeasure μ α) := by
  have : IsProbabilityMeasure (expMeasure μ) := isProbabilityMeasure_expMeasure hμ
  rw [shiftedExpMeasure_def]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]⟩

/-- `shiftedExpMeasure μ α` is the Lebesgue measure on `ℝ` with density `shiftedExpPDF μ α`. -/
theorem shiftedExpMeasure_eq_withDensity (μ α : ℝ) :
    shiftedExpMeasure μ α =
      volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (shiftedExpPDF μ α z)) := by
  ext s hs
  rw [shiftedExpMeasure_def, Measure.map_apply (by fun_prop) hs,
    TauCeti.Probability.expMeasure_eq_withDensity,
    withDensity_apply _ ((by fun_prop : Measurable (fun x : ℝ ↦ x + α)) hs), withDensity_apply _ hs]
  have hlint := (measurePreserving_add_right volume α).setLIntegral_comp_preimage_emb
    (MeasurableEquiv.addRight α).measurableEmbedding
    (f := fun z : ℝ ↦ ENNReal.ofReal (shiftedExpPDF μ α z)) s
  simpa only [MeasurableEquiv.addRight, Equiv.coe_fn_mk, ofReal_shiftedExpPDF_eq,
    add_sub_cancel_right] using hlint

/-- Cumulative distribution function of $\mathrm{ShE}(\mu, \alpha)$ for `0 < μ`. -/
theorem cdf_shiftedExpMeasure_eq {μ : ℝ} (hμ : 0 < μ) (α z : ℝ) :
    cdf (shiftedExpMeasure μ α) z = if α ≤ z then 1 - Real.exp (-(z - α) * μ) else 0 := by
  have : IsProbabilityMeasure (expMeasure μ) := isProbabilityMeasure_expMeasure hμ
  have : IsProbabilityMeasure (shiftedExpMeasure μ α) :=
    isProbabilityMeasure_shiftedExpMeasure hμ α
  have hpre : (fun x : ℝ ↦ x + α) ⁻¹' Iic z = Iic (z - α) := by ext x; simp [le_sub_iff_add_le]
  rw [cdf_eq_real, measureReal_def, shiftedExpMeasure_def,
    Measure.map_apply (by fun_prop) measurableSet_Iic, hpre, ← measureReal_def, ← cdf_eq_real,
    cdf_expMeasure_eq hμ (z - α)]
  by_cases hz : α ≤ z
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hz),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (sub_nonneg.mpr hz))]; ring_nf
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hz h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hz (sub_nonneg.mp h))]

/-- Rescaling and shifting an exponential random variable $g \sim \mathrm{Exp}(r)$ by
$g \mapsto 1 + \Gamma g$ ($\Gamma > 0, r > 0$) yields $\mathrm{ShE}(r / \Gamma, 1)$. -/
theorem expMeasure_map_one_add_mul {r Γ : ℝ} (hr : 0 < r) (hΓ : 0 < Γ) :
    (expMeasure r).map (fun g : ℝ ↦ 1 + Γ * g) = shiftedExpMeasure (r / Γ) 1 := by
  have : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  have : IsProbabilityMeasure (shiftedExpMeasure (r / Γ) 1) :=
    isProbabilityMeasure_shiftedExpMeasure (div_pos hr hΓ) 1
  have hmeas : Measurable (fun g : ℝ ↦ 1 + Γ * g) := by fun_prop
  have : IsProbabilityMeasure ((expMeasure r).map (fun g : ℝ ↦ 1 + Γ * g)) :=
    ⟨by rw [Measure.map_apply hmeas MeasurableSet.univ, preimage_univ, measure_univ]⟩
  refine Measure.eq_of_cdf _ _ ?_; ext z
  have hpre : (fun g : ℝ ↦ 1 + Γ * g) ⁻¹' Iic z = Iic ((z - 1) / Γ) := by
    ext g; simp only [mem_preimage, mem_Iic, le_div_iff₀ hΓ]; constructor <;> intro h <;> linarith
  rw [cdf_shiftedExpMeasure_eq (div_pos hr hΓ) 1 z, cdf_eq_real, measureReal_def,
    Measure.map_apply hmeas measurableSet_Iic, hpre, ← measureReal_def, ← cdf_eq_real,
    cdf_expMeasure_eq hr ((z - 1) / Γ)]
  by_cases hz : 1 ≤ z
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hz),
      ite_eq_left_iff.mpr fun h ↦ False.elim (h (div_nonneg (sub_nonneg.mpr hz) hΓ.le))]
    congr 1; field_simp [hΓ.ne']
  · have hsub : ¬ (0 ≤ (z - 1) / Γ) := fun h ↦ hz (sub_nonneg.mp
      ((div_nonneg_iff.mp h).resolve_right (fun h' ↦ not_lt_of_ge h'.2 hΓ)).1)
    rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hz h),
      ite_eq_right_iff.mpr fun h ↦ False.elim (hsub h)]

/-! ### 2. Complex upper incomplete Gamma, Mellin transforms, and product laws -/

/-- Complex upper incomplete Gamma function
$\Gamma(s, a) = \int_{\max(a, 0)}^\infty t^{s-1} e^{-t}\,dt$. -/
def complexUpperGamma (s : ℂ) (a : ℝ) : ℂ :=
  ∫ t : ℝ in Ioi (max a 0), (t : ℂ) ^ (s - 1) * Complex.exp (-t)

/-- Unfolding lemma for `complexUpperGamma`. -/
theorem complexUpperGamma_def (s : ℂ) (a : ℝ) :
    complexUpperGamma s a = ∫ t : ℝ in Ioi (max a 0), (t : ℂ) ^ (s - 1) * Complex.exp (-t) := by
  unfold complexUpperGamma; rfl

/-- For `0 ≤ a`, `complexUpperGamma s a` is the integral over `Set.Ioi a`. -/
theorem complexUpperGamma_eq_integral {a : ℝ} (ha : 0 ≤ a) (s : ℂ) :
    complexUpperGamma s a = ∫ t : ℝ in Ioi a, (t : ℂ) ^ (s - 1) * Complex.exp (-t) := by
  rw [complexUpperGamma_def, max_eq_left ha]

/-- Real specialization: `complexUpperGamma s a = Real.upperIncompleteGamma s a`. -/
theorem complexUpperGamma_ofReal (s a : ℝ) :
    complexUpperGamma (s : ℂ) a = (Real.upperIncompleteGamma s a : ℂ) := by
  have hof : ((∫ t : ℝ in Ioi (max a 0), t ^ (s - 1) * Real.exp (-t) : ℝ) : ℂ) =
      ∫ t : ℝ in Ioi (max a 0), ((t ^ (s - 1) * Real.exp (-t) : ℝ) : ℂ) :=
    (integral_ofReal (𝕜 := ℂ)).symm
  rw [complexUpperGamma_def, Real.upperIncompleteGamma_def, hof]
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have ht0 : 0 < t := lt_of_le_of_lt (le_max_right a 0) ht
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow ht0.le,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_mul]

/-- Integrability of `t ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)` on `Set.Ioi a` for `0 < a`. -/
theorem integrableOn_cpow_mul_exp_neg_Ioi (s : ℂ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)) (Ioi a) := by
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)) (volume.restrict (Ioi a)) :=
    ContinuousOn.aestronglyMeasurable (fun t ht ↦ (Complex.continuousAt_ofReal_cpow_const t (s - 1)
      (Or.inr (ha.trans ht).ne')).continuousWithinAt.mul (by fun_prop)) measurableSet_Ioi
  refine (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := s.re) ha).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (ha.trans ht), sub_re, one_re,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_of_nonneg (Real.exp_pos _).le]

/-- Complement identity: `Complex.partialGamma s a + complexUpperGamma s a = Complex.Gamma s`
for `0 < s.re` and `0 ≤ a`. -/
theorem partialGamma_add_complexUpperGamma {s : ℂ} (hs : 0 < s.re) {a : ℝ} (ha : 0 ≤ a) :
    Complex.partialGamma s a + complexUpperGamma s a = Complex.Gamma s := by
  rw [Complex.partialGamma, complexUpperGamma_eq_integral ha, Complex.Gamma_eq_integral hs,
    Complex.GammaIntegral, intervalIntegral.integral_of_le ha]
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)) (Ioi 0) :=
    (Complex.GammaIntegral_convergent hs).congr_fun
      (fun t _ ↦ by dsimp only; rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm])
      measurableSet_Ioi
  have hswap : ∀ S : Set ℝ, MeasurableSet S → ∫ x : ℝ in S, ((-x).exp : ℂ) * (x : ℂ) ^ (s - 1) =
        ∫ x : ℝ in S, (x : ℂ) ^ (s - 1) * Complex.exp (-x) := fun S hS ↦
    setIntegral_congr_fun hS fun x _ ↦ by rw [Complex.ofReal_exp, Complex.ofReal_neg, mul_comm]
  rw [hswap _ measurableSet_Ioc, hswap _ measurableSet_Ioi, ← Ioc_union_Ioi_eq_Ioi ha,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi ha))]

/-- At `a = 0` with `0 < s.re`, `complexUpperGamma s 0 = Complex.Gamma s`. -/
theorem complexUpperGamma_zero {s : ℂ} (hs : 0 < s.re) :
    complexUpperGamma s 0 = Complex.Gamma s := by
  have h := partialGamma_add_complexUpperGamma hs le_rfl
  rwa [Complex.partialGamma, intervalIntegral.integral_same, zero_add] at h

/-- Recurrence relation for `complexUpperGamma`:
`complexUpperGamma (s + 1) x = s * complexUpperGamma s x + (x : ℂ) ^ s * Complex.exp (-x)`. -/
theorem complexUpperGamma_add_one (s : ℂ) {x : ℝ} (hx : 0 < x) :
    complexUpperGamma (s + 1) x = s * complexUpperGamma s x + (x : ℂ) ^ s * Complex.exp (-x) := by
  have hint1 : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ s * Complex.exp (-t)) (Ioi x) := by
    simpa [add_sub_cancel_right] using integrableOn_cpow_mul_exp_neg_Ioi (s + 1) hx
  have hint0 := integrableOn_cpow_mul_exp_neg_Ioi s hx
  have hderiv : ∀ t ∈ Ici x, HasDerivAt (fun u : ℝ ↦ -((u : ℂ) ^ s * Complex.exp (-u)))
      ((t : ℂ) ^ s * Complex.exp (-t) - s * ((t : ℂ) ^ (s - 1) * Complex.exp (-t))) t :=
    fun t ht ↦ by
      have hof : HasDerivAt (fun u : ℝ ↦ (u : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
      have h1 : HasDerivAt (fun u : ℝ ↦ (u : ℂ) ^ s) (s * (t : ℂ) ^ (s - 1)) t := by
        have hcp := ((hasDerivAt_id (t : ℂ)).cpow_const (c := s)
          (Complex.ofReal_mem_slitPlane.2 (hx.trans_le ht))).scomp t hof
        convert hcp using 1
        · rfl
        · simp
      have h2 : HasDerivAt (fun u : ℝ ↦ Complex.exp (-(u : ℂ))) (-Complex.exp (-(t : ℂ))) t := by
        simpa using hof.neg.cexp
      convert (h1.mul h2).neg using 1; ring
  have htend : Tendsto (fun u : ℝ ↦ -((u : ℂ) ^ s * Complex.exp (-u))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s.re 1 zero_lt_one).congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    rw [norm_neg, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Complex.norm_of_nonneg (Real.exp_pos _).le, neg_one_mul]
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint1.sub (hint0.const_mul s)) htend
  rw [integral_sub hint1 (hint0.const_mul s), integral_const_mul, zero_sub, neg_neg] at hftc
  rw [complexUpperGamma_eq_integral hx.le, complexUpperGamma_eq_integral hx.le]
  have hshift : ∫ t : ℝ in Ioi x, (t : ℂ) ^ (s + 1 - 1) * Complex.exp (-t) =
      ∫ t : ℝ in Ioi x, (t : ℂ) ^ s * Complex.exp (-t) := by simp only [add_sub_cancel_right]
  rw [hshift]; linear_combination hftc

/-- Norm comparison: `‖complexUpperGamma s β‖ ≤ Real.upperIncompleteGamma s.re β`. -/
theorem norm_complexUpperGamma_le_ofReal (s : ℂ) {β : ℝ} (hβ : 0 < β) :
    ‖complexUpperGamma s β‖ ≤ Real.upperIncompleteGamma s.re β := by
  rw [complexUpperGamma_eq_integral hβ.le, Real.upperIncompleteGamma_eq_integral hβ.le]
  refine norm_integral_le_of_norm_le (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := s.re) hβ) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hβ.trans ht), sub_re, one_re,
    ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_of_nonneg (Real.exp_pos _).le]

/-- Vertical decay bound for `complexUpperGamma` when `1 ≤ |y|`. -/
theorem norm_complexUpperGamma_le_of_one_le_abs (γ : ℝ) {β : ℝ} (hβ : 0 < β) {y : ℝ}
    (hy : 1 ≤ |y|) :
    ‖complexUpperGamma ((γ : ℂ) + (y : ℂ) * I) β‖ ≤
      (Real.upperIncompleteGamma (γ + 1) β + β ^ γ * Real.exp (-β)) / |y| := by
  set s : ℂ := (γ : ℂ) + (y : ℂ) * I
  have hy_pos : 0 < |y| := zero_lt_one.trans_le hy
  have hs_norm : |y| ≤ ‖s‖ := by
    have him : s.im = y := by simp [s]
    simpa [him] using Complex.abs_im_le_norm s
  have hs_ne : s ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hs_norm; linarith
  have hdiv : complexUpperGamma s β =
      (complexUpperGamma (s + 1) β - (β : ℂ) ^ s * Complex.exp (-β)) / s := by
    rw [eq_div_iff hs_ne, complexUpperGamma_add_one s hβ]; ring
  have hs_re : s.re = γ := by simp [s]
  have hb1 : ‖complexUpperGamma (s + 1) β‖ ≤ Real.upperIncompleteGamma (γ + 1) β := by
    have h := norm_complexUpperGamma_le_ofReal (s + 1) hβ; rwa [add_re, one_re, hs_re] at h
  have hb2 : ‖(β : ℂ) ^ s * Complex.exp (-β)‖ = β ^ γ * Real.exp (-β) := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hβ, hs_re, ← Complex.ofReal_neg,
      ← Complex.ofReal_exp, Complex.norm_of_nonneg (Real.exp_pos _).le]
  rw [hdiv, norm_div]
  calc
    ‖complexUpperGamma (s + 1) β - (β : ℂ) ^ s * Complex.exp (-β)‖ / ‖s‖
      ≤ (‖complexUpperGamma (s + 1) β‖ + ‖(β : ℂ) ^ s * Complex.exp (-β)‖) / ‖s‖ := by
      gcongr; exact norm_sub_le _ _
    _ ≤ (Real.upperIncompleteGamma (γ + 1) β + β ^ γ * Real.exp (-β)) / ‖s‖ := by
      gcongr; exact hb2.le
    _ ≤ (Real.upperIncompleteGamma (γ + 1) β + β ^ γ * Real.exp (-β)) / |y| :=
      div_le_div_of_nonneg_left (add_nonneg (Real.upperIncompleteGamma_nonneg _ _)
        (mul_nonneg (Real.rpow_nonneg hβ.le _) (Real.exp_nonneg _))) hy_pos hs_norm

/-- Continuity of `y ↦ complexUpperGamma (γ + y * I) β` on `ℝ` for `0 < β`. -/
theorem continuous_complexUpperGamma_vertical (γ : ℝ) {β : ℝ} (hβ : 0 < β) :
    Continuous (fun y : ℝ ↦ complexUpperGamma ((γ : ℂ) + (y : ℂ) * I) β) := by
  simp_rw [complexUpperGamma_eq_integral hβ.le]
  refine continuous_of_dominated (bound := fun t : ℝ ↦ t ^ (γ - 1) * Real.exp (-t)) ?_ ?_
    (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := γ) hβ) ?_
  · intro y; refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    exact (Complex.continuousAt_ofReal_cpow_const t _
      (Or.inr (hβ.trans ht).ne')).continuousWithinAt.mul (by fun_prop)
  · intro y; filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hβ.trans ht), sub_re, add_re, ofReal_re,
      mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero, add_zero, one_re,
      ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.norm_of_nonneg (Real.exp_pos _).le]
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hre : 0 < ((t : ℝ) : ℂ).re := hβ.trans ht
    refine continuous_iff_continuousAt.mpr fun y ↦ ?_
    exact (continuousAt_const.cpow
      (by fun_prop : Continuous (fun y : ℝ ↦ ((γ : ℂ) + (y : ℂ) * I) - 1)).continuousAt
      (Or.inl hre)).mul continuousAt_const

private lemma shiftedExp_mellin_integrand_eq {μ α z : ℝ} (hμ : 0 < μ) (hz : 0 < z) (s : ℂ) :
    (z : ℂ) ^ (s - 1) * ((μ : ℂ) * Complex.exp (-((z - α) * μ : ℝ))) =
      ((μ : ℂ) ^ ((1 : ℂ) - s) * Complex.exp ((α * μ : ℝ) : ℂ)) *
        ((μ : ℂ) * (((μ * z : ℝ) : ℂ) ^ (s - 1) * Complex.exp (-((μ * z : ℝ) : ℂ)))) := by
  have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  have hz_split : (z : ℂ) ^ (s - 1) = (μ : ℂ) ^ ((1 : ℂ) - s) * ((μ * z : ℝ) : ℂ) ^ (s - 1) := by
    have hmul := Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hμ.le) (mul_pos hμ hz).le (s - 1)
    rw [← Complex.ofReal_mul, inv_mul_cancel_left₀ hμ.ne'] at hmul; rw [hmul]; congr 1
    have h1 : ((μ : ℂ)⁻¹) ^ (s - 1) * (μ : ℂ) ^ (s - 1) = 1 := by
      rw [← Complex.ofReal_inv, ← Complex.mul_cpow_ofReal_nonneg (inv_nonneg.mpr hμ.le) hμ.le,
        ← Complex.ofReal_mul, inv_mul_cancel₀ hμ.ne', Complex.ofReal_one, Complex.one_cpow]
    have h2 : (μ : ℂ) ^ ((1 : ℂ) - s) * (μ : ℂ) ^ (s - 1) = 1 := by
      rw [← Complex.cpow_add _ _ hμ_ne, sub_add_sub_cancel', sub_self, Complex.cpow_zero]
    have hne_pow : (μ : ℂ) ^ (s - 1) ≠ 0 := by
      rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]; exact Or.inl hμ_ne
    rw [Complex.ofReal_inv]; exact mul_right_cancel₀ hne_pow (h1.trans h2.symm)
  have hexp : Complex.exp (-((z - α) * μ : ℝ)) =
      Complex.exp ((α * μ : ℝ) : ℂ) * Complex.exp (-((μ * z : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hz_split, hexp]; ring

private lemma shiftedExp_mellin_ae_eq (μ α : ℝ) (s : ℂ) :
    (fun z : ℝ ↦ (z : ℂ) ^ (s - 1) • shEPDFC μ α z) =ᵐ[volume.restrict (Ioi 0)]
      (Ioi α).indicator (fun z : ℝ ↦
        (z : ℂ) ^ (s - 1) * ((μ : ℂ) * Complex.exp (-((z - α) * μ : ℝ)))) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae ((volume : Measure ℝ).ae_ne α)] with z _ (hne : z ≠ α)
  dsimp only [shEPDFC]
  rcases lt_trichotomy z α with hlt | rfl | hgt
  · rw [shiftedExpPDF_of_lt hlt, Complex.ofReal_zero, smul_zero,
      indicator_of_notMem (not_lt.mpr hlt.le)]
  · exact False.elim (hne rfl)
  · rw [shiftedExpPDF_of_le hgt.le, indicator_of_mem hgt, smul_eq_mul, Complex.ofReal_mul,
      Complex.ofReal_exp]; congr 2; push_cast; ring_nf

/-- Mellin convergence of `shiftedExpPDF μ α` for `0 < μ`, `0 < α`, and every `s : ℂ`. -/
theorem mellinConvergent_shiftedExpPDF {μ α : ℝ} (hμ : 0 < μ) (hα : 0 < α) (s : ℂ) :
    MellinConvergent (fun z : ℝ ↦ (shiftedExpPDF μ α z : ℂ)) s := by
  rw [MellinConvergent, IntegrableOn, integrable_congr (shiftedExp_mellin_ae_eq μ α s),
    integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
    Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi hα.le),
    integrable_congr ((ae_restrict_iff' measurableSet_Ioi).mpr
      (Filter.Eventually.of_forall fun z hz ↦ shiftedExp_mellin_integrand_eq hμ (hα.trans hz) s))]
  exact Integrable.const_mul (Integrable.const_mul
    ((integrableOn_Ioi_comp_mul_left_iff
      (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)) α hμ).2
      (integrableOn_cpow_mul_exp_neg_Ioi s (mul_pos hμ hα))) _) _

/-- Mellin transform of $\mathrm{ShE}(\mu, \alpha)$:
$\mathcal{M}\{f_{\mathrm{ShE}(\mu,\alpha)}\}(s) = \mu^{1-s} e^{\alpha\mu} \Gamma(s, \alpha\mu)$. -/
theorem mellin_shiftedExpPDF {μ α : ℝ} (hμ : 0 < μ) (hα : 0 < α) (s : ℂ) :
    mellin (fun z : ℝ ↦ (shiftedExpPDF μ α z : ℂ)) s =
      (μ : ℂ) ^ ((1 : ℂ) - s) * Complex.exp ((α * μ : ℝ) : ℂ) * complexUpperGamma s (α * μ) := by
  rw [mellin, setIntegral_congr_ae measurableSet_Ioi
      ((ae_restrict_iff' measurableSet_Ioi).mp (shiftedExp_mellin_ae_eq μ α s)),
    integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_self_of_subset_left (Ioi_subset_Ioi hα.le), setIntegral_congr_fun measurableSet_Ioi
      (fun z hz ↦ shiftedExp_mellin_integrand_eq hμ (hα.trans hz) s),
    integral_const_mul, integral_const_mul,
    integral_comp_mul_left_Ioi (fun t : ℝ ↦ (t : ℂ) ^ (s - 1) * Complex.exp (-t)) α hμ,
    Complex.real_smul, Complex.ofReal_inv, ← mul_assoc, ← mul_assoc,
    mul_inv_cancel_right₀ (Complex.ofReal_ne_zero.mpr hμ.ne'), mul_comm μ α,
    ← complexUpperGamma_eq_integral (mul_nonneg hα.le hμ.le)]

/-- $k$-fold iterated multiplicative Mellin convolution density for the product of $k$ independent
positive random variables with density `f`. -/
def mellinPowPDF : ℕ → (ℝ → ℂ) → ℝ → ℂ
  | 0, _ => 0
  | 1, f => f
  | n + 2, f => mellinMulConv (mellinPowPDF (n + 1) f) f

/-- Zero-fold `mellinPowPDF` vanishes identically. -/
@[simp] theorem mellinPowPDF_zero (f : ℝ → ℂ) : mellinPowPDF 0 f = 0 := by rw [mellinPowPDF]

/-- One-fold `mellinPowPDF` is the input density `f`. -/
@[simp] theorem mellinPowPDF_one (f : ℝ → ℂ) : mellinPowPDF 1 f = f := by rw [mellinPowPDF]

/-- Recursive step of `mellinPowPDF` for `n + 2`. -/
theorem mellinPowPDF_succ_succ (n : ℕ) (f : ℝ → ℂ) :
    mellinPowPDF (n + 2) f = mellinMulConv (mellinPowPDF (n + 1) f) f := by rw [mellinPowPDF]

/-- Multiplicative Mellin convolution of nonnegative real-valued functions is nonnegative
and real-valued. -/
theorem mellinMulConv_real_nonneg {f g : ℝ → ℂ}
    (hf : ∀ x : ℝ, f x = ((f x).re : ℂ) ∧ 0 ≤ (f x).re)
    (hg : ∀ y : ℝ, g y = ((g y).re : ℂ) ∧ 0 ≤ (g y).re) (z : ℝ) :
    mellinMulConv f g z = ((mellinMulConv f g z).re : ℂ) ∧ 0 ≤ (mellinMulConv f g z).re := by
  rw [mellinMulConv_eq_integral]
  have hinner : ∀ t : ℝ, (t : ℝ)⁻¹ • (f (z / t) * g t) =
      (((t⁻¹ * ((f (z / t)).re * (g t).re)) : ℝ) : ℂ) := fun t ↦ by
    conv_lhs => rw [(hf (z / t)).1, (hg t).1]
    rw [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  have hint : ∫ t : ℝ in Ioi 0, (((t⁻¹ * ((f (z / t)).re * (g t).re)) : ℝ) : ℂ) =
      ((∫ t : ℝ in Ioi 0, t⁻¹ * ((f (z / t)).re * (g t).re) : ℝ) : ℂ) := integral_ofReal (𝕜 := ℂ)
  simp_rw [hinner]; rw [hint, Complex.ofReal_re]
  exact ⟨rfl, setIntegral_nonneg measurableSet_Ioi fun t ht ↦
    mul_nonneg (inv_nonneg.mpr ht.le) (mul_nonneg (hf (z / t)).2 (hg t).2)⟩

/-- The $k$-fold shifted exponential product density is nonnegative and real-valued for
`1 ≤ k` and `0 ≤ μ`. -/
theorem mellinPowPDF_shiftedExp_real_nonneg {k : ℕ} (hk : 1 ≤ k) {μ : ℝ} (hμ : 0 ≤ μ)
    (α z : ℝ) :
    mellinPowPDF k (fun u : ℝ ↦ (shiftedExpPDF μ α u : ℂ)) z =
        ((mellinPowPDF k (fun u : ℝ ↦ (shiftedExpPDF μ α u : ℂ)) z).re : ℂ) ∧
      0 ≤ (mellinPowPDF k (fun u : ℝ ↦ (shiftedExpPDF μ α u : ℂ)) z).re := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  induction m generalizing z with
  | zero =>
    simp only [mellinPowPDF_one, Complex.ofReal_re, true_and]
    exact shiftedExpPDF_nonneg hμ α z
  | succ n ih =>
    rw [mellinPowPDF_succ_succ]
    exact mellinMulConv_real_nonneg (fun x ↦ ih x (Nat.succ_le_succ (Nat.zero_le n)))
      (fun y ↦ ⟨by simp, by simp [shiftedExpPDF_nonneg hμ α y]⟩) z

/-- Mellin convergence of the $k$-fold multiplicative Mellin convolution of `shiftedExpPDF μ α`. -/
theorem mellinConvergent_mellinPowPDF_shiftedExp {k : ℕ} (hk : 1 ≤ k) {μ α : ℝ} (hμ : 0 < μ)
    (hα : 0 < α) (s : ℂ) :
    MellinConvergent (mellinPowPDF k (fun z : ℝ ↦ (shiftedExpPDF μ α z : ℂ))) s := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  induction m with
  | zero => exact mellinConvergent_shiftedExpPDF hμ hα s
  | succ n ih =>
    rw [mellinPowPDF_succ_succ]
    exact (ih (Nat.succ_le_succ (Nat.zero_le n))).mellinMulConv
      (mellinConvergent_shiftedExpPDF hμ hα s)

/-- Mellin transform of the product of $k$ i.i.d. $\mathrm{ShE}(\mu, \alpha)$ variables:
$\mathcal{M}\{f_{Z_i}\}(s) = \mu^{(1-s)k} e^{k\alpha\mu} \Gamma(s, \alpha\mu)^k$. -/
theorem mellin_mellinPowPDF_shiftedExp {k : ℕ} (hk : 1 ≤ k) {μ α : ℝ} (hμ : 0 < μ)
    (hα : 0 < α) (s : ℂ) :
    mellin (mellinPowPDF k (fun z : ℝ ↦ (shiftedExpPDF μ α z : ℂ))) s =
      (μ : ℂ) ^ (((1 : ℂ) - s) * (k : ℂ)) * Complex.exp (((k : ℝ) * α * μ : ℝ) : ℂ) *
        complexUpperGamma s (α * μ) ^ k := by
  have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  induction m with
  | zero =>
    simp only [mellinPowPDF_one, Nat.cast_one, mul_one, one_mul, pow_one]
    exact mellin_shiftedExpPDF hμ hα s
  | succ n ih =>
    rw [mellinPowPDF_succ_succ, mellin_mellinMulConv
        (mellinConvergent_mellinPowPDF_shiftedExp (Nat.succ_le_succ (Nat.zero_le n)) hμ hα s)
        (mellinConvergent_shiftedExpPDF hμ hα s),
      ih (Nat.succ_le_succ (Nat.zero_le n)), mellin_shiftedExpPDF hμ hα s]
    have hpow : (μ : ℂ) ^ (((1 : ℂ) - s) * ((n + 1 : ℕ) : ℂ)) * (μ : ℂ) ^ ((1 : ℂ) - s) =
        (μ : ℂ) ^ (((1 : ℂ) - s) * ((n + 2 : ℕ) : ℂ)) := by
      rw [← Complex.cpow_add _ _ hμ_ne]; congr 1; push_cast; ring
    have hexp : Complex.exp ((((n + 1 : ℕ) : ℝ) * α * μ : ℝ) : ℂ) * Complex.exp ((α * μ : ℝ) : ℂ) =
        Complex.exp ((((n + 2 : ℕ) : ℝ) * α * μ : ℝ) : ℂ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc
      _ = ((μ : ℂ) ^ (((1 : ℂ) - s) * ((n + 1 : ℕ) : ℂ)) * (μ : ℂ) ^ ((1 : ℂ) - s)) *
          (Complex.exp ((((n + 1 : ℕ) : ℝ) * α * μ : ℝ) : ℂ) * Complex.exp ((α * μ : ℝ) : ℂ)) *
          (complexUpperGamma s (α * μ) ^ (n + 1) * complexUpperGamma s (α * μ)) := by
        simp only [Nat.succ_eq_add_one, mul_assoc, mul_left_comm, mul_comm]
      _ = _ := by rw [hpow, hexp, ← pow_succ]

/-- Complex power identity `((μ ^ k : ℝ) : ℂ) ^ w = (μ : ℂ) ^ (w * (k : ℂ))` for `0 < μ`. -/
theorem ofReal_pow_cpow {μ : ℝ} (hμ : 0 < μ) (k : ℕ) (w : ℂ) :
    ((μ ^ k : ℝ) : ℂ) ^ w = (μ : ℂ) ^ (w * (k : ℂ)) := by
  have hμ_ne : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ.ne'
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hμ.le (pow_nonneg hμ.le n) w,
      ih, ← Complex.cpow_add _ _ hμ_ne]; congr 1; push_cast; ring

/-- Mellin transform of the two-group product $Z = Z_1 Z_2$ of independent
$\mathrm{ShE}(\mu_1, \alpha_1)$ and $\mathrm{ShE}(\mu_2, \alpha_2)$ products. -/
theorem mellin_twoGroupProduct_shiftedExp
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {μ₁ α₁ μ₂ α₂ : ℝ} (hμ₁ : 0 < μ₁) (hα₁ : 0 < α₁) (hμ₂ : 0 < μ₂) (hα₂ : 0 < α₂)
    (s : ℂ) :
    mellin (mellinMulConv
        (mellinPowPDF k₁ (fun z : ℝ ↦ (shiftedExpPDF μ₁ α₁ z : ℂ)))
        (mellinPowPDF k₂ (fun z : ℝ ↦ (shiftedExpPDF μ₂ α₂ z : ℂ)))) s =
      (μ₁ : ℂ) ^ (k₁ : ℂ) * (μ₂ : ℂ) ^ (k₂ : ℂ) *
        Complex.exp (((k₁ : ℝ) * α₁ * μ₁ + (k₂ : ℝ) * α₂ * μ₂ : ℝ) : ℂ) *
        complexUpperGamma s (α₁ * μ₁) ^ k₁ * complexUpperGamma s (α₂ * μ₂) ^ k₂ *
        ((μ₁ ^ k₁ * μ₂ ^ k₂ : ℝ) : ℂ) ^ (-s) := by
  have hμ₁_ne : (μ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₁.ne'
  have hμ₂_ne : (μ₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₂.ne'
  rw [mellin_mellinMulConv
      (mellinConvergent_mellinPowPDF_shiftedExp hk₁ hμ₁ hα₁ s)
      (mellinConvergent_mellinPowPDF_shiftedExp hk₂ hμ₂ hα₂ s),
    mellin_mellinPowPDF_shiftedExp hk₁ hμ₁ hα₁ s, mellin_mellinPowPDF_shiftedExp hk₂ hμ₂ hα₂ s]
  have hp₁ : (μ₁ : ℂ) ^ (((1 : ℂ) - s) * (k₁ : ℂ)) =
      (μ₁ : ℂ) ^ (k₁ : ℂ) * (μ₁ : ℂ) ^ (-s * (k₁ : ℂ)) := by
    rw [← Complex.cpow_add _ _ hμ₁_ne]; congr 1; ring
  have hp₂ : (μ₂ : ℂ) ^ (((1 : ℂ) - s) * (k₂ : ℂ)) =
      (μ₂ : ℂ) ^ (k₂ : ℂ) * (μ₂ : ℂ) ^ (-s * (k₂ : ℂ)) := by
    rw [← Complex.cpow_add _ _ hμ₂_ne]; congr 1; ring
  have hprod_pow : ((μ₁ ^ k₁ * μ₂ ^ k₂ : ℝ) : ℂ) ^ (-s) =
      (μ₁ : ℂ) ^ (-s * (k₁ : ℂ)) * (μ₂ : ℂ) ^ (-s * (k₂ : ℂ)) := by
    rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (pow_nonneg hμ₁.le k₁)
      (pow_nonneg hμ₂.le k₂) (-s), ofReal_pow_cpow hμ₁ k₁ (-s), ofReal_pow_cpow hμ₂ k₂ (-s)]
  have hexp : Complex.exp (((k₁ : ℝ) * α₁ * μ₁ : ℝ) : ℂ) *
      Complex.exp (((k₂ : ℝ) * α₂ * μ₂ : ℝ) : ℂ) =
      Complex.exp (((k₁ : ℝ) * α₁ * μ₁ + (k₂ : ℝ) * α₂ * μ₂ : ℝ) : ℂ) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hp₁, hp₂, hprod_pow, ← hexp]; simp only [mul_assoc, mul_left_comm, mul_comm]

/-- A continuous function on `ℝ` bounded by `C / y ^ 2` for `1 ≤ |y|` is Lebesgue integrable
on `ℝ`. -/
theorem integrable_of_continuous_of_norm_le_inv_sq {f : ℝ → ℂ} (hf_cont : Continuous f)
    {C : ℝ} (hbound : ∀ y : ℝ, 1 ≤ |y| → ‖f y‖ ≤ C / y ^ 2) : Integrable f volume := by
  have hint_pos : IntegrableOn f (Ioi 1) := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
      C).mono' hf_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
    have hy1 : 1 ≤ |y| := by rw [abs_of_pos (zero_lt_one.trans hy)]; exact hy.le
    calc
      ‖f y‖ ≤ C / y ^ 2 := hbound y hy1
      _ = C * y ^ (-2 : ℝ) := by
        rw [div_eq_mul_inv, Real.rpow_neg (zero_lt_one.trans hy).le, Real.rpow_two]
  have hint_neg : IntegrableOn f (Iio (-1)) := by
    have hpos_neg : IntegrableOn (fun y : ℝ ↦ f (-y)) (Ioi 1) := by
      refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
        C).mono' (hf_cont.comp continuous_neg).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y (hy : 1 < y)
      have hy1 : 1 ≤ |-y| := by rw [abs_neg, abs_of_pos (zero_lt_one.trans hy)]; exact hy.le
      calc
        ‖f (-y)‖ ≤ C / (-y) ^ 2 := hbound (-y) hy1
        _ = C * y ^ (-2 : ℝ) := by
          rw [neg_sq, div_eq_mul_inv, Real.rpow_neg (zero_lt_one.trans hy).le, Real.rpow_two]
    have hpre : ((Homeomorph.neg ℝ) : ℝ → ℝ) ⁻¹' (Iio (-1 : ℝ)) = Ioi (1 : ℝ) := by ext y; simp
    rw [← hpre] at hpos_neg
    exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mp hpos_neg
  have huniv : (univ : Set ℝ) = Iio (-1) ∪ (Icc (-1) 1 ∪ Ioi 1) := by
    ext y; simp only [mem_univ, mem_union, mem_Iio, mem_Icc, mem_Ioi, true_iff]
    rcases lt_or_ge y (-1) with h1 | h1
    · exact Or.inl h1
    · rcases le_or_gt y 1 with h2 | h2
      · exact Or.inr (Or.inl ⟨h1, h2⟩)
      · exact Or.inr (Or.inr h2)
  rw [← integrableOn_univ, huniv]
  exact hint_neg.union (hf_cont.continuousOn.integrableOn_Icc.union hint_pos)

/-- Continuity along vertical lines `Re(s) = γ` of the Mellin transform of `mellinPowPDF k`. -/
theorem continuous_mellin_mellinPowPDF_vertical {k : ℕ} (hk : 1 ≤ k)
    {μ α : ℝ} (hμ : 0 < μ) (hα : 0 < α) (γ : ℝ) :
    Continuous (fun y : ℝ ↦
      mellin (mellinPowPDF k (fun u : ℝ ↦ (shiftedExpPDF μ α u : ℂ)))
        ((γ : ℂ) + (y : ℂ) * I)) := by
  simp_rw [mellin_mellinPowPDF_shiftedExp hk hμ hα]
  have hre : 0 < ((μ : ℝ) : ℂ).re := hμ
  refine Continuous.mul ?_ ((continuous_complexUpperGamma_vertical γ (mul_pos hα hμ)).pow k)
  exact (continuous_const.cpow (by fun_prop) (fun _ ↦ Or.inl hre)).mul continuous_const

/-- Vertical decay bound `‖mellin (mellinPowPDF k ...) (γ + y * I)‖ ≤ C / |y| ^ k` for
`1 ≤ |y|`. -/
theorem norm_mellin_mellinPowPDF_vertical_le {k : ℕ} (hk : 1 ≤ k)
    {μ α : ℝ} (hμ : 0 < μ) (hα : 0 < α) (γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ |y| →
      ‖mellin (mellinPowPDF k (fun u : ℝ ↦ (shiftedExpPDF μ α u : ℂ)))
        ((γ : ℂ) + (y : ℂ) * I)‖ ≤ C / |y| ^ k := by
  have hβ : 0 < α * μ := mul_pos hα hμ
  set B : ℝ := Real.upperIncompleteGamma (γ + 1) (α * μ) + (α * μ) ^ γ * Real.exp (-(α * μ))
  have hB : 0 ≤ B := add_nonneg (Real.upperIncompleteGamma_nonneg _ _)
    (mul_nonneg (Real.rpow_nonneg hβ.le _) (Real.exp_nonneg _))
  set A : ℝ := μ ^ ((1 - γ) * (k : ℝ)) * Real.exp ((k : ℝ) * α * μ)
  have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hμ.le _) (Real.exp_nonneg _)
  refine ⟨A * B ^ k, mul_nonneg hA (pow_nonneg hB k), fun y hy ↦ ?_⟩
  rw [mellin_mellinPowPDF_shiftedExp hk hμ hα]
  have hnorm_pref : ‖(μ : ℂ) ^ (((1 : ℂ) - ((γ : ℂ) + (y : ℂ) * I)) * (k : ℂ)) *
      Complex.exp (((k : ℝ) * α * μ : ℝ) : ℂ)‖ = A := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hμ, ← Complex.ofReal_exp,
      Complex.norm_of_nonneg (Real.exp_pos _).le]; congr 2; simp [sub_mul]
  rw [norm_mul, hnorm_pref, norm_pow]
  calc
    A * ‖complexUpperGamma ((γ : ℂ) + (y : ℂ) * I) (α * μ)‖ ^ k
      ≤ A * (B / |y|) ^ k := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_complexUpperGamma_le_of_one_le_abs γ hβ hy) k) hA
    _ = A * B ^ k / |y| ^ k := by rw [div_pow, mul_div_assoc]

/-- Continuity along vertical lines `Re(s) = γ` of the two-group product Mellin transform. -/
theorem continuous_mellin_twoGroup_vertical {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {μ₁ α₁ μ₂ α₂ : ℝ} (hμ₁ : 0 < μ₁) (hα₁ : 0 < α₁) (hμ₂ : 0 < μ₂) (hα₂ : 0 < α₂) (γ : ℝ) :
    Continuous (fun y : ℝ ↦ mellin (mellinMulConv
      (mellinPowPDF k₁ (fun u : ℝ ↦ (shiftedExpPDF μ₁ α₁ u : ℂ)))
      (mellinPowPDF k₂ (fun u : ℝ ↦ (shiftedExpPDF μ₂ α₂ u : ℂ))))
      ((γ : ℂ) + (y : ℂ) * I)) := by
  have hmul : (fun y : ℝ ↦ mellin (mellinMulConv (mellinPowPDF k₁ (shEPDFC μ₁ α₁))
      (mellinPowPDF k₂ (shEPDFC μ₂ α₂))) ((γ : ℂ) + (y : ℂ) * I)) =
      fun y : ℝ ↦ mellin (mellinPowPDF k₁ (shEPDFC μ₁ α₁)) ((γ : ℂ) + (y : ℂ) * I) *
        mellin (mellinPowPDF k₂ (shEPDFC μ₂ α₂)) ((γ : ℂ) + (y : ℂ) * I) := funext fun y ↦
    mellin_mellinMulConv (mellinConvergent_mellinPowPDF_shiftedExp hk₁ hμ₁ hα₁ _)
      (mellinConvergent_mellinPowPDF_shiftedExp hk₂ hμ₂ hα₂ _)
  rw [hmul]
  exact (continuous_mellin_mellinPowPDF_vertical hk₁ hμ₁ hα₁ γ).mul
    (continuous_mellin_mellinPowPDF_vertical hk₂ hμ₂ hα₂ γ)

/-- Vertical decay bound `‖mellin (mellinMulConv ...) (γ + y * I)‖ ≤ C / |y| ^ (k₁ + k₂)`
for `1 ≤ |y|`. -/
theorem norm_mellin_twoGroup_vertical_le {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {μ₁ α₁ μ₂ α₂ : ℝ} (hμ₁ : 0 < μ₁) (hα₁ : 0 < α₁) (hμ₂ : 0 < μ₂) (hα₂ : 0 < α₂) (γ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y : ℝ, 1 ≤ |y| → ‖mellin (mellinMulConv
      (mellinPowPDF k₁ (fun u : ℝ ↦ (shiftedExpPDF μ₁ α₁ u : ℂ)))
      (mellinPowPDF k₂ (fun u : ℝ ↦ (shiftedExpPDF μ₂ α₂ u : ℂ))))
      ((γ : ℂ) + (y : ℂ) * I)‖ ≤ C / |y| ^ (k₁ + k₂) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := norm_mellin_mellinPowPDF_vertical_le hk₁ hμ₁ hα₁ γ
  obtain ⟨C₂, hC₂, hb₂⟩ := norm_mellin_mellinPowPDF_vertical_le hk₂ hμ₂ hα₂ γ
  refine ⟨C₁ * C₂, mul_nonneg hC₁ hC₂, fun y hy ↦ ?_⟩
  rw [mellin_mellinMulConv (mellinConvergent_mellinPowPDF_shiftedExp hk₁ hμ₁ hα₁ _)
    (mellinConvergent_mellinPowPDF_shiftedExp hk₂ hμ₂ hα₂ _), norm_mul]
  calc
    _ ≤ (C₁ / |y| ^ k₁) * (C₂ / |y| ^ k₂) := mul_le_mul (hb₁ y hy) (hb₂ y hy) (norm_nonneg _)
      (div_nonneg hC₁ (pow_nonneg (zero_lt_one.trans_le hy).le k₁))
    _ = C₁ * C₂ / |y| ^ (k₁ + k₂) := by rw [div_mul_div_comm, ← pow_add]

/-- Unconditional vertical integrability of the Mellin transform of the $k$-fold shifted
exponential product density for `2 ≤ k`. -/
theorem verticalIntegrable_mellin_mellinPowPDF_shiftedExp {k : ℕ} (hk : 2 ≤ k)
    {μ α : ℝ} (hμ : 0 < μ) (hα : 0 < α) (γ : ℝ) :
    Complex.VerticalIntegrable
      (mellin (mellinPowPDF k (fun z : ℝ ↦ (shiftedExpPDF μ α z : ℂ)))) γ := by
  have hk1 : 1 ≤ k := le_trans (by norm_num) hk
  obtain ⟨C, hC, hbound⟩ := norm_mellin_mellinPowPDF_vertical_le hk1 hμ hα γ
  refine integrable_of_continuous_of_norm_le_inv_sq (C := C)
    (continuous_mellin_mellinPowPDF_vertical hk1 hμ hα γ) fun y hy ↦ ?_
  calc
    _ ≤ C / |y| ^ k := hbound y hy
    _ ≤ C / y ^ 2 := by
      have hy2 : y ^ 2 ≤ |y| ^ k := by rw [← sq_abs]; exact pow_le_pow_right₀ hy hk
      exact div_le_div_of_nonneg_left hC
        (sq_pos_of_ne_zero (abs_pos.mp (zero_lt_one.trans_le hy))) hy2

/-- Unconditional vertical integrability of the Mellin transform of the two-group shifted
exponential product density for `1 ≤ k₁`, `1 ≤ k₂`. -/
theorem verticalIntegrable_mellin_twoGroupProduct_shiftedExp
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {μ₁ α₁ μ₂ α₂ : ℝ} (hμ₁ : 0 < μ₁) (hα₁ : 0 < α₁) (hμ₂ : 0 < μ₂) (hα₂ : 0 < α₂)
    (γ : ℝ) :
    Complex.VerticalIntegrable (mellin (mellinMulConv
      (mellinPowPDF k₁ (fun z : ℝ ↦ (shiftedExpPDF μ₁ α₁ z : ℂ)))
      (mellinPowPDF k₂ (fun z : ℝ ↦ (shiftedExpPDF μ₂ α₂ z : ℂ))))) γ := by
  obtain ⟨C, hC, hb⟩ := norm_mellin_twoGroup_vertical_le hk₁ hk₂ hμ₁ hα₁ hμ₂ hα₂ γ
  refine integrable_of_continuous_of_norm_le_inv_sq (C := C)
    (continuous_mellin_twoGroup_vertical hk₁ hk₂ hμ₁ hα₁ hμ₂ hα₂ γ) fun y hy ↦ ?_
  calc
    _ ≤ C / |y| ^ (k₁ + k₂) := hb y hy
    _ ≤ C / y ^ 2 := by
      have hy2 : y ^ 2 ≤ |y| ^ (k₁ + k₂) := by rw [← sq_abs]; exact pow_le_pow_right₀ hy (by omega)
      exact div_le_div_of_nonneg_left hC
        (sq_pos_of_ne_zero (abs_pos.mp (zero_lt_one.trans_le hy))) hy2

/-- Measurability, uniform bound, lower support bound, and continuity on `(0, ∞)` of
`mellinMulConv`. -/
theorem mellinMulConv_step_props {g h : ℝ → ℂ} {a₀ b₀ Cg Ch : ℝ}
    (ha₀ : 0 < a₀) (hb₀ : 0 < b₀) (hCg : 0 ≤ Cg)
    (hg_meas : Measurable g) (hh_meas : Measurable h)
    (hg_bdd : ∀ x : ℝ, ‖g x‖ ≤ Cg) (hh_bdd : ∀ t : ℝ, ‖h t‖ ≤ Ch)
    (hg_supp : ∀ x : ℝ, x < a₀ → g x = 0) (hh_supp : ∀ t : ℝ, t < b₀ → h t = 0)
    (hg_cont : ∀ x : ℝ, a₀ < x → ContinuousAt g x)
    (hh_int : IntegrableOn (fun t : ℝ ↦ ‖h t‖) (Ioi 0)) :
    Measurable (mellinMulConv g h) ∧
      (∀ z : ℝ, ‖mellinMulConv g h z‖ ≤ Cg * b₀⁻¹ * ∫ t : ℝ in Ioi 0, ‖h t‖) ∧
      (∀ z : ℝ, z < a₀ * b₀ → mellinMulConv g h z = 0) ∧
      ContinuousOn (mellinMulConv g h) (Ioi 0) := by
  have hmconv_fn : mellinMulConv g h =
      fun z : ℝ ↦ ∫ t : ℝ in Ioi 0, (t : ℝ)⁻¹ • (g (z / t) * h t) :=
    funext (mellinMulConv_eq_integral g h)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmconv_fn]
    have hmeas_prod : Measurable (fun p : ℝ × ℝ ↦ (p.2 : ℝ)⁻¹ • (g (p.1 / p.2) * h p.2)) := by
      fun_prop
    exact (hmeas_prod.stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi 0))).measurable
  · intro z; rw [mellinMulConv_eq_integral]
    have hbound_fn : ∀ t ∈ Ioi (0 : ℝ), ‖(t : ℝ)⁻¹ • (g (z / t) * h t)‖ ≤ Cg * b₀⁻¹ * ‖h t‖ := by
      intro t ht; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht, norm_mul]
      by_cases htb : t < b₀
      · simp [hh_supp t htb]
      · calc
          t⁻¹ * (‖g (z / t)‖ * ‖h t‖) ≤ b₀⁻¹ * (Cg * ‖h t‖) :=
            mul_le_mul (inv_anti₀ hb₀ (not_lt.1 htb))
              (mul_le_mul_of_nonneg_right (hg_bdd _) (norm_nonneg _))
              (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (inv_nonneg.mpr hb₀.le)
          _ = Cg * b₀⁻¹ * ‖h t‖ := by ring
    calc
      ‖∫ t : ℝ in Ioi 0, (t : ℝ)⁻¹ • (g (z / t) * h t)‖
        ≤ ∫ t : ℝ in Ioi 0, ‖(t : ℝ)⁻¹ • (g (z / t) * h t)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t : ℝ in Ioi 0, Cg * b₀⁻¹ * ‖h t‖ := by
        refine setIntegral_mono_on ?_ (hh_int.const_mul _) measurableSet_Ioi hbound_fn
        refine (hh_int.const_mul (Cg * b₀⁻¹)).mono'
          ((measurable_id.inv.smul
            ((hg_meas.comp (measurable_const.div measurable_id)).mul
            hh_meas)).norm).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [norm_norm]; exact hbound_fn t ht
      _ = Cg * b₀⁻¹ * ∫ t : ℝ in Ioi 0, ‖h t‖ := integral_const_mul _ _
  · intro z hz; rw [mellinMulConv_eq_integral]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t (ht : 0 < t) ↦ ?_
    by_cases htb : t < b₀
    · rw [hh_supp t htb, mul_zero, smul_zero]
    · have hzt : z / t < a₀ := by
        rw [div_lt_iff₀ ht]; nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 htb) ha₀.le]
      rw [hg_supp (z / t) hzt, zero_mul, smul_zero]
  · intro z₀ (hz₀ : 0 < z₀); refine ContinuousAt.continuousWithinAt ?_
    let b₁ : ℝ := 2 * z₀
    let M : ℝ := max b₀ (b₁ / a₀) + 1
    let F : ℝ → ℝ → ℂ := fun z t ↦ (t : ℝ)⁻¹ • (g (z / t) * h t)
    have heq : ∀ᶠ z in 𝓝 z₀, mellinMulConv g h z = ∫ t : ℝ in Ioc b₀ M, F z t := by
      filter_upwards [Ioo_mem_nhds (half_lt_self hz₀) (by linarith : z₀ < b₁)] with z hz
      rw [mellinMulConv_eq_integral, ← integral_indicator measurableSet_Ioi,
        ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [(volume : Measure ℝ).ae_ne b₀] with t (ht_ne : t ≠ b₀)
      by_cases ht : t ∈ Ioc b₀ M
      · simp [F, ht, hb₀.trans ht.1]
      · rw [indicator_of_notMem ht]
        by_cases ht0 : t ∈ Ioi (0 : ℝ)
        · rw [indicator_of_mem ht0]
          by_cases htb : t < b₀
          · rw [hh_supp t htb, mul_zero, smul_zero]
          · have htM : M < t := not_le.1 fun hle ↦
              ht ⟨lt_of_le_of_ne (not_lt.1 htb) (Ne.symm ht_ne), hle⟩
            have hzt : z / t < a₀ := by
              rw [div_lt_iff₀ ht0]
              have hb_lt : b₁ / a₀ < t :=
                lt_of_le_of_lt (le_max_right _ _) (htM.trans' (lt_add_one _))
              nlinarith [(div_lt_iff₀ ha₀).1 hb_lt, hz.2]
            rw [hg_supp (z / t) hzt, zero_mul, smul_zero]
        · rw [indicator_of_notMem ht0]
    refine (continuousAt_of_dominated (bound := fun _ : ℝ ↦ b₀⁻¹ * (Cg * Ch)) ?_ ?_ ?_ ?_).congr
      (heq.mono fun _ h ↦ h.symm)
    · refine Filter.Eventually.of_forall fun z ↦ Measurable.aestronglyMeasurable ?_
      exact measurable_id.inv.smul
        ((hg_meas.comp (measurable_const.div measurable_id)).mul hh_meas)
    · refine Filter.Eventually.of_forall fun z ↦ ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hb₀.trans ht.1), norm_mul]
      exact mul_le_mul (inv_anti₀ hb₀ ht.1.le)
        (mul_le_mul (hg_bdd _) (hh_bdd _) (norm_nonneg _) hCg)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (inv_nonneg.mpr hb₀.le)
    · exact integrableOn_const (hs := measure_Ioc_lt_top.ne)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae ((volume : Measure ℝ).ae_ne (z₀ / a₀))] with t ht (ht_ne : t ≠ z₀ / a₀)
      have ht0 : 0 < t := hb₀.trans ht.1
      have hdiv_ne : z₀ / t ≠ a₀ := fun h ↦ ht_ne (by
        rw [div_eq_iff ht0.ne'] at h; rw [eq_div_iff ha₀.ne']; linarith)
      have hcont_g : ContinuousAt (fun z : ℝ ↦ g (z / t)) z₀ := by
        rcases lt_or_gt_of_ne hdiv_ne with hlt | hgt
        · have hev : (fun z : ℝ ↦ g (z / t)) =ᶠ[𝓝 z₀] fun _ ↦ 0 := by
            filter_upwards [(isOpen_lt (continuous_id.div_const t) continuous_const).mem_nhds hlt]
              with z hz
            exact hg_supp (z / t) hz
          exact continuousAt_const.congr (hev.mono fun _ h ↦ h.symm)
        · exact ContinuousAt.comp (g := g) (f := fun z : ℝ ↦ z / t)
            (hg_cont (z₀ / t) hgt) (continuousAt_id.div_const t)
      exact continuousAt_const.fun_smul (hcont_g.fun_mul continuousAt_const)

private lemma mconv_withDensity_eq {f g : ℝ → ℝ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    (hf_nonneg : ∀ x : ℝ, 0 ≤ f x) (hg_nonneg : ∀ y : ℝ, 0 ≤ g y)
    (hf_supp : ∀ x : ℝ, x ≤ 0 → f x = 0) (hg_supp : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hμ : IsProbabilityMeasure (volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (f x))))
    (hν : IsProbabilityMeasure (volume.withDensity (fun y : ℝ ↦ ENNReal.ofReal (g y)))) :
    (volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (f x))) ∗ₘ
      (volume.withDensity (fun y : ℝ ↦ ENNReal.ofReal (g y))) = volume.withDensity (fun z : ℝ ↦
        ENNReal.ofReal (mellinMulConv (fun u : ℝ ↦ (f u : ℂ)) (fun u : ℝ ↦ (g u : ℂ)) z).re) := by
  let μ := volume.withDensity (fun x : ℝ ↦ ENNReal.ofReal (f x))
  let ν := volume.withDensity (fun y : ℝ ↦ ENNReal.ofReal (g y))
  let H : ℝ → ℝ≥0∞ := fun z ↦ ∫⁻ y : ℝ in Ioi 0, ENNReal.ofReal (y⁻¹ * f (z / y) * g y)
  have hH_meas : Measurable H := (ENNReal.measurable_ofReal.comp
      ((measurable_snd.inv.mul (hf_meas.comp (measurable_fst.div measurable_snd))).mul
        (hg_meas.comp measurable_snd))).lintegral_prod_right'
  have hconv_apply : ∀ S : Set ℝ, MeasurableSet S →
      (μ ∗ₘ ν) S = ∫⁻ z : ℝ in Ioi 0, S.indicator 1 z * H z := by
    intro S hS
    rw [← lintegral_indicator_one hS,
      Measure.lintegral_mconv (f := S.indicator 1) (measurable_const.indicator hS)]
    have hg_meas' : Measurable (fun y : ℝ ↦ ENNReal.ofReal (g y)) :=
      ENNReal.measurable_ofReal.comp hg_meas
    have hf_meas' : Measurable (fun x : ℝ ↦ ENNReal.ofReal (f x)) :=
      ENNReal.measurable_ofReal.comp hf_meas
    have hinner_d : (fun x : ℝ ↦ ∫⁻ y : ℝ, S.indicator 1 (x * y) ∂ν) =
        fun x : ℝ ↦ ∫⁻ y : ℝ, S.indicator 1 (x * y) * ENNReal.ofReal (g y) ∂volume := by
      ext x; dsimp only [ν]
      have hl := lintegral_withDensity_eq_lintegral_mul volume hg_meas'
        (by fun_prop : Measurable fun y : ℝ ↦ S.indicator 1 (x * y))
      simpa only [Pi.mul_apply, mul_comm] using hl
    have houter_meas :
        Measurable (fun x : ℝ ↦ ∫⁻ y : ℝ, S.indicator 1 (x * y) * ENNReal.ofReal (g y)) :=
      (((measurable_const.indicator hS).comp measurable_mul).mul
        (hg_meas'.comp measurable_snd)).lintegral_prod_right'
    have houter_lint := lintegral_withDensity_eq_lintegral_mul volume hf_meas' houter_meas
    simp only [Pi.mul_apply] at houter_lint
    rw [hinner_d]; dsimp only [μ]; rw [houter_lint]
    have houter : (∫⁻ x : ℝ, ENNReal.ofReal (f x) *
        ∫⁻ y : ℝ, (S.indicator 1 (x * y) * ENNReal.ofReal (g y)) ∂volume) =
        ∫⁻ x : ℝ in Ioi 0, ∫⁻ y : ℝ in Ioi 0,
          ENNReal.ofReal (f x) * ENNReal.ofReal (g y) * S.indicator 1 (x * y) := by
      rw [← lintegral_indicator measurableSet_Ioi]; congr 1 with x
      by_cases hx : 0 < x
      · rw [indicator_of_mem (s := Ioi 0) hx, ← lintegral_indicator measurableSet_Ioi,
          ← lintegral_const_mul _ (by fun_prop)]; congr 1 with y
        by_cases hy : 0 < y
        · rw [indicator_of_mem (s := Ioi 0) hy]; ring
        · rw [indicator_of_notMem (s := Ioi 0) hy, hg_supp y (not_lt.1 hy), ENNReal.ofReal_zero,
            mul_zero, mul_zero]
      · rw [indicator_of_notMem (s := Ioi 0) hx, hf_supp x (not_lt.1 hx), ENNReal.ofReal_zero,
          zero_mul]
    rw [houter, lintegral_lintegral_swap (by fun_prop)]
    have hinner_swap : (∫⁻ y : ℝ in Ioi 0, ∫⁻ x : ℝ in Ioi 0,
        ENNReal.ofReal (f x) * ENNReal.ofReal (g y) * S.indicator 1 (x * y)) =
        ∫⁻ y : ℝ in Ioi 0, ∫⁻ z : ℝ in Ioi 0,
          S.indicator 1 z * ENNReal.ofReal (y⁻¹ * f (z / y) * g y) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun y (hy : 0 < y) ↦ ?_
      set φ : ℝ → ℝ≥0∞ := fun z ↦ S.indicator 1 z * ENNReal.ofReal (y⁻¹ * f (z / y) * g y)
      have hφ_meas : Measurable φ := by
        refine (measurable_const.indicator hS).mul (ENNReal.measurable_ofReal.comp ?_)
        exact (measurable_const.mul (hf_meas.comp (measurable_id.div_const y))).mul
          measurable_const
      have hmap : Measure.map (· * y) (volume.restrict (Ioi 0)) =
          ENNReal.ofReal y⁻¹ • volume.restrict (Ioi 0) := by
        ext T hT
        rw [Measure.map_apply (measurable_mul_const y) hT,
          Measure.restrict_apply ((measurable_mul_const y) hT),
          smul_apply, smul_eq_mul, Measure.restrict_apply hT]
        have hpre : ((· * y) ⁻¹' T) ∩ Ioi 0 = (· * y) ⁻¹' (T ∩ Ioi 0) := by
          ext x; simp [mem_Ioi, mul_pos_iff_of_pos_right hy]
        rw [hpre, ← Measure.map_apply (measurable_mul_const y) (hT.inter measurableSet_Ioi),
          Real.map_volume_mul_right hy.ne', smul_apply, smul_eq_mul,
          abs_of_pos (inv_pos.mpr hy)]
      have hcov : (∫⁻ z : ℝ in Ioi 0, φ z) = ENNReal.ofReal y * ∫⁻ x : ℝ in Ioi 0, φ (x * y) := by
        have hlint := lintegral_map (μ := volume.restrict (Ioi 0)) hφ_meas (measurable_mul_const y)
        rw [hmap, lintegral_smul_measure, ENNReal.ofReal_inv_of_pos hy] at hlint
        rw [← hlint, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel
          (ENNReal.ofReal_pos.mpr hy).ne' ENNReal.ofReal_ne_top, one_mul]
      have hmul := lintegral_const_mul (ENNReal.ofReal y) (hφ_meas.comp (measurable_mul_const y))
        (μ := volume.restrict (Ioi 0))
      dsimp only [Function.comp_def] at hmul
      rw [hcov, ← hmul]
      refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
      dsimp only [φ]
      rw [mul_div_cancel_right₀ x hy.ne',
        ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hy.le) (hf_nonneg x)),
        ENNReal.ofReal_mul (inv_nonneg.mpr hy.le), ENNReal.ofReal_inv_of_pos hy]
      calc
        _ = (ENNReal.ofReal y * (ENNReal.ofReal y)⁻¹) *
            (ENNReal.ofReal (f x) * ENNReal.ofReal (g y) * S.indicator 1 (x * y)) := by
          rw [ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hy).ne' ENNReal.ofReal_ne_top,
            one_mul]
        _ = _ := by ring
    rw [hinner_swap, lintegral_lintegral_swap (by fun_prop)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun z _ ↦ ?_
    rw [lintegral_const_mul _ (by fun_prop)]
  have hH_ae_lt : ∀ᵐ z : ℝ ∂volume.restrict (Ioi 0), H z ≠ ∞ := by
    have h1 : (μ ∗ₘ ν) univ = 1 := by
      rw [Measure.mconv, Measure.map_apply measurable_mul MeasurableSet.univ, preimage_univ,
        Measure.prod_apply MeasurableSet.univ]; simp [measure_univ]
    rw [hconv_apply univ MeasurableSet.univ] at h1
    simp only [indicator_univ, Pi.one_apply, one_mul] at h1
    exact (ae_lt_top hH_meas (by rw [h1]; exact ENNReal.one_ne_top)).mono fun _ h ↦ h.ne
  ext S hS
  rw [hconv_apply S hS, withDensity_apply _ hS]
  have hsplit : (∫⁻ z : ℝ in S, ENNReal.ofReal
      (mellinMulConv (fun u : ℝ ↦ (f u : ℂ)) (fun u : ℝ ↦ (g u : ℂ)) z).re) =
      ∫⁻ z : ℝ in Ioi 0, S.indicator 1 z * ENNReal.ofReal
        (mellinMulConv (fun u : ℝ ↦ (f u : ℂ)) (fun u : ℝ ↦ (g u : ℂ)) z).re := by
    rw [← lintegral_indicator hS, ← lintegral_indicator measurableSet_Ioi]; congr 1 with z
    by_cases hz : 0 < z
    · by_cases hzS : z ∈ S <;> simp [hz, hzS]
    · have hzero_conv : mellinMulConv (fun u : ℝ ↦ (f u : ℂ)) (fun u : ℝ ↦ (g u : ℂ)) z = 0 := by
        rw [mellinMulConv_eq_integral]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t (ht : 0 < t) ↦ ?_
        rw [hf_supp (z / t) (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hz) ht.le),
          Complex.ofReal_zero, zero_mul, smul_zero]
      simp [hz, hzero_conv]
  rw [hsplit]
  refine lintegral_congr_ae ?_
  filter_upwards [hH_ae_lt, ae_restrict_mem measurableSet_Ioi] with z hHz (hz : 0 < z)
  congr 1
  have hinner_eq : (mellinMulConv (fun u : ℝ ↦ (f u : ℂ)) (fun u : ℝ ↦ (g u : ℂ)) z).re =
      ∫ y : ℝ in Ioi 0, y⁻¹ * f (z / y) * g y := by
    rw [mellinMulConv_eq_integral]
    have hcast : ∀ y : ℝ, (y : ℝ)⁻¹ • ((f (z / y) : ℂ) * (g y : ℂ)) =
        (((y⁻¹ * f (z / y) * g y : ℝ) : ℂ)) := fun y ↦ by
      rw [Complex.real_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1; ring
    have hint : ∫ y : ℝ in Ioi 0, (((y⁻¹ * f (z / y) * g y : ℝ) : ℂ)) =
        ((∫ y : ℝ in Ioi 0, y⁻¹ * f (z / y) * g y : ℝ) : ℂ) := integral_ofReal (𝕜 := ℂ)
    simp_rw [hcast]; rw [hint, Complex.ofReal_re]
  have hnonneg_y : ∀ y : ℝ, 0 ≤ y⁻¹ * f (z / y) * g y := fun y ↦ by
    by_cases hy : 0 ≤ y
    · exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hy) (hf_nonneg _)) (hg_nonneg _)
    · rw [hg_supp y (le_of_lt (not_le.1 hy)), mul_zero]
  have hint_y : IntegrableOn (fun y : ℝ ↦ y⁻¹ * f (z / y) * g y) (Ioi 0) :=
    ⟨((measurable_id.inv.mul (hf_meas.comp (measurable_const.div measurable_id))).mul
      hg_meas).aestronglyMeasurable,
      by simp_rw [HasFiniteIntegral, Real.eNorm_of_nonneg (hnonneg_y _)]; exact Ne.lt_top hHz⟩
  rw [hinner_eq, ofReal_integral_eq_lintegral_ofReal hint_y (Filter.Eventually.of_forall hnonneg_y)]

/-- Regularity, support, boundedness, and integrability properties of `mellinPowPDF k`
for `shiftedExpPDF`. -/
theorem mellinPowPDF_shiftedExp_props {k : ℕ} (hk : 1 ≤ k) {μ α : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) :
    Measurable (mellinPowPDF k (fun u : ℝ ↦ (shiftedExpPDF μ α u : ℂ))) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, ‖mellinPowPDF k (fun u : ℝ ↦ (shiftedExpPDF μ α u : ℂ)) z‖ ≤ C) ∧
      (∀ z : ℝ, z < α ^ k → mellinPowPDF k (fun u : ℝ ↦ (shiftedExpPDF μ α u : ℂ)) z = 0) ∧
      (∀ z : ℝ, α ^ k < z →
        ContinuousAt (mellinPowPDF k (fun u : ℝ ↦ (shiftedExpPDF μ α u : ℂ))) z) ∧
      IntegrableOn
        (fun t : ℝ ↦ ‖mellinPowPDF k (fun u : ℝ ↦ (shiftedExpPDF μ α u : ℂ)) t‖) (Ioi 0) ∧
      (2 ≤ k → ContinuousOn (mellinPowPDF k (fun u : ℝ ↦ (shiftedExpPDF μ α u : ℂ))) (Ioi 0)) := by
  have hint1 : IntegrableOn (fun t : ℝ ↦ ‖shEPDFC μ α t‖) (Ioi 0) := by
    have hmc := (mellinConvergent_shiftedExpPDF hμ hα 1).norm
    simp only [sub_self, Complex.cpow_zero, one_smul] at hmc; exact hmc
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  induction m with
  | zero =>
    refine ⟨?_, ⟨μ, hμ.le, ?_⟩, ?_, ?_, ?_, fun h ↦ by omega⟩
    · simp only [mellinPowPDF_one]; exact Complex.measurable_ofReal.comp (measurable_shiftedExpPDF
    μ α)
    · intro z; simp only [mellinPowPDF_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (shiftedExpPDF_nonneg hμ.le α z)]; exact shiftedExpPDF_le hμ.le α z
    · intro z hz; rw [pow_one] at hz
      simp only [mellinPowPDF_one, shiftedExpPDF_of_lt hz, Complex.ofReal_zero]
    · intro z hz; rw [pow_one] at hz
      have hev : mellinPowPDF 1 (shEPDFC μ α) =ᶠ[𝓝 z]
          fun u : ℝ ↦ ((μ * Real.exp (-(u - α) * μ) : ℝ) : ℂ) := by
        filter_upwards [isOpen_Ioi.mem_nhds hz] with u hu
        simp only [mellinPowPDF_one, shEPDFC, shiftedExpPDF_of_le hu.le]
      exact (by fun_prop : ContinuousAt (fun u : ℝ ↦
        ((μ * Real.exp (-(u - α) * μ) : ℝ) : ℂ)) z).congr (hev.mono fun _ h ↦ h.symm)
    · simpa only [mellinPowPDF_one] using hint1
  | succ n ih =>
    obtain ⟨hm, ⟨C, hC, hbdd⟩, hsupp, hcont, _, _⟩ := ih (Nat.succ_le_succ (Nat.zero_le n))
    have hstep := mellinMulConv_step_props (pow_pos hα (n + 1)) hα hC (Ch := μ) hm
      (Complex.measurable_ofReal.comp (measurable_shiftedExpPDF μ α)) hbdd
      (fun t : ℝ ↦ by
        dsimp only [Function.comp_apply]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (shiftedExpPDF_nonneg hμ.le α t)]
        exact shiftedExpPDF_le hμ.le α t)
      hsupp (fun (t : ℝ) (ht : t < α) ↦ by
        dsimp only [Function.comp_apply]; rw [shiftedExpPDF_of_lt ht, Complex.ofReal_zero])
      hcont hint1
    rw [mellinPowPDF_succ_succ, pow_succ]
    refine ⟨hstep.1, ⟨C * α⁻¹ * ∫ t : ℝ in Ioi 0, ‖shEPDFC μ α t‖,
      mul_nonneg (mul_nonneg hC (inv_nonneg.mpr hα.le))
        (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ norm_nonneg _), hstep.2.1⟩,
      hstep.2.2.1, fun z hz ↦ hstep.2.2.2.continuousAt
        (isOpen_Ioi.mem_nhds (lt_trans (mul_pos (pow_pos hα (n + 1)) hα) hz)), ?_,
      fun _ ↦ hstep.2.2.2⟩
    have hmc := (mellinConvergent_mellinPowPDF_shiftedExp
      (Nat.succ_le_succ (Nat.zero_le (n + 1))) hμ hα 1).norm
    rw [mellinPowPDF_succ_succ] at hmc
    simp only [sub_self, Complex.cpow_zero, one_smul] at hmc; exact hmc

/-- Continuity of the $k$-fold shifted exponential product density on `(0, ∞)` for `2 ≤ k`. -/
theorem continuousOn_mellinPowPDF_shiftedExp {k : ℕ} (hk : 2 ≤ k) {μ α : ℝ}
    (hμ : 0 < μ) (hα : 0 < α) :
    ContinuousOn (mellinPowPDF k (fun u : ℝ ↦ (shiftedExpPDF μ α u : ℂ))) (Ioi 0) :=
  (mellinPowPDF_shiftedExp_props (le_trans (by norm_num) hk) hμ hα).2.2.2.2.2 hk

/-- Continuity of the two-group shifted exponential product density on `(0, ∞)` for
`1 ≤ k₁`, `1 ≤ k₂`. -/
theorem continuousOn_twoGroupProduct_shiftedExp {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {μ₁ α₁ μ₂ α₂ : ℝ} (hμ₁ : 0 < μ₁) (hα₁ : 0 < α₁) (hμ₂ : 0 < μ₂) (hα₂ : 0 < α₂) :
    ContinuousOn (mellinMulConv
      (mellinPowPDF k₁ (fun u : ℝ ↦ (shiftedExpPDF μ₁ α₁ u : ℂ)))
      (mellinPowPDF k₂ (fun u : ℝ ↦ (shiftedExpPDF μ₂ α₂ u : ℂ)))) (Ioi 0) := by
  obtain ⟨hm₁, ⟨C₁, hC₁, hb₁⟩, hs₁, hc₁, _, _⟩ := mellinPowPDF_shiftedExp_props hk₁ hμ₁ hα₁
  obtain ⟨hm₂, ⟨C₂, hC₂, hb₂⟩, hs₂, _, hint₂, _⟩ := mellinPowPDF_shiftedExp_props hk₂ hμ₂ hα₂
  exact (mellinMulConv_step_props (pow_pos hα₁ k₁) (pow_pos hα₂ k₂) hC₁ (Ch := C₂)
    hm₁ hm₂ hb₁ hb₂ hs₁ hs₂ hc₁ hint₂).2.2.2

private lemma iIndepFun_finset_prod {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f : ι → Ω → ℝ}
    (hf : iIndepFun f P) (hm : ∀ i : ι, AEMeasurable (f i) P) {S T : Finset ι} (hST : Disjoint S T)
    :
    IndepFun (fun ω : Ω ↦ ∏ i ∈ S, f i ω) (fun ω : Ω ↦ ∏ i ∈ T, f i ω) P := by
  classical
  have hmS : Measurable (fun x : S → ℝ ↦ ∏ i : S, x i) :=
    Finset.univ.measurable_prod fun i _ ↦ measurable_pi_apply i
  have hmT : Measurable (fun x : T → ℝ ↦ ∏ i : T, x i) :=
    Finset.univ.measurable_prod fun i _ ↦ measurable_pi_apply i
  convert (hf.indepFun_finset₀ S T hST hm).comp hmS hmT using 1 <;>
    (ext ω; exact (Finset.prod_coe_sort _ (fun i ↦ f i ω)).symm)

/-- Law of the product $\prod_{j=1}^k H_j$ of $k \ge 1$ independent $\mathrm{ShE}(\mu, \alpha)$
random variables on a probability space `(Ω, P)`. -/
theorem hasLaw_prod_shiftedExp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k : ℕ} (hk : 1 ≤ k) {μ α : ℝ} (hμ : 0 < μ) (hα : 0 < α)
    {H : Fin k → Ω → ℝ} (hIndep : iIndepFun H P)
    (hLaw : ∀ j : Fin k, HasLaw (H j) (shiftedExpMeasure μ α) P) :
    HasLaw (fun ω : Ω ↦ ∏ j : Fin k, H j ω)
      (volume.withDensity (fun z : ℝ ↦
        ENNReal.ofReal (mellinPowPDF k (fun u : ℝ ↦ (shiftedExpPDF μ α u : ℂ)) z).re)) P := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have : IsProbabilityMeasure (shiftedExpMeasure μ α) :=
    isProbabilityMeasure_shiftedExpMeasure hμ α
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  induction m with
  | zero =>
    have hprod : (fun ω : Ω ↦ ∏ j : Fin 1, H j ω) = H 0 := by ext ω; simp
    rw [hprod, mellinPowPDF_one]
    have hrew : (fun z : ℝ ↦ ENNReal.ofReal (shEPDFC μ α z).re) =
        fun z : ℝ ↦ ENNReal.ofReal (shiftedExpPDF μ α z) := by ext z; simp [shEPDFC]
    rw [hrew, ← shiftedExpMeasure_eq_withDensity]; exact hLaw 0
  | succ n ih =>
    let H' : Fin (n + 1) → Ω → ℝ := fun i ↦ H i.castSucc
    have hIH := ih (Nat.succ_le_succ (Nat.zero_le n))
      (hIndep.precomp (Fin.castSucc_injective (n + 1))) (fun i ↦ hLaw i.castSucc)
    have hlast : HasLaw (H (Fin.last (n + 1)))
        (volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (shiftedExpPDF μ α z))) P := by
      rw [← shiftedExpMeasure_eq_withDensity]; exact hLaw (Fin.last (n + 1))
    have hdisj : Disjoint (Finset.univ.image Fin.castSucc) {Fin.last (n + 1)} := by
      rw [Finset.disjoint_singleton_right, Finset.mem_image]
      rintro ⟨i, _, hi⟩; exact Fin.castSucc_ne_last i hi
    have hind : IndepFun (fun ω : Ω ↦ ∏ i : Fin (n + 1), H' i ω) (H (Fin.last (n + 1))) P := by
      have hfp := iIndepFun_finset_prod hIndep (fun j ↦ (hLaw j).aemeasurable) hdisj
      have hsing : (fun ω : Ω ↦ ∏ i ∈ ({Fin.last (n + 1)} : Finset (Fin (n + 2))), H i ω) =
          H (Fin.last (n + 1)) :=
        funext fun ω ↦ Finset.prod_singleton (M := ℝ) (fun i ↦ H i ω) (Fin.last (n + 1))
      rw [hsing] at hfp
      convert hfp using 1
      ext ω
      rw [Finset.prod_image (fun _ _ _ _ h ↦ Fin.castSucc_injective (n + 1) h)]
    have hp1 : IsProbabilityMeasure (volume.withDensity (fun z : ℝ ↦
        ENNReal.ofReal (mellinPowPDF (n + 1) (shEPDFC μ α) z).re)) :=
      hIH.isProbabilityMeasure_iff.mp hIndep.isProbabilityMeasure
    have hp2 : IsProbabilityMeasure
        (volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (shiftedExpPDF μ α z))) :=
      hlast.isProbabilityMeasure_iff.mp hIndep.isProbabilityMeasure
    have hmul_law := hind.hasLaw_fun_mul hIH hlast
    have hprod_eq : (fun ω : Ω ↦ ∏ j : Fin (n + 2), H j ω) =
        fun ω : Ω ↦ (∏ i : Fin (n + 1), H' i ω) * H (Fin.last (n + 1)) ω := by
      ext ω; exact Fin.prod_univ_castSucc (fun j ↦ H j ω)
    rw [hprod_eq, mellinPowPDF_succ_succ]
    obtain ⟨hm_n, _, hs_n, _, _, _⟩ :=
      mellinPowPDF_shiftedExp_props (Nat.succ_le_succ (Nat.zero_le n)) hμ hα
    have hmconv := mconv_withDensity_eq
      (Complex.measurable_re.comp hm_n) (measurable_shiftedExpPDF μ α)
      (fun z ↦ (mellinPowPDF_shiftedExp_real_nonneg
        (Nat.succ_le_succ (Nat.zero_le n)) hμ.le α z).2)
      (shiftedExpPDF_nonneg hμ.le α)
      (fun x hx ↦ by
        dsimp only [Function.comp_apply]
        rw [hs_n x (lt_of_le_of_lt hx (pow_pos hα (n + 1))), Complex.zero_re])
      (fun y hy ↦ shiftedExpPDF_of_lt (lt_of_le_of_lt hy hα)) hp1 hp2
    dsimp only [Function.comp_apply] at hmconv
    have hfun1 : (fun u : ℝ ↦ ((mellinPowPDF (n + 1) (shEPDFC μ α) u).re : ℂ)) =
        mellinPowPDF (n + 1) (shEPDFC μ α) := funext fun u ↦
      ((mellinPowPDF_shiftedExp_real_nonneg (Nat.succ_le_succ (Nat.zero_le n)) hμ.le α u).1).symm
    have hfun2 : (fun u : ℝ ↦ (shiftedExpPDF μ α u : ℂ)) = shEPDFC μ α := rfl
    rw [hfun1, hfun2] at hmconv
    convert hmul_law using 2; exact hmconv.symm

/-- Law of the two-group product $(\prod_{i=1}^{k_1} H_{1,i})(\prod_{j=1}^{k_2} H_{2,j})$
of independent $\mathrm{ShE}(\mu_1, \alpha_1)$ and $\mathrm{ShE}(\mu_2, \alpha_2)$ random
variables on `(Ω, P)`. -/
theorem hasLaw_twoGroupProd_shiftedExp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {k₁ k₂ : ℕ} (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂)
    {μ₁ α₁ μ₂ α₂ : ℝ} (hμ₁ : 0 < μ₁) (hα₁ : 0 < α₁) (hμ₂ : 0 < μ₂) (hα₂ : 0 < α₂)
    {H₁ : Fin k₁ → Ω → ℝ} {H₂ : Fin k₂ → Ω → ℝ}
    (hIndep : iIndepFun (Sum.elim H₁ H₂) P)
    (hLaw₁ : ∀ i : Fin k₁, HasLaw (H₁ i) (shiftedExpMeasure μ₁ α₁) P)
    (hLaw₂ : ∀ j : Fin k₂, HasLaw (H₂ j) (shiftedExpMeasure μ₂ α₂) P) :
    HasLaw (fun ω : Ω ↦ (∏ i : Fin k₁, H₁ i ω) * (∏ j : Fin k₂, H₂ j ω))
      (volume.withDensity (fun z : ℝ ↦ ENNReal.ofReal (mellinMulConv
        (mellinPowPDF k₁ (fun u : ℝ ↦ (shiftedExpPDF μ₁ α₁ u : ℂ)))
        (mellinPowPDF k₂ (fun u : ℝ ↦ (shiftedExpPDF μ₂ α₂ u : ℂ))) z).re)) P := by
  have : IsProbabilityMeasure P := hIndep.isProbabilityMeasure
  have h1 := hasLaw_prod_shiftedExp P hk₁ hμ₁ hα₁ (hIndep.precomp Sum.inl_injective) hLaw₁
  have h2 := hasLaw_prod_shiftedExp P hk₂ hμ₂ hα₂ (hIndep.precomp Sum.inr_injective) hLaw₂
  have hdisj : Disjoint (Finset.univ.image (@Sum.inl (Fin k₁) (Fin k₂)))
      (Finset.univ.image (@Sum.inr (Fin k₁) (Fin k₂))) := by
    rw [Finset.disjoint_left]; rintro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨j, _, h⟩; cases h
  have hind : IndepFun (fun ω : Ω ↦ ∏ i : Fin k₁, H₁ i ω) (fun ω : Ω ↦ ∏ j : Fin k₂, H₂ j ω) P := by
    have hfp := iIndepFun_finset_prod hIndep
      (fun idx ↦ Sum.casesOn idx (fun i ↦ (hLaw₁ i).aemeasurable) (fun j ↦ (hLaw₂ j).aemeasurable))
      hdisj
    simpa [Finset.prod_image Sum.inl_injective.injOn,
      Finset.prod_image Sum.inr_injective.injOn] using hfp
  have hp1 : IsProbabilityMeasure (volume.withDensity (fun z : ℝ ↦
      ENNReal.ofReal (mellinPowPDF k₁ (shEPDFC μ₁ α₁) z).re)) :=
    h1.isProbabilityMeasure_iff.mp hIndep.isProbabilityMeasure
  have hp2 : IsProbabilityMeasure (volume.withDensity (fun z : ℝ ↦
      ENNReal.ofReal (mellinPowPDF k₂ (shEPDFC μ₂ α₂) z).re)) :=
    h2.isProbabilityMeasure_iff.mp hIndep.isProbabilityMeasure
  have hmul_law := hind.hasLaw_fun_mul h1 h2
  obtain ⟨hm₁, _, hs₁, _, _, _⟩ := mellinPowPDF_shiftedExp_props hk₁ hμ₁ hα₁
  obtain ⟨hm₂, _, hs₂, _, _, _⟩ := mellinPowPDF_shiftedExp_props hk₂ hμ₂ hα₂
  have hmconv := mconv_withDensity_eq
    (Complex.measurable_re.comp hm₁) (Complex.measurable_re.comp hm₂)
    (fun z ↦ (mellinPowPDF_shiftedExp_real_nonneg hk₁ hμ₁.le α₁ z).2)
    (fun z ↦ (mellinPowPDF_shiftedExp_real_nonneg hk₂ hμ₂.le α₂ z).2)
    (fun x hx ↦ by
      dsimp only [Function.comp_apply]
      rw [hs₁ x (lt_of_le_of_lt hx (pow_pos hα₁ k₁)), Complex.zero_re])
    (fun y hy ↦ by
      dsimp only [Function.comp_apply]
      rw [hs₂ y (lt_of_le_of_lt hy (pow_pos hα₂ k₂)), Complex.zero_re]) hp1 hp2
  dsimp only [Function.comp_apply] at hmconv
  have hfun1 : (fun u : ℝ ↦ ((mellinPowPDF k₁ (shEPDFC μ₁ α₁) u).re : ℂ)) =
      mellinPowPDF k₁ (shEPDFC μ₁ α₁) := funext fun u ↦
    ((mellinPowPDF_shiftedExp_real_nonneg hk₁ hμ₁.le α₁ u).1).symm
  have hfun2 : (fun u : ℝ ↦ ((mellinPowPDF k₂ (shEPDFC μ₂ α₂) u).re : ℂ)) =
      mellinPowPDF k₂ (shEPDFC μ₂ α₂) := funext fun u ↦
    ((mellinPowPDF_shiftedExp_real_nonneg hk₂ hμ₂.le α₂ u).1).symm
  rw [hfun1, hfun2] at hmconv
  convert hmul_law using 2
  · rfl
  · exact hmconv.symm


/-- Concrete non-vacuity witness: the Mellin transform of $\mathrm{ShE}(1, 1)$ at `s = 1`
evaluates to `1`. -/
theorem mellin_shiftedExpPDF_one_one_at_one :
    mellin (fun z : ℝ ↦ (shiftedExpPDF 1 1 z : ℂ)) 1 = 1 := by
  rw [mellin_shiftedExpPDF zero_lt_one zero_lt_one 1, sub_self, Complex.cpow_zero, one_mul, mul_one,
    ← Complex.ofReal_one, complexUpperGamma_ofReal, Real.upperIncompleteGamma_one_one,
    Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_one, ← Complex.exp_add, add_neg_cancel,
    Complex.exp_zero]

end Papers.arxiv_2304_13503

end
