module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joan del Castillo, "Enhancing Markov and
   Chebyshev's inequalities", arXiv:2308.04053 (v1), https://arxiv.org/abs/2308.04053. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04053.EnhancedMarkov
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Half-Normal Distribution and Enhanced Markov Bound (Example 4)

This module formalizes the half-normal distribution $|X|$ for $X \sim N(0, \sigma^2)$ and
Example 4 from Section 3 of Joan del Castillo, *"Enhancing Markov and Chebyshev's inequalities"*
(`arXiv:2308.04053v1`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_04053.halfNormalMeasure`: the law of $|X|$ for $X \sim N(0, \sigma^2)$,
  defined as `(gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map abs`.
- `Papers.arxiv_2308_04053.halfNormalPDFReal`: the probability density function
  $f_H(x; \sigma) = \frac{2}{\sqrt{2\pi}\,\sigma} \exp(-x^2 / (2\sigma^2))$ for $x \ge 0$ and $0$
  for $x < 0$.
- `Papers.arxiv_2308_04053.halfNormalMeasure_eq_withDensity`: Lebesgue density representation of
  `halfNormalMeasure σ` for $\sigma > 0$.
- `Papers.arxiv_2308_04053.halfNormalMeasure_cdf` and
  `Papers.arxiv_2308_04053.halfNormalMeasure_tail`: cumulative distribution function
  $F_H(x; \sigma) = 2\Phi(x/\sigma) - 1$ for $x \ge 0$ and tail probability
  $2(1 - \Phi(\nu/\sigma))$.
- `Papers.arxiv_2308_04053.halfNormalMeasure_restrictedExpectation`,
  `Papers.arxiv_2308_04053.halfNormalMeasure_integrable_id`, and
  `Papers.arxiv_2308_04053.halfNormalMeasure_expectation`: restricted expectation
  $E_\nu(|X|) = \sigma \sqrt{2/\pi} \exp(-\nu^2 / (2\sigma^2))$ for $\nu \ge 0$ and mean
  $E(|X|) = \sigma \sqrt{2/\pi}$.
- `Papers.arxiv_2308_04053.unitMeanHalfNormal_expectation`,
  `Papers.arxiv_2308_04053.unitMeanHalfNormal_restrictedExpectation`,
  `Papers.arxiv_2308_04053.unitMeanHalfNormal_enhanced_markov_chain`, and
  `Papers.arxiv_2308_04053.unitMeanHalfNormal_quantile_999_bounds`: unit-mean specialization
  $\sigma = \sqrt{\pi/2}$ and rational verification of the $0.999$ quantile ($\nu = 4.124$) bounds.

## Source correspondence

- `MarkovCastillo.tex`, Section 3, Half-normal distribution and Example 4, lines 308–362, and
  Table 1.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace Papers.arxiv_2308_04053

section Definition

/-- The half-normal distribution with scale parameter $\sigma \in \mathbb{R}$, defined as the
pushforward of the centered Gaussian distribution $N(0, \sigma^2)$ under $x \mapsto |x|$. -/
@[expose] noncomputable def halfNormalMeasure (σ : ℝ) : Measure ℝ :=
  (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map abs

/-- Definitional unfolding lemma for `halfNormalMeasure`. -/
lemma halfNormalMeasure_def (σ : ℝ) :
    halfNormalMeasure σ = (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).map abs :=
  rfl

instance instIsProbabilityMeasureHalfNormalMeasure (σ : ℝ) :
    IsProbabilityMeasure (halfNormalMeasure σ) :=
  (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
    (instIsProbabilityMeasureGaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)

/-- The probability density function $f_H(x; \sigma)$ of the half-normal distribution on
$[0, \infty)$ (lines 311–313). -/
@[expose] noncomputable def halfNormalPDFReal (σ x : ℝ) : ℝ :=
  if 0 ≤ x then 2 / (Real.sqrt (2 * Real.pi) * σ) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) else 0

/-- Definitional unfolding lemma for `halfNormalPDFReal`. -/
lemma halfNormalPDFReal_def (σ x : ℝ) :
    halfNormalPDFReal σ x =
      if 0 ≤ x then 2 / (Real.sqrt (2 * Real.pi) * σ) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) else 0 :=
  rfl

@[simp]
lemma halfNormalPDFReal_of_nonneg (σ : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    halfNormalPDFReal σ x =
      2 / (Real.sqrt (2 * Real.pi) * σ) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) :=
  ite_eq_left_iff.mpr fun h ↦ absurd hx h

@[simp]
lemma halfNormalPDFReal_of_neg (σ : ℝ) {x : ℝ} (hx : x < 0) :
    halfNormalPDFReal σ x = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd hx (not_lt.mpr h)

lemma halfNormalPDFReal_nonneg {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    0 ≤ halfNormalPDFReal σ x := by
  by_cases hx : 0 ≤ x
  · rw [halfNormalPDFReal_of_nonneg σ hx]
    positivity
  · rw [halfNormalPDFReal_of_neg σ (not_le.mp hx)]

@[fun_prop]
lemma measurable_halfNormalPDFReal (σ : ℝ) : Measurable (halfNormalPDFReal σ) := by
  rw [funext (halfNormalPDFReal_def σ)]
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

lemma halfNormalMeasure_ae_nonneg (σ : ℝ) :
    0 ≤ᵐ[halfNormalMeasure σ] (id : ℝ → ℝ) := by
  change ∀ᵐ x ∂halfNormalMeasure σ, 0 ≤ x
  have hm : MeasurableSet {x : ℝ | ¬ (0 : ℝ) ≤ x} := measurableSet_Ici.compl
  rw [ae_iff, halfNormalMeasure_def, Measure.map_apply (by fun_prop) hm]
  have hempty : abs ⁻¹' {x : ℝ | ¬ (0 : ℝ) ≤ x} = ∅ := by
    ext x
    simp [abs_nonneg]
  rw [hempty, measure_empty]

end Definition

section DensityAndCDF

private lemma halfNormalPDFReal_eq_two_mul_gaussianPDFReal {σ : ℝ} (hσ : 0 < σ) {x : ℝ}
    (hx : 0 ≤ x) :
    halfNormalPDFReal σ x = 2 * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change halfNormalPDFReal σ x = 2 * gaussianPDFReal 0 v x
  rw [halfNormalPDFReal_of_nonneg σ hx, gaussianPDFReal_def]
  dsimp only
  have hcoe : (v : ℝ) = σ ^ 2 := rfl
  have hsqrt : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (le_of_lt hσ)]
  rw [sub_zero, hcoe, hsqrt]
  ring

private lemma gaussianPDFReal_zero_neg (v : ℝ≥0) (x : ℝ) :
    gaussianPDFReal 0 v (-x) = gaussianPDFReal 0 v x := by
  simp only [gaussianPDFReal_def, sub_zero, neg_sq]

private lemma integrable_halfNormalPDFReal {σ : ℝ} (hσ : 0 < σ) :
    Integrable (halfNormalPDFReal σ) volume := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  refine ((integrable_gaussianPDFReal 0 v).const_mul 2).mono'
    (measurable_halfNormalPDFReal σ).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (halfNormalPDFReal_nonneg hσ x)]
  by_cases hx : 0 ≤ x
  · rw [halfNormalPDFReal_eq_two_mul_gaussianPDFReal hσ hx]
  · rw [halfNormalPDFReal_of_neg σ (not_le.mp hx)]
    have hnonneg : 0 ≤ gaussianPDFReal 0 v x := gaussianPDFReal_nonneg 0 v x
    linarith

/-- For $\sigma > 0$, `halfNormalMeasure σ` has Lebesgue density `halfNormalPDFReal σ`. -/
theorem halfNormalMeasure_eq_withDensity {σ : ℝ} (hσ : 0 < σ) :
    halfNormalMeasure σ = volume.withDensity (fun x ↦ ENNReal.ofReal (halfNormalPDFReal σ x)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    exact ne_of_gt (sq_pos_of_pos hσ)
  ext s hs
  rw [halfNormalMeasure_def, Measure.map_apply (by fun_prop) hs]
  change gaussianReal 0 v (abs ⁻¹' s) =
    volume.withDensity (fun x ↦ ENNReal.ofReal (halfNormalPDFReal σ x)) s
  rw [gaussianReal_apply_eq_integral 0 hv (abs ⁻¹' s), withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_halfNormalPDFReal hσ).restrict
      (ae_of_all _ (halfNormalPDFReal_nonneg hσ))]
  congr 1
  have hpre : abs ⁻¹' s = (s ∩ Ici 0) ∪ (Neg.neg ⁻¹' (s ∩ Ioi 0)) := by
    ext x
    simp only [mem_preimage, mem_union, mem_inter_iff, mem_Ici, mem_Ioi]
    by_cases hx : 0 ≤ x
    · rw [abs_of_nonneg hx]
      constructor
      · intro hxs
        exact Or.inl ⟨hxs, hx⟩
      · rintro (⟨hxs, _⟩ | ⟨_, hneg⟩)
        · exact hxs
        · linarith
    · push Not at hx
      rw [abs_of_neg hx]
      constructor
      · intro hxs
        exact Or.inr ⟨hxs, by linarith⟩
      · rintro (⟨_, hge⟩ | ⟨hxs, _⟩)
        · linarith
        · exact hxs
  have hdisj_pre : Disjoint (s ∩ Ici 0) (Neg.neg ⁻¹' (s ∩ Ioi 0)) := by
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [mem_inter_iff, mem_Ici, mem_preimage, mem_Ioi] at hx1 hx2
    linarith
  have hm1 : MeasurableSet (s ∩ Ici 0) := hs.inter measurableSet_Ici
  have hm2 : MeasurableSet (Neg.neg ⁻¹' (s ∩ Ioi 0)) :=
    measurable_neg (hs.inter measurableSet_Ioi)
  have hint_g : Integrable (gaussianPDFReal 0 v) volume := integrable_gaussianPDFReal 0 v
  rw [hpre, setIntegral_union hdisj_pre hm2 hint_g.integrableOn hint_g.integrableOn]
  have hneg_int :
      ∫ x in Neg.neg ⁻¹' (s ∩ Ioi 0), gaussianPDFReal 0 v x =
        ∫ x in s ∩ Ici 0, gaussianPDFReal 0 v x := by
    calc ∫ x in Neg.neg ⁻¹' (s ∩ Ioi 0), gaussianPDFReal 0 v x
      _ = ∫ x in s ∩ Ioi 0, gaussianPDFReal 0 v x := by
        have hmap :=
          setIntegral_map (μ := volume) (hs.inter (measurableSet_Ioi (a := (0 : ℝ))))
            (measurable_gaussianPDFReal 0 v).aestronglyMeasurable
            measurable_neg.aemeasurable
        simpa [Measure.map_neg_eq_self, gaussianPDFReal_zero_neg] using hmap.symm
      _ = ∫ x in s ∩ Ici 0, gaussianPDFReal 0 v x := by
        refine setIntegral_congr_set ?_
        filter_upwards [(Ioi_ae_eq_Ici : Ioi (0 : ℝ) =ᵐ[volume] Ici 0)] with x hx
        simp only [mem_inter_iff, hx]
  rw [hneg_int, ← two_mul]
  have hs_split : s = (s ∩ Ici 0) ∪ (s ∩ Iio 0) := by
    ext x
    simp only [mem_union, mem_inter_iff, mem_Ici, mem_Iio]
    constructor
    · intro hxs
      by_cases hx : 0 ≤ x
      · exact Or.inl ⟨hxs, hx⟩
      · exact Or.inr ⟨hxs, not_le.mp hx⟩
    · rintro (⟨hxs, _⟩ | ⟨hxs, _⟩) <;> exact hxs
  have hdisj_s : Disjoint (s ∩ Ici 0) (s ∩ Iio 0) := by
    rw [disjoint_left]
    intro x hx1 hx2
    simp only [mem_inter_iff, mem_Ici, mem_Iio] at hx1 hx2
    linarith
  have hm3 : MeasurableSet (s ∩ Iio 0) := hs.inter measurableSet_Iio
  have hint_h : Integrable (halfNormalPDFReal σ) volume := integrable_halfNormalPDFReal hσ
  conv_rhs =>
    rw [hs_split, setIntegral_union hdisj_s hm3 hint_h.integrableOn hint_h.integrableOn]
  have hzero_int : ∫ x in s ∩ Iio 0, halfNormalPDFReal σ x = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    exact halfNormalPDFReal_of_neg σ hx.2
  rw [hzero_int, add_zero, ← integral_const_mul]
  refine setIntegral_congr_fun hm1 fun x hx ↦ ?_
  exact (halfNormalPDFReal_eq_two_mul_gaussianPDFReal hσ hx.2).symm

private lemma gaussianReal_zero_scale_real {σ : ℝ} (hσ : 0 < σ) {s : Set ℝ}
    (hs : MeasurableSet s) :
    (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩).real ((· / σ) ⁻¹' s) = (gaussianReal 0 1).real s := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change (gaussianReal 0 v).real ((· / σ) ⁻¹' s) = (gaussianReal 0 1).real s
  have hv : v ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    exact ne_of_gt (sq_pos_of_pos hσ)
  have hmap : (gaussianReal 0 v).map (· / σ) = gaussianReal 0 1 := by
    rw [gaussianReal_map_div_const σ, zero_div]
    exact congrArg (gaussianReal 0) (div_self hv)
  rw [← hmap, map_measureReal_apply (by fun_prop) hs]

private lemma cdf_stdGaussian_neg (z : ℝ) :
    cdf (gaussianReal 0 1) (-z) = 1 - cdf (gaussianReal 0 1) z := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [cdf_eq_real, cdf_eq_real]
  have hmap : (gaussianReal 0 1).map (fun x ↦ -x) = gaussianReal 0 1 := by
    simpa using gaussianReal_map_neg (μ := 0) (v := 1)
  have hpre : (fun x : ℝ ↦ -x) ⁻¹' Iic (-z) = Ici z := by
    ext x
    simp
  have h1 : (gaussianReal 0 1).real (Iic (-z)) = (gaussianReal 0 1).real (Ici z) := by
    conv_lhs => rw [← hmap, map_measureReal_apply measurable_neg measurableSet_Iic, hpre]
  have h2 : (gaussianReal 0 1).real (Ici z) = (gaussianReal 0 1).real (Ioi z) := by
    have hsing : (gaussianReal 0 1).real {z} = 0 := by simp [measureReal_def]
    rw [← Ioi_union_left, measureReal_union (disjoint_singleton_right.mpr (lt_irrefl z))
      (measurableSet_singleton z), hsing, add_zero]
  have h3 : (gaussianReal 0 1).real (Ioi z) = 1 - (gaussianReal 0 1).real (Iic z) := by
    rw [← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic]
  linarith

/-- Cumulative distribution function of the half-normal distribution (line 319):
$F_H(x; \sigma) = 2\Phi(x/\sigma) - 1$ for $\sigma > 0$ and $x \ge 0$. -/
theorem halfNormalMeasure_cdf {σ x : ℝ} (hσ : 0 < σ) (hx : 0 ≤ x) :
    cdf (halfNormalMeasure σ) x = 2 * cdf (gaussianReal 0 1) (x / σ) - 1 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  rw [cdf_eq_real, halfNormalMeasure_def]
  change ((gaussianReal 0 v).map abs).real (Iic x) = 2 * cdf (gaussianReal 0 1) (x / σ) - 1
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
  have habs_pre : abs ⁻¹' Iic x = Icc (-x) x := by
    ext y
    simp [abs_le]
  rw [habs_pre]
  have hunion : Iic x = Iio (-x) ∪ Icc (-x) x := by
    ext y
    simp only [mem_Iic, mem_union, mem_Iio, mem_Icc]
    constructor
    · intro hyx
      by_cases hy : y < -x
      · exact Or.inl hy
      · exact Or.inr ⟨not_lt.mp hy, hyx⟩
    · rintro (hy | ⟨_, hy⟩) <;> linarith
  have hdisj : Disjoint (Iio (-x)) (Icc (-x) x) := by
    rw [disjoint_left]
    intro y hy1 hy2
    simp only [mem_Iio, mem_Icc] at hy1 hy2
    linarith
  have htot :
      (gaussianReal 0 v).real (Iic x) =
        (gaussianReal 0 v).real (Iio (-x)) + (gaussianReal 0 v).real (Icc (-x) x) := by
    rw [hunion, measureReal_union hdisj measurableSet_Icc]
  have hIic : (gaussianReal 0 v).real (Iic x) = cdf (gaussianReal 0 1) (x / σ) := by
    have hpre : Iic x = (· / σ) ⁻¹' Iic (x / σ) := by
      ext y
      simp only [mem_Iic, mem_preimage]
      exact (div_le_div_iff_of_pos_right hσ).symm
    rw [hpre]
    exact (gaussianReal_zero_scale_real hσ measurableSet_Iic).trans (cdf_eq_real _ _).symm
  have hIio : (gaussianReal 0 v).real (Iio (-x)) = 1 - cdf (gaussianReal 0 1) (x / σ) := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    have hpre : Iio (-x) = (· / σ) ⁻¹' Iio (-(x / σ)) := by
      ext y
      simp only [mem_Iio, mem_preimage]
      rw [← neg_div]
      exact (div_lt_div_iff_of_pos_right hσ).symm
    rw [hpre]
    have hscale := gaussianReal_zero_scale_real hσ measurableSet_Iio (s := Iio (-(x / σ)))
    change (gaussianReal 0 v).real ((· / σ) ⁻¹' Iio (-(x / σ))) = _
    rw [hscale]
    have hio_ic :
        (gaussianReal 0 1).real (Iio (-(x / σ))) =
          (gaussianReal 0 1).real (Iic (-(x / σ))) := by
      have hsing : (gaussianReal 0 1).real {-(x / σ)} = 0 := by simp [measureReal_def]
      rw [← Iio_union_right, measureReal_union (disjoint_singleton_right.mpr (lt_irrefl _))
        (measurableSet_singleton _), hsing, add_zero]
    rw [hio_ic, ← cdf_eq_real, cdf_stdGaussian_neg]
  linarith

/-- Tail probability of the half-normal distribution for $\sigma > 0$ and $\nu \ge 0$:
$\Pr\{|X| > \nu\} = 2(1 - \Phi(\nu/\sigma))$. -/
theorem halfNormalMeasure_tail {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 ≤ ν) :
    (halfNormalMeasure σ).real {x : ℝ | ν < x} = 2 * (1 - cdf (gaussianReal 0 1) (ν / σ)) := by
  have hset : {x : ℝ | ν < x} = (Iic ν)ᶜ := by
    ext x
    simp
  rw [hset, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real, halfNormalMeasure_cdf hσ hν]
  ring

end DensityAndCDF

section MomentsAndExample4

/-- Restricted expectation of the half-normal distribution (Example 4, lines 325–335):
$E_\nu(|X|) = \sigma \sqrt{2/\pi} \exp(-\nu^2 / (2\sigma^2))$ for $\sigma > 0$ and $\nu \ge 0$. -/
theorem halfNormalMeasure_restrictedExpectation {σ ν : ℝ} (hσ : 0 < σ) (hν : 0 ≤ ν) :
    restrictedExpectation id ν (halfNormalMeasure σ) =
      σ * Real.sqrt (2 / Real.pi) * Real.exp (-ν ^ 2 / (2 * σ ^ 2)) := by
  rw [restrictedExpectation_eq_setIntegral_pdf aemeasurable_id (halfNormalPDFReal_nonneg hσ)
    (measurable_halfNormalPDFReal σ)
    (by rw [Measure.map_id, halfNormalMeasure_eq_withDensity hσ]) ν]
  let c : ℝ := 2 / (Real.sqrt (2 * Real.pi) * σ)
  let g : ℝ → ℝ := fun x ↦ -(σ * Real.sqrt (2 / Real.pi)) * Real.exp (-x ^ 2 / (2 * σ ^ 2))
  let g' : ℝ → ℝ := fun x ↦ c * (x * Real.exp (-x ^ 2 / (2 * σ ^ 2)))
  have hcongr :
      ∫ x in Ioi ν, x * halfNormalPDFReal σ x = ∫ x in Ioi ν, g' x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 ≤ x := le_trans hν (le_of_lt hx)
    rw [halfNormalPDFReal_of_nonneg σ hx0]
    dsimp only [g', c]
    ring
  rw [hcongr]
  have hderiv : ∀ x ∈ Ici ν, HasDerivAt g (g' x) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have h2 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / (2 * σ ^ 2)) (-(2 * x) / (2 * σ ^ 2)) x :=
      (h1.neg).div_const (2 * σ ^ 2)
    have h3 :
        HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / (2 * σ ^ 2)))
          (Real.exp (-x ^ 2 / (2 * σ ^ 2)) * (-(2 * x) / (2 * σ ^ 2))) x :=
      (Real.hasDerivAt_exp _).comp x h2
    have h4 := h3.const_mul (-(σ * Real.sqrt (2 / Real.pi)))
    convert h4 using 1
    dsimp only [g', c]
    have hpi : 0 < Real.pi := Real.pi_pos
    have hsqrt_div : Real.sqrt (2 / Real.pi) = Real.sqrt 2 / Real.sqrt Real.pi :=
      Real.sqrt_div zero_le_two Real.pi
    have hsqrt_mul : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul zero_le_two Real.pi
    rw [hsqrt_div, hsqrt_mul]
    have h2sq : (2 : ℝ) = Real.sqrt 2 * Real.sqrt 2 := (Real.mul_self_sqrt zero_le_two).symm
    have hne_s2 : Real.sqrt 2 ≠ 0 := by positivity
    have hne_spi : Real.sqrt Real.pi ≠ 0 := by positivity
    have hne_σ : σ ≠ 0 := ne_of_gt hσ
    calc 2 / (Real.sqrt 2 * Real.sqrt Real.pi * σ) * (x * Real.exp (-x ^ 2 / (2 * σ ^ 2)))
      _ = (Real.sqrt 2 * Real.sqrt 2) / (Real.sqrt 2 * Real.sqrt Real.pi * σ) *
            (x * Real.exp (-x ^ 2 / (2 * σ ^ 2))) := by
        rw [← h2sq]
      _ = -(σ * (Real.sqrt 2 / Real.sqrt Real.pi)) *
            (Real.exp (-x ^ 2 / (2 * σ ^ 2)) * (-(2 * x) / (2 * σ ^ 2))) := by
        field_simp [hne_s2, hne_spi, hne_σ]
  have hg'_nonneg : ∀ x ∈ Ioi ν, 0 ≤ g' x := by
    intro x hx
    have hx0 : 0 ≤ x := le_trans hν (le_of_lt hx)
    dsimp only [g', c]
    positivity
  have hlim : Filter.Tendsto g Filter.atTop (nhds 0) := by
    have ht1 : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_pow_atTop (by decide : 2 ≠ 0)
    have ht2 : Filter.Tendsto (fun x : ℝ ↦ x ^ 2 / (2 * σ ^ 2)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_div_const (by positivity) ht1
    have ht3 : Filter.Tendsto (fun x : ℝ ↦ -x ^ 2 / (2 * σ ^ 2)) Filter.atTop Filter.atBot := by
      have hneg := Filter.tendsto_neg_atTop_atBot.comp ht2
      convert hneg using 1
      ext x
      dsimp only [Function.comp_apply]
      ring
    have ht4 :
        Filter.Tendsto (fun x : ℝ ↦ Real.exp (-x ^ 2 / (2 * σ ^ 2))) Filter.atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp ht3
    have hge :
        g = fun x ↦ -(σ * Real.sqrt (2 / Real.pi)) * Real.exp (-x ^ 2 / (2 * σ ^ 2)) :=
      rfl
    rw [hge]
    simpa using ht4.const_mul (-(σ * Real.sqrt (2 / Real.pi)))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'_nonneg hlim]
  dsimp only [g]
  ring

/-- The identity random variable is integrable with respect to `halfNormalMeasure σ`. -/
theorem halfNormalMeasure_integrable_id (σ : ℝ) :
    Integrable (id : ℝ → ℝ) (halfNormalMeasure σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  rw [halfNormalMeasure_def,
    integrable_map_measure aestronglyMeasurable_id (by fun_prop)]
  have hdom : Integrable (fun x : ℝ ↦ Real.exp (1 * x) + Real.exp ((-1) * x)) (gaussianReal 0 v) :=
    (integrable_exp_mul_gaussianReal 1).add (integrable_exp_mul_gaussianReal (-1))
  refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
  dsimp only [Function.comp_apply, id_eq]
  rw [Real.norm_of_nonneg (abs_nonneg x), one_mul, neg_one_mul]
  exact abs_le.mpr ⟨by linarith [Real.add_one_le_exp (-x), Real.exp_pos x],
    by linarith [Real.add_one_le_exp x, Real.exp_pos (-x)]⟩

/-- Expectation of the half-normal distribution (line 336):
$E(|X|) = \sigma \sqrt{2/\pi}$ for $\sigma > 0$. -/
theorem halfNormalMeasure_expectation {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, x ∂halfNormalMeasure σ = σ * Real.sqrt (2 / Real.pi) := by
  have h0 := restrictedExpectation_zero_of_nonneg (halfNormalMeasure_ae_nonneg σ)
  have h1 := halfNormalMeasure_restrictedExpectation hσ (le_refl 0)
  simp only [id_eq, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one] at h0 h1
  exact h0.symm.trans h1

/-- Unit-mean half-normal expectation (lines 338–339): for $\sigma = \sqrt{\pi/2}$,
$E(Z) = 1$. -/
theorem unitMeanHalfNormal_expectation :
    ∫ x : ℝ, x ∂halfNormalMeasure (Real.sqrt (Real.pi / 2)) = 1 := by
  have hσ : 0 < Real.sqrt (Real.pi / 2) := by positivity
  rw [halfNormalMeasure_expectation hσ, ← Real.sqrt_mul (by positivity),
    div_mul_div_cancel₀ two_ne_zero, div_self (ne_of_gt Real.pi_pos), Real.sqrt_one]

/-- Restricted expectation of the unit-mean half-normal distribution (lines 340–343):
for $\sigma = \sqrt{\pi/2}$ and $\nu \ge 0$, $E_\nu(Z) = \exp(-\nu^2 / \pi)$. -/
theorem unitMeanHalfNormal_restrictedExpectation {ν : ℝ} (hν : 0 ≤ ν) :
    restrictedExpectation id ν (halfNormalMeasure (Real.sqrt (Real.pi / 2))) =
      Real.exp (-ν ^ 2 / Real.pi) := by
  have hσ : 0 < Real.sqrt (Real.pi / 2) := by positivity
  rw [halfNormalMeasure_restrictedExpectation hσ hν, ← Real.sqrt_mul (by positivity),
    div_mul_div_cancel₀ two_ne_zero, div_self (ne_of_gt Real.pi_pos), Real.sqrt_one, one_mul,
    Real.sq_sqrt (by positivity), mul_div_cancel₀ _ two_ne_zero]

/-- Theorem 1 instantiated at the unit-mean half-normal distribution
($\sigma = \sqrt{\pi/2}$) and threshold $\nu > 0$ (lines 346–349):
$$\Pr\{Z > \nu\} \le \frac{\exp(-\nu^2/\pi)}{\nu} \le \frac{1}{\nu}.$$ -/
theorem unitMeanHalfNormal_enhanced_markov_chain {ν : ℝ} (hν : 0 < ν) :
    (halfNormalMeasure (Real.sqrt (Real.pi / 2))).real {x : ℝ | ν < x} ≤
      Real.exp (-ν ^ 2 / Real.pi) / ν ∧
      Real.exp (-ν ^ 2 / Real.pi) / ν ≤ 1 / ν := by
  have hm :=
    enhanced_markov_inequality (halfNormalMeasure_ae_nonneg (Real.sqrt (Real.pi / 2)))
      (halfNormalMeasure_integrable_id (Real.sqrt (Real.pi / 2))) hν
  simp only [id_eq] at hm
  rw [unitMeanHalfNormal_restrictedExpectation (le_of_lt hν),
    unitMeanHalfNormal_expectation] at hm
  exact hm

private lemma exp_neg_54136_le :
    Real.exp (-(13534 / 2500 : ℝ)) ≤ 109 / 100000 * (4124 / 1000) := by
  have ht : (0 : ℝ) ≤ 13534 / 20000 := by norm_num
  have hsum := Real.sum_le_exp_of_nonneg ht 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  have hpow : (13534 / 2500 : ℝ) = (8 : ℕ) * (13534 / 20000) := by norm_num
  have hexp8 : Real.exp (13534 / 2500 : ℝ) = (Real.exp (13534 / 20000)) ^ 8 := by
    rw [hpow, Real.exp_nat_mul]
  have hlow : (223 : ℝ) ≤ Real.exp (13534 / 2500 : ℝ) := by
    rw [hexp8]
    have h1 : (1966 / 1000 : ℝ) ≤ Real.exp (13534 / 20000) := by linarith
    have h2 : (223 : ℝ) ≤ (1966 / 1000 : ℝ) ^ 8 := by norm_num
    exact le_trans h2 (pow_le_pow_left₀ (by norm_num) h1 8)
  rw [Real.exp_neg]
  calc (Real.exp (13534 / 2500 : ℝ))⁻¹
    _ ≤ (223 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hlow
    _ ≤ 109 / 100000 * (4124 / 1000) := by norm_num

private lemma le_exp_neg_54138 :
    107 / 100000 * (4124 / 1000 : ℝ) ≤ Real.exp (-(27069 / 5000 : ℝ)) := by
  have ht0 : (0 : ℝ) ≤ 27069 / 40000 := by norm_num
  have ht1 : (27069 / 40000 : ℝ) ≤ 1 := by norm_num
  have hub := Real.exp_bound' ht0 ht1 (by decide : 0 < 5)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hub
  norm_num at hub
  have hpow : (27069 / 5000 : ℝ) = (8 : ℕ) * (27069 / 40000) := by norm_num
  have hexp8 : Real.exp (27069 / 5000 : ℝ) = (Real.exp (27069 / 40000)) ^ 8 := by
    rw [hpow, Real.exp_nat_mul]
  have hhigh : Real.exp (27069 / 5000 : ℝ) ≤ 225 := by
    rw [hexp8]
    have h1 : Real.exp (27069 / 40000) ≤ 19676 / 10000 := by linarith
    have h2 : (19676 / 10000 : ℝ) ^ 8 ≤ 225 := by norm_num
    exact le_trans (pow_le_pow_left₀ (Real.exp_nonneg _) h1 8) h2
  rw [Real.exp_neg]
  calc 107 / 100000 * (4124 / 1000 : ℝ)
    _ ≤ (225 : ℝ)⁻¹ := by norm_num
    _ ≤ (Real.exp (27069 / 5000 : ℝ))⁻¹ := inv_anti₀ (Real.exp_pos _) hhigh

/-- Numerical verification of Example 4 (lines 345–349) at the $0.999$ quantile $\nu = 4.124$
of the unit-mean half-normal distribution $Z$:
- the enhanced Markov bound satisfies $1.07 \times 10^{-3} \le E_\nu(Z)/\nu \le 1.09 \times 10^{-3}$
  (reported as $1.08 \times 10^{-3}$),
- the tail probability satisfies $\Pr\{Z > 4.124\} \le 1.09 \times 10^{-3}$
  (reported as $1.00 \times 10^{-3}$),
- the traditional Markov bound is $E(Z)/\nu = 1000/4124 \approx 0.242$. -/
theorem unitMeanHalfNormal_quantile_999_bounds :
    (107 / 100000 ≤
      restrictedExpectation id (4124 / 1000 : ℝ) (halfNormalMeasure (Real.sqrt (Real.pi / 2))) /
        (4124 / 1000 : ℝ) ∧
    restrictedExpectation id (4124 / 1000 : ℝ) (halfNormalMeasure (Real.sqrt (Real.pi / 2))) /
        (4124 / 1000 : ℝ) ≤ 109 / 100000) ∧
    (halfNormalMeasure (Real.sqrt (Real.pi / 2))).real {x : ℝ | (4124 / 1000 : ℝ) < x} ≤
      109 / 100000 ∧
    (∫ x : ℝ, x ∂halfNormalMeasure (Real.sqrt (Real.pi / 2))) / (4124 / 1000 : ℝ) =
      1000 / 4124 := by
  have hpi_gt : (31415 / 10000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d4
    norm_num at this ⊢
    exact this
  have hpi_lt : Real.pi < (31416 / 10000 : ℝ) := by
    have := Real.pi_lt_d4
    norm_num at this ⊢
    exact this
  have hratio_lower : (13534 / 2500 : ℝ) ≤ (4124 / 1000 : ℝ) ^ 2 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]
    nlinarith
  have hratio_upper : (4124 / 1000 : ℝ) ^ 2 / Real.pi ≤ 27069 / 5000 := by
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith
  have hexp_upper :
      Real.exp (-(4124 / 1000 : ℝ) ^ 2 / Real.pi) ≤ 109 / 100000 * (4124 / 1000) := by
    have hle : -(4124 / 1000 : ℝ) ^ 2 / Real.pi ≤ -(13534 / 2500 : ℝ) := by
      rw [neg_div]
      linarith
    exact le_trans (Real.exp_le_exp.mpr hle) exp_neg_54136_le
  have hexp_lower :
      107 / 100000 * (4124 / 1000 : ℝ) ≤ Real.exp (-(4124 / 1000 : ℝ) ^ 2 / Real.pi) := by
    have hle : -(27069 / 5000 : ℝ) ≤ -(4124 / 1000 : ℝ) ^ 2 / Real.pi := by
      rw [neg_div]
      linarith
    exact le_trans le_exp_neg_54138 (Real.exp_le_exp.mpr hle)
  have hre := unitMeanHalfNormal_restrictedExpectation (by norm_num : (0 : ℝ) ≤ 4124 / 1000)
  have henh_lo :
      107 / 100000 ≤
        restrictedExpectation id (4124 / 1000 : ℝ) (halfNormalMeasure (Real.sqrt (Real.pi / 2))) /
          (4124 / 1000 : ℝ) := by
    rw [hre, le_div_iff₀ (by norm_num : (0 : ℝ) < 4124 / 1000)]
    exact hexp_lower
  have henh_hi :
      restrictedExpectation id (4124 / 1000 : ℝ) (halfNormalMeasure (Real.sqrt (Real.pi / 2))) /
          (4124 / 1000 : ℝ) ≤ 109 / 100000 := by
    rw [hre, div_le_iff₀ (by norm_num : (0 : ℝ) < 4124 / 1000)]
    exact hexp_upper
  have htail :
      (halfNormalMeasure (Real.sqrt (Real.pi / 2))).real {x : ℝ | (4124 / 1000 : ℝ) < x} ≤
        109 / 100000 := by
    have hchain := unitMeanHalfNormal_enhanced_markov_chain (by norm_num : (0 : ℝ) < 4124 / 1000)
    rw [← hre] at hchain
    exact le_trans hchain.1 henh_hi
  have htrad :
      (∫ x : ℝ, x ∂halfNormalMeasure (Real.sqrt (Real.pi / 2))) / (4124 / 1000 : ℝ) =
        1000 / 4124 := by
    rw [unitMeanHalfNormal_expectation]
    norm_num
  exact ⟨⟨henh_lo, henh_hi⟩, htail, htrad⟩

end MomentsAndExample4

end Papers.arxiv_2308_04053

end
