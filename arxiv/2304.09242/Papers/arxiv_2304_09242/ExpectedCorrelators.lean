module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhili Xiao, Shantanu Chakrabartty, "A
   Framework for Analyzing Cross-correlators using Price's Theorem and Piecewise-Linear
   Decomposition", arXiv:2304.09242 (v1), https://arxiv.org/abs/2304.09242. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_09242.PricesTheorem

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Order.Basic

/-!
# Expected Cross-Correlator Formulas: Lemma 1, Examples 1–2, and Huber Bounds

This module formalizes Lemma 1, Examples 1 and 2, and the expected Huber correlator analysis from
Section 2 and Section 4.2 of Zhili Xiao and Shantanu Chakrabartty, *"A Framework for Analyzing
Cross-correlators using Price's Theorem and Piecewise-Linear Decomposition"* (`arXiv:2304.09242v1`):

1. **Lemma 1 (`pwlExpectedDeriv`, `pwlExpectedOutput`)**: exact derivative
   `hasDerivAt_integral_pwlCorrelator` on $R \in (-1, 1)$ and closed-form integral formula
   `integral_pwlCorrelator_eq` on $R \in [-1, 1]$ for arbitrary piecewise-linear mixtures under
   `bivariateNormalLaw R` (using the corrected $\frac{1}{\sqrt{\pi}}$ prefactor matching Eqs. `(17)`
   and `(18)`).
2. **Example 1 (`integral_l1Correlator_eq`)**: closed-form Gaussian expectation
   $\mathbb{E}[|X + Y| - |X - Y|] = \frac{2}{\sqrt{\pi}}(\sqrt{1 + R} - \sqrt{1 - R})$ for all
   $R \in [-1, 1]$.
3. **Example 2 (`l2GridExpectedDeriv`, `l2FiniteRangeExpectedDeriv`)**: Riemann-sum convergence
   `tendsto_pwlExpectedDeriv_l2Grid` as $L \to \infty$, large-$c$ Gaussian integral limit
   `tendsto_mul_l2FiniteRangeExpectedDeriv_atTop` matching $\frac{2}{c}$, and exact quadratic
   expectation `integral_l2Correlator_eq`.
4. **Huber Expected Correlator (`huberExpectedOutput`)**: Fubini integral representation
   `integral_huberCorrelator_eq` and the comparison inequality
   `huberExpectedOutput_le_l1ExpectedOutput` bounding the expected Huber correlator by the linear
   rectifier correlator.

## Main declarations

* `Papers.arxiv_2304_09242.pwlExpectedDeriv`, `Papers.arxiv_2304_09242.pwlExpectedOutput`,
  `Papers.arxiv_2304_09242.hasDerivAt_integral_pwlCorrelator`,
  `Papers.arxiv_2304_09242.integral_pwlCorrelator_eq`,
  `Papers.arxiv_2304_09242.pwlExpectedOutput_eq_integral_pwlExpectedDeriv`: Lemma 1.
* `Papers.arxiv_2304_09242.integral_l1Correlator_eq`,
  `Papers.arxiv_2304_09242.pwlExpectedOutput_l1_eq`: Example 1 closed-form $L_1$ response.
* `Papers.arxiv_2304_09242.l2GridExpectedDeriv`,
  `Papers.arxiv_2304_09242.l2FiniteRangeExpectedDeriv`,
  `Papers.arxiv_2304_09242.tendsto_pwlExpectedDeriv_l2Grid`,
  `Papers.arxiv_2304_09242.tendsto_mul_l2FiniteRangeExpectedDeriv_atTop`,
  `Papers.arxiv_2304_09242.integral_l2Correlator_eq`: Example 2 $L_2$ grid derivative and
  large-$c$ limits.
* `Papers.arxiv_2304_09242.huberExpectedOutput`,
  `Papers.arxiv_2304_09242.integral_huberCorrelator_eq`,
  `Papers.arxiv_2304_09242.huberExpectedOutput_le_l1ExpectedOutput`: expected Huber correlator
  and ordering bound against the $L_1$ correlator.

## Source correspondence

* `\label{lem1}`, `\label{eqn:finalprice}`
  (`template.tex`, lines 261–280, 322–335):
  `pwlExpectedDeriv`, `pwlExpectedOutput`, `hasDerivAt_integral_pwlCorrelator`,
  `integral_pwlCorrelator_eq`, `pwlExpectedOutput_eq_integral_pwlExpectedDeriv`.
* `\label{eqn:linear rectified output}` (`template.tex`, lines 344–348):
  `integral_l1Correlator_eq`, `pwlExpectedOutput_l1_eq`.
* `\label{eqn:empiricalcorrelator}` (`template.tex`, lines 355–360):
  `l2GridExpectedDeriv`, `l2FiniteRangeExpectedDeriv`, `tendsto_pwlExpectedDeriv_l2Grid`,
  `tendsto_mul_l2FiniteRangeExpectedDeriv_atTop`, `integral_l2Correlator_eq`.
* Huber expected output comparison (`template.tex`, line 528):
  `huberExpectedOutput`, `integral_huberCorrelator_eq`,
  `huberExpectedOutput_le_l1ExpectedOutput`.

## Formalization Notes

* Lemma 1 prefactor (`template.tex`, Eq. `(12)`, line 276): the paper writes $\frac{1}{2\sqrt{\pi}}$
  instead of $\frac{1}{\sqrt{\pi}}$, omitting the factor of $2$ in $|u|'' = 2\delta(u)$, which
  contradicts Eqs. `(17)`, `(18)`, `(20)`, and `(22)` of the same paper. `pwlExpectedOutput` and
  `integral_pwlCorrelator_eq` use the true $\frac{1}{\sqrt{\pi}}$ prefactor matching Eqs. `(17)`
  and `(18)`.
* Example 2 grid parameter (`template.tex`, line 350): `tendsto_pwlExpectedDeriv_l2Grid` uses the
  grid offsets $\alpha_l = c(l+1)/L$ (`l2GridOffsets`) rather than $c/L$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2304_09242

/-! ### 1. Gaussian Folded-Absolute-Value Helper and Lemma 1 -/

section LemmaOne

private noncomputable def gaussPhi : ℝ → ℝ := ProbabilityTheory.gaussianPDFReal 0 1

private noncomputable def absGaussAux (α v : ℝ) : ℝ :=
  if 0 < v then
    2 * √v * gaussPhi (α / √v) + 2 * α * ∫ s in (0 : ℝ)..(α / √v), gaussPhi s
  else |α|

private lemma continuous_gaussPhi : Continuous gaussPhi := by
  unfold gaussPhi ProbabilityTheory.gaussianPDFReal
  fun_prop

private lemma integrable_gaussPhi : Integrable gaussPhi volume := by
  have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero).mp (integrable_const (1 : ℝ))
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  simp [gaussPhi]

private lemma integrable_mul_gaussPhi : Integrable (fun s : ℝ ↦ s * gaussPhi s) volume := by
  have hid : Integrable (fun s : ℝ ↦ s) (ProbabilityTheory.gaussianReal 0 1) :=
    (ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl
  have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero).mp hid
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  simp [gaussPhi, mul_comm]

private lemma integral_gaussPhi_univ : ∫ s : ℝ, gaussPhi s = 1 := by
  have h := ProbabilityTheory.integral_gaussianReal_eq_integral_smul
    (μ := 0) (v := 1) one_ne_zero (f := fun _ : ℝ ↦ (1 : ℝ))
  have h1 : ∫ _ : ℝ, (1 : ℝ) ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by simp
  rw [h1] at h
  simpa [gaussPhi] using h.symm

private lemma integral_gaussPhi_Ioi_zero : ∫ s : ℝ in Set.Ioi 0, gaussPhi s = 1 / 2 := by
  have hsplit := integral_add_compl (s := Set.Iic (0 : ℝ)) measurableSet_Iic integrable_gaussPhi
  rw [Set.compl_Iic, integral_gaussPhi_univ] at hsplit
  have hsymm : ∫ s : ℝ in Set.Iic 0, gaussPhi s = ∫ s : ℝ in Set.Ioi 0, gaussPhi s := by
    have hneg : ∫ s : ℝ in Set.Iic 0, gaussPhi s = ∫ s : ℝ in Set.Ici 0, gaussPhi s := by
      have hmap := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hset : Neg.neg ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
        ext x; simp
      rw [← hmap.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding gaussPhi
        (Set.Iic 0), hset]
      refine setIntegral_congr_fun measurableSet_Ici fun x _ ↦ ?_
      exact TauCeti.Probability.gaussianPDFReal_zero_neg 1 x
    rw [hneg, integral_Ici_eq_integral_Ioi]
  linarith

private lemma integral_mul_gaussPhi_Ioi (c : ℝ) :
    ∫ s : ℝ in Set.Ioi c, s * gaussPhi s = gaussPhi c := by
  have hderiv : ∀ x ∈ Set.Ici c, HasDerivAt (fun t : ℝ ↦ -gaussPhi t) (x * gaussPhi x) x := by
    intro x _
    have hd := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 x
    refine (hd.neg).congr_deriv ?_
    simp [gaussPhi]
  have hlim : Tendsto (fun t : ℝ ↦ -gaussPhi t) atTop (𝓝 0) := by
    have h0 : Tendsto gaussPhi atTop (𝓝 0) := by
      have hlin : Tendsto (fun t : ℝ ↦ -(t ^ 2 / 2)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos)
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-(t ^ 2 / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hlin
      have hmul : Tendsto (fun t : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(t ^ 2 / 2)))
          atTop (𝓝 0) := by
        simpa only [mul_zero] using hexp.const_mul (√(2 * Real.pi))⁻¹
      refine hmul.congr fun x ↦ ?_
      simp only [gaussPhi, TauCeti.Probability.gaussianPDFReal_zero_one]
    simpa only [neg_zero] using h0.neg
  have hftc :=
    integral_Ioi_of_hasDerivAt_of_tendsto' hderiv integrable_mul_gaussPhi.integrableOn hlim
  linarith

private lemma integral_mul_gaussPhi_Iic (c : ℝ) :
    ∫ s : ℝ in Set.Iic c, s * gaussPhi s = -gaussPhi c := by
  have htot : ∫ s : ℝ, s * gaussPhi s = 0 := by
    have h := ProbabilityTheory.integral_gaussianReal_eq_integral_smul
      (μ := 0) (v := 1) one_ne_zero (f := fun s : ℝ ↦ s)
    have hid : ∫ s : ℝ, s ∂(ProbabilityTheory.gaussianReal 0 1) = 0 := by simp
    rw [hid] at h
    simpa [gaussPhi, mul_comm] using h.symm
  have hsplit := integral_add_compl (s := Set.Iic c) measurableSet_Iic integrable_mul_gaussPhi
  rw [Set.compl_Iic, integral_mul_gaussPhi_Ioi c, htot] at hsplit
  linarith

private lemma integrable_const_gaussianReal (μ : ℝ) (v : ℝ≥0) (c : ℝ) :
    Integrable (fun _ : ℝ ↦ c) (ProbabilityTheory.gaussianReal μ v) :=
  integrable_const c

private lemma integral_abs_sub_gaussianReal {α v : ℝ} (hα : 0 ≤ α) (hv : 0 ≤ v) :
    ∫ x : ℝ, |x - α| ∂(ProbabilityTheory.gaussianReal 0 ⟨v, hv⟩) = absGaussAux α v := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · have hzero : (⟨0, hv⟩ : ℝ≥0) = (0 : ℝ≥0) := rfl
    change ∫ x : ℝ, |x - α| ∂(ProbabilityTheory.gaussianReal 0 (⟨0, hv⟩ : ℝ≥0)) = absGaussAux α 0
    rw [hzero, ProbabilityTheory.gaussianReal_zero_var, integral_dirac]
    simp [absGaussAux, abs_of_nonneg hα]
  · have hmap : (ProbabilityTheory.gaussianReal 0 1).map (fun s : ℝ ↦ √v * s) =
        ProbabilityTheory.gaussianReal 0 ⟨v, hv⟩ := by
      have h := gaussianReal_map_const_mul (μ := 0) (v := 1) (√v)
      rw [mul_zero] at h
      rw [h]
      congr 1
      exact NNReal.eq (by dsimp; rw [mul_one, Real.sq_sqrt hv]; rfl)
    have h_abs : Integrable (fun x : ℝ ↦ |x|) (ProbabilityTheory.gaussianReal 0 ⟨v, hv⟩) :=
      ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).norm
    have hint_g : Integrable (fun x : ℝ ↦ |x - α|) (ProbabilityTheory.gaussianReal 0 ⟨v, hv⟩) :=
      (h_abs.add (integrable_const_gaussianReal 0 ⟨v, hv⟩ |α|)).mono' (by fun_prop)
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_abs]; exact abs_sub x α)
    rw [← hmap, integral_map (f := fun x : ℝ ↦ |x - α|) (by fun_prop)
      (by rw [hmap]; exact hint_g.aestronglyMeasurable),
      ProbabilityTheory.integral_gaussianReal_eq_integral_smul one_ne_zero]
    set c : ℝ := α / √v
    have hc_nn : 0 ≤ c := div_nonneg hα (Real.sqrt_nonneg v)
    have hintegrand_int : Integrable (fun s : ℝ ↦ gaussPhi s * |√v * s - α|) volume := by
      have h_abs1 : Integrable (fun s : ℝ ↦ |s|) (ProbabilityTheory.gaussianReal 0 1) :=
        ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).norm
      have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        (μ := 0) (v := 1) one_ne_zero).mp
        ((h_abs1.const_mul √v).add (integrable_const |α|))
      refine h.mono' (continuous_gaussPhi.mul (by fun_prop)).aestronglyMeasurable
        (ae_of_all _ fun s ↦ ?_)
      simp only [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_abs, gaussPhi,
        abs_of_pos (ProbabilityTheory.gaussianPDFReal_pos 0 1 s one_ne_zero)]
      refine mul_le_mul_of_nonneg_left ?_
        (ProbabilityTheory.gaussianPDFReal_pos 0 1 s one_ne_zero).le
      calc |√v * s - α| ≤ |√v * s| + |α| := abs_sub _ _
        _ = √v * |s| + |α| := by rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg v)]
    have hsplit := integral_add_compl (s := Set.Iic c) measurableSet_Iic hintegrand_int
    rw [Set.compl_Iic] at hsplit
    have hleft : ∫ s : ℝ in Set.Iic c, gaussPhi s * |√v * s - α| =
        α * (∫ s : ℝ in Set.Iic c, gaussPhi s) - √v * (∫ s : ℝ in Set.Iic c, s * gaussPhi s) := by
      have hcongr : ∫ s : ℝ in Set.Iic c, gaussPhi s * |√v * s - α| =
          ∫ s : ℝ in Set.Iic c, (α * gaussPhi s - √v * (s * gaussPhi s)) := by
        refine setIntegral_congr_fun measurableSet_Iic fun s hs ↦ ?_
        have hs_le : √v * s ≤ α := by
          have h1 : s ≤ α / √v := hs
          exact mul_comm s √v ▸ (le_div_iff₀ (Real.sqrt_pos.mpr hv_pos)).mp h1
        rw [abs_of_nonpos (sub_nonpos.mpr hs_le)]
        ring
      rw [hcongr, integral_sub (integrable_gaussPhi.const_mul α).integrableOn
        (integrable_mul_gaussPhi.const_mul √v).integrableOn, integral_const_mul,
        integral_const_mul]
    have hright : ∫ s : ℝ in Set.Ioi c, gaussPhi s * |√v * s - α| =
        √v * (∫ s : ℝ in Set.Ioi c, s * gaussPhi s) - α * (∫ s : ℝ in Set.Ioi c, gaussPhi s) := by
      have hcongr : ∫ s : ℝ in Set.Ioi c, gaussPhi s * |√v * s - α| =
          ∫ s : ℝ in Set.Ioi c, (√v * (s * gaussPhi s) - α * gaussPhi s) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
        have hs_gt : α < √v * s :=
          mul_comm s √v ▸ (div_lt_iff₀ (Real.sqrt_pos.mpr hv_pos)).mp hs
        rw [abs_of_pos (sub_pos.mpr hs_gt)]
        ring
      rw [hcongr, integral_sub (integrable_mul_gaussPhi.const_mul √v).integrableOn
        (integrable_gaussPhi.const_mul α).integrableOn, integral_const_mul,
        integral_const_mul]
    have hphi_diff : (∫ s : ℝ in Set.Iic c, gaussPhi s) - (∫ s : ℝ in Set.Ioi c, gaussPhi s) =
        2 * ∫ s in (0 : ℝ)..c, gaussPhi s := by
      have h1 : (∫ s : ℝ in Set.Iic c, gaussPhi s) + (∫ s : ℝ in Set.Ioi c, gaussPhi s) = 1 := by
        have h := integral_add_compl (s := Set.Iic c) measurableSet_Iic integrable_gaussPhi
        rwa [Set.compl_Iic, integral_gaussPhi_univ] at h
      have h2 : (∫ s : ℝ in Set.Ioi c, gaussPhi s) =
          (∫ s : ℝ in Set.Ioi 0, gaussPhi s) - ∫ s in (0 : ℝ)..c, gaussPhi s := by
        have hunion : ∫ s : ℝ in Set.Ioi 0, gaussPhi s =
            (∫ s : ℝ in Set.Ioc 0 c, gaussPhi s) + ∫ s : ℝ in Set.Ioi c, gaussPhi s := by
          rw [← Set.Ioc_union_Ioi_eq_Ioi hc_nn,
            setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
              integrable_gaussPhi.integrableOn integrable_gaussPhi.integrableOn]
        rw [← intervalIntegral.integral_of_le hc_nn] at hunion
        linarith
      rw [h2, integral_gaussPhi_Ioi_zero] at h1 ⊢
      linarith
    simp_rw [smul_eq_mul]
    have hfold : (∫ s : ℝ, ProbabilityTheory.gaussianPDFReal 0 1 s * |√v * s - α|) =
        ∫ s : ℝ, gaussPhi s * |√v * s - α| := rfl
    rw [hfold, ← hsplit, hleft, hright, integral_mul_gaussPhi_Iic c, integral_mul_gaussPhi_Ioi c]
    simp only [absGaussAux, hv_pos, ↓reduceIte]
    have halg : (α * (∫ s : ℝ in Set.Iic c, gaussPhi s) - √v * -gaussPhi c) +
        (√v * gaussPhi c - α * (∫ s : ℝ in Set.Ioi c, gaussPhi s)) =
        2 * √v * gaussPhi c +
          α * ((∫ s : ℝ in Set.Iic c, gaussPhi s) - (∫ s : ℝ in Set.Ioi c, gaussPhi s)) := by
      ring
    rw [halg, hphi_diff]
    ring

private lemma hasDerivAt_absGaussAux {α v : ℝ} (hv : 0 < v) :
    HasDerivAt (absGaussAux α) ((√(2 * Real.pi * v))⁻¹ * Real.exp (-(α ^ 2 / (2 * v)))) v := by
  have hev : absGaussAux α =ᶠ[𝓝 v] fun t : ℝ ↦
      2 * √t * gaussPhi (α / √t) + 2 * α * ∫ s in (0 : ℝ)..(α / √t), gaussPhi s := by
    filter_upwards [Ioi_mem_nhds hv] with t ht
    simp [absGaussAux, show (0 : ℝ) < t from ht]
  have hsqrt_pos : 0 < √v := Real.sqrt_pos.mpr hv
  have hd_sqrt : HasDerivAt Real.sqrt (1 / (2 * √v)) v := (hasDerivAt_id v).sqrt hv.ne'
  have hd_div : HasDerivAt (fun t : ℝ ↦ α / √t) (-(α / (2 * v * √v))) v := by
    have hd := (hasDerivAt_const v α).div hd_sqrt hsqrt_pos.ne'
    refine hd.congr_deriv ?_
    have hsq : √v ^ 2 = v := Real.sq_sqrt hv.le
    field_simp [hsqrt_pos.ne', hv.ne']
    rw [hsq]
    ring
  have hd_phi : HasDerivAt (fun t : ℝ ↦ gaussPhi (α / √t))
      ((-(α / √v) * gaussPhi (α / √v)) * (-(α / (2 * v * √v)))) v := by
    have hd := TauCeti.Probability.hasDerivAt_gaussianPDFReal 0 1 (α / √v)
    simp only [sub_zero, NNReal.coe_one, div_one] at hd
    exact hd.comp v hd_div
  have hd_term1 : HasDerivAt (fun t : ℝ ↦ 2 * √t * gaussPhi (α / √t))
      (2 * (1 / (2 * √v)) * gaussPhi (α / √v) +
        2 * √v * ((-(α / √v) * gaussPhi (α / √v)) * (-(α / (2 * v * √v))))) v :=
    (hd_sqrt.const_mul 2).mul hd_phi
  have hd_int :
      HasDerivAt (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, gaussPhi s) (gaussPhi (α / √v)) (α / √v) :=
    intervalIntegral.integral_hasDerivAt_right (continuous_gaussPhi.intervalIntegrable _ _)
      continuous_gaussPhi.aestronglyMeasurable.stronglyMeasurableAtFilter
      continuous_gaussPhi.continuousAt
  have hd_term2 : HasDerivAt (fun t : ℝ ↦ 2 * α * ∫ s in (0 : ℝ)..(α / √t), gaussPhi s)
      (2 * α * (gaussPhi (α / √v) * (-(α / (2 * v * √v))))) v :=
    (hd_int.comp v hd_div).const_mul (2 * α)
  have hd_sum : HasDerivAt
      (fun t : ℝ ↦ 2 * √t * gaussPhi (α / √t) + 2 * α * ∫ s in (0 : ℝ)..(α / √t), gaussPhi s)
      (2 * (1 / (2 * √v)) * gaussPhi (α / √v) +
        2 * √v * ((-(α / √v) * gaussPhi (α / √v)) * (-(α / (2 * v * √v)))) +
        2 * α * (gaussPhi (α / √v) * (-(α / (2 * v * √v))))) v :=
    hd_term1.add hd_term2
  refine hd_sum.congr_of_eventuallyEq hev |>.congr_deriv ?_
  have hsq : √v ^ 2 = v := Real.sq_sqrt hv.le
  have hcancel :
      2 * (1 / (2 * √v)) * gaussPhi (α / √v) +
        2 * √v * ((-(α / √v) * gaussPhi (α / √v)) * (-(α / (2 * v * √v)))) +
        2 * α * (gaussPhi (α / √v) * (-(α / (2 * v * √v)))) =
      (√v)⁻¹ * gaussPhi (α / √v) := by
    field_simp [hsqrt_pos.ne', hv.ne']
    nlinarith [hsq]
  rw [hcancel, gaussPhi, TauCeti.Probability.gaussianPDFReal_zero_one, ← mul_assoc, ← mul_inv,
    ← Real.sqrt_mul hv.le, show v * (2 * Real.pi) = 2 * Real.pi * v by ring, div_pow, hsq]
  congr 2
  ring

private lemma continuousOn_absGaussAux {α : ℝ} (hα : 0 ≤ α) :
    ContinuousOn (absGaussAux α) (Set.Ici 0) := by
  intro v hv
  rcases eq_or_lt_of_le (Set.mem_Ici.mp hv) with rfl | hv_pos
  · have hins : Set.Ici (0 : ℝ) = insert 0 (Set.Ioi 0) := by
      ext x
      simp [le_iff_eq_or_lt, eq_comm]
    rw [hins, continuousWithinAt_insert_self]
    have hval0 : absGaussAux α 0 = α := by
      simp [absGaussAux, abs_of_nonneg hα]
    rw [ContinuousWithinAt, hval0]
    have hsqrt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝 0) := by
      have h := Real.continuous_sqrt.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)
      rw [ContinuousWithinAt, Real.sqrt_zero] at h
      exact h
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have h0 : Tendsto (fun t : ℝ ↦ 2 * √t * gaussPhi (0 / √t) +
          2 * 0 * ∫ s in (0 : ℝ)..(0 / √t), gaussPhi s) (𝓝[>] 0) (𝓝 0) := by
        simpa using (hsqrt.const_mul 2).mul_const (gaussPhi 0)
      have hev : (fun t : ℝ ↦ 2 * √t * gaussPhi (0 / √t) +
          2 * 0 * ∫ s in (0 : ℝ)..(0 / √t), gaussPhi s) =ᶠ[𝓝[>] 0] absGaussAux 0 := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [absGaussAux, show (0 : ℝ) < t from ht]
      exact h0.congr' hev
    · have hdiv_top : Tendsto (fun t : ℝ ↦ α / √t) (𝓝[>] 0) atTop := by
        have hsqrt_gt : Tendsto Real.sqrt (𝓝[>] 0) (𝓝[>] 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hsqrt
            (eventually_of_mem self_mem_nhdsWithin fun t ht ↦ Real.sqrt_pos.mpr ht)
        exact Tendsto.const_mul_atTop hα_pos (tendsto_inv_nhdsGT_zero.comp hsqrt_gt)
      have hterm1 : Tendsto (fun t : ℝ ↦ 2 * √t * gaussPhi (α / √t)) (𝓝[>] 0) (𝓝 0) := by
        have hbdd : ∀ t ∈ Set.Ioi (0 : ℝ), |gaussPhi (α / √t)| ≤ (√(2 * Real.pi))⁻¹ :=
          fun t _ ↦ by
            rw [gaussPhi, abs_of_pos (ProbabilityTheory.gaussianPDFReal_pos 0 1 _ one_ne_zero),
              TauCeti.Probability.gaussianPDFReal_zero_one]
            have harg_nn : 0 ≤ (α / √t) ^ 2 / 2 := by positivity
            exact mul_le_of_le_one_right (by positivity)
              (Real.exp_le_one_iff.mpr (neg_nonpos.mpr harg_nn))
        have hzero : Tendsto (fun t : ℝ ↦ (2 * √t) * gaussPhi (α / √t)) (𝓝[>] 0) (𝓝 0) := by
          refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := (0 : ℝ)))
            (by simpa only [mul_zero, zero_mul] using
              (hsqrt.const_mul 2).mul_const (√(2 * Real.pi))⁻¹)
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          filter_upwards [self_mem_nhdsWithin] with t ht
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos two_pos,
            abs_of_nonneg (Real.sqrt_nonneg t)]
          exact mul_le_mul_of_nonneg_left (hbdd t ht) (by positivity)
        exact hzero
      have hterm2 : Tendsto (fun t : ℝ ↦ 2 * α * ∫ s in (0 : ℝ)..(α / √t), gaussPhi s)
          (𝓝[>] 0) (𝓝 α) := by
        have hint_lim := (intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
          integrable_gaussPhi.integrableOn tendsto_id).comp hdiv_top
        rw [integral_gaussPhi_Ioi_zero] at hint_lim
        have hmul := hint_lim.const_mul (2 * α)
        rw [show 2 * α * (1 / 2) = α by ring] at hmul
        exact hmul
      have hev : (fun t : ℝ ↦ 2 * √t * gaussPhi (α / √t) +
          2 * α * ∫ s in (0 : ℝ)..(α / √t), gaussPhi s) =ᶠ[𝓝[>] 0] absGaussAux α := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        simp [absGaussAux, show (0 : ℝ) < t from ht]
      simpa only [zero_add] using (hterm1.add hterm2).congr' hev
  · exact (hasDerivAt_absGaussAux hv_pos).continuousAt.continuousWithinAt

private lemma continuous_absGaussAux_left (v : ℝ) : Continuous (fun α : ℝ ↦ absGaussAux α v) := by
  by_cases hv : 0 < v
  · have hprim : Continuous (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, gaussPhi s) :=
      Differentiable.continuous fun u ↦
        (intervalIntegral.integral_hasDerivAt_right (continuous_gaussPhi.intervalIntegrable _ _)
          continuous_gaussPhi.aestronglyMeasurable.stronglyMeasurableAtFilter
          continuous_gaussPhi.continuousAt).differentiableAt
    have heq : (fun α : ℝ ↦ absGaussAux α v) = fun α : ℝ ↦
        2 * √v * gaussPhi (α / √v) + 2 * α * ∫ s in (0 : ℝ)..(α / √v), gaussPhi s := by
      ext α
      simp [absGaussAux, hv]
    rw [heq]
    exact (continuous_const.mul (continuous_gaussPhi.comp (continuous_id.div_const √v))).add
      ((continuous_const.mul continuous_id).mul (hprim.comp (continuous_id.div_const √v)))
  · have heq : (fun α : ℝ ↦ absGaussAux α v) = fun α : ℝ ↦ |α| := by
      ext α
      simp [absGaussAux, hv]
    rw [heq]
    exact continuous_abs

private lemma absGaussAux_zero_arg {v : ℝ} (hv : 0 ≤ v) :
    absGaussAux 0 v = (√2 / √Real.pi) * √v := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp [absGaussAux]
  · simp only [absGaussAux, hv_pos, ↓reduceIte, zero_div, intervalIntegral.integral_same,
      mul_zero, add_zero, gaussPhi, TauCeti.Probability.gaussianPDFReal_zero_one, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, Real.exp_zero, mul_one]
    have h2 : (2 : ℝ) = √2 * √2 := (Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)).symm
    have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv, div_eq_mul_inv]
    calc
      2 * √v * ((√2)⁻¹ * (√Real.pi)⁻¹)
          = (√2 * (√2)⁻¹) * (√2 * (√Real.pi)⁻¹ * √v) := by
            nth_rw 1 [h2]
            ring
      _ = √2 * (√Real.pi)⁻¹ * √v := by rw [mul_inv_cancel₀ hs2, one_mul]

/-- Derivative of the expected piecewise-linear correlator with respect to correlation
$R \in (-1, 1)$:
$$\frac{\partial g}{\partial R} = \frac{1}{\sqrt{\pi(1 + R)}}\sum_{l=1}^L w_l
\exp\left[-\frac{\alpha_l^2}{4(1 + R)}\right] + \frac{1}{\sqrt{\pi(1 - R)}}\sum_{l=1}^L w_l
\exp\left[-\frac{\alpha_l^2}{4(1 - R)}\right].$$ -/
def pwlExpectedDeriv (L : ℕ) (w α : Fin L → ℝ) (R : ℝ) : ℝ :=
  (√(Real.pi * (1 + R)))⁻¹ * ∑ l : Fin L, w l * Real.exp (-(α l ^ 2 / (4 * (1 + R)))) +
    (√(Real.pi * (1 - R)))⁻¹ * ∑ l : Fin L, w l * Real.exp (-(α l ^ 2 / (4 * (1 - R))))

/-- Definitional unfolding of `pwlExpectedDeriv`. -/
theorem pwlExpectedDeriv_def (L : ℕ) (w α : Fin L → ℝ) (R : ℝ) :
    pwlExpectedDeriv L w α R =
      (√(Real.pi * (1 + R)))⁻¹ * ∑ l : Fin L, w l * Real.exp (-(α l ^ 2 / (4 * (1 + R)))) +
        (√(Real.pi * (1 - R)))⁻¹ * ∑ l : Fin L, w l * Real.exp (-(α l ^ 2 / (4 * (1 - R)))) := rfl

/-- Closed-form integral expression for the expected piecewise-linear correlator $g(R)$ on
$R \in [-1, 1]$:
$$g(R) = \frac{1}{\sqrt{\pi}} \sum_{l=1}^L w_l \int_0^R \left(
\frac{1}{\sqrt{1 + \rho}}\exp\left[-\frac{\alpha_l^2}{4(1 + \rho)}\right] +
\frac{1}{\sqrt{1 - \rho}}\exp\left[-\frac{\alpha_l^2}{4(1 - \rho)}\right]\right) d\rho.$$ -/
def pwlExpectedOutput (L : ℕ) (w α : Fin L → ℝ) (R : ℝ) : ℝ :=
  (√Real.pi)⁻¹ * ∑ l : Fin L, w l * ∫ ρ in (0 : ℝ)..R,
    ((√(1 + ρ))⁻¹ * Real.exp (-(α l ^ 2 / (4 * (1 + ρ)))) +
      (√(1 - ρ))⁻¹ * Real.exp (-(α l ^ 2 / (4 * (1 - ρ)))))

/-- Definitional unfolding of `pwlExpectedOutput`. -/
theorem pwlExpectedOutput_def (L : ℕ) (w α : Fin L → ℝ) (R : ℝ) :
    pwlExpectedOutput L w α R =
      (√Real.pi)⁻¹ * ∑ l : Fin L, w l * ∫ ρ in (0 : ℝ)..R,
        ((√(1 + ρ))⁻¹ * Real.exp (-(α l ^ 2 / (4 * (1 + ρ)))) +
          (√(1 - ρ))⁻¹ * Real.exp (-(α l ^ 2 / (4 * (1 - ρ))))) := rfl

/-- Evaluation of `pwlExpectedOutput` at $R = 0$. -/
@[simp]
theorem pwlExpectedOutput_zero (L : ℕ) (w α : Fin L → ℝ) :
    pwlExpectedOutput L w α 0 = 0 := by
  simp [pwlExpectedOutput]

private lemma integral_pwlBasis_add_eq {L : ℕ} {w α : Fin L → ℝ} (hα : ∀ l, 0 ≤ α l)
    {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    ∫ z : EuclideanSpace ℝ (Fin 2), pwlBasis L w α (z 0 + z 1) ∂(bivariateNormalLaw R) =
      ∑ l : Fin L, w l * absGaussAux (α l) (2 * (1 + R)) := by
  have h1 : 0 ≤ 2 * (1 + R) := by linarith [hR.1]
  have hmap := map_add_coords_bivariateNormalLaw hR
  rw [← integral_map (f := pwlBasis L w α) (by fun_prop)
    (continuous_pwlBasis L w α).aestronglyMeasurable, hmap]
  have heq : (fun u : ℝ ↦ pwlBasis L w α u) =
      fun u : ℝ ↦ ∑ l : Fin L, w l * ((1 / 2) * (|u - α l| + |u + α l|)) := by
    ext u
    rw [pwlBasis_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have h_abs : Integrable (fun u : ℝ ↦ |u|)
      (ProbabilityTheory.gaussianReal 0 ⟨2 * (1 + R), h1⟩) :=
    ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).norm
  have hint : ∀ l : Fin L, Integrable (fun u : ℝ ↦ w l * ((1 / 2) * (|u - α l| + |u + α l|)))
      (ProbabilityTheory.gaussianReal 0 ⟨2 * (1 + R), h1⟩) := fun l ↦ by
    refine ((h_abs.add (integrable_const_gaussianReal 0 ⟨2 * (1 + R), h1⟩ |α l|)).add
      (h_abs.add (integrable_const_gaussianReal 0 ⟨2 * (1 + R), h1⟩ |α l|))).const_mul
      (|w l| * (1 / 2)) |>.mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    have htri : |(|u - α l| + |u + α l|)| ≤ (|u| + |α l|) + (|u| + |α l|) := by
      calc |(|u - α l| + |u + α l|)|
          ≤ |(|u - α l|)| + |(|u + α l|)| := abs_add_le _ _
        _ = |u - α l| + |u + α l| := by rw [abs_abs, abs_abs]
        _ ≤ (|u| + |α l|) + (|u| + |α l|) :=
            add_le_add (abs_sub u (α l)) (abs_add_le u (α l))
    calc |w l| * (|(1 : ℝ) / 2| * |(|u - α l| + |u + α l|)|)
        = |w l| * (1 / 2) * |(|u - α l| + |u + α l|)| := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
      _ ≤ |w l| * (1 / 2) * ((|u| + |α l|) + (|u| + |α l|)) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
  rw [heq, integral_finsetSum Finset.univ (fun l _ ↦ hint l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, integral_const_mul]
  have h_abs1 : Integrable (fun u : ℝ ↦ |u - α l|)
      (ProbabilityTheory.gaussianReal 0 ⟨2 * (1 + R), h1⟩) :=
    (h_abs.add (integrable_const_gaussianReal 0 ⟨2 * (1 + R), h1⟩ |α l|)).mono' (by fun_prop)
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs, abs_abs]; exact abs_sub u (α l))
  have h_abs2 : Integrable (fun u : ℝ ↦ |u + α l|)
      (ProbabilityTheory.gaussianReal 0 ⟨2 * (1 + R), h1⟩) :=
    (h_abs.add (integrable_const_gaussianReal 0 ⟨2 * (1 + R), h1⟩ |α l|)).mono' (by fun_prop)
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs, abs_abs]; exact abs_add_le u (α l))
  rw [integral_add h_abs1 h_abs2]
  have hsymm : ∫ u : ℝ, |u + α l| ∂(ProbabilityTheory.gaussianReal 0 ⟨2 * (1 + R), h1⟩) =
      ∫ u : ℝ, |u - α l| ∂(ProbabilityTheory.gaussianReal 0 ⟨2 * (1 + R), h1⟩) := by
    have hneg : (ProbabilityTheory.gaussianReal 0 ⟨2 * (1 + R), h1⟩).map (fun u : ℝ ↦ -u) =
        ProbabilityTheory.gaussianReal 0 ⟨2 * (1 + R), h1⟩ := by
      simpa using gaussianReal_map_neg (μ := 0) (v := ⟨2 * (1 + R), h1⟩)
    conv_rhs => rw [← hneg]
    rw [integral_map (f := fun u : ℝ ↦ |u - α l|) (by fun_prop)
      (by rw [hneg]; exact h_abs1.aestronglyMeasurable)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [show -u - α l = -(u + α l) by ring, abs_neg]
  rw [hsymm, integral_abs_sub_gaussianReal (hα l) h1]
  ring

private lemma integral_pwlBasis_sub_eq {L : ℕ} {w α : Fin L → ℝ} (hα : ∀ l, 0 ≤ α l)
    {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    ∫ z : EuclideanSpace ℝ (Fin 2), pwlBasis L w α (z 0 - z 1) ∂(bivariateNormalLaw R) =
      ∑ l : Fin L, w l * absGaussAux (α l) (2 * (1 - R)) := by
  have h1 : 0 ≤ 2 * (1 - R) := by linarith [hR.2]
  have hmap := map_sub_coords_bivariateNormalLaw hR
  rw [← integral_map (f := pwlBasis L w α) (by fun_prop)
    (continuous_pwlBasis L w α).aestronglyMeasurable, hmap]
  have heq : (fun u : ℝ ↦ pwlBasis L w α u) =
      fun u : ℝ ↦ ∑ l : Fin L, w l * ((1 / 2) * (|u - α l| + |u + α l|)) := by
    ext u
    rw [pwlBasis_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have h_abs : Integrable (fun u : ℝ ↦ |u|)
      (ProbabilityTheory.gaussianReal 0 ⟨2 * (1 - R), h1⟩) :=
    ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).norm
  have hint : ∀ l : Fin L, Integrable (fun u : ℝ ↦ w l * ((1 / 2) * (|u - α l| + |u + α l|)))
      (ProbabilityTheory.gaussianReal 0 ⟨2 * (1 - R), h1⟩) := fun l ↦ by
    refine ((h_abs.add (integrable_const_gaussianReal 0 ⟨2 * (1 - R), h1⟩ |α l|)).add
      (h_abs.add (integrable_const_gaussianReal 0 ⟨2 * (1 - R), h1⟩ |α l|))).const_mul
      (|w l| * (1 / 2)) |>.mono' (by fun_prop) (ae_of_all _ fun u ↦ ?_)
    simp only [Real.norm_eq_abs, abs_mul]
    have htri : |(|u - α l| + |u + α l|)| ≤ (|u| + |α l|) + (|u| + |α l|) := by
      calc |(|u - α l| + |u + α l|)|
          ≤ |(|u - α l|)| + |(|u + α l|)| := abs_add_le _ _
        _ = |u - α l| + |u + α l| := by rw [abs_abs, abs_abs]
        _ ≤ (|u| + |α l|) + (|u| + |α l|) :=
            add_le_add (abs_sub u (α l)) (abs_add_le u (α l))
    calc |w l| * (|(1 : ℝ) / 2| * |(|u - α l| + |u + α l|)|)
        = |w l| * (1 / 2) * |(|u - α l| + |u + α l|)| := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), mul_assoc]
      _ ≤ |w l| * (1 / 2) * ((|u| + |α l|) + (|u| + |α l|)) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
  rw [heq, integral_finsetSum Finset.univ (fun l _ ↦ hint l)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, integral_const_mul]
  have h_abs1 : Integrable (fun u : ℝ ↦ |u - α l|)
      (ProbabilityTheory.gaussianReal 0 ⟨2 * (1 - R), h1⟩) :=
    (h_abs.add (integrable_const_gaussianReal 0 ⟨2 * (1 - R), h1⟩ |α l|)).mono' (by fun_prop)
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs, abs_abs]; exact abs_sub u (α l))
  have h_abs2 : Integrable (fun u : ℝ ↦ |u + α l|)
      (ProbabilityTheory.gaussianReal 0 ⟨2 * (1 - R), h1⟩) :=
    (h_abs.add (integrable_const_gaussianReal 0 ⟨2 * (1 - R), h1⟩ |α l|)).mono' (by fun_prop)
      (ae_of_all _ fun u ↦ by rw [Real.norm_eq_abs, abs_abs]; exact abs_add_le u (α l))
  rw [integral_add h_abs1 h_abs2]
  have hsymm : ∫ u : ℝ, |u + α l| ∂(ProbabilityTheory.gaussianReal 0 ⟨2 * (1 - R), h1⟩) =
      ∫ u : ℝ, |u - α l| ∂(ProbabilityTheory.gaussianReal 0 ⟨2 * (1 - R), h1⟩) := by
    have hneg : (ProbabilityTheory.gaussianReal 0 ⟨2 * (1 - R), h1⟩).map (fun u : ℝ ↦ -u) =
        ProbabilityTheory.gaussianReal 0 ⟨2 * (1 - R), h1⟩ := by
      simpa using gaussianReal_map_neg (μ := 0) (v := ⟨2 * (1 - R), h1⟩)
    conv_rhs => rw [← hneg]
    rw [integral_map (f := fun u : ℝ ↦ |u - α l|) (by fun_prop)
      (by rw [hneg]; exact h_abs1.aestronglyMeasurable)]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [show -u - α l = -(u + α l) by ring, abs_neg]
  rw [hsymm, integral_abs_sub_gaussianReal (hα l) h1]
  ring

private lemma integral_pwlCorrelator_eq_sum_aux {L : ℕ} {w α : Fin L → ℝ} (hα : ∀ l, 0 ≤ α l)
    {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    ∫ z : EuclideanSpace ℝ (Fin 2), pwlCorrelator L w α (z 0) (z 1) ∂(bivariateNormalLaw R) =
      ∑ l : Fin L, w l * (absGaussAux (α l) (2 * (1 + R)) - absGaussAux (α l) (2 * (1 - R))) := by
  have hint1 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ pwlBasis L w α (z 0 + z 1))
      (bivariateNormalLaw R) := by
    have h_abs : Integrable (fun u : ℝ ↦ |u|)
        (ProbabilityTheory.gaussianReal 0 ⟨2 * (1 + R), by linarith [hR.1]⟩) :=
      ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).norm
    have hint_u : Integrable (pwlBasis L w α)
        (ProbabilityTheory.gaussianReal 0 ⟨2 * (1 + R), by linarith [hR.1]⟩) := by
      refine ((h_abs.const_mul (∑ l : Fin L, |w l|)).add
        (integrable_const_gaussianReal 0 ⟨2 * (1 + R), by linarith [hR.1]⟩
          (∑ l : Fin L, |w l| * |α l|))).mono'
        (continuous_pwlBasis L w α).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, pwlBasis_eq_sum_max hα u]
      calc |∑ l : Fin L, w l * max |u| (α l)|
          ≤ ∑ l : Fin L, |w l * max |u| (α l)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l : Fin L, |w l| * (|u| + |α l|) := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (le_max_of_le_left (abs_nonneg u))]
            exact mul_le_mul_of_nonneg_left
              (max_le (le_add_of_nonneg_right (abs_nonneg _))
                ((le_abs_self (α l)).trans (le_add_of_nonneg_left (abs_nonneg u))))
              (abs_nonneg _)
        _ = (∑ l : Fin L, |w l|) * |u| + ∑ l : Fin L, |w l| * |α l| := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    rw [← map_add_coords_bivariateNormalLaw hR] at hint_u
    exact hint_u.comp_aemeasurable (by fun_prop)
  have hint2 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ pwlBasis L w α (z 0 - z 1))
      (bivariateNormalLaw R) := by
    have h_abs : Integrable (fun u : ℝ ↦ |u|)
        (ProbabilityTheory.gaussianReal 0 ⟨2 * (1 - R), by linarith [hR.2]⟩) :=
      ((ProbabilityTheory.memLp_id_gaussianReal 1).integrable le_rfl).norm
    have hint_u : Integrable (pwlBasis L w α)
        (ProbabilityTheory.gaussianReal 0 ⟨2 * (1 - R), by linarith [hR.2]⟩) := by
      refine ((h_abs.const_mul (∑ l : Fin L, |w l|)).add
        (integrable_const_gaussianReal 0 ⟨2 * (1 - R), by linarith [hR.2]⟩
          (∑ l : Fin L, |w l| * |α l|))).mono'
        (continuous_pwlBasis L w α).aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
      rw [Real.norm_eq_abs, pwlBasis_eq_sum_max hα u]
      calc |∑ l : Fin L, w l * max |u| (α l)|
          ≤ ∑ l : Fin L, |w l * max |u| (α l)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ l : Fin L, |w l| * (|u| + |α l|) := by
            refine Finset.sum_le_sum fun l _ ↦ ?_
            rw [abs_mul, abs_of_nonneg (le_max_of_le_left (abs_nonneg u))]
            exact mul_le_mul_of_nonneg_left
              (max_le (le_add_of_nonneg_right (abs_nonneg _))
                ((le_abs_self (α l)).trans (le_add_of_nonneg_left (abs_nonneg u))))
              (abs_nonneg _)
        _ = (∑ l : Fin L, |w l|) * |u| + ∑ l : Fin L, |w l| * |α l| := by
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    rw [← map_sub_coords_bivariateNormalLaw hR] at hint_u
    exact hint_u.comp_aemeasurable (by fun_prop)
  simp only [pwlCorrelator_def]
  rw [integral_sub hint1 hint2, integral_pwlBasis_add_eq hα hR, integral_pwlBasis_sub_eq hα hR,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Derivative formula for the expected piecewise-linear correlator on $R \in (-1, 1)$. -/
theorem hasDerivAt_integral_pwlCorrelator {L : ℕ} {w α : Fin L → ℝ} (hα : ∀ l, 0 ≤ α l)
    {R : ℝ} (hR : R ∈ Set.Ioo (-1) 1) :
    HasDerivAt
      (fun ρ ↦
        ∫ z : EuclideanSpace ℝ (Fin 2), pwlCorrelator L w α (z 0) (z 1) ∂(bivariateNormalLaw ρ))
      (pwlExpectedDeriv L w α R) R := by
  have hev : (fun ρ ↦ ∫ z : EuclideanSpace ℝ (Fin 2), pwlCorrelator L w α (z 0) (z 1)
      ∂(bivariateNormalLaw ρ)) =ᶠ[𝓝 R]
      fun ρ ↦ ∑ l : Fin L, w l * (absGaussAux (α l) (2 * (1 + ρ)) -
        absGaussAux (α l) (2 * (1 - ρ))) := by
    filter_upwards [Ioo_mem_nhds hR.1 hR.2] with ρ hρ
    exact integral_pwlCorrelator_eq_sum_aux hα ⟨hρ.1.le, hρ.2.le⟩
  have h1 : 0 < 2 * (1 + R) := by linarith [hR.1]
  have h2 : 0 < 2 * (1 - R) := by linarith [hR.2]
  have hsum : HasDerivAt
      (fun ρ ↦ ∑ l : Fin L, w l * (absGaussAux (α l) (2 * (1 + ρ)) -
        absGaussAux (α l) (2 * (1 - ρ))))
      (∑ l : Fin L, w l *
        (((√(2 * Real.pi * (2 * (1 + R))))⁻¹ * Real.exp (-(α l ^ 2 / (2 * (2 * (1 + R)))))) * 2 -
          ((√(2 * Real.pi * (2 * (1 - R))))⁻¹ *
            Real.exp (-(α l ^ 2 / (2 * (2 * (1 - R)))))) * (-2)))
      R := by
    refine HasDerivAt.fun_sum fun l _ ↦ ?_
    have hd1 : HasDerivAt (fun ρ : ℝ ↦ 2 * (1 + ρ)) 2 R := by
      simpa using ((hasDerivAt_id R).const_add (1 : ℝ)).const_mul (2 : ℝ)
    have hd2 : HasDerivAt (fun ρ : ℝ ↦ 2 * (1 - ρ)) (-2) R := by
      simpa using ((hasDerivAt_const R (1 : ℝ)).sub (hasDerivAt_id R)).const_mul (2 : ℝ)
    exact ((hasDerivAt_absGaussAux (α := α l) h1).comp R hd1).sub
      ((hasDerivAt_absGaussAux (α := α l) h2).comp R hd2) |>.const_mul (w l)
  refine hsum.congr_of_eventuallyEq hev |>.congr_deriv ?_
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrad1 : √(2 * Real.pi * (2 * (1 + R))) = 2 * √(Real.pi * (1 + R)) := by
    rw [show 2 * Real.pi * (2 * (1 + R)) = 4 * (Real.pi * (1 + R)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hrad2 : √(2 * Real.pi * (2 * (1 - R))) = 2 * √(Real.pi * (1 - R)) := by
    rw [show 2 * Real.pi * (2 * (1 - R)) = 4 * (Real.pi * (1 - R)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [pwlExpectedDeriv_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hrad1, hrad2]
  have hs1 : √(Real.pi * (1 + R)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by linarith [hR.1]))).ne'
  have hs2 : √(Real.pi * (1 - R)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by linarith [hR.2]))).ne'
  field_simp [hs1, hs2]
  ring_nf

private lemma hasDerivAt_absGaussAux_add {a ρ : ℝ} (hρ : -1 < ρ) :
    HasDerivAt (fun t : ℝ ↦ absGaussAux a (2 * (1 + t)))
      ((√Real.pi)⁻¹ * ((√(1 + ρ))⁻¹ * Real.exp (-(a ^ 2 / (4 * (1 + ρ)))))) ρ := by
  have h1 : 0 < 2 * (1 + ρ) := by linarith
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t)) 2 ρ := by
    simpa using ((hasDerivAt_id ρ).const_add (1 : ℝ)).const_mul (2 : ℝ)
  refine ((hasDerivAt_absGaussAux (α := a) h1).comp ρ hd).congr_deriv ?_
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrad : √(2 * Real.pi * (2 * (1 + ρ))) = 2 * √Real.pi * √(1 + ρ) := by
    rw [show 2 * Real.pi * (2 * (1 + ρ)) = 4 * Real.pi * (1 + ρ) by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hrad]
  have hspi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hs1 : √(1 + ρ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp [hspi, hs1]
  ring_nf

private lemma hasDerivAt_neg_absGaussAux_sub {a ρ : ℝ} (hρ : ρ < 1) :
    HasDerivAt (fun t : ℝ ↦ -absGaussAux a (2 * (1 - t)))
      ((√Real.pi)⁻¹ * ((√(1 - ρ))⁻¹ * Real.exp (-(a ^ 2 / (4 * (1 - ρ)))))) ρ := by
  have h1 : 0 < 2 * (1 - ρ) := by linarith
  have hd : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t)) (-2) ρ := by
    simpa using ((hasDerivAt_const ρ (1 : ℝ)).sub (hasDerivAt_id ρ)).const_mul (2 : ℝ)
  refine (((hasDerivAt_absGaussAux (α := a) h1).comp ρ hd).neg).congr_deriv ?_
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrad : √(2 * Real.pi * (2 * (1 - ρ))) = 2 * √Real.pi * √(1 - ρ) := by
    rw [show 2 * Real.pi * (2 * (1 - ρ)) = 4 * Real.pi * (1 - ρ) by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 4 * Real.pi),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hrad]
  have hspi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi).ne'
  have hs1 : √(1 - ρ) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  field_simp [hspi, hs1]
  ring_nf

private lemma intervalIntegrable_pwlTerm_add {a : ℝ} (ha : 0 ≤ a)
    {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    IntervalIntegrable
      (fun ρ : ℝ ↦ (√(1 + ρ))⁻¹ * Real.exp (-(a ^ 2 / (4 * (1 + ρ))))) volume 0 R := by
  have hsub : Set.uIcc (0 : ℝ) R ⊆ Set.Icc (-1) 1 :=
    Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hR
  have hcont : ContinuousOn (fun ρ : ℝ ↦ absGaussAux a (2 * (1 + ρ))) (Set.uIcc 0 R) :=
    ContinuousOn.comp (continuousOn_absGaussAux ha) (by fun_prop)
      (fun ρ hρ ↦ Set.mem_Ici.mpr (by linarith [(hsub hρ).1]))
  have hderiv : ∀ ρ ∈ Set.Ioo (min 0 R) (max 0 R),
      HasDerivAt (fun t : ℝ ↦ absGaussAux a (2 * (1 + t)))
        ((√Real.pi)⁻¹ * ((√(1 + ρ))⁻¹ * Real.exp (-(a ^ 2 / (4 * (1 + ρ)))))) ρ := fun ρ hρ ↦ by
    have hgt : -1 < ρ := lt_of_le_of_lt (le_min (by norm_num) hR.1) hρ.1
    exact hasDerivAt_absGaussAux_add hgt
  have hint := intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont hderiv (fun ρ _ ↦ by
    have hpi : 0 < Real.pi := Real.pi_pos; positivity)
  have hspi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  simpa [hspi] using hint.const_mul (√Real.pi)

private lemma intervalIntegrable_pwlTerm_sub {a : ℝ} (ha : 0 ≤ a)
    {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    IntervalIntegrable
      (fun ρ : ℝ ↦ (√(1 - ρ))⁻¹ * Real.exp (-(a ^ 2 / (4 * (1 - ρ))))) volume 0 R := by
  have hsub : Set.uIcc (0 : ℝ) R ⊆ Set.Icc (-1) 1 :=
    Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hR
  have hcont : ContinuousOn (fun ρ : ℝ ↦ -absGaussAux a (2 * (1 - ρ))) (Set.uIcc 0 R) :=
    (ContinuousOn.comp (continuousOn_absGaussAux ha) (by fun_prop)
      (fun ρ hρ ↦ Set.mem_Ici.mpr (by linarith [(hsub hρ).2]))).neg
  have hderiv : ∀ ρ ∈ Set.Ioo (min 0 R) (max 0 R),
      HasDerivAt (fun t : ℝ ↦ -absGaussAux a (2 * (1 - t)))
        ((√Real.pi)⁻¹ * ((√(1 - ρ))⁻¹ * Real.exp (-(a ^ 2 / (4 * (1 - ρ)))))) ρ := fun ρ hρ ↦ by
    have hlt : ρ < 1 := lt_of_lt_of_le hρ.2 (max_le (by norm_num) hR.2)
    exact hasDerivAt_neg_absGaussAux_sub hlt
  have hint := intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont hderiv (fun ρ _ ↦ by
    have hpi : 0 < Real.pi := Real.pi_pos; positivity)
  have hspi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  simpa [hspi] using hint.const_mul (√Real.pi)

private lemma integral_pwlTerm_sum_eq {a : ℝ} (ha : 0 ≤ a) {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    (√Real.pi)⁻¹ * ∫ ρ in (0 : ℝ)..R,
        ((√(1 + ρ))⁻¹ * Real.exp (-(a ^ 2 / (4 * (1 + ρ)))) +
          (√(1 - ρ))⁻¹ * Real.exp (-(a ^ 2 / (4 * (1 - ρ))))) =
      absGaussAux a (2 * (1 + R)) - absGaussAux a (2 * (1 - R)) := by
  have hsub : Set.uIcc (0 : ℝ) R ⊆ Set.Icc (-1) 1 :=
    Set.uIcc_subset_Icc ⟨by norm_num, by norm_num⟩ hR
  have hcont1 : ContinuousOn (fun ρ : ℝ ↦ absGaussAux a (2 * (1 + ρ))) (Set.uIcc 0 R) :=
    ContinuousOn.comp (continuousOn_absGaussAux ha) (by fun_prop)
      (fun ρ hρ ↦ Set.mem_Ici.mpr (by linarith [(hsub hρ).1]))
  have hderiv1 : ∀ ρ ∈ Set.Ioo (min 0 R) (max 0 R),
      HasDerivAt (fun t : ℝ ↦ absGaussAux a (2 * (1 + t)))
        ((√Real.pi)⁻¹ * ((√(1 + ρ))⁻¹ * Real.exp (-(a ^ 2 / (4 * (1 + ρ)))))) ρ := fun ρ hρ ↦
    hasDerivAt_absGaussAux_add (lt_of_le_of_lt (le_min (by norm_num) hR.1) hρ.1)
  have hint1 := intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont1 hderiv1 (fun ρ _ ↦ by
    have hpi : 0 < Real.pi := Real.pi_pos; positivity)
  have hftc1 := intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont1
    (fun ρ hρ ↦ (hderiv1 ρ hρ).hasDerivWithinAt) hint1
  have hcont2 : ContinuousOn (fun ρ : ℝ ↦ -absGaussAux a (2 * (1 - ρ))) (Set.uIcc 0 R) :=
    (ContinuousOn.comp (continuousOn_absGaussAux ha) (by fun_prop)
      (fun ρ hρ ↦ Set.mem_Ici.mpr (by linarith [(hsub hρ).2]))).neg
  have hderiv2 : ∀ ρ ∈ Set.Ioo (min 0 R) (max 0 R),
      HasDerivAt (fun t : ℝ ↦ -absGaussAux a (2 * (1 - t)))
        ((√Real.pi)⁻¹ * ((√(1 - ρ))⁻¹ * Real.exp (-(a ^ 2 / (4 * (1 - ρ)))))) ρ := fun ρ hρ ↦
    hasDerivAt_neg_absGaussAux_sub (lt_of_lt_of_le hρ.2 (max_le (by norm_num) hR.2))
  have hint2 := intervalIntegral.intervalIntegrable_deriv_of_nonneg hcont2 hderiv2 (fun ρ _ ↦ by
    have hpi : 0 < Real.pi := Real.pi_pos; positivity)
  have hftc2 := intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont2
    (fun ρ hρ ↦ (hderiv2 ρ hρ).hasDerivWithinAt) hint2
  have hadd := intervalIntegral.integral_add
    (intervalIntegrable_pwlTerm_add ha hR) (intervalIntegrable_pwlTerm_sub ha hR)
  have hadd' := intervalIntegral.integral_add hint1 hint2
  rw [hftc1, hftc2] at hadd'
  have hfactor : (∫ ρ in (0 : ℝ)..R,
      ((√Real.pi)⁻¹ * ((√(1 + ρ))⁻¹ * Real.exp (-(a ^ 2 / (4 * (1 + ρ))))) +
        (√Real.pi)⁻¹ * ((√(1 - ρ))⁻¹ * Real.exp (-(a ^ 2 / (4 * (1 - ρ))))))) =
      (√Real.pi)⁻¹ * ∫ ρ in (0 : ℝ)..R,
        ((√(1 + ρ))⁻¹ * Real.exp (-(a ^ 2 / (4 * (1 + ρ)))) +
          (√(1 - ρ))⁻¹ * Real.exp (-(a ^ 2 / (4 * (1 - ρ))))) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun ρ _ ↦ ?_
    ring
  rw [← hfactor, hadd']
  norm_num
  ring

/-- Closed-form Gaussian expectation for any piecewise-linear mixture correlator with
$\alpha_l \ge 0$ and $R \in [-1, 1]$:
$$\mathbb{E}_{(X, Y) \sim \mathcal{N}(0, \Sigma(R))}[f(X, Y)] =
\mathrm{pwlExpectedOutput}\ L\ w\ \alpha\ R.$$ -/
theorem integral_pwlCorrelator_eq {L : ℕ} {w α : Fin L → ℝ} (hα : ∀ l, 0 ≤ α l)
    {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    ∫ z : EuclideanSpace ℝ (Fin 2), pwlCorrelator L w α (z 0) (z 1) ∂(bivariateNormalLaw R) =
      pwlExpectedOutput L w α R := by
  rw [integral_pwlCorrelator_eq_sum_aux hα hR, pwlExpectedOutput_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← mul_assoc, mul_comm (√Real.pi)⁻¹ (w l), mul_assoc, integral_pwlTerm_sum_eq (hα l) hR]

/-- Interval integrability of `pwlExpectedDeriv L w α` on $0..R$ for all $R \in [-1, 1]$ when
$\alpha_l \ge 0$. -/
theorem intervalIntegrable_pwlExpectedDeriv {L : ℕ} {w α : Fin L → ℝ} (hα : ∀ l, 0 ≤ α l)
    {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    IntervalIntegrable (pwlExpectedDeriv L w α) volume 0 R := by
  have heq : pwlExpectedDeriv L w α = ∑ l : Fin L, fun ρ : ℝ ↦
      w l * ((√Real.pi)⁻¹ *
        ((√(1 + ρ))⁻¹ * Real.exp (-(α l ^ 2 / (4 * (1 + ρ)))) +
          (√(1 - ρ))⁻¹ * Real.exp (-(α l ^ 2 / (4 * (1 - ρ)))))) := by
    ext ρ
    rw [pwlExpectedDeriv_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    rcases le_total 0 (1 + ρ) with h1 | h1 <;> rcases le_total 0 (1 - ρ) with h2 | h2
    · rw [Real.sqrt_mul hpi, Real.sqrt_mul hpi, mul_inv, mul_inv]
      ring
    · rw [Real.sqrt_mul hpi, Real.sqrt_mul hpi, Real.sqrt_eq_zero_of_nonpos h2, mul_inv]
      simp only [inv_zero, zero_mul, add_zero]
      ring
    · rw [Real.sqrt_mul hpi, Real.sqrt_mul hpi, Real.sqrt_eq_zero_of_nonpos h1, mul_inv]
      simp only [inv_zero, zero_mul, zero_add]
      ring
    · rw [Real.sqrt_mul hpi, Real.sqrt_mul hpi, Real.sqrt_eq_zero_of_nonpos h1,
        Real.sqrt_eq_zero_of_nonpos h2]
      simp
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun l _ ↦ ?_
  exact (((intervalIntegrable_pwlTerm_add (hα l) hR).add
    (intervalIntegrable_pwlTerm_sub (hα l) hR)).const_mul (√Real.pi)⁻¹).const_mul (w l)

/-- Integral relation `pwlExpectedOutput L w α R = ∫ ρ in (0 : ℝ)..R, pwlExpectedDeriv L w α ρ`
for all $R \in [-1, 1]$. -/
theorem pwlExpectedOutput_eq_integral_pwlExpectedDeriv {L : ℕ} {w α : Fin L → ℝ}
    (hα : ∀ l, 0 ≤ α l) {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    pwlExpectedOutput L w α R = ∫ ρ in (0 : ℝ)..R, pwlExpectedDeriv L w α ρ := by
  have heq : pwlExpectedDeriv L w α = fun ρ : ℝ ↦
      ∑ l : Fin L, w l * ((√Real.pi)⁻¹ *
        ((√(1 + ρ))⁻¹ * Real.exp (-(α l ^ 2 / (4 * (1 + ρ)))) +
          (√(1 - ρ))⁻¹ * Real.exp (-(α l ^ 2 / (4 * (1 - ρ)))))) := by
    ext ρ
    rw [pwlExpectedDeriv_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    rcases le_total 0 (1 + ρ) with h1 | h1 <;> rcases le_total 0 (1 - ρ) with h2 | h2
    · rw [Real.sqrt_mul hpi, Real.sqrt_mul hpi, mul_inv, mul_inv]
      ring
    · rw [Real.sqrt_mul hpi, Real.sqrt_mul hpi, Real.sqrt_eq_zero_of_nonpos h2, mul_inv]
      simp only [inv_zero, zero_mul, add_zero]
      ring
    · rw [Real.sqrt_mul hpi, Real.sqrt_mul hpi, Real.sqrt_eq_zero_of_nonpos h1, mul_inv]
      simp only [inv_zero, zero_mul, zero_add]
      ring
    · rw [Real.sqrt_mul hpi, Real.sqrt_mul hpi, Real.sqrt_eq_zero_of_nonpos h1,
        Real.sqrt_eq_zero_of_nonpos h2]
      simp
  rw [heq, intervalIntegral.integral_finsetSum]
  · rw [pwlExpectedOutput_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  · intro l _
    exact (((intervalIntegrable_pwlTerm_add (hα l) hR).add
      (intervalIntegrable_pwlTerm_sub (hα l) hR)).const_mul (√Real.pi)⁻¹).const_mul (w l)

end LemmaOne

/-! ### 2. Example 1 ($L_1$ Correlator), Example 2 ($L_2$ Grid Limit), and Huber Bounds -/

section ExamplesAndHuber

/-- Closed-form expected linear rectifier correlator under `bivariateNormalLaw R`:
for all $R \in [-1, 1]$,
$g_{L1}(R) = \frac{2}{\sqrt{\pi}}(\sqrt{1 + R} - \sqrt{1 - R})$. -/
theorem integral_l1Correlator_eq {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    ∫ z : EuclideanSpace ℝ (Fin 2), l1Correlator (z 0) (z 1) ∂(bivariateNormalLaw R) =
      l1ExpectedOutput R := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ l1Correlator (z 0) (z 1)) =
      fun z : EuclideanSpace ℝ (Fin 2) ↦
        pwlCorrelator 1 (fun _ ↦ 1) (fun _ ↦ 0) (z 0) (z 1) := by
    ext z
    exact (pwlCorrelator_l1_eq (z 0) (z 1)).symm
  rw [heq, integral_pwlCorrelator_eq_sum_aux (fun _ ↦ le_rfl) hR]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
  rw [absGaussAux_zero_arg (by linarith [hR.1]), absGaussAux_zero_arg (by linarith [hR.2]),
    l1ExpectedOutput_def, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  calc
    √2 / √Real.pi * (√2 * √(1 + R)) - √2 / √Real.pi * (√2 * √(1 - R))
        = (√2 * √2) / √Real.pi * (√(1 + R) - √(1 - R)) := by ring
    _ = 2 / √Real.pi * (√(1 + R) - √(1 - R)) := by rw [hsq2]

/-- Specialization of `pwlExpectedOutput` to $L = 1, w_1 = 1, \alpha_1 = 0$ equals
`l1ExpectedOutput`. -/
@[simp]
theorem pwlExpectedOutput_l1_eq {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    pwlExpectedOutput 1 (fun _ ↦ 1) (fun _ ↦ 0) R = l1ExpectedOutput R := by
  rw [← integral_pwlCorrelator_eq (fun _ ↦ le_rfl) hR, ← integral_l1Correlator_eq hR]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  exact pwlCorrelator_l1_eq (z 0) (z 1)

/-- Expected derivative $\frac{\partial g}{\partial R}$ of the $L$-term $L_2$ grid PWL correlator
with uniform weights `l2GridWeights L` and linearly spaced offsets `l2GridOffsets c L`. -/
def l2GridExpectedDeriv (c : ℝ) (L : ℕ) (R : ℝ) : ℝ :=
  pwlExpectedDeriv L (l2GridWeights L) (l2GridOffsets c L) R

/-- Definitional unfolding of `l2GridExpectedDeriv`. -/
theorem l2GridExpectedDeriv_def (c : ℝ) (L : ℕ) (R : ℝ) :
    l2GridExpectedDeriv c L R = pwlExpectedDeriv L (l2GridWeights L) (l2GridOffsets c L) R := rfl

/-- Finite-range $L \to \infty$ Riemann-integral limit of `l2GridExpectedDeriv c L R`:
$$\frac{1}{c\sqrt{\pi(1 + R)}} \int_0^c \exp\left[-\frac{x^2}{4(1 + R)}\right] dx +
\frac{1}{c\sqrt{\pi(1 - R)}} \int_0^c \exp\left[-\frac{x^2}{4(1 - R)}\right] dx.$$ -/
def l2FiniteRangeExpectedDeriv (c R : ℝ) : ℝ :=
  (c * √(Real.pi * (1 + R)))⁻¹ * (∫ x in (0 : ℝ)..c, Real.exp (-(x ^ 2 / (4 * (1 + R))))) +
    (c * √(Real.pi * (1 - R)))⁻¹ * (∫ x in (0 : ℝ)..c, Real.exp (-(x ^ 2 / (4 * (1 - R)))))

/-- Definitional unfolding of `l2FiniteRangeExpectedDeriv`. -/
theorem l2FiniteRangeExpectedDeriv_def (c R : ℝ) :
    l2FiniteRangeExpectedDeriv c R =
      (c * √(Real.pi * (1 + R)))⁻¹ * (∫ x in (0 : ℝ)..c, Real.exp (-(x ^ 2 / (4 * (1 + R))))) +
        (c * √(Real.pi * (1 - R)))⁻¹ * (∫ x in (0 : ℝ)..c, Real.exp (-(x ^ 2 / (4 * (1 - R))))) :=
  rfl

private lemma tendsto_riemann_exp_neg_sq {c b : ℝ} (hc : 0 < c) (hb : 0 < b) :
    Tendsto
      (fun L : ℕ ↦ (L : ℝ)⁻¹ * ∑ l : Fin L, Real.exp (-b * (l2GridOffsets c L l) ^ 2))
      atTop (𝓝 (c⁻¹ * ∫ x in (0 : ℝ)..c, Real.exp (-b * x ^ 2))) := by
  let g : ℝ → ℝ := fun x ↦ Real.exp (-b * x ^ 2)
  have hg_cont : Continuous g := by unfold g; fun_prop
  have hbnd : ∀ L : ℕ, 1 ≤ L →
      c⁻¹ * (∫ x in (0 : ℝ)..c, g x) - (L : ℝ)⁻¹ ≤
        (L : ℝ)⁻¹ * ∑ l : Fin L, g (l2GridOffsets c L l) ∧
      (L : ℝ)⁻¹ * ∑ l : Fin L, g (l2GridOffsets c L l) ≤
        c⁻¹ * ∫ x in (0 : ℝ)..c, g x := by
    intro L hL
    have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    let pt : ℕ → ℝ := fun k ↦ c * (k : ℝ) / (L : ℝ)
    have hpt_mono : ∀ k : ℕ, pt k ≤ pt (k + 1) := fun k ↦ by
      dsimp [pt]
      refine div_le_div_of_nonneg_right ?_ hL_pos.le
      have hk : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      exact mul_le_mul_of_nonneg_left hk hc.le
    have hpt_nn : ∀ k : ℕ, 0 ≤ pt k := fun k ↦ by dsimp [pt]; positivity
    have hcell : ∀ k : ℕ,
        g (pt (k + 1)) * (c / (L : ℝ)) ≤ ∫ x in (pt k)..(pt (k + 1)), g x ∧
        ∫ x in (pt k)..(pt (k + 1)), g x ≤ g (pt k) * (c / (L : ℝ)) := fun k ↦ by
      have hdiff : pt (k + 1) - pt k = c / (L : ℝ) := by
        dsimp [pt]
        push_cast
        field_simp [hL_pos.ne']
        ring
      have hlow := intervalIntegral.integral_mono_on (hpt_mono k)
        (intervalIntegrable_const (μ := volume) (c := g (pt (k + 1))))
        (hg_cont.intervalIntegrable _ _)
        (fun x hx ↦ by
          dsimp [g]
          refine Real.exp_le_exp.mpr ?_
          have hsq : x ^ 2 ≤ (pt (k + 1)) ^ 2 :=
            pow_le_pow_left₀ ((hpt_nn k).trans hx.1) hx.2 2
          nlinarith)
      have hup := intervalIntegral.integral_mono_on (hpt_mono k)
        (hg_cont.intervalIntegrable _ _)
        (intervalIntegrable_const (μ := volume) (c := g (pt k)))
        (fun x hx ↦ by
          dsimp [g]
          refine Real.exp_le_exp.mpr ?_
          have hsq : (pt k) ^ 2 ≤ x ^ 2 :=
            pow_le_pow_left₀ (hpt_nn k) hx.1 2
          nlinarith)
      rw [intervalIntegral.integral_const, smul_eq_mul, hdiff, mul_comm (c / (L : ℝ))] at hlow hup
      exact ⟨hlow, hup⟩
    have htele : ∑ k ∈ Finset.range L, ∫ x in (pt k)..(pt (k + 1)), g x =
        ∫ x in (0 : ℝ)..c, g x := by
      have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := L)
        (fun k _ ↦ hg_cont.intervalIntegrable (pt k) (pt (k + 1)))
      have h0 : pt 0 = 0 := by simp [pt]
      have hL_eq : pt L = c := by
        dsimp [pt]
        exact mul_div_cancel_right₀ c hL_pos.ne'
      rwa [h0, hL_eq] at h
    have hsum_low : (∑ k ∈ Finset.range L, g (pt (k + 1))) * (c / (L : ℝ)) ≤
        ∫ x in (0 : ℝ)..c, g x := by
      rw [Finset.sum_mul, ← htele]
      exact Finset.sum_le_sum fun k _ ↦ (hcell k).1
    have hsum_up : ∫ x in (0 : ℝ)..c, g x ≤
        (∑ k ∈ Finset.range L, g (pt k)) * (c / (L : ℝ)) := by
      rw [Finset.sum_mul, ← htele]
      exact Finset.sum_le_sum fun k _ ↦ (hcell k).2
    have hdiff_sums : (∑ k ∈ Finset.range L, g (pt k)) - (∑ k ∈ Finset.range L, g (pt (k + 1))) ≤
        1 := by
      have hsub := Finset.sum_range_sub' (fun k : ℕ ↦ g (pt k)) L
      rw [Finset.sum_sub_distrib] at hsub
      have h0 : g (pt 0) = 1 := by simp [g, pt]
      have hL_nn : 0 ≤ g (pt L) := Real.exp_pos _ |>.le
      linarith
    have hfin : ∑ l : Fin L, g (l2GridOffsets c L l) = ∑ k ∈ Finset.range L, g (pt (k + 1)) := by
      simp only [l2GridOffsets_apply, pt, Nat.cast_add, Nat.cast_one]
      exact Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ g (c * ((k : ℝ) + 1) / (L : ℝ))) L
    rw [hfin]
    have hmul_low : (L : ℝ)⁻¹ * ∑ k ∈ Finset.range L, g (pt (k + 1)) ≤
        c⁻¹ * ∫ x in (0 : ℝ)..c, g x := by
      have h1 : (c / (L : ℝ)) * ∑ k ∈ Finset.range L, g (pt (k + 1)) ≤
          ∫ x in (0 : ℝ)..c, g x := by
        linarith [mul_comm (c / (L : ℝ)) (∑ k ∈ Finset.range L, g (pt (k + 1)))]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
      have heq : c⁻¹ * ((c / (L : ℝ)) * ∑ k ∈ Finset.range L, g (pt (k + 1))) =
          (L : ℝ)⁻¹ * ∑ k ∈ Finset.range L, g (pt (k + 1)) := by
        field_simp [hc.ne', hL_pos.ne']
      rwa [heq] at h2
    have hmul_up : (c⁻¹ * ∫ x in (0 : ℝ)..c, g x) - (L : ℝ)⁻¹ ≤
        (L : ℝ)⁻¹ * ∑ k ∈ Finset.range L, g (pt (k + 1)) := by
      have h1 : ∫ x in (0 : ℝ)..c, g x ≤
          (c / (L : ℝ)) * ((∑ k ∈ Finset.range L, g (pt (k + 1))) + 1) := by
        have hstep : (∑ k ∈ Finset.range L, g (pt k)) * (c / (L : ℝ)) ≤
            ((∑ k ∈ Finset.range L, g (pt (k + 1))) + 1) * (c / (L : ℝ)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
      have heq : c⁻¹ * ((c / (L : ℝ)) * ((∑ k ∈ Finset.range L, g (pt (k + 1))) + 1)) =
          (L : ℝ)⁻¹ * ∑ k ∈ Finset.range L, g (pt (k + 1)) + (L : ℝ)⁻¹ := by
        field_simp [hc.ne', hL_pos.ne']
      rw [heq] at h2
      linarith
    exact ⟨hmul_up, hmul_low⟩
  have hinv_lim : Tendsto (fun L : ℕ ↦ (L : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hlow_lim :
      Tendsto (fun L : ℕ ↦ (c⁻¹ * ∫ x in (0 : ℝ)..c, g x) - (L : ℝ)⁻¹) atTop
        (𝓝 (c⁻¹ * ∫ x in (0 : ℝ)..c, g x)) := by
    have hconst : Tendsto (fun _ : ℕ ↦ c⁻¹ * ∫ x in (0 : ℝ)..c, g x) atTop
        (𝓝 (c⁻¹ * ∫ x in (0 : ℝ)..c, g x)) := tendsto_const_nhds
    simpa only [sub_zero] using hconst.sub hinv_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    exact (hbnd L hL).1
  · filter_upwards [Filter.eventually_ge_atTop 1] with L hL
    exact (hbnd L hL).2

/-- Riemann-sum grid limit: for $c > 0$ and $R \in (-1, 1)$, as $L \to \infty$ the $L$-term PWL
expected derivative `l2GridExpectedDeriv c L R` converges to `l2FiniteRangeExpectedDeriv c R`. -/
theorem tendsto_pwlExpectedDeriv_l2Grid {c R : ℝ} (hc : 0 < c) (hR : R ∈ Set.Ioo (-1) 1) :
    Tendsto (fun L : ℕ ↦ l2GridExpectedDeriv c L R) atTop
      (𝓝 (l2FiniteRangeExpectedDeriv c R)) := by
  have h1 : 0 < 4 * (1 + R) := by linarith [hR.1]
  have h2 : 0 < 4 * (1 - R) := by linarith [hR.2]
  have hlim1 := tendsto_riemann_exp_neg_sq hc (inv_pos.mpr h1)
  have hlim2 := tendsto_riemann_exp_neg_sq hc (inv_pos.mpr h2)
  have hcomb := (hlim1.const_mul (√(Real.pi * (1 + R)))⁻¹).add
    (hlim2.const_mul (√(Real.pi * (1 - R)))⁻¹)
  have htarget :
      (√(Real.pi * (1 + R)))⁻¹ *
          (c⁻¹ * ∫ x in (0 : ℝ)..c, Real.exp (-(4 * (1 + R))⁻¹ * x ^ 2)) +
        (√(Real.pi * (1 - R)))⁻¹ *
          (c⁻¹ * ∫ x in (0 : ℝ)..c, Real.exp (-(4 * (1 - R))⁻¹ * x ^ 2)) =
        l2FiniteRangeExpectedDeriv c R := by
    rw [l2FiniteRangeExpectedDeriv_def, mul_inv (a := c), mul_inv (a := c)]
    have he1 : (∫ x in (0 : ℝ)..c, Real.exp (-(4 * (1 + R))⁻¹ * x ^ 2)) =
        ∫ x in (0 : ℝ)..c, Real.exp (-(x ^ 2 / (4 * (1 + R)))) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring_nf
    have he2 : (∫ x in (0 : ℝ)..c, Real.exp (-(4 * (1 - R))⁻¹ * x ^ 2)) =
        ∫ x in (0 : ℝ)..c, Real.exp (-(x ^ 2 / (4 * (1 - R)))) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      ring_nf
    rw [he1, he2]
    ring
  rw [htarget] at hcomb
  refine hcomb.congr fun L ↦ ?_
  rw [l2GridExpectedDeriv_def, pwlExpectedDeriv_def]
  simp only [l2GridWeights_apply, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    have he : -(l2GridOffsets c L l ^ 2 / (4 * (1 + R))) =
        -(4 * (1 + R))⁻¹ * l2GridOffsets c L l ^ 2 := by ring
    rw [he]
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    have he : -(l2GridOffsets c L l ^ 2 / (4 * (1 - R))) =
        -(4 * (1 - R))⁻¹ * l2GridOffsets c L l ^ 2 := by ring
    rw [he]

/-- Large-$c$ Gaussian integral limit: for any $R \in (-1, 1)$, as $c \to \infty$ the scaled
finite-range derivative $c \cdot \mathrm{l2FiniteRangeExpectedDeriv}\ c\ R$ converges to $2$ (so
$\mathrm{l2FiniteRangeExpectedDeriv}\ c\ R \sim \frac{2}{c}$). -/
theorem tendsto_mul_l2FiniteRangeExpectedDeriv_atTop {R : ℝ} (hR : R ∈ Set.Ioo (-1) 1) :
    Tendsto (fun c : ℝ ↦ c * l2FiniteRangeExpectedDeriv c R) atTop (𝓝 2) := by
  have h1 : 0 < 4 * (1 + R) := by linarith [hR.1]
  have h2 : 0 < 4 * (1 - R) := by linarith [hR.2]
  have hint1 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(x ^ 2 / (4 * (1 + R))))) (Set.Ioi 0) := by
    have h := (integrable_exp_neg_mul_sq (inv_pos.mpr h1)).integrableOn (s := Set.Ioi 0)
    refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    ring_nf
  have hint2 : IntegrableOn (fun x : ℝ ↦ Real.exp (-(x ^ 2 / (4 * (1 - R))))) (Set.Ioi 0) := by
    have h := (integrable_exp_neg_mul_sq (inv_pos.mpr h2)).integrableOn (s := Set.Ioi 0)
    refine h.congr_fun (fun x _ ↦ ?_) measurableSet_Ioi
    ring_nf
  have hlim1 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint1 tendsto_id
  have hlim2 := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hint2 tendsto_id
  have hval1 : ∫ x : ℝ in Set.Ioi 0, Real.exp (-(x ^ 2 / (4 * (1 + R)))) =
      √(Real.pi * (1 + R)) := by
    have hcongr : ∫ x : ℝ in Set.Ioi 0, Real.exp (-(x ^ 2 / (4 * (1 + R)))) =
        ∫ x : ℝ in Set.Ioi 0, Real.exp (-(4 * (1 + R))⁻¹ * x ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      ring_nf
    rw [hcongr, integral_gaussian_Ioi]
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_inv_eq_mul, show Real.pi * (4 * (1 + R)) = 4 * (Real.pi * (1 + R)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  have hval2 : ∫ x : ℝ in Set.Ioi 0, Real.exp (-(x ^ 2 / (4 * (1 - R)))) =
      √(Real.pi * (1 - R)) := by
    have hcongr : ∫ x : ℝ in Set.Ioi 0, Real.exp (-(x ^ 2 / (4 * (1 - R)))) =
        ∫ x : ℝ in Set.Ioi 0, Real.exp (-(4 * (1 - R))⁻¹ * x ^ 2) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      ring_nf
    rw [hcongr, integral_gaussian_Ioi]
    have hpi : 0 < Real.pi := Real.pi_pos
    rw [div_inv_eq_mul, show Real.pi * (4 * (1 - R)) = 4 * (Real.pi * (1 - R)) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    ring
  rw [hval1] at hlim1
  rw [hval2] at hlim2
  have hs1 : √(Real.pi * (1 + R)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by linarith [hR.1]))).ne'
  have hs2 : √(Real.pi * (1 - R)) ≠ 0 :=
    (Real.sqrt_pos.mpr (mul_pos Real.pi_pos (by linarith [hR.2]))).ne'
  have hcomb := (hlim1.const_mul (√(Real.pi * (1 + R)))⁻¹).add
    (hlim2.const_mul (√(Real.pi * (1 - R)))⁻¹)
  rw [inv_mul_cancel₀ hs1, inv_mul_cancel₀ hs2, one_add_one_eq_two] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with c hc
  dsimp only [id_eq]
  rw [l2FiniteRangeExpectedDeriv_def, mul_add c]
  refine congrArg₂ (fun x y : ℝ ↦ x + y) ?_ ?_ <;> (rw [mul_inv]; field_simp [hc.ne'])

/-- Exact expectation of the scaled quadratic correlator: for $c \neq 0$ and $R \in [-1, 1]$, the
expected scaled $L_2$ correlator under `bivariateNormalLaw R` equals $\frac{2}{c} R$. -/
theorem integral_l2Correlator_eq {c : ℝ} (hc : c ≠ 0) {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    ∫ z : EuclideanSpace ℝ (Fin 2), l2Correlator c (z 0) (z 1) ∂(bivariateNormalLaw R) =
      (2 / c) * R := by
  have heq : (fun z : EuclideanSpace ℝ (Fin 2) ↦ l2Correlator c (z 0) (z 1)) =
      fun z : EuclideanSpace ℝ (Fin 2) ↦ (2 / c) * (z 0 * z 1) := by
    ext z
    exact l2Correlator_eq_two_div_mul hc (z 0) (z 1)
  rw [heq, integral_const_mul, integral_mul_coords_bivariateNormalLaw hR]

/-- Expected Huber cross-correlator output $g_{\mathrm{Huber}, \delta}(R)$ for $\delta > 0$,
defined as the average of single-offset PWL expected outputs over $\alpha \in [0, \delta]$. -/
def huberExpectedOutput (δ R : ℝ) : ℝ :=
  δ⁻¹ * ∫ α in (0 : ℝ)..δ, pwlExpectedOutput 1 (fun _ ↦ 1) (fun _ ↦ α) R

/-- Definitional unfolding of `huberExpectedOutput`. -/
theorem huberExpectedOutput_def (δ R : ℝ) :
    huberExpectedOutput δ R =
      δ⁻¹ * ∫ α in (0 : ℝ)..δ, pwlExpectedOutput 1 (fun _ ↦ 1) (fun _ ↦ α) R := rfl

/-- Exact expectation of `huberCorrelator δ` under `bivariateNormalLaw R` for $\delta > 0$ and
$R \in [-1, 1]$. -/
theorem integral_huberCorrelator_eq {δ : ℝ} (hδ : 0 < δ) {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    ∫ z : EuclideanSpace ℝ (Fin 2), huberCorrelator δ (z 0) (z 1) ∂(bivariateNormalLaw R) =
      huberExpectedOutput δ R := by
  have hcongr :
      (∫ z : EuclideanSpace ℝ (Fin 2), huberCorrelator δ (z 0) (z 1) ∂(bivariateNormalLaw R)) =
        δ⁻¹ * ∫ z : EuclideanSpace ℝ (Fin 2),
          (∫ α in (0 : ℝ)..δ, pwlCorrelator 1 (fun _ ↦ 1) (fun _ ↦ α) (z 0) (z 1))
            ∂(bivariateNormalLaw R) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    exact huberCorrelator_eq_integral hδ (z 0) (z 1)
  rw [hcongr, huberExpectedOutput_def]
  congr 1
  simp_rw [intervalIntegral.integral_of_le hδ.le]
  let μ_α : Measure ℝ := volume.restrict (Set.Ioc 0 δ)
  have hfin_α : IsFiniteMeasure μ_α := isFiniteMeasure_restrict.mpr (by simp)
  have hcont : Continuous
      (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
        pwlCorrelator 1 (fun _ ↦ 1) (fun _ ↦ p.2) (p.1 0) (p.1 1)) := by
    have hp0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst
    have hp1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ p.1 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst
    simp only [pwlCorrelator_def, pwlBasis_def, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, one_mul]
    fun_prop
  have hint_z : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 0| + |z 1|)
      (bivariateNormalLaw R) := by
    have hm0 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 0|) (bivariateNormalLaw R) := by
      rw [bivariateNormalLaw_def]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).comp_memLp'
        IsGaussian.memLp_two_id).integrable one_le_two).norm
    have hm1 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ |z 1|) (bivariateNormalLaw R) := by
      rw [bivariateNormalLaw_def]
      exact (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).comp_memLp'
        IsGaussian.memLp_two_id).integrable one_le_two).norm
    exact hm0.add hm1
  have hint_prod : Integrable
      (Function.uncurry fun (z : EuclideanSpace ℝ (Fin 2)) (α : ℝ) ↦
        pwlCorrelator 1 (fun _ ↦ 1) (fun _ ↦ α) (z 0) (z 1))
      ((bivariateNormalLaw R).prod μ_α) := by
    refine (hint_z.mul_prod (integrable_const (1 : ℝ))).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    dsimp only [Function.uncurry]
    rw [Real.norm_eq_abs, mul_one]
    have habs_eq : pwlCorrelator 1 (fun _ ↦ 1) (fun _ ↦ p.2) (p.1 0) (p.1 1) =
        pwlCorrelator 1 (fun _ ↦ 1) (fun _ ↦ |p.2|) (p.1 0) (p.1 1) := by
      rcases le_total 0 p.2 with hp2 | hp2
      · rw [abs_of_nonneg hp2]
      · rw [abs_of_nonpos hp2]
        simp only [pwlCorrelator_def, pwlBasis_def, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, one_mul, sub_eq_add_neg, neg_neg]
        rw [add_comm |p.1 0 + p.1 1 + p.2| _, add_comm |p.1 0 + -p.1 1 + p.2| _]
    rw [habs_eq]
    exact abs_pwlCorrelator_le (fun _ ↦ zero_le_one) (by simp) (fun _ ↦ abs_nonneg p.2)
      (p.1 0) (p.1 1)
  rw [MeasureTheory.integral_integral_swap hint_prod]
  refine setIntegral_congr_fun measurableSet_Ioc fun α hα ↦ ?_
  exact integral_pwlCorrelator_eq (fun _ ↦ hα.1.le) hR

/-- Comparison inequality between the expected Huber correlator and the linear rectifier
correlator: for $\delta > 0$ and $R \in [0, 1]$,
$0 \le g_{\mathrm{Huber}, \delta}(R) \le g_{L1}(R)$. -/
theorem huberExpectedOutput_le_l1ExpectedOutput {δ : ℝ} (hδ : 0 < δ) {R : ℝ}
    (hR : R ∈ Set.Icc 0 1) :
    0 ≤ huberExpectedOutput δ R ∧ huberExpectedOutput δ R ≤ l1ExpectedOutput R := by
  have hR_full : R ∈ Set.Icc (-1) 1 := ⟨by linarith [hR.1], hR.2⟩
  have hpt : ∀ α : ℝ, 0 ≤ pwlExpectedOutput 1 (fun _ ↦ 1) (fun _ ↦ α) R ∧
      pwlExpectedOutput 1 (fun _ ↦ 1) (fun _ ↦ α) R ≤ l1ExpectedOutput R := by
    intro α
    rw [← pwlExpectedOutput_l1_eq hR_full, pwlExpectedOutput_def, pwlExpectedOutput_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero, Real.exp_zero,
      mul_one]
    have hint_α : IntervalIntegrable
        (fun ρ : ℝ ↦ (√(1 + ρ))⁻¹ * Real.exp (-(α ^ 2 / (4 * (1 + ρ)))) +
          (√(1 - ρ))⁻¹ * Real.exp (-(α ^ 2 / (4 * (1 - ρ))))) volume 0 R := by
      simpa only [sq_abs] using
        (intervalIntegrable_pwlTerm_add (abs_nonneg α) hR_full).add
          (intervalIntegrable_pwlTerm_sub (abs_nonneg α) hR_full)
    have hint_0 : IntervalIntegrable
        (fun ρ : ℝ ↦ (√(1 + ρ))⁻¹ + (√(1 - ρ))⁻¹) volume 0 R := by
      simpa using (intervalIntegrable_pwlTerm_add (le_refl (0 : ℝ)) hR_full).add
        (intervalIntegrable_pwlTerm_sub (le_refl (0 : ℝ)) hR_full)
    have hspi_nn : 0 ≤ (√Real.pi)⁻¹ := by positivity
    refine ⟨mul_nonneg hspi_nn ?_, mul_le_mul_of_nonneg_left ?_ hspi_nn⟩
    · refine intervalIntegral.integral_nonneg hR.1 fun ρ hρ ↦ ?_
      positivity
    · refine intervalIntegral.integral_mono_on hR.1 hint_α hint_0 fun ρ hρ ↦ ?_
      have hexp1 : Real.exp (-(α ^ 2 / (4 * (1 + ρ)))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hden : 0 ≤ 4 * (1 + ρ) := by linarith [hρ.1]
        have hdiv : 0 ≤ α ^ 2 / (4 * (1 + ρ)) := div_nonneg (sq_nonneg α) hden
        linarith
      have hexp2 : Real.exp (-(α ^ 2 / (4 * (1 - ρ)))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have hden : 0 ≤ 4 * (1 - ρ) := by linarith [hρ.2, hR.2]
        have hdiv : 0 ≤ α ^ 2 / (4 * (1 - ρ)) := div_nonneg (sq_nonneg α) hden
        linarith
      exact add_le_add
        (mul_le_of_le_one_right (by positivity) hexp1)
        (mul_le_of_le_one_right (by positivity) hexp2)
  have hcont_α : Continuous (fun α : ℝ ↦ pwlExpectedOutput 1 (fun _ ↦ 1) (fun _ ↦ α) R) := by
    have heq : (fun α : ℝ ↦ pwlExpectedOutput 1 (fun _ ↦ 1) (fun _ ↦ α) R) =
        fun α : ℝ ↦ absGaussAux |α| (2 * (1 + R)) - absGaussAux |α| (2 * (1 - R)) := by
      ext α
      rw [pwlExpectedOutput_def]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul]
      simpa only [sq_abs] using integral_pwlTerm_sum_eq (abs_nonneg α) hR_full
    rw [heq]
    exact ((continuous_absGaussAux_left (2 * (1 + R))).comp continuous_abs).sub
      ((continuous_absGaussAux_left (2 * (1 - R))).comp continuous_abs)
  have hint_int : IntervalIntegrable
      (fun α : ℝ ↦ pwlExpectedOutput 1 (fun _ ↦ 1) (fun _ ↦ α) R) volume 0 δ :=
    hcont_α.intervalIntegrable 0 δ
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ l1ExpectedOutput R) volume 0 δ :=
    intervalIntegrable_const
  have hδ_inv_nn : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
  rw [huberExpectedOutput_def]
  refine ⟨mul_nonneg hδ_inv_nn ?_, ?_⟩
  · exact intervalIntegral.integral_nonneg hδ.le fun α _ ↦ (hpt α).1
  · calc δ⁻¹ * ∫ α in (0 : ℝ)..δ, pwlExpectedOutput 1 (fun _ ↦ 1) (fun _ ↦ α) R
        ≤ δ⁻¹ * ∫ _ in (0 : ℝ)..δ, l1ExpectedOutput R :=
          mul_le_mul_of_nonneg_left
            (intervalIntegral.integral_mono_on hδ.le hint_int hint_const fun α _ ↦ (hpt α).2)
            hδ_inv_nn
      _ = l1ExpectedOutput R := by
          rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
            inv_mul_cancel_left₀ hδ.ne']

end ExamplesAndHuber

end Papers.arxiv_2304_09242
