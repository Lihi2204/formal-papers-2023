module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Vila, Narayanaswamy Balakrishnan,
   Raul Matsushita, "A closed-form expression for the variance of truncated distribution and its
   uses", arXiv:2303.06839 (v1), https://arxiv.org/abs/2303.06839. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06839.TableConstants
public import Papers.arxiv_2303_06839.VarianceAsymptotics
public import TauCeti.Probability.Distributions.TruncatedNormal.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Truncated Cauchy and Gaussian Examples, Tail Scaling, and Section 3 Power-Law Identities

This module formalizes Examples 2.1 and 2.2 (including their truncated probability densities,
variance and $H(\ell)$ formulas, asymptotic limits of $H(\ell)$ and $\ell H(\ell)$, and the
counterexample for Example 2.2) and the truncation grid, power-law equivalence, and
log-log scaling identities from Sections 2.2 and 3 of Roberto Vila, Narayanaswamy Balakrishnan,
and Raul Matsushita, *"A closed-form expression for the variance of truncated distribution and
its uses"* (`arXiv:2303.06839v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_06839.symmTruncatedCauchyDensity`,
  `Papers.arxiv_2303_06839.truncatedMeasure_cauchyMeasure_zero_one_eq_withDensity`,
  `Papers.arxiv_2303_06839.varianceRatioH_cauchyMeasure_zero_one`,
  `Papers.arxiv_2303_06839.variance_truncatedMeasure_cauchyMeasure_zero_one`,
  `Papers.arxiv_2303_06839.tendsto_varianceRatioH_cauchyMeasure_zero_one_nhdsGT_zero`,
  `Papers.arxiv_2303_06839.tendsto_varianceRatioH_cauchyMeasure_zero_one_atTop`,
  `Papers.arxiv_2303_06839.tendsto_mul_varianceRatioH_cauchyMeasure_zero_one_atTop`:
  density, variance, $H(\ell)$, and asymptotic scalings of the symmetrically truncated standard
  Cauchy distribution (Example 2.1).
* `Papers.arxiv_2303_06839.symmTruncatedNormalDensity`,
  `Papers.arxiv_2303_06839.symmTruncatedNormalDensity_eq_truncatedNormalPDFReal`,
  `Papers.arxiv_2303_06839.truncatedMeasure_gaussianReal_zero_one_eq_truncatedNormalMeasure`,
  `Papers.arxiv_2303_06839.truncatedMeasure_gaussianReal_zero_one_eq_withDensity`,
  `Papers.arxiv_2303_06839.symmTruncatedNormalBoundaryDensity`,
  `Papers.arxiv_2303_06839.symmTruncatedNormalBoundaryDensity_eq_truncatedNormalPDFReal`,
  `Papers.arxiv_2303_06839.tendsto_symmTruncatedNormalDensity_nhdsLT`,
  `Papers.arxiv_2303_06839.varianceRatioH_gaussianReal_zero_one`,
  `Papers.arxiv_2303_06839.variance_truncatedMeasure_gaussianReal_zero_one`,
  `Papers.arxiv_2303_06839.tendsto_mul_varianceRatioH_gaussianReal_zero_one_atTop`:
  density, agreement with `TauCeti.Probability.truncatedNormalMeasure` and
  `TauCeti.Probability.truncatedNormalPDFReal`, variance, repaired $H(\ell)$, and tail limit
  $\ell H(\ell) \to 0$ for the symmetrically truncated standard Gaussian distribution
  (Example 2.2).
* `Papers.arxiv_2303_06839.printed_example2_2_rhs_neg`,
  `Papers.arxiv_2303_06839.varianceRatioH_gaussianReal_zero_one_ne_printed`:
  counterexample at $\ell = 1 \in (0, 1]$ showing that the literal expression
  $1 / \ell^2 - 2 / (\ell^3 f(\ell))$ printed in Example 2.2 is strictly negative and unequal to
  $H(1)$.
* `Papers.arxiv_2303_06839.truncationGridPoint`,
  `Papers.arxiv_2303_06839.truncationGridPoint_pos`,
  `Papers.arxiv_2303_06839.truncationGridPoint_self`,
  `Papers.arxiv_2303_06839.powerLaw_ratio_eq_iff`,
  `Papers.arxiv_2303_06839.log_ratio_of_powerLaw`:
  the truncation grid, power-law equivalence, and log-log scaling relation from Section 3.

## Source correspondence

* Example 2.1 (lines 740–746 & 757–761) ↔
  `symmTruncatedCauchyDensity`,
  `truncatedMeasure_cauchyMeasure_zero_one_eq_withDensity`,
  `varianceRatioH_cauchyMeasure_zero_one`,
  `variance_truncatedMeasure_cauchyMeasure_zero_one`,
  `tendsto_varianceRatioH_cauchyMeasure_zero_one_nhdsGT_zero`,
  `tendsto_varianceRatioH_cauchyMeasure_zero_one_atTop`,
  `tendsto_mul_varianceRatioH_cauchyMeasure_zero_one_atTop`
* Example 2.2 (lines 748–761) ↔
  `symmTruncatedNormalDensity`,
  `symmTruncatedNormalDensity_eq_truncatedNormalPDFReal`,
  `truncatedMeasure_gaussianReal_zero_one_eq_truncatedNormalMeasure`,
  `truncatedMeasure_gaussianReal_zero_one_eq_withDensity`,
  `symmTruncatedNormalBoundaryDensity`,
  `symmTruncatedNormalBoundaryDensity_eq_truncatedNormalPDFReal`,
  `tendsto_symmTruncatedNormalDensity_nhdsLT`,
  `varianceRatioH_gaussianReal_zero_one`,
  `variance_truncatedMeasure_gaussianReal_zero_one`,
  `tendsto_mul_varianceRatioH_gaussianReal_zero_one_atTop`
* Section 3 (lines 775–782) ↔
  `truncationGridPoint`, `powerLaw_ratio_eq_iff`, `log_ratio_of_powerLaw`
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2303_06839

/-! ### Example 2.1: Symmetrically truncated standard Cauchy distribution -/

/-- The probability density function
$f(x) = (2 \arctan \ell)^{-1} (1 + x^2)^{-1} \mathbf{1}_{|x| < \ell}$
of the symmetrically truncated standard Cauchy distribution on $(-\ell, \ell)$. -/
noncomputable def symmTruncatedCauchyDensity (ℓ x : ℝ) : ℝ :=
  if |x| < ℓ then (2 * Real.arctan ℓ)⁻¹ * (1 + x ^ 2)⁻¹ else 0

/-- Definitional unfolding of `symmTruncatedCauchyDensity`. -/
theorem symmTruncatedCauchyDensity_def (ℓ x : ℝ) :
    symmTruncatedCauchyDensity ℓ x =
      if |x| < ℓ then (2 * Real.arctan ℓ)⁻¹ * (1 + x ^ 2)⁻¹ else 0 :=
  rfl

/-- Evaluation formula for `symmTruncatedCauchyDensity`. -/
@[simp, grind =]
theorem symmTruncatedCauchyDensity_apply (ℓ x : ℝ) :
    symmTruncatedCauchyDensity ℓ x =
      if |x| < ℓ then (2 * Real.arctan ℓ)⁻¹ * (1 + x ^ 2)⁻¹ else 0 :=
  rfl

/-- For `0 < ℓ`, the symmetrically truncated standard Cauchy distribution on `(-ℓ, ℓ]` has
Lebesgue density `symmTruncatedCauchyDensity ℓ` (Example 2.1). -/
theorem truncatedMeasure_cauchyMeasure_zero_one_eq_withDensity {ℓ : ℝ} (hℓ : 0 < ℓ) :
    truncatedMeasure (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1)) (-ℓ) ℓ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (symmTruncatedCauchyDensity ℓ x)) := by
  have harctan : 0 < Real.arctan ℓ := Real.arctan_pos.mpr hℓ
  have hpi : 0 < Real.pi := Real.pi_pos
  have hmass : ProbabilityTheory.cauchyMeasure 0 1 (Set.Ioc (-ℓ) ℓ) =
      ENNReal.ofReal (2 * Real.arctan ℓ / Real.pi) := by
    rw [← ProbabilityTheory.measure_cdf (ProbabilityTheory.cauchyMeasure 0 1),
      (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1)).measure_Ioc,
      TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero ℓ,
      TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero (-ℓ)]
    simp only [sub_zero, NNReal.coe_one, div_one, Real.arctan_neg]
    congr 1
    ring
  rw [truncatedMeasure_cdf_eq_cond, ProbabilityTheory.cond, hmass,
    ProbabilityTheory.cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,
    restrict_withDensity measurableSet_Ioc, ← withDensity_indicator measurableSet_Ioc]
  have hinv_ne_top : (ENNReal.ofReal (2 * Real.arctan ℓ / Real.pi))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (div_pos (mul_pos two_pos harctan) hpi)).ne'
  refine Measure.ext fun s hs ↦ ?_
  rw [smul_apply, smul_eq_mul, withDensity_apply _ hs, withDensity_apply _ hs,
    ← lintegral_const_mul' _ _ hinv_ne_top]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  have hne : ∀ᵐ x ∂volume, x ≠ ℓ := by
    rw [ae_iff]
    simp [Set.ofPred_eq_eq_singleton]
  filter_upwards [hne] with x hx
  have hmem_iff : x ∈ Set.Ioc (-ℓ) ℓ ↔ |x| < ℓ := by
    rw [Set.mem_Ioc, abs_lt]
    constructor
    · intro h
      exact ⟨h.1, lt_of_le_of_ne h.2 hx⟩
    · intro h
      exact ⟨h.1, h.2.le⟩
  rw [symmTruncatedCauchyDensity_apply]
  by_cases h : |x| < ℓ
  · rw [ite_eq_left h, Set.indicator_of_mem (hmem_iff.mpr h),
      ProbabilityTheory.cauchyPDF, ProbabilityTheory.cauchyPDFReal_def,
      ← ENNReal.ofReal_inv_of_pos (div_pos (mul_pos two_pos harctan) hpi),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (div_pos (mul_pos two_pos harctan) hpi).le)]
    congr 1
    simp only [sub_zero, NNReal.coe_one, one_pow, mul_one]
    field_simp [hpi.ne', harctan.ne', show (1 : ℝ) + x ^ 2 ≠ 0 by positivity]
    ring
  · rw [ite_eq_right h, Set.indicator_of_notMem (mt hmem_iff.mp h), mul_zero, ENNReal.ofReal_zero]

/-- For `0 < ℓ`, the variance ratio $H(\ell)$ of the symmetrically truncated standard Cauchy
distribution is
$$H(\ell) = \frac{1}{\ell \arctan \ell} - \frac{1}{\ell^2}.$$ -/
theorem varianceRatioH_cauchyMeasure_zero_one {ℓ : ℝ} (hℓ : 0 < ℓ) :
    varianceRatioH (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1)) ℓ =
      1 / (ℓ * Real.arctan ℓ) - 1 / ℓ ^ 2 := by
  have harctan : 0 < Real.arctan ℓ := Real.arctan_pos.mpr hℓ
  rw [varianceRatioH_apply, skewingConstC_cauchyMeasure_zero_one hℓ.ne',
    TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero ℓ]
  simp only [sub_zero, NNReal.coe_one, div_one]
  field_simp [hℓ.ne', Real.pi_ne_zero, harctan.ne']
  ring

/-- For `0 < ℓ`, the variance of the symmetrically truncated standard Cauchy distribution on
$(-\ell, \ell]$ is
$$\mathrm{Var}(X) = \frac{\ell}{\arctan \ell} - 1.$$ -/
theorem variance_truncatedMeasure_cauchyMeasure_zero_one {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Var[id; truncatedMeasure
      (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1)) (-ℓ) ℓ] =
        ℓ / Real.arctan ℓ - 1 := by
  have harctan : 0 < Real.arctan ℓ := Real.arctan_pos.mpr hℓ
  have hG : (1 / 2 : ℝ) < ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1) ℓ := by
    rw [TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero ℓ]
    simp only [sub_zero, NNReal.coe_one, div_one]
    have : 0 < Real.arctan ℓ / Real.pi := div_pos harctan Real.pi_pos
    linarith
  rw [variance_truncatedMeasure_symm_eq
      (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1)) hℓ hG,
    varianceRatioH_cauchyMeasure_zero_one hℓ]
  field_simp [hℓ.ne', harctan.ne']

/-- For the symmetrically truncated standard Cauchy distribution, $H(\ell) \to 1 / 3$ as
$\ell \to 0^+$ (Proposition 2.12 and follow-up to Example 2.1). -/
theorem tendsto_varianceRatioH_cauchyMeasure_zero_one_nhdsGT_zero :
    Tendsto
      (varianceRatioH (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1)))
      (𝓝[>] 0) (𝓝 (1 / 3)) := by
  have hd : HasDerivAt
      (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1))
      (1 / Real.pi) 0 := by
    have hfun : (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1) : ℝ → ℝ) =
        fun x ↦ 1 / 2 + Real.arctan x / Real.pi := by
      ext x
      rw [TauCeti.Probability.cdf_cauchyMeasure_of_scale_ne_zero 0 one_ne_zero x]
      simp
    rw [hfun]
    have h1 := ((Real.hasDerivAt_arctan 0).div_const Real.pi).const_add (1 / 2 : ℝ)
    simpa using h1
  exact tendsto_varianceRatioH_nhdsGT_zero
    (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1))
    hd (div_pos one_pos Real.pi_pos)

/-- For the symmetrically truncated standard Cauchy distribution, $H(\ell) \to 0$ as
$\ell \to \infty$ (Proposition 2.12 and follow-up to Example 2.1). -/
theorem tendsto_varianceRatioH_cauchyMeasure_zero_one_atTop :
    Tendsto
      (varianceRatioH (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1)))
      atTop (𝓝 0) :=
  tendsto_varianceRatioH_atTop
    (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1))
    (ProbabilityTheory.tendsto_cdf_atTop (ProbabilityTheory.cauchyMeasure 0 1))

/-- For the symmetrically truncated standard Cauchy distribution, $\ell H(\ell) \to 2 / \pi$ as
$\ell \to \infty$. -/
theorem tendsto_mul_varianceRatioH_cauchyMeasure_zero_one_atTop :
    Tendsto
      (fun ℓ : ℝ ↦ ℓ * varianceRatioH
        (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1)) ℓ)
      atTop (𝓝 (2 / Real.pi)) := by
  have h_ev : (fun ℓ : ℝ ↦ ℓ * varianceRatioH
      (ProbabilityTheory.cdf (ProbabilityTheory.cauchyMeasure 0 1)) ℓ) =ᶠ[atTop]
        fun ℓ : ℝ ↦ 1 / Real.arctan ℓ - 1 / ℓ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
    have harctan : 0 < Real.arctan ℓ := Real.arctan_pos.mpr hℓ
    rw [varianceRatioH_cauchyMeasure_zero_one hℓ]
    field_simp [hℓ.ne', harctan.ne']
  rw [tendsto_congr' h_ev]
  have h1 : Tendsto (fun ℓ : ℝ ↦ 1 / Real.arctan ℓ) atTop (𝓝 (1 / (Real.pi / 2))) :=
    tendsto_const_nhds.div (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds)
      (half_pos Real.pi_pos).ne'
  have h2 : Tendsto (fun ℓ : ℝ ↦ 1 / ℓ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  convert h1.sub h2 using 2
  ring

/-! ### Example 2.2: Symmetrically truncated standard Gaussian distribution -/

/-- The probability density function
$f(x) = \{\sqrt{2\pi}[1 - 2\Phi(-\ell)]\}^{-1}\exp(-x^2/2)\mathbf{1}_{|x| < \ell}$ of the
symmetrically truncated standard Gaussian distribution on $(-\ell, \ell)$. -/
noncomputable def symmTruncatedNormalDensity (ℓ x : ℝ) : ℝ :=
  if |x| < ℓ then
    (√(2 * Real.pi) *
      (1 - 2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-ℓ)))⁻¹ *
        Real.exp (-x ^ 2 / 2)
  else 0

/-- Definitional unfolding of `symmTruncatedNormalDensity`. -/
theorem symmTruncatedNormalDensity_def (ℓ x : ℝ) :
    symmTruncatedNormalDensity ℓ x =
      if |x| < ℓ then
        (√(2 * Real.pi) *
          (1 - 2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-ℓ)))⁻¹ *
            Real.exp (-x ^ 2 / 2)
      else 0 :=
  rfl

/-- Evaluation formula for `symmTruncatedNormalDensity`. -/
@[simp, grind =]
theorem symmTruncatedNormalDensity_apply (ℓ x : ℝ) :
    symmTruncatedNormalDensity ℓ x =
      if |x| < ℓ then
        (√(2 * Real.pi) *
          (1 - 2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-ℓ)))⁻¹ *
            Real.exp (-x ^ 2 / 2)
      else 0 :=
  rfl

/-- For `0 < ℓ`, `symmTruncatedNormalDensity ℓ` coincides pointwise with the canonical truncated
normal density `TauCeti.Probability.truncatedNormalPDFReal 0 1 (Set.Ioo (-ℓ) ℓ)`. -/
theorem symmTruncatedNormalDensity_eq_truncatedNormalPDFReal {ℓ : ℝ} (hℓ : 0 < ℓ) (x : ℝ) :
    symmTruncatedNormalDensity ℓ x =
      TauCeti.Probability.truncatedNormalPDFReal 0 1 (Set.Ioo (-ℓ) ℓ) x := by
  rw [symmTruncatedNormalDensity_apply]
  by_cases hx : |x| < ℓ
  · have hmem : x ∈ Set.Ioo (-ℓ) ℓ := abs_lt.mp hx
    rw [ite_eq_left hx, TauCeti.Probability.truncatedNormalPDFReal_of_mem hmem,
      TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
        (by linarith : -ℓ ≤ ℓ) Subset.rfl Set.Ioo_subset_Icc_self,
      ProbabilityTheory.gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one, mul_one, neg_div]
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, mul_inv]
    ring
  · have hnot : x ∉ Set.Ioo (-ℓ) ℓ := fun h ↦ hx (abs_lt.mpr h)
    rw [ite_eq_right hx, TauCeti.Probability.truncatedNormalPDFReal_of_notMem hnot]

/-- For any `ℓ : ℝ`, `truncatedMeasure (cdf (gaussianReal 0 1)) (-ℓ) ℓ` equals the canonical
`TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo (-ℓ) ℓ)`. -/
theorem truncatedMeasure_gaussianReal_zero_one_eq_truncatedNormalMeasure (ℓ : ℝ) :
    truncatedMeasure (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) (-ℓ) ℓ =
      TauCeti.Probability.truncatedNormalMeasure 0 1 (Set.Ioo (-ℓ) ℓ) := by
  rw [truncatedMeasure_cdf_eq_cond, ← TauCeti.Probability.truncatedNormalMeasure_def]
  have h1 : Real.toEReal ⁻¹' Set.Ioo ((-ℓ : ℝ) : EReal) (ℓ : EReal) ⊆ Set.Ioo (-ℓ) ℓ := by
    intro x hx
    exact ⟨EReal.coe_lt_coe_iff.mp hx.1, EReal.coe_lt_coe_iff.mp hx.2⟩
  have h2 : Set.Ioo (-ℓ) ℓ ⊆ Real.toEReal ⁻¹' Set.Icc ((-ℓ : ℝ) : EReal) (ℓ : EReal) := by
    intro x hx
    exact ⟨EReal.coe_le_coe_iff.mpr hx.1.le, EReal.coe_le_coe_iff.mpr hx.2.le⟩
  have hpre : Real.toEReal ⁻¹' Set.Ioc ((-ℓ : ℝ) : EReal) (ℓ : EReal) = Set.Ioc (-ℓ) ℓ := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioc, EReal.coe_lt_coe_iff, EReal.coe_le_coe_iff]
  rw [TauCeti.Probability.truncatedNormalMeasure_eq_preimage_Ioc (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    h1 h2, hpre]

/-- For `0 < ℓ`, the symmetrically truncated standard Gaussian distribution on `(-ℓ, ℓ]` has
Lebesgue density `symmTruncatedNormalDensity ℓ` (Example 2.2). -/
theorem truncatedMeasure_gaussianReal_zero_one_eq_withDensity {ℓ : ℝ} (hℓ : 0 < ℓ) :
    truncatedMeasure (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) (-ℓ) ℓ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (symmTruncatedNormalDensity ℓ x)) := by
  rw [truncatedMeasure_gaussianReal_zero_one_eq_truncatedNormalMeasure ℓ,
    TauCeti.Probability.truncatedNormalMeasure_eq_withDensity 0 one_ne_zero measurableSet_Ioo]
  congr 1
  ext x
  rw [TauCeti.Probability.truncatedNormalPDF_eq_ofReal,
    symmTruncatedNormalDensity_eq_truncatedNormalPDFReal hℓ]

/-- The boundary value $f(\ell) = \{\sqrt{2\pi}[1 - 2\Phi(-\ell)]\}^{-1}\exp(-\ell^2/2)$ of the
symmetrically truncated standard Gaussian density appearing in the variance formula
$\sigma^2 = 1 - 2\ell f(\ell)$. -/
noncomputable def symmTruncatedNormalBoundaryDensity (ℓ : ℝ) : ℝ :=
  (√(2 * Real.pi) *
    (1 - 2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-ℓ)))⁻¹ *
      Real.exp (-ℓ ^ 2 / 2)

/-- Definitional unfolding of `symmTruncatedNormalBoundaryDensity`. -/
theorem symmTruncatedNormalBoundaryDensity_def (ℓ : ℝ) :
    symmTruncatedNormalBoundaryDensity ℓ =
      (√(2 * Real.pi) *
        (1 - 2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-ℓ)))⁻¹ *
          Real.exp (-ℓ ^ 2 / 2) :=
  rfl

/-- Evaluation formula for `symmTruncatedNormalBoundaryDensity`. -/
@[simp, grind =]
theorem symmTruncatedNormalBoundaryDensity_apply (ℓ : ℝ) :
    symmTruncatedNormalBoundaryDensity ℓ =
      (√(2 * Real.pi) *
        (1 - 2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-ℓ)))⁻¹ *
          Real.exp (-ℓ ^ 2 / 2) :=
  rfl

/-- For `0 < ℓ`, `symmTruncatedNormalBoundaryDensity ℓ` coincides with
`TauCeti.Probability.truncatedNormalPDFReal 0 1 (Set.Icc (-ℓ) ℓ) ℓ`. -/
theorem symmTruncatedNormalBoundaryDensity_eq_truncatedNormalPDFReal {ℓ : ℝ} (hℓ : 0 < ℓ) :
    symmTruncatedNormalBoundaryDensity ℓ =
      TauCeti.Probability.truncatedNormalPDFReal 0 1 (Set.Icc (-ℓ) ℓ) ℓ := by
  have hmem : ℓ ∈ Set.Icc (-ℓ) ℓ := ⟨by linarith, le_rfl⟩
  rw [TauCeti.Probability.truncatedNormalPDFReal_of_mem hmem,
    TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one 0 one_ne_zero
      (by linarith : -ℓ ≤ ℓ) Set.Ioo_subset_Icc_self Subset.rfl,
    ProbabilityTheory.gaussianPDFReal_def, symmTruncatedNormalBoundaryDensity_apply]
  simp only [sub_zero, NNReal.coe_one, Real.sqrt_one, div_one, mul_one, neg_div]
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg, mul_inv]
  ring

/-- For `0 < ℓ`, `symmTruncatedNormalBoundaryDensity ℓ` is the left limit $\lim_{x \to \ell^-}
f(x)$ of `symmTruncatedNormalDensity ℓ`. -/
theorem tendsto_symmTruncatedNormalDensity_nhdsLT {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Tendsto (symmTruncatedNormalDensity ℓ) (𝓝[<] ℓ)
      (𝓝 (symmTruncatedNormalBoundaryDensity ℓ)) := by
  let c : ℝ := (√(2 * Real.pi) *
    (1 - 2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-ℓ)))⁻¹
  have hcont : Continuous (fun x : ℝ ↦ c * Real.exp (-x ^ 2 / 2)) := by fun_prop
  refine (hcont.tendsto ℓ |>.mono_left nhdsWithin_le_nhds).congr' ?_
  have hpos : ∀ᶠ x in 𝓝[<] ℓ, -ℓ < x :=
    nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : -ℓ < ℓ))
  filter_upwards [self_mem_nhdsWithin, hpos] with x (hxlt : x < ℓ) hgt
  rw [symmTruncatedNormalDensity_apply, ite_eq_left (abs_lt.mpr ⟨hgt, hxlt⟩)]

/-- For `0 < ℓ`, the variance ratio $H(\ell)$ of the symmetrically truncated standard Gaussian
distribution is
$$H(\ell) = \frac{1}{\ell^2} - \frac{2 f(\ell)}{\ell}.$$ -/
theorem varianceRatioH_gaussianReal_zero_one {ℓ : ℝ} (hℓ : 0 < ℓ) :
    varianceRatioH (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) ℓ =
      1 / ℓ ^ 2 - 2 * symmTruncatedNormalBoundaryDensity ℓ / ℓ := by
  have herf : 0 < TauCeti.Real.erf (ℓ / √2) :=
    TauCeti.Real.erf_pos (div_pos hℓ (Real.sqrt_pos.mpr two_pos))
  have hsqrt_pi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsqrt_2 : 0 < √2 := Real.sqrt_pos.mpr two_pos
  rw [varianceRatioH_apply, skewingConstC_gaussianReal_zero_one hℓ.ne',
    symmTruncatedNormalBoundaryDensity_apply,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  have h_denom : 1 - 2 * (1 - (1 + TauCeti.Real.erf (ℓ / √2)) / 2) =
      TauCeti.Real.erf (ℓ / √2) := by ring
  have h_num : 2 * ((1 + TauCeti.Real.erf (ℓ / √2)) / 2) - 1 =
      TauCeti.Real.erf (ℓ / √2) := by ring
  rw [h_denom, h_num, Real.sqrt_div zero_le_two, Real.sqrt_mul zero_le_two, mul_inv, mul_inv]
  have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  field_simp [hℓ.ne', herf.ne', hsqrt_pi.ne', hsqrt_2.ne']
  linear_combination -ℓ * Real.exp (-(ℓ ^ 2 / 2)) * hsq2

/-- For `0 < ℓ`, the variance of the symmetrically truncated standard Gaussian distribution on
$(-\ell, \ell]$ is
$$\mathrm{Var}(X) = 1 - 2\ell f(\ell).$$ -/
theorem variance_truncatedMeasure_gaussianReal_zero_one {ℓ : ℝ} (hℓ : 0 < ℓ) :
    Var[id; truncatedMeasure
      (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) (-ℓ) ℓ] =
        1 - 2 * ℓ * symmTruncatedNormalBoundaryDensity ℓ := by
  have herf : 0 < TauCeti.Real.erf (ℓ / √2) :=
    TauCeti.Real.erf_pos (div_pos hℓ (Real.sqrt_pos.mpr two_pos))
  have hG : (1 / 2 : ℝ) < ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) ℓ := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one]
    linarith
  rw [variance_truncatedMeasure_symm_eq
      (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) hℓ hG,
    varianceRatioH_gaussianReal_zero_one hℓ]
  field_simp [hℓ.ne']

/-- For the symmetrically truncated standard Gaussian distribution, $\ell H(\ell) \to 0$ as
$\ell \to \infty$. -/
theorem tendsto_mul_varianceRatioH_gaussianReal_zero_one_atTop :
    Tendsto
      (fun ℓ : ℝ ↦ ℓ * varianceRatioH
        (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) ℓ)
      atTop (𝓝 0) := by
  have h_ev : (fun ℓ : ℝ ↦ ℓ * varianceRatioH
      (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) ℓ) =ᶠ[atTop]
        fun ℓ : ℝ ↦ 1 / ℓ - 2 * symmTruncatedNormalBoundaryDensity ℓ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ℓ hℓ
    rw [varianceRatioH_gaussianReal_zero_one hℓ]
    field_simp [hℓ.ne']
  rw [tendsto_congr' h_ev]
  have h1 : Tendsto (fun ℓ : ℝ ↦ 1 / ℓ) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have h_erf : Tendsto (fun ℓ : ℝ ↦ TauCeti.Real.erf (ℓ / √2)) atTop (𝓝 1) :=
    TauCeti.Real.tendsto_erf_atTop.comp
      (tendsto_id.atTop_div_const (Real.sqrt_pos.mpr two_pos))
  have h_denom : Tendsto
      (fun ℓ : ℝ ↦ √(2 * Real.pi) *
        (1 - 2 * ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) (-ℓ)))
      atTop (𝓝 (√(2 * Real.pi) * 1)) := by
    refine tendsto_const_nhds.mul ?_
    refine h_erf.congr fun ℓ ↦ ?_
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      TauCeti.Probability.cdf_gaussianReal_zero_one]
    ring
  have h_exp : Tendsto (fun ℓ : ℝ ↦ Real.exp (-ℓ ^ 2 / 2)) atTop (𝓝 0) := by
    have h_neg : Tendsto (fun ℓ : ℝ ↦ -ℓ ^ 2 / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).atBot_div_const
        two_pos
    exact Real.tendsto_exp_atBot.comp h_neg
  have h_dens : Tendsto symmTruncatedNormalBoundaryDensity atTop (𝓝 0) := by
    unfold symmTruncatedNormalBoundaryDensity
    have h_prod := (h_denom.inv₀ (by positivity)).mul h_exp
    simpa using h_prod
  simpa using h1.sub (h_dens.const_mul 2)

/-- Counterexample for Example 2.2: at $\ell = 1$ (which satisfies $0 < \ell \le 1$), the printed
formula $\frac{1}{\ell^2} - \frac{2}{\ell^3 f(\ell)}$ is strictly negative. -/
theorem printed_example2_2_rhs_neg :
    1 / (1 : ℝ) ^ 2 - 2 / ((1 : ℝ) ^ 3 * symmTruncatedNormalBoundaryDensity 1) < 0 := by
  have hvar_nonneg : 0 ≤ Var[id; truncatedMeasure
      (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) (-1) 1] :=
    ProbabilityTheory.variance_nonneg _ _
  rw [variance_truncatedMeasure_gaussianReal_zero_one one_pos] at hvar_nonneg
  have hf_pos : 0 < symmTruncatedNormalBoundaryDensity 1 := by
    rw [symmTruncatedNormalBoundaryDensity_apply,
      TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      TauCeti.Probability.cdf_gaussianReal_zero_one]
    have herf : 0 < TauCeti.Real.erf (1 / √2) :=
      TauCeti.Real.erf_pos (div_pos one_pos (Real.sqrt_pos.mpr two_pos))
    have hdenom : 0 < √(2 * Real.pi) * (1 - 2 * (1 - (1 + TauCeti.Real.erf (1 / √2)) / 2)) :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (by linarith)
    exact mul_pos (inv_pos.mpr hdenom) (Real.exp_pos _)
  have hdiv : 4 ≤ 2 / ((1 : ℝ) ^ 3 * symmTruncatedNormalBoundaryDensity 1) := by
    rw [one_pow, one_mul, le_div_iff₀ hf_pos]
    linarith
  norm_num at hdiv ⊢
  linarith

/-- Counterexample for Example 2.2: at $\ell = 1$, $H(1)$ does not equal the printed right-hand
side $\frac{1}{1^2} - \frac{2}{1^3 f(1)}$. -/
theorem varianceRatioH_gaussianReal_zero_one_ne_printed :
    varianceRatioH (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) 1 ≠
      1 / (1 : ℝ) ^ 2 - 2 / ((1 : ℝ) ^ 3 * symmTruncatedNormalBoundaryDensity 1) := by
  have hvar_nonneg : 0 ≤ Var[id; truncatedMeasure
      (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) (-1) 1] :=
    ProbabilityTheory.variance_nonneg _ _
  have herf : 0 < TauCeti.Real.erf (1 / √2) :=
    TauCeti.Real.erf_pos (div_pos one_pos (Real.sqrt_pos.mpr two_pos))
  have hG : (1 / 2 : ℝ) < ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) 1 := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one]
    linarith
  rw [variance_truncatedMeasure_symm_eq
      (ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)) one_pos hG,
    one_pow, one_mul] at hvar_nonneg
  have hneg := printed_example2_2_rhs_neg
  linarith

/-! ### Section 3: Truncation grid, power-law relation, and log-log scaling -/

/-- The $m$-th truncation cutoff $\ell_m = m \ell^* / N$ on a uniform grid of $N$ points up to the
maximum absolute return $\ell^*$. -/
noncomputable def truncationGridPoint (N m : ℕ) (ℓ_star : ℝ) : ℝ :=
  (m : ℝ) * ℓ_star / (N : ℝ)

/-- Definitional unfolding of `truncationGridPoint`. -/
theorem truncationGridPoint_def (N m : ℕ) (ℓ_star : ℝ) :
    truncationGridPoint N m ℓ_star = (m : ℝ) * ℓ_star / (N : ℝ) :=
  rfl

/-- Evaluation formula for `truncationGridPoint`. -/
@[simp, grind =]
theorem truncationGridPoint_apply (N m : ℕ) (ℓ_star : ℝ) :
    truncationGridPoint N m ℓ_star = (m : ℝ) * ℓ_star / (N : ℝ) :=
  rfl

/-- Each interior truncation grid point `0 < m` with `0 < N` and `0 < ℓ_star` is strictly
positive. -/
theorem truncationGridPoint_pos {N m : ℕ} {ℓ_star : ℝ}
    (hN : 0 < N) (hm : 0 < m) (hℓ : 0 < ℓ_star) :
    0 < truncationGridPoint N m ℓ_star := by
  rw [truncationGridPoint_apply]
  positivity

/-- At the top grid index $m = N > 0$, the truncation cutoff equals $\ell^*$. -/
theorem truncationGridPoint_self {N : ℕ} (hN : 0 < N) (ℓ_star : ℝ) :
    truncationGridPoint N N ℓ_star = ℓ_star := by
  rw [truncationGridPoint_apply, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hN.ne')]

/-- Power-law equivalence for the standard-deviation-to-cutoff ratio: for $\sigma, \ell, \beta,
\zeta > 0$,
$$\frac{\sigma^\beta}{\ell} = \zeta \iff
\frac{\sigma}{\ell} = \zeta^{1/\beta} \ell^{-1 + 1/\beta}.$$ -/
theorem powerLaw_ratio_eq_iff {σ ℓ β ζ : ℝ}
    (hσ : 0 < σ) (hℓ : 0 < ℓ) (hβ : 0 < β) (hζ : 0 < ζ) :
    σ ^ β / ℓ = ζ ↔ σ / ℓ = ζ ^ (1 / β) * ℓ ^ (-1 + 1 / β) := by
  have hℓ_pow : ℓ ^ (-1 + 1 / β) = ℓ ^ (1 / β) / ℓ := by
    rw [Real.rpow_add hℓ, Real.rpow_neg_one, inv_mul_eq_div]
  rw [hℓ_pow, mul_div_assoc', div_left_inj₀ hℓ.ne', div_eq_iff hℓ.ne',
    ← Real.mul_rpow hζ.le hℓ.le]
  constructor
  · intro h
    have h1 := congrArg (fun u : ℝ ↦ u ^ (1 / β)) h
    rwa [← Real.rpow_mul hσ.le, mul_one_div_cancel hβ.ne', Real.rpow_one] at h1
  · intro h
    rw [h, ← Real.rpow_mul (mul_nonneg hζ.le hℓ.le), one_div_mul_cancel hβ.ne', Real.rpow_one]

/-- Log-log linear representation of the power-law standard-deviation-to-cutoff ratio plotted in
Figure 2: if $\sigma^\beta / \ell = \zeta$ with $\sigma, \ell, \beta, \zeta > 0$, then
$$\ln\left(\frac{\sigma}{\ell}\right) = \frac{1}{\beta}\ln\zeta +
\left(-1 + \frac{1}{\beta}\right)\ln\ell.$$ -/
theorem log_ratio_of_powerLaw {σ ℓ β ζ : ℝ}
    (hσ : 0 < σ) (hℓ : 0 < ℓ) (hβ : 0 < β) (hζ : 0 < ζ) (h : σ ^ β / ℓ = ζ) :
    Real.log (σ / ℓ) = (1 / β) * Real.log ζ + (-1 + 1 / β) * Real.log ℓ := by
  rw [(powerLaw_ratio_eq_iff hσ hℓ hβ hζ).mp h,
    Real.log_mul (Real.rpow_pos_of_pos hζ _).ne' (Real.rpow_pos_of_pos hℓ _).ne',
    Real.log_rpow hζ, Real.log_rpow hℓ]

end Papers.arxiv_2303_06839
