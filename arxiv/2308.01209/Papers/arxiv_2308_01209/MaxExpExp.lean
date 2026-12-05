module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anass Nassabein, Therrar Kadri, Seifideen
   Kadry, Khaled Smaili, "The Exponentiated Hypoexponential Disribution", arXiv:2308.01209 (v1),
   https://arxiv.org/abs/2308.01209. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_01209/README.md.
-/

public import PaperLib.Probability.Distributions.Exponentiated
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Binomial
public import TauCeti.Probability.Distributions.Hypoexponential.Cdf
public import TauCeti.Probability.Distributions.Hypoexponential.PDF

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Relations

/-!
# Maximum Exponentiated Exponential Distribution and Preliminaries

This module formalizes Sections 2 and 3 of Anass Nassabein, Therrar Kadri, Seifideen Kadry, and
Khaled Smaili, *"The Exponentiated Hypoexponential Disribution"* (`arXiv:2308.01209v1`):

1. **Preliminaries (Section 2)**:
   - Exponentiated exponential (`EE`) cumulative distribution and probability density formulas
     (`cdf_expExpMeasure_of_pos`, `expExpPDFReal_eq_of_pos`).
   - Hypoexponential partial-fraction coefficients `hypoexpCoeff` for pairwise distinct nonzero
     rates, their unit sum `hypoexpCoeff_sum_eq_one`, explicit two-stage evaluation
     `hypoexpCoeff_fin2`, and the distinct-rate hypoexponential PDF and CDF decompositions
     (`hypoexponentialPDFReal_eq_sum_hypoexpCoeff`,
     `cdf_hypoexponentialMeasure_eq_sum_hypoexpCoeff`).
   - General Lehmann-alternative exponentiated distribution identities for CDF, PDF, survival
     function, and hazard rate (`cdf_exponentiatedMeasure_eq`, `exponentiatedPDFReal_cdf_of_pos`,
     `exponentiatedPDFReal_eq_mul_of_nonpos_imp_zero`, `survivalFun_exponentiatedMeasure_eq`,
     `exponentiatedHazard_cdf_eq`).
2. **Maximum Exponentiated Exponential Distribution `MEE(λ, α)` (Section 3)**:
   - Construction of `meeMeasure rate shape` as the law of the coordinatewise maximum of
     independent `expExpMeasure (rate j) (shape j)` random variables, with closed-form product CDF
     (`cdf_meeMeasure_eq_prod`, `cdf_meeMeasure_of_nonneg`, `cdf_meeMeasure_of_nonpos`),
     strict positivity and `< 1` bounds, real and extended densities `meePDFReal` and `meePDF`,
     half-line CDF differentiability `hasDerivAt_cdf_meeMeasure`, Lebesgue density representation
     `meeMeasure_eq_withDensity`, integrability, and unit-mass normalization.
   - Binomial power-series expansion `cdf_meeMeasure_eq_prod_tsum` for real shape exponents,
     together with explicit counterexamples (`paperMeeSeriesTerm_half_eq_zero`,
     `tsum_paperMeeSeriesTerm_half_ne_cdf`, `not_summable_paperMeeSeriesTerm_third`,
     `complex_neg_one_cpow_half_im`, `not_summable_complexPaperMeeSeriesTerm_half`) demonstrating
     the divergence and non-reality of the paper's literal series term.
   - Positive-integer shape specializations `cdf_meeMeasure_nat_eq_prod_sum` and
     `meePDFReal_nat_of_pos`, reliability formulas (`survivalFun_meeMeasure_of_nonneg`,
     `survivalFun_meeMeasure_eq_one_sub_prod_tsum`, `survivalFun_meeMeasure_nat_of_nonneg`), and
     hazard rate `meeHazard` (`meeHazard_of_pos`, `meeHazard_nat_of_pos`).
   - Zero-coordinate multi-index extension `meeNatMeasure` allowing `0` shape coordinates (via
     point masses at `0`), together with its CDF, survival, derivative, and `HasPDF` API.

## Main declarations

* `Papers.arxiv_2308_01209.cdf_expExpMeasure_of_pos`,
  `Papers.arxiv_2308_01209.expExpPDFReal_eq_of_pos`.
* `Papers.arxiv_2308_01209.hypoexpCoeff`, `Papers.arxiv_2308_01209.hypoexpCoeff_sum_eq_one`,
  `Papers.arxiv_2308_01209.hypoexpCoeff_fin2`,
  `Papers.arxiv_2308_01209.hypoexponentialPDFReal_eq_sum_hypoexpCoeff`,
  `Papers.arxiv_2308_01209.cdf_hypoexponentialMeasure_eq_sum_hypoexpCoeff`.
* `Papers.arxiv_2308_01209.cdf_exponentiatedMeasure_eq`,
  `Papers.arxiv_2308_01209.exponentiatedPDFReal_cdf_of_pos`,
  `Papers.arxiv_2308_01209.exponentiatedPDFReal_eq_mul_of_nonpos_imp_zero`,
  `Papers.arxiv_2308_01209.survivalFun_exponentiatedMeasure_eq`,
  `Papers.arxiv_2308_01209.exponentiatedHazard_cdf_eq`.
* `Papers.arxiv_2308_01209.meeMeasure`,
  `Papers.arxiv_2308_01209.isProbabilityMeasure_meeMeasure`,
  `Papers.arxiv_2308_01209.hasLaw_sup'_meeMeasure`,
  `Papers.arxiv_2308_01209.cdf_meeMeasure_eq_prod`,
  `Papers.arxiv_2308_01209.cdf_meeMeasure_of_nonneg`,
  `Papers.arxiv_2308_01209.cdf_meeMeasure_of_nonpos`,
  `Papers.arxiv_2308_01209.cdf_meeMeasure_pos_iff`,
  `Papers.arxiv_2308_01209.cdf_meeMeasure_lt_one`.
* `Papers.arxiv_2308_01209.meePDFReal`, `Papers.arxiv_2308_01209.meePDF`,
  `Papers.arxiv_2308_01209.meePDFReal_nonneg`, `Papers.arxiv_2308_01209.measurable_meePDFReal`,
  `Papers.arxiv_2308_01209.measurable_meePDF`,
  `Papers.arxiv_2308_01209.hasDerivAt_cdf_meeMeasure`,
  `Papers.arxiv_2308_01209.meeMeasure_eq_withDensity`,
  `Papers.arxiv_2308_01209.integrable_meePDFReal`,
  `Papers.arxiv_2308_01209.integral_meePDFReal_eq_one`,
  `Papers.arxiv_2308_01209.hasPDF_of_hasLaw_meeMeasure`,
  `Papers.arxiv_2308_01209.pdf_eq_meePDF_of_hasLaw_meeMeasure`.
* `Papers.arxiv_2308_01209.cdf_meeMeasure_eq_prod_tsum`,
  `Papers.arxiv_2308_01209.paperMeeSeriesTerm`,
  `Papers.arxiv_2308_01209.paperMeeSeriesTerm_half_eq_zero_of_rate`,
  `Papers.arxiv_2308_01209.paperMeeSeriesTerm_half_eq_zero`,
  `Papers.arxiv_2308_01209.tsum_paperMeeSeriesTerm_half_ne_cdf`,
  `Papers.arxiv_2308_01209.tsum_paperMeeSeriesTerm_half_ne_cdf_fin2`,
  `Papers.arxiv_2308_01209.not_summable_paperMeeSeriesTerm_third`,
  `Papers.arxiv_2308_01209.complexPaperMeeSeriesTerm`,
  `Papers.arxiv_2308_01209.complex_neg_one_cpow_half_im`,
  `Papers.arxiv_2308_01209.not_summable_complexPaperMeeSeriesTerm_half`.
* `Papers.arxiv_2308_01209.cdf_meeMeasure_nat_eq_prod_sum`,
  `Papers.arxiv_2308_01209.meePDFReal_nat_of_pos`,
  `Papers.arxiv_2308_01209.survivalFun_meeMeasure_of_nonneg`,
  `Papers.arxiv_2308_01209.survivalFun_meeMeasure_eq_one_sub_prod_tsum`,
  `Papers.arxiv_2308_01209.survivalFun_meeMeasure_nat_of_nonneg`,
  `Papers.arxiv_2308_01209.meeHazard`, `Papers.arxiv_2308_01209.meeHazard_of_pos`,
  `Papers.arxiv_2308_01209.meeHazard_eq_div_one_sub_prod_tsum`,
  `Papers.arxiv_2308_01209.meeHazard_nat_of_pos`.
* `Papers.arxiv_2308_01209.meeNatMeasure`,
  `Papers.arxiv_2308_01209.isProbabilityMeasure_meeNatMeasure`,
  `Papers.arxiv_2308_01209.meeNatMeasure_eq_meeMeasure`,
  `Papers.arxiv_2308_01209.cdf_meeNatMeasure_eq_prod`,
  `Papers.arxiv_2308_01209.cdf_meeNatMeasure_of_nonneg`,
  `Papers.arxiv_2308_01209.cdf_meeNatMeasure_of_nonpos`,
  `Papers.arxiv_2308_01209.cdf_meeNatMeasure_nat_eq_prod_sum`,
  `Papers.arxiv_2308_01209.survivalFun_meeNatMeasure_of_nonneg`,
  `Papers.arxiv_2308_01209.survivalFun_meeNatMeasure_of_nonpos`,
  `Papers.arxiv_2308_01209.hasDerivAt_cdf_meeNatMeasure`,
  `Papers.arxiv_2308_01209.meeNatMeasure_eq_withDensity`,
  `Papers.arxiv_2308_01209.hasPDF_of_hasLaw_meeNatMeasure`,
  `Papers.arxiv_2308_01209.pdf_eq_meePDF_of_hasLaw_meeNatMeasure`.

## Source correspondence

`EHYPO.tex` (`arXiv:2308.01209v1`):
* Section 2:
  - Eq. (1): `cdf_expExpMeasure_of_pos` (and
    `ProbabilityTheory.cdf_expExpMeasure_of_nonneg`).
  - Eq. (2): `expExpPDFReal_eq_of_pos` (and
    `ProbabilityTheory.expExpPDFReal_of_pos`).
* Subsection 2.1 (The Hypoexponential Distribution):
  - Eq. (3) and unnumbered PDF equation: `hypoexpCoeff`, `hypoexpCoeff_def`,
    `hypoexpCoeff_apply`, `hypoexpCoeff_sum_eq_one`, `hypoexpCoeff_fin2`,
    `hypoexponentialPDFReal_eq_sum_hypoexpCoeff`.
  - Eq. (4): `cdf_hypoexponentialMeasure_eq_sum_hypoexpCoeff`.
* Subsection 2.2 (Exponentiated Distributions):
  - Eq. (5): `cdf_exponentiatedMeasure_eq` (and
    `ProbabilityTheory.cdf_exponentiatedMeasure`).
  - Eq. (6): `exponentiatedPDFReal_cdf_of_pos`,
    `exponentiatedPDFReal_eq_mul_of_nonpos_imp_zero` (and `ProbabilityTheory.exponentiatedPDFReal`).
  - Unnumbered survival and hazard equations: `survivalFun_exponentiatedMeasure_eq`,
    `exponentiatedHazard_cdf_eq`.
* Section 3 (Maximum Exponentiated Exponential Distribution):
  - Theorem 1: `meeMeasure`, `hasLaw_sup'_meeMeasure`,
    `cdf_meeMeasure_eq_prod`, `cdf_meeMeasure_of_nonneg`, `meePDFReal`, `hasDerivAt_cdf_meeMeasure`,
    `meeMeasure_eq_withDensity`, `cdf_meeMeasure_eq_prod_tsum`.
  - Corollary 2, Eq. (9), and Eq. (10): `cdf_meeMeasure_nat_eq_prod_sum`, `meePDFReal_nat_of_pos`.
  - Unnumbered real-exponent reliability and hazard formulas, Eq. (11), and
    Eq. (12): `survivalFun_meeMeasure_of_nonneg`,
    `survivalFun_meeMeasure_eq_one_sub_prod_tsum`, `survivalFun_meeMeasure_nat_of_nonneg`,
    `meeHazard`, `meeHazard_of_pos`, `meeHazard_eq_div_one_sub_prod_tsum`, `meeHazard_nat_of_pos`.

## Formalization Notes

In `EHYPO.tex` (`arXiv:2308.01209v1`):
1. **Section 2.2 (unnumbered survival equation)**: prints `R_{\alpha}(z) - 1 - G_{\alpha}(z)`
   with a minus sign in place of the equality `R_{\alpha}(z) = 1 - G_{\alpha}(z)`.
2. **Section 3, Theorem 1**: writes the CDF series as
   `\sum_{i=0}^\infty \binom{\alpha_j}{i} (-1)^{\alpha_j - i} e^{-\lambda_j (\alpha_j - i) t}`
   instead of `\sum_{i=0}^\infty \binom{\alpha_j}{i} (-1)^i e^{-i \lambda_j t}`. For non-integer
   `\alpha_j > 0` and `\lambda_j, t > 0`, `(-1)^{\alpha_j - i}` is non-real in `ℂ`
   (`complex_neg_one_cpow_half_im`) and the series diverges
   (`not_summable_complexPaperMeeSeriesTerm_half`, `not_summable_paperMeeSeriesTerm_third`; under
   `Real.rpow` at `\alpha_j = 1/2` every term vanishes identically so the sum is `0`,
   disagreeing with the CDF `tsum_paperMeeSeriesTerm_half_ne_cdf` and
   `tsum_paperMeeSeriesTerm_half_ne_cdf_fin2`). The valid expansion for `|e^{-\lambda_j t}| < 1`
   is proved in `cdf_meeMeasure_eq_prod_tsum`. The unnumbered corollary immediately after
   Theorem 1 duplicates Theorem 1 with `g_i \in \mathbb{N}^*` in the text and `\alpha_j` in the
   displays (superseded by Corollary 2), and the unnumbered real-exponent
   reliability and hazard displays repeat the divergent series (with upper summation limit
   `\alpha_j` in the reliability display).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2308_01209

/-! ### 1. Section 2 Preliminaries -/

section Preliminaries

/-- Cumulative distribution function of the exponentiated exponential distribution
`expExpMeasure rate shape` on `(0, ∞)`. -/
theorem cdf_expExpMeasure_of_pos {rate shape x : ℝ} (hrate : 0 < rate) (hshape : 0 < shape)
    (hx : 0 < x) :
    cdf (expExpMeasure rate shape) x = (1 - Real.exp (-rate * x)) ^ shape :=
  ProbabilityTheory.cdf_expExpMeasure_of_nonneg hrate hshape hx.le

/-- Probability density function of the exponentiated exponential distribution
`expExpMeasure rate shape` on `(0, ∞)`. -/
theorem expExpPDFReal_eq_of_pos {rate shape x : ℝ} (hrate : 0 < rate) (hshape : 0 < shape)
    (hx : 0 < x) :
    expExpPDFReal rate shape x =
      shape * rate * (1 - Real.exp (-rate * x)) ^ (shape - 1) * Real.exp (-rate * x) :=
  ProbabilityTheory.expExpPDFReal_of_pos hrate hshape hx

/-- Partial-fraction coefficient `A_i = ∏_{j ≠ i} α_j / (α_j - α_i)` of the hypoexponential
distribution with pairwise distinct rates `α`. -/
def hypoexpCoeff {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℝ) (i : ι) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, α j / (α j - α i)

/-- Definitional expansion of `Papers.arxiv_2308_01209.hypoexpCoeff`. -/
theorem hypoexpCoeff_def {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℝ) (i : ι) :
    hypoexpCoeff α i = ∏ j ∈ Finset.univ.erase i, α j / (α j - α i) :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2308_01209.hypoexpCoeff`. -/
@[simp, grind =]
theorem hypoexpCoeff_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (α : ι → ℝ) (i : ι) :
    hypoexpCoeff α i = ∏ j ∈ Finset.univ.erase i, α j / (α j - α i) :=
  (rfl)

/-- For pairwise distinct nonzero rates over a nonempty finite index type, the hypoexponential
partial-fraction coefficients sum to `1`. -/
theorem hypoexpCoeff_sum_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α : ι → ℝ} (hα : ∀ i, α i ≠ 0) (hinj : Function.Injective α) :
    ∑ i, hypoexpCoeff α i = 1 := by
  have hsum := TauCeti.Probability.sum_hypoexponentialCoeff_div_pow hα
  rw [Finset.sum_image (fun i _ j _ h ↦ hinj h)] at hsum
  rw [← hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := TauCeti.Probability.sum_hypoexponentialCoeff_div_pow_mul_of_injective hinj (hα i)
    (fun _ ↦ (1 : ℝ))
  simpa only [mul_one, hypoexpCoeff_apply] using h1.symm

/-- Explicit evaluation of `hypoexpCoeff` for two-stage hypoexponential rates indexed by `Fin 2`.
-/
theorem hypoexpCoeff_fin2 (α : Fin 2 → ℝ) :
    hypoexpCoeff α 0 = α 1 / (α 1 - α 0) ∧ hypoexpCoeff α 1 = α 0 / (α 0 - α 1) := by
  constructor
  · have herase : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
    rw [hypoexpCoeff_apply, herase, Finset.prod_singleton]
  · have herase : (Finset.univ.erase (1 : Fin 2) : Finset (Fin 2)) = {0} := by decide
    rw [hypoexpCoeff_apply, herase, Finset.prod_singleton]

/-- Distinct-rate hypoexponential probability density as a linear combination of exponential
densities with weights `hypoexpCoeff α i` on `(0, ∞)`. -/
theorem hypoexponentialPDFReal_eq_sum_hypoexpCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α) {t : ℝ} (ht : 0 < t) :
    hypoexponentialPDFReal α t = ∑ i, hypoexpCoeff α i * exponentialPDFReal (α i) t := by
  rw [TauCeti.Probability.hypoexponentialPDFReal_of_injective hα hinj ht]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hypoexpCoeff_apply, exponentialPDFReal, gammaPDFReal, ite_eq_left ht.le]
  simp only [Real.rpow_one, Real.Gamma_one, div_one, sub_self, Real.rpow_zero, mul_one]
  ring

/-- Distinct-rate hypoexponential cumulative distribution function as a linear combination of
exponential CDFs with weights `hypoexpCoeff α i` across all of `ℝ`. -/
theorem cdf_hypoexponentialMeasure_eq_sum_hypoexpCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α) (t : ℝ) :
    cdf (hypoexponentialMeasure α) t = ∑ i, hypoexpCoeff α i * cdf (expMeasure (α i)) t := by
  by_cases ht : 0 ≤ t
  · rw [TauCeti.Probability.cdf_hypoexponentialMeasure_of_injective hα hinj ht]
    have hsum1 : ∑ i, hypoexpCoeff α i = 1 :=
      hypoexpCoeff_sum_eq_one (fun i ↦ (hα i).ne') hinj
    have hterms : ∀ i ∈ (Finset.univ : Finset ι),
        hypoexpCoeff α i * cdf (expMeasure (α i)) t =
          hypoexpCoeff α i - Real.exp (-(α i * t)) * hypoexpCoeff α i := by
      intro i _
      rw [cdf_expMeasure_eq (hα i) t, ite_eq_left ht]
      ring
    rw [Finset.sum_congr rfl hterms, Finset.sum_sub_distrib, hsum1]
    simp only [hypoexpCoeff_apply]
  · have ht_le : t ≤ 0 := (not_le.mp ht).le
    rw [TauCeti.Probability.cdf_hypoexponentialMeasure_of_nonpos hα ht_le]
    symm
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [cdf_expMeasure_eq (hα i) t, ite_eq_right ht, mul_zero]

/-- Cumulative distribution function `G_α(z) = (F(z)) ^ α` of an exponentiated probability
measure for `α > 0`. -/
theorem cdf_exponentiatedMeasure_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 0 < α) (z : ℝ) :
    cdf (exponentiatedMeasure μ α) z = (cdf μ z) ^ α :=
  ProbabilityTheory.cdf_exponentiatedMeasure μ hα z

/-- Pointwise evaluation of `exponentiatedPDFReal (cdf μ) f α z` where `0 < α` and `0 < cdf μ z`.
-/
theorem exponentiatedPDFReal_cdf_of_pos (μ : Measure ℝ) (f : ℝ → ℝ) {α z : ℝ} (hα : 0 < α)
    (hF : 0 < cdf μ z) :
    exponentiatedPDFReal (cdf μ) f α z = α * (cdf μ z) ^ (α - 1) * f z :=
  ProbabilityTheory.exponentiatedPDFReal_of_pos hα hF

/-- Whenever `f z` vanishes on `{z | F z ≤ 0}` and `0 < α`, `exponentiatedPDFReal F f α z`
equals `α * (F z) ^ (α - 1) * f z` everywhere on `ℝ`. -/
theorem exponentiatedPDFReal_eq_mul_of_nonpos_imp_zero {F f : ℝ → ℝ} {α z : ℝ} (hα : 0 < α)
    (hf0 : F z ≤ 0 → f z = 0) :
    exponentiatedPDFReal F f α z = α * (F z) ^ (α - 1) * f z := by
  by_cases hF : 0 < F z
  · exact ProbabilityTheory.exponentiatedPDFReal_of_pos hα hF
  · have hFle : F z ≤ 0 := not_lt.mp hF
    rw [ProbabilityTheory.exponentiatedPDFReal_of_cdf_nonpos f α hFle, hf0 hFle, mul_zero]

/-- Survival function `R_α(z) = 1 - G_α(z)` of an exponentiated probability measure. -/
theorem survivalFun_exponentiatedMeasure_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] {α : ℝ}
    (hα : 0 < α) (z : ℝ) :
    survivalFun (exponentiatedMeasure μ α) z = 1 - cdf (exponentiatedMeasure μ α) z := by
  rw [ProbabilityTheory.survivalFun_exponentiatedMeasure μ hα z,
    ProbabilityTheory.cdf_exponentiatedMeasure μ hα z]

/-- Hazard rate `h_α(z) = g_α(z) / R_α(z)` of an exponentiated distribution expressed via
`survivalFun (exponentiatedMeasure μ α) z`. -/
theorem exponentiatedHazard_cdf_eq (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : ℝ → ℝ) {α : ℝ}
    (hα : 0 < α) (z : ℝ) :
    exponentiatedHazard (cdf μ) f α z =
      exponentiatedPDFReal (cdf μ) f α z / survivalFun (exponentiatedMeasure μ α) z := by
  rw [ProbabilityTheory.exponentiatedHazard_apply,
    ProbabilityTheory.survivalFun_exponentiatedMeasure μ hα z]

end Preliminaries

/-! ### 2. Maximum Exponentiated Exponential Distribution `MEE(λ, α)` -/

section MEE

private lemma measurable_univ_sup' {ι : Type*} [Fintype ι] [Nonempty ι] :
    Measurable (fun x : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty x) := by
  simp_rw [Finset.sup'_univ_eq_ciSup]
  exact Measurable.iSup fun j ↦ measurable_pi_apply j

private lemma cdf_map_sup'_pi {ι : Type*} [Fintype ι] [Nonempty ι] (μ : ι → Measure ℝ)
    [∀ j, IsProbabilityMeasure (μ j)] (t : ℝ) :
    cdf ((Measure.pi μ).map (fun x ↦ Finset.univ.sup' Finset.univ_nonempty x)) t =
      ∏ j, cdf (μ j) t := by
  have hX : ∀ j, HasLaw (fun x : ι → ℝ ↦ x j) (μ j) (Measure.pi μ) := fun j ↦
    { aemeasurable := (measurable_pi_apply j).aemeasurable
      map_eq := (measurePreserving_eval μ j).map_eq }
  have hindep : iIndepFun (fun j (x : ι → ℝ) ↦ x j) (Measure.pi μ) :=
    (iIndepFun_iff_hasLaw_pi_pi hX).mpr
      { aemeasurable := aemeasurable_id, map_eq := Measure.map_id }
  exact TauCeti.Probability.cdf_max_indep hindep hX t

private lemma hasDerivAt_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {x : ℝ} (hf : ∀ j ∈ s, HasDerivAt (f j) (f' j) x) :
    HasDerivAt (fun t ↦ ∏ j ∈ s, f j t) (∑ j ∈ s, f' j * ∏ k ∈ s.erase j, f k x) x := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | insert a s ha ih =>
    have hprod := (ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).mul
      (hf a (Finset.mem_insert_self a s))
    have hfun : (fun t ↦ ∏ j ∈ insert a s, f j t) =
        fun t ↦ (∏ j ∈ s, f j t) * f a t := by
      funext t
      rw [Finset.prod_insert ha, mul_comm]
    rw [hfun]
    refine hprod.congr_deriv ?_
    conv_rhs => rw [Finset.sum_insert ha, Finset.erase_insert ha, add_comm]
    rw [Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ a := fun h ↦ ha (h ▸ hj)
      have ha_notMem : a ∉ s.erase j := fun h ↦ ha (Finset.mem_of_mem_erase h)
      rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert ha_notMem]
      ring
    · exact mul_comm _ _

private lemma hasDerivAt_finset_prod_of_ne_zero {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {x : ℝ} (hf : ∀ j ∈ s, HasDerivAt (f j) (f' j) x)
    (hne : ∀ j ∈ s, f j x ≠ 0) :
    HasDerivAt (fun t ↦ ∏ j ∈ s, f j t)
      ((∏ j ∈ s, f j x) * ∑ j ∈ s, f' j / f j x) x := by
  classical
  refine (hasDerivAt_finset_prod s hf).congr_deriv ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have herase := Finset.mul_prod_erase s (fun k ↦ f k x) hj
  rw [← herase, mul_comm (f j x), mul_assoc, mul_div_cancel₀ _ (hne j hj), mul_comm]

private lemma continuous_finset_prod' {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ j ∈ s, Continuous (f j)) :
    Continuous (fun t : ℝ ↦ ∏ j ∈ s, f j t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert a s ha ih =>
    have hfun : (fun t : ℝ ↦ ∏ j ∈ insert a s, f j t) = fun t ↦ f a t * ∏ j ∈ s, f j t := by
      funext t
      exact Finset.prod_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Maximum Exponentiated Exponential distribution `MEE(rate, shape)` on `ℝ`: the pushforward of
the product of `expExpMeasure (rate j) (shape j)` under the coordinatewise maximum when all
`rate j > 0` and `shape j > 0`, and the zero measure otherwise. -/
def meeMeasure {ι : Type*} [Fintype ι] [Nonempty ι] (rate shape : ι → ℝ) : Measure ℝ :=
  @dite _ (∀ j, 0 < rate j ∧ 0 < shape j) (Classical.propDecidable _)
    (fun _ ↦ (Measure.pi fun j ↦ expExpMeasure (rate j) (shape j)).map
      (fun x ↦ Finset.univ.sup' Finset.univ_nonempty x))
    (fun _ ↦ 0)

/-- Definitional expansion of `Papers.arxiv_2308_01209.meeMeasure`. -/
theorem meeMeasure_def {ι : Type*} [Fintype ι] [Nonempty ι] (rate shape : ι → ℝ) :
    meeMeasure rate shape =
      @dite _ (∀ j, 0 < rate j ∧ 0 < shape j) (Classical.propDecidable _)
        (fun _ ↦ (Measure.pi fun j ↦ expExpMeasure (rate j) (shape j)).map
          (fun x ↦ Finset.univ.sup' Finset.univ_nonempty x))
        (fun _ ↦ 0) :=
  (rfl)

/-- On the valid parameter domain `∀ j, 0 < rate j ∧ 0 < shape j`, `meeMeasure rate shape` is the
maximum pushforward of the product of exponentiated exponential measures. -/
theorem meeMeasure_of_valid {ι : Type*} [Fintype ι] [Nonempty ι] {rate shape : ι → ℝ}
    (h : ∀ j, 0 < rate j ∧ 0 < shape j) :
    meeMeasure rate shape =
      (Measure.pi fun j ↦ expExpMeasure (rate j) (shape j)).map
        (fun x ↦ Finset.univ.sup' Finset.univ_nonempty x) := by
  rw [meeMeasure_def, dite_eq_left h]

/-- Outside `∀ j, 0 < rate j ∧ 0 < shape j`, `meeMeasure rate shape` is the zero measure. -/
@[simp]
theorem meeMeasure_of_invalid {ι : Type*} [Fintype ι] [Nonempty ι] {rate shape : ι → ℝ}
    (h : ¬ ∀ j, 0 < rate j ∧ 0 < shape j) :
    meeMeasure rate shape = 0 := by
  rw [meeMeasure_def, dite_eq_right h]

/-- For positive rates and shapes, `meeMeasure rate shape` is a probability measure on `ℝ`. -/
theorem isProbabilityMeasure_meeMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {rate shape : ι → ℝ} (h : ∀ j, 0 < rate j ∧ 0 < shape j) :
    IsProbabilityMeasure (meeMeasure rate shape) := by
  let _ (j : ι) : IsProbabilityMeasure (expExpMeasure (rate j) (shape j)) :=
    isProbabilityMeasure_expExpMeasure (h j).1 (h j).2
  rw [meeMeasure_of_valid h]
  exact (Measure.isProbabilityMeasure_map_iff measurable_univ_sup'.aemeasurable).mpr inferInstance

/-- `meeMeasure rate shape` is a probability measure if and only if all rates and shapes are
strictly positive. -/
@[simp]
theorem isProbabilityMeasure_meeMeasure_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (rate shape : ι → ℝ) :
    IsProbabilityMeasure (meeMeasure rate shape) ↔ ∀ j, 0 < rate j ∧ 0 < shape j := by
  refine ⟨fun hp ↦ ?_, isProbabilityMeasure_meeMeasure⟩
  by_contra h
  rw [meeMeasure_of_invalid h] at hp
  have huniv : (0 : Measure ℝ) Set.univ = 0 := by simp
  exact zero_ne_one (huniv.symm.trans hp.measure_univ)

/-- The coordinatewise maximum of a finite independent family of `expExpMeasure (rate j) (shape j)`
random variables has law `meeMeasure rate shape`. -/
theorem hasLaw_sup'_meeMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {rate shape : ι → ℝ} (h : ∀ j, 0 < rate j ∧ 0 < shape j) {X : ι → Ω → ℝ}
    (hindep : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) (expExpMeasure (rate j) (shape j)) P) :
    HasLaw (fun ω ↦ Finset.univ.sup' Finset.univ_nonempty fun j ↦ X j ω)
      (meeMeasure rate shape) P := by
  rw [meeMeasure_of_valid h]
  exact (hasLaw_map measurable_univ_sup'.aemeasurable).comp (hindep.hasLaw_pi hlaw)

/-- Cumulative distribution function of `meeMeasure rate shape` as the product of the marginal
exponentiated exponential CDFs across all of `ℝ`. -/
theorem cdf_meeMeasure_eq_prod {ι : Type*} [Fintype ι] [Nonempty ι] {rate shape : ι → ℝ}
    (h : ∀ j, 0 < rate j ∧ 0 < shape j) (t : ℝ) :
    cdf (meeMeasure rate shape) t = ∏ j, cdf (expExpMeasure (rate j) (shape j)) t := by
  let _ (j : ι) : IsProbabilityMeasure (expExpMeasure (rate j) (shape j)) :=
    isProbabilityMeasure_expExpMeasure (h j).1 (h j).2
  rw [meeMeasure_of_valid h, cdf_map_sup'_pi]

/-- On `(-∞, 0]`, the cumulative distribution function of `meeMeasure rate shape` vanishes. -/
@[simp]
theorem cdf_meeMeasure_of_nonpos {ι : Type*} [Fintype ι] [Nonempty ι] {rate shape : ι → ℝ}
    (h : ∀ j, 0 < rate j ∧ 0 < shape j) {t : ℝ} (ht : t ≤ 0) :
    cdf (meeMeasure rate shape) t = 0 := by
  let j₀ : ι := Classical.arbitrary ι
  rw [cdf_meeMeasure_eq_prod h t]
  exact Finset.prod_eq_zero (Finset.mem_univ j₀)
    (cdf_expExpMeasure_of_nonpos (h j₀).1 (h j₀).2 ht)

/-- On `[0, ∞)`, the cumulative distribution function of `meeMeasure rate shape` equals
`∏ j, (1 - Real.exp (-rate j * t)) ^ shape j`. -/
@[simp]
theorem cdf_meeMeasure_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] {rate shape : ι → ℝ}
    (h : ∀ j, 0 < rate j ∧ 0 < shape j) {t : ℝ} (ht : 0 ≤ t) :
    cdf (meeMeasure rate shape) t = ∏ j, (1 - Real.exp (-rate j * t)) ^ shape j := by
  rw [cdf_meeMeasure_eq_prod h t]
  exact Finset.prod_congr rfl fun j _ ↦ cdf_expExpMeasure_of_nonneg (h j).1 (h j).2 ht

/-- For positive rates and shapes, `cdf (meeMeasure rate shape) t` is strictly positive if and
only if `0 < t`. -/
@[simp]
theorem cdf_meeMeasure_pos_iff {ι : Type*} [Fintype ι] [Nonempty ι] {rate shape : ι → ℝ}
    (h : ∀ j, 0 < rate j ∧ 0 < shape j) (t : ℝ) :
    0 < cdf (meeMeasure rate shape) t ↔ 0 < t := by
  refine ⟨fun hpos ↦ not_le.mp fun ht ↦ ?_, fun ht ↦ ?_⟩
  · rw [cdf_meeMeasure_of_nonpos h ht] at hpos
    exact lt_irrefl 0 hpos
  · rw [cdf_meeMeasure_of_nonneg h ht.le]
    refine Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos ?_ _
    exact sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [(h j).1]))

/-- For positive rates and shapes, `cdf (meeMeasure rate shape) t < 1` at every finite point `t`.
-/
theorem cdf_meeMeasure_lt_one {ι : Type*} [Fintype ι] [Nonempty ι] {rate shape : ι → ℝ}
    (h : ∀ j, 0 < rate j ∧ 0 < shape j) (t : ℝ) :
    cdf (meeMeasure rate shape) t < 1 := by
  rcases le_or_gt t 0 with ht | ht
  · rw [cdf_meeMeasure_of_nonpos h ht]
    exact zero_lt_one
  · rw [cdf_meeMeasure_of_nonneg h ht.le]
    let j₀ : ι := Classical.arbitrary ι
    have hfactor : ∀ j ∈ (Finset.univ : Finset ι),
        0 ≤ (1 - Real.exp (-rate j * t)) ^ shape j ∧
          (1 - Real.exp (-rate j * t)) ^ shape j ≤ 1 := by
      intro j _
      have hexp0 : 0 ≤ Real.exp (-rate j * t) := (Real.exp_pos _).le
      have hexp1 : Real.exp (-rate j * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [(h j).1])
      exact ⟨Real.rpow_nonneg (sub_nonneg.mpr hexp1) _,
        Real.rpow_le_one (sub_nonneg.mpr hexp1) (sub_le_self 1 hexp0) (h j).2.le⟩
    have hj₀ : (1 - Real.exp (-rate j₀ * t)) ^ shape j₀ < 1 := by
      have hexp0 : 0 < Real.exp (-rate j₀ * t) := Real.exp_pos _
      have hexp1 : Real.exp (-rate j₀ * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [(h j₀).1])
      exact Real.rpow_lt_one (sub_nonneg.mpr hexp1) (sub_lt_self 1 hexp0) (h j₀).2
    classical
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
    have herase_le : ∏ j ∈ Finset.univ.erase j₀, (1 - Real.exp (-rate j * t)) ^ shape j ≤ 1 := by
      refine Finset.induction_on (Finset.univ.erase j₀) (by simp) fun a s ha ih ↦ ?_
      rw [Finset.prod_insert ha]
      calc
        (1 - Real.exp (-rate a * t)) ^ shape a *
            ∏ j ∈ s, (1 - Real.exp (-rate j * t)) ^ shape j
          ≤ 1 * 1 := mul_le_mul (hfactor a (Finset.mem_univ a)).2 ih
            (Finset.prod_nonneg fun j _ ↦ (hfactor j (Finset.mem_univ j)).1) zero_le_one
        _ = 1 := one_mul 1
    calc
      (1 - Real.exp (-rate j₀ * t)) ^ shape j₀ *
          ∏ j ∈ Finset.univ.erase j₀, (1 - Real.exp (-rate j * t)) ^ shape j
        ≤ (1 - Real.exp (-rate j₀ * t)) ^ shape j₀ * 1 :=
          mul_le_mul_of_nonneg_left herase_le (hfactor j₀ (Finset.mem_univ j₀)).1
      _ < 1 := by simpa using hj₀

/-- Real-valued probability density function of `MEE(rate, shape)` on `(0, ∞)` (extended to
nonnegative shape vectors with at least one strictly positive coordinate, and `0` elsewhere). -/
def meePDFReal {ι : Type*} [Fintype ι] (rate shape : ι → ℝ) (t : ℝ) : ℝ :=
  @ite _ ((∀ j, 0 < rate j ∧ 0 ≤ shape j) ∧ (∃ j, 0 < shape j) ∧ 0 < t)
    (Classical.propDecidable _)
    ((∏ j, (1 - Real.exp (-rate j * t)) ^ shape j) *
      (∑ j, rate j * shape j * Real.exp (-rate j * t) / (1 - Real.exp (-rate j * t))))
    0

/-- Extended nonnegative probability density `ENNReal.ofReal ∘ meePDFReal` of `MEE(rate, shape)`.
-/
def meePDF {ι : Type*} [Fintype ι] (rate shape : ι → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (meePDFReal rate shape t)

/-- Definitional expansion of `Papers.arxiv_2308_01209.meePDFReal`. -/
theorem meePDFReal_def {ι : Type*} [Fintype ι] (rate shape : ι → ℝ) (t : ℝ) :
    meePDFReal rate shape t =
      @ite _ ((∀ j, 0 < rate j ∧ 0 ≤ shape j) ∧ (∃ j, 0 < shape j) ∧ 0 < t)
        (Classical.propDecidable _)
        ((∏ j, (1 - Real.exp (-rate j * t)) ^ shape j) *
          (∑ j, rate j * shape j * Real.exp (-rate j * t) / (1 - Real.exp (-rate j * t))))
        0 :=
  (rfl)

/-- Definitional expansion of `Papers.arxiv_2308_01209.meePDF`. -/
theorem meePDF_def {ι : Type*} [Fintype ι] (rate shape : ι → ℝ) (t : ℝ) :
    meePDF rate shape t = ENNReal.ofReal (meePDFReal rate shape t) :=
  (rfl)

/-- Coercion identity expressing `meePDF` as `ENNReal.ofReal` of `meePDFReal`. -/
theorem meePDF_eq_ofReal {ι : Type*} [Fintype ι] (rate shape : ι → ℝ) (t : ℝ) :
    meePDF rate shape t = ENNReal.ofReal (meePDFReal rate shape t) :=
  (rfl)

/-- Explicit formula for `meePDFReal rate shape t` when all rates and shapes are positive and
`0 < t`. -/
@[simp, grind =]
theorem meePDFReal_of_pos {ι : Type*} [Fintype ι] [Nonempty ι] {rate shape : ι → ℝ}
    (h : ∀ j, 0 < rate j ∧ 0 < shape j) {t : ℝ} (ht : 0 < t) :
    meePDFReal rate shape t =
      (∏ j, (1 - Real.exp (-rate j * t)) ^ shape j) *
        (∑ j, rate j * shape j * Real.exp (-rate j * t) / (1 - Real.exp (-rate j * t))) := by
  have hvalid : (∀ j, 0 < rate j ∧ 0 ≤ shape j) ∧ (∃ j, 0 < shape j) ∧ 0 < t :=
    ⟨fun j ↦ ⟨(h j).1, (h j).2.le⟩, ⟨Classical.arbitrary ι, (h _).2⟩, ht⟩
  rw [meePDFReal_def, ite_eq_left hvalid]

/-- Explicit formula for `meePDFReal rate shape t` when all rates are positive, all shapes are
nonnegative with at least one positive coordinate, and `0 < t`. -/
theorem meePDFReal_of_nonneg_shape_pos {ι : Type*} [Fintype ι]
    {rate shape : ι → ℝ} (hr : ∀ j, 0 < rate j) (hs : ∀ j, 0 ≤ shape j)
    (hne : ∃ j, 0 < shape j) {t : ℝ} (ht : 0 < t) :
    meePDFReal rate shape t =
      (∏ j, (1 - Real.exp (-rate j * t)) ^ shape j) *
        (∑ j, rate j * shape j * Real.exp (-rate j * t) / (1 - Real.exp (-rate j * t))) := by
  rw [meePDFReal_def, ite_eq_left ⟨fun j ↦ ⟨hr j, hs j⟩, hne, ht⟩]

/-- `meePDFReal` vanishes on `(-∞, 0]`. -/
@[simp]
theorem meePDFReal_of_nonpos {ι : Type*} [Fintype ι] (rate shape : ι → ℝ) {t : ℝ}
    (ht : t ≤ 0) :
    meePDFReal rate shape t = 0 := by
  rw [meePDFReal_def, ite_eq_right fun h ↦ ht.not_gt h.2.2]

/-- `meePDFReal` is nonnegative everywhere on `ℝ`. -/
theorem meePDFReal_nonneg {ι : Type*} [Fintype ι] (rate shape : ι → ℝ) (t : ℝ) :
    0 ≤ meePDFReal rate shape t := by
  rw [meePDFReal_def]
  split_ifs with h
  · rcases h with ⟨hrs, _, ht⟩
    refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) (Finset.sum_nonneg fun j _ ↦ ?_)
    · have hexp : Real.exp (-rate j * t) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [(hrs j).1])
      exact Real.rpow_nonneg (sub_nonneg.mpr hexp) _
    · have hexp : Real.exp (-rate j * t) < 1 :=
        Real.exp_lt_one_iff.mpr (by nlinarith [(hrs j).1])
      exact div_nonneg (mul_nonneg (mul_nonneg (hrs j).1.le (hrs j).2) (Real.exp_pos _).le)
        (sub_pos.mpr hexp).le
  · exact le_rfl

/-- Borel measurability of `meePDFReal rate shape`. -/
@[fun_prop]
theorem measurable_meePDFReal {ι : Type*} [Fintype ι] (rate shape : ι → ℝ) :
    Measurable (meePDFReal rate shape) := by
  have hdef : meePDFReal rate shape = fun t : ℝ ↦
      @ite _ ((∀ j, 0 < rate j ∧ 0 ≤ shape j) ∧ (∃ j, 0 < shape j) ∧ 0 < t)
        (Classical.propDecidable _)
        ((∏ j, (1 - Real.exp (-rate j * t)) ^ shape j) *
          (∑ j, rate j * shape j * Real.exp (-rate j * t) / (1 - Real.exp (-rate j * t))))
        0 := funext (meePDFReal_def rate shape)
  rw [hdef]
  by_cases h : (∀ j, 0 < rate j ∧ 0 ≤ shape j) ∧ (∃ j, 0 < shape j)
  · have heq : (fun t : ℝ ↦
        @ite _ ((∀ j, 0 < rate j ∧ 0 ≤ shape j) ∧ (∃ j, 0 < shape j) ∧ 0 < t)
          (Classical.propDecidable _)
          ((∏ j, (1 - Real.exp (-rate j * t)) ^ shape j) *
            (∑ j, rate j * shape j * Real.exp (-rate j * t) / (1 - Real.exp (-rate j * t))))
          0) =
        fun t : ℝ ↦
          if 0 < t then
            (∏ j, (1 - Real.exp (-rate j * t)) ^ shape j) *
              (∑ j, rate j * shape j * Real.exp (-rate j * t) / (1 - Real.exp (-rate j * t)))
          else 0 := by
      funext t
      by_cases ht : 0 < t
      · rw [ite_eq_left ⟨h.1, h.2, ht⟩, ite_eq_left ht]
      · rw [ite_eq_right fun h' ↦ ht h'.2.2, ite_eq_right ht]
    rw [heq]
    refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    have hbase : ∀ j : ι, Measurable (fun t : ℝ ↦ 1 - Real.exp (-rate j * t)) := fun j ↦
      measurable_const.sub ((measurable_const.mul measurable_id).exp)
    refine Measurable.mul
      (Finset.measurable_prod _ fun j _ ↦ (hbase j).pow_const (shape j))
      (Finset.measurable_sum _ fun j _ ↦ ?_)
    exact ((measurable_const.mul (measurable_const.mul measurable_id).exp).div (hbase j))
  · have heq : (fun t : ℝ ↦
        @ite _ ((∀ j, 0 < rate j ∧ 0 ≤ shape j) ∧ (∃ j, 0 < shape j) ∧ 0 < t)
          (Classical.propDecidable _)
          ((∏ j, (1 - Real.exp (-rate j * t)) ^ shape j) *
            (∑ j, rate j * shape j * Real.exp (-rate j * t) / (1 - Real.exp (-rate j * t))))
          0) = fun _ ↦ 0 := by
      funext t
      rw [ite_eq_right fun h' ↦ h ⟨h'.1, h'.2.1⟩]
    rw [heq]
    exact measurable_const

/-- Borel measurability of `meePDF rate shape`. -/
@[fun_prop]
theorem measurable_meePDF {ι : Type*} [Fintype ι] (rate shape : ι → ℝ) :
    Measurable (meePDF rate shape) :=
  (measurable_meePDFReal rate shape).ennreal_ofReal

private lemma hasDerivAt_prod_one_sub_exp_rpow {ι : Type*} [Fintype ι] {rate shape : ι → ℝ}
    (hr : ∀ j, 0 < rate j) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ ∏ j : ι, (1 - Real.exp (-rate j * s)) ^ shape j)
      ((∏ j, (1 - Real.exp (-rate j * t)) ^ shape j) *
        (∑ j, rate j * shape j * Real.exp (-rate j * t) / (1 - Real.exp (-rate j * t)))) t := by
  have hu_pos : ∀ j : ι, 0 < 1 - Real.exp (-rate j * t) := fun j ↦
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith [hr j]))
  have hf_deriv : ∀ j ∈ (Finset.univ : Finset ι),
      HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-rate j * s)) ^ shape j)
        (shape j * (1 - Real.exp (-rate j * t)) ^ (shape j - 1) *
          (rate j * Real.exp (-rate j * t))) t := by
    intro j _
    have hlin : HasDerivAt (fun s : ℝ ↦ -rate j * s) (-rate j) t := by
      simpa using (hasDerivAt_id t).const_mul (-rate j)
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-rate j * s))
        (Real.exp (-rate j * t) * (-rate j)) t := hlin.exp
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-rate j * s))
        (rate j * Real.exp (-rate j * t)) t := by
      refine (hexp.const_sub 1).congr_deriv ?_
      ring
    exact (Real.hasDerivAt_rpow_const (Or.inl (hu_pos j).ne')).comp t hsub
  have hne : ∀ j ∈ (Finset.univ : Finset ι), (1 - Real.exp (-rate j * t)) ^ shape j ≠ 0 :=
    fun j _ ↦ (Real.rpow_pos_of_pos (hu_pos j) _).ne'
  refine (hasDerivAt_finset_prod_of_ne_zero Finset.univ hf_deriv hne).congr_deriv ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hrpow_sub : (1 - Real.exp (-rate j * t)) ^ (shape j - 1) =
      (1 - Real.exp (-rate j * t)) ^ shape j / (1 - Real.exp (-rate j * t)) := by
    rw [Real.rpow_sub (hu_pos j), Real.rpow_one]
  rw [hrpow_sub]
  have hfj : (1 - Real.exp (-rate j * t)) ^ shape j ≠ 0 := hne j (Finset.mem_univ j)
  have hring : shape j * ((1 - Real.exp (-rate j * t)) ^ shape j /
      (1 - Real.exp (-rate j * t))) * (rate j * Real.exp (-rate j * t)) =
      (rate j * shape j * Real.exp (-rate j * t) / (1 - Real.exp (-rate j * t))) *
        (1 - Real.exp (-rate j * t)) ^ shape j := by ring
  rw [hring, mul_div_cancel_right₀ _ hfj]

/-- Differentiability of `cdf (meeMeasure rate shape)` on `(0, ∞)` with derivative
`meePDFReal rate shape t`. -/
theorem hasDerivAt_cdf_meeMeasure {ι : Type*} [Fintype ι] [Nonempty ι] {rate shape : ι → ℝ}
    (h : ∀ j, 0 < rate j ∧ 0 < shape j) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cdf (meeMeasure rate shape)) (meePDFReal rate shape t) t := by
  rw [meePDFReal_of_pos h ht]
  have heq : cdf (meeMeasure rate shape) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ∏ j, (1 - Real.exp (-rate j * s)) ^ shape j := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact cdf_meeMeasure_of_nonneg h hs.le
  exact (hasDerivAt_prod_one_sub_exp_rpow (fun j ↦ (h j).1) ht).congr_of_eventuallyEq heq

private lemma mee_general_density_triple {ι : Type*} [Fintype ι] [Nonempty ι]
    {rate shape : ι → ℝ} (hr : ∀ j, 0 < rate j) (hs : ∀ j, 0 ≤ shape j)
    (hne : ∃ j, 0 < shape j) :
    ((Measure.pi fun j ↦
        if 0 < shape j then expExpMeasure (rate j) (shape j) else Measure.dirac 0).map
      (fun x ↦ Finset.univ.sup' Finset.univ_nonempty x)) =
      volume.withDensity (meePDF rate shape) ∧
      Integrable (meePDFReal rate shape) volume ∧
      ∫ t, meePDFReal rate shape t = 1 := by
  let μ : ι → Measure ℝ := fun j ↦
    if 0 < shape j then expExpMeasure (rate j) (shape j) else Measure.dirac 0
  let ν : Measure ℝ := (Measure.pi μ).map (fun x ↦ Finset.univ.sup' Finset.univ_nonempty x)
  change ν = volume.withDensity (meePDF rate shape) ∧ _
  have hμ_prob : ∀ j, IsProbabilityMeasure (μ j) := by
    intro j
    dsimp only [μ]
    split_ifs with hj
    · exact isProbabilityMeasure_expExpMeasure (hr j) hj
    · infer_instance
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff measurable_univ_sup'.aemeasurable).mpr inferInstance
  have hcdf_nonneg : ∀ t ≥ 0, cdf ν t = ∏ j, (1 - Real.exp (-rate j * t)) ^ shape j := by
    intro t ht
    rw [cdf_map_sup'_pi]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    dsimp only [μ]
    split_ifs with hj
    · exact cdf_expExpMeasure_of_nonneg (hr j) hj ht
    · have hj0 : shape j = 0 := le_antisymm (not_lt.mp hj) (hs j)
      rw [hj0, Real.rpow_zero, TauCeti.Probability.cdf_dirac, ite_eq_left ht]
  have hcdf_nonpos : ∀ t ≤ 0, cdf ν t = 0 := by
    intro t ht
    rcases ht.eq_or_lt with rfl | hneg
    · rw [hcdf_nonneg 0 le_rfl]
      obtain ⟨j₀, hj₀⟩ := hne
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      simp [Real.zero_rpow hj₀.ne']
    · rw [cdf_map_sup'_pi]
      obtain ⟨j₀, hj₀⟩ := hne
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      dsimp only [μ]
      rw [ite_eq_left hj₀]
      exact cdf_expExpMeasure_of_nonpos (hr j₀) hj₀ hneg.le
  have hcdf_cont : ContinuousOn (cdf ν) (Set.Ici 0) := by
    have hcont_prod : Continuous (fun t : ℝ ↦ ∏ j, (1 - Real.exp (-rate j * t)) ^ shape j) := by
      refine continuous_finset_prod' _ fun j _ ↦ ?_
      exact (continuous_const.sub
        (Real.continuous_exp.comp (continuous_const.mul continuous_id))).rpow_const
        fun _ ↦ Or.inr (hs j)
    exact hcont_prod.continuousOn.congr fun t ht ↦ hcdf_nonneg t ht
  have hcdf_deriv : ∀ t > 0, HasDerivAt (cdf ν) (meePDFReal rate shape t) t := by
    intro t ht
    rw [meePDFReal_of_nonneg_shape_pos hr hs hne ht]
    have heq : cdf ν =ᶠ[𝓝 t] fun s : ℝ ↦ ∏ j, (1 - Real.exp (-rate j * s)) ^ shape j := by
      filter_upwards [Ioi_mem_nhds ht] with s hs_pos
      exact hcdf_nonneg s hs_pos.le
    exact (hasDerivAt_prod_one_sub_exp_rpow hr ht).congr_of_eventuallyEq heq
  have hstieltjes : (isCdf_cdf ν).toStieltjesFunction.measure = ν := by
    have hprob_s : IsProbabilityMeasure (isCdf_cdf ν).toStieltjesFunction.measure :=
      (isCdf_cdf ν).isProbabilityMeasure_measure
    apply Measure.eq_of_cdf
    ext t
    exact congrFun (isCdf_cdf ν).cdf_measure t
  have h1 := eq_withDensity_of_hasDerivAt_Ioi (isCdf_cdf ν) hcdf_nonpos hcdf_cont hcdf_deriv
    (measurable_meePDFReal rate shape) (meePDFReal_nonneg rate shape)
    (fun t ht ↦ meePDFReal_of_nonpos rate shape ht)
  have h2 := integrable_of_hasDerivAt_Ioi (isCdf_cdf ν) hcdf_nonpos hcdf_cont hcdf_deriv
    (measurable_meePDFReal rate shape) (meePDFReal_nonneg rate shape)
    (fun t ht ↦ meePDFReal_of_nonpos rate shape ht)
  have h3 := integral_eq_one_of_hasDerivAt_Ioi (isCdf_cdf ν) hcdf_nonpos hcdf_cont hcdf_deriv
    (measurable_meePDFReal rate shape) (meePDFReal_nonneg rate shape)
    (fun t ht ↦ meePDFReal_of_nonpos rate shape ht)
  rw [hstieltjes] at h1
  exact ⟨h1, h2, h3⟩

/-- Lebesgue density presentation `meeMeasure rate shape = volume.withDensity (meePDF rate shape)`
for positive rates and shapes. -/
theorem meeMeasure_eq_withDensity {ι : Type*} [Fintype ι] [Nonempty ι] {rate shape : ι → ℝ}
    (h : ∀ j, 0 < rate j ∧ 0 < shape j) :
    meeMeasure rate shape = volume.withDensity (meePDF rate shape) := by
  have htriple := (mee_general_density_triple (fun j ↦ (h j).1) (fun j ↦ (h j).2.le)
    ⟨Classical.arbitrary ι, (h _).2⟩).1
  have hμ : (fun j : ι ↦
      if 0 < shape j then expExpMeasure (rate j) (shape j) else Measure.dirac 0) =
      fun j ↦ expExpMeasure (rate j) (shape j) := by
    funext j
    exact ite_eq_left (h j).2
  rw [hμ, ← meeMeasure_of_valid h] at htriple
  exact htriple

/-- `meePDFReal rate shape` is Lebesgue integrable on `ℝ` for all `rate, shape : ι → ℝ`. -/
theorem integrable_meePDFReal {ι : Type*} [Fintype ι] [Nonempty ι] (rate shape : ι → ℝ) :
    Integrable (meePDFReal rate shape) volume := by
  by_cases h : (∀ j, 0 < rate j ∧ 0 ≤ shape j) ∧ (∃ j, 0 < shape j)
  · exact (mee_general_density_triple (fun j ↦ (h.1 j).1) (fun j ↦ (h.1 j).2) h.2).2.1
  · have hzero : meePDFReal rate shape = fun _ ↦ 0 := by
      funext t
      rw [meePDFReal_def, ite_eq_right fun h' ↦ h ⟨h'.1, h'.2.1⟩]
    rw [hzero]
    exact integrable_zero ℝ ℝ volume

/-- For positive rates and shapes, `meePDFReal rate shape` integrates to `1` over `ℝ`. -/
theorem integral_meePDFReal_eq_one {ι : Type*} [Fintype ι] [Nonempty ι] {rate shape : ι → ℝ}
    (h : ∀ j, 0 < rate j ∧ 0 < shape j) :
    ∫ t, meePDFReal rate shape t = 1 :=
  (mee_general_density_triple (fun j ↦ (h j).1) (fun j ↦ (h j).2.le)
    ⟨Classical.arbitrary ι, (h _).2⟩).2.2

/-- Any random variable with law `meeMeasure rate shape` (`rate, shape > 0`) admits a Lebesgue
density. -/
theorem hasPDF_of_hasLaw_meeMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} {X : Ω → ℝ} {rate shape : ι → ℝ} (h : ∀ j, 0 < rate j ∧ 0 < shape j)
    (hX : HasLaw X (meeMeasure rate shape) P) :
    HasPDF X P volume := by
  rw [meeMeasure_eq_withDensity h] at hX
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_meePDF rate shape).aemeasurable hX

/-- The canonical Lebesgue density of a random variable with law `meeMeasure rate shape` agrees
almost everywhere with `meePDF rate shape`. -/
theorem pdf_eq_meePDF_of_hasLaw_meeMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} {X : Ω → ℝ} {rate shape : ι → ℝ}
    (h : ∀ j, 0 < rate j ∧ 0 < shape j) (hX : HasLaw X (meeMeasure rate shape) P) :
    pdf X P volume =ᵐ[volume] meePDF rate shape := by
  rw [meeMeasure_eq_withDensity h] at hX
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_meePDF rate shape).aemeasurable hX

end MEE

/-! ### 3. Series Expansions, Integer-Shape Specialization, Reliability, and Hazard -/

section SeriesAndSpecialization

/-- Repaired real-exponent binomial power-series expansion of `cdf (meeMeasure rate shape) t` for
`rate, shape > 0` and `t > 0`. -/
theorem cdf_meeMeasure_eq_prod_tsum {ι : Type*} [Fintype ι] [Nonempty ι] {rate shape : ι → ℝ}
    (h : ∀ j, 0 < rate j ∧ 0 < shape j) {t : ℝ} (ht : 0 < t) :
    cdf (meeMeasure rate shape) t =
      ∏ j, ∑' i : ℕ, Ring.choose (shape j) i * (-1 : ℝ) ^ i *
        Real.exp (-(i : ℝ) * rate j * t) := by
  rw [cdf_meeMeasure_of_nonneg h ht.le]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  let x : ℝ := -Real.exp (-rate j * t)
  have hx_norm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_neg, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [(h j).1])
  have hx_eball : x ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, dist_zero_right]
    exact ENNReal.ofReal_lt_one.mpr hx_norm
  have hsum := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := shape j)).hasSum hx_eball
  rw [zero_add] at hsum
  have hterm : (fun i : ℕ ↦ binomialSeries ℝ (shape j) i fun _ : Fin i ↦ x) =
      fun i : ℕ ↦ Ring.choose (shape j) i * (-1 : ℝ) ^ i * Real.exp (-(i : ℝ) * rate j * t) := by
    funext i
    rw [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
    have hxpow : x ^ i = (-1 : ℝ) ^ i * Real.exp (-(i : ℝ) * rate j * t) := by
      dsimp only [x]
      rw [neg_pow, ← Real.exp_nat_mul]
      congr 2
      ring
    rw [hxpow]
    ring
  rw [hterm] at hsum
  have h1x : 1 + x = 1 - Real.exp (-rate j * t) := by
    dsimp only [x]
    ring
  rw [← h1x, hsum.tsum_eq]

/-- Summand `C(a, i) * (-1) ^ (a - i) * exp (-r * (a - i) * t)` appearing in the literal
Theorem 1 display of `EHYPO.tex` (evaluated with real powers). -/
def paperMeeSeriesTerm (r a t : ℝ) (i : ℕ) : ℝ :=
  Ring.choose a i * (-1 : ℝ) ^ (a - (i : ℝ)) * Real.exp (-r * (a - (i : ℝ)) * t)

/-- Definitional expansion of `Papers.arxiv_2308_01209.paperMeeSeriesTerm`. -/
theorem paperMeeSeriesTerm_def (r a t : ℝ) (i : ℕ) :
    paperMeeSeriesTerm r a t i =
      Ring.choose a i * (-1 : ℝ) ^ (a - (i : ℝ)) * Real.exp (-r * (a - (i : ℝ)) * t) :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2308_01209.paperMeeSeriesTerm`. -/
@[simp, grind =]
theorem paperMeeSeriesTerm_apply (r a t : ℝ) (i : ℕ) :
    paperMeeSeriesTerm r a t i =
      Ring.choose a i * (-1 : ℝ) ^ (a - (i : ℝ)) * Real.exp (-r * (a - (i : ℝ)) * t) :=
  (rfl)

/-- Under Lean's real-part power convention `Real.rpow`, every term of
`paperMeeSeriesTerm r (1 / 2) t` vanishes identically because `cos ((1 / 2 - i) * π) = 0`. -/
theorem paperMeeSeriesTerm_half_eq_zero_of_rate (r t : ℝ) (i : ℕ) :
    paperMeeSeriesTerm r (1 / 2) t i = 0 := by
  rw [paperMeeSeriesTerm_apply, Real.rpow_def_of_neg (by norm_num : (-1 : ℝ) < 0)]
  have hcos : Real.cos (((1 / 2 : ℝ) - (i : ℝ)) * Real.pi) = 0 := by
    rw [sub_mul, show (1 / 2 : ℝ) * Real.pi = Real.pi / 2 by ring, Real.cos_sub,
      Real.cos_pi_div_two, Real.sin_nat_mul_pi]
    ring
  rw [hcos, mul_zero, mul_zero, zero_mul]

/-- Under Lean's real-part power convention `Real.rpow`, every term of
`paperMeeSeriesTerm 1 (1 / 2) 1` vanishes identically. -/
theorem paperMeeSeriesTerm_half_eq_zero (i : ℕ) :
    paperMeeSeriesTerm 1 (1 / 2) 1 i = 0 :=
  paperMeeSeriesTerm_half_eq_zero_of_rate 1 1 i

/-- Consequently, at `r = 1, a = 1 / 2, t = 1`, the real-valued literal series evaluates to `0`,
disagreeing with `cdf (meeMeasure (fun _ : Unit ↦ 1) (fun _ ↦ 1 / 2)) 1 > 0`. -/
theorem tsum_paperMeeSeriesTerm_half_ne_cdf :
    (∏ _ : Unit, ∑' i : ℕ, paperMeeSeriesTerm 1 (1 / 2) 1 i) ≠
      cdf (meeMeasure (fun _ : Unit ↦ 1) (fun _ ↦ 1 / 2)) 1 := by
  simp only [paperMeeSeriesTerm_half_eq_zero, tsum_zero, Finset.univ_unique,
    Finset.prod_singleton]
  intro h
  have hpos : 0 < cdf (meeMeasure (fun _ : Unit ↦ (1 : ℝ)) (fun _ ↦ (1 / 2 : ℝ))) 1 :=
    (cdf_meeMeasure_pos_iff (fun _ ↦ ⟨zero_lt_one, by norm_num⟩) 1).mpr zero_lt_one
  linarith

/-- Non-subsingleton (`Fin 2`) counterexample with pairwise distinct positive rates
`rate j = (j : ℝ) + 1` and `shape j = 1 / 2`: the real-valued literal Theorem 1 series evaluates
to `0` while `cdf (meeMeasure rate shape) 1 > 0`. -/
theorem tsum_paperMeeSeriesTerm_half_ne_cdf_fin2 :
    let rate : Fin 2 → ℝ := fun j ↦ (j : ℝ) + 1
    let shape : Fin 2 → ℝ := fun _ ↦ 1 / 2
    (∀ j, 0 < rate j) ∧ Function.Injective rate ∧ (∀ j, 0 < shape j) ∧
      (∏ j : Fin 2, ∑' i : ℕ, paperMeeSeriesTerm (rate j) (shape j) 1 i) ≠
        cdf (meeMeasure rate shape) 1 := by
  intro rate shape
  have hrate : ∀ j : Fin 2, 0 < rate j := fun j ↦ by
    dsimp only [rate]; positivity
  have hinj : Function.Injective rate := by
    intro a b hab
    dsimp only [rate] at hab
    have hnat : (a : ℕ) = (b : ℕ) := by exact_mod_cast add_right_cancel hab
    exact Fin.ext hnat
  have hshape : ∀ j : Fin 2, 0 < shape j := fun _ ↦ by norm_num
  refine ⟨hrate, hinj, hshape, ?_⟩
  have hzero : (∏ j : Fin 2, ∑' i : ℕ, paperMeeSeriesTerm (rate j) (shape j) 1 i) = 0 := by
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 2)) ?_
    simp only [shape, paperMeeSeriesTerm_half_eq_zero_of_rate, tsum_zero]
  have hpos : 0 < cdf (meeMeasure rate shape) 1 :=
    (cdf_meeMeasure_pos_iff (fun j ↦ ⟨hrate j, hshape j⟩) 1).mpr zero_lt_one
  linarith

private lemma ring_choose_succ_real (a : ℝ) (n : ℕ) :
    Ring.choose a (n + 1) = Ring.choose a n * ((a - n) / (n + 1)) := by
  have h1 := Ring.choose_eq_smul (a := a) (n := n + 1)
  have h0 := Ring.choose_eq_smul (a := a) (n := n)
  rw [h1, h0, _root_.descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero]
  simp only [smul_eq_mul, Nat.smul_one_eq_cast, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one]
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn1, hfac]

private lemma one_le_abs_sub_div_mul_exp {a : ℝ} (ha : a ≤ 1 / 2) {i : ℕ} (hi : 2 ≤ i) :
    (1 : ℝ) ≤ |((a : ℝ) - (i : ℝ)) / ((i : ℝ) + 1)| * Real.exp 1 := by
  have hexp_gt_two : (2 : ℝ) < Real.exp 1 := by
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  have hi_real : (2 : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hi
  have hratio : (1 / 2 : ℝ) ≤ |((a : ℝ) - (i : ℝ)) / ((i : ℝ) + 1)| := by
    rw [abs_div, abs_of_neg (by linarith), abs_of_pos (by linarith), le_div_iff₀ (by linarith)]
    linarith
  calc
    (1 : ℝ) = (1 / 2 : ℝ) * 2 := by norm_num
    _ ≤ |((a : ℝ) - (i : ℝ)) / ((i : ℝ) + 1)| * Real.exp 1 :=
      mul_le_mul hratio hexp_gt_two.le zero_le_two (by positivity)

private lemma not_summable_of_norm_step {α : Type*} [NormedAddCommGroup α] (f : ℕ → α)
    (hstep : ∀ i ≥ 2, ‖f i‖ ≤ ‖f (i + 1)‖) (hpos : 0 < ‖f 2‖) :
    ¬ Summable f := by
  intro hsum
  have hge2 : ∀ k : ℕ, ‖f 2‖ ≤ ‖f (k + 2)‖ := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hstep (k + 2) (by omega))
  have hlim : Tendsto (fun k : ℕ ↦ ‖f (k + 2)‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, norm_zero] using
      (hsum.tendsto_atTop_zero.norm).comp (tendsto_add_atTop_nat 2)
  have hle0 : ‖f 2‖ ≤ 0 := ge_of_tendsto hlim (Filter.Eventually.of_forall hge2)
  linarith

/-- At `r = 1, a = 1 / 3, t = 1`, the real-valued series `paperMeeSeriesTerm 1 (1 / 3) 1` is not
summable because `(-1 : ℝ) ^ (1 / 3 - i) = (-1) ^ i / 2` and the term magnitudes grow
monotonically for `i ≥ 2`. -/
theorem not_summable_paperMeeSeriesTerm_third :
    ¬ Summable (paperMeeSeriesTerm 1 (1 / 3) 1) := by
  have hpow : ∀ i : ℕ, |(-1 : ℝ) ^ ((1 / 3 : ℝ) - (i : ℝ))| = 1 / 2 := by
    intro i
    rw [Real.rpow_def_of_neg (by norm_num : (-1 : ℝ) < 0), abs_mul,
      abs_of_pos (Real.exp_pos _)]
    have hlog : Real.log (-1 : ℝ) = 0 := by rw [← Real.log_abs, abs_neg, abs_one, Real.log_one]
    have hcos : Real.cos (((1 / 3 : ℝ) - (i : ℝ)) * Real.pi) = (1 / 2) * (-1) ^ i := by
      rw [sub_mul, show (1 / 3 : ℝ) * Real.pi = Real.pi / 3 by ring, Real.cos_sub,
        Real.cos_pi_div_three, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
      ring
    rw [hlog, zero_mul, Real.exp_zero, one_mul, hcos, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, mul_one, abs_of_pos (by norm_num)]
  have hstep : ∀ i ≥ 2, ‖paperMeeSeriesTerm 1 (1 / 3) 1 i‖ ≤
      ‖paperMeeSeriesTerm 1 (1 / 3) 1 (i + 1)‖ := by
    intro i hi
    simp only [Real.norm_eq_abs, paperMeeSeriesTerm_apply, abs_mul, hpow,
      abs_of_pos (Real.exp_pos _)]
    rw [ring_choose_succ_real, abs_mul]
    have hexp_succ : Real.exp (-1 * ((1 / 3 : ℝ) - ((i + 1 : ℕ) : ℝ)) * 1) =
        Real.exp (-1 * ((1 / 3 : ℝ) - (i : ℝ)) * 1) * Real.exp 1 := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp_succ]
    have hmul_ge := one_le_abs_sub_div_mul_exp (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2) hi
    calc
      |Ring.choose (1 / 3) i| * (1 / 2) * Real.exp (-1 * ((1 / 3) - (i : ℝ)) * 1)
        = (|Ring.choose (1 / 3) i| * (1 / 2) * Real.exp (-1 * ((1 / 3) - (i : ℝ)) * 1)) * 1 :=
          (mul_one _).symm
      _ ≤ (|Ring.choose (1 / 3) i| * (1 / 2) * Real.exp (-1 * ((1 / 3) - (i : ℝ)) * 1)) *
            (|((1 / 3 : ℝ) - (i : ℝ)) / ((i : ℝ) + 1)| * Real.exp 1) :=
          mul_le_mul_of_nonneg_left hmul_ge (by positivity)
      _ = |Ring.choose (1 / 3) i| * |((1 / 3 : ℝ) - (i : ℝ)) / ((i : ℝ) + 1)| * (1 / 2) *
            (Real.exp (-1 * ((1 / 3) - (i : ℝ)) * 1) * Real.exp 1) := by ring
  have hc2 : Ring.choose (1 / 3 : ℝ) 2 = -1 / 9 := by
    rw [ring_choose_succ_real, ring_choose_succ_real, Ring.choose_zero_right]
    norm_num
  have hpos2 : 0 < ‖paperMeeSeriesTerm 1 (1 / 3) 1 2‖ := by
    simp only [Real.norm_eq_abs, paperMeeSeriesTerm_apply, abs_mul, hpow, hc2,
      abs_of_pos (Real.exp_pos _)]
    positivity
  exact not_summable_of_norm_step (paperMeeSeriesTerm 1 (1 / 3) 1) hstep hpos2

/-- Complex-valued summand `C(a, i) * (-1) ^ (a - i) * exp (-r * (a - i) * t)` of the literal
Theorem 1 display of `EHYPO.tex`. -/
def complexPaperMeeSeriesTerm (r a t : ℝ) (i : ℕ) : ℂ :=
  ((Ring.choose a i : ℝ) : ℂ) * (-1 : ℂ) ^ ((a : ℂ) - (i : ℂ)) *
    Complex.exp (-(r : ℂ) * ((a : ℂ) - (i : ℂ)) * (t : ℂ))

/-- Definitional expansion of `Papers.arxiv_2308_01209.complexPaperMeeSeriesTerm`. -/
theorem complexPaperMeeSeriesTerm_def (r a t : ℝ) (i : ℕ) :
    complexPaperMeeSeriesTerm r a t i =
      ((Ring.choose a i : ℝ) : ℂ) * (-1 : ℂ) ^ ((a : ℂ) - (i : ℂ)) *
        Complex.exp (-(r : ℂ) * ((a : ℂ) - (i : ℂ)) * (t : ℂ)) :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2308_01209.complexPaperMeeSeriesTerm`. -/
@[simp, grind =]
theorem complexPaperMeeSeriesTerm_apply (r a t : ℝ) (i : ℕ) :
    complexPaperMeeSeriesTerm r a t i =
      ((Ring.choose a i : ℝ) : ℂ) * (-1 : ℂ) ^ ((a : ℂ) - (i : ℂ)) *
        Complex.exp (-(r : ℂ) * ((a : ℂ) - (i : ℂ)) * (t : ℂ)) :=
  (rfl)

/-- In `ℂ`, `(-1 : ℂ) ^ (1 / 2 : ℂ)` has imaginary part `1` (it equals `Complex.I`). -/
theorem complex_neg_one_cpow_half_im :
    ((-1 : ℂ) ^ (1 / 2 : ℂ)).im = 1 := by
  rw [Complex.cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0), Complex.log_neg_one]
  have harg : (Real.pi : ℂ) * Complex.I * (1 / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp

/-- In `ℂ`, the literal Theorem 1 series `complexPaperMeeSeriesTerm 1 (1 / 2) 1` is not summable:
the complex powers `(-1 : ℂ) ^ (1 / 2 - i)` have unit modulus and the term norms are bounded below
by `(1 / 8) * Real.exp (3 / 2) > 0` for all `i ≥ 2`. -/
theorem not_summable_complexPaperMeeSeriesTerm_half :
    ¬ Summable (complexPaperMeeSeriesTerm 1 (1 / 2) 1) := by
  have hnorm_pow : ∀ i : ℕ, ‖(-1 : ℂ) ^ (((1 / 2 : ℝ) : ℂ) - (i : ℂ))‖ = 1 := by
    intro i
    rw [Complex.cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0), Complex.log_neg_one,
      Complex.norm_exp]
    have hre : ((Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) : ℂ) - (i : ℂ))).re = 0 := by
      have heq : (Real.pi : ℂ) * Complex.I * (((1 / 2 : ℝ) : ℂ) - (i : ℂ)) =
          ((Real.pi * ((1 / 2 : ℝ) - (i : ℝ)) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [heq, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    rw [hre, Real.exp_zero]
  have hnorm_term : ∀ i : ℕ,
      ‖complexPaperMeeSeriesTerm 1 (1 / 2) 1 i‖ =
        |Ring.choose (1 / 2 : ℝ) i| * Real.exp ((i : ℝ) - 1 / 2) := by
    intro i
    rw [complexPaperMeeSeriesTerm_apply, norm_mul, norm_mul, hnorm_pow i, mul_one,
      Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    congr 2
    have hre : (-((1 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) - (i : ℂ)) * ((1 : ℝ) : ℂ)).re =
        (i : ℝ) - 1 / 2 := by
      have heq : -((1 : ℝ) : ℂ) * (((1 / 2 : ℝ) : ℂ) - (i : ℂ)) * ((1 : ℝ) : ℂ) =
          (((i : ℝ) - 1 / 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [heq, Complex.ofReal_re]
    exact hre
  have hstep : ∀ i ≥ 2, ‖complexPaperMeeSeriesTerm 1 (1 / 2) 1 i‖ ≤
      ‖complexPaperMeeSeriesTerm 1 (1 / 2) 1 (i + 1)‖ := by
    intro i hi
    rw [hnorm_term i, hnorm_term (i + 1), ring_choose_succ_real, abs_mul]
    have hexp_succ : Real.exp (((i + 1 : ℕ) : ℝ) - 1 / 2) =
        Real.exp ((i : ℝ) - 1 / 2) * Real.exp 1 := by
      rw [← Real.exp_add]
      congr 1
      push_cast
      ring
    rw [hexp_succ]
    have hmul_ge := one_le_abs_sub_div_mul_exp le_rfl hi
    calc
      |Ring.choose (1 / 2) i| * Real.exp ((i : ℝ) - 1 / 2)
        = (|Ring.choose (1 / 2) i| * Real.exp ((i : ℝ) - 1 / 2)) * 1 := (mul_one _).symm
      _ ≤ (|Ring.choose (1 / 2) i| * Real.exp ((i : ℝ) - 1 / 2)) *
            (|((1 / 2 : ℝ) - (i : ℝ)) / ((i : ℝ) + 1)| * Real.exp 1) :=
          mul_le_mul_of_nonneg_left hmul_ge (by positivity)
      _ = |Ring.choose (1 / 2) i| * |((1 / 2 : ℝ) - (i : ℝ)) / ((i : ℝ) + 1)| *
            (Real.exp ((i : ℝ) - 1 / 2) * Real.exp 1) := by ring
  have hc2 : Ring.choose (1 / 2 : ℝ) 2 = -1 / 8 := by
    rw [ring_choose_succ_real, ring_choose_succ_real, Ring.choose_zero_right]
    norm_num
  have hpos2 : 0 < ‖complexPaperMeeSeriesTerm 1 (1 / 2) 1 2‖ := by
    rw [hnorm_term 2, hc2]
    positivity
  exact not_summable_of_norm_step (complexPaperMeeSeriesTerm 1 (1 / 2) 1) hstep hpos2

private lemma one_sub_exp_pow_nat_eq_sum (r t : ℝ) (g : ℕ) :
    (1 - Real.exp (-r * t)) ^ g =
      ∑ i ∈ Finset.range (g + 1),
        (Nat.choose g i : ℝ) * (-1 : ℝ) ^ (g - i) *
          Real.exp (-r * ((g - i : ℕ) : ℝ) * t) := by
  have h1 : 1 - Real.exp (-r * t) = 1 + (-Real.exp (-r * t)) := sub_eq_add_neg 1 _
  rw [h1, add_pow]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [one_pow, one_mul, neg_pow, ← Real.exp_nat_mul]
  have hexp : ((g - i : ℕ) : ℝ) * (-r * t) = -r * ((g - i : ℕ) : ℝ) * t := by ring
  rw [hexp]
  ring

/-- Finite binomial expansion of `cdf (meeMeasure rate (fun j ↦ (g j : ℝ))) t` for positive
integer shapes `g : ι → ℕ` and `t ≥ 0` (Eq. (9) of `EHYPO.tex`). -/
theorem cdf_meeMeasure_nat_eq_prod_sum {ι : Type*} [Fintype ι] [Nonempty ι] {rate : ι → ℝ}
    (hrate : ∀ j, 0 < rate j) {g : ι → ℕ} (hg : ∀ j, 0 < g j) {t : ℝ} (ht : 0 ≤ t) :
    cdf (meeMeasure rate (fun j ↦ (g j : ℝ))) t =
      ∏ j, ∑ i ∈ Finset.range (g j + 1),
        (Nat.choose (g j) i : ℝ) * (-1 : ℝ) ^ (g j - i) *
          Real.exp (-rate j * ((g j - i : ℕ) : ℝ) * t) := by
  rw [cdf_meeMeasure_of_nonneg (fun j ↦ ⟨hrate j, Nat.cast_pos.mpr (hg j)⟩) ht]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Real.rpow_natCast, one_sub_exp_pow_nat_eq_sum]

/-- Explicit probability density function of `MEE(rate, g)` for positive integer shapes
`g : ι → ℕ` and `0 < t` (Eq. (10) of `EHYPO.tex`). -/
theorem meePDFReal_nat_of_pos {ι : Type*} [Fintype ι] [Nonempty ι] {rate : ι → ℝ}
    (hrate : ∀ j, 0 < rate j) {g : ι → ℕ} (hg : ∀ j, 0 < g j) {t : ℝ} (ht : 0 < t) :
    meePDFReal rate (fun j ↦ (g j : ℝ)) t =
      (∏ j, (1 - Real.exp (-rate j * t)) ^ g j) *
        (∑ j, rate j * (g j : ℝ) * Real.exp (-rate j * t) / (1 - Real.exp (-rate j * t))) := by
  rw [meePDFReal_of_pos (fun j ↦ ⟨hrate j, Nat.cast_pos.mpr (hg j)⟩) ht]
  congr 1
  exact Finset.prod_congr rfl fun j _ ↦ Real.rpow_natCast _ _

/-- Reliability (survival) function of `meeMeasure rate shape` on `[0, ∞)` for positive rates and
shapes. -/
theorem survivalFun_meeMeasure_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {rate shape : ι → ℝ} (h : ∀ j, 0 < rate j ∧ 0 < shape j) {t : ℝ} (ht : 0 ≤ t) :
    survivalFun (meeMeasure rate shape) t = 1 - ∏ j, (1 - Real.exp (-rate j * t)) ^ shape j := by
  rw [survivalFun_def, cdf_meeMeasure_of_nonneg h ht]

/-- Repaired real-exponent reliability function of `meeMeasure rate shape` on `(0, ∞)` using the
convergent binomial series expansion. -/
theorem survivalFun_meeMeasure_eq_one_sub_prod_tsum {ι : Type*} [Fintype ι] [Nonempty ι]
    {rate shape : ι → ℝ} (h : ∀ j, 0 < rate j ∧ 0 < shape j) {t : ℝ} (ht : 0 < t) :
    survivalFun (meeMeasure rate shape) t =
      1 - ∏ j, ∑' i : ℕ, Ring.choose (shape j) i * (-1 : ℝ) ^ i *
        Real.exp (-(i : ℝ) * rate j * t) := by
  rw [survivalFun_def, cdf_meeMeasure_eq_prod_tsum h ht]

/-- Reliability function of `MEE(rate, g)` for positive integer shapes `g : ι → ℕ` and `t ≥ 0`
(Eq. (11) of `EHYPO.tex`). -/
theorem survivalFun_meeMeasure_nat_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {rate : ι → ℝ} (hrate : ∀ j, 0 < rate j) {g : ι → ℕ} (hg : ∀ j, 0 < g j) {t : ℝ}
    (ht : 0 ≤ t) :
    survivalFun (meeMeasure rate (fun j ↦ (g j : ℝ))) t =
      1 - ∏ j, ∑ i ∈ Finset.range (g j + 1),
        (Nat.choose (g j) i : ℝ) * (-1 : ℝ) ^ (g j - i) *
          Real.exp (-rate j * ((g j - i : ℕ) : ℝ) * t) := by
  rw [survivalFun_def, cdf_meeMeasure_nat_eq_prod_sum hrate hg ht]

/-- Hazard rate `h_N(t) = f_N(t) / R_N(t)` of the Maximum Exponentiated Exponential distribution
`MEE(rate, shape)`. -/
def meeHazard {ι : Type*} [Fintype ι] [Nonempty ι] (rate shape : ι → ℝ) (t : ℝ) : ℝ :=
  meePDFReal rate shape t / survivalFun (meeMeasure rate shape) t

/-- Definitional expansion of `Papers.arxiv_2308_01209.meeHazard`. -/
theorem meeHazard_def {ι : Type*} [Fintype ι] [Nonempty ι] (rate shape : ι → ℝ) :
    meeHazard rate shape =
      fun t ↦ meePDFReal rate shape t / survivalFun (meeMeasure rate shape) t :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2308_01209.meeHazard`. -/
@[simp, grind =]
theorem meeHazard_apply {ι : Type*} [Fintype ι] [Nonempty ι] (rate shape : ι → ℝ) (t : ℝ) :
    meeHazard rate shape t = meePDFReal rate shape t / survivalFun (meeMeasure rate shape) t :=
  (rfl)

/-- Explicit formula for `meeHazard rate shape t` on `(0, ∞)` for positive rates and shapes. -/
theorem meeHazard_of_pos {ι : Type*} [Fintype ι] [Nonempty ι] {rate shape : ι → ℝ}
    (h : ∀ j, 0 < rate j ∧ 0 < shape j) {t : ℝ} (ht : 0 < t) :
    meeHazard rate shape t =
      ((∏ j, (1 - Real.exp (-rate j * t)) ^ shape j) *
        (∑ j, rate j * shape j * Real.exp (-rate j * t) / (1 - Real.exp (-rate j * t)))) /
        (1 - ∏ j, (1 - Real.exp (-rate j * t)) ^ shape j) := by
  rw [meeHazard_apply, meePDFReal_of_pos h ht, survivalFun_meeMeasure_of_nonneg h ht.le]

/-- Repaired real-exponent hazard rate of `MEE(rate, shape)` on `(0, ∞)` using the convergent
binomial series expansion in the denominator. -/
theorem meeHazard_eq_div_one_sub_prod_tsum {ι : Type*} [Fintype ι] [Nonempty ι]
    {rate shape : ι → ℝ} (h : ∀ j, 0 < rate j ∧ 0 < shape j) {t : ℝ} (ht : 0 < t) :
    meeHazard rate shape t =
      ((∏ j, (1 - Real.exp (-rate j * t)) ^ shape j) *
        (∑ j, rate j * shape j * Real.exp (-rate j * t) / (1 - Real.exp (-rate j * t)))) /
        (1 - ∏ j, ∑' i : ℕ, Ring.choose (shape j) i * (-1 : ℝ) ^ i *
          Real.exp (-(i : ℝ) * rate j * t)) := by
  rw [meeHazard_apply, meePDFReal_of_pos h ht, survivalFun_meeMeasure_eq_one_sub_prod_tsum h ht]

/-- Explicit hazard rate of `MEE(rate, g)` for positive integer shapes `g : ι → ℕ` and `0 < t`
(Eq. (12) of `EHYPO.tex`). -/
theorem meeHazard_nat_of_pos {ι : Type*} [Fintype ι] [Nonempty ι] {rate : ι → ℝ}
    (hrate : ∀ j, 0 < rate j) {g : ι → ℕ} (hg : ∀ j, 0 < g j) {t : ℝ} (ht : 0 < t) :
    meeHazard rate (fun j ↦ (g j : ℝ)) t =
      ((∏ j, (1 - Real.exp (-rate j * t)) ^ g j) *
        (∑ j, rate j * (g j : ℝ) * Real.exp (-rate j * t) / (1 - Real.exp (-rate j * t)))) /
        (1 - ∏ j, ∑ i ∈ Finset.range (g j + 1),
          (Nat.choose (g j) i : ℝ) * (-1 : ℝ) ^ (g j - i) *
            Real.exp (-rate j * ((g j - i : ℕ) : ℝ) * t)) := by
  rw [meeHazard_apply, meePDFReal_nat_of_pos hrate hg ht,
    survivalFun_meeMeasure_nat_of_nonneg hrate hg ht.le]

end SeriesAndSpecialization

/-! ### 4. Multi-Index `MEE` with Zero Shape Coordinates -/

section MeeNat

/-- Multi-index Maximum Exponentiated Exponential distribution `meeNatMeasure rate g` allowing
zero coordinates `g j = 0` (which contribute a point mass `Measure.dirac 0`), totalized to `0`
if any rate is nonpositive. -/
def meeNatMeasure {ι : Type*} [Fintype ι] [Nonempty ι] (rate : ι → ℝ) (g : ι → ℕ) :
    Measure ℝ :=
  @dite _ (∀ j, 0 < rate j) (Classical.propDecidable _)
    (fun _ ↦ (Measure.pi fun j ↦
      if g j = 0 then Measure.dirac 0 else expExpMeasure (rate j) (g j)).map
        (fun x ↦ Finset.univ.sup' Finset.univ_nonempty x))
    (fun _ ↦ 0)

/-- Definitional expansion of `Papers.arxiv_2308_01209.meeNatMeasure`. -/
theorem meeNatMeasure_def {ι : Type*} [Fintype ι] [Nonempty ι] (rate : ι → ℝ) (g : ι → ℕ) :
    meeNatMeasure rate g =
      @dite _ (∀ j, 0 < rate j) (Classical.propDecidable _)
        (fun _ ↦ (Measure.pi fun j ↦
          if g j = 0 then Measure.dirac 0 else expExpMeasure (rate j) (g j)).map
            (fun x ↦ Finset.univ.sup' Finset.univ_nonempty x))
        (fun _ ↦ 0) :=
  (rfl)

/-- On the valid rate domain `∀ j, 0 < rate j`, `meeNatMeasure rate g` is the pushforward of the
product measure with Dirac components at zero-shape coordinates. -/
theorem meeNatMeasure_of_valid {ι : Type*} [Fintype ι] [Nonempty ι] {rate : ι → ℝ}
    (hr : ∀ j, 0 < rate j) (g : ι → ℕ) :
    meeNatMeasure rate g =
      (Measure.pi fun j ↦
        if g j = 0 then Measure.dirac 0 else expExpMeasure (rate j) (g j)).map
          (fun x ↦ Finset.univ.sup' Finset.univ_nonempty x) := by
  rw [meeNatMeasure_def, dite_eq_left hr]

/-- Outside `∀ j, 0 < rate j`, `meeNatMeasure rate g` vanishes. -/
@[simp]
theorem meeNatMeasure_of_invalid {ι : Type*} [Fintype ι] [Nonempty ι] {rate : ι → ℝ}
    (hr : ¬ ∀ j, 0 < rate j) (g : ι → ℕ) :
    meeNatMeasure rate g = 0 := by
  rw [meeNatMeasure_def, dite_eq_right hr]

/-- For positive rates, `meeNatMeasure rate g` is a probability measure for every multi-index
`g : ι → ℕ`. -/
theorem isProbabilityMeasure_meeNatMeasure {ι : Type*} [Fintype ι] [Nonempty ι]
    {rate : ι → ℝ} (hr : ∀ j, 0 < rate j) (g : ι → ℕ) :
    IsProbabilityMeasure (meeNatMeasure rate g) := by
  let _ (j : ι) : IsProbabilityMeasure
      (if g j = 0 then Measure.dirac 0 else expExpMeasure (rate j) (g j)) := by
    split_ifs with hj
    · infer_instance
    · exact isProbabilityMeasure_expExpMeasure (hr j) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj))
  rw [meeNatMeasure_of_valid hr g]
  exact (Measure.isProbabilityMeasure_map_iff measurable_univ_sup'.aemeasurable).mpr inferInstance

/-- When every coordinate of `g` is strictly positive, `meeNatMeasure rate g` coincides with
`meeMeasure rate (fun j ↦ (g j : ℝ))`. -/
theorem meeNatMeasure_eq_meeMeasure {ι : Type*} [Fintype ι] [Nonempty ι] {rate : ι → ℝ}
    {g : ι → ℕ} (hg : ∀ j, 0 < g j) :
    meeNatMeasure rate g = meeMeasure rate (fun j ↦ (g j : ℝ)) := by
  by_cases hr : ∀ j, 0 < rate j
  · have hvalid : ∀ j, 0 < rate j ∧ 0 < (g j : ℝ) := fun j ↦ ⟨hr j, Nat.cast_pos.mpr (hg j)⟩
    rw [meeNatMeasure_of_valid hr g, meeMeasure_of_valid hvalid]
    congr 2
    funext j
    rw [ite_eq_right (hg j).ne']
  · have hinv : ¬ ∀ j, 0 < rate j ∧ 0 < (g j : ℝ) := fun h ↦ hr fun j ↦ (h j).1
    rw [meeNatMeasure_of_invalid hr g, meeMeasure_of_invalid hinv]

/-- For positive rates and any nonzero multi-index `g ≠ 0`, the CDF of `meeNatMeasure rate g`
equals `∏ j, (cdf (expMeasure (rate j)) t) ^ g j` across all `t : ℝ`. -/
theorem cdf_meeNatMeasure_eq_prod {ι : Type*} [Fintype ι] [Nonempty ι] {rate : ι → ℝ}
    (hr : ∀ j, 0 < rate j) {g : ι → ℕ} (hg : g ≠ 0) (t : ℝ) :
    cdf (meeNatMeasure rate g) t = ∏ j, (cdf (expMeasure (rate j)) t) ^ g j := by
  let _ (j : ι) : IsProbabilityMeasure
      (if g j = 0 then Measure.dirac 0 else expExpMeasure (rate j) (g j)) := by
    split_ifs with hj
    · infer_instance
    · exact isProbabilityMeasure_expExpMeasure (hr j) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj))
  rw [meeNatMeasure_of_valid hr g, cdf_map_sup'_pi]
  rcases le_or_gt 0 t with ht | ht
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rw [hj, TauCeti.Probability.cdf_dirac, ite_eq_left ht, pow_zero]
    · have hjpos : (0 : ℝ) < (g j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
      have hprob_exp : IsProbabilityMeasure (expMeasure (rate j)) :=
        isProbabilityMeasure_expMeasure (hr j)
      rw [expExpMeasure_def, ProbabilityTheory.cdf_exponentiatedMeasure _ hjpos t,
        Real.rpow_natCast]
  · obtain ⟨j₀, hj₀⟩ : ∃ j, g j ≠ 0 := Function.ne_iff.mp hg
    have hlhs :
        ∏ j, cdf (if g j = 0 then Measure.dirac 0 else expExpMeasure (rate j) (g j)) t = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      rw [ite_eq_right hj₀]
      exact cdf_expExpMeasure_of_nonpos (hr j₀) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj₀)) ht.le
    have hrhs : ∏ j, (cdf (expMeasure (rate j)) t) ^ g j = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      rw [cdf_expMeasure_eq (hr j₀) t, ite_eq_right (not_le.mpr ht), zero_pow hj₀]
    rw [hlhs, hrhs]

/-- On `[0, ∞)`, `cdf (meeNatMeasure rate g) t = ∏ j, (1 - Real.exp (-rate j * t)) ^ g j` for
all positive rates and all `g : ι → ℕ`. -/
@[simp]
theorem cdf_meeNatMeasure_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι] {rate : ι → ℝ}
    (hr : ∀ j, 0 < rate j) (g : ι → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    cdf (meeNatMeasure rate g) t = ∏ j, (1 - Real.exp (-rate j * t)) ^ g j := by
  let _ (j : ι) : IsProbabilityMeasure
      (if g j = 0 then Measure.dirac 0 else expExpMeasure (rate j) (g j)) := by
    split_ifs with hj
    · infer_instance
    · exact isProbabilityMeasure_expExpMeasure (hr j) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj))
  rw [meeNatMeasure_of_valid hr g, cdf_map_sup'_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  split_ifs with hj
  · rw [hj, TauCeti.Probability.cdf_dirac, ite_eq_left ht, pow_zero]
  · rw [cdf_expExpMeasure_of_nonneg (hr j) (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)) ht,
      Real.rpow_natCast]

/-- On `(-∞, 0]`, `cdf (meeNatMeasure rate g) t = 0` whenever `∀ j, 0 < rate j` and `g ≠ 0`. -/
@[simp]
theorem cdf_meeNatMeasure_of_nonpos {ι : Type*} [Fintype ι] [Nonempty ι] {rate : ι → ℝ}
    (hr : ∀ j, 0 < rate j) {g : ι → ℕ} (hg : g ≠ 0) {t : ℝ} (ht : t ≤ 0) :
    cdf (meeNatMeasure rate g) t = 0 := by
  obtain ⟨j₀, hj₀⟩ : ∃ j, g j ≠ 0 := Function.ne_iff.mp hg
  rw [cdf_meeNatMeasure_eq_prod hr hg t]
  refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
  rcases ht.eq_or_lt with rfl | hneg
  · rw [cdf_expMeasure_eq (hr j₀) 0, ite_eq_left le_rfl]
    simp [zero_pow hj₀]
  · rw [cdf_expMeasure_eq (hr j₀) t, ite_eq_right (not_le.mpr hneg), zero_pow hj₀]

/-- Binomial polynomial expansion of `cdf (meeNatMeasure rate g) t` on `[0, ∞)` allowing zero
coordinates in `g : ι → ℕ`. -/
theorem cdf_meeNatMeasure_nat_eq_prod_sum {ι : Type*} [Fintype ι] [Nonempty ι] {rate : ι → ℝ}
    (hr : ∀ j, 0 < rate j) (g : ι → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    cdf (meeNatMeasure rate g) t =
      ∏ j, ∑ i ∈ Finset.range (g j + 1),
        (Nat.choose (g j) i : ℝ) * (-1 : ℝ) ^ (g j - i) *
          Real.exp (-rate j * ((g j - i : ℕ) : ℝ) * t) := by
  rw [cdf_meeNatMeasure_of_nonneg hr g ht]
  exact Finset.prod_congr rfl fun j _ ↦ one_sub_exp_pow_nat_eq_sum (rate j) t (g j)

/-- Survival function of `meeNatMeasure rate g` on `[0, ∞)`. -/
theorem survivalFun_meeNatMeasure_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {rate : ι → ℝ} (hr : ∀ j, 0 < rate j) (g : ι → ℕ) {t : ℝ} (ht : 0 ≤ t) :
    survivalFun (meeNatMeasure rate g) t = 1 - ∏ j, (1 - Real.exp (-rate j * t)) ^ g j := by
  rw [survivalFun_def, cdf_meeNatMeasure_of_nonneg hr g ht]

/-- Survival function of `meeNatMeasure rate g` on `(-∞, 0]` for `g ≠ 0`. -/
theorem survivalFun_meeNatMeasure_of_nonpos {ι : Type*} [Fintype ι] [Nonempty ι]
    {rate : ι → ℝ} (hr : ∀ j, 0 < rate j) {g : ι → ℕ} (hg : g ≠ 0) {t : ℝ} (ht : t ≤ 0) :
    survivalFun (meeNatMeasure rate g) t = 1 := by
  rw [survivalFun_def, cdf_meeNatMeasure_of_nonpos hr hg ht, sub_zero]

/-- Differentiability of `cdf (meeNatMeasure rate g)` on `(0, ∞)` for `g ≠ 0` with derivative
`meePDFReal rate (fun j ↦ (g j : ℝ)) t`. -/
theorem hasDerivAt_cdf_meeNatMeasure {ι : Type*} [Fintype ι] [Nonempty ι] {rate : ι → ℝ}
    (hr : ∀ j, 0 < rate j) {g : ι → ℕ} (hg : g ≠ 0) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (cdf (meeNatMeasure rate g)) (meePDFReal rate (fun j ↦ (g j : ℝ)) t) t := by
  obtain ⟨j₀, hj₀⟩ : ∃ j, g j ≠ 0 := Function.ne_iff.mp hg
  have hne : ∃ j, 0 < (g j : ℝ) := ⟨j₀, Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj₀)⟩
  rw [meePDFReal_of_nonneg_shape_pos hr (fun j ↦ Nat.cast_nonneg (g j)) hne ht]
  have heq : cdf (meeNatMeasure rate g) =ᶠ[𝓝 t]
      fun s : ℝ ↦ ∏ j, (1 - Real.exp (-rate j * s)) ^ (g j : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [cdf_meeNatMeasure_of_nonneg hr g hs.le]
    exact Finset.prod_congr rfl fun j _ ↦ (Real.rpow_natCast _ _).symm
  exact (hasDerivAt_prod_one_sub_exp_rpow hr ht).congr_of_eventuallyEq heq

/-- Lebesgue density presentation
`meeNatMeasure rate g = volume.withDensity (meePDF rate (fun j ↦ (g j : ℝ)))` for `∀ j, 0 < rate j`
and `g ≠ 0`. -/
theorem meeNatMeasure_eq_withDensity {ι : Type*} [Fintype ι] [Nonempty ι] {rate : ι → ℝ}
    (hr : ∀ j, 0 < rate j) {g : ι → ℕ} (hg : g ≠ 0) :
    meeNatMeasure rate g = volume.withDensity (meePDF rate (fun j ↦ (g j : ℝ))) := by
  obtain ⟨j₀, hj₀⟩ : ∃ j, g j ≠ 0 := Function.ne_iff.mp hg
  have hne : ∃ j, 0 < (g j : ℝ) := ⟨j₀, Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj₀)⟩
  have htriple := (mee_general_density_triple hr (fun j ↦ Nat.cast_nonneg (g j)) hne).1
  have hμ : (fun j : ι ↦
      if (0 : ℝ) < (g j : ℝ) then expExpMeasure (rate j) (g j) else Measure.dirac 0) =
      fun j ↦ if g j = 0 then Measure.dirac 0 else expExpMeasure (rate j) (g j) := by
    funext j
    by_cases hj : g j = 0
    · simp [hj]
    · have hjpos : (0 : ℝ) < (g j : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
      rw [ite_eq_left hjpos, ite_eq_right hj]
  rw [hμ, ← meeNatMeasure_of_valid hr g] at htriple
  exact htriple

/-- Any random variable with law `meeNatMeasure rate g` (`∀ j, 0 < rate j` and `g ≠ 0`) admits a
Lebesgue density. -/
theorem hasPDF_of_hasLaw_meeNatMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} {X : Ω → ℝ} {rate : ι → ℝ} (hr : ∀ j, 0 < rate j) {g : ι → ℕ}
    (hg : g ≠ 0) (hX : HasLaw X (meeNatMeasure rate g) P) :
    HasPDF X P volume := by
  rw [meeNatMeasure_eq_withDensity hr hg] at hX
  exact TauCeti.Probability.hasPDF_of_hasLaw_withDensity
    (measurable_meePDF rate (fun j ↦ (g j : ℝ))).aemeasurable hX

/-- The canonical Lebesgue density of a random variable with law `meeNatMeasure rate g`
(`∀ j, 0 < rate j` and `g ≠ 0`) agrees almost everywhere with
`meePDF rate (fun j ↦ (g j : ℝ))`. -/
theorem pdf_eq_meePDF_of_hasLaw_meeNatMeasure {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} {X : Ω → ℝ} {rate : ι → ℝ} (hr : ∀ j, 0 < rate j) {g : ι → ℕ}
    (hg : g ≠ 0) (hX : HasLaw X (meeNatMeasure rate g) P) :
    pdf X P volume =ᵐ[volume] meePDF rate (fun j ↦ (g j : ℝ)) := by
  rw [meeNatMeasure_eq_withDensity hr hg] at hX
  exact TauCeti.Probability.pdf_eq_of_hasLaw_withDensity
    (measurable_meePDF rate (fun j ↦ (g j : ℝ))).aemeasurable hX

end MeeNat

end Papers.arxiv_2308_01209
