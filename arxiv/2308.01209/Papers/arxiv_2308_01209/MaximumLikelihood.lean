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

public import Papers.arxiv_2308_01209.ExponentiatedHypoexponential

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Hypoexponential.Positivity

/-!
# Maximum Likelihood Estimation for the Exponentiated Hypoexponential Distribution

This module formalizes Section 5 of Anass Nassabein, Therrar Kadri, Seifideen Kadry, and Khaled
Smaili, *"The Exponentiated Hypoexponential Disribution"* (`arXiv:2308.01209v1`):

1. **Real-exponent PDF, likelihood, and log-likelihood (Section 5)**:
   - Distinct-rate partial-fraction expansion `ehypoPDFReal_eq_sum_hypoexpCoeff` of Section 4's
     real-exponent density `ehypoPDFReal` for `k > 0`, sample likelihood `ehypoLikelihood`, and
     log-likelihood `ehypoLogLikelihood`, together with strict positivity (`ehypoLikelihood_pos`),
     logarithmic identity `log_ehypoLikelihood_eq`, and distinct-rate partial-fraction formula
     `ehypoLogLikelihood_eq_sum_hypoexpCoeff`.
2. **Closed-form shape MLE (Section 5)**:
   - Closed-form estimator `ehypoShapeMLE` for the shape parameter `k`, negativity of the
     log-CDF sum (`sum_log_cdf_hypoexponentialMeasure_neg`), positivity `ehypoShapeMLE_pos`,
     distinct-rate expansion `ehypoShapeMLE_eq_sum_hypoexpCoeff`, score derivative
     `hasDerivAt_ehypoLogLikelihood_shape`, stationary-point characterization
     `deriv_ehypoLogLikelihood_shape_eq_zero_iff`, strict concavity
     `strictConcaveOn_ehypoLogLikelihood_shape`, and global maximality on `(0, ∞)`
     (`ehypoLogLikelihood_le_ehypoShapeMLE`, `ehypoLogLikelihood_eq_ehypoShapeMLE_iff`).
3. **Rate score equation and counterexamples (Section 5)**:
   - Exact partial-fraction coefficient derivatives `hasDerivAt_hypoexpCoeff_self` and
     `hasDerivAt_hypoexpCoeff_of_ne`, exact log-likelihood score `trueScoreAlpha` with
     differentiability theorem `hasDerivAt_ehypoLogLikelihood_rate`, and the paper's score
     expression `paperScoreAlpha` with counterexamples at a true rate stationary point
     (`exists_trueScoreAlpha_eq_zero_and_paperScoreAlpha_ne_zero`) and at the shape MLE
     (`exists_trueScoreAlpha_ne_paperScoreAlpha_at_mle`).
4. **Two-stage specialization (Subsection 5.1)**:
   - Closed-form `Fin 2` likelihood `ehypoLikelihood_fin2` and comparison with the sign-reversed
     two-stage expression `paperLikelihoodFin2`
     (`exists_ehypoLikelihood_pos_and_paperLikelihoodFin2_neg`).

## Main declarations

* `Papers.arxiv_2308_01209.ehypoPDFReal_eq_sum_hypoexpCoeff`.
* `Papers.arxiv_2308_01209.ehypoLikelihood`,
  `Papers.arxiv_2308_01209.ehypoLikelihood_def`,
  `Papers.arxiv_2308_01209.ehypoLikelihood_apply`,
  `Papers.arxiv_2308_01209.ehypoLikelihood_pos`.
* `Papers.arxiv_2308_01209.ehypoLogLikelihood`,
  `Papers.arxiv_2308_01209.ehypoLogLikelihood_def`,
  `Papers.arxiv_2308_01209.ehypoLogLikelihood_apply`,
  `Papers.arxiv_2308_01209.log_ehypoLikelihood_eq`,
  `Papers.arxiv_2308_01209.ehypoLogLikelihood_eq_sum_hypoexpCoeff`.
* `Papers.arxiv_2308_01209.ehypoShapeMLE`,
  `Papers.arxiv_2308_01209.ehypoShapeMLE_def`,
  `Papers.arxiv_2308_01209.ehypoShapeMLE_apply`,
  `Papers.arxiv_2308_01209.sum_log_cdf_hypoexponentialMeasure_neg`,
  `Papers.arxiv_2308_01209.ehypoShapeMLE_pos`,
  `Papers.arxiv_2308_01209.ehypoShapeMLE_eq_sum_hypoexpCoeff`,
  `Papers.arxiv_2308_01209.hasDerivAt_ehypoLogLikelihood_shape`,
  `Papers.arxiv_2308_01209.deriv_ehypoLogLikelihood_shape_eq_zero_iff`,
  `Papers.arxiv_2308_01209.strictConcaveOn_ehypoLogLikelihood_shape`,
  `Papers.arxiv_2308_01209.ehypoLogLikelihood_le_ehypoShapeMLE`,
  `Papers.arxiv_2308_01209.ehypoLogLikelihood_eq_ehypoShapeMLE_iff`.
* `Papers.arxiv_2308_01209.trueScoreAlpha`,
  `Papers.arxiv_2308_01209.trueScoreAlpha_def`,
  `Papers.arxiv_2308_01209.trueScoreAlpha_apply`,
  `Papers.arxiv_2308_01209.hasDerivAt_hypoexpCoeff_self`,
  `Papers.arxiv_2308_01209.hasDerivAt_hypoexpCoeff_of_ne`,
  `Papers.arxiv_2308_01209.hasDerivAt_ehypoLogLikelihood_rate`,
  `Papers.arxiv_2308_01209.paperScoreAlpha`,
  `Papers.arxiv_2308_01209.paperScoreAlpha_def`,
  `Papers.arxiv_2308_01209.paperScoreAlpha_apply`,
  `Papers.arxiv_2308_01209.exists_trueScoreAlpha_eq_zero_and_paperScoreAlpha_ne_zero`,
  `Papers.arxiv_2308_01209.exists_trueScoreAlpha_ne_paperScoreAlpha_at_mle`.
* `Papers.arxiv_2308_01209.ehypoLikelihood_fin2`,
  `Papers.arxiv_2308_01209.ehypoLikelihood_fin2_eq_pow_mul_prod`,
  `Papers.arxiv_2308_01209.paperLikelihoodFin2`,
  `Papers.arxiv_2308_01209.paperLikelihoodFin2_def`,
  `Papers.arxiv_2308_01209.paperLikelihoodFin2_apply`,
  `Papers.arxiv_2308_01209.exists_ehypoLikelihood_pos_and_paperLikelihoodFin2_neg`.

## Source correspondence

`EHYPO.tex` (`arXiv:2308.01209v1`):
* Section 5 (Maximum Likelihood Estimation Of Parameters In Exponentiated Hypoexponential
  Distribution):
  - Unnumbered shape MLE display: `ehypoShapeMLE`, `ehypoShapeMLE_eq_sum_hypoexpCoeff`.
  - Unnumbered rate score display: `trueScoreAlpha`, `hasDerivAt_ehypoLogLikelihood_rate`,
    `paperScoreAlpha`, `exists_trueScoreAlpha_eq_zero_and_paperScoreAlpha_ne_zero`,
    `exists_trueScoreAlpha_ne_paperScoreAlpha_at_mle`.
  - Unnumbered real-exponent PDF, likelihood, and log-likelihood displays:
    `ehypoPDFReal_eq_sum_hypoexpCoeff`, `ehypoLikelihood`, `ehypoLogLikelihood`,
    `log_ehypoLikelihood_eq`, `ehypoLogLikelihood_eq_sum_hypoexpCoeff`.
  - Shape score derivation: `hasDerivAt_ehypoLogLikelihood_shape`,
    `deriv_ehypoLogLikelihood_shape_eq_zero_iff`, `strictConcaveOn_ehypoLogLikelihood_shape`,
    `ehypoLogLikelihood_le_ehypoShapeMLE`, `ehypoLogLikelihood_eq_ehypoShapeMLE_iff`.
* Subsection 5.1 (`ILLUSTRATIVE REAL DATA EXAMPLES`):
  - Two-stage (`n = 2`) likelihood display: `ehypoLikelihood_fin2`,
    `ehypoLikelihood_fin2_eq_pow_mul_prod`, `paperLikelihoodFin2`,
    `exists_ehypoLikelihood_pos_and_paperLikelihoodFin2_neg`.

## Formalization Notes

In `EHYPO.tex` (`arXiv:2308.01209v1`), Section 5:
1. **Expanded likelihood and log-likelihood displays**: in the expanded distinct-rate expressions
   for `L(k, \vec{\alpha})` and `\log(L(k, \vec{\alpha}))`, the inner summation `\sum_{i=1}^n`
   is omitted in the `(k - 1)` CDF factor, the product index `j` collides with the sample index
   `j`, and `x_i` is written in place of `x_j`. The valid distinct-rate expansions are proved in
   `ehypoPDFReal_eq_sum_hypoexpCoeff` and `ehypoLogLikelihood_eq_sum_hypoexpCoeff`.
2. **Score equation `\partial \log L / \partial \alpha_q = 0`**: the implicit score display
   omits the dependence of `A_i` (`i ≠ q`) on `\alpha_q` and sums the `(1 - \alpha_q x_j)
   e^{-\alpha_q x_j}` and `x_j e^{-\alpha_q x_j}` terms against `\sum_{i=1}^n A_i = 1` instead
   of `A_q` (alongside dummy index slips `f_X(x_i)`, `F_X(x_i)`, and `\alpha_p`). The exact
   derivative `trueScoreAlpha` (`hasDerivAt_ehypoLogLikelihood_rate`) differs from
   `paperScoreAlpha` both at a true stationary point
   (`exists_trueScoreAlpha_eq_zero_and_paperScoreAlpha_ne_zero`) and at the shape MLE
   (`exists_trueScoreAlpha_ne_paperScoreAlpha_at_mle`).
3. **Two-stage (`n = 2`) likelihood display in Subsection 5.1**: writes a minus sign between
   the two density fractions in place of a plus sign; on positive samples with `\alpha_1 <
   \alpha_2` and odd sample size `N`, `paperLikelihoodFin2` is strictly negative while
   `ehypoLikelihood` is strictly positive
   (`exists_ehypoLikelihood_pos_and_paperLikelihoodFin2_neg`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2308_01209

/-! ### 1. Real-Exponent Sample PDF, Likelihood, and Log-Likelihood -/

section LikelihoodAndLogLikelihood

private lemma ehypoPDFReal_pos_of_pos {ι : Type*} [Fintype ι] [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) {k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    0 < ehypoPDFReal α k x := by
  rw [ehypoPDFReal_of_pos hα hk hx]
  have hcdf : 0 < cdf (hypoexponentialMeasure α) x :=
    (TauCeti.Probability.cdf_hypoexponentialMeasure_pos_iff hα).mpr hx
  have hpdf : 0 < hypoexponentialPDFReal α x :=
    TauCeti.Probability.hypoexponentialPDFReal_pos hα hx
  exact mul_pos (mul_pos hk (Real.rpow_pos_of_pos hcdf _)) hpdf

private lemma hypoexponentialPDFReal_eq_sum_coeff_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α) {t : ℝ} (ht : 0 < t) :
    hypoexponentialPDFReal α t =
      ∑ i, hypoexpCoeff α i * (α i * Real.exp (-α i * t)) := by
  rw [TauCeti.Probability.hypoexponentialPDFReal_of_injective hα hinj ht]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hypoexpCoeff_apply]
  have hexp : -(α i * t) = -α i * t := by ring
  rw [hexp]
  ring

private lemma cdf_hypoexponentialMeasure_eq_sum_coeff_one_sub_exp {ι : Type*} [Fintype ι]
    [DecidableEq ι] [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i)
    (hinj : Function.Injective α) {t : ℝ} (ht : 0 < t) :
    cdf (hypoexponentialMeasure α) t =
      ∑ i, hypoexpCoeff α i * (1 - Real.exp (-α i * t)) := by
  rw [TauCeti.Probability.cdf_hypoexponentialMeasure_of_injective hα hinj ht.le]
  have hsum1 : ∑ i, hypoexpCoeff α i = 1 :=
    hypoexpCoeff_sum_eq_one (fun i ↦ (hα i).ne') hinj
  have hterms : ∀ i ∈ (Finset.univ : Finset ι),
      hypoexpCoeff α i * (1 - Real.exp (-α i * t)) =
        hypoexpCoeff α i -
          Real.exp (-(α i * t)) * ∏ j ∈ Finset.univ.erase i, α j / (α j - α i) := by
    intro i _
    rw [← hypoexpCoeff_apply]
    have hexp : -(α i * t) = -α i * t := by ring
    rw [hexp]
    ring
  rw [Finset.sum_congr rfl hterms, Finset.sum_sub_distrib, hsum1]

/-- Distinct-rate partial-fraction expansion of `ehypoPDFReal α k x` for `k > 0` and `x > 0`. -/
theorem ehypoPDFReal_eq_sum_hypoexpCoeff {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α) {k x : ℝ}
    (hk : 0 < k) (hx : 0 < x) :
    ehypoPDFReal α k x =
      k * (∑ i, hypoexpCoeff α i * (α i * Real.exp (-α i * x))) *
        (∑ i, hypoexpCoeff α i * (1 - Real.exp (-α i * x))) ^ (k - 1) := by
  rw [ehypoPDFReal_of_pos hα hk hx,
    hypoexponentialPDFReal_eq_sum_coeff_exp hα hinj hx,
    cdf_hypoexponentialMeasure_eq_sum_coeff_one_sub_exp hα hinj hx]
  ring

/-- Sample likelihood function `L(k, α) = ∏ j, ehypoPDFReal α k (x j)` for an i.i.d.
sample `x : κ → ℝ` from the exponentiated hypoexponential distribution. -/
def ehypoLikelihood {ι κ : Type*} [Fintype ι] [Fintype κ] (α : ι → ℝ) (k : ℝ) (x : κ → ℝ) : ℝ :=
  ∏ j, ehypoPDFReal α k (x j)

/-- Definitional expansion of `Papers.arxiv_2308_01209.ehypoLikelihood`. -/
theorem ehypoLikelihood_def {ι κ : Type*} [Fintype ι] [Fintype κ] (α : ι → ℝ) (k : ℝ)
    (x : κ → ℝ) :
    ehypoLikelihood α k x = ∏ j, ehypoPDFReal α k (x j) :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2308_01209.ehypoLikelihood`. -/
@[simp, grind =]
theorem ehypoLikelihood_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (α : ι → ℝ) (k : ℝ)
    (x : κ → ℝ) :
    ehypoLikelihood α k x = ∏ j, ehypoPDFReal α k (x j) :=
  (rfl)

/-- Strict positivity of `ehypoLikelihood α k x` on positive parameters and positive sample
observations. -/
theorem ehypoLikelihood_pos {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) {k : ℝ} (hk : 0 < k) {x : κ → ℝ} (hx : ∀ j, 0 < x j) :
    0 < ehypoLikelihood α k x := by
  rw [ehypoLikelihood_apply]
  exact Finset.prod_pos fun j _ ↦ ehypoPDFReal_pos_of_pos hα hk (hx j)

/-- Sample log-likelihood function `\log L(k, α)` for an i.i.d. sample `x : κ → ℝ` from the
exponentiated hypoexponential distribution. -/
def ehypoLogLikelihood {ι κ : Type*} [Fintype ι] [Fintype κ] (α : ι → ℝ) (k : ℝ) (x : κ → ℝ) :
    ℝ :=
  (Fintype.card κ : ℝ) * Real.log k +
    (∑ j, Real.log (hypoexponentialPDFReal α (x j))) +
    (k - 1) * (∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j)))

/-- Definitional expansion of `Papers.arxiv_2308_01209.ehypoLogLikelihood`. -/
theorem ehypoLogLikelihood_def {ι κ : Type*} [Fintype ι] [Fintype κ] (α : ι → ℝ) (k : ℝ)
    (x : κ → ℝ) :
    ehypoLogLikelihood α k x =
      (Fintype.card κ : ℝ) * Real.log k +
        (∑ j, Real.log (hypoexponentialPDFReal α (x j))) +
        (k - 1) * (∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j))) :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2308_01209.ehypoLogLikelihood`. -/
@[simp, grind =]
theorem ehypoLogLikelihood_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (α : ι → ℝ) (k : ℝ)
    (x : κ → ℝ) :
    ehypoLogLikelihood α k x =
      (Fintype.card κ : ℝ) * Real.log k +
        (∑ j, Real.log (hypoexponentialPDFReal α (x j))) +
        (k - 1) * (∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j))) :=
  (rfl)

/-- On positive parameters and positive observations, `Real.log (ehypoLikelihood α k x)` equals
`ehypoLogLikelihood α k x`. -/
theorem log_ehypoLikelihood_eq {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] {α : ι → ℝ}
    (hα : ∀ i, 0 < α i) {k : ℝ} (hk : 0 < k) {x : κ → ℝ} (hx : ∀ j, 0 < x j) :
    Real.log (ehypoLikelihood α k x) = ehypoLogLikelihood α k x := by
  rw [ehypoLikelihood_apply, ehypoLogLikelihood_apply]
  have hne : ∀ j ∈ (Finset.univ : Finset κ), ehypoPDFReal α k (x j) ≠ 0 :=
    fun j _ ↦ (ehypoPDFReal_pos_of_pos hα hk (hx j)).ne'
  rw [Real.log_prod hne]
  have hterm : ∀ j ∈ (Finset.univ : Finset κ),
      Real.log (ehypoPDFReal α k (x j)) =
        Real.log k + Real.log (hypoexponentialPDFReal α (x j)) +
          (k - 1) * Real.log (cdf (hypoexponentialMeasure α) (x j)) := by
    intro j _
    have hcdf : 0 < cdf (hypoexponentialMeasure α) (x j) :=
      (TauCeti.Probability.cdf_hypoexponentialMeasure_pos_iff hα).mpr (hx j)
    have hpdf : 0 < hypoexponentialPDFReal α (x j) :=
      TauCeti.Probability.hypoexponentialPDFReal_pos hα (hx j)
    rw [ehypoPDFReal_of_pos hα hk (hx j),
      Real.log_mul (mul_pos hk (Real.rpow_pos_of_pos hcdf _)).ne' hpdf.ne',
      Real.log_mul hk.ne' (Real.rpow_pos_of_pos hcdf _).ne',
      Real.log_rpow hcdf]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]

/-- Distinct-rate partial-fraction expansion of `ehypoLogLikelihood α k x` for positive sample
observations. -/
theorem ehypoLogLikelihood_eq_sum_hypoexpCoeff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α)
    (k : ℝ) {x : κ → ℝ} (hx : ∀ j, 0 < x j) :
    ehypoLogLikelihood α k x =
      (Fintype.card κ : ℝ) * Real.log k +
        (∑ j, Real.log (∑ i, hypoexpCoeff α i * (α i * Real.exp (-α i * x j)))) +
        (k - 1) * (∑ j, Real.log (∑ i, hypoexpCoeff α i * (1 - Real.exp (-α i * x j)))) := by
  rw [ehypoLogLikelihood_apply]
  congr 1
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hypoexponentialPDFReal_eq_sum_coeff_exp hα hinj (hx j)]
  · congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [cdf_hypoexponentialMeasure_eq_sum_coeff_one_sub_exp hα hinj (hx j)]

end LikelihoodAndLogLikelihood

/-! ### 2. Closed-Form Maximum Likelihood Estimator for the Shape Parameter -/

section ShapeMLE

/-- Closed-form maximum likelihood estimator
`\hat{k} = -N / \sum_{j=1}^N \log F_{S_n}(x_j)` of the shape parameter `k`. -/
def ehypoShapeMLE {ι κ : Type*} [Fintype ι] [Fintype κ] (α : ι → ℝ) (x : κ → ℝ) : ℝ :=
  -(Fintype.card κ : ℝ) / ∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j))

/-- Definitional expansion of `Papers.arxiv_2308_01209.ehypoShapeMLE`. -/
theorem ehypoShapeMLE_def {ι κ : Type*} [Fintype ι] [Fintype κ] (α : ι → ℝ) (x : κ → ℝ) :
    ehypoShapeMLE α x =
      -(Fintype.card κ : ℝ) / ∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j)) :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2308_01209.ehypoShapeMLE`. -/
@[simp, grind =]
theorem ehypoShapeMLE_apply {ι κ : Type*} [Fintype ι] [Fintype κ] (α : ι → ℝ) (x : κ → ℝ) :
    ehypoShapeMLE α x =
      -(Fintype.card κ : ℝ) / ∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j)) :=
  (rfl)

/-- For a nonempty sample of positive observations and positive rates, the sum of log-CDFs
`\sum_j \log F_{S_n}(x_j)` is strictly negative. -/
theorem sum_log_cdf_hypoexponentialMeasure_neg {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    [Nonempty κ] {α : ι → ℝ} (hα : ∀ i, 0 < α i) {x : κ → ℝ} (hx : ∀ j, 0 < x j) :
    ∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j)) < 0 := by
  refine Finset.sum_neg (s := Finset.univ) (fun j _ ↦ ?_) Finset.univ_nonempty
  exact Real.log_neg
    ((TauCeti.Probability.cdf_hypoexponentialMeasure_pos_iff hα).mpr (hx j))
    (TauCeti.Probability.cdf_hypoexponentialMeasure_lt_one hα (x j))

/-- For a nonempty sample of positive observations and positive rates, the closed-form shape MLE
`ehypoShapeMLE α x` is strictly positive. -/
theorem ehypoShapeMLE_pos {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι] [Nonempty κ]
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) {x : κ → ℝ} (hx : ∀ j, 0 < x j) :
    0 < ehypoShapeMLE α x := by
  rw [ehypoShapeMLE_apply]
  have hcard : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  exact div_pos_of_neg_of_neg (neg_lt_zero.mpr hcard)
    (sum_log_cdf_hypoexponentialMeasure_neg hα hx)

/-- Distinct-rate partial-fraction formula for `ehypoShapeMLE α x`. -/
theorem ehypoShapeMLE_eq_sum_hypoexpCoeff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α) {x : κ → ℝ}
    (hx : ∀ j, 0 < x j) :
    ehypoShapeMLE α x =
      -(Fintype.card κ : ℝ) /
        ∑ j, Real.log (∑ i, hypoexpCoeff α i * (1 - Real.exp (-α i * x j))) := by
  rw [ehypoShapeMLE_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [cdf_hypoexponentialMeasure_eq_sum_coeff_one_sub_exp hα hinj (hx j)]

/-- Derivative of `k ↦ ehypoLogLikelihood α k x` with respect to the shape parameter `k > 0`. -/
theorem hasDerivAt_ehypoLogLikelihood_shape {ι κ : Type*} [Fintype ι] [Fintype κ]
    (α : ι → ℝ) {k : ℝ} (hk : 0 < k) (x : κ → ℝ) :
    HasDerivAt (fun k' ↦ ehypoLogLikelihood α k' x)
      ((Fintype.card κ : ℝ) / k + ∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j))) k := by
  have h1 : HasDerivAt (fun k' ↦ (Fintype.card κ : ℝ) * Real.log k')
      ((Fintype.card κ : ℝ) * k⁻¹) k :=
    (Real.hasDerivAt_log hk.ne').const_mul (Fintype.card κ : ℝ)
  have h2 : HasDerivAt
      (fun k' ↦ (Fintype.card κ : ℝ) * Real.log k' +
        ∑ j, Real.log (hypoexponentialPDFReal α (x j)))
      ((Fintype.card κ : ℝ) * k⁻¹) k :=
    h1.add_const _
  have h3 : HasDerivAt
      (fun k' ↦ (k' - 1) * ∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j)))
      (1 * ∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j))) k := by
    simpa only [id_eq] using ((hasDerivAt_id k).sub_const (1 : ℝ)).mul_const
      (∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j)))
  have hsum := h2.add h3
  have hfun : (fun k' ↦ ehypoLogLikelihood α k' x) =
      fun k' ↦ ((Fintype.card κ : ℝ) * Real.log k' +
        ∑ j, Real.log (hypoexponentialPDFReal α (x j))) +
        (k' - 1) * ∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j)) :=
    funext fun k' ↦ ehypoLogLikelihood_apply α k' x
  rw [hfun]
  refine hsum.congr_deriv ?_
  rw [div_eq_mul_inv]
  ring

/-- On `(0, ∞)`, the shape score vanishes if and only if `k = ehypoShapeMLE α x`. -/
theorem deriv_ehypoLogLikelihood_shape_eq_zero_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {α : ι → ℝ} (hα : ∀ i, 0 < α i) {x : κ → ℝ} (hx : ∀ j, 0 < x j)
    {k : ℝ} (hk : 0 < k) :
    (Fintype.card κ : ℝ) / k + ∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j)) = 0 ↔
      k = ehypoShapeMLE α x := by
  have hS : ∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j)) ≠ 0 :=
    (sum_log_cdf_hypoexponentialMeasure_neg hα hx).ne
  rw [ehypoShapeMLE_apply]
  constructor
  · intro h
    have hmul : (Fintype.card κ : ℝ) +
        k * ∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j)) = 0 := by
      have h' := congrArg (k * ·) h
      rw [mul_add, mul_div_cancel₀ _ hk.ne', mul_zero] at h'
      exact h'
    rw [eq_div_iff hS]
    linarith
  · intro h
    rw [h]
    have hne : -(Fintype.card κ : ℝ) /
        ∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j)) ≠ 0 := by
      rw [h] at hk
      exact hk.ne'
    field_simp [hS, hne]
    ring

/-- For a nonempty sample, `k ↦ ehypoLogLikelihood α k x` is strictly concave on `(0, ∞)`. -/
theorem strictConcaveOn_ehypoLogLikelihood_shape {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty κ] (α : ι → ℝ) (x : κ → ℝ) :
    StrictConcaveOn ℝ (Set.Ioi 0) (fun k ↦ ehypoLogLikelihood α k x) := by
  refine ⟨convex_Ioi 0, fun k₁ hk₁ k₂ hk₂ hne a b ha hb hab ↦ ?_⟩
  have hcard : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : a • Real.log k₁ + b • Real.log k₂ < Real.log (a • k₁ + b • k₂) :=
    strictConcaveOn_log_Ioi.2 hk₁ hk₂ hne ha hb hab
  simp only [smul_eq_mul, ehypoLogLikelihood_apply] at hlog ⊢
  have hmul : (Fintype.card κ : ℝ) * (a * Real.log k₁ + b * Real.log k₂) <
      (Fintype.card κ : ℝ) * Real.log (a * k₁ + b * k₂) :=
    mul_lt_mul_of_pos_left hlog hcard
  have hlin :
      a * ((Fintype.card κ : ℝ) * Real.log k₁ +
        (∑ j, Real.log (hypoexponentialPDFReal α (x j))) +
        (k₁ - 1) * (∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j)))) +
      b * ((Fintype.card κ : ℝ) * Real.log k₂ +
        (∑ j, Real.log (hypoexponentialPDFReal α (x j))) +
        (k₂ - 1) * (∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j)))) =
      (Fintype.card κ : ℝ) * (a * Real.log k₁ + b * Real.log k₂) +
        (∑ j, Real.log (hypoexponentialPDFReal α (x j))) +
        (a * k₁ + b * k₂ - 1) * (∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j))) := by
    linear_combination
      ((∑ j, Real.log (hypoexponentialPDFReal α (x j))) -
        (∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j)))) * hab
  linarith

private lemma ehypoLogLikelihood_sub_ehypoShapeMLE {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {α : ι → ℝ} (hα : ∀ i, 0 < α i) {x : κ → ℝ}
    (hx : ∀ j, 0 < x j) {k : ℝ} (hk : 0 < k) :
    ehypoLogLikelihood α k x - ehypoLogLikelihood α (ehypoShapeMLE α x) x =
      (Fintype.card κ : ℝ) *
        (Real.log (k / ehypoShapeMLE α x) - (k / ehypoShapeMLE α x - 1)) := by
  have hk_hat : 0 < ehypoShapeMLE α x := ehypoShapeMLE_pos hα hx
  have hS : ∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j)) ≠ 0 :=
    (sum_log_cdf_hypoexponentialMeasure_neg hα hx).ne
  have hS_eq : ∑ j, Real.log (cdf (hypoexponentialMeasure α) (x j)) =
      -(Fintype.card κ : ℝ) / ehypoShapeMLE α x := by
    rw [ehypoShapeMLE_apply]
    field_simp [hS]
  rw [ehypoLogLikelihood_apply, ehypoLogLikelihood_apply,
    Real.log_div hk.ne' hk_hat.ne', hS_eq]
  field_simp [hk_hat.ne']
  ring

/-- Global maximality of `ehypoShapeMLE α x` on `(0, ∞)` for the shape log-likelihood. -/
theorem ehypoLogLikelihood_le_ehypoShapeMLE {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {α : ι → ℝ} (hα : ∀ i, 0 < α i) {x : κ → ℝ}
    (hx : ∀ j, 0 < x j) {k : ℝ} (hk : 0 < k) :
    ehypoLogLikelihood α k x ≤ ehypoLogLikelihood α (ehypoShapeMLE α x) x := by
  have hk_hat : 0 < ehypoShapeMLE α x := ehypoShapeMLE_pos hα hx
  have hcard : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  have hlog : Real.log (k / ehypoShapeMLE α x) ≤ k / ehypoShapeMLE α x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hk hk_hat)
  have hdiff := ehypoLogLikelihood_sub_ehypoShapeMLE hα hx hk
  have hnonpos : (Fintype.card κ : ℝ) *
      (Real.log (k / ehypoShapeMLE α x) - (k / ehypoShapeMLE α x - 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hcard (sub_nonpos.mpr hlog)
  linarith

/-- Uniqueness of the global maximizer `ehypoShapeMLE α x` on `(0, ∞)`: equality holds in
`ehypoLogLikelihood_le_ehypoShapeMLE` if and only if `k = ehypoShapeMLE α x`. -/
theorem ehypoLogLikelihood_eq_ehypoShapeMLE_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ] {α : ι → ℝ} (hα : ∀ i, 0 < α i) {x : κ → ℝ}
    (hx : ∀ j, 0 < x j) {k : ℝ} (hk : 0 < k) :
    ehypoLogLikelihood α k x = ehypoLogLikelihood α (ehypoShapeMLE α x) x ↔
      k = ehypoShapeMLE α x := by
  have hk_hat : 0 < ehypoShapeMLE α x := ehypoShapeMLE_pos hα hx
  have hcard : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  constructor
  · intro heq
    by_contra hne
    have hdiv_ne : k / ehypoShapeMLE α x ≠ 1 := by
      intro hdiv
      exact hne ((div_eq_one_iff_eq hk_hat.ne').mp hdiv)
    have hlog : Real.log (k / ehypoShapeMLE α x) < k / ehypoShapeMLE α x - 1 :=
      Real.log_lt_sub_one_of_pos (div_pos hk hk_hat) hdiv_ne
    have hdiff := ehypoLogLikelihood_sub_ehypoShapeMLE hα hx hk
    have hneg : (Fintype.card κ : ℝ) *
        (Real.log (k / ehypoShapeMLE α x) - (k / ehypoShapeMLE α x - 1)) < 0 :=
      mul_neg_of_pos_of_neg hcard (sub_neg.mpr hlog)
    linarith
  · intro heq
    rw [heq]

end ShapeMLE

/-! ### 3. Exact Rate Score Derivative and Counterexamples to the Paper's Score Equation -/

section RateScore

/-- Exact partial derivative `\partial \ell / \partial \alpha_q` of the exponentiated
hypoexponential log-likelihood with respect to the `q`-th rate parameter, accounting for the
dependence of every partial-fraction coefficient `A_i` (`i = q` and `i ≠ q`) on `\alpha_q`. -/
def trueScoreAlpha {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (α : ι → ℝ) (k : ℝ) (x : κ → ℝ) (q : ι) : ℝ :=
  (∑ j,
    (hypoexpCoeff α q * (∑ v ∈ Finset.univ.erase q, 1 / (α v - α q)) *
        (α q * Real.exp (-α q * x j)) +
      hypoexpCoeff α q * ((1 - α q * x j) * Real.exp (-α q * x j)) +
      ∑ i ∈ Finset.univ.erase q,
        (hypoexpCoeff α i * (α i / (α q * (α i - α q)))) *
          (α i * Real.exp (-α i * x j))) /
      (∑ i, hypoexpCoeff α i * (α i * Real.exp (-α i * x j)))) +
  (k - 1) * (∑ j,
    (hypoexpCoeff α q * (∑ v ∈ Finset.univ.erase q, 1 / (α v - α q)) *
        (1 - Real.exp (-α q * x j)) +
      hypoexpCoeff α q * (x j * Real.exp (-α q * x j)) +
      ∑ i ∈ Finset.univ.erase q,
        (hypoexpCoeff α i * (α i / (α q * (α i - α q)))) *
          (1 - Real.exp (-α i * x j))) /
      (∑ i, hypoexpCoeff α i * (1 - Real.exp (-α i * x j))))

/-- Definitional expansion of `Papers.arxiv_2308_01209.trueScoreAlpha`. -/
theorem trueScoreAlpha_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (α : ι → ℝ) (k : ℝ) (x : κ → ℝ) (q : ι) :
    trueScoreAlpha α k x q =
      (∑ j,
        (hypoexpCoeff α q * (∑ v ∈ Finset.univ.erase q, 1 / (α v - α q)) *
            (α q * Real.exp (-α q * x j)) +
          hypoexpCoeff α q * ((1 - α q * x j) * Real.exp (-α q * x j)) +
          ∑ i ∈ Finset.univ.erase q,
            (hypoexpCoeff α i * (α i / (α q * (α i - α q)))) *
              (α i * Real.exp (-α i * x j))) /
          (∑ i, hypoexpCoeff α i * (α i * Real.exp (-α i * x j)))) +
      (k - 1) * (∑ j,
        (hypoexpCoeff α q * (∑ v ∈ Finset.univ.erase q, 1 / (α v - α q)) *
            (1 - Real.exp (-α q * x j)) +
          hypoexpCoeff α q * (x j * Real.exp (-α q * x j)) +
          ∑ i ∈ Finset.univ.erase q,
            (hypoexpCoeff α i * (α i / (α q * (α i - α q)))) *
              (1 - Real.exp (-α i * x j))) /
          (∑ i, hypoexpCoeff α i * (1 - Real.exp (-α i * x j)))) :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2308_01209.trueScoreAlpha`. -/
@[simp, grind =]
theorem trueScoreAlpha_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (α : ι → ℝ) (k : ℝ) (x : κ → ℝ) (q : ι) :
    trueScoreAlpha α k x q =
      (∑ j,
        (hypoexpCoeff α q * (∑ v ∈ Finset.univ.erase q, 1 / (α v - α q)) *
            (α q * Real.exp (-α q * x j)) +
          hypoexpCoeff α q * ((1 - α q * x j) * Real.exp (-α q * x j)) +
          ∑ i ∈ Finset.univ.erase q,
            (hypoexpCoeff α i * (α i / (α q * (α i - α q)))) *
              (α i * Real.exp (-α i * x j))) /
          (∑ i, hypoexpCoeff α i * (α i * Real.exp (-α i * x j)))) +
      (k - 1) * (∑ j,
        (hypoexpCoeff α q * (∑ v ∈ Finset.univ.erase q, 1 / (α v - α q)) *
            (1 - Real.exp (-α q * x j)) +
          hypoexpCoeff α q * (x j * Real.exp (-α q * x j)) +
          ∑ i ∈ Finset.univ.erase q,
            (hypoexpCoeff α i * (α i / (α q * (α i - α q)))) *
              (1 - Real.exp (-α i * x j))) /
          (∑ i, hypoexpCoeff α i * (1 - Real.exp (-α i * x j)))) :=
  (rfl)

private lemma hasDerivAt_finset_prod_of_ne_zero' {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {x : ℝ} (hf : ∀ j ∈ s, HasDerivAt (f j) (f' j) x)
    (hne : ∀ j ∈ s, f j x ≠ 0) :
    HasDerivAt (fun t ↦ ∏ j ∈ s, f j t) ((∏ j ∈ s, f j x) * ∑ j ∈ s, f' j / f j x) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa using hasDerivAt_const x (1 : ℝ)
  | insert a s ha ih =>
    have hf_s : ∀ j ∈ s, HasDerivAt (f j) (f' j) x :=
      fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hne_s : ∀ j ∈ s, f j x ≠ 0 :=
      fun j hj ↦ hne j (Finset.mem_insert_of_mem hj)
    have hprod := (hf a (Finset.mem_insert_self a s)).mul (ih hf_s hne_s)
    have hfun : (fun t ↦ ∏ j ∈ insert a s, f j t) = fun t ↦ f a t * ∏ j ∈ s, f j t := by
      funext t
      exact Finset.prod_insert ha
    rw [hfun]
    refine hprod.congr_deriv ?_
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha_ne : f a x ≠ 0 := hne a (Finset.mem_insert_self a s)
    field_simp [ha_ne]

/-- Derivative of `t ↦ hypoexpCoeff (Function.update α q t) q` at `t = α q`. -/
theorem hasDerivAt_hypoexpCoeff_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} (hα : ∀ i, α i ≠ 0) (hinj : Function.Injective α) (q : ι) :
    HasDerivAt (fun t ↦ hypoexpCoeff (Function.update α q t) q)
      (hypoexpCoeff α q * ∑ v ∈ Finset.univ.erase q, 1 / (α v - α q)) (α q) := by
  have hfun : (fun t ↦ hypoexpCoeff (Function.update α q t) q) =
      fun t ↦ ∏ v ∈ Finset.univ.erase q, α v / (α v - t) := by
    funext t
    rw [hypoexpCoeff_apply]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hvq : v ≠ q := (Finset.mem_erase.mp hv).1
    rw [Function.update_of_ne hvq, Function.update_self]
  rw [hfun, hypoexpCoeff_apply]
  have hf : ∀ v ∈ Finset.univ.erase q,
      HasDerivAt (fun t ↦ α v / (α v - t)) (α v / (α v - α q) ^ 2) (α q) := by
    intro v hv
    have hvq : v ≠ q := (Finset.mem_erase.mp hv).1
    have hsub : α v - α q ≠ 0 := sub_ne_zero.mpr (hinj.ne hvq)
    have hd := (hasDerivAt_const (α q) (α v)).div
      ((hasDerivAt_id (α q)).const_sub (α v)) hsub
    refine hd.congr_deriv ?_
    dsimp only [id_eq]
    ring
  have hne : ∀ v ∈ Finset.univ.erase q, α v / (α v - α q) ≠ 0 := by
    intro v hv
    have hvq : v ≠ q := (Finset.mem_erase.mp hv).1
    exact div_ne_zero (hα v) (sub_ne_zero.mpr (hinj.ne hvq))
  refine (hasDerivAt_finset_prod_of_ne_zero' (Finset.univ.erase q) hf hne).congr_deriv ?_
  congr 1
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  have hvq : v ≠ q := (Finset.mem_erase.mp hv).1
  have hsub : α v - α q ≠ 0 := sub_ne_zero.mpr (hinj.ne hvq)
  field_simp [hα v, hsub]

/-- Derivative of `t ↦ hypoexpCoeff (Function.update α q t) i` at `t = α q` for `i ≠ q`. -/
theorem hasDerivAt_hypoexpCoeff_of_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} (hα : ∀ i, α i ≠ 0) (hinj : Function.Injective α) {q i : ι} (hi : i ≠ q) :
    HasDerivAt (fun t ↦ hypoexpCoeff (Function.update α q t) i)
      (hypoexpCoeff α i * (α i / (α q * (α i - α q)))) (α q) := by
  let s : Finset ι := (Finset.univ.erase i).erase q
  let C : ℝ := ∏ v ∈ s, α v / (α v - α i)
  have hq_mem : q ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ q⟩
  have hfun : (fun t ↦ hypoexpCoeff (Function.update α q t) i) =
      fun t ↦ (t / (t - α i)) * C := by
    funext t
    rw [hypoexpCoeff_apply, ← Finset.mul_prod_erase (Finset.univ.erase i) _ hq_mem]
    rw [Function.update_self, Function.update_of_ne hi]
    congr 1
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have hvq : v ≠ q := (Finset.mem_erase.mp hv).1
    rw [Function.update_of_ne hvq]
  have hcoeff_i : hypoexpCoeff α i = (α q / (α q - α i)) * C := by
    rw [hypoexpCoeff_apply, ← Finset.mul_prod_erase (Finset.univ.erase i) _ hq_mem]
  have hqi_sub : α q - α i ≠ 0 := sub_ne_zero.mpr (hinj.ne hi.symm)
  have hiq_sub : α i - α q ≠ 0 := sub_ne_zero.mpr (hinj.ne hi)
  have hd_frac : HasDerivAt (fun t ↦ t / (t - α i)) (-α i / (α q - α i) ^ 2) (α q) := by
    have hd := (hasDerivAt_id (α q)).div ((hasDerivAt_id (α q)).sub_const (α i)) hqi_sub
    refine hd.congr_deriv ?_
    dsimp only [id_eq]
    ring
  rw [hfun]
  refine (hd_frac.mul_const C).congr_deriv ?_
  rw [hcoeff_i]
  field_simp [hα q, hqi_sub, hiq_sub]
  ring

private lemma eventually_update_pos_and_injective {ι : Type*} [Finite ι] [DecidableEq ι]
    {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α) (q : ι) :
    ∀ᶠ t in 𝓝 (α q), (∀ i, 0 < Function.update α q t i) ∧
      Function.Injective (Function.update α q t) := by
  let _ := Fintype.ofFinite ι
  have hpos_nhds : ∀ᶠ t in 𝓝 (α q), 0 < t := Ioi_mem_nhds (hα q)
  have hne_nhds : ∀ᶠ t in 𝓝 (α q), ∀ v ∈ Finset.univ.erase q, t ≠ α v := by
    rw [Filter.eventually_all_finset (Finset.univ.erase q)]
    intro v hv
    have hvq : v ≠ q := (Finset.mem_erase.mp hv).1
    exact isOpen_compl_singleton.mem_nhds (fun h ↦ hvq.symm (hinj h))
  filter_upwards [hpos_nhds, hne_nhds] with t ht hne
  refine ⟨fun i ↦ ?_, fun a b hab ↦ ?_⟩
  · by_cases hiq : i = q
    · subst hiq
      simpa using ht
    · rw [Function.update_of_ne hiq]
      exact hα i
  · by_cases haq : a = q <;> by_cases bbq : b = q
    · rw [haq, bbq]
    · subst haq
      rw [Function.update_self, Function.update_of_ne bbq] at hab
      exact absurd hab (hne b (Finset.mem_erase.mpr ⟨bbq, Finset.mem_univ b⟩))
    · subst bbq
      rw [Function.update_of_ne haq, Function.update_self] at hab
      exact absurd hab.symm (hne a (Finset.mem_erase.mpr ⟨haq, Finset.mem_univ a⟩))
    · rw [Function.update_of_ne haq, Function.update_of_ne bbq] at hab
      exact hinj hab

private lemma hasDerivAt_pdf_sum_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} (hα : ∀ i, α i ≠ 0) (hinj : Function.Injective α) (q : ι) (xj : ℝ) :
    HasDerivAt
      (fun t ↦ ∑ i, hypoexpCoeff (Function.update α q t) i *
        (Function.update α q t i * Real.exp (-Function.update α q t i * xj)))
      (hypoexpCoeff α q * (∑ v ∈ Finset.univ.erase q, 1 / (α v - α q)) *
          (α q * Real.exp (-α q * xj)) +
        hypoexpCoeff α q * ((1 - α q * xj) * Real.exp (-α q * xj)) +
        ∑ i ∈ Finset.univ.erase q,
          (hypoexpCoeff α i * (α i / (α q * (α i - α q)))) *
            (α i * Real.exp (-α i * xj))) (α q) := by
  have hfun : (fun t ↦ ∑ i, hypoexpCoeff (Function.update α q t) i *
        (Function.update α q t i * Real.exp (-Function.update α q t i * xj))) =
      fun t ↦ hypoexpCoeff (Function.update α q t) q * (t * Real.exp (-t * xj)) +
        ∑ i ∈ Finset.univ.erase q,
          hypoexpCoeff (Function.update α q t) i * (α i * Real.exp (-α i * xj)) := by
    funext t
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have hexp_d : HasDerivAt (fun t ↦ t * Real.exp (-t * xj))
      ((1 - α q * xj) * Real.exp (-α q * xj)) (α q) := by
    have hlin : HasDerivAt (fun t ↦ -t * xj) (-xj) (α q) := by
      simpa using ((hasDerivAt_id (α q)).neg.mul_const xj)
    have hd := (hasDerivAt_id (α q)).mul hlin.exp
    refine hd.congr_deriv ?_
    dsimp only [id_eq]
    ring
  have hq_d := (hasDerivAt_hypoexpCoeff_self hα hinj q).mul hexp_d
  have herase_d : HasDerivAt
      (fun t ↦ ∑ i ∈ Finset.univ.erase q,
        hypoexpCoeff (Function.update α q t) i * (α i * Real.exp (-α i * xj)))
      (∑ i ∈ Finset.univ.erase q,
        (hypoexpCoeff α i * (α i / (α q * (α i - α q)))) *
          (α i * Real.exp (-α i * xj))) (α q) := by
    refine HasDerivAt.fun_sum fun i hi ↦ ?_
    exact (hasDerivAt_hypoexpCoeff_of_ne hα hinj (Finset.mem_erase.mp hi).1).mul_const _
  rw [hfun]
  refine (hq_d.add herase_d).congr_deriv ?_
  rw [Function.update_eq_self]

private lemma hasDerivAt_cdf_sum_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → ℝ} (hα : ∀ i, α i ≠ 0) (hinj : Function.Injective α) (q : ι) (xj : ℝ) :
    HasDerivAt
      (fun t ↦ ∑ i, hypoexpCoeff (Function.update α q t) i *
        (1 - Real.exp (-Function.update α q t i * xj)))
      (hypoexpCoeff α q * (∑ v ∈ Finset.univ.erase q, 1 / (α v - α q)) *
          (1 - Real.exp (-α q * xj)) +
        hypoexpCoeff α q * (xj * Real.exp (-α q * xj)) +
        ∑ i ∈ Finset.univ.erase q,
          (hypoexpCoeff α i * (α i / (α q * (α i - α q)))) *
            (1 - Real.exp (-α i * xj))) (α q) := by
  have hfun : (fun t ↦ ∑ i, hypoexpCoeff (Function.update α q t) i *
        (1 - Real.exp (-Function.update α q t i * xj))) =
      fun t ↦ hypoexpCoeff (Function.update α q t) q * (1 - Real.exp (-t * xj)) +
        ∑ i ∈ Finset.univ.erase q,
          hypoexpCoeff (Function.update α q t) i * (1 - Real.exp (-α i * xj)) := by
    funext t
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ q), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
  have hexp_d : HasDerivAt (fun t ↦ 1 - Real.exp (-t * xj))
      (xj * Real.exp (-α q * xj)) (α q) := by
    have hlin : HasDerivAt (fun t ↦ -t * xj) (-xj) (α q) := by
      simpa using ((hasDerivAt_id (α q)).neg.mul_const xj)
    have hd := hlin.exp.const_sub (1 : ℝ)
    refine hd.congr_deriv ?_
    ring
  have hq_d := (hasDerivAt_hypoexpCoeff_self hα hinj q).mul hexp_d
  have herase_d : HasDerivAt
      (fun t ↦ ∑ i ∈ Finset.univ.erase q,
        hypoexpCoeff (Function.update α q t) i * (1 - Real.exp (-α i * xj)))
      (∑ i ∈ Finset.univ.erase q,
        (hypoexpCoeff α i * (α i / (α q * (α i - α q)))) *
          (1 - Real.exp (-α i * xj))) (α q) := by
    refine HasDerivAt.fun_sum fun i hi ↦ ?_
    exact (hasDerivAt_hypoexpCoeff_of_ne hα hinj (Finset.mem_erase.mp hi).1).mul_const _
  rw [hfun]
  refine (hq_d.add herase_d).congr_deriv ?_
  rw [Function.update_eq_self]

/-- Differentiability of `t ↦ ehypoLogLikelihood (Function.update α q t) k x` at `t = α q` with
derivative `trueScoreAlpha α k x q`. -/
theorem hasDerivAt_ehypoLogLikelihood_rate {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Nonempty ι] {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hinj : Function.Injective α)
    {x : κ → ℝ} (hx : ∀ j, 0 < x j) (q : ι) (k : ℝ) :
    HasDerivAt (fun t ↦ ehypoLogLikelihood (Function.update α q t) k x)
      (trueScoreAlpha α k x q) (α q) := by
  have hα_ne : ∀ i, α i ≠ 0 := fun i ↦ (hα i).ne'
  have hpdf_d : HasDerivAt
      (fun t ↦ ∑ j, Real.log (∑ i, hypoexpCoeff (Function.update α q t) i *
        (Function.update α q t i * Real.exp (-Function.update α q t i * x j))))
      (∑ j,
        (hypoexpCoeff α q * (∑ v ∈ Finset.univ.erase q, 1 / (α v - α q)) *
            (α q * Real.exp (-α q * x j)) +
          hypoexpCoeff α q * ((1 - α q * x j) * Real.exp (-α q * x j)) +
          ∑ i ∈ Finset.univ.erase q,
            (hypoexpCoeff α i * (α i / (α q * (α i - α q)))) *
              (α i * Real.exp (-α i * x j))) /
          (∑ i, hypoexpCoeff α i * (α i * Real.exp (-α i * x j)))) (α q) := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hne : ∑ i, hypoexpCoeff (Function.update α q (α q)) i *
        (Function.update α q (α q) i * Real.exp (-Function.update α q (α q) i * x j)) ≠ 0 := by
      rw [Function.update_eq_self, ← hypoexponentialPDFReal_eq_sum_coeff_exp hα hinj (hx j)]
      exact (TauCeti.Probability.hypoexponentialPDFReal_pos hα (hx j)).ne'
    have hlog := (hasDerivAt_pdf_sum_update hα_ne hinj q (x j)).log hne
    simpa only [Function.update_eq_self] using hlog
  have hcdf_d : HasDerivAt
      (fun t ↦ ∑ j, Real.log (∑ i, hypoexpCoeff (Function.update α q t) i *
        (1 - Real.exp (-Function.update α q t i * x j))))
      (∑ j,
        (hypoexpCoeff α q * (∑ v ∈ Finset.univ.erase q, 1 / (α v - α q)) *
            (1 - Real.exp (-α q * x j)) +
          hypoexpCoeff α q * (x j * Real.exp (-α q * x j)) +
          ∑ i ∈ Finset.univ.erase q,
            (hypoexpCoeff α i * (α i / (α q * (α i - α q)))) *
              (1 - Real.exp (-α i * x j))) /
          (∑ i, hypoexpCoeff α i * (1 - Real.exp (-α i * x j)))) (α q) := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hne : ∑ i, hypoexpCoeff (Function.update α q (α q)) i *
        (1 - Real.exp (-Function.update α q (α q) i * x j)) ≠ 0 := by
      rw [Function.update_eq_self,
        ← cdf_hypoexponentialMeasure_eq_sum_coeff_one_sub_exp hα hinj (hx j)]
      exact ((TauCeti.Probability.cdf_hypoexponentialMeasure_pos_iff hα).mpr (hx j)).ne'
    have hlog := (hasDerivAt_cdf_sum_update hα_ne hinj q (x j)).log hne
    simpa only [Function.update_eq_self] using hlog
  have htotal : HasDerivAt
      (fun t ↦ (Fintype.card κ : ℝ) * Real.log k +
        (∑ j, Real.log (∑ i, hypoexpCoeff (Function.update α q t) i *
          (Function.update α q t i * Real.exp (-Function.update α q t i * x j)))) +
        (k - 1) * (∑ j, Real.log (∑ i, hypoexpCoeff (Function.update α q t) i *
          (1 - Real.exp (-Function.update α q t i * x j)))))
      (trueScoreAlpha α k x q) (α q) := by
    rw [trueScoreAlpha_apply]
    exact (hpdf_d.const_add _).add (hcdf_d.const_mul (k - 1))
  refine htotal.congr_of_eventuallyEq ?_
  filter_upwards [eventually_update_pos_and_injective hα hinj q] with t ht
  exact ehypoLogLikelihood_eq_sum_hypoexpCoeff ht.1 ht.2 k hx

/-- The score expression printed in Section 5 of `EHYPO.tex` for `\partial \log L / \partial
\alpha_q` (after correcting dummy index typos `f_X(x_i) → f_{X_i}(x_j)`,
`F_X(x_i) → F_{X_i}(x_j)`, and `\alpha_p → \alpha_q`). -/
def paperScoreAlpha {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (α : ι → ℝ) (k : ℝ) (x : κ → ℝ) (q : ι) : ℝ :=
  (∑ j,
    (∑ i,
      ((∑ v ∈ Finset.univ.erase q, 1 / (α v - α q)) * hypoexpCoeff α q *
          (α i * Real.exp (-α i * x j)) +
        hypoexpCoeff α i * ((1 - α q * x j) * Real.exp (-α q * x j)))) /
      (∑ i, hypoexpCoeff α i * (α i * Real.exp (-α i * x j)))) +
  (k - 1) * (∑ j,
    (∑ i,
      ((∑ v ∈ Finset.univ.erase q, 1 / (α v - α q)) * hypoexpCoeff α q *
          (1 - Real.exp (-α i * x j)) +
        hypoexpCoeff α i * (x j * Real.exp (-α q * x j)))) /
      (∑ i, hypoexpCoeff α i * (1 - Real.exp (-α i * x j))))

/-- Definitional expansion of `Papers.arxiv_2308_01209.paperScoreAlpha`. -/
theorem paperScoreAlpha_def {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (α : ι → ℝ) (k : ℝ) (x : κ → ℝ) (q : ι) :
    paperScoreAlpha α k x q =
      (∑ j,
        (∑ i,
          ((∑ v ∈ Finset.univ.erase q, 1 / (α v - α q)) * hypoexpCoeff α q *
              (α i * Real.exp (-α i * x j)) +
            hypoexpCoeff α i * ((1 - α q * x j) * Real.exp (-α q * x j)))) /
          (∑ i, hypoexpCoeff α i * (α i * Real.exp (-α i * x j)))) +
      (k - 1) * (∑ j,
        (∑ i,
          ((∑ v ∈ Finset.univ.erase q, 1 / (α v - α q)) * hypoexpCoeff α q *
              (1 - Real.exp (-α i * x j)) +
            hypoexpCoeff α i * (x j * Real.exp (-α q * x j)))) /
          (∑ i, hypoexpCoeff α i * (1 - Real.exp (-α i * x j)))) :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2308_01209.paperScoreAlpha`. -/
@[simp, grind =]
theorem paperScoreAlpha_apply {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (α : ι → ℝ) (k : ℝ) (x : κ → ℝ) (q : ι) :
    paperScoreAlpha α k x q =
      (∑ j,
        (∑ i,
          ((∑ v ∈ Finset.univ.erase q, 1 / (α v - α q)) * hypoexpCoeff α q *
              (α i * Real.exp (-α i * x j)) +
            hypoexpCoeff α i * ((1 - α q * x j) * Real.exp (-α q * x j)))) /
          (∑ i, hypoexpCoeff α i * (α i * Real.exp (-α i * x j)))) +
      (k - 1) * (∑ j,
        (∑ i,
          ((∑ v ∈ Finset.univ.erase q, 1 / (α v - α q)) * hypoexpCoeff α q *
              (1 - Real.exp (-α i * x j)) +
            hypoexpCoeff α i * (x j * Real.exp (-α q * x j)))) /
          (∑ i, hypoexpCoeff α i * (1 - Real.exp (-α i * x j)))) :=
  (rfl)

private lemma witness_alpha_pos : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i :=
  Fin.forall_fin_two.mpr ⟨by norm_num, by norm_num⟩

private lemma witness_alpha_inj : Function.Injective (![1, 2] : Fin 2 → ℝ) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

private lemma witness_x_pos : ∀ j : Fin 1, 0 < (![1] : Fin 1 → ℝ) j :=
  Fin.forall_fin_one.mpr (by norm_num)

private lemma witness_hypoexpCoeff :
    hypoexpCoeff (![1, 2] : Fin 2 → ℝ) 0 = 2 ∧
      hypoexpCoeff (![1, 2] : Fin 2 → ℝ) 1 = -1 := by
  obtain ⟨h0, h1⟩ := hypoexpCoeff_fin2 (![1, 2] : Fin 2 → ℝ)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
  exact ⟨by linarith, by linarith⟩

private lemma witness_exp_bounds :
    (0 : ℝ) < Real.exp 1 - 1 ∧ (0 : ℝ) < 4 * Real.exp 1 ^ 2 - 9 * Real.exp 1 - 2 := by
  have hgt := Real.exp_one_gt_d9
  have hlt := Real.exp_one_lt_d9
  refine ⟨by linarith, ?_⟩
  nlinarith

private lemma exp_neg_two_eq : Real.exp (-2 : ℝ) = ((Real.exp 1)⁻¹) ^ 2 := by
  have he2 : Real.exp (-2 : ℝ) = (Real.exp (-1 : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [he2, Real.exp_neg 1]

private lemma witness_pdf_sum :
    ∑ i, hypoexpCoeff (![1, 2] : Fin 2 → ℝ) i *
        ((![1, 2] : Fin 2 → ℝ) i * Real.exp (-(![1, 2] : Fin 2 → ℝ) i * 1)) =
      2 * (Real.exp 1 - 1) / Real.exp 1 ^ 2 := by
  obtain ⟨hc0, hc1⟩ := witness_hypoexpCoeff
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hc0, hc1]
  have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  rw [show (-1 : ℝ) * 1 = -1 by ring, show (-2 : ℝ) * 1 = -2 by ring,
    Real.exp_neg 1, exp_neg_two_eq]
  field_simp [he_ne]
  ring

private lemma witness_cdf_sum :
    ∑ i, hypoexpCoeff (![1, 2] : Fin 2 → ℝ) i *
        (1 - Real.exp (-(![1, 2] : Fin 2 → ℝ) i * 1)) =
      (Real.exp 1 - 1) ^ 2 / Real.exp 1 ^ 2 := by
  obtain ⟨hc0, hc1⟩ := witness_hypoexpCoeff
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hc0, hc1]
  have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  rw [show (-1 : ℝ) * 1 = -1 by ring, show (-2 : ℝ) * 1 = -2 by ring,
    Real.exp_neg 1, exp_neg_two_eq]
  field_simp [he_ne]
  ring

private lemma witness_trueScoreAlpha_eval (k : ℝ) :
    trueScoreAlpha (![1, 2] : Fin 2 → ℝ) k (![1] : Fin 1 → ℝ) 0 =
      (Real.exp 1 - 2) / (Real.exp 1 - 1) +
        (k - 1) * (2 / (Real.exp 1 - 1) ^ 2) := by
  obtain ⟨hc0, hc1⟩ := witness_hypoexpCoeff
  have herase : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
  rw [trueScoreAlpha_apply, Fin.sum_univ_one, Fin.sum_univ_one, herase]
  simp only [Matrix.cons_val_fin_one, witness_pdf_sum, witness_cdf_sum,
    Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one, hc0, hc1]
  have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have he1_ne : Real.exp 1 - 1 ≠ 0 := witness_exp_bounds.1.ne'
  rw [show (-1 : ℝ) * 1 = -1 by ring, show (-2 : ℝ) * 1 = -2 by ring,
    Real.exp_neg 1, exp_neg_two_eq]
  field_simp [he_ne, he1_ne]
  ring

private lemma witness_paperScoreAlpha_eval (k : ℝ) :
    paperScoreAlpha (![1, 2] : Fin 2 → ℝ) k (![1] : Fin 1 → ℝ) 0 =
      (Real.exp 1 + 2) / (Real.exp 1 - 1) +
        (k - 1) * ((4 * Real.exp 1 ^ 2 - Real.exp 1 - 2) / (Real.exp 1 - 1) ^ 2) := by
  obtain ⟨hc0, hc1⟩ := witness_hypoexpCoeff
  have herase : (Finset.univ.erase (0 : Fin 2) : Finset (Fin 2)) = {1} := by decide
  rw [paperScoreAlpha_apply, Fin.sum_univ_one, Fin.sum_univ_one, herase]
  simp only [Matrix.cons_val_fin_one]
  rw [witness_pdf_sum, witness_cdf_sum]
  simp only [Fin.sum_univ_two, Finset.sum_singleton, Matrix.cons_val_zero, Matrix.cons_val_one,
    hc0, hc1]
  have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have he1_ne : Real.exp 1 - 1 ≠ 0 := witness_exp_bounds.1.ne'
  rw [show (-1 : ℝ) * 1 = -1 by ring, show (-2 : ℝ) * 1 = -2 by ring,
    Real.exp_neg 1, exp_neg_two_eq]
  field_simp [he_ne, he1_ne]
  ring

/-- Counterexample to the paper's rate score equation at a genuine stationary point of
`t ↦ ehypoLogLikelihood (Function.update α q t) k x` with positive rates and positive shape `k`.
-/
theorem exists_trueScoreAlpha_eq_zero_and_paperScoreAlpha_ne_zero :
    ∃ (α : Fin 2 → ℝ) (x : Fin 1 → ℝ) (k : ℝ) (q : Fin 2),
      (∀ i, 0 < α i) ∧ Function.Injective α ∧ (∀ j, 0 < x j) ∧ 0 < k ∧
        HasDerivAt (fun t ↦ ehypoLogLikelihood (Function.update α q t) k x) 0 (α q) ∧
        paperScoreAlpha α k x q ≠ 0 := by
  let α : Fin 2 → ℝ := ![1, 2]
  let x : Fin 1 → ℝ := ![1]
  let k : ℝ := 1 - (Real.exp 1 - 2) * (Real.exp 1 - 1) / 2
  have hk_pos : 0 < k := by
    dsimp only [k]
    have hgt := Real.exp_one_gt_d9
    have hlt := Real.exp_one_lt_d9
    nlinarith
  have he1_ne : Real.exp 1 - 1 ≠ 0 := witness_exp_bounds.1.ne'
  have htrue0 : trueScoreAlpha α k x 0 = 0 := by
    rw [witness_trueScoreAlpha_eval k]
    dsimp only [k]
    field_simp [he1_ne]
    ring
  have hderiv : HasDerivAt (fun t ↦ ehypoLogLikelihood (Function.update α 0 t) k x) 0 (α 0) := by
    rw [← htrue0]
    exact hasDerivAt_ehypoLogLikelihood_rate witness_alpha_pos witness_alpha_inj witness_x_pos 0 k
  have hpaper_ne : paperScoreAlpha α k x 0 ≠ 0 := by
    rw [witness_paperScoreAlpha_eval k]
    have hval : (Real.exp 1 + 2) / (Real.exp 1 - 1) +
        (k - 1) * ((4 * Real.exp 1 ^ 2 - Real.exp 1 - 2) / (Real.exp 1 - 1) ^ 2) =
        -(Real.exp 1 * (4 * Real.exp 1 ^ 2 - 9 * Real.exp 1 - 2)) / (2 * (Real.exp 1 - 1)) := by
      dsimp only [k]
      field_simp [he1_ne]
      ring
    rw [hval]
    have hnum_pos : 0 < Real.exp 1 * (4 * Real.exp 1 ^ 2 - 9 * Real.exp 1 - 2) :=
      mul_pos (Real.exp_pos 1) witness_exp_bounds.2
    have hden_pos : 0 < 2 * (Real.exp 1 - 1) := by linarith [witness_exp_bounds.1]
    exact (div_neg_of_neg_of_pos (neg_lt_zero.mpr hnum_pos) hden_pos).ne
  exact ⟨α, x, k, 0, witness_alpha_pos, witness_alpha_inj, witness_x_pos, hk_pos, hderiv,
    hpaper_ne⟩

/-- Counterexample showing `trueScoreAlpha` and `paperScoreAlpha` disagree at the exact closed-form
shape MLE `k = ehypoShapeMLE α x`. -/
theorem exists_trueScoreAlpha_ne_paperScoreAlpha_at_mle :
    ∃ (α : Fin 2 → ℝ) (x : Fin 1 → ℝ) (q : Fin 2),
      (∀ i, 0 < α i) ∧ Function.Injective α ∧ (∀ j, 0 < x j) ∧
        trueScoreAlpha α (ehypoShapeMLE α x) x q ≠ paperScoreAlpha α (ehypoShapeMLE α x) x q := by
  let α : Fin 2 → ℝ := ![1, 2]
  let x : Fin 1 → ℝ := ![1]
  have hcdf_eq : cdf (hypoexponentialMeasure α) 1 = (1 - Real.exp (-1)) ^ 2 := by
    rw [cdf_hypoexponentialMeasure_eq_sum_coeff_one_sub_exp witness_alpha_pos witness_alpha_inj
      zero_lt_one, witness_cdf_sum, Real.exp_neg 1]
    have he_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
    field_simp [he_ne]
  have hcdf_pos : 0 < cdf (hypoexponentialMeasure α) 1 :=
    (TauCeti.Probability.cdf_hypoexponentialMeasure_pos_iff witness_alpha_pos).mpr zero_lt_one
  have hcdf_lt_one : cdf (hypoexponentialMeasure α) 1 < 1 :=
    TauCeti.Probability.cdf_hypoexponentialMeasure_lt_one witness_alpha_pos 1
  have hcdf_gt_exp : Real.exp (-1) < cdf (hypoexponentialMeasure α) 1 := by
    rw [hcdf_eq]
    have hgt : (2.718 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have he_inv : Real.exp (-1) < 1 / 2.718 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    nlinarith
  have hlog_gt : -1 < Real.log (cdf (hypoexponentialMeasure α) 1) := by
    simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos (-1)) hcdf_gt_exp
  have hlog_neg : Real.log (cdf (hypoexponentialMeasure α) 1) < 0 :=
    Real.log_neg hcdf_pos hcdf_lt_one
  have hmle_gt_one : 1 < ehypoShapeMLE α x := by
    rw [ehypoShapeMLE_apply, Fin.sum_univ_one]
    simp only [x, Matrix.cons_val_fin_one, Fintype.card_fin, Nat.cast_one]
    rw [one_lt_div_iff]
    exact Or.inr ⟨hlog_neg, by linarith⟩
  have hne : trueScoreAlpha α (ehypoShapeMLE α x) x 0 ≠
      paperScoreAlpha α (ehypoShapeMLE α x) x 0 := by
    rw [witness_trueScoreAlpha_eval, witness_paperScoreAlpha_eval]
    have he1_pos : 0 < Real.exp 1 - 1 := witness_exp_bounds.1
    have hdiff1 : (Real.exp 1 - 2) / (Real.exp 1 - 1) < (Real.exp 1 + 2) / (Real.exp 1 - 1) :=
      div_lt_div_of_pos_right (by linarith) he1_pos
    have hnum2 : 2 < 4 * Real.exp 1 ^ 2 - Real.exp 1 - 2 := by
      have hgt := Real.exp_one_gt_d9
      nlinarith
    have hdiff2 : 2 / (Real.exp 1 - 1) ^ 2 <
        (4 * Real.exp 1 ^ 2 - Real.exp 1 - 2) / (Real.exp 1 - 1) ^ 2 :=
      div_lt_div_of_pos_right hnum2 (sq_pos_of_pos he1_pos)
    have hmul : (ehypoShapeMLE α x - 1) * (2 / (Real.exp 1 - 1) ^ 2) <
        (ehypoShapeMLE α x - 1) *
          ((4 * Real.exp 1 ^ 2 - Real.exp 1 - 2) / (Real.exp 1 - 1) ^ 2) :=
      mul_lt_mul_of_pos_left hdiff2 (sub_pos.mpr hmle_gt_one)
    linarith
  exact ⟨α, x, 0, witness_alpha_pos, witness_alpha_inj, witness_x_pos, hne⟩

end RateScore

/-! ### 4. Two-Stage (`Fin 2`) Specialization in Subsection 5.1 -/

section Fin2Specialization

/-- Closed-form sample likelihood `ehypoLikelihood α k x` for a two-stage (`n = 2`) exponentiated
hypoexponential model with distinct positive rates `α 0 ≠ α 1` and `k > 0`. -/
theorem ehypoLikelihood_fin2 {κ : Type*} [Fintype κ] {α : Fin 2 → ℝ} (hα₀ : 0 < α 0)
    (hα₁ : 0 < α 1) (hne : α 0 ≠ α 1) {k : ℝ} (hk : 0 < k) {x : κ → ℝ} (hx : ∀ j, 0 < x j) :
    ehypoLikelihood α k x =
      ∏ j, k *
        (Real.exp (-x j * α 1) * α 0 * α 1 / (α 0 - α 1) +
          Real.exp (-x j * α 0) * α 0 * α 1 / (α 1 - α 0)) *
        (1 - Real.exp (-x j * α 1) * α 0 / (α 0 - α 1) -
          Real.exp (-x j * α 0) * α 1 / (α 1 - α 0)) ^ (k - 1) := by
  have hα : ∀ i : Fin 2, 0 < α i := Fin.forall_fin_two.mpr ⟨hα₀, hα₁⟩
  have hinj : Function.Injective α := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  obtain ⟨hc0, hc1⟩ := hypoexpCoeff_fin2 α
  have hsub01 : α 0 - α 1 ≠ 0 := sub_ne_zero.mpr hne
  have hsub10 : α 1 - α 0 ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [ehypoLikelihood_apply]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [ehypoPDFReal_eq_sum_hypoexpCoeff hα hinj hk (hx j),
    Fin.sum_univ_two, Fin.sum_univ_two, hc0, hc1]
  have hpdf_eq :
      (α 1 / (α 1 - α 0)) * (α 0 * Real.exp (-α 0 * x j)) +
        (α 0 / (α 0 - α 1)) * (α 1 * Real.exp (-α 1 * x j)) =
      Real.exp (-x j * α 1) * α 0 * α 1 / (α 0 - α 1) +
        Real.exp (-x j * α 0) * α 0 * α 1 / (α 1 - α 0) := by
    rw [show -α 0 * x j = -x j * α 0 by ring, show -α 1 * x j = -x j * α 1 by ring]
    ring
  have hcdf_eq :
      (α 1 / (α 1 - α 0)) * (1 - Real.exp (-α 0 * x j)) +
        (α 0 / (α 0 - α 1)) * (1 - Real.exp (-α 1 * x j)) =
      1 - Real.exp (-x j * α 1) * α 0 / (α 0 - α 1) -
        Real.exp (-x j * α 0) * α 1 / (α 1 - α 0) := by
    rw [show -α 0 * x j = -x j * α 0 by ring, show -α 1 * x j = -x j * α 1 by ring]
    field_simp [hsub01, hsub10]
    ring
  rw [hpdf_eq, hcdf_eq]

/-- Factored two-stage (`n = 2`) likelihood formula separating `k ^ Fintype.card κ`, the density
product, and the `(k - 1)`-power CDF product. -/
theorem ehypoLikelihood_fin2_eq_pow_mul_prod {κ : Type*} [Fintype κ] {α : Fin 2 → ℝ}
    (hα₀ : 0 < α 0) (hα₁ : 0 < α 1) (hne : α 0 ≠ α 1) {k : ℝ} (hk : 0 < k) {x : κ → ℝ}
    (hx : ∀ j, 0 < x j) :
    ehypoLikelihood α k x =
      k ^ Fintype.card κ *
        (∏ j, (Real.exp (-x j * α 1) * α 0 * α 1 / (α 0 - α 1) +
          Real.exp (-x j * α 0) * α 0 * α 1 / (α 1 - α 0))) *
        (∏ j, (1 - Real.exp (-x j * α 1) * α 0 / (α 0 - α 1) -
          Real.exp (-x j * α 0) * α 1 / (α 1 - α 0)) ^ (k - 1)) := by
  rw [ehypoLikelihood_fin2 hα₀ hα₁ hne hk hx, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ]

/-- The two-stage (`n = 2`) likelihood display printed in Subsection 5.1 of `EHYPO.tex`, which
writes `-` in place of `+` between the two density fractions in the first factor. -/
def paperLikelihoodFin2 {κ : Type*} [Fintype κ] (α : Fin 2 → ℝ) (k : ℝ) (x : κ → ℝ) : ℝ :=
  ∏ j, k *
    (Real.exp (-x j * α 1) * α 0 * α 1 / (α 0 - α 1) -
      Real.exp (-x j * α 0) * α 0 * α 1 / (α 1 - α 0)) *
    (1 - Real.exp (-x j * α 1) * α 0 / (α 0 - α 1) -
      Real.exp (-x j * α 0) * α 1 / (α 1 - α 0)) ^ (k - 1)

/-- Definitional expansion of `Papers.arxiv_2308_01209.paperLikelihoodFin2`. -/
theorem paperLikelihoodFin2_def {κ : Type*} [Fintype κ] (α : Fin 2 → ℝ) (k : ℝ) (x : κ → ℝ) :
    paperLikelihoodFin2 α k x =
      ∏ j, k *
        (Real.exp (-x j * α 1) * α 0 * α 1 / (α 0 - α 1) -
          Real.exp (-x j * α 0) * α 0 * α 1 / (α 1 - α 0)) *
        (1 - Real.exp (-x j * α 1) * α 0 / (α 0 - α 1) -
          Real.exp (-x j * α 0) * α 1 / (α 1 - α 0)) ^ (k - 1) :=
  (rfl)

/-- Pointwise evaluation of `Papers.arxiv_2308_01209.paperLikelihoodFin2`. -/
@[simp, grind =]
theorem paperLikelihoodFin2_apply {κ : Type*} [Fintype κ] (α : Fin 2 → ℝ) (k : ℝ) (x : κ → ℝ) :
    paperLikelihoodFin2 α k x =
      ∏ j, k *
        (Real.exp (-x j * α 1) * α 0 * α 1 / (α 0 - α 1) -
          Real.exp (-x j * α 0) * α 0 * α 1 / (α 1 - α 0)) *
        (1 - Real.exp (-x j * α 1) * α 0 / (α 0 - α 1) -
          Real.exp (-x j * α 0) * α 1 / (α 1 - α 0)) ^ (k - 1) :=
  (rfl)

/-- Counterexample showing `paperLikelihoodFin2` takes a strictly negative value on a positive
sample with `α = ![1, 2]`, `x = ![1]`, and `k = 1`, whereas `ehypoLikelihood` is strictly
positive. -/
theorem exists_ehypoLikelihood_pos_and_paperLikelihoodFin2_neg :
    ∃ (α : Fin 2 → ℝ) (x : Fin 1 → ℝ) (k : ℝ),
      (∀ i, 0 < α i) ∧ Function.Injective α ∧ (∀ j, 0 < x j) ∧ 0 < k ∧
        0 < ehypoLikelihood α k x ∧ paperLikelihoodFin2 α k x < 0 := by
  let α : Fin 2 → ℝ := ![1, 2]
  let x : Fin 1 → ℝ := ![1]
  have hpos : 0 < ehypoLikelihood α 1 x :=
    ehypoLikelihood_pos witness_alpha_pos zero_lt_one witness_x_pos
  have hneg : paperLikelihoodFin2 α 1 x < 0 := by
    rw [paperLikelihoodFin2_apply, Fin.prod_univ_one]
    simp only [α, x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sub_self, Real.rpow_zero, mul_one, one_mul]
    have hval : Real.exp (-1 * 2) * 2 / (1 - 2) - Real.exp (-1) * 2 / (2 - 1) =
        -2 * Real.exp (-1 * 2) - 2 * Real.exp (-1) := by ring
    rw [hval]
    linarith [Real.exp_pos (-1 * 2), Real.exp_pos (-1)]
  exact ⟨α, x, 1, witness_alpha_pos, witness_alpha_inj, witness_x_pos, zero_lt_one, hpos, hneg⟩

end Fin2Specialization

end Papers.arxiv_2308_01209
