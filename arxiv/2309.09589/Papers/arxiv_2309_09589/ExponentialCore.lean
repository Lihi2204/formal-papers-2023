module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin F. Maier, "Maximum-likelihood fits
   of piece-wise Pareto distributions with finite and non-zero core", arXiv:2309.09589 (v1),
   https://arxiv.org/abs/2309.09589. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import TauCeti.Probability.Quantile
public import Papers.arxiv_2309_09589.PiecewisePareto

/-!
# Exponential Core (`exp-Pareto`) and Forced Exponential Core ($\beta = \alpha$)

Formalizes the exponential-core piece-wise Pareto distribution (`exp-Pareto`), its general
maximum-likelihood equations and profile-likelihood reduction (`Section 3.2.1`, Eqs. (24)–(33)),
the forced `exp-Pareto` special case $\beta = \alpha$ (`Section 3.2.2`, Eqs. (34)–(38)), and its
first two moments, cumulative distribution function, and quantile function (`Appendix B`,
Eqs. (52)–(55)) from Benjamin F. Maier, *Maximum-likelihood fits of piece-wise Pareto
distributions with finite and non-zero core* (`arXiv:2309.09589v1`).

## Main declarations

* `Papers.arxiv_2309_09589.expCore`, `expParetoPDFReal`, `expParetoMeasure`: exponential core
  kernel $\gamma(x, x_{\min}, \beta) = \exp(-\beta(x/x_{\min} - 1))$, PDF, and probability
  measure (`Eq. (23)`, `normalizationConst_expCore`, `isProbabilityMeasure_expParetoMeasure`).
* `Papers.arxiv_2309_09589.expParetoLogLikelihood_eq`,
  `hasDerivAt_expParetoLogLikelihood_alpha`, `expParetoAlphaHat1`,
  `hasDerivAt_expParetoLogLikelihood_beta`, `hasDerivAt_expParetoLogLikelihood_xm`,
  `expParetoAlphaHat2`, `expParetoXmHat`, `expParetoZOfBeta`: general `exp-Pareto` log-likelihood,
  score equations, and profile reduction (`Eqs. (25)–(33)`).
* `Papers.arxiv_2309_09589.normalizationConst_forcedExpCore`,
  `hasDerivAt_forcedExpParetoPDFReal_xm`, `hasDerivAt_forcedExpParetoLogLikelihood_alpha`,
  `hasDerivAt_forcedExpParetoLogLikelihood_xm`, `forcedExpParetoAlphaHat`: forced `exp-Pareto`
  ($\beta = \alpha$) $C^1$ threshold smoothness, score equations, repaired estimator, and
  `forcedExpPareto_alphaHat_typo_counterexample` (`Eqs. (34)–(38)`).
* `Papers.arxiv_2309_09589.integral_id_expParetoMeasure`,
  `integral_sq_expParetoMeasure`, `expParetoCDF`, `expParetoInvCDF`,
  `quantile_expParetoMeasure_eq`: first two moments, exact CDF, repaired quantile inverse, and
  `expPareto_invCDF_swapped_branch_counterexample` (`Appendix B`, `Eqs. (52)–(55)`).

## Source correspondence

* `main.tex` lines 349–484 (`Section 3.2`, Eqs. (23)–(38)) and
  lines 886–925 (`Appendix B`, Eqs. (52)–(55)).

## Formalization Notes

* Line 477 omits $x_{\min}$ in the denominator of $\hat{\alpha}$ for $\beta = \alpha$; repaired in
  `forcedExpParetoAlphaHat` and witnessed by `forcedExpPareto_alphaHat_typo_counterexample`.
* Eq. (53) (line 894) writes $y^2$ instead of $x_{\min}^2$; repaired in
  `integral_sq_expParetoMeasure`.
* Eq. (55) (lines 913–921) swaps the two quantile branches; repaired in `expParetoInvCDF` and
  witnessed by `expPareto_invCDF_swapped_branch_counterexample`.
-/

public section

open scoped ENNReal NNReal BigOperators Topology
open MeasureTheory Real Set Filter

namespace Papers.arxiv_2309_09589

/-! ### Exponential core kernel, normalization, PDF, and probability measure -/

/-- Exponential core kernel $\gamma(x, x_{\min}, \beta) = \exp(-\beta(x/x_{\min} - 1))$
(Section 3.2.1 of `arXiv:2309.09589v1`). -/
noncomputable def expCore (x xm β : ℝ) : ℝ :=
  Real.exp (-β * (x / xm - 1))

lemma expCore_def (x xm β : ℝ) :
    expCore x xm β = Real.exp (-β * (x / xm - 1)) := by
  rw [expCore]

@[simp]
lemma expCore_pos (x xm β : ℝ) : 0 < expCore x xm β := by
  rw [expCore_def]
  exact Real.exp_pos _

@[simp]
lemma expCore_nonneg (x xm β : ℝ) : 0 ≤ expCore x xm β :=
  le_of_lt (expCore_pos x xm β)

@[simp]
lemma expCore_self {xm β : ℝ} (hxm : xm ≠ 0) : expCore xm xm β = 1 := by
  rw [expCore_def, div_self hxm]
  simp

/-- Real-valued `exp-Pareto` probability density function (`Eq. (23)` of `arXiv:2309.09589v1`). -/
noncomputable def expParetoPDFReal (α xm β x : ℝ) : ℝ :=
  piecewiseParetoPDFReal expCore α xm β x

lemma expParetoPDFReal_def (α xm β x : ℝ) :
    expParetoPDFReal α xm β x = piecewiseParetoPDFReal expCore α xm β x := by
  rw [expParetoPDFReal]

/-- Canonical `Measure ℝ` for the `exp-Pareto` distribution (`Section 3.2.1`). -/
noncomputable def expParetoMeasure (α xm β : ℝ) : Measure ℝ :=
  piecewiseParetoMeasure expCore α xm β

lemma expParetoMeasure_def (α xm β : ℝ) :
    expParetoMeasure α xm β = piecewiseParetoMeasure expCore α xm β := by
  rw [expParetoMeasure]

private lemma exp_sub_one_ne_zero {β : ℝ} (hβ : β ≠ 0) : Real.exp β - 1 ≠ 0 := by
  rcases lt_or_gt_of_ne hβ with hlt | hgt
  · exact ne_of_lt (sub_lt_zero.mpr (Real.exp_lt_one_iff.mpr hlt))
  · exact ne_of_gt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hgt))

private lemma beta_div_exp_sub_one_pos {β : ℝ} (hβ : β ≠ 0) :
    0 < β / (Real.exp β - 1) := by
  rcases lt_or_gt_of_ne hβ with hlt | hgt
  · exact div_pos_of_neg_of_neg hlt (sub_lt_zero.mpr (Real.exp_lt_one_iff.mpr hlt))
  · exact div_pos hgt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hgt))

private lemma exp_sub_one_sub_beta_pos {β : ℝ} (hβ : β ≠ 0) :
    0 < Real.exp β - 1 - β := by
  linarith [Real.add_one_lt_exp hβ]

private lemma expPareto_denom_ne_zero {α β : ℝ} (hα : 1 < α) (hβ : β ≠ 0) :
    (α - 1) * (Real.exp β - 1) + β ≠ 0 := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  rcases lt_or_gt_of_ne hβ with hlt | hgt
  · have hmul : (α - 1) * (Real.exp β - 1) < 0 :=
      mul_neg_of_pos_of_neg hα1 (sub_lt_zero.mpr (Real.exp_lt_one_iff.mpr hlt))
    linarith
  · have hmul : 0 < (α - 1) * (Real.exp β - 1) :=
      mul_pos hα1 (sub_pos.mpr (Real.one_lt_exp_iff.mpr hgt))
    linarith

private lemma beta_div_expPareto_denom_pos {α β : ℝ} (hα : 1 < α) (hβ : β ≠ 0) :
    0 < β / ((α - 1) * (Real.exp β - 1) + β) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  rcases lt_or_gt_of_ne hβ with hlt | hgt
  · have he : Real.exp β - 1 < 0 := sub_lt_zero.mpr (Real.exp_lt_one_iff.mpr hlt)
    exact div_pos_of_neg_of_neg hlt (by nlinarith)
  · have he : 0 < Real.exp β - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hgt)
    exact div_pos hgt (by nlinarith)

private lemma beta_div_expPareto_denom_lt_one {α β : ℝ} (hα : 1 < α) (hβ : β ≠ 0) :
    β / ((α - 1) * (Real.exp β - 1) + β) < 1 := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  rcases lt_or_gt_of_ne hβ with hlt | hgt
  · have he : Real.exp β - 1 < 0 := sub_lt_zero.mpr (Real.exp_lt_one_iff.mpr hlt)
    have hden : (α - 1) * (Real.exp β - 1) + β < 0 := by nlinarith
    rw [div_lt_one_of_neg hden]
    nlinarith
  · have he : 0 < Real.exp β - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hgt)
    have hden : 0 < (α - 1) * (Real.exp β - 1) + β := by nlinarith
    rw [div_lt_one hden]
    nlinarith

private lemma hasDerivAt_expCore_x (xm β x : ℝ) :
    HasDerivAt (fun t ↦ expCore t xm β) (expCore x xm β * (-β / xm)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -β * (t / xm - 1)) (-β / xm) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t / xm - 1) (1 / xm) x :=
      ((hasDerivAt_id' x).div_const xm).sub_const 1
    exact (h1.const_mul (-β)).congr_deriv (by ring)
  simpa [expCore_def] using hlin.exp

private lemma hasDerivAt_expCore_prim {xm β : ℝ} (hxm : xm ≠ 0) (hβ : β ≠ 0) (x : ℝ) :
    HasDerivAt (fun t ↦ -(xm / β) * expCore t xm β) (expCore x xm β) x := by
  refine ((hasDerivAt_expCore_x xm β x).const_mul (-(xm / β))).congr_deriv ?_
  field_simp [hxm, hβ]

private lemma intervalIntegral_expCore {a b xm β : ℝ} (hxm : xm ≠ 0) (hβ : β ≠ 0) :
    ∫ x in a..b, expCore x xm β =
      (xm / β) * (expCore a xm β - expCore b xm β) := by
  have hcont : Continuous (fun x ↦ expCore x xm β) := by
    unfold expCore
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_expCore_prim hxm hβ x) (hcont.intervalIntegrable a b)]
  ring

/-- Normalization constant for the general `exp-Pareto` distribution (`Eq. (24)` of
`arXiv:2309.09589v1`):
$C = \frac{\beta(\alpha - 1)}{x_{\min}((\alpha - 1)(e^\beta - 1) + \beta)}$. -/
theorem normalizationConst_expCore {α xm β : ℝ}
    (hα : 1 < α) (hxm : xm ≠ 0) (hβ : β ≠ 0) :
    normalizationConst expCore α xm β =
      (β * (α - 1)) / (xm * ((α - 1) * (Real.exp β - 1) + β)) := by
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα)
  rw [normalizationConst_def, intervalIntegral_expCore hxm hβ, expCore_def, expCore_self hxm]
  simp only [zero_div, zero_sub, mul_neg, neg_neg, mul_one]
  have hsum : xm / (α - 1) + (xm / β) * (Real.exp β - 1) =
      (xm * ((α - 1) * (Real.exp β - 1) + β)) / (β * (α - 1)) := by
    field_simp [hα1, hxm, hβ]
    ring
  rw [hsum, inv_div]

/-- Positivity of the `exp-Pareto` normalization constant for $\alpha > 1$, $x_{\min} > 0$,
and $\beta \ne 0$. -/
theorem normalizationConst_expCore_pos {α xm β : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) (hβ : β ≠ 0) :
    0 < normalizationConst expCore α xm β := by
  rw [normalizationConst_expCore hα (ne_of_gt hxm) hβ]
  have heq : (β * (α - 1)) / (xm * ((α - 1) * (Real.exp β - 1) + β)) =
      (β / ((α - 1) * (Real.exp β - 1) + β)) * ((α - 1) / xm) := by
    field_simp [ne_of_gt hxm, expPareto_denom_ne_zero hα hβ]
  rw [heq]
  exact mul_pos (beta_div_expPareto_denom_pos hα hβ) (div_pos (sub_pos.mpr hα) hxm)

/-- `expParetoMeasure` is a probability measure for $\alpha > 1$, $x_{\min} > 0$,
and $\beta \ne 0$. -/
theorem isProbabilityMeasure_expParetoMeasure {α xm β : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) (hβ : β ≠ 0) :
    IsProbabilityMeasure (expParetoMeasure α xm β) := by
  rw [expParetoMeasure_def]
  have hcont : Continuous (fun x ↦ expCore x xm β) := by
    unfold expCore
    fun_prop
  have hC : 0 < normalizationConst expCore α xm β := normalizationConst_expCore_pos hα hxm hβ
  have hden : 0 < xm / (α - 1) + ∫ x in (0 : ℝ)..xm, expCore x xm β := by
    rw [normalizationConst_def] at hC
    exact inv_pos.mp hC
  exact isProbabilityMeasure_piecewiseParetoMeasure hα hxm (hcont.intervalIntegrable 0 xm)
    (fun x _ ↦ expCore_nonneg x xm β) hden

/-! ### General `exp-Pareto` log-likelihood and MLE estimators (`Eqs. (25)–(33)`) -/

section GeneralMLE

variable {ι : Type*} [Fintype ι]

/-- Simplified log-likelihood for the general `exp-Pareto` model (`Eq. (25)` of
`arXiv:2309.09589v1`):
$\ln \mathcal{L} = n \ln C - \alpha n_\Lambda \langle \ln(x/x_{\min}) \rangle_\Lambda
- \beta n_S (\langle x \rangle_S / x_{\min} - 1)$. -/
theorem expParetoLogLikelihood_eq {α xm β : ℝ} {x : ι → ℝ} (hxm : xm ≠ 0) :
    piecewiseParetoLogLikelihood expCore α xm β x =
      (Fintype.card ι : ℝ) * Real.log (normalizationConst expCore α xm β) -
        α * ((tailSet x xm).card : ℝ) *
          sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x -
        β * ((coreSet x xm).card : ℝ) *
          (sampleMean (coreSet x xm) id x / xm - 1) := by
  rw [piecewiseParetoLogLikelihood_def]
  have hcore : ((coreSet x xm).card : ℝ) *
      sampleMean (coreSet x xm) (fun t ↦ Real.log (expCore t xm β)) x =
      -(β * ((coreSet x xm).card : ℝ) * (sampleMean (coreSet x xm) id x / xm - 1)) := by
    by_cases hS : (coreSet x xm).Nonempty
    · rw [card_mul_sampleMean hS, sampleMean_def]
      have hsum : ∑ i ∈ coreSet x xm, Real.log (expCore (x i) xm β) =
          ∑ i ∈ coreSet x xm, (-β * (x i / xm - 1)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [expCore_def, Real.log_exp]
      rw [hsum, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_div,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : ((coreSet x xm).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hS)
      change -β * ((∑ i ∈ coreSet x xm, x i) / xm - ((coreSet x xm).card : ℝ)) =
        -(β * ((coreSet x xm).card : ℝ) * ((∑ i ∈ coreSet x xm, x i) /
          ((coreSet x xm).card : ℝ) / xm - 1))
      field_simp [hxm, hcard]
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      simp [hS]
  rw [hcore]
  ring

private lemma hasDerivAt_normalizationConst_alpha {α xm β : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) (hβ : β ≠ 0) :
    HasDerivAt (fun a ↦ normalizationConst expCore a xm β)
      ((β * xm * ((α - 1) * (Real.exp β - 1) + β) -
        β * (α - 1) * (xm * (Real.exp β - 1))) /
        (xm * ((α - 1) * (Real.exp β - 1) + β)) ^ 2) α := by
  have hnum : HasDerivAt (fun a : ℝ ↦ β * (a - 1)) β α :=
    (((hasDerivAt_id' α).sub_const 1).const_mul β).congr_deriv (by ring)
  have hden : HasDerivAt (fun a : ℝ ↦ xm * ((a - 1) * (Real.exp β - 1) + β))
      (xm * (Real.exp β - 1)) α :=
    (((((hasDerivAt_id' α).sub_const 1).mul_const (Real.exp β - 1)).add_const β).const_mul
      xm).congr_deriv (by ring)
  have hden0 : xm * ((α - 1) * (Real.exp β - 1) + β) ≠ 0 :=
    mul_ne_zero (ne_of_gt hxm) (expPareto_denom_ne_zero hα hβ)
  have hev : (fun a ↦ normalizationConst expCore a xm β) =ᶠ[𝓝 α]
      (fun a ↦ (β * (a - 1)) / (xm * ((a - 1) * (Real.exp β - 1) + β))) := by
    filter_upwards [eventually_gt_nhds hα] with a ha
    exact normalizationConst_expCore ha (ne_of_gt hxm) hβ
  refine ((hnum.div hden hden0).congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- Partial derivative of the `exp-Pareto` log-likelihood with respect to $\alpha$
(`Eq. (26)` of `arXiv:2309.09589v1`). -/
theorem hasDerivAt_expParetoLogLikelihood_alpha {α xm β : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) (hβ : β ≠ 0) (x : ι → ℝ) :
    HasDerivAt (fun a ↦ piecewiseParetoLogLikelihood expCore a xm β x)
      ((Fintype.card ι : ℝ) / (α - 1) -
        ((Fintype.card ι : ℝ) * (Real.exp β - 1)) / ((α - 1) * (Real.exp β - 1) + β) -
        ((tailSet x xm).card : ℝ) *
          sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x) α := by
  have hC_pos : 0 < normalizationConst expCore α xm β := normalizationConst_expCore_pos hα hxm hβ
  have hlogC : HasDerivAt (fun a ↦ Real.log (normalizationConst expCore a xm β))
      (1 / (α - 1) - (Real.exp β - 1) / ((α - 1) * (Real.exp β - 1) + β)) α := by
    refine ((hasDerivAt_normalizationConst_alpha hα hxm hβ).log (ne_of_gt hC_pos)).congr_deriv ?_
    rw [normalizationConst_expCore hα (ne_of_gt hxm) hβ]
    have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα)
    have hden : (α - 1) * (Real.exp β - 1) + β ≠ 0 := expPareto_denom_ne_zero hα hβ
    field_simp [hα1, ne_of_gt hxm, hβ, hden]
  set cΛ := ((tailSet x xm).card : ℝ) *
    sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x
  set cS := β * ((coreSet x xm).card : ℝ) * (sampleMean (coreSet x xm) id x / xm - 1)
  have hlin : HasDerivAt (fun a : ℝ ↦ a * cΛ) cΛ α := by
    simpa using (hasDerivAt_id α).mul_const cΛ
  have hfn : (fun a ↦ piecewiseParetoLogLikelihood expCore a xm β x) =
      (fun a ↦ (Fintype.card ι : ℝ) * Real.log (normalizationConst expCore a xm β) -
        a * cΛ - cS) := by
    ext a
    rw [expParetoLogLikelihood_eq (ne_of_gt hxm)]
    dsimp only [cΛ, cS]
    ring
  rw [hfn]
  exact (((hlogC.const_mul (Fintype.card ι : ℝ)).sub hlin).sub_const cS).congr_deriv (by ring)

private lemma hasDerivAt_normalizationConst_beta {α xm β : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) (hβ : β ≠ 0) :
    HasDerivAt (fun b ↦ normalizationConst expCore α xm b)
      ((-((α - 1) ^ 2 * xm * (Real.exp β * (β - 1) + 1))) /
        (xm * ((α - 1) * (Real.exp β - 1) + β)) ^ 2) β := by
  have hnum : HasDerivAt (fun b : ℝ ↦ b * (α - 1)) (α - 1) β := by
    simpa using (hasDerivAt_id β).mul_const (α - 1)
  have hden : HasDerivAt (fun b : ℝ ↦ xm * ((α - 1) * (Real.exp b - 1) + b))
      (xm * ((α - 1) * Real.exp β + 1)) β :=
    ((((Real.hasDerivAt_exp β).sub_const 1).const_mul (α - 1)).add (hasDerivAt_id β) |>.const_mul
      xm).congr_deriv (by ring)
  have hden0 : xm * ((α - 1) * (Real.exp β - 1) + β) ≠ 0 :=
    mul_ne_zero (ne_of_gt hxm) (expPareto_denom_ne_zero hα hβ)
  have hev : (fun b ↦ normalizationConst expCore α xm b) =ᶠ[𝓝 β]
      (fun b ↦ (b * (α - 1)) / (xm * ((α - 1) * (Real.exp b - 1) + b))) := by
    filter_upwards [eventually_ne_nhds hβ] with b hb
    exact normalizationConst_expCore hα (ne_of_gt hxm) hb
  refine ((hnum.div hden hden0).congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- Partial derivative of the `exp-Pareto` log-likelihood with respect to $\beta$
(`Eq. (28)`, `\label{eq:genexp-dLdb}` of `arXiv:2309.09589v1`). -/
theorem hasDerivAt_expParetoLogLikelihood_beta {α xm β : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) (hβ : β ≠ 0) (x : ι → ℝ) :
    HasDerivAt (fun b ↦ piecewiseParetoLogLikelihood expCore α xm b x)
      (-(((α - 1) * (Real.exp β * (β - 1) + 1) * (Fintype.card ι : ℝ)) /
          (β * ((α - 1) * Real.exp β - α + β + 1))) -
        ((coreSet x xm).card : ℝ) * (sampleMean (coreSet x xm) id x / xm - 1)) β := by
  have hC_pos : 0 < normalizationConst expCore α xm β := normalizationConst_expCore_pos hα hxm hβ
  have hlogC : HasDerivAt (fun b ↦ Real.log (normalizationConst expCore α xm b))
      (-(((α - 1) * (Real.exp β * (β - 1) + 1)) /
        (β * ((α - 1) * Real.exp β - α + β + 1)))) β := by
    refine ((hasDerivAt_normalizationConst_beta hα hxm hβ).log (ne_of_gt hC_pos)).congr_deriv ?_
    rw [normalizationConst_expCore hα (ne_of_gt hxm) hβ]
    have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα)
    have hden : (α - 1) * (Real.exp β - 1) + β ≠ 0 := expPareto_denom_ne_zero hα hβ
    have hden' : (α - 1) * Real.exp β - α + β + 1 = (α - 1) * (Real.exp β - 1) + β := by ring
    rw [hden']
    field_simp [hα1, ne_of_gt hxm, hβ, hden]
  set cΛ := α * ((tailSet x xm).card : ℝ) *
    sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x
  set cS := ((coreSet x xm).card : ℝ) * (sampleMean (coreSet x xm) id x / xm - 1)
  have hlin : HasDerivAt (fun b : ℝ ↦ b * cS) cS β := by
    simpa using (hasDerivAt_id β).mul_const cS
  have hfn : (fun b ↦ piecewiseParetoLogLikelihood expCore α xm b x) =
      (fun b ↦ (Fintype.card ι : ℝ) * Real.log (normalizationConst expCore α xm b) -
        cΛ - b * cS) := by
    ext b
    rw [expParetoLogLikelihood_eq (ne_of_gt hxm)]
    dsimp only [cΛ, cS]
    ring
  rw [hfn]
  exact (((hlogC.const_mul (Fintype.card ι : ℝ)).sub_const cΛ).sub hlin).congr_deriv (by ring)

/-- Partial derivative of the `exp-Pareto` log-likelihood with respect to $x_{\min}$ on any
interval $(a, b)$ where the threshold sets $(\Lambda, S)$ remain constant
(`Eq. (29)`, `\label{eq:genexp-dLdxm}` of `arXiv:2309.09589v1`). -/
theorem hasDerivAt_expParetoLogLikelihood_xm {α xm β a b : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) (hβ : β ≠ 0) {x : ι → ℝ}
    (hcover : ∀ i, x i ≤ a ∨ b ≤ x i) (ha : a < xm) (hb : xm < b) :
    HasDerivAt (fun m ↦ piecewiseParetoLogLikelihood expCore α m β x)
      ((-(Fintype.card ι : ℝ) * xm +
        ((tailSet x xm).card : ℝ) * xm * α +
        ((coreSet x xm).card : ℝ) * sampleMean (coreSet x xm) id x * β) / xm ^ 2) xm := by
  set C₀ := (β * (α - 1)) / ((α - 1) * (Real.exp β - 1) + β)
  have hC₀_pos : 0 < C₀ := by
    have heq : C₀ = (β / ((α - 1) * (Real.exp β - 1) + β)) * (α - 1) := by
      dsimp only [C₀]
      ring
    rw [heq]
    exact mul_pos (beta_div_expPareto_denom_pos hα hβ) (sub_pos.mpr hα)
  have hlogC : HasDerivAt (fun m : ℝ ↦ Real.log (C₀ / m)) (-1 / xm) xm := by
    have hdiv : HasDerivAt (fun m : ℝ ↦ C₀ / m) (-C₀ / xm ^ 2) xm :=
      ((hasDerivAt_const xm C₀).div (hasDerivAt_id' xm) (ne_of_gt hxm)).congr_deriv (by ring)
    refine (hdiv.log (ne_of_gt (div_pos hC₀_pos hxm))).congr_deriv ?_
    field_simp [ne_of_gt hC₀_pos, ne_of_gt hxm]
  have htail_deriv : HasDerivAt
      (fun m : ℝ ↦ α * ((tailSet x xm).card : ℝ) *
        (sampleMean (tailSet x xm) Real.log x - Real.log m))
      (-α * ((tailSet x xm).card : ℝ) / xm) xm := by
    have h1 := ((hasDerivAt_const xm (sampleMean (tailSet x xm) Real.log x)).sub
      (Real.hasDerivAt_log (ne_of_gt hxm))).const_mul (α * ((tailSet x xm).card : ℝ))
    exact h1.congr_deriv (by ring)
  have hcore_deriv : HasDerivAt
      (fun m : ℝ ↦ β * ((coreSet x xm).card : ℝ) * (sampleMean (coreSet x xm) id x / m - 1))
      (-(β * ((coreSet x xm).card : ℝ) * sampleMean (coreSet x xm) id x / xm ^ 2)) xm := by
    have hdiv : HasDerivAt (fun m : ℝ ↦ sampleMean (coreSet x xm) id x / m)
        (-sampleMean (coreSet x xm) id x / xm ^ 2) xm :=
      ((hasDerivAt_const xm (sampleMean (coreSet x xm) id x)).div
        (hasDerivAt_id' xm) (ne_of_gt hxm)).congr_deriv (by ring)
    exact ((hdiv.sub_const 1).const_mul (β * ((coreSet x xm).card : ℝ))).congr_deriv (by ring)
  have hcomb := ((hlogC.const_mul (Fintype.card ι : ℝ)).sub htail_deriv).sub hcore_deriv
  have hev : (fun m ↦ piecewiseParetoLogLikelihood expCore α m β x) =ᶠ[𝓝 xm]
      (fun m ↦ (Fintype.card ι : ℝ) * Real.log (C₀ / m) -
        α * ((tailSet x xm).card : ℝ) *
          (sampleMean (tailSet x xm) Real.log x - Real.log m) -
        β * ((coreSet x xm).card : ℝ) * (sampleMean (coreSet x xm) id x / m - 1)) := by
    have hmem : Ioo (max 0 a) b ∈ 𝓝 xm :=
      Ioo_mem_nhds (max_lt hxm ha) hb
    filter_upwards [hmem] with m hm
    have hm0 : 0 < m := lt_of_le_of_lt (le_max_left 0 a) hm.1
    have hma : a ≤ m := le_of_lt (lt_of_le_of_lt (le_max_right 0 a) hm.1)
    have htail_eq : tailSet x m = tailSet x xm :=
      (tailSet_eq_of_mem_Ico hcover hma hm.2).trans
        (tailSet_eq_of_mem_Ico hcover (le_of_lt ha) hb).symm
    have hcore_eq : coreSet x m = coreSet x xm :=
      (coreSet_eq_of_mem_Ico hcover hma hm.2).trans
        (coreSet_eq_of_mem_Ico hcover (le_of_lt ha) hb).symm
    rw [expParetoLogLikelihood_eq (ne_of_gt hm0), htail_eq, hcore_eq,
      normalizationConst_expCore hα (ne_of_gt hm0) hβ]
    have hC_eq : (β * (α - 1)) / (m * ((α - 1) * (Real.exp β - 1) + β)) = C₀ / m := by
      dsimp only [C₀]
      field_simp [ne_of_gt hm0, expPareto_denom_ne_zero hα hβ]
    rw [hC_eq]
    by_cases hΛ : (tailSet x xm).Nonempty
    · rw [← htail_eq, sampleMean_log_div_eq_sub_log (htail_eq ▸ hΛ) hm0, htail_eq]
    · rw [Finset.not_nonempty_iff_eq_empty] at hΛ
      simp [hΛ]
  refine (hcomb.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [ne_of_gt hxm]
  ring

end GeneralMLE

/-- Profile MLE $\hat{\alpha}(\beta, x_{\min})$ for fixed $\beta$ and $x_{\min}$
(`Eq. (27)`, `\label{eq:genexp-hatalpha-1}` of `arXiv:2309.09589v1`). -/
noncomputable def expParetoAlphaHat1 (n nΛ LΛ β : ℝ) : ℝ :=
  1 - (β / (2 * (Real.exp β - 1))) *
    (1 - Real.sqrt (1 + (4 * n * (Real.exp β - 1)) / (β * nΛ * LΛ)))

lemma expParetoAlphaHat1_def (n nΛ LΛ β : ℝ) :
    expParetoAlphaHat1 n nΛ LΛ β =
      1 - (β / (2 * (Real.exp β - 1))) *
        (1 - Real.sqrt (1 + (4 * n * (Real.exp β - 1)) / (β * nΛ * LΛ))) := by
  rw [expParetoAlphaHat1]

private lemma expParetoAlphaHat1_disc_gt_one {n nΛ LΛ β : ℝ}
    (hn : 0 < n) (hnΛ : 0 < nΛ) (hL : 0 < LΛ) (hβ : β ≠ 0) :
    1 < 1 + (4 * n * (Real.exp β - 1)) / (β * nΛ * LΛ) := by
  have hr : 0 < β / (Real.exp β - 1) := beta_div_exp_sub_one_pos hβ
  have he : Real.exp β - 1 ≠ 0 := exp_sub_one_ne_zero hβ
  have heq : (4 * n * (Real.exp β - 1)) / (β * nΛ * LΛ) =
      (4 * n) / ((β / (Real.exp β - 1)) * nΛ * LΛ) := by
    field_simp [hβ, he, ne_of_gt hnΛ, ne_of_gt hL]
  rw [heq]
  linarith [div_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hn) (mul_pos (mul_pos hr hnΛ) hL)]

/-- For any $\beta \ne 0$ and $n, n_\Lambda, L_\Lambda > 0$, the first root
$\hat{\alpha}_1(\beta, x_{\min})$ satisfies $\hat{\alpha}_1 > 1$. -/
theorem one_lt_expParetoAlphaHat1 {n nΛ LΛ β : ℝ}
    (hn : 0 < n) (hnΛ : 0 < nΛ) (hL : 0 < LΛ) (hβ : β ≠ 0) :
    1 < expParetoAlphaHat1 n nΛ LΛ β := by
  have hdisc := expParetoAlphaHat1_disc_gt_one hn hnΛ hL hβ
  have hsqrt : 1 < Real.sqrt (1 + (4 * n * (Real.exp β - 1)) / (β * nΛ * LΛ)) := by
    have h1 : Real.sqrt 1 < Real.sqrt (1 + (4 * n * (Real.exp β - 1)) / (β * nΛ * LΛ)) :=
      Real.sqrt_lt_sqrt zero_le_one hdisc
    rwa [Real.sqrt_one] at h1
  have hr : 0 < β / (2 * (Real.exp β - 1)) := by
    have heq : β / (2 * (Real.exp β - 1)) = (1 / 2) * (β / (Real.exp β - 1)) := by
      field_simp [exp_sub_one_ne_zero hβ]
    rw [heq]
    exact mul_pos (by norm_num) (beta_div_exp_sub_one_pos hβ)
  rw [expParetoAlphaHat1_def]
  nlinarith

/-- The second quadratic root in `Eq. (27)` (with $+$ before the square root) lies strictly below
$1$ and is therefore outside the valid parameter domain $\alpha > 1$. -/
theorem expParetoAlphaHat1_second_root_lt_one {n nΛ LΛ β : ℝ}
    (hn : 0 < n) (hnΛ : 0 < nΛ) (hL : 0 < LΛ) (hβ : β ≠ 0) :
    1 - (β / (2 * (Real.exp β - 1))) *
      (1 + Real.sqrt (1 + (4 * n * (Real.exp β - 1)) / (β * nΛ * LΛ))) < 1 := by
  have hdisc := expParetoAlphaHat1_disc_gt_one hn hnΛ hL hβ
  have hsqrt : 0 < Real.sqrt (1 + (4 * n * (Real.exp β - 1)) / (β * nΛ * LΛ)) :=
    Real.sqrt_pos.mpr (by linarith)
  have hr : 0 < β / (2 * (Real.exp β - 1)) := by
    have heq : β / (2 * (Real.exp β - 1)) = (1 / 2) * (β / (Real.exp β - 1)) := by
      field_simp [exp_sub_one_ne_zero hβ]
    rw [heq]
    exact mul_pos (by norm_num) (beta_div_exp_sub_one_pos hβ)
  nlinarith

/-- $\hat{\alpha}_1(\beta, x_{\min})$ solves the $\alpha$-score equation
$\partial \ln \mathcal{L} / \partial \alpha = 0$ (`Eq. (26)`–`(27)`). -/
theorem expParetoAlphaHat1_stationarity {n nΛ LΛ β : ℝ}
    (hn : 0 < n) (hnΛ : 0 < nΛ) (hL : 0 < LΛ) (hβ : β ≠ 0) :
    let α := expParetoAlphaHat1 n nΛ LΛ β
    n / (α - 1) - (n * (Real.exp β - 1)) / ((α - 1) * (Real.exp β - 1) + β) - nΛ * LΛ = 0 := by
  intro α
  have hα : 1 < α := one_lt_expParetoAlphaHat1 hn hnΛ hL hβ
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα)
  have hden : (α - 1) * (Real.exp β - 1) + β ≠ 0 := expPareto_denom_ne_zero hα hβ
  have he : Real.exp β - 1 ≠ 0 := exp_sub_one_ne_zero hβ
  have hdisc : 0 ≤ 1 + (4 * n * (Real.exp β - 1)) / (β * nΛ * LΛ) :=
    le_of_lt (lt_trans zero_lt_one (expParetoAlphaHat1_disc_gt_one hn hnΛ hL hβ))
  have hquad : (α - 1) ^ 2 * (Real.exp β - 1) + β * (α - 1) - (n * β) / (nΛ * LΛ) = 0 := by
    have hα_sub : α - 1 = -(β / (2 * (Real.exp β - 1))) *
        (1 - Real.sqrt (1 + (4 * n * (Real.exp β - 1)) / (β * nΛ * LΛ))) := by
      rw [show α = expParetoAlphaHat1 n nΛ LΛ β from rfl, expParetoAlphaHat1_def]
      ring
    rw [hα_sub]
    have hsq : Real.sqrt (1 + (4 * n * (Real.exp β - 1)) / (β * nΛ * LΛ)) ^ 2 =
        1 + (4 * n * (Real.exp β - 1)) / (β * nΛ * LΛ) := Real.sq_sqrt hdisc
    have h1 : (-(β / (2 * (Real.exp β - 1))) *
          (1 - Real.sqrt (1 + (4 * n * (Real.exp β - 1)) / (β * nΛ * LΛ)))) ^ 2 *
          (Real.exp β - 1) +
        β * (-(β / (2 * (Real.exp β - 1))) *
          (1 - Real.sqrt (1 + (4 * n * (Real.exp β - 1)) / (β * nΛ * LΛ)))) =
        (β ^ 2 / (4 * (Real.exp β - 1))) *
          (Real.sqrt (1 + (4 * n * (Real.exp β - 1)) / (β * nΛ * LΛ)) ^ 2 - 1) := by
      field_simp [he]
      ring
    rw [h1, hsq]
    field_simp [hβ, he, ne_of_gt hnΛ, ne_of_gt hL]
    ring
  field_simp [hα1, hden]
  have hquad' : n * β - nΛ * LΛ * ((α - 1) ^ 2 * (Real.exp β - 1) + β * (α - 1)) = 0 := by
    have hclear : -(nΛ * LΛ *
        ((α - 1) ^ 2 * (Real.exp β - 1) + β * (α - 1) - n * β / (nΛ * LΛ))) =
        n * β - nΛ * LΛ * ((α - 1) ^ 2 * (Real.exp β - 1) + β * (α - 1)) := by
      field_simp [ne_of_gt hnΛ, ne_of_gt hL]
      ring
    rw [← hclear, hquad]
    ring
  linarith [show n * ((α - 1) * (Real.exp β - 1) + β) - n * (Real.exp β - 1) * (α - 1) -
      nΛ * LΛ * (α - 1) * ((α - 1) * (Real.exp β - 1) + β) =
      n * β - nΛ * LΛ * ((α - 1) ^ 2 * (Real.exp β - 1) + β * (α - 1)) by ring]

/-- Simultaneous stationarity estimator $\hat{\alpha}(\beta)$ from
$\partial \ln \mathcal{L} / \partial \beta = \partial \ln \mathcal{L} / \partial x_{\min} = 0$
(`Eq. (31)`, `\label{eq:genexp-hatalpha-2}` of `arXiv:2309.09589v1`). -/
noncomputable def expParetoAlphaHat2 (nΛ nS β : ℝ) : ℝ :=
  1 + (nS / nΛ) * (β / (Real.exp β - 1))

lemma expParetoAlphaHat2_def (nΛ nS β : ℝ) :
    expParetoAlphaHat2 nΛ nS β = 1 + (nS / nΛ) * (β / (Real.exp β - 1)) := by
  rw [expParetoAlphaHat2]

/-- Simultaneous stationarity estimator $\hat{x}_{\min}(\beta)$ (`Eq. (32)` of
`arXiv:2309.09589v1`). -/
noncomputable def expParetoXmHat (meanXS β : ℝ) : ℝ :=
  meanXS * (β / (1 - β / (Real.exp β - 1)))

lemma expParetoXmHat_def (meanXS β : ℝ) :
    expParetoXmHat meanXS β = meanXS * (β / (1 - β / (Real.exp β - 1))) := by
  rw [expParetoXmHat]

/-- Root-finding function $z(\beta)$ whose zero gives $\hat{\beta}$
(`Eq. (33)`, `\label{eq:genexp-z-of-beta}` of `arXiv:2309.09589v1`). -/
noncomputable def expParetoZOfBeta (n nΛ meanLnXΛ meanXS β : ℝ) : ℝ :=
  -2 * n + nΛ * (1 + Real.sqrt (1 + (4 * (Real.exp β - 1) * n) /
    (β * nΛ * (meanLnXΛ - Real.log meanXS + Real.log (1 / β + 1 / (1 - Real.exp β))))))

lemma expParetoZOfBeta_def (n nΛ meanLnXΛ meanXS β : ℝ) :
    expParetoZOfBeta n nΛ meanLnXΛ meanXS β =
      -2 * n + nΛ * (1 + Real.sqrt (1 + (4 * (Real.exp β - 1) * n) /
        (β * nΛ * (meanLnXΛ - Real.log meanXS + Real.log (1 / β + 1 / (1 - Real.exp β)))))) := by
  rw [expParetoZOfBeta]

/-- For $\beta \ne 0$ and $n_\Lambda, n_S > 0$, $\hat{\alpha}_2(\beta) > 1$. -/
theorem one_lt_expParetoAlphaHat2 {nΛ nS β : ℝ} (hnΛ : 0 < nΛ) (hnS : 0 < nS) (hβ : β ≠ 0) :
    1 < expParetoAlphaHat2 nΛ nS β := by
  rw [expParetoAlphaHat2_def]
  linarith [mul_pos (div_pos hnS hnΛ) (beta_div_exp_sub_one_pos hβ)]

private lemma beta_div_one_sub_beta_div_exp_sub_one {β : ℝ} (hβ : β ≠ 0) :
    β / (1 - β / (Real.exp β - 1)) = (β * (Real.exp β - 1)) / (Real.exp β - 1 - β) := by
  have he : Real.exp β - 1 ≠ 0 := exp_sub_one_ne_zero hβ
  have hden : Real.exp β - 1 - β ≠ 0 := ne_of_gt (exp_sub_one_sub_beta_pos hβ)
  have hden' : 1 - β / (Real.exp β - 1) ≠ 0 := by
    intro h0
    have hmul : (1 - β / (Real.exp β - 1)) * (Real.exp β - 1) = 0 := by rw [h0, zero_mul]
    field_simp [he] at hmul
    exact hden hmul
  field_simp [he, hden, hden']

/-- For $\beta \ne 0$ and $\langle x \rangle_S > 0$, $\hat{x}_{\min}(\beta) > 0$. -/
theorem expParetoXmHat_pos {meanXS β : ℝ} (hmean : 0 < meanXS) (hβ : β ≠ 0) :
    0 < expParetoXmHat meanXS β := by
  rw [expParetoXmHat_def, beta_div_one_sub_beta_div_exp_sub_one hβ]
  have hnum : 0 < β * (Real.exp β - 1) := by
    rcases lt_or_gt_of_ne hβ with hlt | hgt
    · exact mul_pos_of_neg_of_neg hlt (sub_lt_zero.mpr (Real.exp_lt_one_iff.mpr hlt))
    · exact mul_pos hgt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hgt))
  exact mul_pos hmean (div_pos hnum (exp_sub_one_sub_beta_pos hβ))

/-- Joint stationarity in $x_{\min}$: $(\hat{\alpha}_2(\beta), \hat{x}_{\min}(\beta))$ solves
$\partial \ln \mathcal{L} / \partial x_{\min} = 0$ (`Eqs. (29)–(32)`). -/
theorem expPareto_joint_stationarity_xm {n nΛ nS meanXS β : ℝ}
    (hn : n = nΛ + nS) (hnΛ : 0 < nΛ) (hmean : 0 < meanXS) (hβ : β ≠ 0) :
    let α := expParetoAlphaHat2 nΛ nS β
    let xm := expParetoXmHat meanXS β
    (-n * xm + nΛ * xm * α + nS * meanXS * β) / xm ^ 2 = 0 := by
  intro α xm
  have he : Real.exp β - 1 ≠ 0 := exp_sub_one_ne_zero hβ
  have hden : Real.exp β - 1 - β ≠ 0 := ne_of_gt (exp_sub_one_sub_beta_pos hβ)
  change (-n * expParetoXmHat meanXS β +
      nΛ * expParetoXmHat meanXS β * expParetoAlphaHat2 nΛ nS β +
      nS * meanXS * β) / expParetoXmHat meanXS β ^ 2 = 0
  rw [expParetoAlphaHat2_def, expParetoXmHat_def, beta_div_one_sub_beta_div_exp_sub_one hβ, hn]
  field_simp [ne_of_gt hnΛ, ne_of_gt hmean, hβ, he, hden]
  ring

/-- Joint stationarity in $\beta$: $(\hat{\alpha}_2(\beta), \hat{x}_{\min}(\beta))$ solves
$\partial \ln \mathcal{L} / \partial \beta = 0$ (`Eqs. (28)–(32)`). -/
theorem expPareto_joint_stationarity_beta {n nΛ nS meanXS β : ℝ}
    (hn : n = nΛ + nS) (hnΛ : 0 < nΛ) (hnS : 0 < nS) (hmean : 0 < meanXS) (hβ : β ≠ 0) :
    let α := expParetoAlphaHat2 nΛ nS β;
    let xm := expParetoXmHat meanXS β;
    -(((α - 1) * (Real.exp β * (β - 1) + 1) * n) /
      (β * ((α - 1) * Real.exp β - α + β + 1))) - nS * (meanXS / xm - 1) = 0 := by
  intro α xm
  have he : Real.exp β - 1 ≠ 0 := exp_sub_one_ne_zero hβ
  have hden : Real.exp β - 1 - β ≠ 0 := ne_of_gt (exp_sub_one_sub_beta_pos hβ)
  have hn_ne : nΛ + nS ≠ 0 := ne_of_gt (add_pos hnΛ hnS)
  change -(((expParetoAlphaHat2 nΛ nS β - 1) * (Real.exp β * (β - 1) + 1) * n) /
      (β * ((expParetoAlphaHat2 nΛ nS β - 1) * Real.exp β -
        expParetoAlphaHat2 nΛ nS β + β + 1))) -
      nS * (meanXS / expParetoXmHat meanXS β - 1) = 0
  rw [expParetoAlphaHat2_def, expParetoXmHat_def, beta_div_one_sub_beta_div_exp_sub_one hβ, hn]
  have hden2 : (1 + nS / nΛ * (β / (Real.exp β - 1)) - 1) * Real.exp β -
      (1 + nS / nΛ * (β / (Real.exp β - 1))) + β + 1 = ((nΛ + nS) * β) / nΛ := by
    field_simp [ne_of_gt hnΛ, he]
    ring
  rw [hden2]
  field_simp [ne_of_gt hnΛ, hn_ne, ne_of_gt hmean, hβ, he, hden]
  ring

/-- Eliminating $\alpha$ and $x_{\min}$ between `Eq. (27)` and `Eqs. (31)–(32)` yields
$z(\beta) = 0$ (`Eq. (33)`). -/
theorem expParetoAlphaHat1_eq_alphaHat2_iff_zOfBeta_eq_zero
    {n nΛ nS meanLnXΛ meanXS β : ℝ}
    (hn : n = nΛ + nS) (hnΛ : 0 < nΛ) (hmean : 0 < meanXS) (hβ : β ≠ 0) :
    expParetoAlphaHat1 n nΛ (meanLnXΛ - Real.log (expParetoXmHat meanXS β)) β =
      expParetoAlphaHat2 nΛ nS β ↔
      expParetoZOfBeta n nΛ meanLnXΛ meanXS β = 0 := by
  have he : Real.exp β - 1 ≠ 0 := exp_sub_one_ne_zero hβ
  have h1e : 1 - Real.exp β ≠ 0 := by
    intro h0
    apply he
    linarith
  have hden : Real.exp β - 1 - β ≠ 0 := ne_of_gt (exp_sub_one_sub_beta_pos hβ)
  have hlog_eq : meanLnXΛ - Real.log (expParetoXmHat meanXS β) =
      meanLnXΛ - Real.log meanXS + Real.log (1 / β + 1 / (1 - Real.exp β)) := by
    rw [expParetoXmHat_def, beta_div_one_sub_beta_div_exp_sub_one hβ]
    have hpos1 : 0 < (β * (Real.exp β - 1)) / (Real.exp β - 1 - β) := by
      rcases lt_or_gt_of_ne hβ with hlt | hgt
      · exact div_pos (mul_pos_of_neg_of_neg hlt (sub_lt_zero.mpr (Real.exp_lt_one_iff.mpr hlt)))
          (exp_sub_one_sub_beta_pos hβ)
      · exact div_pos (mul_pos hgt (sub_pos.mpr (Real.one_lt_exp_iff.mpr hgt)))
          (exp_sub_one_sub_beta_pos hβ)
    have hinv_eq : 1 / β + 1 / (1 - Real.exp β) =
        ((β * (Real.exp β - 1)) / (Real.exp β - 1 - β))⁻¹ := by
      field_simp [hβ, he, h1e, hden]
      ring
    rw [Real.log_mul (ne_of_gt hmean) (ne_of_gt hpos1), hinv_eq, Real.log_inv]
    ring
  rw [expParetoAlphaHat1_def, expParetoAlphaHat2_def, expParetoZOfBeta_def, hlog_eq, hn]
  set L := meanLnXΛ - Real.log meanXS + Real.log (1 / β + 1 / (1 - Real.exp β))
  set S := Real.sqrt (1 + (4 * (Real.exp β - 1) * (nΛ + nS)) / (β * nΛ * L))
  have hmul_eq : 4 * (nΛ + nS) * (Real.exp β - 1) = 4 * (Real.exp β - 1) * (nΛ + nS) := by ring
  rw [hmul_eq]
  change 1 - β / (2 * (Real.exp β - 1)) * (1 - S) = 1 + nS / nΛ * (β / (Real.exp β - 1)) ↔
    -2 * (nΛ + nS) + nΛ * (1 + S) = 0
  constructor
  · intro h
    have h' : (β / (Real.exp β - 1)) * (nΛ * (S - 1) - 2 * nS) = 0 := by
      have hscaled : 2 * nΛ * (1 - β / (2 * (Real.exp β - 1)) * (1 - S) - 1) =
          2 * nΛ * (1 + nS / nΛ * (β / (Real.exp β - 1)) - 1) := by
        rw [h]
      field_simp [he, ne_of_gt hnΛ] at hscaled
      have hnum0 : β * (nΛ * (S - 1) - 2 * nS) = 0 := by linarith
      rw [div_mul_eq_mul_div, hnum0, zero_div]
    rcases mul_eq_zero.mp h' with hr0 | hz0
    · exact absurd hr0 (ne_of_gt (beta_div_exp_sub_one_pos hβ))
    · linarith
  · intro hz
    have hS : nΛ * S = nΛ + 2 * nS := by linarith
    field_simp [he, ne_of_gt hnΛ]
    calc (2 * (Real.exp β - 1) - β * (1 - S)) * nΛ
        = 2 * nΛ * (Real.exp β - 1) - β * nΛ + β * (nΛ * S) := by ring
      _ = 2 * nΛ * (Real.exp β - 1) - β * nΛ + β * (nΛ + 2 * nS) := by rw [hS]
      _ = 2 * ((Real.exp β - 1) * nΛ + β * nS) := by ring

/-! ### Forced `exp-Pareto` ($\beta = \alpha$, `Section 3.2.2`, `Eqs. (34)–(38)`) -/

/-- Normalization constant for the forced `exp-Pareto` model ($\beta = \alpha$, `Eq. (35)` of
`arXiv:2309.09589v1`):
$C = \frac{\alpha(\alpha - 1)}{x_{\min}((\alpha - 1)e^\alpha + 1)}$. -/
theorem normalizationConst_forcedExpCore {α xm : ℝ} (hα : 1 < α) (hxm : xm ≠ 0) :
    normalizationConst expCore α xm α =
      (α * (α - 1)) / (xm * ((α - 1) * Real.exp α + 1)) := by
  have hα0 : α ≠ 0 := by linarith
  rw [normalizationConst_expCore hα hxm hα0]
  congr 2
  ring

/-- The forced `exp-Pareto` density ($\beta = \alpha$) is differentiable at $x = x_{\min}$ with
derivative $-\alpha C / x_{\min}$ (`Section 3.2.2`, line 450 of `arXiv:2309.09589v1`). -/
theorem hasDerivAt_forcedExpParetoPDFReal_xm {α xm : ℝ} (hxm : 0 < xm) :
    HasDerivAt (expParetoPDFReal α xm α)
      (-(α * normalizationConst expCore α xm α) / xm) xm := by
  set C := normalizationConst expCore α xm α
  have hleft_raw : HasDerivAt (fun x ↦ C * expCore x xm α) (-(α * C) / xm) xm := by
    refine ((hasDerivAt_expCore_x xm α xm).const_mul C).congr_deriv ?_
    rw [expCore_self (ne_of_gt hxm)]
    ring
  have hright_raw : HasDerivAt (fun x ↦ C * (xm / x) ^ α) (-(α * C) / xm) xm := by
    have hdiv : HasDerivAt (fun x : ℝ ↦ xm / x) (-1 / xm) xm := by
      refine ((hasDerivAt_const xm xm).div (hasDerivAt_id' xm) (ne_of_gt hxm)).congr_deriv ?_
      field_simp [ne_of_gt hxm]
      ring
    have hpow : HasDerivAt (fun x : ℝ ↦ (xm / x) ^ α) ((-1 / xm) * α * (xm / xm) ^ (α - 1)) xm :=
      hdiv.rpow_const (Or.inl (ne_of_gt (div_pos hxm hxm)))
    refine (hpow.const_mul C).congr_deriv ?_
    rw [div_self (ne_of_gt hxm), Real.one_rpow]
    ring
  have hleft_within : HasDerivWithinAt (expParetoPDFReal α xm α)
      (-(α * C) / xm) (Iic xm) xm := by
    refine hleft_raw.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (mem_Iic.mpr le_rfl)
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hxm), self_mem_nhdsWithin] with x hx0 hxm'
    rw [expParetoPDFReal_def, piecewiseParetoPDFReal_of_mem_Icc (le_of_lt hx0) hxm']
  have hright_within : HasDerivWithinAt (expParetoPDFReal α xm α)
      (-(α * C) / xm) (Ici xm) xm := by
    refine hright_raw.hasDerivWithinAt.congr_of_eventuallyEq_of_mem ?_ (mem_Ici.mpr le_rfl)
    filter_upwards [self_mem_nhdsWithin] with x hx
    rcases eq_or_lt_of_le hx with rfl | hgt
    · rw [expParetoPDFReal_def, piecewiseParetoPDFReal_of_mem_Icc (le_of_lt hxm) le_rfl,
        expCore_self (ne_of_gt hxm), div_self (ne_of_gt hxm), Real.one_rpow]
    · rw [expParetoPDFReal_def, piecewiseParetoPDFReal_of_gt hxm hgt]
  have hunion := hleft_within.union hright_within
  rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
  exact hunion

/-- The forced `exp-Pareto` density ($\beta = \alpha$) is continuous at $x = x_{\min}$
(`Section 3.2.2`, line 450 of `arXiv:2309.09589v1`). -/
theorem continuousAt_forcedExpParetoPDFReal_xm {α xm : ℝ} (hxm : 0 < xm) :
    ContinuousAt (expParetoPDFReal α xm α) xm :=
  (hasDerivAt_forcedExpParetoPDFReal_xm hxm).continuousAt

section ForcedMLE

variable {ι : Type*} [Fintype ι]

/-- Log-likelihood for the forced `exp-Pareto` model ($\beta = \alpha$, `Eq. (36)` of
`arXiv:2309.09589v1`). -/
theorem forcedExpParetoLogLikelihood_eq {α xm : ℝ} {x : ι → ℝ} (hxm : xm ≠ 0) :
    piecewiseParetoLogLikelihood expCore α xm α x =
      (Fintype.card ι : ℝ) * Real.log (normalizationConst expCore α xm α) -
        α * ((tailSet x xm).card : ℝ) *
          sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x -
        α * ((coreSet x xm).card : ℝ) *
          (sampleMean (coreSet x xm) id x / xm - 1) :=
  expParetoLogLikelihood_eq hxm

private lemma hasDerivAt_forcedNormalizationConst_alpha {α xm : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) :
    HasDerivAt (fun a ↦ normalizationConst expCore a xm a)
      (((2 * α - 1) * xm * ((α - 1) * Real.exp α + 1) -
        α * (α - 1) * (xm * (α * Real.exp α))) /
        (xm * ((α - 1) * Real.exp α + 1)) ^ 2) α := by
  have hnum : HasDerivAt (fun a : ℝ ↦ a * (a - 1)) (2 * α - 1) α :=
    ((hasDerivAt_id' α).mul ((hasDerivAt_id' α).sub_const 1)).congr_deriv (by ring)
  have hden : HasDerivAt (fun a : ℝ ↦ xm * ((a - 1) * Real.exp a + 1))
      (xm * (α * Real.exp α)) α :=
    ((((hasDerivAt_id' α).sub_const 1).mul (Real.hasDerivAt_exp α)).add_const 1 |>.const_mul
      xm).congr_deriv (by ring)
  have hden0 : xm * ((α - 1) * Real.exp α + 1) ≠ 0 := by
    have : 0 < (α - 1) * Real.exp α + 1 := by nlinarith [Real.exp_pos α]
    exact mul_ne_zero (ne_of_gt hxm) (ne_of_gt this)
  have hev : (fun a ↦ normalizationConst expCore a xm a) =ᶠ[𝓝 α]
      (fun a ↦ (a * (a - 1)) / (xm * ((a - 1) * Real.exp a + 1))) := by
    filter_upwards [eventually_gt_nhds hα] with a ha
    exact normalizationConst_forcedExpCore ha (ne_of_gt hxm)
  refine ((hnum.div hden hden0).congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- Derivative of the forced `exp-Pareto` log-likelihood ($\beta = \alpha$) with respect to
$\alpha$ (`Eq. (37)` of `arXiv:2309.09589v1`). -/
theorem hasDerivAt_forcedExpParetoLogLikelihood_alpha {α xm : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) (x : ι → ℝ) :
    HasDerivAt (fun a ↦ piecewiseParetoLogLikelihood expCore a xm a x)
      ((Fintype.card ι : ℝ) * (1 / α) +
        (Fintype.card ι : ℝ) * (1 / (α - 1)) -
        (Fintype.card ι : ℝ) * (α * Real.exp α / ((α - 1) * Real.exp α + 1)) -
        ((tailSet x xm).card : ℝ) *
          sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x -
        ((coreSet x xm).card : ℝ) * (sampleMean (coreSet x xm) id x / xm - 1)) α := by
  have hα0 : α ≠ 0 := by linarith
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα)
  have hC_pos : 0 < normalizationConst expCore α xm α :=
    normalizationConst_expCore_pos hα hxm hα0
  have hden_pos : 0 < (α - 1) * Real.exp α + 1 := by
    nlinarith [Real.exp_pos α]
  have hlogC : HasDerivAt (fun a ↦ Real.log (normalizationConst expCore a xm a))
      (1 / α + 1 / (α - 1) - (α * Real.exp α) / ((α - 1) * Real.exp α + 1)) α := by
    refine ((hasDerivAt_forcedNormalizationConst_alpha hα hxm).log (ne_of_gt hC_pos)).congr_deriv ?_
    rw [normalizationConst_forcedExpCore hα (ne_of_gt hxm)]
    field_simp [hα0, hα1, ne_of_gt hxm, ne_of_gt hden_pos]
    ring
  set cΛ := ((tailSet x xm).card : ℝ) *
    sampleMean (tailSet x xm) (fun t ↦ Real.log (t / xm)) x
  set cS := ((coreSet x xm).card : ℝ) * (sampleMean (coreSet x xm) id x / xm - 1)
  have hlin : HasDerivAt (fun a : ℝ ↦ a * (cΛ + cS)) (cΛ + cS) α := by
    simpa using (hasDerivAt_id α).mul_const (cΛ + cS)
  have hfn : (fun a ↦ piecewiseParetoLogLikelihood expCore a xm a x) =
      (fun a ↦ (Fintype.card ι : ℝ) * Real.log (normalizationConst expCore a xm a) -
        a * (cΛ + cS)) := by
    ext a
    rw [forcedExpParetoLogLikelihood_eq (ne_of_gt hxm)]
    dsimp only [cΛ, cS]
    ring
  rw [hfn]
  exact ((hlogC.const_mul (Fintype.card ι : ℝ)).sub hlin).congr_deriv (by ring)

/-- Derivative of the forced `exp-Pareto` log-likelihood ($\beta = \alpha$) with respect to
$x_{\min}$ on constant-$(\Lambda, S)$ intervals (`Eq. (38)` of `arXiv:2309.09589v1`). -/
theorem hasDerivAt_forcedExpParetoLogLikelihood_xm {α xm a b : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) {x : ι → ℝ}
    (hcover : ∀ i, x i ≤ a ∨ b ≤ x i) (ha : a < xm) (hb : xm < b) :
    HasDerivAt (fun m ↦ piecewiseParetoLogLikelihood expCore α m α x)
      (-(Fintype.card ι : ℝ) / xm +
        α * ((tailSet x xm).card : ℝ) / xm +
        α * ((coreSet x xm).card : ℝ) * sampleMean (coreSet x xm) id x / xm ^ 2) xm := by
  have hα0 : α ≠ 0 := by linarith
  refine (hasDerivAt_expParetoLogLikelihood_xm hα hxm hα0 hcover ha hb).congr_deriv ?_
  field_simp [ne_of_gt hxm]

end ForcedMLE

/-- Repaired stationary estimator $\hat{\alpha}(x_{\min}) =
\frac{n x_{\min}}{n_\Lambda x_{\min} + n_S \langle x \rangle_S}$ for the forced `exp-Pareto`
model ($\beta = \alpha$, repairing the missing $x_{\min}$ factor in line 477 of
`arXiv:2309.09589v1`). -/
noncomputable def forcedExpParetoAlphaHat (n nΛ nS xm meanXS : ℝ) : ℝ :=
  (n * xm) / (nΛ * xm + nS * meanXS)

lemma forcedExpParetoAlphaHat_def (n nΛ nS xm meanXS : ℝ) :
    forcedExpParetoAlphaHat n nΛ nS xm meanXS = (n * xm) / (nΛ * xm + nS * meanXS) := by
  rw [forcedExpParetoAlphaHat]

/-- `forcedExpParetoAlphaHat` solves the $x_{\min}$-stationarity equation
$\partial \ln \mathcal{L} / \partial x_{\min} = 0$ (`Eq. (38)`). -/
theorem forcedExpPareto_xm_stationarity {n nΛ nS xm meanXS : ℝ}
    (hxm : xm ≠ 0) (hden : nΛ * xm + nS * meanXS ≠ 0) :
    let α := forcedExpParetoAlphaHat n nΛ nS xm meanXS;
    -n / xm + α * nΛ / xm + α * nS * meanXS / xm ^ 2 = 0 := by
  intro α
  change -n / xm + forcedExpParetoAlphaHat n nΛ nS xm meanXS * nΛ / xm +
      forcedExpParetoAlphaHat n nΛ nS xm meanXS * nS * meanXS / xm ^ 2 = 0
  rw [forcedExpParetoAlphaHat_def]
  have hden' : xm * nΛ + nS * meanXS ≠ 0 := by rwa [mul_comm xm nΛ]
  field_simp [hxm, hden, hden']
  ring

/-- Counterexample witnessing the typographical omission of $x_{\min}$ in line 477 of
`arXiv:2309.09589v1` ($\hat{\alpha}_{\mathrm{paper}} =
n x_{\min} / (n_\Lambda + n_S \langle x \rangle_S)$): for $x_{\min} = 2$, $n_\Lambda = 1$,
$n_S = 1$, $n = 2$, $\langle x \rangle_S = 1$, the paper's formula evaluates to $2$, at which
$\partial \ln \mathcal{L} / \partial x_{\min} = 1/2 \ne 0$, whereas `forcedExpParetoAlphaHat`
evaluates to $4/3$, at which $\partial \ln \mathcal{L} / \partial x_{\min} = 0$. -/
theorem forcedExpPareto_alphaHat_typo_counterexample :
    let n : ℝ := 2;
    let nΛ : ℝ := 1;
    let nS : ℝ := 1;
    let xm : ℝ := 2;
    let meanXS : ℝ := 1;
    let α_paper : ℝ := (n * xm) / (nΛ + nS * meanXS);
    let α_repaired : ℝ := forcedExpParetoAlphaHat n nΛ nS xm meanXS;
    -n / xm + α_paper * nΛ / xm + α_paper * nS * meanXS / xm ^ 2 ≠ 0 ∧
      -n / xm + α_repaired * nΛ / xm + α_repaired * nS * meanXS / xm ^ 2 = 0 := by
  change -(2 : ℝ) / 2 + ((2 * 2) / (1 + 1 * 1)) * 1 / 2 +
      ((2 * 2) / (1 + 1 * 1)) * 1 * 1 / 2 ^ 2 ≠ 0 ∧
      -(2 : ℝ) / 2 + forcedExpParetoAlphaHat 2 1 1 2 1 * 1 / 2 +
      forcedExpParetoAlphaHat 2 1 1 2 1 * 1 * 1 / 2 ^ 2 = 0
  rw [forcedExpParetoAlphaHat_def]
  norm_num

/-! ### Appendix B: Moments, CDF, and Inverse CDF (`Eqs. (52)–(55)`) -/

private lemma hasDerivAt_mul_expCore_prim {xm β : ℝ} (hxm : xm ≠ 0) (hβ : β ≠ 0) (x : ℝ) :
    HasDerivAt (fun t ↦ -(xm / β) * (t + xm / β) * expCore t xm β)
      (x * expCore x xm β) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -(xm / β) * (t + xm / β)) (-(xm / β)) x :=
    (((hasDerivAt_id' x).add_const (xm / β)).const_mul (-(xm / β))).congr_deriv (by ring)
  refine (h1.mul (hasDerivAt_expCore_x xm β x)).congr_deriv ?_
  field_simp [hxm, hβ]
  ring

private lemma intervalIntegral_mul_expCore {xm β : ℝ} (hxm : xm ≠ 0) (hβ : β ≠ 0) :
    ∫ x in (0 : ℝ)..xm, x * expCore x xm β =
      xm ^ 2 * (Real.exp β - β - 1) / β ^ 2 := by
  have hcont : Continuous (fun x ↦ x * expCore x xm β) := by unfold expCore; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_mul_expCore_prim hxm hβ x) (hcont.intervalIntegrable 0 xm),
    expCore_self hxm, expCore_def]
  simp only [zero_div, zero_sub, mul_neg, mul_one]
  field_simp [hxm, hβ]
  ring

/-- First moment (mean) of the `exp-Pareto` distribution for $\alpha > 2$, $x_{\min} > 0$,
and $\beta \ne 0$ (`Eq. (52)` of `arXiv:2309.09589v1`). -/
theorem integral_id_expParetoMeasure {α xm β : ℝ}
    (hα : 2 < α) (hxm : 0 < xm) (hβ : β ≠ 0) :
    Integrable id (expParetoMeasure α xm β) ∧
      ∫ x, x ∂(expParetoMeasure α xm β) =
        xm * ((α * (2 - α + β) - β) /
          ((α - 2) * ((α - 1) * (Real.exp β - 1) + β)) + 1 / β) := by
  have hα1 : 1 < α := by linarith
  have hα2 : α - 2 ≠ 0 := by linarith
  have hden : (α - 1) * (Real.exp β - 1) + β ≠ 0 := expPareto_denom_ne_zero hα1 hβ
  have hC : 0 ≤ normalizationConst expCore α xm β :=
    le_of_lt (normalizationConst_expCore_pos hα1 hxm hβ)
  have hmeas : Measurable (fun x ↦ expCore x xm β) := by unfold expCore; fun_prop
  have hk_int : IntervalIntegrable (fun x ↦ x ^ 1 * expCore x xm β) volume 0 xm :=
    (by unfold expCore; fun_prop : Continuous fun x ↦ x ^ 1 * expCore x xm β).intervalIntegrable 0
      xm
  have hgen := integral_pow_piecewiseParetoMeasure (k := 1) (by norm_num; linarith)
    hxm hC hmeas (fun x _ ↦ expCore_nonneg x xm β) hk_int
  rw [expParetoMeasure_def]
  refine ⟨by convert hgen.1 using 2; simp, ?_⟩
  have hint := hgen.2
  simp only [pow_one, Nat.reduceAdd, Nat.cast_one] at hint
  have hsub2 : α - 1 - 1 = α - 2 := by ring
  rw [hint, hsub2, normalizationConst_expCore hα1 (ne_of_gt hxm) hβ,
    intervalIntegral_mul_expCore (ne_of_gt hxm) hβ]
  field_simp [ne_of_gt hxm, hβ, hα2, hden]
  ring

private lemma hasDerivAt_sq_mul_expCore_prim {xm β : ℝ} (hxm : xm ≠ 0) (hβ : β ≠ 0) (x : ℝ) :
    HasDerivAt
      (fun t ↦ -(xm / β) * (t ^ 2 + (2 * xm / β) * t + 2 * xm ^ 2 / β ^ 2) * expCore t xm β)
      (x ^ 2 * expCore x xm β) x := by
  have hpoly : HasDerivAt
      (fun t : ℝ ↦ t ^ 2 + (2 * xm / β) * t + 2 * xm ^ 2 / β ^ 2)
      (2 * x + 2 * xm / β) x := by
    have hp1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
      ((hasDerivAt_id' x).pow 2).congr_deriv (by ring)
    have hp2 : HasDerivAt (fun t : ℝ ↦ (2 * xm / β) * t) (2 * xm / β) x :=
      ((hasDerivAt_id' x).const_mul (2 * xm / β)).congr_deriv (by ring)
    exact ((hp1.add hp2).add_const (2 * xm ^ 2 / β ^ 2)).congr_deriv (by ring)
  refine ((hpoly.const_mul (-(xm / β))).mul (hasDerivAt_expCore_x xm β x)).congr_deriv ?_
  field_simp [hxm, hβ]
  ring

private lemma intervalIntegral_sq_mul_expCore {xm β : ℝ} (hxm : xm ≠ 0) (hβ : β ≠ 0) :
    ∫ x in (0 : ℝ)..xm, x ^ 2 * expCore x xm β =
      xm ^ 3 * (2 * Real.exp β - β ^ 2 - 2 * β - 2) / β ^ 3 := by
  have hcont : Continuous (fun x ↦ x ^ 2 * expCore x xm β) := by unfold expCore; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_sq_mul_expCore_prim hxm hβ x) (hcont.intervalIntegrable 0 xm),
    expCore_self hxm, expCore_def]
  simp only [zero_div, zero_sub, mul_neg, mul_one]
  field_simp [hxm, hβ]
  ring

/-- Second moment of the `exp-Pareto` distribution for $\alpha > 3$, $x_{\min} > 0$, and
$\beta \ne 0$ (`Eq. (53)` of `arXiv:2309.09589v1`, with the typographic $y^2$ repaired to
$x_{\min}^2$). -/
theorem integral_sq_expParetoMeasure {α xm β : ℝ}
    (hα : 3 < α) (hxm : 0 < xm) (hβ : β ≠ 0) :
    Integrable (fun x ↦ x ^ 2) (expParetoMeasure α xm β) ∧
      ∫ x, x ^ 2 ∂(expParetoMeasure α xm β) =
        ((α - 1) * xm ^ 2 *
          (α * (-β * (β + 2) + 2 * Real.exp β - 2) - 6 * Real.exp β +
            β * (β * (β + 3) + 6) + 6)) /
          ((α - 3) * β ^ 2 * ((α - 1) * (Real.exp β - 1) + β)) := by
  have hα1 : 1 < α := by linarith
  have hα3 : α - 3 ≠ 0 := by linarith
  have hden : (α - 1) * (Real.exp β - 1) + β ≠ 0 := expPareto_denom_ne_zero hα1 hβ
  have hC : 0 ≤ normalizationConst expCore α xm β :=
    le_of_lt (normalizationConst_expCore_pos hα1 hxm hβ)
  have hmeas : Measurable (fun x ↦ expCore x xm β) := by unfold expCore; fun_prop
  have hk_int : IntervalIntegrable (fun x ↦ x ^ 2 * expCore x xm β) volume 0 xm :=
    (by unfold expCore; fun_prop : Continuous fun x ↦ x ^ 2 * expCore x xm β).intervalIntegrable 0
      xm
  have hgen := integral_pow_piecewiseParetoMeasure (k := 2) (by norm_num; linarith)
    hxm hC hmeas (fun x _ ↦ expCore_nonneg x xm β) hk_int
  rw [expParetoMeasure_def]
  refine ⟨hgen.1, ?_⟩
  have hint := hgen.2
  norm_num at hint
  have hsub3 : α - 2 - 1 = α - 3 := by ring
  rw [hint, hsub3, normalizationConst_expCore hα1 (ne_of_gt hxm) hβ,
    intervalIntegral_sq_mul_expCore (ne_of_gt hxm) hβ]
  field_simp [ne_of_gt hxm, hβ, hα3, hden]
  ring

/-- Cumulative distribution function $F(x)$ of the `exp-Pareto` distribution (`Eq. (54)` of
`arXiv:2309.09589v1`). -/
noncomputable def expParetoCDF (α xm β x : ℝ) : ℝ :=
  if x < 0 then 0
  else if x ≤ xm then
    ((α - 1) * Real.exp β) / ((α - 1) * (Real.exp β - 1) + β) *
      (1 - Real.exp (-β * x / xm))
  else
    1 - β / (β + (α - 1) * (Real.exp β - 1)) * (xm / x) ^ (α - 1)

lemma expParetoCDF_def (α xm β x : ℝ) :
    expParetoCDF α xm β x =
      if x < 0 then 0
      else if x ≤ xm then
        ((α - 1) * Real.exp β) / ((α - 1) * (Real.exp β - 1) + β) *
          (1 - Real.exp (-β * x / xm))
      else
        1 - β / (β + (α - 1) * (Real.exp β - 1)) * (xm / x) ^ (α - 1) := by
  rw [expParetoCDF]

@[simp]
lemma expParetoCDF_of_neg {α xm β x : ℝ} (hx : x < 0) :
    expParetoCDF α xm β x = 0 := by
  simp [expParetoCDF, hx]

@[simp]
lemma expParetoCDF_of_mem_Icc {α xm β x : ℝ} (hx0 : 0 ≤ x) (hxm : x ≤ xm) :
    expParetoCDF α xm β x =
      ((α - 1) * Real.exp β) / ((α - 1) * (Real.exp β - 1) + β) *
        (1 - Real.exp (-β * x / xm)) := by
  simp [expParetoCDF, not_lt.mpr hx0, hxm]

@[simp]
lemma expParetoCDF_of_gt {α xm β x : ℝ} (hxm : 0 < xm) (hx : xm < x) :
    expParetoCDF α xm β x =
      1 - β / (β + (α - 1) * (Real.exp β - 1)) * (xm / x) ^ (α - 1) := by
  have hx0 : ¬ x < 0 := not_lt.mpr (le_of_lt (lt_trans hxm hx))
  simp [expParetoCDF, hx0, not_le.mpr hx]

lemma expParetoCDF_xm {α xm β : ℝ} (hα : 1 < α) (hxm : 0 < xm) (hβ : β ≠ 0) :
    expParetoCDF α xm β xm = 1 - β / ((α - 1) * (Real.exp β - 1) + β) := by
  rw [expParetoCDF_of_mem_Icc (le_of_lt hxm) le_rfl]
  have hden : (α - 1) * (Real.exp β - 1) + β ≠ 0 := expPareto_denom_ne_zero hα hβ
  have he : Real.exp (-β * xm / xm) = (Real.exp β)⁻¹ := by
    have : -β * xm / xm = -β := by field_simp [ne_of_gt hxm]
    rw [this, Real.exp_neg]
  rw [he]
  field_simp [hden, ne_of_gt (Real.exp_pos β)]
  ring

/-- `ProbabilityTheory.cdf (expParetoMeasure α xm β)` equals `expParetoCDF α xm β` everywhere
(`Eq. (54)` of `arXiv:2309.09589v1`). -/
theorem cdf_expParetoMeasure_eq {α xm β : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) (hβ : β ≠ 0) (x : ℝ) :
    ProbabilityTheory.cdf (expParetoMeasure α xm β) x = expParetoCDF α xm β x := by
  have hprob : IsProbabilityMeasure (expParetoMeasure α xm β) :=
    isProbabilityMeasure_expParetoMeasure hα hxm hβ
  have hC : 0 ≤ normalizationConst expCore α xm β :=
    le_of_lt (normalizationConst_expCore_pos hα hxm hβ)
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα)
  have hden : (α - 1) * (Real.exp β - 1) + β ≠ 0 := expPareto_denom_ne_zero hα hβ
  have hcont : Continuous (fun t ↦ expCore t xm β) := by unfold expCore; fun_prop
  rw [expParetoMeasure_def] at hprob ⊢
  by_cases hx0 : x < 0
  · rw [cdf_piecewiseParetoMeasure_of_neg hprob hx0, expParetoCDF_of_neg hx0]
  · push Not at hx0
    by_cases hxm' : x ≤ xm
    · rw [cdf_piecewiseParetoMeasure_of_mem_Icc hprob hx0 hxm' hC (hcont.intervalIntegrable 0 xm)
        (fun t _ ↦ expCore_nonneg t xm β), expParetoCDF_of_mem_Icc hx0 hxm',
        intervalIntegral_expCore (ne_of_gt hxm) hβ,
        normalizationConst_expCore hα (ne_of_gt hxm) hβ, expCore_def, expCore_def]
      have h0 : -β * (0 / xm - 1) = β := by ring
      have hx_arg : -β * (x / xm - 1) = β + (-β * x / xm) := by ring
      rw [h0, hx_arg, Real.exp_add]
      field_simp [ne_of_gt hxm, hβ, hden]
    · push Not at hxm'
      rw [cdf_piecewiseParetoMeasure_of_gt hprob hα hxm hxm' hC,
        expParetoCDF_of_gt hxm hxm', normalizationConst_expCore hα (ne_of_gt hxm) hβ]
      have hden' : β + (α - 1) * (Real.exp β - 1) = (α - 1) * (Real.exp β - 1) + β := by ring
      rw [hden']
      field_simp [ne_of_gt hxm, hα1, hden]

private lemma expParetoCDF_mem_Ioo_of_pos {α xm β x : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) (hβ : β ≠ 0) (hx : 0 < x) :
    expParetoCDF α xm β x ∈ Ioo 0 1 := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hqstar_lt : 1 - β / ((α - 1) * (Real.exp β - 1) + β) < 1 := by
    linarith [beta_div_expPareto_denom_pos hα hβ]
  by_cases hle : x ≤ xm
  · rw [expParetoCDF_of_mem_Icc (le_of_lt hx) hle]
    refine ⟨?_, ?_⟩
    · rcases lt_or_gt_of_ne hβ with hlt | hgt
      · have hden_neg : (α - 1) * (Real.exp β - 1) + β < 0 := by
          nlinarith [Real.exp_lt_one_iff.mpr hlt]
        have h1 : ((α - 1) * Real.exp β) / ((α - 1) * (Real.exp β - 1) + β) < 0 :=
          div_neg_of_pos_of_neg (mul_pos hα1 (Real.exp_pos β)) hden_neg
        have h2 : 1 - Real.exp (-β * x / xm) < 0 := by
          have : 0 < -β * x / xm := div_pos (mul_pos (neg_pos.mpr hlt) hx) hxm
          linarith [Real.one_lt_exp_iff.mpr this]
        exact mul_pos_of_neg_of_neg h1 h2
      · have hden_pos : 0 < (α - 1) * (Real.exp β - 1) + β := by
          nlinarith [Real.one_lt_exp_iff.mpr hgt]
        have h1 : 0 < ((α - 1) * Real.exp β) / ((α - 1) * (Real.exp β - 1) + β) :=
          div_pos (mul_pos hα1 (Real.exp_pos β)) hden_pos
        have h2 : 0 < 1 - Real.exp (-β * x / xm) := by
          have : -β * x / xm < 0 :=
            div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hgt) hx) hxm
          linarith [Real.exp_lt_one_iff.mpr this]
        exact mul_pos h1 h2
    · have hle_xm : ((α - 1) * Real.exp β) / ((α - 1) * (Real.exp β - 1) + β) *
          (1 - Real.exp (-β * x / xm)) ≤
          ((α - 1) * Real.exp β) / ((α - 1) * (Real.exp β - 1) + β) *
            (1 - Real.exp (-β * xm / xm)) := by
        rcases lt_or_gt_of_ne hβ with hlt | hgt
        · have hden_neg : (α - 1) * (Real.exp β - 1) + β < 0 := by
            nlinarith [Real.exp_lt_one_iff.mpr hlt]
          have h1 : ((α - 1) * Real.exp β) / ((α - 1) * (Real.exp β - 1) + β) ≤ 0 :=
            le_of_lt (div_neg_of_pos_of_neg (mul_pos hα1 (Real.exp_pos β)) hden_neg)
          have h2 : -β * x / xm ≤ -β * xm / xm := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hle (le_of_lt (neg_pos.mpr hlt))) (le_of_lt hxm)
          exact mul_le_mul_of_nonpos_left (by linarith [Real.exp_le_exp.mpr h2]) h1
        · have hden_pos : 0 < (α - 1) * (Real.exp β - 1) + β := by
            nlinarith [Real.one_lt_exp_iff.mpr hgt]
          have h1 : 0 ≤ ((α - 1) * Real.exp β) / ((α - 1) * (Real.exp β - 1) + β) :=
            le_of_lt (div_pos (mul_pos hα1 (Real.exp_pos β)) hden_pos)
          have h2 : -β * xm / xm ≤ -β * x / xm := div_le_div_of_nonneg_right
            (mul_le_mul_of_nonpos_left hle (le_of_lt (neg_lt_zero.mpr hgt))) (le_of_lt hxm)
          exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_le_exp.mpr h2]) h1
      have hxm_eq : ((α - 1) * Real.exp β) / ((α - 1) * (Real.exp β - 1) + β) *
          (1 - Real.exp (-β * xm / xm)) = expParetoCDF α xm β xm := by
        rw [expParetoCDF_of_mem_Icc (le_of_lt hxm) le_rfl]
      linarith [expParetoCDF_xm hα hxm hβ]
  · push Not at hle
    rw [expParetoCDF_of_gt hxm hle]
    have hden' : β + (α - 1) * (Real.exp β - 1) = (α - 1) * (Real.exp β - 1) + β := by ring
    rw [hden']
    have hratio_pos : 0 < β / ((α - 1) * (Real.exp β - 1) + β) :=
      beta_div_expPareto_denom_pos hα hβ
    have hratio_lt : β / ((α - 1) * (Real.exp β - 1) + β) < 1 :=
      beta_div_expPareto_denom_lt_one hα hβ
    have hpow_pos : 0 < (xm / x) ^ (α - 1) := rpow_pos_of_pos (div_pos hxm hx) (α - 1)
    have hpow_lt : (xm / x) ^ (α - 1) < 1 :=
      Real.rpow_lt_one (div_nonneg (le_of_lt hxm) (le_of_lt hx)) ((div_lt_one hx).mpr hle) hα1
    exact ⟨by nlinarith, by nlinarith⟩

/-- `expParetoCDF α xm β` is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_expParetoCDF_Ioi {α xm β : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) (hβ : β ≠ 0) :
    StrictMonoOn (expParetoCDF α xm β) (Ioi 0) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hcore_mono : StrictMonoOn (expParetoCDF α xm β) (Ioc 0 xm) := by
    intro x hx y hy hxy
    rw [expParetoCDF_of_mem_Icc (le_of_lt hx.1) hx.2,
      expParetoCDF_of_mem_Icc (le_of_lt hy.1) hy.2]
    rcases lt_or_gt_of_ne hβ with hlt | hgt
    · have hden_neg : (α - 1) * (Real.exp β - 1) + β < 0 := by
        nlinarith [Real.exp_lt_one_iff.mpr hlt]
      have h1 : ((α - 1) * Real.exp β) / ((α - 1) * (Real.exp β - 1) + β) < 0 :=
        div_neg_of_pos_of_neg (mul_pos hα1 (Real.exp_pos β)) hden_neg
      have h2 : -β * x / xm < -β * y / xm :=
        div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hxy (neg_pos.mpr hlt)) hxm
      exact mul_lt_mul_of_neg_left (by linarith [Real.exp_lt_exp.mpr h2]) h1
    · have hden_pos : 0 < (α - 1) * (Real.exp β - 1) + β := by
        nlinarith [Real.one_lt_exp_iff.mpr hgt]
      have h1 : 0 < ((α - 1) * Real.exp β) / ((α - 1) * (Real.exp β - 1) + β) :=
        div_pos (mul_pos hα1 (Real.exp_pos β)) hden_pos
      have h2 : -β * y / xm < -β * x / xm :=
        div_lt_div_of_pos_right (mul_lt_mul_of_neg_left hxy (neg_lt_zero.mpr hgt)) hxm
      exact mul_lt_mul_of_pos_left (by linarith [Real.exp_lt_exp.mpr h2]) h1
  have htail_mono : StrictMonoOn (expParetoCDF α xm β) (Ioi xm) := by
    intro x hx y hy hxy
    rw [expParetoCDF_of_gt hxm hx, expParetoCDF_of_gt hxm hy]
    have hden' : β + (α - 1) * (Real.exp β - 1) = (α - 1) * (Real.exp β - 1) + β := by ring
    rw [hden']
    have hratio : 0 < β / ((α - 1) * (Real.exp β - 1) + β) := beta_div_expPareto_denom_pos hα hβ
    have hpow : (xm / y) ^ (α - 1) < (xm / x) ^ (α - 1) :=
      Real.rpow_lt_rpow (div_nonneg (le_of_lt hxm) (le_of_lt (lt_trans hxm hy)))
        (div_lt_div_of_pos_left hxm (lt_trans hxm hx) hxy) hα1
    nlinarith
  intro x hx y hy hxy
  simp only [mem_Ioi] at hx hy
  by_cases hxm_x : x ≤ xm
  · by_cases hxm_y : y ≤ xm
    · exact hcore_mono ⟨hx, hxm_x⟩ ⟨hy, hxm_y⟩ hxy
    · push Not at hxm_y
      have hle_xm : expParetoCDF α xm β x ≤ expParetoCDF α xm β xm := by
        rcases eq_or_lt_of_le hxm_x with rfl | hlt_xm
        · exact le_rfl
        · exact le_of_lt (hcore_mono ⟨hx, hxm_x⟩ ⟨hxm, le_rfl⟩ hlt_xm)
      have hxm_lt : expParetoCDF α xm β xm < expParetoCDF α xm β y := by
        rw [expParetoCDF_xm hα hxm hβ, expParetoCDF_of_gt hxm hxm_y]
        have hden' : β + (α - 1) * (Real.exp β - 1) = (α - 1) * (Real.exp β - 1) + β := by ring
        rw [hden']
        have hratio : 0 < β / ((α - 1) * (Real.exp β - 1) + β) := beta_div_expPareto_denom_pos hα hβ
        have hpow_lt : (xm / y) ^ (α - 1) < 1 := Real.rpow_lt_one
          (div_nonneg (le_of_lt hxm) (le_of_lt hy)) ((div_lt_one hy).mpr hxm_y) hα1
        nlinarith
      exact lt_of_le_of_lt hle_xm hxm_lt
  · push Not at hxm_x
    exact htail_mono hxm_x (lt_trans hxm_x hxy) hxy

/-- Repaired inverse CDF $F^{-1}(q)$ of the `exp-Pareto` distribution (`Eq. (55)` of
`arXiv:2309.09589v1` with the two branches placed on their true quantile ranges
$q \le 1 - \frac{\beta}{(\alpha - 1)(e^\beta - 1) + \beta}$ and
$q > 1 - \frac{\beta}{(\alpha - 1)(e^\beta - 1) + \beta}$). -/
noncomputable def expParetoInvCDF (α xm β q : ℝ) : ℝ :=
  if q ≤ 1 - β / ((α - 1) * (Real.exp β - 1) + β) then
    -(xm / β) * Real.log (1 + q * (Real.exp (-β) * (α - β - 1) / (α - 1) - 1))
  else
    xm * ((1 - q) * ((α - 1) * Real.exp β - α + β + 1) / β) ^ (1 / (1 - α))

lemma expParetoInvCDF_def (α xm β q : ℝ) :
    expParetoInvCDF α xm β q =
      if q ≤ 1 - β / ((α - 1) * (Real.exp β - 1) + β) then
        -(xm / β) * Real.log (1 + q * (Real.exp (-β) * (α - β - 1) / (α - 1) - 1))
      else
        xm * ((1 - q) * ((α - 1) * Real.exp β - α + β + 1) / β) ^ (1 / (1 - α)) := by
  rw [expParetoInvCDF]

private lemma expParetoInvCDF_core_arg_eq {α β q : ℝ} (hα : 1 < α) :
    1 + q * (Real.exp (-β) * (α - β - 1) / (α - 1) - 1) =
      1 - q * ((α - 1) * (Real.exp β - 1) + β) / ((α - 1) * Real.exp β) := by
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα)
  rw [Real.exp_neg]
  field_simp [hα1, ne_of_gt (Real.exp_pos β)]
  ring

private lemma expParetoInvCDF_core_bounds {α xm β q : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) (hβ : β ≠ 0)
    (hq0 : 0 ≤ q) (hq : q ≤ 1 - β / ((α - 1) * (Real.exp β - 1) + β)) :
    0 < 1 + q * (Real.exp (-β) * (α - β - 1) / (α - 1) - 1) ∧
      0 ≤ -(xm / β) * Real.log (1 + q * (Real.exp (-β) * (α - β - 1) / (α - 1) - 1)) ∧
      -(xm / β) * Real.log (1 + q * (Real.exp (-β) * (α - β - 1) / (α - 1) - 1)) ≤ xm := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hden : (α - 1) * (Real.exp β - 1) + β ≠ 0 := expPareto_denom_ne_zero hα hβ
  rw [expParetoInvCDF_core_arg_eq hα]
  have hAtQstar : 1 - (1 - β / ((α - 1) * (Real.exp β - 1) + β)) *
      (((α - 1) * (Real.exp β - 1) + β) / ((α - 1) * Real.exp β)) = Real.exp (-β) := by
    rw [Real.exp_neg]
    field_simp [ne_of_gt hα1, hden, ne_of_gt (Real.exp_pos β)]
    ring
  rcases lt_or_gt_of_ne hβ with hlt | hgt
  · have hden_neg : (α - 1) * (Real.exp β - 1) + β < 0 := by
      nlinarith [Real.exp_lt_one_iff.mpr hlt]
    have hfac_neg : ((α - 1) * (Real.exp β - 1) + β) / ((α - 1) * Real.exp β) ≤ 0 :=
      le_of_lt (div_neg_of_neg_of_pos hden_neg (mul_pos hα1 (Real.exp_pos β)))
    have hge1 : 1 ≤ 1 - q * ((α - 1) * (Real.exp β - 1) + β) / ((α - 1) * Real.exp β) := by
      have : q * ((α - 1) * (Real.exp β - 1) + β) / ((α - 1) * Real.exp β) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hq0 (le_of_lt hden_neg))
          (mul_nonneg (le_of_lt hα1) (Real.exp_nonneg β))
      linarith
    have hle_exp : 1 - q * ((α - 1) * (Real.exp β - 1) + β) / ((α - 1) * Real.exp β) ≤
        Real.exp (-β) := by
      have hprod := mul_le_mul_of_nonpos_right hq hfac_neg
      have : q * ((α - 1) * (Real.exp β - 1) + β) / ((α - 1) * Real.exp β) =
          q * (((α - 1) * (Real.exp β - 1) + β) / ((α - 1) * Real.exp β)) := by ring
      rw [this]
      linarith
    have hpos : 0 < 1 - q * ((α - 1) * (Real.exp β - 1) + β) / ((α - 1) * Real.exp β) := by
      linarith
    have hcoef : 0 < -(xm / β) := by have := div_neg_of_pos_of_neg hxm hlt; linarith
    refine ⟨hpos, mul_nonneg (le_of_lt hcoef) (Real.log_nonneg hge1), ?_⟩
    have hlog_le : Real.log (1 - q * ((α - 1) * (Real.exp β - 1) + β) /
        ((α - 1) * Real.exp β)) ≤ -β := by
      rw [← Real.log_exp (-β)]
      exact Real.log_le_log hpos hle_exp
    calc -(xm / β) * Real.log (1 - q * ((α - 1) * (Real.exp β - 1) + β) /
            ((α - 1) * Real.exp β))
        ≤ -(xm / β) * (-β) := mul_le_mul_of_nonneg_left hlog_le (le_of_lt hcoef)
      _ = xm := by field_simp [hβ]
  · have hden_pos : 0 < (α - 1) * (Real.exp β - 1) + β := by
      nlinarith [Real.one_lt_exp_iff.mpr hgt]
    have hfac_pos : 0 ≤ ((α - 1) * (Real.exp β - 1) + β) / ((α - 1) * Real.exp β) :=
      le_of_lt (div_pos hden_pos (mul_pos hα1 (Real.exp_pos β)))
    have hle1 : 1 - q * ((α - 1) * (Real.exp β - 1) + β) / ((α - 1) * Real.exp β) ≤ 1 := by
      have : 0 ≤ q * ((α - 1) * (Real.exp β - 1) + β) / ((α - 1) * Real.exp β) :=
        div_nonneg (mul_nonneg hq0 (le_of_lt hden_pos))
          (mul_nonneg (le_of_lt hα1) (Real.exp_nonneg β))
      linarith
    have hge_exp : Real.exp (-β) ≤
        1 - q * ((α - 1) * (Real.exp β - 1) + β) / ((α - 1) * Real.exp β) := by
      have hprod := mul_le_mul_of_nonneg_right hq hfac_pos
      have : q * ((α - 1) * (Real.exp β - 1) + β) / ((α - 1) * Real.exp β) =
          q * (((α - 1) * (Real.exp β - 1) + β) / ((α - 1) * Real.exp β)) := by ring
      rw [this]
      linarith
    have hpos : 0 < 1 - q * ((α - 1) * (Real.exp β - 1) + β) / ((α - 1) * Real.exp β) :=
      lt_of_lt_of_le (Real.exp_pos (-β)) hge_exp
    have hcoef : -(xm / β) < 0 := by have := div_pos hxm hgt; linarith
    refine ⟨hpos, mul_nonneg_of_nonpos_of_nonpos (le_of_lt hcoef)
      (Real.log_nonpos (le_of_lt hpos) hle1), ?_⟩
    have hlog_ge : -β ≤ Real.log (1 - q * ((α - 1) * (Real.exp β - 1) + β) /
        ((α - 1) * Real.exp β)) := by
      rw [← Real.log_exp (-β)]
      exact Real.log_le_log (Real.exp_pos (-β)) hge_exp
    calc -(xm / β) * Real.log (1 - q * ((α - 1) * (Real.exp β - 1) + β) /
            ((α - 1) * Real.exp β))
        ≤ -(xm / β) * (-β) := mul_le_mul_of_nonpos_left hlog_ge (le_of_lt hcoef)
      _ = xm := by field_simp [hβ]

/-- Right-inverse identity `expParetoCDF α xm β (expParetoInvCDF α xm β q) = q` for all
$q \in [0, 1)$ (`Eqs. (54)–(55)` of `arXiv:2309.09589v1`). -/
theorem expParetoCDF_expParetoInvCDF {α xm β q : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) (hβ : β ≠ 0) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    expParetoCDF α xm β (expParetoInvCDF α xm β q) = q := by
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα)
  have hden : (α - 1) * (Real.exp β - 1) + β ≠ 0 := expPareto_denom_ne_zero hα hβ
  rw [expParetoInvCDF_def]
  split_ifs with hq
  · have hb := expParetoInvCDF_core_bounds hα hxm hβ hq0 hq
    rw [expParetoCDF_of_mem_Icc hb.2.1 hb.2.2]
    have harg : -β * (-(xm / β) *
        Real.log (1 + q * (Real.exp (-β) * (α - β - 1) / (α - 1) - 1))) / xm =
        Real.log (1 + q * (Real.exp (-β) * (α - β - 1) / (α - 1) - 1)) := by
      field_simp [ne_of_gt hxm, hβ]
    rw [harg, Real.exp_log hb.1, expParetoInvCDF_core_arg_eq hα]
    field_simp [hα1, ne_of_gt (Real.exp_pos β), hden]
    ring
  · push Not at hq
    have hratio : 0 < β / ((α - 1) * (Real.exp β - 1) + β) := beta_div_expPareto_denom_pos hα hβ
    set B := (1 - q) * ((α - 1) * Real.exp β - α + β + 1) / β
    have hbase_eq : B = (1 - q) / (β / ((α - 1) * (Real.exp β - 1) + β)) := by
      dsimp only [B]
      field_simp [hβ, hden]
      ring
    have hbase_pos : 0 < B := by rw [hbase_eq]; exact div_pos (sub_pos.mpr hq1) hratio
    have hbase_lt_one : B < 1 := by rw [hbase_eq, div_lt_one hratio]; linarith
    have hexp_neg : 1 / (1 - α) < 0 := div_neg_of_pos_of_neg zero_lt_one (by linarith)
    have hpow_gt_one : 1 < B ^ (1 / (1 - α)) := by
      have h1 := Real.rpow_lt_rpow_of_neg hbase_pos hbase_lt_one hexp_neg
      rwa [Real.one_rpow] at h1
    have hgt_xm : xm < xm * B ^ (1 / (1 - α)) := by nlinarith
    rw [expParetoCDF_of_gt hxm hgt_xm]
    have hdiv : xm / (xm * B ^ (1 / (1 - α))) = (B ^ (1 / (1 - α)))⁻¹ := by
      field_simp [ne_of_gt hxm]
    rw [hdiv, Real.inv_rpow (rpow_nonneg (le_of_lt hbase_pos) _) (α - 1),
      ← Real.rpow_mul (le_of_lt hbase_pos)]
    have hexp : 1 / (1 - α) * (α - 1) = -1 := by
      have h1α : 1 - α ≠ 0 := by linarith
      field_simp [h1α]
      ring
    rw [hexp, Real.rpow_neg_one, inv_inv, hbase_eq]
    have hden' : β + (α - 1) * (Real.exp β - 1) = (α - 1) * (Real.exp β - 1) + β := by ring
    rw [hden']
    field_simp [hden, ne_of_gt hratio]
    ring

/-- Left-inverse identity `expParetoInvCDF α xm β (expParetoCDF α xm β x) = x` for all $x > 0$
(`Eqs. (54)–(55)` of `arXiv:2309.09589v1`). -/
theorem expParetoInvCDF_expParetoCDF {α xm β x : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) (hβ : β ≠ 0) (hx : 0 < x) :
    expParetoInvCDF α xm β (expParetoCDF α xm β x) = x := by
  have hmem := expParetoCDF_mem_Ioo_of_pos hα hxm hβ hx
  have hcdf_eq := expParetoCDF_expParetoInvCDF hα hxm hβ (le_of_lt hmem.1) hmem.2
  have hinv_pos : 0 < expParetoInvCDF α xm β (expParetoCDF α xm β x) := by
    rw [expParetoInvCDF_def]
    split_ifs with hq
    · have hb := expParetoInvCDF_core_bounds hα hxm hβ (le_of_lt hmem.1) hq
      rcases eq_or_lt_of_le hb.2.1 with h0 | hpos
      · exfalso
        have hq0 : expParetoCDF α xm β (expParetoInvCDF α xm β (expParetoCDF α xm β x)) = 0 := by
          rw [expParetoInvCDF_def, ite_eq_left_iff.mpr (fun hnot ↦ absurd hq hnot), ← h0,
            expParetoCDF_of_mem_Icc le_rfl (le_of_lt hxm)]
          simp
        rw [hcdf_eq] at hq0
        linarith [hmem.1]
      · exact hpos
    · have hratio : 0 < β / ((α - 1) * (Real.exp β - 1) + β) := beta_div_expPareto_denom_pos hα hβ
      have hbase_eq : ((1 - expParetoCDF α xm β x) * ((α - 1) * Real.exp β - α + β + 1) / β) =
          (1 - expParetoCDF α xm β x) / (β / ((α - 1) * (Real.exp β - 1) + β)) := by
        field_simp [hβ, expPareto_denom_ne_zero hα hβ]
        ring
      have hbase_pos :
          0 < ((1 - expParetoCDF α xm β x) * ((α - 1) * Real.exp β - α + β + 1) / β) := by
        rw [hbase_eq]
        exact div_pos (sub_pos.mpr hmem.2) hratio
      exact mul_pos hxm (rpow_pos_of_pos hbase_pos _)
  exact (strictMonoOn_expParetoCDF_Ioi hα hxm hβ).injOn hinv_pos hx hcdf_eq

/-- Exact quantile function of `expParetoMeasure α xm β` on $(0, 1)$
(`Eq. (55)` of `arXiv:2309.09589v1`). -/
theorem quantile_expParetoMeasure_eq {α xm β q : ℝ}
    (hα : 1 < α) (hxm : 0 < xm) (hβ : β ≠ 0) (hq : q ∈ Ioo 0 1) :
    (expParetoMeasure α xm β).quantile q = expParetoInvCDF α xm β q := by
  have hcdf_fun : ProbabilityTheory.cdf (expParetoMeasure α xm β) = expParetoCDF α xm β := by
    ext t
    exact cdf_expParetoMeasure_eq hα hxm hβ t
  have hmono : StrictMonoOn (ProbabilityTheory.cdf (expParetoMeasure α xm β))
      (ProbabilityTheory.cdf (expParetoMeasure α xm β) ⁻¹' Ioo 0 1) := by
    rw [hcdf_fun]
    refine (strictMonoOn_expParetoCDF_Ioi hα hxm hβ).mono fun t ht ↦ ?_
    simp only [mem_preimage, mem_Ioo] at ht
    simp only [mem_Ioi]
    by_contra hle
    push Not at hle
    rcases lt_or_eq_of_le hle with hlt | rfl
    · rw [expParetoCDF_of_neg hlt] at ht
      linarith [ht.1]
    · rw [expParetoCDF_of_mem_Icc le_rfl (le_of_lt hxm)] at ht
      simp at ht
  refine MeasureTheory.Measure.quantile_eq_of_cdf_eq (expParetoMeasure α xm β) hmono ?_ hq
  rw [hcdf_fun]
  exact expParetoCDF_expParetoInvCDF hα hxm hβ (le_of_lt hq.1) hq.2

/-- Counterexample witnessing that the unswapped branch assignment in Eq. (55) (lines 913–921)
of `arXiv:2309.09589v1` fails to invert `expParetoCDF`: at $\alpha = 2$, $\beta = 1$,
$x_{\min} = 1$, $q = 0$, the threshold $1 - \beta/((\alpha - 1)(e^\beta - 1) + \beta) =
1 - e^{-1} > 0$, so the paper's first branch evaluates the Pareto tail formula at $q = 0$,
yielding $e^{-1} \ne 0$, whereas `expParetoCDF 2 1 1 0 = 0` and
`expParetoCDF 2 1 1 (Real.exp (-1)) ≠ 0`. -/
theorem expPareto_invCDF_swapped_branch_counterexample :
    let α : ℝ := 2;
    let β : ℝ := 1;
    let xm : ℝ := 1;
    let q : ℝ := 0;
    let paperUnswappedInvCDF : ℝ :=
      if q ≤ 1 - β / ((α - 1) * (Real.exp β - 1) + β) then
        xm * ((1 - q) * ((α - 1) * Real.exp β - α + β + 1) / β) ^ (1 / (1 - α))
      else
        -(xm / β) * Real.log (1 + q * (Real.exp (-β) * (α - β - 1) / (α - 1) - 1));
    q ≤ 1 - β / ((α - 1) * (Real.exp β - 1) + β) ∧
      paperUnswappedInvCDF = Real.exp (-1) ∧
      paperUnswappedInvCDF ≠ 0 ∧
      expParetoCDF α xm β 0 = 0 ∧
      expParetoCDF α xm β paperUnswappedInvCDF ≠ 0 := by
  dsimp only
  have hthr : (0 : ℝ) ≤ 1 - 1 / ((2 - 1) * (Real.exp 1 - 1) + 1) := by
    have h1 : (2 - 1) * (Real.exp 1 - 1) + 1 = Real.exp 1 := by ring
    rw [h1]
    have : 1 / Real.exp 1 ≤ 1 := (div_le_one (Real.exp_pos 1)).mpr (Real.one_le_exp zero_le_one)
    linarith
  have hunswapped :
      (if (0 : ℝ) ≤ 1 - 1 / ((2 - 1) * (Real.exp 1 - 1) + 1) then
        (1 : ℝ) * ((1 - 0) * ((2 - 1) * Real.exp 1 - 2 + 1 + 1) / 1) ^ (1 / ((1 : ℝ) - 2))
      else
        -(1 / 1) * Real.log (1 + 0 * (Real.exp (-1) * (2 - 1 - 1) / (2 - 1) - 1))) =
      Real.exp (-1) := by
    simp only [hthr, ↓reduceIte]
    have hbase : (1 - (0 : ℝ)) * ((2 - 1) * Real.exp 1 - 2 + 1 + 1) / 1 = Real.exp 1 := by ring
    have hexp : (1 : ℝ) / ((1 : ℝ) - 2) = -1 := by norm_num
    rw [hbase, hexp, one_mul, Real.rpow_neg_one, Real.exp_neg]
  refine ⟨hthr, hunswapped, ?_, ?_, ?_⟩
  · rw [hunswapped]; exact ne_of_gt (Real.exp_pos (-1))
  · rw [expParetoCDF_of_mem_Icc le_rfl zero_le_one]; simp
  · rw [hunswapped, expParetoCDF_of_mem_Icc (le_of_lt (Real.exp_pos (-1)))
      (Real.exp_le_one_iff.mpr (by norm_num))]
    have hden : (2 - 1) * (Real.exp 1 - 1) + 1 = Real.exp 1 := by ring
    rw [hden]
    have hcoeff : ((2 - 1) * Real.exp 1) / Real.exp 1 = 1 := by
      field_simp [ne_of_gt (Real.exp_pos 1)]
      ring
    rw [hcoeff, one_mul]
    intro h0
    have h1 : Real.exp (-1 * Real.exp (-1) / 1) = 1 := by linarith
    rw [Real.exp_eq_one_iff] at h1
    have hpos : 0 < Real.exp (-1) := Real.exp_pos (-1)
    linarith

end Papers.arxiv_2309_09589

