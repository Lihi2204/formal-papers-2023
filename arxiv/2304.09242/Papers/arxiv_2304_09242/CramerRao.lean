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

public import PaperLib.InformationTheory.FisherInformation.DataProcessing.CramerRao
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2304_09242.PricesTheorem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts

/-!
# Fisher Information, Cramér–Rao Bound, SNR Scaling, and Non-Gaussian Variance

This module formalizes Section 4 of Zhili Xiao and Shantanu Chakrabartty, *"A Framework for
Analyzing Cross-correlators using Price's Theorem and Piecewise-Linear Decomposition"*
(`arXiv:2304.09242v1`):

1. **Bivariate Normal Log-Likelihood, Score, and Fisher Information** (`\label{eqn:loglikelihood}`,
   Eqs. `(33)`–`(35)`): closed-form log-likelihood `bivariateNormalLogLik`, score function
   `bivariateNormalCorrScoreFun`, second-derivative expectation identity
   `integral_neg_secondDeriv_bivariateNormalLogLik_eq`, quadratic-mean differentiability
   `hasScoreAt_bivariateNormalLaw`, and Fisher information $I(R) = \frac{1 + R^2}{(1 - R^2)^2}$
   (`toReal_fisherInfo_bivariateNormalLaw`).
2. **Cross-Correlation Cramér–Rao Bound (`\label{CRB_lem}`, Eqs. `(32)`, `(36)`)**: tensorization to
   $N$ i.i.d. bivariate normal sample pairs (`toReal_fisherInfo_pi_bivariateNormalLaw`) and the
   unbiased variance lower bound $\mathrm{Var}(\hat{R}) \ge \frac{(1 - R^2)^2}{N(1 + R^2)}$
   (`cramerRao_bivariateNormal_corr`) via
   `InformationTheory.HasScoreAt.inv_fisherInfo_le_variance_of_unbiased`.
3. **Signal-to-Noise Ratio (`\label{sec:true corr results}`, Eq. `(43)`)**: definition of
   $\mathrm{SNR} = 20 \log_{10}(1 / \bar{\sigma})$ (`correlatorSNR`) and the
   $10 \log_{10} 2 \approx 3\text{ dB}$ gain when doubling sample length $N$
   (`correlatorSNR_div_sqrt_two`, `three_lt_ten_mul_logb_ten_two`).
4. **Empirical Correlator Variance on Gaussian vs. Jointly Uniform Inputs**
   (`\label{sec:Non-Gaussian exp}`, Eq. `(44)`): exact variance identity
   `variance_mul_eq_integral_sq_mul_sq_sub`, yielding $1 + R^2$ for the standard bivariate normal
   distribution (`variance_mul_coords_bivariateNormalLaw`) and $1 - \frac{1}{5} R^2$ for the
   symmetric jointly uniform distribution (`variance_mul_coords_correlatedUniformLaw`).

## Main declarations

* `Papers.arxiv_2304_09242.bivariateNormalLogLik`,
  `Papers.arxiv_2304_09242.bivariateNormalLogLik_eq_log_pdf`,
  `Papers.arxiv_2304_09242.bivariateNormalCorrScoreFun`,
  `Papers.arxiv_2304_09242.integral_neg_secondDeriv_bivariateNormalLogLik_eq`: bivariate normal
  log-likelihood and derivatives.
* `Papers.arxiv_2304_09242.bivariateNormalCorrScore`,
  `Papers.arxiv_2304_09242.hasScoreAt_bivariateNormalLaw`,
  `Papers.arxiv_2304_09242.toReal_fisherInfo_bivariateNormalLaw`,
  `Papers.arxiv_2304_09242.toReal_fisherInfo_pi_bivariateNormalLaw`,
  `Papers.arxiv_2304_09242.cramerRao_bivariateNormal_corr`: Lemma 5.
* `Papers.arxiv_2304_09242.correlatorSNR`,
  `Papers.arxiv_2304_09242.correlatorSNR_div_sqrt_two`,
  `Papers.arxiv_2304_09242.three_lt_ten_mul_logb_ten_two`: SNR doubling rule.
* `Papers.arxiv_2304_09242.variance_mul_eq_integral_sq_mul_sq_sub`,
  `Papers.arxiv_2304_09242.variance_mul_coords_bivariateNormalLaw`,
  `Papers.arxiv_2304_09242.uniformSymmetricLaw`,
  `Papers.arxiv_2304_09242.correlatedUniformLaw`,
  `Papers.arxiv_2304_09242.pearsonCorr_coords_correlatedUniformLaw`,
  `Papers.arxiv_2304_09242.variance_mul_coords_correlatedUniformLaw`: empirical correlator
  variance comparison.

## Source correspondence

* `\label{CRB_lem}`, `\label{eqn:loglikelihood}` (`template.tex`, lines 478–503):
  `bivariateNormalLogLik`, `bivariateNormalCorrScoreFun`, `hasScoreAt_bivariateNormalLaw`,
  `toReal_fisherInfo_bivariateNormalLaw`, `cramerRao_bivariateNormal_corr`.
* SNR formula and 3 dB gain (`template.tex`, lines 559–563):
  `correlatorSNR`, `correlatorSNR_div_sqrt_two`, `three_lt_ten_mul_logb_ten_two`.
* Empirical correlator variance ($1 + R^2$ vs. $1 - \frac{1}{5} R^2$)
  (`template.tex`, lines 579–586):
  `variance_mul_eq_integral_sq_mul_sq_sub`, `variance_mul_coords_bivariateNormalLaw`,
  `correlatedUniformLaw`, `variance_mul_coords_correlatedUniformLaw`.

## Formalization Notes

* Cramér–Rao bound denominator (`template.tex`, Eq. `(36)`, line 501): the paper writes
  $\sigma^2(\hat{R}) \ge \frac{1}{I(R)} = \frac{(1 - R^2)^2}{N(1 + R^2)}$, omitting the factor $N$
  in the middle expression $\frac{1}{N I(R)}$ (line 499 correctly states that total Fisher
  information for $N$ i.i.d. samples is the sum $N I(R)$). `toReal_fisherInfo_pi_bivariateNormalLaw`
  and `cramerRao_bivariateNormal_corr` formalize the exact $N$-sample Fisher information $N I(R)$
  and lower bound $\frac{(1 - R^2)^2}{N(1 + R^2)}$.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2304_09242

/-! ### 1. Bivariate Normal Log-Likelihood, Score, and Fisher Information -/

section BivariateNormalScore

/-- Log-likelihood function
$l(x, y; R) = -\log(2\pi) - \log\sqrt{1 - R^2} - \frac{x^2 + y^2 - 2Rxy}{2(1 - R^2)}$
of a single standard bivariate normal sample pair. -/
def bivariateNormalLogLik (R x y : ℝ) : ℝ :=
  -Real.log (2 * Real.pi) - Real.log √(1 - R ^ 2) -
    (x ^ 2 + y ^ 2 - 2 * R * x * y) / (2 * (1 - R ^ 2))

/-- Definitional unfolding of `bivariateNormalLogLik`. -/
theorem bivariateNormalLogLik_def (R x y : ℝ) :
    bivariateNormalLogLik R x y =
      -Real.log (2 * Real.pi) - Real.log √(1 - R ^ 2) -
        (x ^ 2 + y ^ 2 - 2 * R * x * y) / (2 * (1 - R ^ 2)) := rfl

/-- For $R \in (-1, 1)$, `bivariateNormalLogLik R x y` equals $\log p(x, y; R)$. -/
theorem bivariateNormalLogLik_eq_log_pdf {R : ℝ} (hR : R ∈ Set.Ioo (-1) 1) (x y : ℝ) :
    bivariateNormalLogLik R x y = Real.log (bivariateNormalPDF R x y) := by
  have h1 : 0 < 1 - R ^ 2 := by nlinarith [hR.1, hR.2]
  have h2pi : (2 * Real.pi) ≠ 0 := by positivity
  have hsqrt : √(1 - R ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  rw [bivariateNormalLogLik_def, bivariateNormalPDF_def,
    Real.log_mul (inv_ne_zero (mul_ne_zero h2pi hsqrt)) (Real.exp_ne_zero _),
    Real.log_inv, Real.log_mul h2pi hsqrt, Real.log_exp]
  ring

/-- Pointwise score function $\frac{\partial l(x, y; R)}{\partial R} =
\frac{R(1 - R^2) + (1 + R^2)xy - R(x^2 + y^2)}{(1 - R^2)^2}$. -/
def bivariateNormalCorrScoreFun (R x y : ℝ) : ℝ :=
  (R * (1 - R ^ 2) + (1 + R ^ 2) * (x * y) - R * (x ^ 2 + y ^ 2)) / (1 - R ^ 2) ^ 2

/-- Definitional unfolding of `bivariateNormalCorrScoreFun`. -/
theorem bivariateNormalCorrScoreFun_def (R x y : ℝ) :
    bivariateNormalCorrScoreFun R x y =
      (R * (1 - R ^ 2) + (1 + R ^ 2) * (x * y) - R * (x ^ 2 + y ^ 2)) / (1 - R ^ 2) ^ 2 := rfl

/-- Pointwise second derivative $\frac{\partial^2 l(x, y; R)}{\partial R^2}$ of the bivariate normal
log-likelihood with respect to $R$. -/
def bivariateNormalCorrSecondDerivFun (R x y : ℝ) : ℝ :=
  ((1 - R ^ 4) + 2 * R * (3 + R ^ 2) * (x * y) - (1 + 3 * R ^ 2) * (x ^ 2 + y ^ 2)) /
    (1 - R ^ 2) ^ 3

/-- Definitional unfolding of `bivariateNormalCorrSecondDerivFun`. -/
theorem bivariateNormalCorrSecondDerivFun_def (R x y : ℝ) :
    bivariateNormalCorrSecondDerivFun R x y =
      ((1 - R ^ 4) + 2 * R * (3 + R ^ 2) * (x * y) - (1 + 3 * R ^ 2) * (x ^ 2 + y ^ 2)) /
        (1 - R ^ 2) ^ 3 := rfl

/-- First derivative of $R \mapsto l(x, y; R)$ on $(-1, 1)$. -/
theorem hasDerivAt_bivariateNormalLogLik {R : ℝ} (hR : R ∈ Set.Ioo (-1) 1) (x y : ℝ) :
    HasDerivAt (fun r ↦ bivariateNormalLogLik r x y) (bivariateNormalCorrScoreFun R x y) R := by
  have h1 : 0 < 1 - R ^ 2 := by nlinarith [hR.1, hR.2]
  have h1_ne : 1 - R ^ 2 ≠ 0 := h1.ne'
  have hsqrt_pos : 0 < √(1 - R ^ 2) := Real.sqrt_pos.mpr h1
  have hbase : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (-2 * R) R := by
    simpa using ((hasDerivAt_id R).pow 2).const_sub (1 : ℝ)
  have hlog : HasDerivAt (fun r : ℝ ↦ Real.log √(1 - r ^ 2))
      ((-2 * R) / (2 * √(1 - R ^ 2)) / √(1 - R ^ 2)) R :=
    (hbase.sqrt h1_ne).log hsqrt_pos.ne'
  have hnum : HasDerivAt (fun r : ℝ ↦ x ^ 2 + y ^ 2 - 2 * r * x * y) (-2 * x * y) R := by
    have hmul : HasDerivAt (fun r : ℝ ↦ 2 * r * x * y) (2 * x * y) R := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (((hasDerivAt_id R).const_mul (2 : ℝ)).mul_const x).mul_const y
    simpa using hmul.const_sub (x ^ 2 + y ^ 2)
  have hden : HasDerivAt (fun r : ℝ ↦ 2 * (1 - r ^ 2)) (2 * (-2 * R)) R :=
    hbase.const_mul 2
  have hquot := hnum.div hden (mul_ne_zero two_ne_zero h1_ne)
  have htot := ((hasDerivAt_const R (-Real.log (2 * Real.pi))).sub hlog).sub hquot
  have hfn : (fun r ↦ bivariateNormalLogLik r x y) =
      (((fun _ : ℝ ↦ -Real.log (2 * Real.pi)) - fun r ↦ Real.log √(1 - r ^ 2)) -
        (fun r ↦ x ^ 2 + y ^ 2 - 2 * r * x * y) / fun r ↦ 2 * (1 - r ^ 2)) := by
    ext r; simp [bivariateNormalLogLik_def]
  rw [hfn]
  convert htot using 1
  rw [bivariateNormalCorrScoreFun_def]
  have hsq : √(1 - R ^ 2) ^ 2 = 1 - R ^ 2 := Real.sq_sqrt h1.le
  rw [div_div, show 2 * √(1 - R ^ 2) * √(1 - R ^ 2) = 2 * √(1 - R ^ 2) ^ 2 by ring, hsq]
  field_simp [h1_ne]
  ring

/-- Second derivative of $R \mapsto l(x, y; R)$ on $(-1, 1)$. -/
theorem hasDerivAt_bivariateNormalCorrScoreFun {R : ℝ} (hR : R ∈ Set.Ioo (-1) 1) (x y : ℝ) :
    HasDerivAt (fun r ↦ bivariateNormalCorrScoreFun r x y)
      (bivariateNormalCorrSecondDerivFun R x y) R := by
  have h1 : 0 < 1 - R ^ 2 := by nlinarith [hR.1, hR.2]
  have h1_ne : 1 - R ^ 2 ≠ 0 := h1.ne'
  have hbase : HasDerivAt (fun r : ℝ ↦ 1 - r ^ 2) (-2 * R) R := by
    simpa using ((hasDerivAt_id R).pow 2).const_sub (1 : ℝ)
  have hnum : HasDerivAt
      (fun r : ℝ ↦ r * (1 - r ^ 2) + (1 + r ^ 2) * (x * y) - r * (x ^ 2 + y ^ 2))
      ((1 * (1 - R ^ 2) + R * (-2 * R)) + (2 * R * (x * y)) - 1 * (x ^ 2 + y ^ 2)) R := by
    have h1' : HasDerivAt (fun r : ℝ ↦ r * (1 - r ^ 2)) (1 * (1 - R ^ 2) + R * (-2 * R)) R :=
      (hasDerivAt_id R).mul hbase
    have h2' : HasDerivAt (fun r : ℝ ↦ (1 + r ^ 2) * (x * y)) (2 * R * (x * y)) R := by
      simpa using (((hasDerivAt_id R).pow 2).const_add (1 : ℝ)).mul_const (x * y)
    have h3' : HasDerivAt (fun r : ℝ ↦ r * (x ^ 2 + y ^ 2)) (1 * (x ^ 2 + y ^ 2)) R :=
      (hasDerivAt_id R).mul_const (x ^ 2 + y ^ 2)
    exact (h1'.add h2').sub h3'
  have hden : HasDerivAt (fun r : ℝ ↦ (1 - r ^ 2) ^ 2) (2 * (1 - R ^ 2) ^ 1 * (-2 * R)) R :=
    hbase.pow 2
  have hquot := hnum.div hden (pow_ne_zero 2 h1_ne)
  have hfn : (fun r ↦ bivariateNormalCorrScoreFun r x y) =
      (fun r ↦ r * (1 - r ^ 2) + (1 + r ^ 2) * (x * y) - r * (x ^ 2 + y ^ 2)) /
        fun r ↦ (1 - r ^ 2) ^ 2 := by
    ext r; simp [bivariateNormalCorrScoreFun_def]
  rw [hfn]
  convert hquot using 1
  rw [bivariateNormalCorrSecondDerivFun_def]
  field_simp [h1_ne]
  ring

/-- Derivative of $R \mapsto p(x, y; R)$ on $(-1, 1)$:
$\frac{\partial p}{\partial R}(x, y; R) = s(x, y; R) p(x, y; R)$. -/
theorem hasDerivAt_bivariateNormalPDF {R : ℝ} (hR : R ∈ Set.Ioo (-1) 1) (x y : ℝ) :
    HasDerivAt (fun r ↦ bivariateNormalPDF r x y)
      (bivariateNormalCorrScoreFun R x y * bivariateNormalPDF R x y) R := by
  have hev : (fun r ↦ bivariateNormalPDF r x y) =ᶠ[𝓝 R]
      (Real.exp ∘ fun r ↦ bivariateNormalLogLik r x y) := by
    filter_upwards [Ioo_mem_nhds hR.1 hR.2] with r hr
    dsimp only [Function.comp_apply]
    rw [bivariateNormalLogLik_eq_log_pdf hr, Real.exp_log]
    have h1 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    rw [bivariateNormalPDF_def]
    positivity
  have h1 := ((Real.hasDerivAt_exp (bivariateNormalLogLik R x y)).comp R
    (hasDerivAt_bivariateNormalLogLik hR x y)).congr_of_eventuallyEq hev
  rw [bivariateNormalLogLik_eq_log_pdf hR, Real.exp_log] at h1
  · simpa [mul_comm] using h1
  · have h1' : 0 < 1 - R ^ 2 := by nlinarith [hR.1, hR.2]
    rw [bivariateNormalPDF_def]
    positivity

private lemma poly_bound_exp_growth (C₀ : ℝ) (hC₀ : 0 ≤ C₀) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 ≤ B ∧
      ∀ x y : ℝ,
        C₀ * (1 + x ^ 2 + y ^ 2) ^ 2 ≤ C * Real.exp (B * (|x| + |y|)) := by
  refine ⟨C₀ * 4, 4, by positivity, by positivity, fun x y ↦ ?_⟩
  set s : ℝ := |x| + |y|
  have hs0 : 0 ≤ s := by positivity
  have hx : x ^ 2 ≤ s ^ 2 := by
    have : |x| ≤ s := le_add_of_nonneg_right (abs_nonneg y)
    nlinarith [sq_abs x, abs_nonneg x]
  have hy : y ^ 2 ≤ s ^ 2 := by
    have : |y| ≤ s := le_add_of_nonneg_left (abs_nonneg x)
    nlinarith [sq_abs y, abs_nonneg y]
  have hexp : 1 + s ≤ Real.exp s := by linarith [Real.add_one_le_exp s]
  have hp4 : (1 + s) ^ 4 ≤ Real.exp (4 * s) := by
    calc (1 + s) ^ 4 ≤ (Real.exp s) ^ 4 := by gcongr
      _ = Real.exp (4 * s) := by rw [← Real.exp_nat_mul]; ring_nf
  have hpoly : (1 + x ^ 2 + y ^ 2) ^ 2 ≤ 4 * (1 + s) ^ 4 := by
    nlinarith [sq_nonneg s, sq_nonneg (s ^ 2 - 1)]
  calc C₀ * (1 + x ^ 2 + y ^ 2) ^ 2
      ≤ C₀ * (4 * (1 + s) ^ 4) := mul_le_mul_of_nonneg_left hpoly hC₀
    _ ≤ C₀ * (4 * Real.exp (4 * s)) := by gcongr
    _ = (C₀ * 4) * Real.exp (4 * s) := by ring

private lemma memLp_coord_bivariateNormalLaw {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) (i : Fin 2) :
    MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) 2 (bivariateNormalLaw R) := by
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) := by fun_prop
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  obtain ⟨C, B, hC, hB, hdom⟩ := poly_bound_exp_growth 1 zero_le_one
  have hcont_g : Continuous (Function.uncurry fun x y : ℝ ↦
      ‖(WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then x else y)) i‖ ^ 2) := by
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte, Real.norm_eq_abs, sq_abs]; fun_prop
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Real.norm_eq_abs, sq_abs]
      fun_prop
  refine (integrable_of_exp_growth_bivariateNormalLaw
    (G := fun x y : ℝ ↦ ‖(WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then x else y)) i‖ ^ 2)
    hcont_g hC hB (fun x y ↦ ?_) hR).congr (ae_of_all _ fun z ↦ ?_)
  · rw [abs_of_nonneg (sq_nonneg _)]
    have hi : ‖(WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then x else y)) i‖ ^ 2 ≤
        1 * (1 + x ^ 2 + y ^ 2) ^ 2 := by
      fin_cases i
      · change |x| ^ 2 ≤ 1 * (1 + x ^ 2 + y ^ 2) ^ 2
        rw [sq_abs]; nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (x ^ 2)]
      · change |y| ^ 2 ≤ 1 * (1 + x ^ 2 + y ^ 2) ^ 2
        rw [sq_abs]; nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (y ^ 2)]
    exact hi.trans (hdom x y)
  · fin_cases i <;> rfl

private lemma integral_sq_coord_zero_bivariateNormalLaw {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    ∫ z : EuclideanSpace ℝ (Fin 2), z 0 ^ 2 ∂(bivariateNormalLaw R) = 1 := by
  have hv := variance_coord_zero_bivariateNormalLaw hR
  rw [variance_of_integral_eq_zero (memLp_coord_bivariateNormalLaw hR 0).aemeasurable
    (integral_coord_zero_bivariateNormalLaw R)] at hv
  exact hv

private lemma integral_sq_coord_one_bivariateNormalLaw {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    ∫ z : EuclideanSpace ℝ (Fin 2), z 1 ^ 2 ∂(bivariateNormalLaw R) = 1 := by
  have hv := variance_coord_one_bivariateNormalLaw hR
  rw [variance_of_integral_eq_zero (memLp_coord_bivariateNormalLaw hR 1).aemeasurable
    (integral_coord_one_bivariateNormalLaw R)] at hv
  exact hv

/-- Second-derivative Fisher information identity:
$I(R) = -\mathbb{E}\left[\frac{\partial^2 l(X, Y; R)}{\partial R^2}\right] =
\frac{1 + R^2}{(1 - R^2)^2}$. -/
theorem integral_neg_secondDeriv_bivariateNormalLogLik_eq {R : ℝ} (hR : R ∈ Set.Ioo (-1) 1) :
    -∫ z : EuclideanSpace ℝ (Fin 2),
      bivariateNormalCorrSecondDerivFun R (z 0) (z 1) ∂(bivariateNormalLaw R) =
      (1 + R ^ 2) / (1 - R ^ 2) ^ 2 := by
  have h1 : 0 < 1 - R ^ 2 := by nlinarith [hR.1, hR.2]
  have hR_icc : R ∈ Set.Icc (-1) 1 := ⟨hR.1.le, hR.2.le⟩
  have hm0 := memLp_coord_bivariateNormalLaw hR_icc 0
  have hm1 := memLp_coord_bivariateNormalLaw hR_icc 1
  have h01 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 1) (bivariateNormalLaw R) :=
    hm0.integrable_mul hm1
  have h00 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2) (bivariateNormalLaw R) :=
    hm0.integrable_sq
  have h11 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 ^ 2) (bivariateNormalLaw R) :=
    hm1.integrable_sq
  have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      bivariateNormalCorrSecondDerivFun R (z 0) (z 1)) =
      fun z ↦ ((1 - R ^ 4) / (1 - R ^ 2) ^ 3) +
        (2 * R * (3 + R ^ 2) / (1 - R ^ 2) ^ 3) * (z 0 * z 1) -
        ((1 + 3 * R ^ 2) / (1 - R ^ 2) ^ 3) * (z 0 ^ 2 + z 1 ^ 2) := by
    ext z; rw [bivariateNormalCorrSecondDerivFun_def]; ring
  have hlin1 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ((1 - R ^ 4) / (1 - R ^ 2) ^ 3) +
        (2 * R * (3 + R ^ 2) / (1 - R ^ 2) ^ 3) * (z 0 * z 1)) (bivariateNormalLaw R) :=
    (integrable_const _).add (h01.const_mul _)
  have hlin2 : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ((1 + 3 * R ^ 2) / (1 - R ^ 2) ^ 3) * (z 0 ^ 2 + z 1 ^ 2)) (bivariateNormalLaw R) :=
    (h00.add h11).const_mul _
  rw [hfun, integral_sub hlin1 hlin2,
    integral_add (integrable_const _) (h01.const_mul _), integral_const, probReal_univ, one_smul,
    integral_const_mul, integral_const_mul, integral_add h00 h11,
    integral_mul_coords_bivariateNormalLaw hR_icc,
    integral_sq_coord_zero_bivariateNormalLaw hR_icc,
    integral_sq_coord_one_bivariateNormalLaw hR_icc]
  field_simp [h1.ne']
  ring

/-- Square-integrability of `bivariateNormalCorrScoreFun R (z 0) (z 1)` under
`bivariateNormalLaw R` for $R \in (-1, 1)$. -/
theorem memLp_bivariateNormalCorrScoreFun {R : ℝ} (hR : R ∈ Set.Ioo (-1) 1) :
    MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ bivariateNormalCorrScoreFun R (z 0) (z 1))
      2 (bivariateNormalLaw R) := by
  have h1 : 0 < 1 - R ^ 2 := by nlinarith [hR.1, hR.2]
  have hR_abs : |R| ≤ 1 := abs_le.mpr ⟨hR.1.le, hR.2.le⟩
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      bivariateNormalCorrScoreFun R (z 0) (z 1)) := by
    simp only [bivariateNormalCorrScoreFun_def]; fun_prop
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  set C₀ : ℝ := (2 / (1 - R ^ 2) ^ 2) ^ 2
  obtain ⟨C, B, hC, hB, hdom⟩ := poly_bound_exp_growth C₀ (sq_nonneg _)
  have hcont_g : Continuous
      (Function.uncurry fun x y : ℝ ↦ bivariateNormalCorrScoreFun R x y ^ 2) := by
    unfold Function.uncurry bivariateNormalCorrScoreFun; fun_prop
  refine (integrable_of_exp_growth_bivariateNormalLaw
    (G := fun x y : ℝ ↦ bivariateNormalCorrScoreFun R x y ^ 2)
    hcont_g hC hB (fun x y ↦ ?_) ⟨hR.1.le, hR.2.le⟩).congr (ae_of_all _ fun z ↦ ?_)
  · rw [abs_of_nonneg (sq_nonneg _)]
    have hsc : |bivariateNormalCorrScoreFun R x y| ≤
        (2 / (1 - R ^ 2) ^ 2) * (1 + x ^ 2 + y ^ 2) := by
      rw [bivariateNormalCorrScoreFun_def, abs_div, abs_of_pos (sq_pos_of_ne_zero h1.ne'),
        div_eq_mul_inv, mul_comm, div_eq_mul_inv, mul_comm (2 : ℝ), mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg _))
      have htri : |R * (1 - R ^ 2) + (1 + R ^ 2) * (x * y) - R * (x ^ 2 + y ^ 2)| ≤
          |R| * (1 - R ^ 2) + (1 + R ^ 2) * |x * y| + |R| * (x ^ 2 + y ^ 2) := by
        have hsub := abs_sub (R * (1 - R ^ 2) + (1 + R ^ 2) * (x * y)) (R * (x ^ 2 + y ^ 2))
        have hadd := abs_add_le (R * (1 - R ^ 2)) ((1 + R ^ 2) * (x * y))
        rw [abs_mul, abs_of_pos h1, abs_mul, abs_of_pos (by positivity : 0 < 1 + R ^ 2)] at hadd
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ x ^ 2 + y ^ 2)] at hsub
        linarith
      have h1_le : 1 - R ^ 2 ≤ 1 := by nlinarith [sq_nonneg R]
      have hR_sq_le : R ^ 2 ≤ 1 := by nlinarith [sq_nonneg R, h1]
      have ht1 : |R| * (1 - R ^ 2) ≤ 1 := by nlinarith [abs_nonneg R, hR_abs, h1.le, h1_le]
      have h2xy : 2 * |x * y| ≤ x ^ 2 + y ^ 2 := by
        rw [abs_mul]; nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
      have ht2 : (1 + R ^ 2) * |x * y| ≤ x ^ 2 + y ^ 2 := by
        nlinarith [abs_nonneg (x * y), sq_nonneg R, hR_sq_le, h2xy]
      have ht3 : |R| * (x ^ 2 + y ^ 2) ≤ x ^ 2 + y ^ 2 := by
        nlinarith [abs_nonneg R, hR_abs, sq_nonneg x, sq_nonneg y]
      linarith
    calc bivariateNormalCorrScoreFun R x y ^ 2
        = |bivariateNormalCorrScoreFun R x y| ^ 2 := (sq_abs _).symm
      _ ≤ ((2 / (1 - R ^ 2) ^ 2) * (1 + x ^ 2 + y ^ 2)) ^ 2 := by gcongr
      _ = C₀ * (1 + x ^ 2 + y ^ 2) ^ 2 := by dsimp [C₀]; ring
      _ ≤ C * Real.exp (B * (|x| + |y|)) := hdom x y
  · simp [Real.norm_eq_abs, sq_abs]

/-- The correlation score $u_R \in L^2(\mathcal{N}(0, \Sigma(R)))$ for $R \in (-1, 1)$. -/
def bivariateNormalCorrScore {R : ℝ} (hR : R ∈ Set.Ioo (-1) 1) :
    Lp ℝ 2 (bivariateNormalLaw R) :=
  (memLp_bivariateNormalCorrScoreFun hR).toLp _

private lemma measurable_bivariateNormalPDF (r : ℝ) :
    Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ bivariateNormalPDF r (z 0) (z 1)) := by
  have h : (fun z : EuclideanSpace ℝ (Fin 2) ↦ bivariateNormalPDF r (z 0) (z 1)) =
      fun z ↦ (2 * Real.pi * √(1 - r ^ 2))⁻¹ *
        Real.exp (-(z 0 ^ 2 + z 1 ^ 2 - 2 * r * z 0 * z 1) / (2 * (1 - r ^ 2))) := by
    ext z; rw [bivariateNormalPDF_def]
  rw [h]; fun_prop

private lemma integrable_poly_exp_volume {C₀ c₀ : ℝ} (hC₀ : 0 ≤ C₀) (hc₀ : 0 < c₀) :
    Integrable
      (fun z : EuclideanSpace ℝ (Fin 2) ↦
        C₀ * (1 + z 0 ^ 2 + z 1 ^ 2) ^ 2 * Real.exp (-c₀ * (z 0 ^ 2 + z 1 ^ 2)))
      volume := by
  let s : ℝ := (√(2 * c₀))⁻¹
  have hs_pos : 0 < s := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hs_sq : c₀ * s ^ 2 = 1 / 2 := by
    have hsq : √(2 * c₀) ^ 2 = 2 * c₀ := Real.sq_sqrt (by positivity)
    dsimp [s]
    rw [inv_pow, hsq]
    field_simp [hc₀.ne']
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    C₀ * (1 + z 0 ^ 2 + z 1 ^ 2) ^ 2 * Real.exp (-c₀ * (z 0 ^ 2 + z 1 ^ 2))
  let k : ℝ := max 1 (s ^ 2)
  have hk_ge1 : 1 ≤ k := le_max_left _ _
  have hks_ge : s ^ 2 ≤ k := le_max_right _ _
  let h : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    (2 * Real.pi * C₀ * k ^ 2) * (1 + z 0 ^ 2 + z 1 ^ 2) ^ 2
  have h0_ioo : (0 : ℝ) ∈ Set.Ioo (-1) 1 := by norm_num
  have h0_icc : (0 : ℝ) ∈ Set.Icc (-1) 1 := ⟨by norm_num, by norm_num⟩
  have hh_int : Integrable h (bivariateNormalLaw 0) := by
    obtain ⟨C, B, hC, hB, hdom⟩ := poly_bound_exp_growth (2 * Real.pi * C₀ * k ^ 2) (by positivity)
    refine integrable_of_exp_growth_bivariateNormalLaw
      (G := fun x y : ℝ ↦ (2 * Real.pi * C₀ * k ^ 2) * (1 + x ^ 2 + y ^ 2) ^ 2)
      (by fun_prop) hC hB (fun x y ↦ ?_) h0_icc
    rw [abs_of_nonneg (by positivity)]
    exact hdom x y
  rw [bivariateNormalLaw_eq_withDensity h0_ioo,
    integrable_withDensity_iff (measurable_bivariateNormalPDF 0).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hh_int
  have hscaled : Integrable (fun z : EuclideanSpace ℝ (Fin 2) ↦ g (s • z)) volume := by
    refine hh_int.mono' (by dsimp [g]; fun_prop) (ae_of_all _ fun z ↦ ?_)
    have hpdf0 : 0 < bivariateNormalPDF 0 (z 0) (z 1) := by
      rw [bivariateNormalPDF_def]; norm_num; positivity
    rw [ENNReal.toReal_ofReal hpdf0.le, Real.norm_of_nonneg (by dsimp [g]; positivity)]
    have hg_eq : g (s • z) =
        (2 * Real.pi * C₀ * (1 + s ^ 2 * (z 0 ^ 2 + z 1 ^ 2)) ^ 2) *
          bivariateNormalPDF 0 (z 0) (z 1) := by
      dsimp [g]; rw [bivariateNormalPDF_def]
      simp only [sq, mul_zero, sub_zero, Real.sqrt_one, mul_one]
      have hexp : Real.exp (-c₀ * (s * z 0 * (s * z 0) + s * z 1 * (s * z 1))) =
          Real.exp (-(z 0 * z 0 + z 1 * z 1 - 0 * z 0 * z 1) / (2 * (1 - 0))) := by
        congr 1
        calc -c₀ * (s * z 0 * (s * z 0) + s * z 1 * (s * z 1))
            = -(c₀ * s ^ 2) * (z 0 * z 0 + z 1 * z 1) := by ring
          _ = -(1 / 2) * (z 0 * z 0 + z 1 * z 1) := by rw [hs_sq]
          _ = -(z 0 * z 0 + z 1 * z 1 - 0 * z 0 * z 1) / (2 * (1 - 0)) := by ring
      rw [hexp]
      have hpi_ne : (2 * Real.pi) ≠ 0 := by positivity
      field_simp [hpi_ne]
      ring_nf
    rw [hg_eq]
    dsimp [h]
    refine mul_le_mul_of_nonneg_right ?_ hpdf0.le
    have h1_le : 1 + s ^ 2 * (z 0 ^ 2 + z 1 ^ 2) ≤ k * (1 + z 0 ^ 2 + z 1 ^ 2) := by
      nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
    calc 2 * Real.pi * C₀ * (1 + s ^ 2 * (z 0 ^ 2 + z 1 ^ 2)) ^ 2
        ≤ 2 * Real.pi * C₀ * (k * (1 + z 0 ^ 2 + z 1 ^ 2)) ^ 2 := by gcongr
      _ = 2 * Real.pi * C₀ * k ^ 2 * (1 + z 0 ^ 2 + z 1 ^ 2) ^ 2 := by ring
  exact (integrable_comp_smul_iff volume g hs_pos.ne').mp hscaled

/-- **Parametric Score Regularity of the Standard Bivariate Normal Model**: for every
$R \in (-1, 1)$, $r \mapsto \mathcal{N}(0, \Sigma(r))$ is differentiable in quadratic mean at $R$
with score `bivariateNormalCorrScore hR`. -/
theorem hasScoreAt_bivariateNormalLaw {R : ℝ} (hR : R ∈ Set.Ioo (-1) 1) :
    InformationTheory.HasScoreAt bivariateNormalLaw R (bivariateNormalCorrScore hR) := by
  refine InformationTheory.hasScoreAt_iff.mpr
    ⟨inferInstance, Eventually.of_forall fun _ ↦ inferInstance, ?_⟩
  let δ₀ : ℝ := (1 - |R|) / 2
  have hδ₀ : 0 < δ₀ := by
    have : |R| < 1 := abs_lt.mpr ⟨hR.1, hR.2⟩
    dsimp [δ₀]; linarith
  let a : ℝ := R - δ₀
  let b : ℝ := R + δ₀
  have ha_gt : -1 < a := by
    have : -|R| ≤ R := neg_abs_le R
    dsimp [a, δ₀]; linarith [hR.1]
  have hb_lt : b < 1 := by
    have : R ≤ |R| := le_abs_self R
    dsimp [b, δ₀]; linarith [hR.2]
  have hsub_Ioo : ∀ ξ ∈ Set.Icc a b, ξ ∈ Set.Ioo (-1) 1 := fun ξ hξ ↦
    ⟨lt_of_lt_of_le ha_gt hξ.1, lt_of_le_of_lt hξ.2 hb_lt⟩
  let m : ℝ := min (1 - a ^ 2) (1 - b ^ 2)
  have hm_pos : 0 < m := lt_min (by nlinarith [ha_gt, hb_lt]) (by nlinarith [ha_gt, hb_lt])
  have hm_le : ∀ ξ ∈ Set.Icc a b, m ≤ 1 - ξ ^ 2 := fun ξ hξ ↦ by
    have hξ_sq : ξ ^ 2 ≤ max (a ^ 2) (b ^ 2) := by
      rcases le_total 0 ξ with h0 | h0
      · exact le_max_of_le_right (by nlinarith [hξ.2])
      · exact le_max_of_le_left (by nlinarith [hξ.1])
    rcases le_max_iff.mp hξ_sq with hle | hle
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  let c₀ : ℝ := min (1 - |a|) (1 - |b|) / 2
  have hc₀_pos : 0 < c₀ := by
    have ha1 : |a| < 1 := abs_lt.mpr ⟨ha_gt, by linarith⟩
    have hb1 : |b| < 1 := abs_lt.mpr ⟨by linarith, hb_lt⟩
    dsimp [c₀]; linarith [lt_min (sub_pos.mpr ha1) (sub_pos.mpr hb1)]
  have hc₀_le : ∀ ξ ∈ Set.Icc a b, 2 * c₀ ≤ 1 - |ξ| := fun ξ hξ ↦ by
    have hξ_abs : |ξ| ≤ max |a| |b| := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · exact le_trans (le_trans (neg_le_neg (le_max_of_le_left le_rfl)) (neg_abs_le a)) hξ.1
      · exact le_trans hξ.2 (le_trans (le_abs_self b) (le_max_of_le_right le_rfl))
    dsimp [c₀]
    rcases le_max_iff.mp hξ_abs with hle | hle
    · linarith [min_le_left (1 - |a|) (1 - |b|)]
    · linarith [min_le_right (1 - |a|) (1 - |b|)]
  let C₀ : ℝ := 4 * ((2 / m ^ 2) ^ 2 / (2 * Real.pi * √m))
  let bound : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦
    C₀ * (1 + z 0 ^ 2 + z 1 ^ 2) ^ 2 * Real.exp (-c₀ * (z 0 ^ 2 + z 1 ^ 2))
  let F : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun h z ↦
    ((√(bivariateNormalPDF (R + h) (z 0) (z 1)) - √(bivariateNormalPDF R (z 0) (z 1))) / h -
      (1 / 2) * bivariateNormalCorrScoreFun R (z 0) (z 1) *
        √(bivariateNormalPDF R (z 0) (z 1))) ^ 2
  have hpdf_pos : ∀ r ∈ Set.Ioo (-1) 1, ∀ z : EuclideanSpace ℝ (Fin 2),
      0 < bivariateNormalPDF r (z 0) (z 1) := fun r hr z ↦ by
    have h1 : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
    rw [bivariateNormalPDF_def]; positivity
  have hderiv_sqrt : ∀ r ∈ Set.Ioo (-1) 1, ∀ z : EuclideanSpace ℝ (Fin 2),
      HasDerivAt (fun t ↦ √(bivariateNormalPDF t (z 0) (z 1)))
        ((1 / 2) * bivariateNormalCorrScoreFun r (z 0) (z 1) *
          √(bivariateNormalPDF r (z 0) (z 1))) r := fun r hr z ↦ by
    have hp := hpdf_pos r hr z
    have hd := (hasDerivAt_bivariateNormalPDF hr (z 0) (z 1)).sqrt hp.ne'
    convert hd using 1
    have hsq : √(bivariateNormalPDF r (z 0) (z 1)) ^ 2 = bivariateNormalPDF r (z 0) (z 1) :=
      Real.sq_sqrt hp.le
    calc (1 / 2) * bivariateNormalCorrScoreFun r (z 0) (z 1) *
          √(bivariateNormalPDF r (z 0) (z 1))
        = bivariateNormalCorrScoreFun r (z 0) (z 1) *
            √(bivariateNormalPDF r (z 0) (z 1)) ^ 2 /
              (2 * √(bivariateNormalPDF r (z 0) (z 1))) := by
          field_simp [(Real.sqrt_pos.mpr hp).ne']
      _ = bivariateNormalCorrScoreFun r (z 0) (z 1) *
            bivariateNormalPDF r (z 0) (z 1) /
              (2 * √(bivariateNormalPDF r (z 0) (z 1))) := by rw [hsq]
  have hpt_bound : ∀ ξ ∈ Set.Icc a b, ∀ z : EuclideanSpace ℝ (Fin 2),
      ((1 / 2) * bivariateNormalCorrScoreFun ξ (z 0) (z 1) *
        √(bivariateNormalPDF ξ (z 0) (z 1))) ^ 2 ≤
        (C₀ / 4) * (1 + z 0 ^ 2 + z 1 ^ 2) ^ 2 * Real.exp (-c₀ * (z 0 ^ 2 + z 1 ^ 2)) := by
    intro ξ hξ z
    have hξ_Ioo := hsub_Ioo ξ hξ
    have h1 : 0 < 1 - ξ ^ 2 := by nlinarith [hξ_Ioo.1, hξ_Ioo.2]
    have h1_le : 1 - ξ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ξ]
    have hm_ξ : m ≤ 1 - ξ ^ 2 := hm_le ξ hξ
    have hξ_abs : |ξ| ≤ 1 := abs_le.mpr ⟨hξ_Ioo.1.le, hξ_Ioo.2.le⟩
    have hsc : |bivariateNormalCorrScoreFun ξ (z 0) (z 1)| ≤
        (2 / m ^ 2) * (1 + z 0 ^ 2 + z 1 ^ 2) := by
      rw [bivariateNormalCorrScoreFun_def, abs_div, abs_of_pos (sq_pos_of_ne_zero h1.ne')]
      have hnum_le : |ξ * (1 - ξ ^ 2) + (1 + ξ ^ 2) * (z 0 * z 1) - ξ * (z 0 ^ 2 + z 1 ^ 2)| ≤
          2 * (1 + z 0 ^ 2 + z 1 ^ 2) := by
        have htri : |ξ * (1 - ξ ^ 2) + (1 + ξ ^ 2) * (z 0 * z 1) - ξ * (z 0 ^ 2 + z 1 ^ 2)| ≤
            |ξ| * (1 - ξ ^ 2) + (1 + ξ ^ 2) * |z 0 * z 1| + |ξ| * (z 0 ^ 2 + z 1 ^ 2) := by
          have hsub := abs_sub (ξ * (1 - ξ ^ 2) + (1 + ξ ^ 2) * (z 0 * z 1))
            (ξ * (z 0 ^ 2 + z 1 ^ 2))
          have hadd := abs_add_le (ξ * (1 - ξ ^ 2)) ((1 + ξ ^ 2) * (z 0 * z 1))
          rw [abs_mul, abs_of_pos h1, abs_mul, abs_of_pos (by positivity : 0 < 1 + ξ ^ 2)] at hadd
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ z 0 ^ 2 + z 1 ^ 2)] at hsub
          linarith
        have hξ_sq_le : ξ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ξ, h1]
        have ht1 : |ξ| * (1 - ξ ^ 2) ≤ 1 := by
          nlinarith [abs_nonneg ξ, hξ_abs, h1.le, h1_le]
        have h2xy : 2 * |z 0 * z 1| ≤ z 0 ^ 2 + z 1 ^ 2 := by
          rw [abs_mul]; nlinarith [sq_nonneg (|z 0| - |z 1|), sq_abs (z 0), sq_abs (z 1)]
        have ht2 : (1 + ξ ^ 2) * |z 0 * z 1| ≤ z 0 ^ 2 + z 1 ^ 2 := by
          nlinarith [abs_nonneg (z 0 * z 1), sq_nonneg ξ, hξ_sq_le, h2xy]
        have ht3 : |ξ| * (z 0 ^ 2 + z 1 ^ 2) ≤ z 0 ^ 2 + z 1 ^ 2 := by
          nlinarith [abs_nonneg ξ, hξ_abs, sq_nonneg (z 0), sq_nonneg (z 1)]
        linarith
      calc |ξ * (1 - ξ ^ 2) + (1 + ξ ^ 2) * (z 0 * z 1) - ξ * (z 0 ^ 2 + z 1 ^ 2)| /
            (1 - ξ ^ 2) ^ 2
          ≤ (2 * (1 + z 0 ^ 2 + z 1 ^ 2)) / m ^ 2 :=
            div_le_div₀ (by positivity) hnum_le (sq_pos_of_ne_zero hm_pos.ne')
              (by gcongr)
        _ = (2 / m ^ 2) * (1 + z 0 ^ 2 + z 1 ^ 2) := by ring
    have hpdf_le : bivariateNormalPDF ξ (z 0) (z 1) ≤
        (2 * Real.pi * √m)⁻¹ * Real.exp (-c₀ * (z 0 ^ 2 + z 1 ^ 2)) := by
      rw [bivariateNormalPDF_def]
      have hquad_ge : (1 - |ξ|) * (z 0 ^ 2 + z 1 ^ 2) ≤ z 0 ^ 2 + z 1 ^ 2 - 2 * ξ * z 0 * z 1 := by
        have h2xy : -(|ξ| * (z 0 ^ 2 + z 1 ^ 2)) ≤ -2 * ξ * z 0 * z 1 := by
          have : 2 * ξ * z 0 * z 1 ≤ |ξ| * (z 0 ^ 2 + z 1 ^ 2) := by
            calc 2 * ξ * z 0 * z 1 ≤ |2 * ξ * z 0 * z 1| := le_abs_self _
              _ = |ξ| * (2 * |z 0| * |z 1|) := by simp [abs_mul]; ring
              _ ≤ |ξ| * (z 0 ^ 2 + z 1 ^ 2) := by
                  gcongr; nlinarith [sq_nonneg (|z 0| - |z 1|), sq_abs (z 0), sq_abs (z 1)]
          linarith
        have hexp_lhs : (1 - |ξ|) * (z 0 ^ 2 + z 1 ^ 2) =
            (z 0 ^ 2 + z 1 ^ 2) - |ξ| * (z 0 ^ 2 + z 1 ^ 2) := by ring
        linarith
      have hexp_arg : -(z 0 ^ 2 + z 1 ^ 2 - 2 * ξ * z 0 * z 1) / (2 * (1 - ξ ^ 2)) ≤
          -c₀ * (z 0 ^ 2 + z 1 ^ 2) := by
        have h1_2 : 2 * (1 - ξ ^ 2) ≤ 2 := by linarith
        have hc : 2 * c₀ ≤ 1 - |ξ| := hc₀_le ξ hξ
        have hnum_neg : -(z 0 ^ 2 + z 1 ^ 2 - 2 * ξ * z 0 * z 1) ≤
            -(2 * c₀ * (z 0 ^ 2 + z 1 ^ 2)) := by
          nlinarith [sq_nonneg (z 0), sq_nonneg (z 1)]
        calc -(z 0 ^ 2 + z 1 ^ 2 - 2 * ξ * z 0 * z 1) / (2 * (1 - ξ ^ 2))
            ≤ -(2 * c₀ * (z 0 ^ 2 + z 1 ^ 2)) / (2 * (1 - ξ ^ 2)) :=
              div_le_div_of_nonneg_right hnum_neg (by positivity)
          _ ≤ -(2 * c₀ * (z 0 ^ 2 + z 1 ^ 2)) / 2 := by
              rw [neg_div, neg_div, neg_le_neg_iff]
              exact div_le_div_of_nonneg_left (by positivity) (by positivity) h1_2
          _ = -c₀ * (z 0 ^ 2 + z 1 ^ 2) := by ring
      refine mul_le_mul ?_ (Real.exp_le_exp.mpr hexp_arg) (Real.exp_pos _).le (by positivity)
      exact inv_anti₀ (by positivity)
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm_ξ) (by positivity))
    have hsq_pdf : √(bivariateNormalPDF ξ (z 0) (z 1)) ^ 2 = bivariateNormalPDF ξ (z 0) (z 1) :=
      Real.sq_sqrt (hpdf_pos ξ hξ_Ioo z).le
    calc ((1 / 2) * bivariateNormalCorrScoreFun ξ (z 0) (z 1) *
          √(bivariateNormalPDF ξ (z 0) (z 1))) ^ 2
        = (1 / 4) * (bivariateNormalCorrScoreFun ξ (z 0) (z 1) ^ 2 *
            √(bivariateNormalPDF ξ (z 0) (z 1)) ^ 2) := by ring
      _ = (1 / 4) * (|bivariateNormalCorrScoreFun ξ (z 0) (z 1)| ^ 2 *
            bivariateNormalPDF ξ (z 0) (z 1)) := by rw [sq_abs, hsq_pdf]
      _ ≤ 1 * (((2 / m ^ 2) * (1 + z 0 ^ 2 + z 1 ^ 2)) ^ 2 *
            ((2 * Real.pi * √m)⁻¹ * Real.exp (-c₀ * (z 0 ^ 2 + z 1 ^ 2)))) := by
          refine mul_le_mul (by norm_num) ?_
            (mul_nonneg (sq_nonneg _) (hpdf_pos ξ hξ_Ioo z).le) zero_le_one
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hsc 2) hpdf_le
            (hpdf_pos ξ hξ_Ioo z).le (by positivity)
      _ = (C₀ / 4) * (1 + z 0 ^ 2 + z 1 ^ 2) ^ 2 * Real.exp (-c₀ * (z 0 ^ 2 + z 1 ^ 2)) := by
          dsimp [C₀]; ring
  have hlim_int : Tendsto (fun h : ℝ ↦ ∫ z, F h z ∂volume) (𝓝[≠] 0) (𝓝 0) := by
    have hzero : ∫ z : EuclideanSpace ℝ (Fin 2), (0 : ℝ) ∂volume = 0 := integral_zero _ _
    have hlim' : Tendsto (fun h : ℝ ↦ ∫ z, F h z ∂volume) (𝓝[≠] (0 : ℝ))
        (𝓝 (∫ z : EuclideanSpace ℝ (Fin 2), (0 : ℝ) ∂volume)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_
        (integrable_poly_exp_volume (by dsimp [C₀]; positivity) hc₀_pos) ?_
      · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ₀)] with h _
        have hF_meas : Measurable (F h) := by
          have hs1 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦
              √(bivariateNormalPDF (R + h) (z 0) (z 1))) :=
            (measurable_bivariateNormalPDF (R + h)).sqrt
          have hs2 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦
              √(bivariateNormalPDF R (z 0) (z 1))) :=
            (measurable_bivariateNormalPDF R).sqrt
          have hsc_m : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦
              bivariateNormalCorrScoreFun R (z 0) (z 1)) := by
            simp only [bivariateNormalCorrScoreFun_def]; fun_prop
          exact (((hs1.sub hs2).div_const h).sub
            ((hsc_m.const_mul (1 / 2)).mul hs2)).pow_const 2
        exact hF_meas.aestronglyMeasurable
      · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ₀),
          self_mem_nhdsWithin] with h hh_ball hh_ne
        have hh_abs : |h| < δ₀ := by simpa [Real.dist_eq] using hh_ball
        have hh0 : h ≠ 0 := hh_ne
        refine ae_of_all _ fun z ↦ ?_
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hmvt : ∃ ξ ∈ Set.Icc a b,
            (√(bivariateNormalPDF (R + h) (z 0) (z 1)) - √(bivariateNormalPDF R (z 0) (z 1))) / h =
              (1 / 2) * bivariateNormalCorrScoreFun ξ (z 0) (z 1) *
                √(bivariateNormalPDF ξ (z 0) (z 1)) := by
          rcases lt_trichotomy h 0 with hh_neg | rfl | hh_pos
          · have ha_le_Rh : a ≤ R + h := by dsimp [a]; linarith [neg_le_abs h, hh_abs]
            have hR_le_b : R ≤ b := by dsimp [b]; linarith
            obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope
              (fun t ↦ √(bivariateNormalPDF t (z 0) (z 1)))
              (fun t ↦ (1 / 2) * bivariateNormalCorrScoreFun t (z 0) (z 1) *
                √(bivariateNormalPDF t (z 0) (z 1)))
              (by linarith)
              (fun t ht ↦ (hderiv_sqrt t (hsub_Ioo t ⟨ha_le_Rh.trans ht.1, ht.2.trans hR_le_b⟩) z
                ).continuousAt.continuousWithinAt)
              (fun t ht ↦ hderiv_sqrt t
                (hsub_Ioo t ⟨ha_le_Rh.trans ht.1.le, ht.2.le.trans hR_le_b⟩) z)
            refine ⟨ξ, ⟨ha_le_Rh.trans hξ_mem.1.le, hξ_mem.2.le.trans hR_le_b⟩, ?_⟩
            have : (√(bivariateNormalPDF (R + h) (z 0) (z 1)) -
                √(bivariateNormalPDF R (z 0) (z 1))) / h =
                (√(bivariateNormalPDF R (z 0) (z 1)) - √(bivariateNormalPDF (R + h) (z 0) (z 1))) /
                  (R - (R + h)) := by field_simp [hh0]; ring
            rw [this, hξ_eq]
          · exact absurd rfl hh0
          · have ha_le_R : a ≤ R := by dsimp [a]; linarith
            have hRh_le_b : R + h ≤ b := by dsimp [b]; linarith [le_abs_self h, hh_abs]
            obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope
              (fun t ↦ √(bivariateNormalPDF t (z 0) (z 1)))
              (fun t ↦ (1 / 2) * bivariateNormalCorrScoreFun t (z 0) (z 1) *
                √(bivariateNormalPDF t (z 0) (z 1)))
              (by linarith)
              (fun t ht ↦ (hderiv_sqrt t (hsub_Ioo t ⟨ha_le_R.trans ht.1, ht.2.trans hRh_le_b⟩) z
                ).continuousAt.continuousWithinAt)
              (fun t ht ↦ hderiv_sqrt t
                (hsub_Ioo t ⟨ha_le_R.trans ht.1.le, ht.2.le.trans hRh_le_b⟩) z)
            refine ⟨ξ, ⟨ha_le_R.trans hξ_mem.1.le, hξ_mem.2.le.trans hRh_le_b⟩, ?_⟩
            have : (√(bivariateNormalPDF (R + h) (z 0) (z 1)) -
                √(bivariateNormalPDF R (z 0) (z 1))) / h =
                (√(bivariateNormalPDF (R + h) (z 0) (z 1)) - √(bivariateNormalPDF R (z 0) (z 1))) /
                  ((R + h) - R) := by ring_nf
            rw [this, hξ_eq]
        obtain ⟨ξ, hξ_ab, hslope_eq⟩ := hmvt
        have hR_ab : R ∈ Set.Icc a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
        dsimp only [F, bound]
        rw [hslope_eq]
        set u₁ := (1 / 2) * bivariateNormalCorrScoreFun ξ (z 0) (z 1) *
          √(bivariateNormalPDF ξ (z 0) (z 1))
        set u₂ := (1 / 2) * bivariateNormalCorrScoreFun R (z 0) (z 1) *
          √(bivariateNormalPDF R (z 0) (z 1))
        calc (u₁ - u₂) ^ 2 ≤ 2 * u₁ ^ 2 + 2 * u₂ ^ 2 := by nlinarith [sq_nonneg (u₁ + u₂)]
          _ ≤ 2 * ((C₀ / 4) * (1 + z 0 ^ 2 + z 1 ^ 2) ^ 2 *
                  Real.exp (-c₀ * (z 0 ^ 2 + z 1 ^ 2))) +
                2 * ((C₀ / 4) * (1 + z 0 ^ 2 + z 1 ^ 2) ^ 2 *
                  Real.exp (-c₀ * (z 0 ^ 2 + z 1 ^ 2))) := by
              gcongr
              · exact hpt_bound ξ hξ_ab z
              · exact hpt_bound R hR_ab z
          _ = C₀ * (1 + z 0 ^ 2 + z 1 ^ 2) ^ 2 * Real.exp (-c₀ * (z 0 ^ 2 + z 1 ^ 2)) := by ring
      · refine ae_of_all _ fun z ↦ ?_
        have hsl := (hderiv_sqrt R hR z).tendsto_slope_zero
        simp only [smul_eq_mul, ← div_eq_inv_mul] at hsl
        have hsub := hsl.sub (tendsto_const_nhds (x :=
          (1 / 2) * bivariateNormalCorrScoreFun R (z 0) (z 1) *
            √(bivariateNormalPDF R (z 0) (z 1))))
        rw [sub_self] at hsub
        simpa only [F, zero_pow two_ne_zero] using hsub.pow 2
    rwa [hzero] at hlim'
  refine hlim_int.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hδ₀), self_mem_nhdsWithin] with
    h hh_ball hh_ne
  have hh_abs : |h| < δ₀ := by simpa [Real.dist_eq] using hh_ball
  have hRh : R + h ∈ Set.Ioo (-1) 1 :=
    hsub_Ioo (R + h) ⟨by linarith [neg_abs_le h, hh_abs], by linarith [le_abs_self h, hh_abs]⟩
  have hPR_eq := bivariateNormalLaw_eq_withDensity hR
  have hPRh_eq := bivariateNormalLaw_eq_withDensity hRh
  have hPR_ac : bivariateNormalLaw R ≪ volume := hPR_eq ▸ withDensity_absolutelyContinuous _ _
  have hPRh_ac : bivariateNormalLaw (R + h) ≪ volume :=
    hPRh_eq ▸ withDensity_absolutelyContinuous _ _
  rw [MeasureTheory.dqmRemainderSq_eq_integral_of_ac hPR_ac hPRh_ac h (bivariateNormalCorrScore hR),
    ← integral_const_mul]
  have h_rn_R : (bivariateNormalLaw R).rnDeriv volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (bivariateNormalPDF R (z 0) (z 1)) := by
    rw [hPR_eq]
    exact Measure.rnDeriv_withDensity _
      (ENNReal.measurable_ofReal.comp (measurable_bivariateNormalPDF R))
  have h_rn_Rh : (bivariateNormalLaw (R + h)).rnDeriv volume =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (bivariateNormalPDF (R + h) (z 0) (z 1)) := by
    rw [hPRh_eq]
    exact Measure.rnDeriv_withDensity _
      (ENNReal.measurable_ofReal.comp (measurable_bivariateNormalPDF (R + h)))
  have hu_ae_P : (bivariateNormalCorrScore hR : EuclideanSpace ℝ (Fin 2) → ℝ) =ᵐ[
      bivariateNormalLaw R] fun z ↦ bivariateNormalCorrScoreFun R (z 0) (z 1) :=
    MemLp.coeFn_toLp (memLp_bivariateNormalCorrScoreFun hR)
  have hu_ae_vol : ∀ᵐ z ∂volume, (bivariateNormalLaw R).rnDeriv volume z ≠ 0 →
      (bivariateNormalCorrScore hR) z = bivariateNormalCorrScoreFun R (z 0) (z 1) :=
    Measure.ae_rnDeriv_ne_zero_imp_of_ae volume hu_ae_P
  refine integral_congr_ae ?_
  filter_upwards [h_rn_R, h_rn_Rh, hu_ae_vol] with z hzR hzRh hzu
  rw [hzR, hzRh, ENNReal.toReal_ofReal (hpdf_pos R hR z).le,
    ENNReal.toReal_ofReal (hpdf_pos (R + h) hRh z).le]
  have hne0 : (bivariateNormalLaw R).rnDeriv volume z ≠ 0 := by
    rw [hzR]; exact (ENNReal.ofReal_pos.mpr (hpdf_pos R hR z)).ne'
  rw [hzu hne0]
  dsimp only [F]
  rw [← mul_pow]
  congr 1
  calc (√(bivariateNormalPDF (R + h) (z 0) (z 1)) - √(bivariateNormalPDF R (z 0) (z 1))) / h -
        (1 / 2) * bivariateNormalCorrScoreFun R (z 0) (z 1) *
          √(bivariateNormalPDF R (z 0) (z 1))
      = h⁻¹ * (√(bivariateNormalPDF (R + h) (z 0) (z 1)) - √(bivariateNormalPDF R (z 0) (z 1))) -
          (h⁻¹ * h) * ((1 / 2) * bivariateNormalCorrScoreFun R (z 0) (z 1) *
            √(bivariateNormalPDF R (z 0) (z 1))) := by
          rw [div_eq_inv_mul, inv_mul_cancel₀ hh_ne, one_mul]
    _ = h⁻¹ * (√(bivariateNormalPDF (R + h) (z 0) (z 1)) - √(bivariateNormalPDF R (z 0) (z 1)) -
          (h / 2) * bivariateNormalCorrScoreFun R (z 0) (z 1) *
            √(bivariateNormalPDF R (z 0) (z 1))) := by ring

private lemma measurable_linearMixing_crb (R : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) := by
  refine Measurable.comp (by fun_prop) (Measurable.of_eval fun i ↦ ?_)
  fin_cases i <;> fun_prop

private lemma integrable_pow_gaussianReal (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (ProbabilityTheory.gaussianReal 0 1) := by
  cases k with
  | zero => simp
  | succ m =>
      have hmem : MemLp id (Nat.cast (m + 1) : ℝ≥0) (ProbabilityTheory.gaussianReal 0 1) :=
        ProbabilityTheory.memLp_id_gaussianReal (Nat.cast (m + 1) : ℝ≥0)
      have hnorm : Integrable (fun x : ℝ ↦ ‖x‖ ^ (m + 1)) (ProbabilityTheory.gaussianReal 0 1) := by
        simpa using hmem.integrable_norm_pow (Nat.succ_ne_zero m)
      refine hnorm.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]

/-- 1D standard Gaussian fourth moment $\mathbb{E}[Z^4] = 3$ via Stein's integration by parts. -/
private lemma integral_pow_four_gaussianReal :
    ∫ x : ℝ, x ^ 4 ∂(ProbabilityTheory.gaussianReal 0 1) = 3 := by
  have hint_pow := integrable_pow_gaussianReal
  have h2 : ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
    have hibp := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
      (fun x : ℝ ↦ x) differentiable_id
      ((hint_pow 2).congr (ae_of_all _ fun x ↦ by ring))
      (by simp [deriv_id''])
    simpa [deriv_id'', sq] using hibp
  have h4 := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun x : ℝ ↦ x ^ 3) (differentiable_id.pow 3)
    ((hint_pow 4).congr (ae_of_all _ fun x ↦ by ring))
    (by
      have hder : deriv (fun x : ℝ ↦ x ^ 3) = fun x ↦ 3 * x ^ 2 := by ext x; simp
      rw [hder]; exact (hint_pow 2).const_mul 3)
  have hder : deriv (fun x : ℝ ↦ x ^ 3) = fun x ↦ 3 * x ^ 2 := by ext x; simp
  rw [hder, integral_const_mul, h2, mul_one] at h4
  simpa [show ∀ x : ℝ, x * x ^ 3 = x ^ 4 by intro x; ring] using h4

private lemma integral_pow_three_gaussianReal :
    ∫ x : ℝ, x ^ 3 ∂(ProbabilityTheory.gaussianReal 0 1) = 0 := by
  have hint_pow := integrable_pow_gaussianReal
  have h3 := TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal
    (fun x : ℝ ↦ x ^ 2) (differentiable_id.pow 2)
    ((hint_pow 3).congr (ae_of_all _ fun x ↦ by ring))
    (by
      have hder : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := by ext x; simp
      rw [hder]
      exact ((hint_pow 1).const_mul 2).congr (ae_of_all _ fun x ↦ by simp [pow_one]))
  have hder : deriv (fun x : ℝ ↦ x ^ 2) = fun x ↦ 2 * x := by ext x; simp
  rw [hder, integral_const_mul, ProbabilityTheory.integral_id_gaussianReal, mul_zero] at h3
  simpa [show ∀ x : ℝ, x * x ^ 2 = x ^ 3 by intro x; ring] using h3

private lemma integral_pow_two_gaussianReal :
    ∫ x : ℝ, x ^ 2 ∂(ProbabilityTheory.gaussianReal 0 1) = 1 := by
  have hv := ProbabilityTheory.variance_id_gaussianReal (μ := 0) (v := 1)
  rw [ProbabilityTheory.variance_of_integral_eq_zero
    (ProbabilityTheory.memLp_id_gaussianReal 2).aemeasurable
    ProbabilityTheory.integral_id_gaussianReal] at hv
  exact hv

/-- Single-sample Fisher information of standard bivariate normal correlation:
$I(R) = \frac{1 + R^2}{(1 - R^2)^2}$ for all $R \in (-1, 1)$. -/
theorem toReal_fisherInfo_bivariateNormalLaw {R : ℝ} (hR : R ∈ Set.Ioo (-1) 1) :
    (InformationTheory.fisherInfo bivariateNormalLaw R).toReal =
      (1 + R ^ 2) / (1 - R ^ 2) ^ 2 := by
  have h1 : 0 < 1 - R ^ 2 := by nlinarith [hR.1, hR.2]
  have hscore := hasScoreAt_bivariateNormalLaw hR
  have hsq_ae : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (bivariateNormalCorrScore hR) z ^ 2) =ᵐ[
      bivariateNormalLaw R] fun z ↦ bivariateNormalCorrScoreFun R (z 0) (z 1) ^ 2 :=
    (MemLp.coeFn_toLp (memLp_bivariateNormalCorrScoreFun hR)).mono fun z hz ↦ by
      dsimp only [bivariateNormalCorrScore] at hz ⊢; rw [hz]
  rw [hscore.toReal_fisherInfo_eq_integral_sq, integral_congr_ae hsq_ae]
  rw [bivariateNormalLaw_eq_map_gaussianReal_prod ⟨hR.1.le, hR.2.le⟩]
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦
      bivariateNormalCorrScoreFun R (z 0) (z 1) ^ 2) := by
    simp only [bivariateNormalCorrScoreFun_def]; fun_prop
  rw [integral_map (measurable_linearMixing_crb R).aemeasurable hmeas.aestronglyMeasurable]
  let γ := ProbabilityTheory.gaussianReal 0 1
  have hpt : (fun p : ℝ × ℝ ↦
      bivariateNormalCorrScoreFun R
        ((WithLp.toLp 2 (fun i : Fin 2 ↦
          if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) 0)
        ((WithLp.toLp 2 (fun i : Fin 2 ↦
          if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) 1) ^ 2) =
      fun p : ℝ × ℝ ↦
        ((1 - R ^ 2) / (1 - R ^ 2) ^ 2) * (p.1 ^ 2 * p.2 ^ 2) +
          ((2 * R * √(1 - R ^ 2)) / (1 - R ^ 2) ^ 2) * (p.1 * (p.2 * (1 - p.2 ^ 2))) +
          (R ^ 2 / (1 - R ^ 2) ^ 2) * (1 - p.2 ^ 2) ^ 2 := by
    ext p
    simp only [↓reduceIte, one_ne_zero, bivariateNormalCorrScoreFun_def]
    have hsq : √(1 - R ^ 2) ^ 2 = 1 - R ^ 2 := Real.sq_sqrt h1.le
    have hnum : R * (1 - R ^ 2) + (1 + R ^ 2) * (p.1 * (R * p.1 + √(1 - R ^ 2) * p.2)) -
        R * (p.1 ^ 2 + (R * p.1 + √(1 - R ^ 2) * p.2) ^ 2) =
        (1 - R ^ 2) * (√(1 - R ^ 2) * p.1 * p.2 + R * (1 - p.2 ^ 2)) := by
      calc R * (1 - R ^ 2) + (1 + R ^ 2) * (p.1 * (R * p.1 + √(1 - R ^ 2) * p.2)) -
            R * (p.1 ^ 2 + (R * p.1 + √(1 - R ^ 2) * p.2) ^ 2)
          = (1 - R ^ 2) * √(1 - R ^ 2) * p.1 * p.2 + R * (1 - R ^ 2) -
              R * √(1 - R ^ 2) ^ 2 * p.2 ^ 2 := by ring
        _ = (1 - R ^ 2) * √(1 - R ^ 2) * p.1 * p.2 + R * (1 - R ^ 2) -
              R * (1 - R ^ 2) * p.2 ^ 2 := by rw [hsq]
        _ = (1 - R ^ 2) * (√(1 - R ^ 2) * p.1 * p.2 + R * (1 - p.2 ^ 2)) := by ring
    rw [hnum, div_pow, mul_pow,
      show (√(1 - R ^ 2) * p.1 * p.2 + R * (1 - p.2 ^ 2)) ^ 2 =
        √(1 - R ^ 2) ^ 2 * (p.1 ^ 2 * p.2 ^ 2) +
          2 * R * √(1 - R ^ 2) * (p.1 * (p.2 * (1 - p.2 ^ 2))) +
          R ^ 2 * (1 - p.2 ^ 2) ^ 2 by ring, hsq]
    field_simp [h1.ne']
  rw [hpt]
  have hint_pow := integrable_pow_gaussianReal
  have ht1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2) (γ.prod γ) :=
    (hint_pow 2).mul_prod (hint_pow 2)
  have ht2 : Integrable (fun p : ℝ × ℝ ↦ p.1 * (p.2 * (1 - p.2 ^ 2))) (γ.prod γ) := by
    have hq : Integrable (fun y : ℝ ↦ y * (1 - y ^ 2)) γ := by
      refine ((hint_pow 1).sub (hint_pow 3)).congr (ae_of_all _ fun y ↦ ?_)
      simp only [Pi.sub_apply, pow_one]; ring
    exact ((hint_pow 1).mul_prod hq).congr (ae_of_all _ fun p ↦ by simp [pow_one])
  have ht3 : Integrable (fun p : ℝ × ℝ ↦ (1 - p.2 ^ 2) ^ 2) (γ.prod γ) := by
    have hq : Integrable (fun y : ℝ ↦ (1 - y ^ 2) ^ 2) γ := by
      refine (((integrable_const (1 : ℝ)).sub ((hint_pow 2).const_mul 2)).add (hint_pow 4)).congr
        (ae_of_all _ fun y ↦ ?_)
      simp only [Pi.add_apply, Pi.sub_apply]; ring
    exact hq.comp_snd γ
  have ht12 : Integrable (fun p : ℝ × ℝ ↦
      ((1 - R ^ 2) / (1 - R ^ 2) ^ 2) * (p.1 ^ 2 * p.2 ^ 2) +
        ((2 * R * √(1 - R ^ 2)) / (1 - R ^ 2) ^ 2) * (p.1 * (p.2 * (1 - p.2 ^ 2))))
      (γ.prod γ) :=
    (ht1.const_mul _).add (ht2.const_mul _)
  have hsum_int :
      ∫ p : ℝ × ℝ,
        (((1 - R ^ 2) / (1 - R ^ 2) ^ 2) * (p.1 ^ 2 * p.2 ^ 2) +
          ((2 * R * √(1 - R ^ 2)) / (1 - R ^ 2) ^ 2) * (p.1 * (p.2 * (1 - p.2 ^ 2)))) +
          (R ^ 2 / (1 - R ^ 2) ^ 2) * (1 - p.2 ^ 2) ^ 2 ∂(γ.prod γ) =
      (1 + R ^ 2) / (1 - R ^ 2) ^ 2 := by
    rw [integral_add ht12 (ht3.const_mul _),
      integral_add (ht1.const_mul _) (ht2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_prod_mul (fun x : ℝ ↦ x ^ 2) (fun y : ℝ ↦ y ^ 2),
      integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y * (1 - y ^ 2)),
      integral_fun_snd (fun y : ℝ ↦ (1 - y ^ 2) ^ 2),
      probReal_univ, one_smul,
      show ∫ x : ℝ, x ∂γ = 0 from ProbabilityTheory.integral_id_gaussianReal,
      integral_pow_two_gaussianReal]
    have h1m2 : ∫ y : ℝ, (1 - y ^ 2) ^ 2 ∂γ = 2 := by
      have hq : (fun y : ℝ ↦ (1 - y ^ 2) ^ 2) = fun y ↦ (1 : ℝ) - 2 * y ^ 2 + y ^ 4 := by
        ext y; ring
      have hq1 : Integrable (fun y : ℝ ↦ (1 : ℝ) - 2 * y ^ 2) γ :=
        (integrable_const (1 : ℝ)).sub ((hint_pow 2).const_mul 2)
      rw [hq, integral_add hq1 (hint_pow 4),
        integral_sub (integrable_const (1 : ℝ)) ((hint_pow 2).const_mul 2),
        integral_const, probReal_univ, one_smul, integral_const_mul,
        integral_pow_two_gaussianReal, integral_pow_four_gaussianReal]
      norm_num
    rw [h1m2]
    field_simp [h1.ne']
    ring
  exact hsum_int

/-- Total Fisher information of $N$ i.i.d. bivariate normal sample pairs:
$I_N(R) = N \cdot \frac{1 + R^2}{(1 - R^2)^2}$. -/
theorem toReal_fisherInfo_pi_bivariateNormalLaw {R : ℝ} (hR : R ∈ Set.Ioo (-1) 1) (N : ℕ) :
    (InformationTheory.fisherInfo
      (fun r ↦ Measure.pi fun _ : Fin N ↦ bivariateNormalLaw r) R).toReal =
      (N : ℝ) * ((1 + R ^ 2) / (1 - R ^ 2) ^ 2) := by
  rw [(hasScoreAt_bivariateNormalLaw hR).fisherInfo_pi, Fintype.card_fin,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, toReal_fisherInfo_bivariateNormalLaw hR]

/-- Cross-correlation Cramér–Rao bound: for $N \ge 1$ i.i.d. sample pairs drawn from
`bivariateNormalLaw R` ($R \in (-1, 1)$) and any locally unbiased correlation estimator $\hat{R}$
satisfying standard $L^2$ regularity near $R$,
$$\mathrm{Var}(\hat{R}) \ge \frac{(1 - R^2)^2}{N(1 + R^2)}.$$ -/
theorem cramerRao_bivariateNormal_corr {R : ℝ} (hR : R ∈ Set.Ioo (-1) 1) {N : ℕ} (hN : 1 ≤ N)
    {Rhat : (Fin N → EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hRhat_meas : Measurable Rhat)
    (hRhat_lp : ∀ᶠ r in 𝓝 R,
      MemLp Rhat 2 (Measure.pi fun _ : Fin N ↦ bivariateNormalLaw r))
    (hRhat_cont : ContinuousAt
      (fun r ↦ ∫ ω, Rhat ω ^ 2 ∂(Measure.pi fun _ : Fin N ↦ bivariateNormalLaw r)) R)
    (hunb : ∀ᶠ r in 𝓝 R,
      ∫ ω, Rhat ω ∂(Measure.pi fun _ : Fin N ↦ bivariateNormalLaw r) = r) :
    (1 - R ^ 2) ^ 2 / ((N : ℝ) * (1 + R ^ 2)) ≤
      variance Rhat (Measure.pi fun _ : Fin N ↦ bivariateNormalLaw R) := by
  have h1 : 0 < 1 - R ^ 2 := by nlinarith [hR.1, hR.2]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hcrb :=
    ((hasScoreAt_bivariateNormalLaw hR).pi (ι := Fin N)).inv_fisherInfo_le_variance_of_unbiased
      hRhat_meas hRhat_lp hRhat_cont hunb
  rw [toReal_fisherInfo_pi_bivariateNormalLaw hR N] at hcrb
  have heq : 1 / ((N : ℝ) * ((1 + R ^ 2) / (1 - R ^ 2) ^ 2)) =
      (1 - R ^ 2) ^ 2 / ((N : ℝ) * (1 + R ^ 2)) := by
    field_simp [h1.ne', hN_pos.ne', (show (1 + R ^ 2 : ℝ) ≠ 0 by positivity)]
  rwa [heq] at hcrb

end BivariateNormalScore

/-! ### 2. Signal-to-Noise Ratio (SNR) and 3 dB Doubling Rule -/

section SNR

/-- Signal-to-noise ratio of a cross-correlator with error standard deviation $\bar{\sigma} > 0$:
$\mathrm{SNR}(\bar{\sigma}) = 20 \log_{10}(1 / \bar{\sigma})$. -/
def correlatorSNR (σ_bar : ℝ) : ℝ :=
  20 * Real.logb 10 (1 / σ_bar)

/-- Definitional unfolding of `correlatorSNR`. -/
theorem correlatorSNR_def (σ_bar : ℝ) :
    correlatorSNR σ_bar = 20 * Real.logb 10 (1 / σ_bar) := rfl

/-- Doubling the sample length $N \mapsto 2N$ reduces the Monte-Carlo averaging error standard
deviation by $\bar{\sigma} \mapsto \bar{\sigma} / \sqrt{2}$ and increases the SNR by
$10 \log_{10} 2$ dB. -/
theorem correlatorSNR_div_sqrt_two {σ_bar : ℝ} (hσ : 0 < σ_bar) :
    correlatorSNR (σ_bar / √2) = correlatorSNR σ_bar + 10 * Real.logb 10 2 := by
  rw [correlatorSNR_def, correlatorSNR_def, one_div_div,
    show √2 / σ_bar = √2 * (1 / σ_bar) by ring,
    Real.logb_mul (Real.sqrt_pos.mpr zero_lt_two).ne' (one_div_ne_zero hσ.ne'),
    Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos zero_lt_two]
  ring

/-- The doubling SNR gain $10 \log_{10} 2$ exceeds $3\text{ dB}$
(since $2^{10} = 1024 > 1000 = 10^3$). -/
theorem three_lt_ten_mul_logb_ten_two : 3 < 10 * Real.logb 10 2 := by
  have h10 : (1 : ℝ) < 10 := by norm_num
  have hpow : (10 : ℝ) ^ (3 : ℝ) < (2 : ℝ) ^ (10 : ℝ) := by norm_num
  have hlog := (Real.logb_lt_logb h10 (by positivity) hpow)
  rw [Real.logb_rpow (by positivity) (by norm_num),
    Real.logb_rpow_eq_mul_logb_of_pos zero_lt_two] at hlog
  exact hlog

end SNR

/-! ### 3. Empirical Correlator Variance: Gaussian ($1 + R^2$) vs. Uniform ($1 - \frac{1}{5} R^2$)
-/

section EmpiricalVarianceComparison

/-- Empirical correlator variance formula:
$\mathrm{Var}(X Y) = \mathbb{E}[X^2 Y^2] - (\mathbb{E}[X Y])^2$. -/
theorem variance_mul_eq_integral_sq_mul_sq_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} (hXY : MemLp (fun ω ↦ X ω * Y ω) 2 P) :
    variance (fun ω ↦ X ω * Y ω) P =
      ∫ ω, X ω ^ 2 * Y ω ^ 2 ∂P - (∫ ω, X ω * Y ω ∂P) ^ 2 := by
  rw [variance_eq_sub hXY]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Pi.pow_apply]; ring

/-- Gaussian empirical correlator variance: under `bivariateNormalLaw R` ($R \in [-1, 1]$),
$\mathrm{Var}(X Y) = 1 + R^2$. -/
theorem variance_mul_coords_bivariateNormalLaw {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    variance (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 1) (bivariateNormalLaw R) =
      1 + R ^ 2 := by
  have hXY : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 1) 2 (bivariateNormalLaw R) := by
    have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 1) := by fun_prop
    rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
    obtain ⟨C, B, hC, hB, hdom⟩ := poly_bound_exp_growth 1 zero_le_one
    refine (integrable_of_exp_growth_bivariateNormalLaw (G := fun x y : ℝ ↦ (x * y) ^ 2)
      (by fun_prop) hC hB (fun x y ↦ ?_) hR).congr (ae_of_all _ fun z ↦ ?_)
    · rw [abs_of_nonneg (sq_nonneg _)]
      have hle : (x * y) ^ 2 ≤ 1 * (1 + x ^ 2 + y ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (x * y)]
      exact hle.trans (hdom x y)
    · dsimp only; rw [Real.norm_eq_abs, sq_abs]
  rw [variance_mul_eq_integral_sq_mul_sq_sub hXY, integral_mul_coords_bivariateNormalLaw hR,
    bivariateNormalLaw_eq_map_gaussianReal_prod hR]
  have hmeas4 : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 ^ 2 * z 1 ^ 2) := by fun_prop
  rw [integral_map (measurable_linearMixing_crb R).aemeasurable hmeas4.aestronglyMeasurable]
  let γ := ProbabilityTheory.gaussianReal 0 1
  have h1 : 0 ≤ 1 - R ^ 2 := by nlinarith [hR.1, hR.2]
  have hsq : √(1 - R ^ 2) ^ 2 = 1 - R ^ 2 := Real.sq_sqrt h1
  have hpt : (fun p : ℝ × ℝ ↦
      ((WithLp.toLp 2 (fun i : Fin 2 ↦
          if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) 0) ^ 2 *
        ((WithLp.toLp 2 (fun i : Fin 2 ↦
          if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) 1) ^ 2) =
      fun p : ℝ × ℝ ↦
        R ^ 2 * p.1 ^ 4 + (2 * R * √(1 - R ^ 2)) * (p.1 ^ 3 * p.2) +
          (1 - R ^ 2) * (p.1 ^ 2 * p.2 ^ 2) := by
    ext p
    simp only [↓reduceIte, one_ne_zero]
    calc p.1 ^ 2 * (R * p.1 + √(1 - R ^ 2) * p.2) ^ 2
        = R ^ 2 * p.1 ^ 4 + (2 * R * √(1 - R ^ 2)) * (p.1 ^ 3 * p.2) +
            √(1 - R ^ 2) ^ 2 * (p.1 ^ 2 * p.2 ^ 2) := by ring
      _ = R ^ 2 * p.1 ^ 4 + (2 * R * √(1 - R ^ 2)) * (p.1 ^ 3 * p.2) +
            (1 - R ^ 2) * (p.1 ^ 2 * p.2 ^ 2) := by rw [hsq]
  rw [hpt]
  have hint_pow := integrable_pow_gaussianReal
  have ht1 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 4) (γ.prod γ) := (hint_pow 4).comp_fst γ
  have ht2 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 3 * p.2) (γ.prod γ) :=
    ((hint_pow 3).mul_prod (hint_pow 1)).congr (ae_of_all _ fun p ↦ by simp [pow_one])
  have ht3 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * p.2 ^ 2) (γ.prod γ) :=
    (hint_pow 2).mul_prod (hint_pow 2)
  have hsum4 :
      ∫ p : ℝ × ℝ,
        (R ^ 2 * p.1 ^ 4 + (2 * R * √(1 - R ^ 2)) * (p.1 ^ 3 * p.2)) +
          (1 - R ^ 2) * (p.1 ^ 2 * p.2 ^ 2) ∂(γ.prod γ) =
      1 + 2 * R ^ 2 := by
    have ht12 : Integrable (fun p : ℝ × ℝ ↦
        R ^ 2 * p.1 ^ 4 + (2 * R * √(1 - R ^ 2)) * (p.1 ^ 3 * p.2)) (γ.prod γ) :=
      (ht1.const_mul _).add (ht2.const_mul _)
    rw [integral_add ht12 (ht3.const_mul _),
      integral_add (ht1.const_mul _) (ht2.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_fun_fst (fun x : ℝ ↦ x ^ 4), probReal_univ, one_smul,
      integral_prod_mul (fun x : ℝ ↦ x ^ 3) (fun y : ℝ ↦ y),
      integral_prod_mul (fun x : ℝ ↦ x ^ 2) (fun y : ℝ ↦ y ^ 2),
      integral_pow_four_gaussianReal, integral_pow_three_gaussianReal,
      integral_pow_two_gaussianReal]
    ring
  rw [hsum4]
  ring

/-- Normalized symmetric uniform distribution $\mathrm{Uniform}(-\sqrt{3}, \sqrt{3})$ with zero
mean, unit variance, and fourth moment $\frac{9}{5}$. -/
def uniformSymmetricLaw : Measure ℝ :=
  (ENNReal.ofReal (2 * √3))⁻¹ • volume.restrict (Set.Icc (-√3) √3)

instance instIsProbabilityMeasureUniformSymmetricLaw :
    IsProbabilityMeasure uniformSymmetricLaw := by
  constructor
  have hpos : 0 < 2 * √3 := by positivity
  rw [uniformSymmetricLaw, smul_apply, Measure.restrict_apply_univ,
    Real.volume_Icc, sub_neg_eq_add, ← two_mul, smul_eq_mul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top]

private lemma integral_uniformSymmetricLaw_eq (f : ℝ → ℝ) :
    ∫ x, f x ∂uniformSymmetricLaw = (2 * √3)⁻¹ * ∫ x in (-√3)..√3, f x := by
  have hpos : 0 < 2 * √3 := by positivity
  rw [uniformSymmetricLaw, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hpos.le, smul_eq_mul,
    intervalIntegral.integral_of_le (by linarith [Real.sqrt_nonneg 3]),
    Measure.restrict_congr_set Ioc_ae_eq_Icc]

private lemma integrable_uniformSymmetricLaw_of_continuous {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable f uniformSymmetricLaw := by
  have hpos : 0 < 2 * √3 := by positivity
  rw [uniformSymmetricLaw]
  exact (hf.integrableOn_Icc).smul_measure
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hpos).ne')

private lemma integral_id_uniformSymmetricLaw : ∫ x, x ∂uniformSymmetricLaw = 0 := by
  rw [integral_uniformSymmetricLaw_eq, integral_id]
  ring

private lemma integral_pow_two_uniformSymmetricLaw : ∫ x, x ^ 2 ∂uniformSymmetricLaw = 1 := by
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  rw [integral_uniformSymmetricLaw_eq, integral_pow]
  norm_num
  calc (√3)⁻¹ * (1 / 2) * ((√3 ^ 3 - (-√3) ^ 3) / 3)
      = (√3)⁻¹ * (1 / 2) * ((2 * (√3 ^ 2 * √3)) / 3) := by ring
    _ = (√3)⁻¹ * (1 / 2) * ((2 * (3 * √3)) / 3) := by rw [hsq]
    _ = 1 := by field_simp [hpos.ne']

private lemma integral_pow_three_uniformSymmetricLaw : ∫ x, x ^ 3 ∂uniformSymmetricLaw = 0 := by
  rw [integral_uniformSymmetricLaw_eq, integral_pow]
  ring

private lemma integral_pow_four_uniformSymmetricLaw :
    ∫ x, x ^ 4 ∂uniformSymmetricLaw = 9 / 5 := by
  have hsq : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpos : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
  rw [integral_uniformSymmetricLaw_eq, integral_pow]
  norm_num
  calc (√3)⁻¹ * (1 / 2) * ((√3 ^ 5 - (-√3) ^ 5) / 5)
      = (√3)⁻¹ * (1 / 2) * ((2 * ((√3 ^ 2) ^ 2 * √3)) / 5) := by ring
    _ = (√3)⁻¹ * (1 / 2) * ((2 * ((3 : ℝ) ^ 2 * √3)) / 5) := by rw [hsq]
    _ = 9 / 5 := by field_simp [hpos.ne']; norm_num

/-- Correlated symmetric jointly uniform distribution on `EuclideanSpace ℝ (Fin 2)` obtained by
linear mixing $(U, R U + \sqrt{1 - R^2} V)$ of independent `uniformSymmetricLaw` marginals. -/
def correlatedUniformLaw (R : ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (uniformSymmetricLaw.prod uniformSymmetricLaw).map
    (fun p : ℝ × ℝ ↦
      WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2))

instance instIsProbabilityMeasureCorrelatedUniformLaw (R : ℝ) :
    IsProbabilityMeasure (correlatedUniformLaw R) :=
  ⟨by
    rw [correlatedUniformLaw, Measure.map_apply (measurable_linearMixing_crb R) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩

/-- Pearson correlation of the coordinates under `correlatedUniformLaw R` equals $R$ for all
$R \in [-1, 1]$. -/
theorem pearsonCorr_coords_correlatedUniformLaw {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    ProbabilityTheory.pearsonCorr
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (correlatedUniformLaw R) = R := by
  have h1 : 0 ≤ 1 - R ^ 2 := by nlinarith [hR.1, hR.2]
  have hsq : √(1 - R ^ 2) ^ 2 = 1 - R ^ 2 := Real.sq_sqrt h1
  let μ := uniformSymmetricLaw
  have hm0 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) 2 (correlatedUniformLaw R) := by
    rw [memLp_two_iff_integrable_sq_norm (by fun_prop), correlatedUniformLaw,
      integrable_map_measure (by fun_prop) (measurable_linearMixing_crb R).aemeasurable]
    dsimp only [Function.comp_def]
    have hpt : (fun p : ℝ × ℝ ↦
        ‖(WithLp.toLp 2 (fun i : Fin 2 ↦
          if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) 0‖ ^ 2) =
        fun p : ℝ × ℝ ↦ p.1 ^ 2 := by ext p; simp [Real.norm_eq_abs, sq_abs]
    rw [hpt]
    exact (integrable_uniformSymmetricLaw_of_continuous (continuous_pow 2)).comp_fst μ
  have hm1 : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) 2 (correlatedUniformLaw R) := by
    rw [memLp_two_iff_integrable_sq_norm (by fun_prop), correlatedUniformLaw,
      integrable_map_measure (by fun_prop) (measurable_linearMixing_crb R).aemeasurable]
    dsimp only [Function.comp_def]
    have hpt : (fun p : ℝ × ℝ ↦
        ‖(WithLp.toLp 2 (fun i : Fin 2 ↦
          if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) 1‖ ^ 2) =
        fun p : ℝ × ℝ ↦
          R ^ 2 * p.1 ^ 2 + (2 * R * √(1 - R ^ 2)) * (p.1 * p.2) + (1 - R ^ 2) * p.2 ^ 2 := by
      ext p
      simp only [one_ne_zero, ↓reduceIte, Real.norm_eq_abs, sq_abs]
      calc (R * p.1 + √(1 - R ^ 2) * p.2) ^ 2
          = R ^ 2 * p.1 ^ 2 + (2 * R * √(1 - R ^ 2)) * (p.1 * p.2) +
              √(1 - R ^ 2) ^ 2 * p.2 ^ 2 := by ring
        _ = R ^ 2 * p.1 ^ 2 + (2 * R * √(1 - R ^ 2)) * (p.1 * p.2) +
              (1 - R ^ 2) * p.2 ^ 2 := by rw [hsq]
    rw [hpt]
    have hp1 := integrable_uniformSymmetricLaw_of_continuous continuous_id
    have hp2 := integrable_uniformSymmetricLaw_of_continuous (continuous_pow 2)
    exact (((hp2.comp_fst μ).const_mul _).add ((hp1.mul_prod hp1).const_mul _)).add
      ((hp2.comp_snd μ).const_mul _)
  have hint0 : ∫ z : EuclideanSpace ℝ (Fin 2), z 0 ∂(correlatedUniformLaw R) = 0 := by
    rw [correlatedUniformLaw,
      integral_map (measurable_linearMixing_crb R).aemeasurable (by fun_prop)]
    have hpt : (fun p : ℝ × ℝ ↦
        (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) 0) =
        fun p : ℝ × ℝ ↦ p.1 := by ext p; simp
    rw [hpt, integral_fun_fst (fun x : ℝ ↦ x), integral_id_uniformSymmetricLaw, smul_zero]
  have hint1 : ∫ z : EuclideanSpace ℝ (Fin 2), z 1 ∂(correlatedUniformLaw R) = 0 := by
    rw [correlatedUniformLaw,
      integral_map (measurable_linearMixing_crb R).aemeasurable (by fun_prop)]
    have hpt : (fun p : ℝ × ℝ ↦
        (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) 1) =
        fun p : ℝ × ℝ ↦ R * p.1 + √(1 - R ^ 2) * p.2 := by ext p; simp
    have hp1 := integrable_uniformSymmetricLaw_of_continuous continuous_id
    have hp1_fst : Integrable (fun p : ℝ × ℝ ↦ p.1) (μ.prod μ) := hp1.comp_fst μ
    have hp1_snd : Integrable (fun p : ℝ × ℝ ↦ p.2) (μ.prod μ) := hp1.comp_snd μ
    rw [hpt, integral_add (hp1_fst.const_mul _) (hp1_snd.const_mul _),
      integral_const_mul, integral_const_mul, integral_fun_fst (fun x : ℝ ↦ x),
      integral_fun_snd (fun y : ℝ ↦ y), integral_id_uniformSymmetricLaw]
    ring
  have hvar0 : variance (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) (correlatedUniformLaw R) = 1 := by
    rw [variance_of_integral_eq_zero hm0.aemeasurable hint0, correlatedUniformLaw,
      integral_map (measurable_linearMixing_crb R).aemeasurable (by fun_prop)]
    have hpt : (fun p : ℝ × ℝ ↦
        ((WithLp.toLp 2 (fun i : Fin 2 ↦
          if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) 0) ^ 2) =
        fun p : ℝ × ℝ ↦ p.1 ^ 2 := by ext p; simp
    rw [hpt, integral_fun_fst (fun x : ℝ ↦ x ^ 2), probReal_univ, one_smul,
      integral_pow_two_uniformSymmetricLaw]
  have hvar1 : variance (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) (correlatedUniformLaw R) = 1 := by
    rw [variance_of_integral_eq_zero hm1.aemeasurable hint1, correlatedUniformLaw,
      integral_map (measurable_linearMixing_crb R).aemeasurable (by fun_prop)]
    have hpt : (fun p : ℝ × ℝ ↦
        ((WithLp.toLp 2 (fun i : Fin 2 ↦
          if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) 1) ^ 2) =
        fun p : ℝ × ℝ ↦
          R ^ 2 * p.1 ^ 2 + (2 * R * √(1 - R ^ 2)) * (p.1 * p.2) + (1 - R ^ 2) * p.2 ^ 2 := by
      ext p
      simp only [one_ne_zero, ↓reduceIte]
      calc (R * p.1 + √(1 - R ^ 2) * p.2) ^ 2
          = R ^ 2 * p.1 ^ 2 + (2 * R * √(1 - R ^ 2)) * (p.1 * p.2) +
              √(1 - R ^ 2) ^ 2 * p.2 ^ 2 := by ring
        _ = R ^ 2 * p.1 ^ 2 + (2 * R * √(1 - R ^ 2)) * (p.1 * p.2) +
              (1 - R ^ 2) * p.2 ^ 2 := by rw [hsq]
    have hp1 := integrable_uniformSymmetricLaw_of_continuous continuous_id
    have hp2 := integrable_uniformSymmetricLaw_of_continuous (continuous_pow 2)
    have h11 : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (μ.prod μ) := hp1.mul_prod hp1
    have h2_12 : Integrable (fun p : ℝ × ℝ ↦
        R ^ 2 * p.1 ^ 2 + (2 * R * √(1 - R ^ 2)) * (p.1 * p.2)) (μ.prod μ) :=
      ((hp2.comp_fst μ).const_mul _).add (h11.const_mul _)
    have hsum2 :
        ∫ p : ℝ × ℝ,
          (R ^ 2 * p.1 ^ 2 + (2 * R * √(1 - R ^ 2)) * (p.1 * p.2)) +
            (1 - R ^ 2) * p.2 ^ 2 ∂(μ.prod μ) = 1 := by
      rw [integral_add h2_12 ((hp2.comp_snd μ).const_mul _),
        integral_add ((hp2.comp_fst μ).const_mul _) (h11.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_fun_fst (fun x : ℝ ↦ x ^ 2), integral_fun_snd (fun y : ℝ ↦ y ^ 2),
        integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), probReal_univ, one_smul,
        integral_pow_two_uniformSymmetricLaw, integral_id_uniformSymmetricLaw]
      ring
    rw [hpt, hsum2]
  have hmul : ∫ z : EuclideanSpace ℝ (Fin 2), z 0 * z 1 ∂(correlatedUniformLaw R) = R := by
    rw [correlatedUniformLaw,
      integral_map (measurable_linearMixing_crb R).aemeasurable (by fun_prop)]
    have hpt : (fun p : ℝ × ℝ ↦
        (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) 0 *
          (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) 1) =
        fun p : ℝ × ℝ ↦ R * p.1 ^ 2 + √(1 - R ^ 2) * (p.1 * p.2) := by
      ext p; simp; ring
    have hp1 := integrable_uniformSymmetricLaw_of_continuous continuous_id
    have hp2 := integrable_uniformSymmetricLaw_of_continuous (continuous_pow 2)
    have h11 : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (μ.prod μ) := hp1.mul_prod hp1
    rw [hpt, integral_add ((hp2.comp_fst μ).const_mul _) (h11.const_mul _),
      integral_const_mul, integral_const_mul, integral_fun_fst (fun x : ℝ ↦ x ^ 2),
      integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), probReal_univ, one_smul,
      integral_pow_two_uniformSymmetricLaw, integral_id_uniformSymmetricLaw]
    ring
  rw [pearsonCorr_eq_integral_mul_of_zero_mean_unit_var hm0 hm1 hint0 hint1 hvar0 hvar1, hmul]

/-- Symmetric jointly uniform empirical correlator variance: under `correlatedUniformLaw R`
($R \in [-1, 1]$), $\mathrm{Var}(X Y) = 1 - \frac{1}{5} R^2$. -/
theorem variance_mul_coords_correlatedUniformLaw {R : ℝ} (hR : R ∈ Set.Icc (-1) 1) :
    variance (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 1) (correlatedUniformLaw R) =
      1 - (1 / 5) * R ^ 2 := by
  have h1 : 0 ≤ 1 - R ^ 2 := by nlinarith [hR.1, hR.2]
  have hsq : √(1 - R ^ 2) ^ 2 = 1 - R ^ 2 := Real.sq_sqrt h1
  let μ := uniformSymmetricLaw
  have hp1 := integrable_uniformSymmetricLaw_of_continuous continuous_id
  have hp2 := integrable_uniformSymmetricLaw_of_continuous (continuous_pow 2)
  have hp3 := integrable_uniformSymmetricLaw_of_continuous (continuous_pow 3)
  have hp4 := integrable_uniformSymmetricLaw_of_continuous (continuous_pow 4)
  have h11 : Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (μ.prod μ) := hp1.mul_prod hp1
  have h31 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 3 * p.2) (μ.prod μ) := hp3.mul_prod hp1
  have hXY : MemLp (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 1) 2 (correlatedUniformLaw R) := by
    rw [memLp_two_iff_integrable_sq_norm (by fun_prop), correlatedUniformLaw,
      integrable_map_measure (by fun_prop) (measurable_linearMixing_crb R).aemeasurable]
    dsimp only [Function.comp_def]
    have hpt : (fun p : ℝ × ℝ ↦
        ‖(WithLp.toLp 2 (fun i : Fin 2 ↦
            if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) 0 *
          (WithLp.toLp 2 (fun i : Fin 2 ↦
            if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) 1‖ ^ 2) =
        fun p : ℝ × ℝ ↦
          R ^ 2 * p.1 ^ 4 + (2 * R * √(1 - R ^ 2)) * (p.1 ^ 3 * p.2) +
            (1 - R ^ 2) * (p.1 ^ 2 * p.2 ^ 2) := by
      ext p
      simp only [↓reduceIte, one_ne_zero, Real.norm_eq_abs, sq_abs]
      calc (p.1 * (R * p.1 + √(1 - R ^ 2) * p.2)) ^ 2
          = R ^ 2 * p.1 ^ 4 + (2 * R * √(1 - R ^ 2)) * (p.1 ^ 3 * p.2) +
              √(1 - R ^ 2) ^ 2 * (p.1 ^ 2 * p.2 ^ 2) := by ring
        _ = R ^ 2 * p.1 ^ 4 + (2 * R * √(1 - R ^ 2)) * (p.1 ^ 3 * p.2) +
              (1 - R ^ 2) * (p.1 ^ 2 * p.2 ^ 2) := by rw [hsq]
    rw [hpt]
    exact (((hp4.comp_fst μ).const_mul _).add (h31.const_mul _)).add
      ((hp2.mul_prod hp2).const_mul _)
  have hmul_eq : ∫ z : EuclideanSpace ℝ (Fin 2), z 0 * z 1 ∂(correlatedUniformLaw R) = R := by
    rw [correlatedUniformLaw,
      integral_map (measurable_linearMixing_crb R).aemeasurable (by fun_prop)]
    have hpt : (fun p : ℝ × ℝ ↦
        (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) 0 *
          (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) 1) =
        fun p : ℝ × ℝ ↦ R * p.1 ^ 2 + √(1 - R ^ 2) * (p.1 * p.2) := by
      ext p; simp; ring
    rw [hpt, integral_add ((hp2.comp_fst μ).const_mul _) (h11.const_mul _),
      integral_const_mul, integral_const_mul, integral_fun_fst (fun x : ℝ ↦ x ^ 2),
      integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y), probReal_univ, one_smul,
      integral_pow_two_uniformSymmetricLaw, integral_id_uniformSymmetricLaw]
    ring
  rw [variance_mul_eq_integral_sq_mul_sq_sub hXY, hmul_eq, correlatedUniformLaw,
    integral_map (measurable_linearMixing_crb R).aemeasurable (by fun_prop)]
  have hpt4 : (fun p : ℝ × ℝ ↦
      ((WithLp.toLp 2 (fun i : Fin 2 ↦
          if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) 0) ^ 2 *
        ((WithLp.toLp 2 (fun i : Fin 2 ↦
          if i = 0 then p.1 else R * p.1 + √(1 - R ^ 2) * p.2)) 1) ^ 2) =
      fun p : ℝ × ℝ ↦
        R ^ 2 * p.1 ^ 4 + (2 * R * √(1 - R ^ 2)) * (p.1 ^ 3 * p.2) +
          (1 - R ^ 2) * (p.1 ^ 2 * p.2 ^ 2) := by
    ext p
    simp only [↓reduceIte, one_ne_zero]
    calc p.1 ^ 2 * (R * p.1 + √(1 - R ^ 2) * p.2) ^ 2
        = R ^ 2 * p.1 ^ 4 + (2 * R * √(1 - R ^ 2)) * (p.1 ^ 3 * p.2) +
            √(1 - R ^ 2) ^ 2 * (p.1 ^ 2 * p.2 ^ 2) := by ring
      _ = R ^ 2 * p.1 ^ 4 + (2 * R * √(1 - R ^ 2)) * (p.1 ^ 3 * p.2) +
            (1 - R ^ 2) * (p.1 ^ 2 * p.2 ^ 2) := by rw [hsq]
  have hsum4 :
      ∫ p : ℝ × ℝ,
        (R ^ 2 * p.1 ^ 4 + (2 * R * √(1 - R ^ 2)) * (p.1 ^ 3 * p.2)) +
          (1 - R ^ 2) * (p.1 ^ 2 * p.2 ^ 2) ∂(μ.prod μ) =
      1 + (4 / 5) * R ^ 2 := by
    have h4_12 : Integrable (fun p : ℝ × ℝ ↦
        R ^ 2 * p.1 ^ 4 + (2 * R * √(1 - R ^ 2)) * (p.1 ^ 3 * p.2)) (μ.prod μ) :=
      ((hp4.comp_fst μ).const_mul _).add (h31.const_mul _)
    rw [integral_add h4_12 ((hp2.mul_prod hp2).const_mul _),
      integral_add ((hp4.comp_fst μ).const_mul _) (h31.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_fun_fst (fun x : ℝ ↦ x ^ 4), probReal_univ, one_smul,
      integral_prod_mul (fun x : ℝ ↦ x ^ 3) (fun y : ℝ ↦ y),
      integral_prod_mul (fun x : ℝ ↦ x ^ 2) (fun y : ℝ ↦ y ^ 2),
      integral_pow_four_uniformSymmetricLaw, integral_pow_three_uniformSymmetricLaw,
      integral_pow_two_uniformSymmetricLaw]
    ring
  rw [hpt4, hsum4]
  ring

end EmpiricalVarianceComparison

end Papers.arxiv_2304_09242
