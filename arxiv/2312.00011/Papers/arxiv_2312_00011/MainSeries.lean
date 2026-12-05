module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janez Komelj, "The Bivariate Normal
   Integral via Owen's T Function as a Modified Euler's Arctangent Series", arXiv:2312.00011
   (v2), https://arxiv.org/abs/2312.00011, DOI: https://doi.org/10.4236/ajcm.2023.134026.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00011.OwensTSeries

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Modified Euler's Arctangent Series for the Bivariate Normal Integral

This module establishes the lower and upper regularized incomplete gamma series representations,
truncation decompositions, remainder bounds, term-monotonicity properties, univariate normal CDF
corollary, general two-argument bivariate normal CDF expansions, and reciprocal-parameter
truncations for $\Phi_\varrho^2(h, 0)$, $\Phi_\varrho^2(x, y)$, and $T(h, r)$ under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2312.00011».hasSum_bivariateNormalCDF_lowerGamma_slope`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_lowerGamma_slope_tsum`,
  `Papers.«arxiv-2312.00011».hasSum_bivariateNormalCDF_lowerGamma_corr`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_lowerGamma_corr_tsum`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_lowerGammaPartialSum_sub_remainder`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_lowerGammaRemainder_bounds`,
  `Papers.«arxiv-2312.00011».strictAnti_lowerGammaSeries_term`:
  lower regularized gamma series for $\Phi_\varrho^2(h, 0)$, truncation bounds, and strict term
  antitonicity when $r h \ne 0$.
* `Papers.«arxiv-2312.00011».normalCDFGammaSeries`,
  `Papers.«arxiv-2312.00011».cdf_gaussianReal_quadratic_normalCDFGammaSeries`,
  `Papers.«arxiv-2312.00011».cdf_gaussianReal_eq_half_add_sgn_mul_sqrt`,
  `Papers.«arxiv-2312.00011».tendsto_normalCDFGammaSeries_atTop`,
  `Papers.«arxiv-2312.00011».tsum_factorial_div_odd_doubleFactorial_eq_pi_div_two`:
  series representation $\Phi(h) = \frac{1}{2} + \mathrm{sgn}(h)\sqrt{S}$ for all $h \in \mathbb{R}$
  and its $h \to \infty$ limit identity $\sum_{k=0}^\infty k! / (2k + 1)!! = \pi / 2$.
* `Papers.«arxiv-2312.00011».hasSum_bivariateNormalCDF_upperGamma_slope`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_upperGamma_slope_tsum`,
  `Papers.«arxiv-2312.00011».hasSum_bivariateNormalCDF_upperGamma_corr`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_upperGamma_corr_tsum`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_upperGammaPartialSum_add_remainder`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_upperGammaRemainder_bounds`,
  `Papers.«arxiv-2312.00011».tendsto_alzerSeq_atTop`,
  `Papers.«arxiv-2312.00011».strictMonoOn_regularizedUpperGamma_left`,
  `Papers.«arxiv-2312.00011».not_antitone_upperGammaSeries_term_three_one`:
  upper regularized gamma series for $\Phi_\varrho^2(h, 0)$, Alzer rate limit $\lim_{k\to\infty}
  s_{k+1} = 0$, shape monotonicity of $Q(a, x)$, and concrete non-monotonicity witness at
  $(h, r) = (3, 1)$.
* `Papers.«arxiv-2312.00011».bivariateQuad`,
  `Papers.«arxiv-2312.00011».corollary2LowerSum`,
  `Papers.«arxiv-2312.00011».corollary2UpperSum`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_corollary2LowerSum`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_corollary2UpperSum`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_corollary2UpperSum_axis`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_half_zero_one_ne_corollary2UpperSum`:
  general two-argument expansions of $\Phi_\varrho^2(x, y)$, unified axis-corrected formula, and
  counterexample on the coordinate axes.
* `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_lowerGammaPartialSum_inv`,
  `Papers.«arxiv-2312.00011».bivariateNormalCDF_eq_upperGammaPartialSum_inv`,
  `Papers.«arxiv-2312.00011».owensT_eq_shift_sub_lowerGammaPartialSum_inv`,
  `Papers.«arxiv-2312.00011».owensT_lowerGamma_inv_remainder_bounds`,
  `Papers.«arxiv-2312.00011».owensT_eq_shift_sub_upperGammaPartialSum_inv`,
  `Papers.«arxiv-2312.00011».owensT_upperGamma_inv_remainder_bounds`,
  `Papers.«arxiv-2312.00011».owensT_zero_right_ne_shift_sub_upperGamma_inv_tsum`:
  transformed reciprocal-parameter truncations and remainder bounds for $\varrho \ne 0$ /
  $r \ne 0$, and $r = 0$ divergence and value-mismatch witness.

## Source correspondence

* `OwenTjk.tex` (`arXiv:2312.00011v2`), Section 4 (Main results,
  lines 417–565; note `\newtheorem{lemma}[theorem]{Lemma}` shares the `theorem` counter):
  - Theorem 3 (`\label{Theorem2}`, Eqs. `(29)`–`(31)` / `\eqref{Eq:Theo2a}`–`\eqref{Eq:Theo2c}`,
    proof Eq. `(32)` / `\eqref{Eq:Theo2d}`, and line 461): Section 1 below (with Eq. `(32)` in
    `Papers.«arxiv-2312.00011».OwensTSeries`).
  - Corollary 1 (Eq. `(33)` / `\eqref{Eq:Corr1a}`, lines 464–478): Section 2 below.
  - Theorem 4 (`\label{Theorem3}`, Eqs. `(34)`–`(36)` / `\eqref{Eq:Theo3a}`–`\eqref{Eq:Theo3c}`
    and line 505): Section 3 below.
  - Corollary 2 (`\label{Corollary2}`, Eq. `(37)` / `\eqref{Eq:Corr2a}`, lines 508–526): Section 4
    below.
  - Transformed parameter truncations (Eqs. `(38)`–`(39)` /
    `\eqref{Eq:Theo2e}`–`\eqref{Eq:Theo3d}`, lines 529–540) and Theorem 5 (`\label{Theorem4}`,
    Eqs. `(40a)`–`(40d)` / `\eqref{Owen6a}`–`\eqref{Owen6d}`, lines 543–565) truncation bounds:
    Section 5 below.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped Nat Topology Interval NNReal Real

namespace Papers.arxiv_2312_00011

/-! ### 1. Lower regularized gamma series for $\Phi_\varrho^2(h, 0)$ and term monotonicity -/

/-- Slope-parameter `HasSum` expansion of $\Phi_\varrho^2(h, 0)$ in terms of the lower regularized
incomplete gamma coefficients for $|\varrho| < 1$. -/
theorem hasSum_bivariateNormalCDF_lowerGamma_slope {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    HasSum (fun k : ℕ ↦
      corrToSlope ρ / (2 * Real.pi * (1 + corrToSlope ρ ^ 2)) *
        (lowerGammaSeriesCoeff (owensTQuad h (corrToSlope ρ)) k *
          (corrToSlope ρ ^ 2 / (1 + corrToSlope ρ ^ 2)) ^ k))
      (1 / 2 * cdf (gaussianReal 0 1) h +
        Real.arctan (corrToSlope ρ) / (2 * Real.pi) - bivariateNormalCDF ρ h 0) := by
  have hs := hasSum_owensT_lowerGamma h (corrToSlope ρ)
  have hcdf := bivariateNormalCDF_zero_right_eq_owensT hρ h
  have hval : Real.arctan (corrToSlope ρ) / (2 * Real.pi) - Real.owensT h (corrToSlope ρ) =
      1 / 2 * cdf (gaussianReal 0 1) h +
        Real.arctan (corrToSlope ρ) / (2 * Real.pi) - bivariateNormalCDF ρ h 0 := by linarith
  rwa [hval] at hs

/-- Slope-parameter `tsum` representation of $\Phi_\varrho^2(h, 0)$ via the lower regularized
incomplete gamma series for $|\varrho| < 1$. -/
theorem bivariateNormalCDF_eq_lowerGamma_slope_tsum {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    bivariateNormalCDF ρ h 0 =
      1 / 2 * cdf (gaussianReal 0 1) h + Real.arctan (corrToSlope ρ) / (2 * Real.pi) -
        corrToSlope ρ / (2 * Real.pi * (1 + corrToSlope ρ ^ 2)) *
          ∑' k : ℕ, lowerGammaSeriesCoeff (owensTQuad h (corrToSlope ρ)) k *
            (corrToSlope ρ ^ 2 / (1 + corrToSlope ρ ^ 2)) ^ k := by
  rw [bivariateNormalCDF_zero_right_eq_owensT hρ h, owensT_eq_arctan_sub_lowerGamma_tsum]
  ring

/-- Summability of the correlation-form lower regularized gamma series
$\sum_{k=0}^\infty c_k(h^2 / (2(1 - \varrho^2)))\,\varrho^{2k+1}$ for $|\varrho| < 1$. -/
theorem summable_lowerGammaSeries_corr {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    Summable (fun k : ℕ ↦
      lowerGammaSeriesCoeff (h ^ 2 / (2 * (1 - ρ ^ 2))) k * ρ ^ (2 * k + 1)) := by
  refine ((summable_lowerGammaSeries h (corrToSlope ρ)).mul_left ρ).congr fun k ↦ ?_
  rw [owensTQuad_corrToSlope hρ h, corrToSlope_sq_div_one_add_sq hρ,
    ← pow_mul, pow_succ' ρ (2 * k)]
  ring

/-- Correlation-parameter `HasSum` expansion of $\Phi_\varrho^2(h, 0)$ in terms of the lower
regularized incomplete gamma coefficients for $|\varrho| < 1$. -/
theorem hasSum_bivariateNormalCDF_lowerGamma_corr {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    HasSum (fun k : ℕ ↦
      √(1 - ρ ^ 2) / (2 * Real.pi) *
        (lowerGammaSeriesCoeff (h ^ 2 / (2 * (1 - ρ ^ 2))) k * ρ ^ (2 * k + 1)))
      (1 / 2 * cdf (gaussianReal 0 1) h +
        Real.arcsin ρ / (2 * Real.pi) - bivariateNormalCDF ρ h 0) := by
  have hs := hasSum_bivariateNormalCDF_lowerGamma_slope hρ h
  rw [← arcsin_eq_arctan_corrToSlope hρ] at hs
  refine hs.congr_fun fun k ↦ ?_
  have hpref : corrToSlope ρ / (2 * Real.pi * (1 + corrToSlope ρ ^ 2)) =
      ρ * (√(1 - ρ ^ 2) / (2 * Real.pi)) := by
    rw [mul_comm (2 * Real.pi), ← div_div, corrToSlope_div_one_add_sq hρ, mul_div_assoc]
  rw [hpref, owensTQuad_corrToSlope hρ h, corrToSlope_sq_div_one_add_sq hρ,
    ← pow_mul, pow_succ' ρ (2 * k)]
  ring

/-- Correlation-parameter `tsum` representation of $\Phi_\varrho^2(h, 0)$ via the lower regularized
incomplete gamma series for $|\varrho| < 1$. -/
theorem bivariateNormalCDF_eq_lowerGamma_corr_tsum {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    bivariateNormalCDF ρ h 0 =
      1 / 2 * cdf (gaussianReal 0 1) h + Real.arcsin ρ / (2 * Real.pi) -
        √(1 - ρ ^ 2) / (2 * Real.pi) *
          ∑' k : ℕ, lowerGammaSeriesCoeff (h ^ 2 / (2 * (1 - ρ ^ 2))) k * ρ ^ (2 * k + 1) := by
  have hs := (hasSum_bivariateNormalCDF_lowerGamma_corr hρ h).tsum_eq
  rw [tsum_mul_left] at hs
  linarith

/-- Truncation decomposition of $\Phi_\varrho^2(h, 0)$ after the $n$-th term of the lower
regularized gamma series for $|\varrho| < 1$ and $n \ge -1$. -/
theorem bivariateNormalCDF_eq_lowerGammaPartialSum_sub_remainder
    {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    bivariateNormalCDF ρ h 0 =
      1 / 2 * cdf (gaussianReal 0 1) h + Real.arctan (corrToSlope ρ) / (2 * Real.pi) -
        corrToSlope ρ * lowerGammaPartialSum h (corrToSlope ρ) n /
          (2 * Real.pi * (1 + corrToSlope ρ ^ 2)) -
        sgn (corrToSlope ρ) * lowerGammaRemainder h (corrToSlope ρ) n := by
  rw [bivariateNormalCDF_zero_right_eq_owensT hρ h,
    owensT_eq_lowerGammaPartialSum_sub_remainder h (corrToSlope ρ) hn]
  ring

/-- Exact absolute truncation error and sharp two-sided remainder bounds for the lower regularized
gamma truncation of $\Phi_\varrho^2(h, 0)$ when $|\varrho| < 1$ and $n \ge -1$. -/
theorem bivariateNormalCDF_lowerGammaRemainder_bounds
    {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    |bivariateNormalCDF ρ h 0 -
        (1 / 2 * cdf (gaussianReal 0 1) h + Real.arctan (corrToSlope ρ) / (2 * Real.pi) -
          corrToSlope ρ * lowerGammaPartialSum h (corrToSlope ρ) n /
            (2 * Real.pi * (1 + corrToSlope ρ ^ 2)))| =
      lowerGammaRemainder h (corrToSlope ρ) n ∧
    0 ≤ lowerGammaRemainder h (corrToSlope ρ) n ∧
    lowerGammaRemainder h (corrToSlope ρ) n ≤
      lowerGammaBound h (corrToSlope ρ) n /
        (1 + Real.exp (-owensTQuad h (corrToSlope ρ)) * corrToSlope ρ ^ 2) ∧
    lowerGammaBound h (corrToSlope ρ) n /
        (1 + Real.exp (-owensTQuad h (corrToSlope ρ)) * corrToSlope ρ ^ 2) ≤
      lowerGammaBound h (corrToSlope ρ) n := by
  obtain ⟨h0, h1, h2⟩ := lowerGammaRemainder_bounds h (corrToSlope ρ) hn
  refine ⟨?_, h0, h1, h2⟩
  have hdec := bivariateNormalCDF_eq_lowerGammaPartialSum_sub_remainder hρ h hn
  have hdiff : bivariateNormalCDF ρ h 0 -
      (1 / 2 * cdf (gaussianReal 0 1) h + Real.arctan (corrToSlope ρ) / (2 * Real.pi) -
        corrToSlope ρ * lowerGammaPartialSum h (corrToSlope ρ) n /
          (2 * Real.pi * (1 + corrToSlope ρ ^ 2))) =
      -(sgn (corrToSlope ρ) * lowerGammaRemainder h (corrToSlope ρ) n) := by linarith
  rw [hdiff, abs_neg, abs_mul, abs_sgn, one_mul, abs_of_nonneg h0]

/-- Strict positivity of the lower regularized gamma coefficient $c_k(q)$ for $q > 0$. -/
theorem lowerGammaSeriesCoeff_pos {q : ℝ} (hq : 0 < q) (k : ℕ) :
    0 < lowerGammaSeriesCoeff q k := by
  rw [lowerGammaSeriesCoeff_def]
  exact mul_pos (evenOddDoubleFactorialRatio_pos k) (regularizedGamma_pos (by positivity) hq)

/-- Strict positivity $c_k(q(h, r)) > 0$ whenever $r h \ne 0$. -/
theorem lowerGammaSeriesCoeff_owensTQuad_pos {h r : ℝ} (hrh : r * h ≠ 0) (k : ℕ) :
    0 < lowerGammaSeriesCoeff (owensTQuad h r) k :=
  lowerGammaSeriesCoeff_pos (owensTQuad_pos (right_ne_zero_of_mul hrh) r) k

/-- Consecutive-term ratio identity
$c_{k+1}(q) / c_k(q) = \frac{2k + 2}{2k + 3}\,\frac{P(k + 2, q)}{P(k + 1, q)}$ for $q > 0$. -/
theorem lowerGammaSeriesCoeff_succ_div_eq {q : ℝ} (hq : 0 < q) (k : ℕ) :
    lowerGammaSeriesCoeff q (k + 1) / lowerGammaSeriesCoeff q k =
      (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3) *
        (regularizedGamma ((k : ℝ) + 2) q / regularizedGamma ((k : ℝ) + 1) q) := by
  have hev_ne : (evenOddDoubleFactorialRatio k) ≠ 0 := (evenOddDoubleFactorialRatio_pos k).ne'
  have hP_ne : regularizedGamma ((k : ℝ) + 1) q ≠ 0 :=
    (regularizedGamma_pos (by positivity) hq).ne'
  rw [lowerGammaSeriesCoeff_def, lowerGammaSeriesCoeff_def, evenOddDoubleFactorialRatio_succ,
    Nat.cast_succ, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
  field_simp [hev_ne, hP_ne]

/-- Strict inequality $c_{k+1}(q) / c_k(q) < 1$ for every $q > 0$ and $k \in \mathbb{N}$. -/
theorem lowerGammaSeriesCoeff_succ_div_lt_one {q : ℝ} (hq : 0 < q) (k : ℕ) :
    lowerGammaSeriesCoeff q (k + 1) / lowerGammaSeriesCoeff q k < 1 := by
  rw [lowerGammaSeriesCoeff_succ_div_eq hq k]
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hP_pos : 0 < regularizedGamma ((k : ℝ) + 1) q := regularizedGamma_pos hk_pos hq
  have hP2_pos : 0 < regularizedGamma ((k : ℝ) + 2) q := regularizedGamma_pos (by positivity) hq
  have hstep := regularizedGamma_add_one hk_pos hq.le
  rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring] at hstep
  have hdrop : 0 < q ^ ((k : ℝ) + 1) * Real.exp (-q) / Real.Gamma ((k : ℝ) + 2) :=
    div_pos (mul_pos (Real.rpow_pos_of_pos hq _) (Real.exp_pos _))
      (Real.Gamma_pos_of_pos (by positivity))
  have hP_lt : regularizedGamma ((k : ℝ) + 2) q < regularizedGamma ((k : ℝ) + 1) q := by
    linarith
  have hrat1 : (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3) < 1 := by
    rw [div_lt_one (by positivity)]; linarith
  have hrat2 : regularizedGamma ((k : ℝ) + 2) q / regularizedGamma ((k : ℝ) + 1) q < 1 :=
    (div_lt_one hP_pos).mpr hP_lt
  exact (mul_le_of_le_one_right (by positivity) hrat2.le).trans_lt hrat1

/-- Consecutive-term ratio identity and strict bound $< 1$ for $c_k(q(h, r))$ when $r h \ne 0$. -/
theorem lowerGammaSeriesCoeff_owensTQuad_succ_div {h r : ℝ} (hrh : r * h ≠ 0) (k : ℕ) :
    lowerGammaSeriesCoeff (owensTQuad h r) (k + 1) /
        lowerGammaSeriesCoeff (owensTQuad h r) k =
      (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3) *
        (regularizedGamma ((k : ℝ) + 2) (owensTQuad h r) /
          regularizedGamma ((k : ℝ) + 1) (owensTQuad h r)) ∧
    lowerGammaSeriesCoeff (owensTQuad h r) (k + 1) /
        lowerGammaSeriesCoeff (owensTQuad h r) k < 1 := by
  have hq : 0 < owensTQuad h r := owensTQuad_pos (right_ne_zero_of_mul hrh) r
  exact ⟨lowerGammaSeriesCoeff_succ_div_eq hq k, lowerGammaSeriesCoeff_succ_div_lt_one hq k⟩

/-- Whenever $r h \ne 0$, the sequence $k \mapsto c_k(q(h, r))\,(r^2 / (1 + r^2))^k$ is strictly
decreasing. -/
theorem strictAnti_lowerGammaSeries_term {h r : ℝ} (hrh : r * h ≠ 0) :
    StrictAnti (fun k : ℕ ↦
      lowerGammaSeriesCoeff (owensTQuad h r) k * (r ^ 2 / (1 + r ^ 2)) ^ k) := by
  have hr : r ≠ 0 := left_ne_zero_of_mul hrh
  have hh : h ≠ 0 := right_ne_zero_of_mul hrh
  have hq : 0 < owensTQuad h r := owensTQuad_pos hh r
  set p : ℝ := r ^ 2 / (1 + r ^ 2)
  have hp_pos : 0 < p := div_pos (sq_pos_of_ne_zero hr) (by positivity)
  have hp_lt : p < 1 := by rw [div_lt_one (by positivity)]; linarith
  refine strictAnti_nat_of_succ_lt fun k ↦ ?_
  have hc_pos : 0 < lowerGammaSeriesCoeff (owensTQuad h r) k := lowerGammaSeriesCoeff_pos hq k
  have hc_lt : lowerGammaSeriesCoeff (owensTQuad h r) (k + 1) <
      lowerGammaSeriesCoeff (owensTQuad h r) k :=
    (div_lt_one hc_pos).mp (lowerGammaSeriesCoeff_succ_div_lt_one hq k)
  have hp_pow_pos : 0 < p ^ k := pow_pos hp_pos k
  have hp_pow_lt : p ^ (k + 1) < p ^ k := by
    rw [pow_succ]; exact mul_lt_of_lt_one_right hp_pow_pos hp_lt
  exact mul_lt_mul'' hc_lt hp_pow_lt (lowerGammaSeriesCoeff_nonneg _ _) (pow_nonneg hp_pos.le _)

/-! ### 2. Univariate standard normal CDF via the regularized gamma series -/

/-- Auxiliary series $S(h) = \frac{1}{2\pi} \sum_{k=0}^\infty \frac{(2k)!!}{(2k + 1)!!}\,
\frac{P(k + 1, h^2)}{2^k}$ governing the standard normal cumulative distribution function. -/
def normalCDFGammaSeries (h : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∑' k : ℕ,
    evenOddDoubleFactorialRatio k * (regularizedGamma ((k : ℝ) + 1) (h ^ 2) / (2 : ℝ) ^ k)

/-- Definitional unfolding of `normalCDFGammaSeries`. -/
theorem normalCDFGammaSeries_def (h : ℝ) :
    normalCDFGammaSeries h = (2 * Real.pi)⁻¹ * ∑' k : ℕ,
      evenOddDoubleFactorialRatio k *
        (regularizedGamma ((k : ℝ) + 1) (h ^ 2) / (2 : ℝ) ^ k) := by rfl

private lemma owensTQuad_neg_one_right (h : ℝ) : owensTQuad h (-1) = h ^ 2 := by
  rw [owensTQuad_def]; ring

/-- Summability of $\sum_{k=0}^\infty \frac{(2k)!!}{(2k + 1)!!}\,\frac{P(k + 1, h^2)}{2^k}$ for
every $h \in \mathbb{R}$. -/
theorem summable_normalCDFGammaSeries_term (h : ℝ) :
    Summable (fun k : ℕ ↦
      evenOddDoubleFactorialRatio k *
        (regularizedGamma ((k : ℝ) + 1) (h ^ 2) / (2 : ℝ) ^ k)) := by
  refine (summable_lowerGammaSeries h (-1)).congr fun k ↦ ?_
  rw [owensTQuad_neg_one_right, lowerGammaSeriesCoeff_def]
  norm_num [one_div_pow]
  ring

/-- At $h = 0$, the auxiliary gamma series vanishes: `normalCDFGammaSeries 0 = 0`. -/
@[simp, grind =] theorem normalCDFGammaSeries_zero : normalCDFGammaSeries 0 = 0 := by
  rw [normalCDFGammaSeries_def]
  simp

/-- Evenness `normalCDFGammaSeries (-h) = normalCDFGammaSeries h`. -/
@[simp, grind =] theorem normalCDFGammaSeries_neg (h : ℝ) :
    normalCDFGammaSeries (-h) = normalCDFGammaSeries h := by
  rw [normalCDFGammaSeries_def, normalCDFGammaSeries_def, neg_sq]

/-- Nonnegativity `0 ≤ normalCDFGammaSeries h` for all $h \in \mathbb{R}$. -/
theorem normalCDFGammaSeries_nonneg (h : ℝ) : 0 ≤ normalCDFGammaSeries h := by
  rw [normalCDFGammaSeries_def]
  exact mul_nonneg (by positivity) (tsum_nonneg fun k ↦
    mul_nonneg (evenOddDoubleFactorialRatio_nonneg k)
      (div_nonneg (regularizedGamma_nonneg _ _) (by positivity)))

/-- At $\varrho = -\sqrt{2} / 2$, the slope parameter equals $-1$. -/
@[simp, grind =] theorem corrToSlope_neg_sqrt_two_div_two : corrToSlope (-√2 / 2) = -1 := by
  rw [show (-√2 / 2 : ℝ) = -(√2 / 2) by ring, corrToSlope_neg, corrToSlope_sqrt_two_div_two]

/-- Quadratic identity $\Phi(h)^2 - \Phi(h) + \frac{1}{4} - S(h) = 0$ relating the standard normal
cumulative distribution function to `normalCDFGammaSeries`, proved via $\varrho = -\sqrt{2} / 2$. -/
theorem cdf_gaussianReal_quadratic_normalCDFGammaSeries (h : ℝ) :
    cdf (gaussianReal 0 1) h ^ 2 - cdf (gaussianReal 0 1) h + 1 / 4 -
      normalCDFGammaSeries h = 0 := by
  have hρ : |(-√2 / 2 : ℝ)| < 1 := by
    rw [show (-√2 / 2 : ℝ) = -(√2 / 2) by ring, abs_neg, abs_of_pos (by positivity)]
    have hpos : (0 : ℝ) < √2 := by positivity
    nlinarith [Real.sq_sqrt zero_le_two]
  have hthm2 := bivariateNormalCDF_eq_lowerGamma_slope_tsum hρ h
  rw [bivariateNormalCDF_neg_sqrt_two_div_two_zero, corrToSlope_neg_sqrt_two_div_two,
    owensTQuad_neg_one_right, Real.arctan_neg, Real.arctan_one] at hthm2
  have hatan : -(Real.pi / 4) / (2 * Real.pi) = -(1 / 8 : ℝ) := by
    field_simp [Real.pi_ne_zero]; ring
  have hpref : (-1 : ℝ) / (2 * Real.pi * (1 + (-1 : ℝ) ^ 2)) =
      -(1 / 2 : ℝ) * (2 * Real.pi)⁻¹ := by
    field_simp [Real.pi_ne_zero]; ring
  have htsum : (∑' k : ℕ, lowerGammaSeriesCoeff (h ^ 2) k *
        ((-1 : ℝ) ^ 2 / (1 + (-1 : ℝ) ^ 2)) ^ k) =
      ∑' k : ℕ, evenOddDoubleFactorialRatio k *
        (regularizedGamma ((k : ℝ) + 1) (h ^ 2) / (2 : ℝ) ^ k) := by
    refine tsum_congr fun k ↦ ?_
    rw [lowerGammaSeriesCoeff_def]
    norm_num [one_div_pow]
    ring
  rw [hatan, hpref, htsum, mul_assoc] at hthm2
  rw [normalCDFGammaSeries_def]
  linarith

/-- Squared deviation identity $(\Phi(h) - 1 / 2)^2 = S(h)$ for all $h \in \mathbb{R}$. -/
theorem sq_cdf_gaussianReal_sub_half_eq_normalCDFGammaSeries (h : ℝ) :
    (cdf (gaussianReal 0 1) h - 1 / 2) ^ 2 = normalCDFGammaSeries h := by
  linarith [cdf_gaussianReal_quadratic_normalCDFGammaSeries h]

/-- Series representation $\Phi(h) = \frac{1}{2} + \mathrm{sgn}(h)\sqrt{S(h)}$ of the standard
normal cumulative distribution function for every $h \in \mathbb{R}$. -/
theorem cdf_gaussianReal_eq_half_add_sgn_mul_sqrt (h : ℝ) :
    cdf (gaussianReal 0 1) h = 1 / 2 + sgn h * √(normalCDFGammaSeries h) := by
  have hsq := sq_cdf_gaussianReal_sub_half_eq_normalCDFGammaSeries h
  have hsqrt : √(normalCDFGammaSeries h) = |cdf (gaussianReal 0 1) h - 1 / 2| := by
    rw [← hsq, Real.sqrt_sq_eq_abs]
  rw [hsqrt]
  rcases lt_trichotomy h 0 with hh | rfl | hh
  · have hlt : cdf (gaussianReal 0 1) h < 1 / 2 := by
      simpa [cdf_gaussianReal_self 0 one_ne_zero] using
        strictMono_cdf_gaussianReal 0 one_ne_zero hh
    rw [sgn_of_neg hh, abs_of_neg (by linarith)]
    ring
  · simp [cdf_gaussianReal_self 0 one_ne_zero]
  · have hgt : 1 / 2 < cdf (gaussianReal 0 1) h := by
      simpa [cdf_gaussianReal_self 0 one_ne_zero] using
        strictMono_cdf_gaussianReal 0 one_ne_zero hh
    rw [sgn_of_pos hh, abs_of_pos (by linarith)]
    ring

/-- Asymptotic limit $\lim_{h \to +\infty} S(h) = 1 / 4$. -/
theorem tendsto_normalCDFGammaSeries_atTop :
    Tendsto normalCDFGammaSeries atTop (𝓝 (1 / 4)) := by
  have heq : normalCDFGammaSeries = fun h : ℝ ↦ (cdf (gaussianReal 0 1) h - 1 / 2) ^ 2 := by
    ext h; exact (sq_cdf_gaussianReal_sub_half_eq_normalCDFGammaSeries h).symm
  rw [heq]
  have hlim := ((tendsto_cdf_atTop (gaussianReal 0 1)).sub_const (1 / 2)).pow 2
  norm_num at hlim
  exact hlim

/-- Dominated-convergence limit of the unscaled gamma series in `normalCDFGammaSeries` as
$h \to +\infty$ to $\sum_{k=0}^\infty k! / (2k + 1)!!$. -/
theorem tendsto_normalCDFGammaSeries_tsum_atTop :
    Tendsto (fun h : ℝ ↦ ∑' k : ℕ,
      evenOddDoubleFactorialRatio k *
        (regularizedGamma ((k : ℝ) + 1) (h ^ 2) / (2 : ℝ) ^ k))
      atTop (𝓝 (∑' k : ℕ, (k ! : ℝ) / ((2 * k + 1)‼ : ℝ))) := by
  have hsq_top : Tendsto (fun h : ℝ ↦ h ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun k : ℕ ↦ (k ! : ℝ) / ((2 * k + 1)‼ : ℝ))
    hasSum_factorial_div_odd_doubleFactorial.summable
    (fun k ↦ ?_) (Filter.Eventually.of_forall fun h k ↦ ?_)
  · have hP := (tendsto_regularizedGamma_atTop (by positivity : (0 : ℝ) < (k : ℝ) + 1)).comp hsq_top
    have hterm := (hP.div_const ((2 : ℝ) ^ k)).const_mul (evenOddDoubleFactorialRatio k)
    have hval : evenOddDoubleFactorialRatio k * (1 / (2 : ℝ) ^ k) =
        (k ! : ℝ) / ((2 * k + 1)‼ : ℝ) := by
      rw [evenOddDoubleFactorialRatio_eq_two_pow_mul_factorial_div]
      field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity,
        (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos (2 * k + 1)).ne' :
          ((2 * k + 1)‼ : ℝ) ≠ 0)]
    rwa [hval] at hterm
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (evenOddDoubleFactorialRatio_nonneg k)
      (div_nonneg (regularizedGamma_nonneg _ _) (by positivity))),
      evenOddDoubleFactorialRatio_eq_two_pow_mul_factorial_div]
    calc (2 : ℝ) ^ k * (k ! : ℝ) / ((2 * k + 1)‼ : ℝ) *
          (regularizedGamma ((k : ℝ) + 1) (h ^ 2) / (2 : ℝ) ^ k)
        = (k ! : ℝ) / ((2 * k + 1)‼ : ℝ) * regularizedGamma ((k : ℝ) + 1) (h ^ 2) := by
          field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity,
            (Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos (2 * k + 1)).ne' :
              ((2 * k + 1)‼ : ℝ) ≠ 0)]
      _ ≤ (k ! : ℝ) / ((2 * k + 1)‼ : ℝ) :=
          mul_le_of_le_one_right (by positivity) (regularizedGamma_le_one _ _)

/-- Evaluation $\sum_{k=0}^\infty \frac{k!}{(2k + 1)!!} = \frac{\pi}{2}$ recovered by sending
$h \to +\infty$ in `normalCDFGammaSeries` and agreeing with
`hasSum_factorial_div_odd_doubleFactorial`. -/
theorem tsum_factorial_div_odd_doubleFactorial_eq_pi_div_two :
    (∑' k : ℕ, (k ! : ℝ) / ((2 * k + 1)‼ : ℝ)) = Real.pi / 2 ∧
      Tendsto (fun h : ℝ ↦ 2 * Real.pi * normalCDFGammaSeries h) atTop (𝓝 (Real.pi / 2)) := by
  have h1 : Tendsto (fun h : ℝ ↦ 2 * Real.pi * normalCDFGammaSeries h) atTop (𝓝 (Real.pi / 2)) := by
    have hm := tendsto_normalCDFGammaSeries_atTop.const_mul (2 * Real.pi)
    rw [show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring] at hm
    exact hm
  have h2 : Tendsto (fun h : ℝ ↦ 2 * Real.pi * normalCDFGammaSeries h) atTop
      (𝓝 (∑' k : ℕ, (k ! : ℝ) / ((2 * k + 1)‼ : ℝ))) := by
    refine tendsto_normalCDFGammaSeries_tsum_atTop.congr fun h ↦ ?_
    rw [normalCDFGammaSeries_def, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
  exact ⟨tendsto_nhds_unique h2 h1, h1⟩

/-! ### 3. Upper regularized gamma series for $\Phi_\varrho^2(h, 0)$, shape monotonicity, and
non-monotonicity witness -/

/-- Slope-parameter `HasSum` expansion of $\Phi_\varrho^2(h, 0)$ in terms of the upper regularized
incomplete gamma coefficients for $|\varrho| < 1$. -/
theorem hasSum_bivariateNormalCDF_upperGamma_slope {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    HasSum (fun k : ℕ ↦
      corrToSlope ρ / (2 * Real.pi * (1 + corrToSlope ρ ^ 2)) *
        (upperGammaSeriesCoeff (owensTQuad h (corrToSlope ρ)) k *
          (corrToSlope ρ ^ 2 / (1 + corrToSlope ρ ^ 2)) ^ k))
      (bivariateNormalCDF ρ h 0 - 1 / 2 * cdf (gaussianReal 0 1) h) := by
  have hs := hasSum_owensT_upperGamma h (corrToSlope ρ)
  have hcdf := bivariateNormalCDF_zero_right_eq_owensT hρ h
  have hval : Real.owensT h (corrToSlope ρ) =
      bivariateNormalCDF ρ h 0 - 1 / 2 * cdf (gaussianReal 0 1) h := by linarith
  rwa [hval] at hs

/-- Slope-parameter `tsum` representation of $\Phi_\varrho^2(h, 0)$ via the upper regularized
incomplete gamma series for $|\varrho| < 1$. -/
theorem bivariateNormalCDF_eq_upperGamma_slope_tsum {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    bivariateNormalCDF ρ h 0 =
      1 / 2 * cdf (gaussianReal 0 1) h +
        corrToSlope ρ / (2 * Real.pi * (1 + corrToSlope ρ ^ 2)) *
          ∑' k : ℕ, upperGammaSeriesCoeff (owensTQuad h (corrToSlope ρ)) k *
            (corrToSlope ρ ^ 2 / (1 + corrToSlope ρ ^ 2)) ^ k := by
  rw [bivariateNormalCDF_zero_right_eq_owensT hρ h, owensT_eq_upperGamma_tsum]

/-- Summability of the correlation-form upper regularized gamma series
$\sum_{k=0}^\infty \tilde{c}_k(h^2 / (2(1 - \varrho^2)))\,\varrho^{2k+1}$ for $|\varrho| < 1$. -/
theorem summable_upperGammaSeries_corr {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    Summable (fun k : ℕ ↦
      upperGammaSeriesCoeff (h ^ 2 / (2 * (1 - ρ ^ 2))) k * ρ ^ (2 * k + 1)) := by
  refine ((summable_upperGammaSeries h (corrToSlope ρ)).mul_left ρ).congr fun k ↦ ?_
  rw [owensTQuad_corrToSlope hρ h, corrToSlope_sq_div_one_add_sq hρ,
    ← pow_mul, pow_succ' ρ (2 * k)]
  ring

/-- Correlation-parameter `HasSum` expansion of $\Phi_\varrho^2(h, 0)$ in terms of the upper
regularized incomplete gamma coefficients for $|\varrho| < 1$. -/
theorem hasSum_bivariateNormalCDF_upperGamma_corr {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    HasSum (fun k : ℕ ↦
      √(1 - ρ ^ 2) / (2 * Real.pi) *
        (upperGammaSeriesCoeff (h ^ 2 / (2 * (1 - ρ ^ 2))) k * ρ ^ (2 * k + 1)))
      (bivariateNormalCDF ρ h 0 - 1 / 2 * cdf (gaussianReal 0 1) h) := by
  have hs := hasSum_bivariateNormalCDF_upperGamma_slope hρ h
  refine hs.congr_fun fun k ↦ ?_
  have hpref : corrToSlope ρ / (2 * Real.pi * (1 + corrToSlope ρ ^ 2)) =
      ρ * (√(1 - ρ ^ 2) / (2 * Real.pi)) := by
    rw [mul_comm (2 * Real.pi), ← div_div, corrToSlope_div_one_add_sq hρ, mul_div_assoc]
  rw [hpref, owensTQuad_corrToSlope hρ h, corrToSlope_sq_div_one_add_sq hρ,
    ← pow_mul, pow_succ' ρ (2 * k)]
  ring

/-- Correlation-parameter `tsum` representation of $\Phi_\varrho^2(h, 0)$ via the upper regularized
incomplete gamma series for $|\varrho| < 1$. -/
theorem bivariateNormalCDF_eq_upperGamma_corr_tsum {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    bivariateNormalCDF ρ h 0 =
      1 / 2 * cdf (gaussianReal 0 1) h +
        √(1 - ρ ^ 2) / (2 * Real.pi) *
          ∑' k : ℕ, upperGammaSeriesCoeff (h ^ 2 / (2 * (1 - ρ ^ 2))) k * ρ ^ (2 * k + 1) := by
  have hs := (hasSum_bivariateNormalCDF_upperGamma_corr hρ h).tsum_eq
  rw [tsum_mul_left] at hs
  linarith

/-- Truncation decomposition of $\Phi_\varrho^2(h, 0)$ after the $n$-th term of the upper
regularized gamma series for $|\varrho| < 1$ and $n \ge -1$. -/
theorem bivariateNormalCDF_eq_upperGammaPartialSum_add_remainder
    {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    bivariateNormalCDF ρ h 0 =
      1 / 2 * cdf (gaussianReal 0 1) h +
        corrToSlope ρ * upperGammaPartialSum h (corrToSlope ρ) n /
          (2 * Real.pi * (1 + corrToSlope ρ ^ 2)) +
        sgn (corrToSlope ρ) * upperGammaRemainder h (corrToSlope ρ) n := by
  rw [bivariateNormalCDF_zero_right_eq_owensT hρ h,
    owensT_eq_upperGammaPartialSum_add_remainder h (corrToSlope ρ) hn]
  ring

/-- Exact absolute truncation error and remainder bounds for the upper regularized gamma
truncation of $\Phi_\varrho^2(h, 0)$ when $|\varrho| < 1$ and $n \ge -1$. -/
theorem bivariateNormalCDF_upperGammaRemainder_bounds
    {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    |bivariateNormalCDF ρ h 0 -
        (1 / 2 * cdf (gaussianReal 0 1) h +
          corrToSlope ρ * upperGammaPartialSum h (corrToSlope ρ) n /
            (2 * Real.pi * (1 + corrToSlope ρ ^ 2)))| =
      upperGammaRemainder h (corrToSlope ρ) n ∧
    0 ≤ upperGammaRemainder h (corrToSlope ρ) n ∧
    upperGammaRemainder h (corrToSlope ρ) n ≤ upperGammaBound (corrToSlope ρ) n := by
  obtain ⟨h0, h1⟩ := upperGammaRemainder_bounds h (corrToSlope ρ) hn
  refine ⟨?_, h0, h1⟩
  have hdec := bivariateNormalCDF_eq_upperGammaPartialSum_add_remainder hρ h hn
  have hdiff : bivariateNormalCDF ρ h 0 -
      (1 / 2 * cdf (gaussianReal 0 1) h +
        corrToSlope ρ * upperGammaPartialSum h (corrToSlope ρ) n /
          (2 * Real.pi * (1 + corrToSlope ρ ^ 2))) =
      sgn (corrToSlope ρ) * upperGammaRemainder h (corrToSlope ρ) n := by linarith
  rw [hdiff, abs_mul, abs_sgn, one_mul, abs_of_nonneg h0]

/-- Limit $\lim_{k \to \infty} s_{k+1} = 0$ for Alzer's integer-shape rate sequence
$s_{k+1} = ((k + 1)!)^{-1/(k+1)}$. -/
theorem tendsto_alzerSeq_atTop : Tendsto alzerSeq atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M : ℝ := ε⁻¹ + 1
  have hM_pos : 0 < M := by positivity
  have hlim := ((Real.summable_pow_div_factorial M).tendsto_atTop_zero).comp
    (tendsto_add_atTop_nat 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds one_pos))
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk_div : M ^ (k + 1) / ((k + 1)! : ℝ) < 1 := hN k hk
  have hfac_pos : (0 : ℝ) < ((k + 1)! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hlt_fac : M ^ (k + 1) < ((k + 1)! : ℝ) := (div_lt_one hfac_pos).mp hk_div
  have hexp_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hrpow := Real.rpow_lt_rpow (pow_nonneg hM_pos.le _) hlt_fac hexp_pos
  have hM_rpow : (M ^ (k + 1)) ^ (1 / ((k : ℝ) + 1)) = M := by
    rw [← Real.rpow_natCast M (k + 1), ← Real.rpow_mul hM_pos.le, Nat.cast_succ,
      mul_one_div_cancel (by positivity : (k : ℝ) + 1 ≠ 0), Real.rpow_one]
  rw [hM_rpow] at hrpow
  have hprod : (((k + 1)! : ℝ)) ^ (1 / ((k : ℝ) + 1)) * alzerSeq k = 1 := by
    rw [alzerSeq_def, ← Real.rpow_add hfac_pos,
      show 1 / ((k : ℝ) + 1) + -1 / ((k : ℝ) + 1) = 0 by ring, Real.rpow_zero]
  have halz_pos : 0 < alzerSeq k := alzerSeq_pos k
  have halz_lt_inv : alzerSeq k < M⁻¹ := by
    rw [inv_eq_one_div, lt_div_iff₀ hM_pos]
    have hmul := mul_lt_mul_of_pos_right hrpow halz_pos
    linarith
  have hinv_lt : M⁻¹ < ε := by
    rw [inv_lt_comm₀ hM_pos hε]
    dsimp [M]; linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos halz_pos]
  exact halz_lt_inv.trans hinv_lt

/-- Strict monotonicity of $a \mapsto Q(a, q)$ on $(0, \infty)$ for every $q > 0$. -/
theorem strictMonoOn_regularizedUpperGamma_left {q : ℝ} (hq : 0 < q) :
    StrictMonoOn (fun a : ℝ ↦ Real.regularizedUpperGamma a q) (Ioi 0) := by
  intro a (ha : 0 < a) b (hb : 0 < b) hab
  have hL : lowerIncompleteGamma b q ≤ q ^ (b - a) * lowerIncompleteGamma a q := by
    rw [lowerIncompleteGamma_eq_integral hq.le, lowerIncompleteGamma_eq_integral hq.le,
      ← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hq.le,
      intervalIntegral.integral_of_le hq.le]
    refine setIntegral_mono_on
      (intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < b - 1) 0 q).1
      ((intervalIntegrable_rpow_mul_exp_neg (by linarith : -1 < a - 1) 0 q).const_mul _).1
      measurableSet_Ioc fun s hs ↦ ?_
    have hsplit : s ^ (b - 1) = s ^ (b - a) * s ^ (a - 1) := by
      rw [← Real.rpow_add hs.1]; congr 1; ring
    rw [hsplit, mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hs.1.le hs.2 (sub_nonneg.mpr hab.le))
      (mul_nonneg (Real.rpow_nonneg hs.1.le _) (Real.exp_nonneg _))
  have hU : q ^ (b - a) * Real.upperIncompleteGamma a q < Real.upperIncompleteGamma b q := by
    rw [Real.upperIncompleteGamma_eq_integral hq.le, Real.upperIncompleteGamma_eq_integral hq.le,
      ← integral_const_mul]
    have hint_b := Real.integrableOn_rpow_mul_exp_neg_Ioi (s := b) hq
    have hint_a := (Real.integrableOn_rpow_mul_exp_neg_Ioi (s := a) hq).const_mul (q ^ (b - a))
    suffices 0 < ∫ t in Ioi q,
        (t ^ (b - 1) * Real.exp (-t) - q ^ (b - a) * (t ^ (a - 1) * Real.exp (-t))) by
      rwa [integral_sub hint_b hint_a, sub_pos] at this
    have hpos_pt : ∀ t ∈ Ioi q,
        0 < t ^ (b - 1) * Real.exp (-t) - q ^ (b - a) * (t ^ (a - 1) * Real.exp (-t)) := by
      intro t (ht : q < t)
      have ht0 : 0 < t := hq.trans ht
      have hsplit : t ^ (b - 1) = t ^ (b - a) * t ^ (a - 1) := by
        rw [← Real.rpow_add ht0]; congr 1; ring
      rw [hsplit, ← mul_assoc, ← sub_mul, ← sub_mul]
      exact mul_pos (mul_pos (sub_pos.mpr (Real.rpow_lt_rpow hq.le ht (sub_pos.mpr hab)))
        (Real.rpow_pos_of_pos ht0 (a - 1))) (Real.exp_pos _)
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hpos_pt t ht).le)
      (hint_b.sub hint_a)]
    have hsub : Ioo q (q + 1) ⊆
        Function.support
          (fun t : ℝ ↦ t ^ (b - 1) * Real.exp (-t) - q ^ (b - a) * (t ^ (a - 1) * Real.exp (-t))) ∩
          Ioi q := fun t ht ↦ ⟨(hpos_pt t ht.1).ne', ht.1⟩
    exact lt_of_lt_of_le (by simp [Real.volume_Ioo]) (measure_mono hsub)
  have hlow_a_pos : 0 < lowerIncompleteGamma a q := by
    have hP := regularizedGamma_pos ha hq
    rw [regularizedGamma_eq_div] at hP
    exact (div_pos_iff_of_pos_right (Real.Gamma_pos_of_pos ha)).mp hP
  have hupp_a_pos : 0 < Real.upperIncompleteGamma a q := Real.upperIncompleteGamma_pos ha q
  have hcross : lowerIncompleteGamma b q * Real.upperIncompleteGamma a q <
      Real.upperIncompleteGamma b q * lowerIncompleteGamma a q := by
    have h1 := mul_le_mul_of_nonneg_right hL hupp_a_pos.le
    have h2 := mul_lt_mul_of_pos_right hU hlow_a_pos
    linarith
  have hgam : Real.Gamma b * Real.upperIncompleteGamma a q <
      Real.upperIncompleteGamma b q * Real.Gamma a := by
    have hsum_a := Real.lowerIncompleteGamma_add_upperIncompleteGamma ha q
    have hsum_b := Real.lowerIncompleteGamma_add_upperIncompleteGamma hb q
    rw [← hsum_a, ← hsum_b, add_mul, mul_add]
    linarith
  dsimp only
  rw [Real.regularizedUpperGamma_of_pos_left ha, Real.regularizedUpperGamma_of_pos_left hb,
    div_lt_div_iff₀ (Real.Gamma_pos_of_pos ha) (Real.Gamma_pos_of_pos hb)]
  linarith

/-- Monotonicity of $a \mapsto Q(a, q)$ on $(0, \infty)$ for all $q \in \mathbb{R}$. -/
theorem monotoneOn_regularizedUpperGamma_left (q : ℝ) :
    MonotoneOn (fun a : ℝ ↦ Real.regularizedUpperGamma a q) (Ioi 0) := by
  rcases le_or_gt q 0 with hq | hq
  · intro a (ha : 0 < a) b (hb : 0 < b) _
    dsimp only
    rw [Real.regularizedUpperGamma_of_nonpos_right ha hq,
      Real.regularizedUpperGamma_of_nonpos_right hb hq]
  · exact (strictMonoOn_regularizedUpperGamma_left hq).monotoneOn

/-- Integer-shape monotonicity $Q(k + 1, q) \le Q(k + 2, q)$ for all $q \in \mathbb{R}$, with
strict inequality when $q > 0$. -/
theorem regularizedUpperGamma_nat_add_one_le (k : ℕ) (q : ℝ) :
    Real.regularizedUpperGamma ((k : ℝ) + 1) q ≤
      Real.regularizedUpperGamma ((k : ℝ) + 2) q :=
  monotoneOn_regularizedUpperGamma_left q (by positivity : (0 : ℝ) < (k : ℝ) + 1)
    (by positivity : (0 : ℝ) < (k : ℝ) + 2) (by linarith)

/-- Strict integer-shape monotonicity $Q(k + 1, q) < Q(k + 2, q)$ for $q > 0$. -/
theorem regularizedUpperGamma_nat_add_one_lt (k : ℕ) {q : ℝ} (hq : 0 < q) :
    Real.regularizedUpperGamma ((k : ℝ) + 1) q <
      Real.regularizedUpperGamma ((k : ℝ) + 2) q :=
  strictMonoOn_regularizedUpperGamma_left hq (by positivity : (0 : ℝ) < (k : ℝ) + 1)
    (by positivity : (0 : ℝ) < (k : ℝ) + 2) (by linarith)

/-- Strict positivity $\tilde{c}_k(q) > 0$ for every $q \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem upperGammaSeriesCoeff_pos (q : ℝ) (k : ℕ) : 0 < upperGammaSeriesCoeff q k := by
  rw [upperGammaSeriesCoeff_def]
  exact mul_pos (evenOddDoubleFactorialRatio_pos k)
    (Real.regularizedUpperGamma_pos (by positivity) q)

/-- Consecutive-term ratio identity
$\tilde{c}_{k+1}(q) / \tilde{c}_k(q) = \frac{2k + 2}{2k + 3}\,\frac{Q(k + 2, q)}{Q(k + 1, q)}$ for
all $q \in \mathbb{R}$ and $k \in \mathbb{N}$. -/
theorem upperGammaSeriesCoeff_succ_div_eq (q : ℝ) (k : ℕ) :
    upperGammaSeriesCoeff q (k + 1) / upperGammaSeriesCoeff q k =
      (2 * (k : ℝ) + 2) / (2 * (k : ℝ) + 3) *
        (Real.regularizedUpperGamma ((k : ℝ) + 2) q /
          Real.regularizedUpperGamma ((k : ℝ) + 1) q) := by
  have hev_ne : evenOddDoubleFactorialRatio k ≠ 0 := (evenOddDoubleFactorialRatio_pos k).ne'
  have hQ_ne : Real.regularizedUpperGamma ((k : ℝ) + 1) q ≠ 0 :=
    (Real.regularizedUpperGamma_pos (by positivity) q).ne'
  rw [upperGammaSeriesCoeff_def, upperGammaSeriesCoeff_def, evenOddDoubleFactorialRatio_succ,
    Nat.cast_succ, show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
  field_simp [hev_ne, hQ_ne]

/-- At $(h, r) = (3, 1)$, the quadratic parameter equals $9$, the coefficient ratio
$\tilde{c}_2(9) / \tilde{c}_1(9)$ equals $101 / 25 = 4.04 > 1$, and the $k = 2$ series term
exceeds the $k = 1$ series term. -/
theorem upperGammaSeriesCoeff_nine_two_div_one :
    owensTQuad 3 1 = 9 ∧
    upperGammaSeriesCoeff 9 2 / upperGammaSeriesCoeff 9 1 = 101 / 25 ∧
    upperGammaSeriesCoeff 9 1 * ((1 : ℝ) ^ 2 / (1 + 1 ^ 2)) ^ 1 <
      upperGammaSeriesCoeff 9 2 * ((1 : ℝ) ^ 2 / (1 + 1 ^ 2)) ^ 2 := by
  have hq : owensTQuad 3 1 = 9 := by rw [owensTQuad_def]; norm_num
  have hQ2 : Real.regularizedUpperGamma 2 9 = 10 * Real.exp (-9) := by
    have h := Real.regularizedUpperGamma_natCast (n := 2) (by decide) (by norm_num : (0 : ℝ) ≤ 9)
    norm_num [Finset.sum_range_succ] at h
    linarith
  have hQ3 : Real.regularizedUpperGamma 3 9 = (101 / 2) * Real.exp (-9) := by
    have h := Real.regularizedUpperGamma_natCast (n := 3) (by decide) (by norm_num : (0 : ℝ) ≤ 9)
    norm_num [Finset.sum_range_succ] at h
    linarith
  have hrat : upperGammaSeriesCoeff 9 2 / upperGammaSeriesCoeff 9 1 = 101 / 25 := by
    have h := upperGammaSeriesCoeff_succ_div_eq 9 1
    norm_num at h
    rw [h, hQ2, hQ3]
    have hexp : Real.exp (-9) ≠ 0 := (Real.exp_pos (-9)).ne'
    field_simp [hexp]
    ring
  refine ⟨hq, hrat, ?_⟩
  have hc1_pos : 0 < upperGammaSeriesCoeff 9 1 := upperGammaSeriesCoeff_pos 9 1
  have hc2 : upperGammaSeriesCoeff 9 2 = (101 / 25) * upperGammaSeriesCoeff 9 1 :=
    (div_eq_iff hc1_pos.ne').mp hrat
  rw [hc2]
  nlinarith

/-- At $(h, r) = (3, 1)$, the upper regularized gamma series sequence
$k \mapsto \tilde{c}_k(q(3, 1))\,(r^2 / (1 + r^2))^k$ is not antitone. -/
theorem not_antitone_upperGammaSeries_term_three_one :
    ¬ Antitone (fun k : ℕ ↦
      upperGammaSeriesCoeff (owensTQuad 3 1) k * ((1 : ℝ) ^ 2 / (1 + 1 ^ 2)) ^ k) := by
  obtain ⟨hq, _, hlt⟩ := upperGammaSeriesCoeff_nine_two_div_one
  intro hanti
  have hle := hanti (by decide : 1 ≤ 2)
  dsimp only at hle
  rw [hq] at hle
  linarith

/-- Global majorization of both scaled gamma series $\frac{|r| S}{2\pi (1 + r^2)}$ by Euler's
arctangent series $\frac{\arctan |r|}{2\pi}$ for all $h, r \in \mathbb{R}$. -/
theorem owensT_series_tsum_le_arctan_abs_div_two_pi (h r : ℝ) :
    |r| / (2 * Real.pi * (1 + r ^ 2)) *
        (∑' k : ℕ, lowerGammaSeriesCoeff (owensTQuad h r) k * (r ^ 2 / (1 + r ^ 2)) ^ k) ≤
      Real.arctan |r| / (2 * Real.pi) ∧
    |r| / (2 * Real.pi * (1 + r ^ 2)) *
        (∑' k : ℕ, upperGammaSeriesCoeff (owensTQuad h r) k * (r ^ 2 / (1 + r ^ 2)) ^ k) ≤
      Real.arctan |r| / (2 * Real.pi) := by
  have heuler := arctan_eq_euler_tsum |r|
  rw [sq_abs] at heuler
  have hdom := summable_eulerArctanParamTerm r (by norm_num : |(1 : ℝ)| ≤ 1) 0
  simp only [zero_add, one_mul] at hdom
  have hpref : 0 ≤ |r| / (2 * Real.pi * (1 + r ^ 2)) := by positivity
  have hrw : Real.arctan |r| / (2 * Real.pi) =
      |r| / (2 * Real.pi * (1 + r ^ 2)) *
        ∑' k : ℕ, evenOddDoubleFactorialRatio k * (r ^ 2 / (1 + r ^ 2)) ^ k := by
    have hd : 1 + r ^ 2 ≠ 0 := by positivity
    rw [heuler]
    field_simp [hd, Real.pi_ne_zero]
  rw [hrw]
  exact ⟨mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_right (lowerGammaSeriesCoeff_le_ratio _ k)
        (pow_nonneg (by positivity) k))
      (summable_lowerGammaSeries h r) hdom) hpref,
    mul_le_mul_of_nonneg_left (Summable.tsum_le_tsum
      (fun k ↦ mul_le_mul_of_nonneg_right (upperGammaSeriesCoeff_le_ratio _ k)
        (pow_nonneg (by positivity) k))
      (summable_upperGammaSeries h r) hdom) hpref⟩

/-! ### 4. General bivariate normal CDF series representations and axis correction -/

/-- Shared bivariate quadratic form $q(\varrho, x, y) = \frac{x^2 - 2\varrho x y + y^2}{2(1 -
\varrho^2)}$ governing two-argument regularized gamma series expansions of
$\Phi_\varrho^2(x, y)$. -/
def bivariateQuad (ρ x y : ℝ) : ℝ :=
  (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))

/-- Definitional unfolding of `bivariateQuad`. -/
theorem bivariateQuad_def (ρ x y : ℝ) :
    bivariateQuad ρ x y = (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)) := by rfl

/-- Symmetry `bivariateQuad ρ x y = bivariateQuad ρ y x`. -/
theorem bivariateQuad_comm (ρ x y : ℝ) : bivariateQuad ρ x y = bivariateQuad ρ y x := by
  rw [bivariateQuad_def, bivariateQuad_def]; ring

/-- Evaluation `bivariateQuad ρ 0 0 = 0`. -/
@[simp, grind =] theorem bivariateQuad_zero_zero (ρ : ℝ) : bivariateQuad ρ 0 0 = 0 := by
  simp [bivariateQuad]

/-- Strict positivity of `bivariateQuad ρ x y` for $|\varrho| < 1$ and $x^2 + y^2 > 0$. -/
theorem bivariateQuad_pos {ρ x y : ℝ} (hρ : |ρ| < 1) (hxy : 0 < x ^ 2 + y ^ 2) :
    0 < bivariateQuad ρ x y := by
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h
    push Not at h
    rcases h with ⟨rfl, rfl⟩
    norm_num at hxy
  have hnum := quad_pos_of_abs_lt_one hρ hne
  have hden : 0 < 2 * (1 - ρ ^ 2) := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  rw [bivariateQuad_def]
  exact div_pos hnum hden

private lemma one_sub_auxCorrX_sq_eq {ρ x y : ℝ} (hρ : |ρ| < 1) (hxy : 0 < x ^ 2 + y ^ 2) :
    1 - auxCorrX ρ x y ^ 2 =
      (1 - ρ ^ 2) * x ^ 2 / (x ^ 2 - 2 * ρ * x * y + y ^ 2) := by
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; norm_num at hxy
  have hD := quad_pos_of_abs_lt_one hρ hne
  rw [auxCorrX_of_abs_lt_one hρ, div_pow, mul_pow, sgn_sq, mul_one, Real.sq_sqrt hD.le,
    one_sub_div hD.ne']
  congr 1; ring

/-- First quadratic invariance identity $x^2 / (2(1 - \varrho_x^2)) = q(\varrho, x, y)$ for
$|\varrho| < 1$ and $x \ne 0$. -/
theorem div_two_mul_one_sub_auxCorrX_sq_eq_bivariateQuad {ρ x y : ℝ}
    (hρ : |ρ| < 1) (hx : x ≠ 0) :
    x ^ 2 / (2 * (1 - auxCorrX ρ x y ^ 2)) = bivariateQuad ρ x y := by
  have hxy : 0 < x ^ 2 + y ^ 2 := by positivity
  have hne : x ≠ 0 ∨ y ≠ 0 := Or.inl hx
  have hD : x ^ 2 - 2 * ρ * x * y + y ^ 2 ≠ 0 := (quad_pos_of_abs_lt_one hρ hne).ne'
  have h1 : 1 - ρ ^ 2 ≠ 0 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  rw [one_sub_auxCorrX_sq_eq hρ hxy, bivariateQuad_def]
  field_simp [hD, h1, hx2]

/-- Second quadratic invariance identity $y^2 / (2(1 - \varrho_y^2)) = q(\varrho, x, y)$ for
$|\varrho| < 1$ and $y \ne 0$. -/
theorem div_two_mul_one_sub_auxCorrY_sq_eq_bivariateQuad {ρ x y : ℝ}
    (hρ : |ρ| < 1) (hy : y ≠ 0) :
    y ^ 2 / (2 * (1 - auxCorrY ρ x y ^ 2)) = bivariateQuad ρ x y := by
  rw [auxCorrY_eq_auxCorrX_swap, bivariateQuad_comm]
  exact div_two_mul_one_sub_auxCorrX_sq_eq_bivariateQuad hρ hy

/-- Auxiliary radical identity $\sqrt{1 - \varrho_x^2} = |x| / \sqrt{2\,q(\varrho, x, y)}$ valid for
all $|\varrho| < 1$ and $x^2 + y^2 > 0$ (including $x = 0$). -/
theorem sqrt_one_sub_auxCorrX_sq_eq_abs_div {ρ x y : ℝ}
    (hρ : |ρ| < 1) (hxy : 0 < x ^ 2 + y ^ 2) :
    √(1 - auxCorrX ρ x y ^ 2) = |x| / √(2 * bivariateQuad ρ x y) := by
  have hne : x ≠ 0 ∨ y ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; norm_num at hxy
  have hD := quad_pos_of_abs_lt_one hρ hne
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have h2q : 2 * bivariateQuad ρ x y = (x ^ 2 - 2 * ρ * x * y + y ^ 2) / (1 - ρ ^ 2) := by
    rw [bivariateQuad_def]; field_simp [h1.ne']
  rw [one_sub_auxCorrX_sq_eq hρ hxy, h2q, Real.sqrt_div (by positivity),
    Real.sqrt_div hD.le, Real.sqrt_mul h1.le, Real.sqrt_sq_eq_abs]
  have hsD : √(x ^ 2 - 2 * ρ * x * y + y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hs1 : √(1 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  field_simp [hsD, hs1]

/-- Auxiliary radical identity $\sqrt{1 - \varrho_y^2} = |y| / \sqrt{2\,q(\varrho, x, y)}$ valid for
all $|\varrho| < 1$ and $x^2 + y^2 > 0$ (including $y = 0$). -/
theorem sqrt_one_sub_auxCorrY_sq_eq_abs_div {ρ x y : ℝ}
    (hρ : |ρ| < 1) (hxy : 0 < x ^ 2 + y ^ 2) :
    √(1 - auxCorrY ρ x y ^ 2) = |y| / √(2 * bivariateQuad ρ x y) := by
  rw [auxCorrY_eq_auxCorrX_swap, bivariateQuad_comm]
  exact sqrt_one_sub_auxCorrX_sq_eq_abs_div hρ (by linarith)

/-- Combined lower regularized gamma series
$S(\varrho, x, y) = \frac{1}{2\pi \sqrt{2 q}} \sum_{k=0}^\infty c_k(q)\,(|x|\varrho_x^{2k+1} +
|y|\varrho_y^{2k+1})$ for the general bivariate normal CDF. -/
def corollary2LowerSum (ρ x y : ℝ) : ℝ :=
  1 / (2 * Real.pi * √(2 * bivariateQuad ρ x y)) *
    ∑' k : ℕ, lowerGammaSeriesCoeff (bivariateQuad ρ x y) k *
      (|x| * auxCorrX ρ x y ^ (2 * k + 1) + |y| * auxCorrY ρ x y ^ (2 * k + 1))

/-- Definitional unfolding of `corollary2LowerSum`. -/
theorem corollary2LowerSum_def (ρ x y : ℝ) :
    corollary2LowerSum ρ x y =
      1 / (2 * Real.pi * √(2 * bivariateQuad ρ x y)) *
        ∑' k : ℕ, lowerGammaSeriesCoeff (bivariateQuad ρ x y) k *
          (|x| * auxCorrX ρ x y ^ (2 * k + 1) + |y| * auxCorrY ρ x y ^ (2 * k + 1)) := by rfl

/-- Combined upper regularized gamma series
$\tilde{S}(\varrho, x, y) = \frac{1}{2\pi \sqrt{2 q}} \sum_{k=0}^\infty \tilde{c}_k(q)\,
(|x|\varrho_x^{2k+1} + |y|\varrho_y^{2k+1})$ for the general bivariate normal CDF. -/
def corollary2UpperSum (ρ x y : ℝ) : ℝ :=
  1 / (2 * Real.pi * √(2 * bivariateQuad ρ x y)) *
    ∑' k : ℕ, upperGammaSeriesCoeff (bivariateQuad ρ x y) k *
      (|x| * auxCorrX ρ x y ^ (2 * k + 1) + |y| * auxCorrY ρ x y ^ (2 * k + 1))

/-- Definitional unfolding of `corollary2UpperSum`. -/
theorem corollary2UpperSum_def (ρ x y : ℝ) :
    corollary2UpperSum ρ x y =
      1 / (2 * Real.pi * √(2 * bivariateQuad ρ x y)) *
        ∑' k : ℕ, upperGammaSeriesCoeff (bivariateQuad ρ x y) k *
          (|x| * auxCorrX ρ x y ^ (2 * k + 1) + |y| * auxCorrY ρ x y ^ (2 * k + 1)) := by rfl

private lemma summable_abs_mul_lowerGamma_auxCorrX {ρ x y : ℝ} (hρ : |ρ| < 1) :
    Summable (fun k : ℕ ↦
      lowerGammaSeriesCoeff (bivariateQuad ρ x y) k * (|x| * auxCorrX ρ x y ^ (2 * k + 1))) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [summable_zero]
  · have hq := div_two_mul_one_sub_auxCorrX_sq_eq_bivariateQuad hρ (y := y) hx
    have hs := (summable_lowerGammaSeries_corr (abs_auxCorrX_lt_one hρ hx y) x).mul_left |x|
    rw [hq] at hs
    exact hs.congr fun k ↦ by ring

private lemma summable_abs_mul_upperGamma_auxCorrX {ρ x y : ℝ} (hρ : |ρ| < 1) :
    Summable (fun k : ℕ ↦
      upperGammaSeriesCoeff (bivariateQuad ρ x y) k * (|x| * auxCorrX ρ x y ^ (2 * k + 1))) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [summable_zero]
  · have hq := div_two_mul_one_sub_auxCorrX_sq_eq_bivariateQuad hρ (y := y) hx
    have hs := (summable_upperGammaSeries_corr (abs_auxCorrX_lt_one hρ hx y) x).mul_left |x|
    rw [hq] at hs
    exact hs.congr fun k ↦ by ring

/-- Summability of the summand in `corollary2LowerSum` for all $|\varrho| < 1$. -/
theorem summable_corollary2LowerSum_term {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    Summable (fun k : ℕ ↦ lowerGammaSeriesCoeff (bivariateQuad ρ x y) k *
      (|x| * auxCorrX ρ x y ^ (2 * k + 1) + |y| * auxCorrY ρ x y ^ (2 * k + 1))) := by
  have hx := summable_abs_mul_lowerGamma_auxCorrX hρ (x := x) (y := y)
  have hy := summable_abs_mul_lowerGamma_auxCorrX hρ (x := y) (y := x)
  rw [← auxCorrY_eq_auxCorrX_swap, bivariateQuad_comm ρ y x] at hy
  exact (hx.add hy).congr fun k ↦ by ring

/-- Summability of the summand in `corollary2UpperSum` for all $|\varrho| < 1$. -/
theorem summable_corollary2UpperSum_term {ρ : ℝ} (hρ : |ρ| < 1) (x y : ℝ) :
    Summable (fun k : ℕ ↦ upperGammaSeriesCoeff (bivariateQuad ρ x y) k *
      (|x| * auxCorrX ρ x y ^ (2 * k + 1) + |y| * auxCorrY ρ x y ^ (2 * k + 1))) := by
  have hx := summable_abs_mul_upperGamma_auxCorrX hρ (x := x) (y := y)
  have hy := summable_abs_mul_upperGamma_auxCorrX hρ (x := y) (y := x)
  rw [← auxCorrY_eq_auxCorrX_swap, bivariateQuad_comm ρ y x] at hy
  exact (hx.add hy).congr fun k ↦ by ring

private lemma bivariateNormalCDF_auxCorrX_lower_piece {ρ x y : ℝ}
    (hρ : |ρ| < 1) (hxy : 0 < x ^ 2 + y ^ 2) :
    bivariateNormalCDF (auxCorrX ρ x y) x 0 =
      1 / 2 * cdf (gaussianReal 0 1) x + Real.arcsin (auxCorrX ρ x y) / (2 * Real.pi) -
        1 / (2 * Real.pi * √(2 * bivariateQuad ρ x y)) *
          ∑' k : ℕ, lowerGammaSeriesCoeff (bivariateQuad ρ x y) k *
            (|x| * auxCorrX ρ x y ^ (2 * k + 1)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [bivariateNormalCDF_zero_zero (abs_auxCorrX_le_one hρ.le 0 y),
      cdf_gaussianReal_self 0 one_ne_zero]
    norm_num
  · rw [bivariateNormalCDF_eq_lowerGamma_corr_tsum (abs_auxCorrX_lt_one hρ hx y) x,
      div_two_mul_one_sub_auxCorrX_sq_eq_bivariateQuad hρ hx,
      sqrt_one_sub_auxCorrX_sq_eq_abs_div hρ hxy]
    congr 1
    have hpull : (∑' k : ℕ, lowerGammaSeriesCoeff (bivariateQuad ρ x y) k *
          (|x| * auxCorrX ρ x y ^ (2 * k + 1))) =
        |x| * ∑' k : ℕ, lowerGammaSeriesCoeff (bivariateQuad ρ x y) k *
          auxCorrX ρ x y ^ (2 * k + 1) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k ↦ by ring
    rw [hpull]
    ring

private lemma bivariateNormalCDF_auxCorrX_upper_piece {ρ x y : ℝ}
    (hρ : |ρ| < 1) (hxy : 0 < x ^ 2 + y ^ 2) :
    bivariateNormalCDF (auxCorrX ρ x y) x 0 =
      1 / 2 * cdf (gaussianReal 0 1) x +
        1 / (2 * Real.pi * √(2 * bivariateQuad ρ x y)) *
          (∑' k : ℕ, upperGammaSeriesCoeff (bivariateQuad ρ x y) k *
            (|x| * auxCorrX ρ x y ^ (2 * k + 1))) +
        if x = 0 then -sgn y / 4 else 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hy : y ≠ 0 := by
      intro hy0; subst hy0; norm_num at hxy
    have hsq : (0 : ℝ) ^ 2 - 2 * ρ * 0 * y + y ^ 2 = y ^ 2 := by ring
    have hcx : auxCorrX ρ 0 y = -sgn y := by
      rw [auxCorrX_of_abs_lt_one hρ, hsq, Real.sqrt_sq_eq_abs]
      simp only [mul_zero, zero_sub, sgn_zero, mul_one]
      rw [div_eq_iff (abs_ne_zero.mpr hy), neg_mul, sgn_mul_abs]
    rw [bivariateNormalCDF_zero_zero (abs_auxCorrX_le_one hρ.le 0 y), hcx,
      cdf_gaussianReal_self 0 one_ne_zero]
    simp only [abs_zero, zero_mul, mul_zero, tsum_zero, add_zero, ↓reduceIte]
    rcases lt_or_gt_of_ne hy with hlt | hgt
    · rw [sgn_of_neg hlt, neg_neg, Real.arcsin_one]; field_simp [Real.pi_ne_zero]; ring
    · rw [sgn_of_pos hgt, Real.arcsin_neg_one]; field_simp [Real.pi_ne_zero]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, add_zero,
      bivariateNormalCDF_eq_upperGamma_corr_tsum (abs_auxCorrX_lt_one hρ hx y) x,
      div_two_mul_one_sub_auxCorrX_sq_eq_bivariateQuad hρ hx,
      sqrt_one_sub_auxCorrX_sq_eq_abs_div hρ hxy]
    congr 1
    have hpull : (∑' k : ℕ, upperGammaSeriesCoeff (bivariateQuad ρ x y) k *
          (|x| * auxCorrX ρ x y ^ (2 * k + 1))) =
        |x| * ∑' k : ℕ, upperGammaSeriesCoeff (bivariateQuad ρ x y) k *
          auxCorrX ρ x y ^ (2 * k + 1) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun k ↦ by ring
    rw [hpull]
    ring

/-- General lower regularized gamma series representation of $\Phi_\varrho^2(x, y)$ valid for all
$|\varrho| < 1$ and all $(x, y) \in \mathbb{R}^2$ with $x^2 + y^2 > 0$ (including points on the
coordinate axes). -/
theorem bivariateNormalCDF_eq_corollary2LowerSum {ρ x y : ℝ}
    (hρ : |ρ| < 1) (hxy : 0 < x ^ 2 + y ^ 2) :
    bivariateNormalCDF ρ x y =
      1 / 2 * (cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y) +
        (Real.arcsin (auxCorrX ρ x y) + Real.arcsin (auxCorrY ρ x y)) / (2 * Real.pi) -
        corollary2LowerSum ρ x y - quadrantBeta x y := by
  have h00 : ¬ (x = 0 ∧ y = 0) := by
    rintro ⟨rfl, rfl⟩; norm_num at hxy
  rw [bivariateNormalCDF_eq_auxCorr (abs_le.mp hρ.le) x y,
    ite_eq_right_iff.mpr fun h ↦ absurd h h00]
  have hx := bivariateNormalCDF_auxCorrX_lower_piece hρ hxy
  have hy := bivariateNormalCDF_auxCorrX_lower_piece hρ (x := y) (y := x) (by linarith)
  rw [← auxCorrY_eq_auxCorrX_swap, bivariateQuad_comm ρ y x] at hy
  have hsx := summable_abs_mul_lowerGamma_auxCorrX hρ (x := x) (y := y)
  have hsy := summable_abs_mul_lowerGamma_auxCorrX hρ (x := y) (y := x)
  rw [← auxCorrY_eq_auxCorrX_swap, bivariateQuad_comm ρ y x] at hsy
  have hsplit : (∑' k : ℕ, lowerGammaSeriesCoeff (bivariateQuad ρ x y) k *
        (|x| * auxCorrX ρ x y ^ (2 * k + 1) + |y| * auxCorrY ρ x y ^ (2 * k + 1))) =
      (∑' k : ℕ, lowerGammaSeriesCoeff (bivariateQuad ρ x y) k *
        (|x| * auxCorrX ρ x y ^ (2 * k + 1))) +
      (∑' k : ℕ, lowerGammaSeriesCoeff (bivariateQuad ρ x y) k *
        (|y| * auxCorrY ρ x y ^ (2 * k + 1))) := by
    rw [← hsx.tsum_add hsy]
    exact tsum_congr fun k ↦ by ring
  rw [hx, hy, corollary2LowerSum_def, hsplit]
  ring

/-- Unified upper regularized gamma series representation of $\Phi_\varrho^2(x, y)$ valid for all
$|\varrho| < 1$ and all $(x, y) \in \mathbb{R}^2$ with $x^2 + y^2 > 0$, incorporating the explicit
axis terms when $x = 0$ or $y = 0$. -/
theorem bivariateNormalCDF_eq_corollary2UpperSum_axis {ρ x y : ℝ}
    (hρ : |ρ| < 1) (hxy : 0 < x ^ 2 + y ^ 2) :
    bivariateNormalCDF ρ x y =
      1 / 2 * (cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y) +
        corollary2UpperSum ρ x y - quadrantBeta x y +
        (if x = 0 then -sgn y / 4 else 0) + (if y = 0 then -sgn x / 4 else 0) := by
  have h00 : ¬ (x = 0 ∧ y = 0) := by
    rintro ⟨rfl, rfl⟩; norm_num at hxy
  rw [bivariateNormalCDF_eq_auxCorr (abs_le.mp hρ.le) x y,
    ite_eq_right_iff.mpr fun h ↦ absurd h h00]
  have hx := bivariateNormalCDF_auxCorrX_upper_piece hρ hxy
  have hy := bivariateNormalCDF_auxCorrX_upper_piece hρ (x := y) (y := x) (by linarith)
  rw [← auxCorrY_eq_auxCorrX_swap, bivariateQuad_comm ρ y x] at hy
  have hsx := summable_abs_mul_upperGamma_auxCorrX hρ (x := x) (y := y)
  have hsy := summable_abs_mul_upperGamma_auxCorrX hρ (x := y) (y := x)
  rw [← auxCorrY_eq_auxCorrX_swap, bivariateQuad_comm ρ y x] at hsy
  have hsplit : (∑' k : ℕ, upperGammaSeriesCoeff (bivariateQuad ρ x y) k *
        (|x| * auxCorrX ρ x y ^ (2 * k + 1) + |y| * auxCorrY ρ x y ^ (2 * k + 1))) =
      (∑' k : ℕ, upperGammaSeriesCoeff (bivariateQuad ρ x y) k *
        (|x| * auxCorrX ρ x y ^ (2 * k + 1))) +
      (∑' k : ℕ, upperGammaSeriesCoeff (bivariateQuad ρ x y) k *
        (|y| * auxCorrY ρ x y ^ (2 * k + 1))) := by
    rw [← hsx.tsum_add hsy]
    exact tsum_congr fun k ↦ by ring
  rw [hx, hy, corollary2UpperSum_def, hsplit]
  ring

/-- Upper regularized gamma series representation of $\Phi_\varrho^2(x, y)$ for $|\varrho| < 1$,
$x \ne 0$, and $y \ne 0$. -/
theorem bivariateNormalCDF_eq_corollary2UpperSum {ρ x y : ℝ}
    (hρ : |ρ| < 1) (hx : x ≠ 0) (hy : y ≠ 0) :
    bivariateNormalCDF ρ x y =
      1 / 2 * (cdf (gaussianReal 0 1) x + cdf (gaussianReal 0 1) y) +
        corollary2UpperSum ρ x y - quadrantBeta x y := by
  have h := bivariateNormalCDF_eq_corollary2UpperSum_axis hρ (x := x) (y := y)
    (by have := sq_pos_of_ne_zero hx; positivity)
  rw [ite_eq_right_iff.mpr fun hx0 ↦ absurd hx0 hx,
    ite_eq_right_iff.mpr fun hy0 ↦ absurd hy0 hy] at h
  linarith

/-- Non-degenerate counterexample at $(\varrho, x, y) = (1 / 2, 0, 1)$ (where $|1 / 2| < 1$ and
$0^2 + 1^2 > 0$) demonstrating that the uncorrected upper regularized gamma formula fails on the
coordinate axes by $1 / 4$. -/
theorem bivariateNormalCDF_half_zero_one_ne_corollary2UpperSum :
    |(1 / 2 : ℝ)| < 1 ∧
    0 < (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 ∧
    bivariateNormalCDF (1 / 2) 0 1 ≠
      1 / 2 * (cdf (gaussianReal 0 1) 0 + cdf (gaussianReal 0 1) 1) +
        corollary2UpperSum (1 / 2) 0 1 - quadrantBeta 0 1 := by
  have hρ : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hxy : 0 < (0 : ℝ) ^ 2 + (1 : ℝ) ^ 2 := by norm_num
  refine ⟨hρ, hxy, ?_⟩
  have hunif := bivariateNormalCDF_eq_corollary2UpperSum_axis hρ hxy
  simp only [↓reduceIte, one_ne_zero, sgn_of_pos one_pos] at hunif
  linarith

/-! ### 5. Reciprocal-parameter truncations for $\Phi_\varrho^2(h, 0)$ and Owen's $T$ function -/

/-- For $|\varrho| < 1$, the slope parameter $r = \varrho / \sqrt{1 - \varrho^2}$ is nonzero if
and only if $\varrho \ne 0$. -/
theorem corrToSlope_ne_zero_iff {ρ : ℝ} (hρ : |ρ| < 1) :
    corrToSlope ρ ≠ 0 ↔ ρ ≠ 0 := by
  rw [corrToSlope_def]
  have hs : √(1 - ρ ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by nlinarith [sq_abs ρ, abs_nonneg ρ])).ne'
  exact ⟨fun h h0 ↦ h (by simp [h0]), fun h ↦ div_ne_zero h hs⟩

/-- Invariance $\mathrm{sgn}(r^{-1}) = \mathrm{sgn}(r)$ of the right-continuous sign function
(including at $r = 0$, where $0^{-1} = 0$). -/
@[simp, grind =] theorem sgn_inv (r : ℝ) : sgn r⁻¹ = sgn r := by
  rcases le_or_gt 0 r with hr | hr
  · rw [sgn_of_nonneg (inv_nonneg.mpr hr), sgn_of_nonneg hr]
  · rw [sgn_of_neg (inv_lt_zero.mpr hr), sgn_of_neg hr]

/-- Invariance $\mathrm{sgn}(1 / r) = \mathrm{sgn}(r)$ of the right-continuous sign function
(including at $r = 0$, where $1 / 0 = 0$). -/
theorem sgn_one_div (r : ℝ) : sgn (1 / r) = sgn r := by
  rw [one_div, sgn_inv]

/-- Reciprocal-slope partial sum identity expressing `lowerGammaPartialSum (r * h) (1 / r) n`
directly in terms of $q(h, r)$ and $(1 / (1 + r^2))^k$ for $r \ne 0$. -/
theorem lowerGammaPartialSum_inv_eq (h : ℝ) {r : ℝ} (hr : r ≠ 0) (n : ℤ) :
    lowerGammaPartialSum (r * h) (1 / r) n =
      if n < 0 then 0
      else ∑ k ∈ range (n.toNat + 1),
        lowerGammaSeriesCoeff (owensTQuad h r) k * (1 / (1 + r ^ 2)) ^ k := by
  rw [lowerGammaPartialSum_def, owensTQuad_inv h hr]
  have hd : 1 + r ^ 2 ≠ 0 := by positivity
  have hpow : (1 / r) ^ 2 / (1 + (1 / r) ^ 2) = 1 / (1 + r ^ 2) := by
    field_simp [hr, hd]; ring
  rw [hpow]

/-- Reciprocal-slope partial sum identity expressing `upperGammaPartialSum (r * h) (1 / r) n`
directly in terms of $q(h, r)$ and $(1 / (1 + r^2))^k$ for $r \ne 0$. -/
theorem upperGammaPartialSum_inv_eq (h : ℝ) {r : ℝ} (hr : r ≠ 0) (n : ℤ) :
    upperGammaPartialSum (r * h) (1 / r) n =
      if n < 0 then 0
      else ∑ k ∈ range (n.toNat + 1),
        upperGammaSeriesCoeff (owensTQuad h r) k * (1 / (1 + r ^ 2)) ^ k := by
  rw [upperGammaPartialSum_def, owensTQuad_inv h hr]
  have hd : 1 + r ^ 2 ≠ 0 := by positivity
  have hpow : (1 / r) ^ 2 / (1 + (1 / r) ^ 2) = 1 / (1 + r ^ 2) := by
    field_simp [hr, hd]; ring
  rw [hpow]

/-- Reciprocal-slope truncation decomposition of Owen's $T$ function via the lower regularized
gamma partial sum for $r \ne 0$ and $n \ge -1$. -/
theorem owensT_eq_shift_sub_lowerGammaPartialSum_inv (h : ℝ) {r : ℝ} (hr : r ≠ 0)
    {n : ℤ} (hn : -1 ≤ n) :
    Real.owensT h r =
      owenRecipShift h r - Real.arctan (1 / r) / (2 * Real.pi) +
        r * lowerGammaPartialSum (r * h) (1 / r) n / (2 * Real.pi * (1 + r ^ 2)) +
        sgn r * lowerGammaRemainder (r * h) (1 / r) n := by
  have hshift := owensT_add_owensT_inv_eq_shift h hr
  have htrunc := owensT_eq_lowerGammaPartialSum_sub_remainder (r * h) (1 / r) hn
  have hdiv : (1 / r) * lowerGammaPartialSum (r * h) (1 / r) n /
        (2 * Real.pi * (1 + (1 / r) ^ 2)) =
      r * lowerGammaPartialSum (r * h) (1 / r) n / (2 * Real.pi * (1 + r ^ 2)) := by
    rw [mul_comm (2 * Real.pi), mul_div_mul_comm, div_one_add_sq_inv hr,
      ← mul_div_mul_comm, mul_comm (1 + r ^ 2)]
  rw [hdiv, sgn_one_div] at htrunc
  linarith

/-- Reciprocal-slope truncation decomposition of Owen's $T$ function via the upper regularized
gamma partial sum for $r \ne 0$ and $n \ge -1$. -/
theorem owensT_eq_shift_sub_upperGammaPartialSum_inv (h : ℝ) {r : ℝ} (hr : r ≠ 0)
    {n : ℤ} (hn : -1 ≤ n) :
    Real.owensT h r =
      owenRecipShift h r -
        r * upperGammaPartialSum (r * h) (1 / r) n / (2 * Real.pi * (1 + r ^ 2)) -
        sgn r * upperGammaRemainder (r * h) (1 / r) n := by
  have hshift := owensT_add_owensT_inv_eq_shift h hr
  have htrunc := owensT_eq_upperGammaPartialSum_add_remainder (r * h) (1 / r) hn
  have hdiv : (1 / r) * upperGammaPartialSum (r * h) (1 / r) n /
        (2 * Real.pi * (1 + (1 / r) ^ 2)) =
      r * upperGammaPartialSum (r * h) (1 / r) n / (2 * Real.pi * (1 + r ^ 2)) := by
    rw [mul_comm (2 * Real.pi), mul_div_mul_comm, div_one_add_sq_inv hr,
      ← mul_div_mul_comm, mul_comm (1 + r ^ 2)]
  rw [hdiv, sgn_one_div] at htrunc
  linarith

/-- Transformed-parameter truncation of $\Phi_\varrho^2(h, 0)$ via the reciprocal-slope lower
regularized gamma partial sum for $|\varrho| < 1$, $\varrho \ne 0$, and $n \ge -1$. -/
theorem bivariateNormalCDF_eq_lowerGammaPartialSum_inv {ρ : ℝ}
    (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) (h : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    bivariateNormalCDF ρ h 0 =
      1 / 2 * cdf (gaussianReal 0 1) (corrToSlope ρ * h) +
        cdf (gaussianReal 0 1) h * (1 - cdf (gaussianReal 0 1) (corrToSlope ρ * h)) -
        Real.arctan (1 / corrToSlope ρ) / (2 * Real.pi) +
        corrToSlope ρ * lowerGammaPartialSum (corrToSlope ρ * h) (1 / corrToSlope ρ) n /
          (2 * Real.pi * (1 + corrToSlope ρ ^ 2)) +
        sgn (corrToSlope ρ) * lowerGammaRemainder (corrToSlope ρ * h) (1 / corrToSlope ρ) n -
        signBeta (corrToSlope ρ) := by
  have hr : corrToSlope ρ ≠ 0 := (corrToSlope_ne_zero_iff hρ).mpr hρ0
  rw [bivariateNormalCDF_zero_right_eq_owensT hρ h,
    owensT_eq_shift_sub_lowerGammaPartialSum_inv h hr hn, owenRecipShift_def]
  ring

/-- Transformed-parameter truncation of $\Phi_\varrho^2(h, 0)$ via the reciprocal-slope upper
regularized gamma partial sum for $|\varrho| < 1$, $\varrho \ne 0$, and $n \ge -1$. -/
theorem bivariateNormalCDF_eq_upperGammaPartialSum_inv {ρ : ℝ}
    (hρ : |ρ| < 1) (hρ0 : ρ ≠ 0) (h : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    bivariateNormalCDF ρ h 0 =
      1 / 2 * cdf (gaussianReal 0 1) (corrToSlope ρ * h) +
        cdf (gaussianReal 0 1) h * (1 - cdf (gaussianReal 0 1) (corrToSlope ρ * h)) -
        corrToSlope ρ * upperGammaPartialSum (corrToSlope ρ * h) (1 / corrToSlope ρ) n /
          (2 * Real.pi * (1 + corrToSlope ρ ^ 2)) -
        sgn (corrToSlope ρ) * upperGammaRemainder (corrToSlope ρ * h) (1 / corrToSlope ρ) n -
        signBeta (corrToSlope ρ) := by
  have hr : corrToSlope ρ ≠ 0 := (corrToSlope_ne_zero_iff hρ).mpr hρ0
  rw [bivariateNormalCDF_zero_right_eq_owensT hρ h,
    owensT_eq_shift_sub_upperGammaPartialSum_inv h hr hn, owenRecipShift_def]
  ring

/-- For $|\varrho| < 1$, $\varrho^2 \ne \overline{\varrho}^2$ iff $|r| \ne 1$, and $|r| > 1$
implies $\overline{\varrho}^2 = 1 / (1 + r^2) < 1 / 2$. -/
theorem dualCorr_sq_properties {ρ : ℝ} (hρ : |ρ| < 1) :
    dualCorr ρ ^ 2 = 1 / (1 + corrToSlope ρ ^ 2) ∧
    (ρ ^ 2 ≠ dualCorr ρ ^ 2 ↔ |corrToSlope ρ| ≠ 1) ∧
    (1 < |corrToSlope ρ| → dualCorr ρ ^ 2 < 1 / 2) := by
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hd : dualCorr ρ ^ 2 = 1 / (1 + corrToSlope ρ ^ 2) := by
    rw [dualCorr_sq hρ.le, one_add_corrToSlope_sq hρ, one_div_one_div]
  refine ⟨hd, ?_, ?_⟩
  · have hsq : |corrToSlope ρ| = 1 ↔ corrToSlope ρ ^ 2 = 1 :=
      ⟨fun h ↦ by rw [← sq_abs, h, one_pow], fun h ↦ by
        have hs := congr_arg Real.sqrt h
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_one] at hs⟩
    rw [dualCorr_sq hρ.le, ne_eq, ne_eq, hsq, corrToSlope_def, div_pow,
      Real.sq_sqrt h1.le, div_eq_iff h1.ne']
    constructor <;> intro h heq <;> apply h <;> linarith
  · intro hgt
    have hr2 : 1 < corrToSlope ρ ^ 2 := by
      rwa [← sq_abs (corrToSlope ρ), one_lt_sq_iff_one_lt_abs, abs_abs]
    rw [hd, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith

/-- Direct truncation error identities and sharp bounds for the first and second series of Owen's
$T$ function ($n \ge -1$). -/
theorem owensT_direct_truncation_error_bounds (h r : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    |Real.owensT h r -
        (Real.arctan r / (2 * Real.pi) -
          r * lowerGammaPartialSum h r n / (2 * Real.pi * (1 + r ^ 2)))| =
      lowerGammaRemainder h r n ∧
    |Real.owensT h r - r * upperGammaPartialSum h r n / (2 * Real.pi * (1 + r ^ 2))| =
      upperGammaRemainder h r n := by
  obtain ⟨hL0, _, _⟩ := lowerGammaRemainder_bounds h r hn
  obtain ⟨hU0, _⟩ := upperGammaRemainder_bounds h r hn
  have hL := owensT_eq_lowerGammaPartialSum_sub_remainder h r hn
  have hU := owensT_eq_upperGammaPartialSum_add_remainder h r hn
  have hdL : Real.owensT h r -
      (Real.arctan r / (2 * Real.pi) -
        r * lowerGammaPartialSum h r n / (2 * Real.pi * (1 + r ^ 2))) =
      -(sgn r * lowerGammaRemainder h r n) := by linarith
  have hdU : Real.owensT h r - r * upperGammaPartialSum h r n / (2 * Real.pi * (1 + r ^ 2)) =
      sgn r * upperGammaRemainder h r n := by linarith
  rw [hdL, hdU, abs_neg, abs_mul, abs_mul, abs_sgn, one_mul, one_mul,
    abs_of_nonneg hL0, abs_of_nonneg hU0]
  exact ⟨rfl, rfl⟩

/-- Exact absolute truncation error and sharp remainder bounds for the third (reciprocal lower
regularized gamma) series of Owen's $T$ function ($r \ne 0$, $n \ge -1$). -/
theorem owensT_lowerGamma_inv_remainder_bounds (h : ℝ) {r : ℝ} (hr : r ≠ 0)
    {n : ℤ} (hn : -1 ≤ n) :
    |Real.owensT h r -
        (owenRecipShift h r - Real.arctan (1 / r) / (2 * Real.pi) +
          r * lowerGammaPartialSum (r * h) (1 / r) n / (2 * Real.pi * (1 + r ^ 2)))| =
      lowerGammaRemainder (r * h) (1 / r) n ∧
    0 ≤ lowerGammaRemainder (r * h) (1 / r) n ∧
    lowerGammaRemainder (r * h) (1 / r) n ≤
      lowerGammaBound (r * h) (1 / r) n /
        (1 + Real.exp (-owensTQuad h r) * (1 / r) ^ 2) ∧
    lowerGammaBound (r * h) (1 / r) n /
        (1 + Real.exp (-owensTQuad h r) * (1 / r) ^ 2) ≤
      lowerGammaBound (r * h) (1 / r) n := by
  obtain ⟨h0, h1, h2⟩ := lowerGammaRemainder_bounds (r * h) (1 / r) hn
  rw [owensTQuad_inv h hr] at h1 h2
  refine ⟨?_, h0, h1, h2⟩
  have hdec := owensT_eq_shift_sub_lowerGammaPartialSum_inv h hr hn
  have hdiff : Real.owensT h r -
      (owenRecipShift h r - Real.arctan (1 / r) / (2 * Real.pi) +
        r * lowerGammaPartialSum (r * h) (1 / r) n / (2 * Real.pi * (1 + r ^ 2))) =
      sgn r * lowerGammaRemainder (r * h) (1 / r) n := by linarith
  rw [hdiff, abs_mul, abs_sgn, one_mul, abs_of_nonneg h0]

/-- Exact absolute truncation error and remainder bounds for the fourth (reciprocal upper
regularized gamma) series of Owen's $T$ function ($r \ne 0$, $n \ge -1$). -/
theorem owensT_upperGamma_inv_remainder_bounds (h : ℝ) {r : ℝ} (hr : r ≠ 0)
    {n : ℤ} (hn : -1 ≤ n) :
    |Real.owensT h r -
        (owenRecipShift h r -
          r * upperGammaPartialSum (r * h) (1 / r) n / (2 * Real.pi * (1 + r ^ 2)))| =
      upperGammaRemainder (r * h) (1 / r) n ∧
    0 ≤ upperGammaRemainder (r * h) (1 / r) n ∧
    upperGammaRemainder (r * h) (1 / r) n ≤ upperGammaBound (1 / r) n := by
  obtain ⟨h0, h1⟩ := upperGammaRemainder_bounds (r * h) (1 / r) hn
  refine ⟨?_, h0, h1⟩
  have hdec := owensT_eq_shift_sub_upperGammaPartialSum_inv h hr hn
  have hdiff : Real.owensT h r -
      (owenRecipShift h r -
        r * upperGammaPartialSum (r * h) (1 / r) n / (2 * Real.pi * (1 + r ^ 2))) =
      -(sgn r * upperGammaRemainder (r * h) (1 / r) n) := by linarith
  rw [hdiff, abs_neg, abs_mul, abs_sgn, one_mul, abs_of_nonneg h0]

/-- At $r = 0$, the reciprocal-slope upper regularized gamma series for Owen's $T$ function
diverges and the formal right-hand side evaluates to $1 / 4 \ne 0 = T(h, 0)$ for every
$h \in \mathbb{R}$. -/
theorem owensT_zero_right_ne_shift_sub_upperGamma_inv_tsum (h : ℝ) :
    ¬ Summable (fun k : ℕ ↦
      upperGammaSeriesCoeff (owensTQuad h 0) k * (1 / (1 + (0 : ℝ) ^ 2)) ^ k) ∧
    Real.owensT h 0 ≠
      owenRecipShift h 0 -
        (0 : ℝ) / (2 * Real.pi * (1 + 0 ^ 2)) *
          ∑' k : ℕ, upperGammaSeriesCoeff (owensTQuad h 0) k * (1 / (1 + (0 : ℝ) ^ 2)) ^ k := by
  refine ⟨not_summable_owensT_upperGamma_inv_zero h, ?_⟩
  rw [Real.owensT_zero_right, owenRecipShift_zero_right, zero_div, zero_mul, sub_zero]
  norm_num

end Papers.arxiv_2312_00011

end
