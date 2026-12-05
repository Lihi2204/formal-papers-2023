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
public import Mathlib.Probability.Distributions.Exponential

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# Standard Exponential Distribution Example (Example 3) and High-Quantile Comparison

This module formalizes Example 3 and the standard exponential quantile analysis from Section 3 of
Joan del Castillo, *"Enhancing Markov and Chebyshev's inequalities"* (`arXiv:2308.04053v1`), using
Mathlib's canonical exponential measure `ProbabilityTheory.expMeasure 1`.

## Main declarations

- `Papers.arxiv_2308_04053.expMeasure_one_law_pdf`: pushforward law density representation for
  the standard exponential distribution `expMeasure 1`.
- `Papers.arxiv_2308_04053.expMeasure_one_cdf`: cumulative distribution function
  $F(\nu) = 1 - e^{-\nu}$ for $\nu \ge 0$.
- `Papers.arxiv_2308_04053.expMeasure_one_tail`: survival function
  $\Pr\{X > \nu\} = e^{-\nu}$ for $\nu \ge 0$.
- `Papers.arxiv_2308_04053.expMeasure_one_restrictedExpectation`: closed-form restricted
  expectation $E_\nu(X) = \int_{(\nu,\infty)} x e^{-x}\,dx = e^{-\nu}(1 + \nu)$ for $\nu \ge 0$.
- `Papers.arxiv_2308_04053.expMeasure_one_integrable_id`: integrability of the identity random
  variable under `expMeasure 1`.
- `Papers.arxiv_2308_04053.expMeasure_one_expectation`: unit expectation $E(X) = 1$ at $\nu = 0$.
- `Papers.arxiv_2308_04053.expMeasure_one_enhanced_markov_chain`: specialization of Theorem 1
  to `expMeasure 1`: $e^{-\nu} \le e^{-\nu}(1+\nu)/\nu \le 1/\nu$ for $\nu > 0$.
- `Papers.arxiv_2308_04053.expMeasure_one_table_formulas`: exact closed-form expressions for the
  exponential columns $1 - F(\nu)$, $E_\nu(X)/\nu$, and $E(X)/\nu$ of Table 1.
- `Papers.arxiv_2308_04053.expMeasure_one_quantile_comparison`: evaluation at the $(1 - 1/n)$
  quantile $\nu = \log n$ ($n \ge 2$), showing the improvement factor $n / (1 + \log n)$ over
  the traditional Markov bound.
- `Papers.arxiv_2308_04053.expMeasure_one_quantile_999_bounds`: rational bounds at the $0.999$
  quantile $\nu = 6.908$, confirming the numerical comparison in Example 3.

## Source correspondence

- `MarkovCastillo.tex`, Section 3 ("Examples"), lines 231–235 (`(1 - 1/n)` quantile
  comparison), Example 3 (lines 251–274), and Table 1 (lines 276–306).
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2308_04053

/-- The pushforward of `expMeasure 1` along `id` has Lebesgue density `exponentialPDFReal 1`. -/
theorem expMeasure_one_law_pdf :
    Measure.map id (expMeasure 1) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (exponentialPDFReal 1 x)) := by
  rw [Measure.map_id]
  rfl

/-- On `[0, ∞)`, the standard exponential density equals $f(x) = e^{-x}$. -/
lemma exponentialPDFReal_one_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    exponentialPDFReal 1 x = Real.exp (-x) := by
  rw [exponentialPDFReal, gammaPDFReal]
  simp [hx]

/-- Cumulative distribution function of the standard exponential distribution (Example 3):
$F(\nu) = 1 - e^{-\nu}$ for $\nu \ge 0$. -/
theorem expMeasure_one_cdf {ν : ℝ} (hν : 0 ≤ ν) :
    cdf (expMeasure 1) ν = 1 - Real.exp (-ν) := by
  rw [cdf_expMeasure_eq zero_lt_one]
  simp [hν]

/-- Tail probability of the standard exponential distribution:
$\Pr\{X > \nu\} = e^{-\nu}$ for $\nu \ge 0$. -/
theorem expMeasure_one_tail {ν : ℝ} (hν : 0 ≤ ν) :
    (expMeasure 1).real {x : ℝ | ν < x} = Real.exp (-ν) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hset : {x : ℝ | ν < x} = (Iic ν)ᶜ := by
    ext x
    simp
  rw [hset, probReal_compl_eq_one_sub measurableSet_Iic, ← cdf_eq_real,
    expMeasure_one_cdf hν]
  ring

/-- Restricted expectation of the standard exponential distribution (Example 3):
$E_\nu(X) = \int_{(\nu, \infty)} x e^{-x}\,dx = e^{-\nu}(1 + \nu)$ for $\nu \ge 0$. -/
theorem expMeasure_one_restrictedExpectation {ν : ℝ} (hν : 0 ≤ ν) :
    restrictedExpectation id ν (expMeasure 1) = Real.exp (-ν) * (1 + ν) := by
  rw [restrictedExpectation_eq_setIntegral_pdf aemeasurable_id
    (exponentialPDFReal_nonneg zero_lt_one) (measurable_exponentialPDFReal 1)
    expMeasure_one_law_pdf]
  have hcongr : ∫ x in Ioi ν, x * exponentialPDFReal 1 x =
      ∫ x in Ioi ν, x * Real.exp (-x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx0 : 0 ≤ x := le_of_lt (lt_of_le_of_lt hν hx)
    rw [exponentialPDFReal_one_of_nonneg hx0]
  rw [hcongr]
  have hderiv : ∀ x ∈ Ici ν,
      HasDerivAt (fun t ↦ -(1 + t) * Real.exp (-t)) (x * Real.exp (-x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ -(1 + t)) (-1) x := by
      convert ((hasDerivAt_id x).const_add (1 : ℝ)).neg using 1
      ext t
      dsimp
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
      (hasDerivAt_id x).neg.exp
    convert h1.mul h2 using 1
    ring
  have hnonneg : ∀ x ∈ Ioi ν, 0 ≤ x * Real.exp (-x) := fun x hx ↦
    mul_nonneg (le_of_lt (lt_of_le_of_lt hν hx)) (Real.exp_nonneg _)
  have htend : Filter.Tendsto (fun t ↦ -(1 + t) * Real.exp (-t)) Filter.atTop (nhds 0) := by
    have heq : (fun t : ℝ ↦ -(1 + t) * Real.exp (-t)) =
        fun t : ℝ ↦ -(Real.exp (-t) + t ^ 1 * Real.exp (-t)) := by
      ext t
      ring
    have h0 : Filter.Tendsto (fun t : ℝ ↦ -(Real.exp (-t) + t ^ 1 * Real.exp (-t)))
        Filter.atTop (nhds (-(0 + 0))) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.add
        (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)).neg
    rw [heq, show (0 : ℝ) = -(0 + 0) by ring]
    exact h0
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend]
  ring

/-- The identity random variable is integrable under `expMeasure 1`. -/
theorem expMeasure_one_integrable_id : Integrable (id : ℝ → ℝ) (expMeasure 1) := by
  refine (TauCeti.Probability.integrable_pow_expMeasure zero_lt_one 1).congr ?_
  exact Filter.Eventually.of_forall fun x ↦ by simp

/-- Expectation of the standard exponential distribution (Example 3, $\nu = 0$): $E(X) = 1$. -/
theorem expMeasure_one_expectation : ∫ x : ℝ, x ∂expMeasure 1 = 1 := by
  have hnonneg : 0 ≤ᵐ[expMeasure 1] (id : ℝ → ℝ) :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ le_of_lt hx
  have h0 := restrictedExpectation_zero_of_nonneg hnonneg
  rw [expMeasure_one_restrictedExpectation le_rfl] at h0
  simp only [neg_zero, Real.exp_zero, add_zero, one_mul, id_eq] at h0
  exact h0.symm

/-- Enhanced Markov inequality chain (Theorem 1) instantiated for the standard
exponential distribution: for every $\nu > 0$,
$$e^{-\nu} \le \frac{e^{-\nu}(1+\nu)}{\nu} \le \frac{1}{\nu}.$$ -/
theorem expMeasure_one_enhanced_markov_chain {ν : ℝ} (hν : 0 < ν) :
    Real.exp (-ν) ≤ Real.exp (-ν) * (1 + ν) / ν ∧
      Real.exp (-ν) * (1 + ν) / ν ≤ 1 / ν := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hnonneg : 0 ≤ᵐ[expMeasure 1] (id : ℝ → ℝ) :=
    (TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hx ↦ le_of_lt hx
  have hchain := enhanced_markov_inequality hnonneg expMeasure_one_integrable_id hν
  dsimp only [id_eq] at hchain
  rw [expMeasure_one_tail (le_of_lt hν),
    expMeasure_one_restrictedExpectation (le_of_lt hν),
    expMeasure_one_expectation] at hchain
  exact hchain

/-- Closed-form expressions for the exponential columns of Table 1: for $\nu > 0$,
$1 - F(\nu) = e^{-\nu}$, $E_\nu(X)/\nu = e^{-\nu}(1+\nu)/\nu$, and $E(X)/\nu = 1/\nu$. -/
theorem expMeasure_one_table_formulas {ν : ℝ} (hν : 0 < ν) :
    (1 - cdf (expMeasure 1) ν = Real.exp (-ν)) ∧
      (restrictedExpectation id ν (expMeasure 1) / ν = Real.exp (-ν) * (1 + ν) / ν) ∧
      ((∫ x : ℝ, x ∂expMeasure 1) / ν = 1 / ν) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [expMeasure_one_cdf (le_of_lt hν)]
    ring
  · rw [expMeasure_one_restrictedExpectation (le_of_lt hν)]
  · rw [expMeasure_one_expectation]

/-- High-quantile comparison at the $(1 - 1/n)$ quantile $\nu = \log n$ ($n \ge 2$, Section 3,
lines 231–235): the tail probability is $1/n$, the enhanced Markov bound is $(1+\log n)/(n\log n)$,
and the traditional-to-enhanced bound ratio is $n/(1 + \log n)$. -/
theorem expMeasure_one_quantile_comparison {n : ℕ} (hn : 2 ≤ n) :
    cdf (expMeasure 1) (Real.log n) = 1 - 1 / (n : ℝ) ∧
      (expMeasure 1).real {x : ℝ | Real.log n < x} = 1 / (n : ℝ) ∧
      restrictedExpectation id (Real.log n) (expMeasure 1) / Real.log n =
        (1 + Real.log n) / ((n : ℝ) * Real.log n) ∧
      (1 / Real.log n) /
          (restrictedExpectation id (Real.log n) (expMeasure 1) / Real.log n) =
        (n : ℝ) / (1 + Real.log n) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by
    exact_mod_cast lt_of_lt_of_le one_lt_two hn
  have hn0 : (0 : ℝ) < (n : ℝ) := lt_trans zero_lt_one hn1
  have hlog_pos : 0 < Real.log n := Real.log_pos hn1
  have hlog_nonneg : 0 ≤ Real.log n := le_of_lt hlog_pos
  have hexp_neg_log : Real.exp (-Real.log n) = 1 / (n : ℝ) := by
    rw [Real.exp_neg, Real.exp_log hn0, one_div]
  have h_re : restrictedExpectation id (Real.log n) (expMeasure 1) / Real.log n =
      (1 + Real.log n) / ((n : ℝ) * Real.log n) := by
    rw [expMeasure_one_restrictedExpectation hlog_nonneg, hexp_neg_log]
    ring
  refine ⟨?_, ?_, h_re, ?_⟩
  · rw [expMeasure_one_cdf hlog_nonneg, hexp_neg_log]
  · rw [expMeasure_one_tail hlog_nonneg, hexp_neg_log]
  · rw [h_re]
    have hlog_ne : Real.log n ≠ 0 := ne_of_gt hlog_pos
    have h1log_ne : 1 + Real.log n ≠ 0 := ne_of_gt (by linarith)
    have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn0
    field_simp

private lemma exp_neg_6908_bounds :
    (999 / 1000000 : ℝ) ≤ Real.exp (-(6908 / 1000 : ℝ)) ∧
      Real.exp (-(6908 / 1000 : ℝ)) ≤ 1001 / 1000000 := by
  set x : ℝ := 6908 / 10000
  have hx0 : 0 ≤ x := by norm_num [x]
  have hx1 : x ≤ 1 := by norm_num [x]
  have hlow_step : (∑ i ∈ Finset.range 8, x ^ i / i.factorial) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hx0 8
  have hhigh_step : Real.exp x ≤
      (∑ m ∈ Finset.range 8, x ^ m / m.factorial) +
        x ^ 8 * ((8 : ℕ) + 1) / ((8 : ℕ).factorial * (8 : ℕ)) :=
    Real.exp_bound' hx0 hx1 (by decide : 0 < 8)
  have hpow : Real.exp (6908 / 1000 : ℝ) = Real.exp x ^ 10 := by
    rw [← Real.exp_nat_mul]
    norm_num [x]
  have hneg : Real.exp (-(6908 / 1000 : ℝ)) = (Real.exp (6908 / 1000 : ℝ))⁻¹ :=
    Real.exp_neg _
  have hlow_num : (19953 / 10000 : ℝ) ≤ Real.exp x := by
    refine le_trans ?_ hlow_step
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial_succ, Nat.factorial_zero]
    norm_num [x]
  have hhigh_num : Real.exp x ≤ 19954 / 10000 := by
    refine le_trans hhigh_step ?_
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      Nat.factorial_succ, Nat.factorial_zero]
    norm_num [x]
  have hpow_low : (19953 / 10000 : ℝ) ^ 10 ≤ Real.exp (6908 / 1000 : ℝ) := by
    rw [hpow]
    exact pow_le_pow_left₀ (by norm_num) hlow_num 10
  have hpow_high : Real.exp (6908 / 1000 : ℝ) ≤ (19954 / 10000 : ℝ) ^ 10 := by
    rw [hpow]
    exact pow_le_pow_left₀ (Real.exp_nonneg _) hhigh_num 10
  rw [hneg]
  refine ⟨?_, ?_⟩
  · refine le_trans ?_ (inv_anti₀ (Real.exp_pos _) hpow_high)
    norm_num
  · refine le_trans (inv_anti₀ (by norm_num) hpow_low) ?_
    norm_num

/-- Rational enclosures at the $0.999$ quantile $\nu = 6.908 = 6908 / 1000$ (Example 3,
lines 268–273): the tail probability lies in $[0.000999, 0.001001]$ ($\approx 1.00 \cdot 10^{-3}$),
the enhanced Markov bound lies in $[0.00114, 0.00115]$ ($\approx 1.14 \cdot 10^{-3}$), and the
traditional Markov bound equals $1000 / 6908 \approx 0.145$. -/
theorem expMeasure_one_quantile_999_bounds :
    (999 / 1000000 ≤ (expMeasure 1).real {x : ℝ | (6908 / 1000 : ℝ) < x} ∧
      (expMeasure 1).real {x : ℝ | (6908 / 1000 : ℝ) < x} ≤ 1001 / 1000000) ∧
    (114 / 100000 ≤ restrictedExpectation id (6908 / 1000 : ℝ) (expMeasure 1) / (6908 / 1000 : ℝ) ∧
      restrictedExpectation id (6908 / 1000 : ℝ) (expMeasure 1) / (6908 / 1000 : ℝ) ≤
        115 / 100000) ∧
    (∫ x : ℝ, x ∂expMeasure 1) / (6908 / 1000 : ℝ) = 1000 / 6908 := by
  have hnu : (0 : ℝ) ≤ 6908 / 1000 := by norm_num
  have htail : (expMeasure 1).real {x : ℝ | (6908 / 1000 : ℝ) < x} =
      Real.exp (-(6908 / 1000 : ℝ)) := by
    convert expMeasure_one_tail hnu using 2
  have hre : restrictedExpectation id (6908 / 1000 : ℝ) (expMeasure 1) / (6908 / 1000 : ℝ) =
      Real.exp (-(6908 / 1000 : ℝ)) * (7908 / 6908) := by
    rw [expMeasure_one_restrictedExpectation hnu]
    have heq : -(6908 / 1000 : ℝ) = -6908 / 1000 := by ring
    rw [heq]
    ring
  have hb := exp_neg_6908_bounds
  rw [htail, hre]
  refine ⟨⟨hb.1, hb.2⟩, ⟨?_, ?_⟩, ?_⟩
  · linarith [hb.1]
  · linarith [hb.2]
  · rw [expMeasure_one_expectation]
    norm_num

end Papers.arxiv_2308_04053

end
