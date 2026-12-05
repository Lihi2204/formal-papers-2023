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

public import Papers.arxiv_2312_00011.BivariateNormal
public import Papers.arxiv_2312_00011.GammaSeries

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Modified Euler's Arctangent Series Representations for Owen's T Function

This module defines the shared quadratic parameter $q = \frac{1}{2}(1 + r^2) h^2$, the lower and
upper regularized incomplete gamma series coefficients, partial sums, truncation remainders, and
error bounds, and proves all four series expansions of Owen's $T$ function together with their
truncation bounds, Euler arctangent majorant, and $r = 0$ boundary behavior under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2312.00011».owensTQuad`, `Papers.«arxiv-2312.00011».owenRecipShift`:
  quadratic argument $q = \frac{1}{2}(1 + r^2) h^2$ and reciprocal-slope shift $U(h, r)$.
* `Papers.«arxiv-2312.00011».lowerGammaSeriesCoeff`,
  `Papers.«arxiv-2312.00011».upperGammaSeriesCoeff`,
  `Papers.«arxiv-2312.00011».lowerGammaPartialSum`,
  `Papers.«arxiv-2312.00011».upperGammaPartialSum`,
  `Papers.«arxiv-2312.00011».lowerGammaRemainder`,
  `Papers.«arxiv-2312.00011».upperGammaRemainder`,
  `Papers.«arxiv-2312.00011».lowerGammaBound`,
  `Papers.«arxiv-2312.00011».upperGammaBound`:
  series coefficients $c_k$, truncated sums $S_n$, remainders $R_n$, and bounds $B_n$.
* `Papers.«arxiv-2312.00011».hasSum_cdf_sub_half_div_gaussianPDF`,
  `Papers.«arxiv-2312.00011».hasDerivAt_owensT_left_series`:
  odd double-factorial series for $\Phi(x) - 1 / 2$ and derivative expansion of
  $\partial_h T(h, r)$.
* `Papers.«arxiv-2312.00011».hasSum_owensT_lowerGamma`,
  `Papers.«arxiv-2312.00011».hasSum_owensT_upperGamma`,
  `Papers.«arxiv-2312.00011».hasSum_owensT_lowerGamma_inv`,
  `Papers.«arxiv-2312.00011».hasSum_owensT_upperGamma_inv`:
  the four modified Euler arctangent series representations of $T(h, r)$.
* `Papers.«arxiv-2312.00011».lowerGammaRemainder_bounds`,
  `Papers.«arxiv-2312.00011».upperGammaRemainder_bounds`,
  `Papers.«arxiv-2312.00011».not_summable_owensT_upperGamma_inv_zero`:
  sharp truncation remainder bounds and divergence of the fourth series at $r = 0$.

## Source correspondence

* `OwenTjk.tex` (`arXiv:2312.00011v2`), Section 4 (Main results):
  - Proof of Theorem 3 (`\label{Theorem2}`), Eq. `(32)` (`\eqref{Eq:Theo2d}`):
    `hasSum_cdf_sub_half_div_gaussianPDF`, `hasDerivAt_owensT_left_series`.
  - Parameter invariances (lines 529–540): `owensTQuad_inv`, `lowerGammaBound_eq_pow_mul_inv`,
    `upperGammaBound_eq_pow_mul_inv`.
  - Theorem 5 (`\label{Theorem4}`), Eqs. `(40a)`–`(40d)` (`\eqref{Owen6a}`–`\eqref{Owen6d}`) and
    lines 561–564: `hasSum_owensT_lowerGamma`, `hasSum_owensT_upperGamma`,
    `hasSum_owensT_lowerGamma_inv`, `hasSum_owensT_upperGamma_inv`,
    `owensT_eq_lowerGammaPartialSum_sub_remainder`, `owensT_eq_upperGammaPartialSum_add_remainder`,
    `abs_owensT_le_arctan_abs_div_two_pi`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped Nat Topology Interval NNReal Real

namespace Papers.arxiv_2312_00011

/-! ### 1. Shared quadratic parameter, series coefficients, partial sums, and bounds -/

/-- Quadratic argument $q(h, r) = \frac{1}{2}(1 + r^2) h^2$ governing the incomplete gamma shape
series for Owen's $T$ function. -/
def owensTQuad (h r : ℝ) : ℝ := 1 / 2 * (1 + r ^ 2) * h ^ 2

theorem owensTQuad_def (h r : ℝ) : owensTQuad h r = 1 / 2 * (1 + r ^ 2) * h ^ 2 := by rfl

@[simp, grind =] theorem owensTQuad_zero_left (r : ℝ) : owensTQuad 0 r = 0 := by simp [owensTQuad]
@[simp, grind =] theorem owensTQuad_zero_right (h : ℝ) : owensTQuad h 0 = 1 / 2 * h ^ 2 := by
  simp [owensTQuad]
@[simp, grind =] theorem owensTQuad_neg_left (h r : ℝ) : owensTQuad (-h) r = owensTQuad h r := by
  simp [owensTQuad]
@[simp, grind =] theorem owensTQuad_neg_right (h r : ℝ) : owensTQuad h (-r) = owensTQuad h r := by
  simp [owensTQuad]

theorem owensTQuad_nonneg (h r : ℝ) : 0 ≤ owensTQuad h r := by rw [owensTQuad_def]; positivity

theorem owensTQuad_pos {h : ℝ} (hh : h ≠ 0) (r : ℝ) : 0 < owensTQuad h r := by
  have hh2 : 0 < h ^ 2 := sq_pos_of_ne_zero hh
  rw [owensTQuad_def]; positivity

/-- Under $r = \varrho / \sqrt{1 - \varrho^2}$ for $|\varrho| < 1$, the quadratic parameter equals
$h^2 / (2 (1 - \varrho^2))$. -/
theorem owensTQuad_corrToSlope {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ) :
    owensTQuad h (corrToSlope ρ) = h ^ 2 / (2 * (1 - ρ ^ 2)) := by
  have hpos : 1 - ρ ^ 2 ≠ 0 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  rw [owensTQuad_def, one_add_corrToSlope_sq hρ]; field_simp [hpos]

/-- Invariance $q(r h, 1 / r) = q(h, r)$ under the reciprocal-slope transformation for $r \ne 0$. -/
theorem owensTQuad_inv (h : ℝ) {r : ℝ} (hr : r ≠ 0) :
    owensTQuad (r * h) (1 / r) = owensTQuad h r := by
  rw [owensTQuad_def, owensTQuad_def]; field_simp [hr]; ring

/-- Invariance of $r / (1 + r^2)$ under $r \mapsto 1 / r$ for $r \ne 0$. -/
theorem div_one_add_sq_inv {r : ℝ} (hr : r ≠ 0) :
    (1 / r) / (1 + (1 / r) ^ 2) = r / (1 + r ^ 2) := by
  have hd : 1 + r ^ 2 ≠ 0 := by positivity
  field_simp [hr, hd]; ring

/-- Reciprocal-slope shift $U(h, r) = \frac{1}{2}(\Phi(h) + \Phi(r h)) - \Phi(h)\Phi(r h) -
\beta(r)$. -/
def owenRecipShift (h r : ℝ) : ℝ :=
  1 / 2 * (cdf (gaussianReal 0 1) h + cdf (gaussianReal 0 1) (r * h)) -
    cdf (gaussianReal 0 1) h * cdf (gaussianReal 0 1) (r * h) - signBeta r

theorem owenRecipShift_def (h r : ℝ) :
    owenRecipShift h r =
      1 / 2 * (cdf (gaussianReal 0 1) h + cdf (gaussianReal 0 1) (r * h)) -
        cdf (gaussianReal 0 1) h * cdf (gaussianReal 0 1) (r * h) - signBeta r := by rfl

/-- At $r = 0$, $U(h, 0) = 1 / 4$ for every $h \in \mathbb{R}$. -/
@[simp, grind =] theorem owenRecipShift_zero_right (h : ℝ) : owenRecipShift h 0 = 1 / 4 := by
  rw [owenRecipShift_def, zero_mul, cdf_gaussianReal_self 0 one_ne_zero, signBeta_zero]; ring

/-- Owen's reciprocal functional equation written in terms of `owenRecipShift`. -/
theorem owensT_add_owensT_inv_eq_shift (h : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Real.owensT h r + Real.owensT (r * h) (1 / r) = owenRecipShift h r :=
  owensT_add_owensT_inv h hr

/-- Lower regularized gamma series coefficient
$c_k(q) = \frac{(2k)!!}{(2k + 1)!!}\,P(k + 1, q)$. -/
def lowerGammaSeriesCoeff (q : ℝ) (k : ℕ) : ℝ :=
  evenOddDoubleFactorialRatio k * regularizedGamma ((k : ℝ) + 1) q

theorem lowerGammaSeriesCoeff_def (q : ℝ) (k : ℕ) :
    lowerGammaSeriesCoeff q k =
      evenOddDoubleFactorialRatio k * regularizedGamma ((k : ℝ) + 1) q := by rfl

/-- Upper regularized gamma series coefficient
$\tilde{c}_k(q) = \frac{(2k)!!}{(2k + 1)!!}\,Q(k + 1, q)$. -/
def upperGammaSeriesCoeff (q : ℝ) (k : ℕ) : ℝ :=
  evenOddDoubleFactorialRatio k * Real.regularizedUpperGamma ((k : ℝ) + 1) q

theorem upperGammaSeriesCoeff_def (q : ℝ) (k : ℕ) :
    upperGammaSeriesCoeff q k =
      evenOddDoubleFactorialRatio k * Real.regularizedUpperGamma ((k : ℝ) + 1) q := by rfl

@[simp, grind =] theorem lowerGammaSeriesCoeff_zero_left (k : ℕ) :
    lowerGammaSeriesCoeff 0 k = 0 := by
  rw [lowerGammaSeriesCoeff_def, regularizedGamma_eq_zero_of_nonpos_right _ le_rfl, mul_zero]

@[simp, grind =] theorem upperGammaSeriesCoeff_zero_left (k : ℕ) :
    upperGammaSeriesCoeff 0 k = evenOddDoubleFactorialRatio k := by
  rw [upperGammaSeriesCoeff_def, Real.regularizedUpperGamma_eq_one_sub (by positivity),
    regularizedGamma_eq_zero_of_nonpos_right _ le_rfl, sub_zero, mul_one]

theorem lowerGammaSeriesCoeff_add_upper (q : ℝ) (k : ℕ) :
    lowerGammaSeriesCoeff q k + upperGammaSeriesCoeff q k = evenOddDoubleFactorialRatio k := by
  rw [lowerGammaSeriesCoeff_def, upperGammaSeriesCoeff_def, ← mul_add,
    Real.regularizedGamma_add_regularizedUpperGamma (by positivity), mul_one]

theorem lowerGammaSeriesCoeff_nonneg (q : ℝ) (k : ℕ) : 0 ≤ lowerGammaSeriesCoeff q k :=
  mul_nonneg (evenOddDoubleFactorialRatio_nonneg k) (regularizedGamma_nonneg _ _)

theorem upperGammaSeriesCoeff_nonneg (q : ℝ) (k : ℕ) : 0 ≤ upperGammaSeriesCoeff q k :=
  mul_nonneg (evenOddDoubleFactorialRatio_nonneg k) (Real.regularizedUpperGamma_nonneg _ _)

theorem lowerGammaSeriesCoeff_le_ratio (q : ℝ) (k : ℕ) :
    lowerGammaSeriesCoeff q k ≤ evenOddDoubleFactorialRatio k :=
  mul_le_of_le_one_right (evenOddDoubleFactorialRatio_nonneg k) (regularizedGamma_le_one _ _)

theorem upperGammaSeriesCoeff_le_ratio (q : ℝ) (k : ℕ) :
    upperGammaSeriesCoeff q k ≤ evenOddDoubleFactorialRatio k :=
  mul_le_of_le_one_right (evenOddDoubleFactorialRatio_nonneg k)
    (Real.regularizedUpperGamma_le_one _ _)

/-- Summability of $\sum_{k=0}^\infty c_k(q) (r^2 / (1 + r^2))^k$ for all $h, r \in \mathbb{R}$. -/
theorem summable_lowerGammaSeries (h r : ℝ) :
    Summable (fun k : ℕ ↦
      lowerGammaSeriesCoeff (owensTQuad h r) k * (r ^ 2 / (1 + r ^ 2)) ^ k) := by
  have hdom := summable_eulerArctanParamTerm r (by norm_num : |(1 : ℝ)| ≤ 1) 0
  simp only [zero_add, one_mul] at hdom
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (lowerGammaSeriesCoeff_nonneg _ k)
      (pow_nonneg (by positivity) k)) (fun k ↦ ?_) hdom
  exact mul_le_mul_of_nonneg_right (lowerGammaSeriesCoeff_le_ratio _ k)
    (pow_nonneg (by positivity) k)

/-- Summability of $\sum_{k=0}^\infty \tilde{c}_k(q) (r^2 / (1 + r^2))^k$ for all
$h, r \in \mathbb{R}$. -/
theorem summable_upperGammaSeries (h r : ℝ) :
    Summable (fun k : ℕ ↦
      upperGammaSeriesCoeff (owensTQuad h r) k * (r ^ 2 / (1 + r ^ 2)) ^ k) := by
  have hdom := summable_eulerArctanParamTerm r (by norm_num : |(1 : ℝ)| ≤ 1) 0
  simp only [zero_add, one_mul] at hdom
  refine Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (upperGammaSeriesCoeff_nonneg _ k)
      (pow_nonneg (by positivity) k)) (fun k ↦ ?_) hdom
  exact mul_le_mul_of_nonneg_right (upperGammaSeriesCoeff_le_ratio _ k)
    (pow_nonneg (by positivity) k)

/-- Truncated sum $S_n = \sum_{k=0}^n c_k(q) (r^2 / (1 + r^2))^k$ ($0$ when $n < 0$). -/
def lowerGammaPartialSum (h r : ℝ) (n : ℤ) : ℝ :=
  if n < 0 then 0
  else ∑ k ∈ range (n.toNat + 1),
    lowerGammaSeriesCoeff (owensTQuad h r) k * (r ^ 2 / (1 + r ^ 2)) ^ k

theorem lowerGammaPartialSum_def (h r : ℝ) (n : ℤ) :
    lowerGammaPartialSum h r n = if n < 0 then 0
      else ∑ k ∈ range (n.toNat + 1),
        lowerGammaSeriesCoeff (owensTQuad h r) k * (r ^ 2 / (1 + r ^ 2)) ^ k := by rfl

@[simp, grind =] theorem lowerGammaPartialSum_neg_one (h r : ℝ) :
    lowerGammaPartialSum h r (-1) = 0 := by simp [lowerGammaPartialSum]

@[simp, grind =] theorem lowerGammaPartialSum_natCast (h r : ℝ) (k : ℕ) :
    lowerGammaPartialSum h r (k : ℤ) =
      ∑ i ∈ range (k + 1),
        lowerGammaSeriesCoeff (owensTQuad h r) i * (r ^ 2 / (1 + r ^ 2)) ^ i := by
  simp [lowerGammaPartialSum, show ¬ (k : ℤ) < 0 by omega]

/-- Truncated sum $\tilde{S}_n = \sum_{k=0}^n \tilde{c}_k(q) (r^2 / (1 + r^2))^k$ ($0$ when
$n < 0$). -/
def upperGammaPartialSum (h r : ℝ) (n : ℤ) : ℝ :=
  if n < 0 then 0
  else ∑ k ∈ range (n.toNat + 1),
    upperGammaSeriesCoeff (owensTQuad h r) k * (r ^ 2 / (1 + r ^ 2)) ^ k

theorem upperGammaPartialSum_def (h r : ℝ) (n : ℤ) :
    upperGammaPartialSum h r n = if n < 0 then 0
      else ∑ k ∈ range (n.toNat + 1),
        upperGammaSeriesCoeff (owensTQuad h r) k * (r ^ 2 / (1 + r ^ 2)) ^ k := by rfl

@[simp, grind =] theorem upperGammaPartialSum_neg_one (h r : ℝ) :
    upperGammaPartialSum h r (-1) = 0 := by simp [upperGammaPartialSum]

@[simp, grind =] theorem upperGammaPartialSum_natCast (h r : ℝ) (k : ℕ) :
    upperGammaPartialSum h r (k : ℤ) =
      ∑ i ∈ range (k + 1),
        upperGammaSeriesCoeff (owensTQuad h r) i * (r ^ 2 / (1 + r ^ 2)) ^ i := by
  simp [upperGammaPartialSum, show ¬ (k : ℤ) < 0 by omega]

/-- Nonnegative truncation remainder
$R_n = \frac{|r|}{2\pi (1 + r^2)} \sum_{k=n+1}^\infty c_k(q) (r^2 / (1 + r^2))^k$. -/
def lowerGammaRemainder (h r : ℝ) (n : ℤ) : ℝ :=
  |r| / (2 * Real.pi * (1 + r ^ 2)) *
    ∑' k : ℕ, lowerGammaSeriesCoeff (owensTQuad h r) ((n + 1).toNat + k) *
      (r ^ 2 / (1 + r ^ 2)) ^ ((n + 1).toNat + k)

theorem lowerGammaRemainder_def (h r : ℝ) (n : ℤ) :
    lowerGammaRemainder h r n = |r| / (2 * Real.pi * (1 + r ^ 2)) *
      ∑' k : ℕ, lowerGammaSeriesCoeff (owensTQuad h r) ((n + 1).toNat + k) *
        (r ^ 2 / (1 + r ^ 2)) ^ ((n + 1).toNat + k) := by rfl

/-- Nonnegative truncation remainder
$\tilde{R}_n = \frac{|r|}{2\pi (1 + r^2)} \sum_{k=n+1}^\infty \tilde{c}_k(q)
(r^2 / (1 + r^2))^k$. -/
def upperGammaRemainder (h r : ℝ) (n : ℤ) : ℝ :=
  |r| / (2 * Real.pi * (1 + r ^ 2)) *
    ∑' k : ℕ, upperGammaSeriesCoeff (owensTQuad h r) ((n + 1).toNat + k) *
      (r ^ 2 / (1 + r ^ 2)) ^ ((n + 1).toNat + k)

theorem upperGammaRemainder_def (h r : ℝ) (n : ℤ) :
    upperGammaRemainder h r n = |r| / (2 * Real.pi * (1 + r ^ 2)) *
      ∑' k : ℕ, upperGammaSeriesCoeff (owensTQuad h r) ((n + 1).toNat + k) *
        (r ^ 2 / (1 + r ^ 2)) ^ ((n + 1).toNat + k) := by rfl

/-- Truncation bound
$B_n = \frac{(2n + 2)!!}{(2n + 3)!!} \frac{|r|}{2\pi} (1 - e^{-q})^{n+2}
(r^2 / (1 + r^2))^{n+1}$ for the lower gamma series. -/
def lowerGammaBound (h r : ℝ) (n : ℤ) : ℝ :=
  (Int.doubleFactorial (2 * n + 2) : ℝ) / (Int.doubleFactorial (2 * n + 3) : ℝ) *
    (|r| / (2 * Real.pi)) * (1 - Real.exp (-owensTQuad h r)) ^ (n + 2) *
    (r ^ 2 / (1 + r ^ 2)) ^ (n + 1)

theorem lowerGammaBound_def (h r : ℝ) (n : ℤ) :
    lowerGammaBound h r n =
      (Int.doubleFactorial (2 * n + 2) : ℝ) / (Int.doubleFactorial (2 * n + 3) : ℝ) *
        (|r| / (2 * Real.pi)) * (1 - Real.exp (-owensTQuad h r)) ^ (n + 2) *
        (r ^ 2 / (1 + r ^ 2)) ^ (n + 1) := by rfl

/-- On `n ≥ -1`, `lowerGammaBound h r n` agrees with the shifted natural-number index
`(n + 1).toNat`. -/
theorem lowerGammaBound_eq_toNat (h r : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    lowerGammaBound h r n =
      evenOddDoubleFactorialRatio (n + 1).toNat * (|r| / (2 * Real.pi)) *
        (1 - Real.exp (-owensTQuad h r)) ^ ((n + 1).toNat + 1) *
        (r ^ 2 / (1 + r ^ 2)) ^ (n + 1).toNat := by
  have hm1 : n + 1 = (((n + 1).toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have hm2 : n + 2 = (((n + 1).toNat + 1 : ℕ) : ℤ) := by push_cast; omega
  have h2 : 2 * n + 2 = ((2 * (n + 1).toNat : ℕ) : ℤ) := by push_cast; omega
  have h3 : 2 * n + 3 = ((2 * (n + 1).toNat + 1 : ℕ) : ℤ) := by push_cast; omega
  rw [lowerGammaBound_def, evenOddDoubleFactorialRatio_def, h2, h3, Int.doubleFactorial_natCast,
    Int.doubleFactorial_natCast, hm2, hm1, zpow_natCast, zpow_natCast, Int.toNat_natCast]

/-- On nonnegative integer casts `(k : ℤ)`, `lowerGammaBound h r k` simplifies to natural-number
exponents `k + 2` and `k + 1`. -/
theorem lowerGammaBound_natCast (h r : ℝ) (k : ℕ) :
    lowerGammaBound h r (k : ℤ) =
      evenOddDoubleFactorialRatio (k + 1) * (|r| / (2 * Real.pi)) *
        (1 - Real.exp (-owensTQuad h r)) ^ (k + 2) *
        (r ^ 2 / (1 + r ^ 2)) ^ (k + 1) := by
  rw [lowerGammaBound_eq_toNat h r (by omega : -1 ≤ (k : ℤ)),
    show ((k : ℤ) + 1).toNat = k + 1 by omega]

/-- Truncation bound
$\tilde{B}_n = \frac{(2n + 2)!!}{(2n + 3)!!} \frac{|r|}{2\pi} (r^2 / (1 + r^2))^{n+1}$
for the upper gamma series. -/
def upperGammaBound (r : ℝ) (n : ℤ) : ℝ :=
  (Int.doubleFactorial (2 * n + 2) : ℝ) / (Int.doubleFactorial (2 * n + 3) : ℝ) *
    (|r| / (2 * Real.pi)) * (r ^ 2 / (1 + r ^ 2)) ^ (n + 1)

theorem upperGammaBound_def (r : ℝ) (n : ℤ) :
    upperGammaBound r n =
      (Int.doubleFactorial (2 * n + 2) : ℝ) / (Int.doubleFactorial (2 * n + 3) : ℝ) *
        (|r| / (2 * Real.pi)) * (r ^ 2 / (1 + r ^ 2)) ^ (n + 1) := by rfl

/-- On `n ≥ -1`, `upperGammaBound r n` agrees with the shifted natural-number index
`(n + 1).toNat`. -/
theorem upperGammaBound_eq_toNat (r : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    upperGammaBound r n =
      evenOddDoubleFactorialRatio (n + 1).toNat * (|r| / (2 * Real.pi)) *
        (r ^ 2 / (1 + r ^ 2)) ^ (n + 1).toNat := by
  have hm1 : n + 1 = (((n + 1).toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
  have h2 : 2 * n + 2 = ((2 * (n + 1).toNat : ℕ) : ℤ) := by push_cast; omega
  have h3 : 2 * n + 3 = ((2 * (n + 1).toNat + 1 : ℕ) : ℤ) := by push_cast; omega
  rw [upperGammaBound_def, evenOddDoubleFactorialRatio_def, h2, h3, Int.doubleFactorial_natCast,
    Int.doubleFactorial_natCast, hm1, zpow_natCast, Int.toNat_natCast]

/-- On nonnegative integer casts `(k : ℤ)`, `upperGammaBound r k` simplifies to natural-number
exponent `k + 1`. -/
theorem upperGammaBound_natCast (r : ℝ) (k : ℕ) :
    upperGammaBound r (k : ℤ) =
      evenOddDoubleFactorialRatio (k + 1) * (|r| / (2 * Real.pi)) *
        (r ^ 2 / (1 + r ^ 2)) ^ (k + 1) := by
  rw [upperGammaBound_eq_toNat r (by omega : -1 ≤ (k : ℤ)),
    show ((k : ℤ) + 1).toNat = k + 1 by omega]

@[simp, grind =] theorem lowerGammaRemainder_zero_right (h : ℝ) (n : ℤ) :
    lowerGammaRemainder h 0 n = 0 := by simp [lowerGammaRemainder]

@[simp, grind =] theorem upperGammaRemainder_zero_right (h : ℝ) (n : ℤ) :
    upperGammaRemainder h 0 n = 0 := by simp [upperGammaRemainder]

@[simp, grind =] theorem lowerGammaBound_zero_right (h : ℝ) (n : ℤ) :
    lowerGammaBound h 0 n = 0 := by simp [lowerGammaBound]

@[simp, grind =] theorem upperGammaBound_zero_left (n : ℤ) :
    upperGammaBound 0 n = 0 := by simp [upperGammaBound]

/-! ### 2. Odd double-factorial series for $\Phi(x) - 1 / 2$ and derivative of $T(h, r)$ -/

private lemma factorial_le_odd_doubleFactorial : ∀ k : ℕ, k ! ≤ (2 * k + 1)‼
  | 0 => le_rfl
  | k + 1 => by
    rw [Nat.factorial_succ, show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring,
      Nat.doubleFactorial_add_two]
    exact Nat.mul_le_mul (by omega) (factorial_le_odd_doubleFactorial k)

/-- Absolute summability of $\sum_{k=0}^\infty x^{2k+1} / (2k + 1)!!$ for every $x \in \mathbb{R}$.
-/
theorem summable_norm_pow_div_odd_doubleFactorial (x : ℝ) :
    Summable (fun k : ℕ ↦ |x ^ (2 * k + 1) / ((2 * k + 1)‼ : ℝ)|) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
    (fun k ↦ (?_ : _ ≤ |x| * ((x ^ 2) ^ k / (k ! : ℝ))))
    ((Real.summable_pow_div_factorial (x ^ 2)).mul_left |x|)
  have hdf_pos : (0 : ℝ) < ((2 * k + 1)‼ : ℝ) :=
    Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  have hle : (k ! : ℝ) ≤ ((2 * k + 1)‼ : ℝ) := mod_cast factorial_le_odd_doubleFactorial k
  have hdiv : (x ^ 2) ^ k / ((2 * k + 1)‼ : ℝ) ≤ (x ^ 2) ^ k / (k ! : ℝ) :=
    div_le_div_of_nonneg_left (pow_nonneg (sq_nonneg x) k)
      (Nat.cast_pos.mpr (Nat.factorial_pos k)) hle
  calc |x ^ (2 * k + 1) / ((2 * k + 1)‼ : ℝ)|
      = |x| * ((x ^ 2) ^ k / ((2 * k + 1)‼ : ℝ)) := by
        rw [abs_div, abs_pow, pow_succ', pow_mul, sq_abs, abs_of_pos hdf_pos]; ring
    _ ≤ |x| * ((x ^ 2) ^ k / (k ! : ℝ)) := mul_le_mul_of_nonneg_left hdiv (abs_nonneg x)

/-- Standard normal cumulative distribution series
$\Phi(x) - \frac{1}{2} = \varphi(x) \sum_{k=0}^\infty \frac{x^{2k+1}}{(2k + 1)!!}$ for all
$x \in \mathbb{R}$. -/
theorem hasSum_cdf_sub_half_div_gaussianPDF (x : ℝ) :
    HasSum (fun k : ℕ ↦ gaussianPDFReal 0 1 x * (x ^ (2 * k + 1) / ((2 * k + 1)‼ : ℝ)))
      (cdf (gaussianReal 0 1) x - 1 / 2) := by
  let A : ℝ → ℝ := fun y ↦ ∑' k : ℕ, y ^ (2 * k + 1) / ((2 * k + 1)‼ : ℝ)
  have hsumA : ∀ y : ℝ, Summable (fun k : ℕ ↦ y ^ (2 * k + 1) / ((2 * k + 1)‼ : ℝ)) :=
    fun y ↦ (summable_norm_pow_div_odd_doubleFactorial y).of_norm
  have hderivA : ∀ y : ℝ, HasDerivAt A (1 + y * A y) y := by
    intro y
    set R : ℝ := |y| + 1
    have hR : 0 < R := by positivity
    let f : ℕ → ℝ → ℝ := fun k z ↦ z ^ (2 * k + 1) / ((2 * k + 1)‼ : ℝ)
    let f' : ℕ → ℝ → ℝ := fun k z ↦
      (2 * (k : ℝ) + 1) * z ^ (2 * k) / ((2 * k + 1)‼ : ℝ)
    have hdf : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℝ) R, HasDerivAt (f k) (f' k z) z := by
      intro k z _
      have hp := (hasDerivAt_pow (2 * k + 1) z).div_const (((2 * k + 1)‼ : ℝ))
      exact hp.congr_deriv (by dsimp [f']; push_cast; rfl)
    have hbound : ∀ k : ℕ, ∀ z ∈ Metric.ball (0 : ℝ) R,
        ‖f' k z‖ ≤ (2 * (k : ℝ) + 1) * (R ^ 2) ^ k / (k ! : ℝ) := by
      intro k z hz
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hz
      have hdf_pos : (0 : ℝ) < ((2 * k + 1)‼ : ℝ) :=
        Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
      rw [Real.norm_eq_abs]
      dsimp [f']
      rw [abs_div, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < 2 * (k : ℝ) + 1),
        abs_of_pos hdf_pos]
      have hz2 : |z| ^ (2 * k) ≤ (R ^ 2) ^ k := by
        rw [pow_mul]
        exact pow_le_pow_left₀ (sq_nonneg |z|) (by nlinarith [abs_nonneg z]) k
      have hnum : (2 * (k : ℝ) + 1) * |z| ^ (2 * k) ≤ (2 * (k : ℝ) + 1) * (R ^ 2) ^ k :=
        mul_le_mul_of_nonneg_left hz2 (by positivity)
      have hfac : (k ! : ℝ) ≤ ((2 * k + 1)‼ : ℝ) := mod_cast factorial_le_odd_doubleFactorial k
      have hnum_nonneg : 0 ≤ (2 * (k : ℝ) + 1) * (R ^ 2) ^ k :=
        mul_nonneg (by positivity) (pow_nonneg (sq_nonneg R) k)
      exact (div_le_div_of_nonneg_right hnum hdf_pos.le).trans
        (div_le_div_of_nonneg_left hnum_nonneg (Nat.cast_pos.mpr (Nat.factorial_pos k)) hfac)
    have hsum_u : Summable (fun k : ℕ ↦ (2 * (k : ℝ) + 1) * (R ^ 2) ^ k / (k ! : ℝ)) := by
      have hs1 := Real.summable_pow_div_factorial (R ^ 2)
      have hs2 : Summable (fun k : ℕ ↦ (k : ℝ) * (R ^ 2) ^ k / (k ! : ℝ)) := by
        rw [← summable_nat_add_iff 1]
        refine ((Real.summable_pow_div_factorial (R ^ 2)).mul_left (R ^ 2)).congr fun k ↦ ?_
        rw [Nat.factorial_succ, pow_succ']; push_cast
        have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
        have hf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        field_simp [hk1, hf]; ring
      exact ((hs2.mul_left 2).add hs1).congr fun k ↦ by ring
    have hsum0 : Summable (fun k : ℕ ↦ f k 0) := by
      simp [f, zero_pow (Nat.succ_ne_zero _), summable_zero]
    have hy_ball : y ∈ Metric.ball (0 : ℝ) R := by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs]; dsimp [R]; linarith
    have htsum := hasDerivAt_tsum_of_isPreconnected hsum_u Metric.isOpen_ball
      (convex_ball (0 : ℝ) R).isPreconnected hdf hbound (Metric.mem_ball_self hR) hsum0 hy_ball
    have hsum_f' : Summable (fun k : ℕ ↦ f' k y) :=
      Summable.of_norm_bounded hsum_u fun k ↦ hbound k y hy_ball
    have hval : (∑' k : ℕ, f' k y) = 1 + y * A y := by
      rw [hsum_f'.tsum_eq_zero_add]
      have h0 : f' 0 y = 1 := by simp [f']
      have htail : (∑' k : ℕ, f' (k + 1) y) = y * A y := by
        dsimp [A]
        rw [← tsum_mul_left]
        refine tsum_congr fun k ↦ ?_
        dsimp [f']
        have hdf_eq : ((2 * (k + 1) + 1)‼ : ℝ) =
            (2 * ((k : ℝ) + 1) + 1) * ((2 * k + 1)‼ : ℝ) := by
          rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring, Nat.doubleFactorial_add_two]
          push_cast; ring
        rw [Nat.cast_succ, hdf_eq, show 2 * (k + 1) = (2 * k + 1) + 1 by ring, pow_succ']
        have hd1 : 2 * ((k : ℝ) + 1) + 1 ≠ 0 := by positivity
        have hd2 : ((2 * k + 1)‼ : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
        field_simp [hd1, hd2]
      rw [h0, htail]
    exact htsum.congr_deriv hval
  have hderiv_phi : ∀ y : ℝ, HasDerivAt (gaussianPDFReal 0 1) (-y * gaussianPDFReal 0 1 y) y := by
    intro y
    have heq : gaussianPDFReal 0 1 = fun z : ℝ ↦ (√(2 * Real.pi))⁻¹ * Real.exp (-(z ^ 2 / 2)) := by
      ext z; exact gaussianPDFReal_zero_one z
    rw [heq]
    have h1 : HasDerivAt (fun z : ℝ ↦ -(z ^ 2 / 2)) (-y) y := by
      have hp := ((hasDerivAt_pow 2 y).div_const 2).neg
      exact hp.congr_deriv (by ring)
    exact ((Real.hasDerivAt_exp _).comp y h1 |>.const_mul (√(2 * Real.pi))⁻¹).congr_deriv (by ring)
  set G : ℝ → ℝ := fun y ↦ gaussianPDFReal 0 1 y * A y - (cdf (gaussianReal 0 1) y - 1 / 2)
  have hG' : ∀ y : ℝ, HasDerivAt G 0 y := by
    intro y
    have hprod := (hderiv_phi y).mul (hderivA y)
    have hcdf := (hasDerivAt_cdf_gaussianReal 0 one_ne_zero y).sub_const (1 / 2)
    exact (hprod.sub hcdf).congr_deriv (by ring)
  have hG_const : G x = G 0 := by
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
      (fun y _ ↦ hG' y) intervalIntegrable_const
    simp at hint; linarith
  have hG0 : G 0 = 0 := by
    simp [G, A, zero_pow (Nat.succ_ne_zero _), cdf_gaussianReal_self 0 one_ne_zero]
  have hval : gaussianPDFReal 0 1 x * A x = cdf (gaussianReal 0 1) x - 1 / 2 := by
    have h := hG_const.trans hG0; dsimp [G] at h; linarith
  rw [← hval]
  exact (hsumA x).hasSum.mul_left (gaussianPDFReal 0 1 x)

/-- Power-series representation of $\partial_h T(h, r)$ with Gaussian prefactor
$\varphi(\sqrt{1 + r^2}\,h)$ and coefficients $\tilde{c}_k = -r^{2k+1} / (\sqrt{2\pi}\,(2k + 1)!!)$.
-/
theorem hasDerivAt_owensT_left_series (h r : ℝ) :
    HasDerivAt (fun u ↦ Real.owensT u r)
      (gaussianPDFReal 0 1 (√(1 + r ^ 2) * h) *
        ∑' k : ℕ, (-(r ^ (2 * k + 1) / (√(2 * Real.pi) * ((2 * k + 1)‼ : ℝ)))) *
          h ^ (2 * k + 1)) h := by
  have hd := Real.hasDerivAt_owensT_left h r
  refine hd.congr_deriv ?_
  have hcdf := (hasSum_cdf_sub_half_div_gaussianPDF (r * h)).tsum_eq
  rw [tsum_mul_left] at hcdf
  rw [← hcdf]
  have hpdf : gaussianPDFReal 0 1 h * gaussianPDFReal 0 1 (r * h) =
      (√(2 * Real.pi))⁻¹ * gaussianPDFReal 0 1 (√(1 + r ^ 2) * h) := by
    have hsq : (√(1 + r ^ 2) * h) ^ 2 = (1 + r ^ 2) * h ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 1 + r ^ 2)]
    rw [gaussianPDFReal_zero_one, gaussianPDFReal_zero_one, gaussianPDFReal_zero_one, hsq,
      mul_pow r h]
    calc (√(2 * Real.pi))⁻¹ * Real.exp (-(h ^ 2 / 2)) *
          ((√(2 * Real.pi))⁻¹ * Real.exp (-(r ^ 2 * h ^ 2 / 2)))
        = (√(2 * Real.pi))⁻¹ * ((√(2 * Real.pi))⁻¹ *
            (Real.exp (-(h ^ 2 / 2)) * Real.exp (-(r ^ 2 * h ^ 2 / 2)))) := by ring
      _ = (√(2 * Real.pi))⁻¹ * ((√(2 * Real.pi))⁻¹ *
            Real.exp (-((1 + r ^ 2) * h ^ 2 / 2))) := by
          rw [← Real.exp_add]; congr 3; ring
  have hpull : -(gaussianPDFReal 0 1 h * (gaussianPDFReal 0 1 (r * h) *
        ∑' k : ℕ, (r * h) ^ (2 * k + 1) / ((2 * k + 1)‼ : ℝ))) =
      gaussianPDFReal 0 1 (√(1 + r ^ 2) * h) *
        (-(√(2 * Real.pi))⁻¹ * ∑' k : ℕ, (r * h) ^ (2 * k + 1) / ((2 * k + 1)‼ : ℝ)) := by
    rw [← mul_assoc, hpdf]; ring
  rw [hpull, ← tsum_mul_left]
  congr 1; refine tsum_congr fun k ↦ ?_
  rw [mul_pow]; ring

/-! ### 3. The four modified Euler arctangent series for Owen's $T$ function -/

/-- First modified Euler arctangent series for Owen's $T$ function:
$T(h, r) = \frac{\arctan r}{2\pi} - \frac{r}{2\pi (1 + r^2)} \sum_{k=0}^\infty
\frac{(2k)!!}{(2k + 1)!!}\,P(k + 1, q)\,(r^2 / (1 + r^2))^k$ for all $h, r \in \mathbb{R}$. -/
theorem hasSum_owensT_lowerGamma (h r : ℝ) :
    HasSum (fun k : ℕ ↦
      r / (2 * Real.pi * (1 + r ^ 2)) *
        (lowerGammaSeriesCoeff (owensTQuad h r) k * (r ^ 2 / (1 + r ^ 2)) ^ k))
      (Real.arctan r / (2 * Real.pi) - Real.owensT h r) := by
  suffices hnonneg : ∀ u : ℝ, 0 ≤ u →
      HasSum (fun k : ℕ ↦
        r / (2 * Real.pi * (1 + r ^ 2)) *
          (lowerGammaSeriesCoeff (owensTQuad u r) k * (r ^ 2 / (1 + r ^ 2)) ^ k))
        (Real.arctan r / (2 * Real.pi) - Real.owensT u r) by
    rcases le_or_gt 0 h with hh | hh
    · exact hnonneg h hh
    · simpa [owensTQuad_neg_left, Real.owensT_neg_left] using hnonneg (-h) (by linarith)
  intro u hu
  set β : ℝ := √(1 + r ^ 2)
  have hβ_pos : 0 < β := Real.sqrt_pos.mpr (by positivity)
  let c : ℕ → ℝ := fun k ↦ -(r ^ (2 * k + 1) / (√(2 * Real.pi) * ((2 * k + 1)‼ : ℝ)))
  have habs : Summable (fun k : ℕ ↦ |c k| * u ^ (2 * k + 1)) := by
    refine ((summable_norm_pow_div_odd_doubleFactorial (r * u)).mul_left
      (√(2 * Real.pi))⁻¹).congr fun k ↦ ?_
    have hdf_pos : (0 : ℝ) < ((2 * k + 1)‼ : ℝ) :=
      Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
    have h2pi_pos : (0 : ℝ) < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    dsimp [c]
    rw [abs_div, abs_pow, abs_mul r u, mul_pow, abs_of_nonneg hu, abs_of_pos hdf_pos,
      abs_neg, abs_div, abs_pow, abs_mul, abs_of_pos h2pi_pos, abs_of_pos hdf_pos]
    ring
  have hthm1 := integral_gaussianPDFReal_mul_odd_tsum (c := c) hu hβ_pos.ne' habs
  have hint_ftc : (∫ t in (0 : ℝ)..u,
      gaussianPDFReal 0 1 (β * t) * ∑' k : ℕ, c k * t ^ (2 * k + 1)) =
      Real.owensT u r - Real.arctan r / (2 * Real.pi) := by
    have hcont : Continuous (fun t : ℝ ↦
        -(gaussianPDFReal 0 1 t * (cdf (gaussianReal 0 1) (r * t) - 1 / 2))) :=
      ((continuous_gaussianPDFReal 0 1).mul
        ((continuous_cdf_gaussianReal_zero_one.comp (continuous_const.mul continuous_id)).sub
          continuous_const)).neg
    have hcongr : ∀ t : ℝ, gaussianPDFReal 0 1 (β * t) * (∑' k : ℕ, c k * t ^ (2 * k + 1)) =
        -(gaussianPDFReal 0 1 t * (cdf (gaussianReal 0 1) (r * t) - 1 / 2)) := fun t ↦
      (hasDerivAt_owensT_left_series t r).unique (Real.hasDerivAt_owensT_left t r)
    simp_rw [hcongr]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ Real.hasDerivAt_owensT_left t r) (hcont.intervalIntegrable 0 u),
      Real.owensT_zero_left]
  rw [hint_ftc] at hthm1
  have hneg := hthm1.neg
  have hval : -(Real.owensT u r - Real.arctan r / (2 * Real.pi)) =
      Real.arctan r / (2 * Real.pi) - Real.owensT u r := by ring
  rw [hval] at hneg
  refine hneg.congr_fun fun k ↦ ?_
  dsimp [c]
  have hβ2 : β ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  have hβpow : β ^ (2 * k + 2) = (1 + r ^ 2) * (1 + r ^ 2) ^ k := by
    rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, hβ2, pow_succ']
  have hq : 1 / 2 * β ^ 2 * u ^ 2 = owensTQuad u r := by rw [hβ2, owensTQuad_def]
  have hrpow : r ^ (2 * k + 1) = r * (r ^ 2) ^ k := by rw [pow_succ', pow_mul]
  have h2pi : √(2 * Real.pi) * √(2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  rw [hq, hβpow, hrpow, lowerGammaSeriesCoeff_def, evenOddDoubleFactorialRatio_def, div_pow]
  have hd1 : (1 + r ^ 2) ≠ 0 := by positivity
  have hd2 : (1 + r ^ 2) ^ k ≠ 0 := by positivity
  have hd3 : √(2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hd4 : ((2 * k + 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
  have hd5 : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hd1, hd2, hd3, hd4, hd5]
  rw [sq (√(2 * Real.pi)), h2pi]; ring

/-- Closed-form `tsum` identity for the first modified Euler series of Owen's $T$ function. -/
theorem owensT_eq_arctan_sub_lowerGamma_tsum (h r : ℝ) :
    Real.owensT h r = Real.arctan r / (2 * Real.pi) -
      r / (2 * Real.pi * (1 + r ^ 2)) *
        ∑' k : ℕ, lowerGammaSeriesCoeff (owensTQuad h r) k * (r ^ 2 / (1 + r ^ 2)) ^ k := by
  have hs := (hasSum_owensT_lowerGamma h r).tsum_eq
  rw [tsum_mul_left] at hs; linarith

/-- Second modified Euler arctangent series for Owen's $T$ function:
$T(h, r) = \frac{r}{2\pi (1 + r^2)} \sum_{k=0}^\infty \frac{(2k)!!}{(2k + 1)!!}\,Q(k + 1, q)\,
(r^2 / (1 + r^2))^k$ for all $h, r \in \mathbb{R}$. -/
theorem hasSum_owensT_upperGamma (h r : ℝ) :
    HasSum (fun k : ℕ ↦
      r / (2 * Real.pi * (1 + r ^ 2)) *
        (upperGammaSeriesCoeff (owensTQuad h r) k * (r ^ 2 / (1 + r ^ 2)) ^ k))
      (Real.owensT h r) := by
  have heuler := (hasSum_euler_arctan r).mul_left (1 / (2 * Real.pi))
  have hlow := hasSum_owensT_lowerGamma h r
  have hdiff := heuler.sub hlow
  have hval : 1 / (2 * Real.pi) * Real.arctan r -
      (Real.arctan r / (2 * Real.pi) - Real.owensT h r) = Real.owensT h r := by ring
  rw [hval] at hdiff
  refine hdiff.congr_fun fun k ↦ ?_
  have hrel : evenOddDoubleFactorialRatio k - lowerGammaSeriesCoeff (owensTQuad h r) k =
      upperGammaSeriesCoeff (owensTQuad h r) k := by
    linarith [lowerGammaSeriesCoeff_add_upper (owensTQuad h r) k]
  have hd : 1 + r ^ 2 ≠ 0 := by positivity
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  rw [← hrel]; field_simp [hd, hpi]

/-- Closed-form `tsum` identity for the second modified Euler series of Owen's $T$ function. -/
theorem owensT_eq_upperGamma_tsum (h r : ℝ) :
    Real.owensT h r = r / (2 * Real.pi * (1 + r ^ 2)) *
      ∑' k : ℕ, upperGammaSeriesCoeff (owensTQuad h r) k * (r ^ 2 / (1 + r ^ 2)) ^ k := by
  have hs := (hasSum_owensT_upperGamma h r).tsum_eq
  rw [tsum_mul_left] at hs; exact hs.symm

/-- Third series representation of Owen's $T$ function via the reciprocal-slope parameter for
$r \ne 0$. -/
theorem hasSum_owensT_lowerGamma_inv (h : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasSum (fun k : ℕ ↦
      r / (2 * Real.pi * (1 + r ^ 2)) *
        (lowerGammaSeriesCoeff (owensTQuad h r) k * (1 / (1 + r ^ 2)) ^ k))
      (Real.owensT h r - owenRecipShift h r + Real.arctan (1 / r) / (2 * Real.pi)) := by
  have h1 := hasSum_owensT_lowerGamma (r * h) (1 / r)
  have hshift := owensT_add_owensT_inv_eq_shift h hr
  have hval : Real.arctan (1 / r) / (2 * Real.pi) - Real.owensT (r * h) (1 / r) =
      Real.owensT h r - owenRecipShift h r + Real.arctan (1 / r) / (2 * Real.pi) := by linarith
  rw [hval, owensTQuad_inv h hr] at h1
  refine h1.congr_fun fun k ↦ ?_
  have hd : 1 + r ^ 2 ≠ 0 := by positivity
  have hpref : (1 / r) / (2 * Real.pi * (1 + (1 / r) ^ 2)) = r / (2 * Real.pi * (1 + r ^ 2)) := by
    field_simp [hr, hd]; ring
  have hpow : (1 / r) ^ 2 / (1 + (1 / r) ^ 2) = 1 / (1 + r ^ 2) := by
    field_simp [hr, hd]; ring
  rw [hpref, hpow]

/-- Closed-form `tsum` identity for the third modified Euler series of Owen's $T$ function for
$r \ne 0$. -/
theorem owensT_eq_shift_sub_arctan_inv_add_lowerGamma_tsum (h : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Real.owensT h r = owenRecipShift h r - Real.arctan (1 / r) / (2 * Real.pi) +
      r / (2 * Real.pi * (1 + r ^ 2)) *
        ∑' k : ℕ, lowerGammaSeriesCoeff (owensTQuad h r) k * (1 / (1 + r ^ 2)) ^ k := by
  have hs := (hasSum_owensT_lowerGamma_inv h hr).tsum_eq
  rw [tsum_mul_left] at hs; linarith

/-- Fourth series representation of Owen's $T$ function via the reciprocal-slope parameter for
$r \ne 0$. -/
theorem hasSum_owensT_upperGamma_inv (h : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasSum (fun k : ℕ ↦
      r / (2 * Real.pi * (1 + r ^ 2)) *
        (upperGammaSeriesCoeff (owensTQuad h r) k * (1 / (1 + r ^ 2)) ^ k))
      (owenRecipShift h r - Real.owensT h r) := by
  have h1 := hasSum_owensT_upperGamma (r * h) (1 / r)
  have hshift := owensT_add_owensT_inv_eq_shift h hr
  have hval : Real.owensT (r * h) (1 / r) = owenRecipShift h r - Real.owensT h r := by linarith
  rw [hval, owensTQuad_inv h hr] at h1
  refine h1.congr_fun fun k ↦ ?_
  have hd : 1 + r ^ 2 ≠ 0 := by positivity
  have hpref : (1 / r) / (2 * Real.pi * (1 + (1 / r) ^ 2)) = r / (2 * Real.pi * (1 + r ^ 2)) := by
    field_simp [hr, hd]; ring
  have hpow : (1 / r) ^ 2 / (1 + (1 / r) ^ 2) = 1 / (1 + r ^ 2) := by
    field_simp [hr, hd]; ring
  rw [hpref, hpow]

/-- Closed-form `tsum` identity for the fourth modified Euler series of Owen's $T$ function for
$r \ne 0$. -/
theorem owensT_eq_shift_sub_upperGamma_tsum (h : ℝ) {r : ℝ} (hr : r ≠ 0) :
    Real.owensT h r = owenRecipShift h r -
      r / (2 * Real.pi * (1 + r ^ 2)) *
        ∑' k : ℕ, upperGammaSeriesCoeff (owensTQuad h r) k * (1 / (1 + r ^ 2)) ^ k := by
  have hs := (hasSum_owensT_upperGamma_inv h hr).tsum_eq
  rw [tsum_mul_left] at hs; linarith

/-- At $r = 0$, the unscaled series $\sum_{k=0}^\infty \tilde{c}_k(q) (1 / (1 + r^2))^k$ in the
fourth representation diverges for every $h \in \mathbb{R}$. -/
theorem not_summable_owensT_upperGamma_inv_zero (h : ℝ) :
    ¬ Summable (fun k : ℕ ↦
      upperGammaSeriesCoeff (owensTQuad h 0) k * (1 / (1 + (0 : ℝ) ^ 2)) ^ k) := by
  intro hsum
  simp only [sq, mul_zero, add_zero, div_one, one_pow, mul_one, upperGammaSeriesCoeff_def] at hsum
  have hlim := tendsto_regularizedUpperGamma_nat_add_one (owensTQuad h 0)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num)
  have htail : Summable (fun k : ℕ ↦
      evenOddDoubleFactorialRatio (k + N) *
        Real.regularizedUpperGamma (((k + N : ℕ) : ℝ) + 1) (owensTQuad h 0)) :=
    (summable_nat_add_iff N).mpr hsum
  have hdom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) * evenOddDoubleFactorialRatio (k + N)) := by
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (by norm_num) (evenOddDoubleFactorialRatio_nonneg _)) (fun k ↦ ?_) htail
    have hdist := hN (k + N) (Nat.le_add_left N k)
    rw [Real.dist_eq] at hdist
    have hQ : 1 / 2 ≤ Real.regularizedUpperGamma (((k + N : ℕ) : ℝ) + 1) (owensTQuad h 0) := by
      linarith [abs_lt.mp hdist]
    calc (1 / 2 : ℝ) * evenOddDoubleFactorialRatio (k + N)
        = evenOddDoubleFactorialRatio (k + N) * (1 / 2) := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hQ (evenOddDoubleFactorialRatio_nonneg _)
  have hfull : Summable evenOddDoubleFactorialRatio := by
    rw [← summable_nat_add_iff N]
    simpa using hdom.mul_left 2
  exact not_summable_evenOddDoubleFactorialRatio hfull

/-! ### 4. Truncation decompositions, sharp remainder bounds, and Euler majorant -/

/-- Exact truncation decomposition of $T(h, r)$ for the lower regularized gamma series (`-1 ≤ n`).
-/
theorem owensT_eq_lowerGammaPartialSum_sub_remainder (h r : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    Real.owensT h r = Real.arctan r / (2 * Real.pi) -
      r * lowerGammaPartialSum h r n / (2 * Real.pi * (1 + r ^ 2)) -
      sgn r * lowerGammaRemainder h r n := by
  have hsplit : lowerGammaPartialSum h r n +
      (∑' k : ℕ, lowerGammaSeriesCoeff (owensTQuad h r) ((n + 1).toNat + k) *
        (r ^ 2 / (1 + r ^ 2)) ^ ((n + 1).toNat + k)) =
      ∑' k : ℕ, lowerGammaSeriesCoeff (owensTQuad h r) k * (r ^ 2 / (1 + r ^ 2)) ^ k := by
    by_cases hn0 : n < 0
    · obtain rfl : n = -1 := by omega
      simp
    · push Not at hn0
      rw [lowerGammaPartialSum_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hn0),
        show (n + 1).toNat = n.toNat + 1 by omega]
      simpa [add_comm (n.toNat + 1)] using
        (summable_lowerGammaSeries h r).sum_add_tsum_nat_add (n.toNat + 1)
  have hsgn : sgn r * lowerGammaRemainder h r n =
      r / (2 * Real.pi * (1 + r ^ 2)) *
        ∑' k : ℕ, lowerGammaSeriesCoeff (owensTQuad h r) ((n + 1).toNat + k) *
          (r ^ 2 / (1 + r ^ 2)) ^ ((n + 1).toNat + k) := by
    rw [lowerGammaRemainder_def, ← mul_assoc, ← mul_div_assoc, sgn_mul_abs]
  rw [owensT_eq_arctan_sub_lowerGamma_tsum h r, ← hsplit, hsgn, mul_add]
  ring

/-- Exact truncation decomposition of $T(h, r)$ for the upper regularized gamma series (`-1 ≤ n`).
-/
theorem owensT_eq_upperGammaPartialSum_add_remainder (h r : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    Real.owensT h r = r * upperGammaPartialSum h r n / (2 * Real.pi * (1 + r ^ 2)) +
      sgn r * upperGammaRemainder h r n := by
  have hsplit : upperGammaPartialSum h r n +
      (∑' k : ℕ, upperGammaSeriesCoeff (owensTQuad h r) ((n + 1).toNat + k) *
        (r ^ 2 / (1 + r ^ 2)) ^ ((n + 1).toNat + k)) =
      ∑' k : ℕ, upperGammaSeriesCoeff (owensTQuad h r) k * (r ^ 2 / (1 + r ^ 2)) ^ k := by
    by_cases hn0 : n < 0
    · obtain rfl : n = -1 := by omega
      simp
    · push Not at hn0
      rw [upperGammaPartialSum_def, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr hn0),
        show (n + 1).toNat = n.toNat + 1 by omega]
      simpa [add_comm (n.toNat + 1)] using
        (summable_upperGammaSeries h r).sum_add_tsum_nat_add (n.toNat + 1)
  have hsgn : sgn r * upperGammaRemainder h r n =
      r / (2 * Real.pi * (1 + r ^ 2)) *
        ∑' k : ℕ, upperGammaSeriesCoeff (owensTQuad h r) ((n + 1).toNat + k) *
          (r ^ 2 / (1 + r ^ 2)) ^ ((n + 1).toNat + k) := by
    rw [upperGammaRemainder_def, ← mul_assoc, ← mul_div_assoc, sgn_mul_abs]
  rw [owensT_eq_upperGamma_tsum h r, ← hsplit, hsgn, mul_add]
  ring

/-- Sharp two-sided bounds $0 \le R_n \le B_n / (1 + e^{-q} r^2) \le B_n$ for the lower
regularized gamma remainder (`-1 ≤ n`). -/
theorem lowerGammaRemainder_bounds (h r : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    0 ≤ lowerGammaRemainder h r n ∧
      lowerGammaRemainder h r n ≤
        lowerGammaBound h r n / (1 + Real.exp (-owensTQuad h r) * r ^ 2) ∧
      lowerGammaBound h r n / (1 + Real.exp (-owensTQuad h r) * r ^ 2) ≤
        lowerGammaBound h r n := by
  set q : ℝ := owensTQuad h r
  have hq0 : 0 ≤ q := owensTQuad_nonneg h r
  set α : ℝ := 1 - Real.exp (-q)
  have hα0 : 0 ≤ α := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  have hα1 : α ≤ 1 := by dsimp [α]; linarith [Real.exp_pos (-q)]
  set m : ℕ := (n + 1).toNat
  have hB0 : 0 ≤ lowerGammaBound h r n := by
    rw [lowerGammaBound_eq_toNat h r hn]
    exact mul_nonneg (mul_nonneg (mul_nonneg (evenOddDoubleFactorialRatio_nonneg m)
      (by positivity)) (pow_nonneg hα0 _)) (pow_nonneg (by positivity) _)
  refine ⟨?_, ?_, ?_⟩
  · rw [lowerGammaRemainder_def]
    exact mul_nonneg (by positivity) (tsum_nonneg fun k ↦
      mul_nonneg (lowerGammaSeriesCoeff_nonneg q _) (pow_nonneg (by positivity) _))
  · have hsum_le : (∑' k : ℕ, lowerGammaSeriesCoeff q (m + k) * (r ^ 2 / (1 + r ^ 2)) ^ (m + k)) ≤
        α * eulerArctanParamSum r α m := by
      rw [eulerArctanParamSum_def, ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun k ↦ ?_)
        ((summable_nat_add_iff m).mpr (summable_lowerGammaSeries h r) |>.congr fun k ↦ by
          rw [add_comm])
        ((summable_eulerArctanParamTerm r (by rw [abs_of_nonneg hα0]; exact hα1) m).mul_left α)
      rw [lowerGammaSeriesCoeff_def]
      have halz := (regularizedGamma_alzer_nat_bounds (m + k) hq0).2
      calc evenOddDoubleFactorialRatio (m + k) * regularizedGamma (((m + k : ℕ) : ℝ) + 1) q *
            (r ^ 2 / (1 + r ^ 2)) ^ (m + k)
          ≤ evenOddDoubleFactorialRatio (m + k) * α ^ (m + k + 1) *
              (r ^ 2 / (1 + r ^ 2)) ^ (m + k) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left halz (evenOddDoubleFactorialRatio_nonneg _))
              (pow_nonneg (by positivity) _)
        _ = α * (evenOddDoubleFactorialRatio (m + k) *
              (α * r ^ 2 / (1 + r ^ 2)) ^ (m + k)) := by
            rw [pow_succ', mul_div_assoc, mul_pow]; ring
    have heuler := (eulerArctanParamSum_unscaled_bounds r hα0 hα1 m).2
    have h1a : 1 + (1 - α) * r ^ 2 = 1 + Real.exp (-q) * r ^ 2 := by dsimp [α]; ring
    rw [lowerGammaRemainder_def, lowerGammaBound_eq_toNat h r hn]
    have hpref : 0 ≤ |r| / (2 * Real.pi * (1 + r ^ 2)) := by positivity
    calc |r| / (2 * Real.pi * (1 + r ^ 2)) *
          ∑' k : ℕ, lowerGammaSeriesCoeff q (m + k) * (r ^ 2 / (1 + r ^ 2)) ^ (m + k)
        ≤ |r| / (2 * Real.pi * (1 + r ^ 2)) * (α * eulerArctanParamSum r α m) :=
          mul_le_mul_of_nonneg_left hsum_le hpref
      _ ≤ |r| / (2 * Real.pi * (1 + r ^ 2)) *
          (α * (evenOddDoubleFactorialRatio m * ((1 + r ^ 2) / (1 + (1 - α) * r ^ 2)) *
            (α * r ^ 2 / (1 + r ^ 2)) ^ m)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left heuler hα0) hpref
      _ = evenOddDoubleFactorialRatio m * (|r| / (2 * Real.pi)) * α ^ (m + 1) *
            (r ^ 2 / (1 + r ^ 2)) ^ m / (1 + Real.exp (-q) * r ^ 2) := by
          rw [h1a, mul_div_assoc (α : ℝ), mul_pow, pow_succ']
          have hd1 : 1 + r ^ 2 ≠ 0 := by positivity
          have hd2 : 1 + Real.exp (-q) * r ^ 2 ≠ 0 := by positivity
          have hpi : 2 * Real.pi ≠ 0 := by positivity
          field_simp [hd1, hd2, hpi]; ring
  · exact div_le_self hB0 (by linarith [mul_nonneg (Real.exp_nonneg (-q)) (sq_nonneg r)])

/-- Remainder bounds $0 \le \tilde{R}_n \le \tilde{B}_n$ for the upper regularized gamma series
(`-1 ≤ n`). -/
theorem upperGammaRemainder_bounds (h r : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    0 ≤ upperGammaRemainder h r n ∧ upperGammaRemainder h r n ≤ upperGammaBound r n := by
  set q : ℝ := owensTQuad h r
  set m : ℕ := (n + 1).toNat
  refine ⟨?_, ?_⟩
  · rw [upperGammaRemainder_def]
    exact mul_nonneg (by positivity) (tsum_nonneg fun k ↦
      mul_nonneg (upperGammaSeriesCoeff_nonneg q _) (pow_nonneg (by positivity) _))
  · have hsum_le : (∑' k : ℕ, upperGammaSeriesCoeff q (m + k) * (r ^ 2 / (1 + r ^ 2)) ^ (m + k)) ≤
        eulerArctanParamSum r 1 m := by
      rw [eulerArctanParamSum_def]
      refine Summable.tsum_le_tsum (fun k ↦ ?_)
        ((summable_nat_add_iff m).mpr (summable_upperGammaSeries h r) |>.congr fun k ↦ by
          rw [add_comm])
        (summable_eulerArctanParamTerm r (by norm_num : |(1 : ℝ)| ≤ 1) m)
      rw [one_mul]
      exact mul_le_mul_of_nonneg_right (upperGammaSeriesCoeff_le_ratio q _)
        (pow_nonneg (by positivity) _)
    have heuler := (eulerArctanParamSum_unscaled_bounds r zero_le_one le_rfl m).2
    simp only [one_mul, sub_self, zero_mul, add_zero, div_one] at heuler
    rw [upperGammaRemainder_def, upperGammaBound_eq_toNat r hn]
    have hpref : 0 ≤ |r| / (2 * Real.pi * (1 + r ^ 2)) := by positivity
    calc |r| / (2 * Real.pi * (1 + r ^ 2)) *
          ∑' k : ℕ, upperGammaSeriesCoeff q (m + k) * (r ^ 2 / (1 + r ^ 2)) ^ (m + k)
        ≤ |r| / (2 * Real.pi * (1 + r ^ 2)) * eulerArctanParamSum r 1 m :=
          mul_le_mul_of_nonneg_left hsum_le hpref
      _ ≤ |r| / (2 * Real.pi * (1 + r ^ 2)) *
          (evenOddDoubleFactorialRatio m * (1 + r ^ 2) * (r ^ 2 / (1 + r ^ 2)) ^ m) :=
          mul_le_mul_of_nonneg_left heuler hpref
      _ = evenOddDoubleFactorialRatio m * (|r| / (2 * Real.pi)) * (r ^ 2 / (1 + r ^ 2)) ^ m := by
          have hd : 1 + r ^ 2 ≠ 0 := by positivity
          have hpi : 2 * Real.pi ≠ 0 := by positivity
          field_simp [hd, hpi]

/-- Exact $r^{2n+4}$ scaling ratio between the direct and reciprocal-slope upper bounds for the
lower regularized gamma series ($r \ne 0$). -/
theorem lowerGammaBound_eq_pow_mul_inv (h : ℝ) {r : ℝ} (hr : r ≠ 0) (n : ℤ) :
    lowerGammaBound h r n = r ^ (2 * n + 4) * lowerGammaBound (r * h) (1 / r) n := by
  rw [lowerGammaBound_def, lowerGammaBound_def, owensTQuad_inv h hr]
  have habs : |1 / r| = |r|⁻¹ := by rw [one_div, abs_inv]
  have hd : 1 + r ^ 2 ≠ 0 := by positivity
  have hpow : (1 / r) ^ 2 / (1 + (1 / r) ^ 2) = (1 + r ^ 2)⁻¹ := by field_simp [hr, hd]; ring
  have hsq : r ^ 2 = r ^ (2 : ℤ) := by rw [sq, zpow_two]
  have hdiv : (r ^ 2 / (1 + r ^ 2)) ^ (n + 1) =
      r ^ (2 * (n + 1)) * ((1 + r ^ 2)⁻¹) ^ (n + 1) := by
    rw [div_eq_mul_inv, mul_zpow, hsq, ← zpow_mul r 2 (n + 1)]
  have hr2 : r ^ (2 * n + 4) * |r|⁻¹ = r ^ (2 * (n + 1)) * |r| := by
    have habs_ne : |r| ≠ 0 := abs_ne_zero.mpr hr
    rw [show 2 * n + 4 = 2 * (n + 1) + 2 by ring, zpow_add₀ hr, zpow_two, ← sq r, ← sq_abs r]
    field_simp [habs_ne]
  rw [habs, hpow, hdiv]
  calc (Int.doubleFactorial (2 * n + 2) : ℝ) / (Int.doubleFactorial (2 * n + 3) : ℝ) *
        (|r| / (2 * Real.pi)) * (1 - Real.exp (-owensTQuad h r)) ^ (n + 2) *
        (r ^ (2 * (n + 1)) * (1 + r ^ 2)⁻¹ ^ (n + 1))
      = (r ^ (2 * (n + 1)) * |r|) *
          ((Int.doubleFactorial (2 * n + 2) : ℝ) / (Int.doubleFactorial (2 * n + 3) : ℝ) /
            (2 * Real.pi) * (1 - Real.exp (-owensTQuad h r)) ^ (n + 2) *
            (1 + r ^ 2)⁻¹ ^ (n + 1)) := by ring
    _ = (r ^ (2 * n + 4) * |r|⁻¹) *
          ((Int.doubleFactorial (2 * n + 2) : ℝ) / (Int.doubleFactorial (2 * n + 3) : ℝ) /
            (2 * Real.pi) * (1 - Real.exp (-owensTQuad h r)) ^ (n + 2) *
            (1 + r ^ 2)⁻¹ ^ (n + 1)) := by rw [hr2]
    _ = _ := by ring

/-- Exact $r^{2n+4}$ scaling ratio between the direct and reciprocal-slope upper bounds for the
upper regularized gamma series ($r \ne 0$). -/
theorem upperGammaBound_eq_pow_mul_inv {r : ℝ} (hr : r ≠ 0) (n : ℤ) :
    upperGammaBound r n = r ^ (2 * n + 4) * upperGammaBound (1 / r) n := by
  rw [upperGammaBound_def, upperGammaBound_def]
  have habs : |1 / r| = |r|⁻¹ := by rw [one_div, abs_inv]
  have hd : 1 + r ^ 2 ≠ 0 := by positivity
  have hpow : (1 / r) ^ 2 / (1 + (1 / r) ^ 2) = (1 + r ^ 2)⁻¹ := by field_simp [hr, hd]; ring
  have hsq : r ^ 2 = r ^ (2 : ℤ) := by rw [sq, zpow_two]
  have hdiv : (r ^ 2 / (1 + r ^ 2)) ^ (n + 1) =
      r ^ (2 * (n + 1)) * ((1 + r ^ 2)⁻¹) ^ (n + 1) := by
    rw [div_eq_mul_inv, mul_zpow, hsq, ← zpow_mul r 2 (n + 1)]
  have hr2 : r ^ (2 * n + 4) * |r|⁻¹ = r ^ (2 * (n + 1)) * |r| := by
    have habs_ne : |r| ≠ 0 := abs_ne_zero.mpr hr
    rw [show 2 * n + 4 = 2 * (n + 1) + 2 by ring, zpow_add₀ hr, zpow_two, ← sq r, ← sq_abs r]
    field_simp [habs_ne]
  rw [habs, hpow, hdiv]
  calc (Int.doubleFactorial (2 * n + 2) : ℝ) / (Int.doubleFactorial (2 * n + 3) : ℝ) *
        (|r| / (2 * Real.pi)) * (r ^ (2 * (n + 1)) * (1 + r ^ 2)⁻¹ ^ (n + 1))
      = (r ^ (2 * (n + 1)) * |r|) *
          ((Int.doubleFactorial (2 * n + 2) : ℝ) / (Int.doubleFactorial (2 * n + 3) : ℝ) /
            (2 * Real.pi) * (1 + r ^ 2)⁻¹ ^ (n + 1)) := by ring
    _ = (r ^ (2 * n + 4) * |r|⁻¹) *
          ((Int.doubleFactorial (2 * n + 2) : ℝ) / (Int.doubleFactorial (2 * n + 3) : ℝ) /
            (2 * Real.pi) * (1 + r ^ 2)⁻¹ ^ (n + 1)) := by rw [hr2]
    _ = _ := by ring

/-- Termwise majorization of both Owen's $T$ series by Euler's arctangent series for $|r|$ divided
by $2\pi$. -/
theorem owensT_term_le_euler_majorant (h r : ℝ) (k : ℕ) :
    |r / (2 * Real.pi * (1 + r ^ 2)) *
        (lowerGammaSeriesCoeff (owensTQuad h r) k * (r ^ 2 / (1 + r ^ 2)) ^ k)| ≤
      |r| / (2 * Real.pi * (1 + r ^ 2)) *
        (evenOddDoubleFactorialRatio k * (r ^ 2 / (1 + r ^ 2)) ^ k) ∧
    |r / (2 * Real.pi * (1 + r ^ 2)) *
        (upperGammaSeriesCoeff (owensTQuad h r) k * (r ^ 2 / (1 + r ^ 2)) ^ k)| ≤
      |r| / (2 * Real.pi * (1 + r ^ 2)) *
        (evenOddDoubleFactorialRatio k * (r ^ 2 / (1 + r ^ 2)) ^ k) := by
  have hpos : 0 < 2 * Real.pi * (1 + r ^ 2) := by positivity
  have hp : 0 ≤ (r ^ 2 / (1 + r ^ 2)) ^ k := pow_nonneg (by positivity) k
  constructor
  · rw [abs_mul, abs_div, abs_of_pos hpos, abs_mul,
      abs_of_nonneg (lowerGammaSeriesCoeff_nonneg _ k), abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (lowerGammaSeriesCoeff_le_ratio _ k) hp) (by positivity)
  · rw [abs_mul, abs_div, abs_of_pos hpos, abs_mul,
      abs_of_nonneg (upperGammaSeriesCoeff_nonneg _ k), abs_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (upperGammaSeriesCoeff_le_ratio _ k) hp) (by positivity)

/-- Global majorant inequality $|T(h, r)| \le \frac{\arctan |r|}{2\pi}$ for all
$h, r \in \mathbb{R}$. -/
theorem abs_owensT_le_arctan_abs_div_two_pi (h r : ℝ) :
    |Real.owensT h r| ≤ Real.arctan |r| / (2 * Real.pi) := by
  have h1 := Real.abs_owensT_le h r
  have hexp : Real.exp (-h ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg h])
  have habs_atan : |Real.arctan r| = Real.arctan |r| := by
    rcases le_or_gt 0 r with hr | hr
    · rw [abs_of_nonneg hr, abs_of_nonneg (Real.arctan_nonneg.mpr hr)]
    · rw [abs_of_neg hr]
      have hneg : r = -(-r) := (neg_neg r).symm
      rw [hneg, Real.arctan_neg, abs_neg, neg_neg,
        abs_of_nonneg (Real.arctan_nonneg.mpr (by linarith))]
  rw [habs_atan] at h1
  refine h1.trans ?_
  have hmul : Real.arctan |r| * Real.exp (-h ^ 2 / 2) ≤ Real.arctan |r| :=
    mul_le_of_le_one_right (Real.arctan_nonneg.mpr (abs_nonneg r)) hexp
  exact div_le_div_of_nonneg_right hmul (by positivity)

end Papers.arxiv_2312_00011

end
