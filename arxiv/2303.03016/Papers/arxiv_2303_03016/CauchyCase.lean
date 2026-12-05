module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viacheslav V. Saenko, "The calculation of
   the probability density of a strictly stable law at large $X$", arXiv:2303.03016,
   https://arxiv.org/abs/2303.03016v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Papers.arxiv_2303_03016.Inversion

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Basic

/-!
# The Cauchy Case (`α = 1`): Closed-Form Density and Convergent Large-`x` Expansion

This module formalizes Appendix Theorem `\ref{theorem:SSL_pdf}` Item 3 and Remark
`\ref{remark:pdf_a1}` of `arXiv:2303.03016` (`pdf_x2inf_eng.tex`), covering the Cauchy
specialization `α = 1`:

1. The generalized Cauchy density formula (`eq:g(x)_a=1`) for `|θ| < 1` and its reduced-angle
   form (`eq:g(x)_a=1_tmp0`) in terms of `φ = π / 2 * (1 + θ)`, together with the degenerate
   endpoint Dirac laws at `θ = ±1`.
2. Schaum's multiple-angle sine expansion (`sin (n + 1) φ`) in terms of `cos φ`.
3. The exact Faà di Bruno / Bell-polynomial `n`-th derivative formula for `(y² + 2 y cos φ + 1)⁻¹`
   and its specialization at `y = 0`.
4. Taylor series expansion around `y = x⁻¹ = 0` matching `stableSeriesPartial 1 θ x N`, and
   convergence of the large-`x` series to `stdStableDensity 1 θ x` on `|x| > 1` for `|θ| < 1`.

## Main declarations

* `Papers.arxiv_2303_03016.stdStableDensity_one_eq`,
  `Papers.arxiv_2303_03016.stdStableDensity_one_eq_sin_cos`: generalized Cauchy density
  formulas (`eq:g(x)_a=1` and `eq:g(x)_a=1_tmp0`).
* `Papers.arxiv_2303_03016.stdStableLaw_one_one`,
  `Papers.arxiv_2303_03016.stdStableLaw_one_neg_one`: degenerate Dirac laws at `θ = ±1`.
* `Papers.arxiv_2303_03016.sin_succ_mul_eq_sum`: Schaum's multiple-angle sine formula.
* `Papers.arxiv_2303_03016.cauchyDenom`, `Papers.arxiv_2303_03016.cauchyDenom_pos`,
  `Papers.arxiv_2303_03016.iteratedDeriv_inv_quad`,
  `Papers.arxiv_2303_03016.iteratedDeriv_inv_quad_zero`: quadratic denominator and exact `n`-th
  derivative formulas.
* `Papers.arxiv_2303_03016.taylorPartial_inv_cauchyDenom_eq_stableSeriesPartial`,
  `Papers.arxiv_2303_03016.hasSum_stableSeriesTerm_one`,
  `Papers.arxiv_2303_03016.tendsto_stableSeriesPartial_one`: Remark `\ref{remark:pdf_a1}`.

## Source correspondence

Formalizes the following items of `arXiv:2303.03016` (`pdf_x2inf_eng.tex`):
* Appendix Theorem `\label{theorem:SSL_pdf}` Item 3 and `\label{eq:g(x)_a=1}`
  (`pdf_x2inf_eng.tex:866-873`)
* Remark `\label{remark:pdf_a1}` and `\label{eq:g(x)_a=1_tmp0}` (`pdf_x2inf_eng.tex:575-690`)

## Formalization Notes

At `pdf_x2inf_eng.tex:663`, the display evaluating the `n`-th derivative of `f(g(y))` writes
`x = 0` for `y = 0` and `(1 - θ)` for `(1 + θ)` in the sine argument; lines `653` and `669-670`
immediately use the intended `(1 + θ)` factor. At `pdf_x2inf_eng.tex:873`, the prose writes
`x ± 1` for the Dirac point-mass locations `±1`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set
open scoped Real Topology

namespace Papers.arxiv_2303_03016

/-! ### Generalized Cauchy density formula and Dirac endpoints (`theorem:SSL_pdf` Item 3) -/

/-- Generalized Cauchy density formula for `α = 1` and `|θ| < 1`:
`g(x, 1, θ) = cos(π θ / 2) / (π (x² - 2 x sin(π θ / 2) + 1))`. -/
theorem stdStableDensity_one_eq {θ : ℝ} (hθ : |θ| < 1) (x : ℝ) :
    stdStableDensity 1 θ x =
      Real.cos (π * θ / 2) / (π * (x ^ 2 - 2 * x * Real.sin (π * θ / 2) + 1)) := by
  have hθ_bounds := abs_lt.mp hθ
  have hcos_pos : 0 < Real.cos (π * θ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  have hsq : (x - Real.sin (π * θ / 2)) ^ 2 + (Real.cos (π * θ / 2)) ^ 2 =
      x ^ 2 - 2 * x * Real.sin (π * θ / 2) + 1 := by
    nlinarith [Real.sin_sq_add_cos_sq (π * θ / 2)]
  rw [stdStableDensity_one_eq_cauchyPDFReal hθ, cauchyPDFReal_def,
    Real.coe_toNNReal _ hcos_pos.le, hsq]
  conv_rhs => rw [div_eq_mul_inv, mul_inv]
  ring

/-- Reduced-angle form of the generalized Cauchy density for `|θ| < 1` and `φ = π / 2 * (1 + θ)`:
`g(x, 1, θ) = sin φ / (π (x² + 2 x cos φ + 1))`. -/
theorem stdStableDensity_one_eq_sin_cos {θ : ℝ} (hθ : |θ| < 1) (x : ℝ) :
    stdStableDensity 1 θ x =
      Real.sin (π / 2 * (1 + θ)) / (π * (x ^ 2 + 2 * x * Real.cos (π / 2 * (1 + θ)) + 1)) := by
  have harg : π / 2 * (1 + θ) = π * θ / 2 + π / 2 := by ring
  rw [stdStableDensity_one_eq hθ x, harg, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
  ring_nf

/-- Degenerate Cauchy endpoint at `θ = 1`: `stdStableLaw 1 1` is the Dirac mass at `1`. -/
theorem stdStableLaw_one_one : stdStableLaw 1 1 = Measure.dirac 1 := by
  rw [stdStableLaw_one_eq_cauchyMeasure (by norm_num)]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Degenerate Cauchy endpoint at `θ = -1`: `stdStableLaw 1 (-1)` is the Dirac mass at `-1`. -/
theorem stdStableLaw_one_neg_one : stdStableLaw 1 (-1) = Measure.dirac (-1) := by
  have harg : π * (-1 : ℝ) / 2 = -(π / 2) := by ring
  rw [stdStableLaw_one_eq_cauchyMeasure (by norm_num), harg, Real.cos_neg, Real.cos_pi_div_two,
    Real.sin_neg, Real.sin_pi_div_two]
  simp

/-! ### Schaum's multiple-angle sine formula -/

private def chebU (n : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n / 2 + 1),
    (-1 : ℝ) ^ k * ((n - k).choose k : ℝ) * (2 * t) ^ (n - 2 * k)

private lemma chebU_eq_sum_of_le (n M : ℕ) (hM : n / 2 + 1 ≤ M) (t : ℝ) :
    chebU n t =
      ∑ k ∈ Finset.range M, (-1 : ℝ) ^ k * ((n - k).choose k : ℝ) * (2 * t) ^ (n - 2 * k) := by
  rw [chebU]
  refine Finset.sum_subset (Finset.range_mono hM) fun k hk hk' ↦ ?_
  simp only [Finset.mem_range, not_lt] at hk hk'
  have hlt : n - k < k := by omega
  simp [Nat.choose_eq_zero_of_lt hlt]

private lemma chebU_zero (t : ℝ) : chebU 0 t = 1 := by
  simp [chebU]

private lemma chebU_one (t : ℝ) : chebU 1 t = 2 * t := by
  simp [chebU]

private lemma chebU_add_two (n : ℕ) (t : ℝ) :
    chebU (n + 2) t = 2 * t * chebU (n + 1) t - chebU n t := by
  rw [chebU_eq_sum_of_le (n + 2) (n + 2) (by omega), Finset.sum_range_succ']
  have hsplit : (∑ j ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (j + 1) * (((n + 2 - (j + 1)).choose (j + 1) : ℝ)) *
        (2 * t) ^ (n + 2 - 2 * (j + 1))) =
      (∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (j + 1) * (((n - j).choose j : ℝ)) * (2 * t) ^ (n - 2 * j)) +
      (∑ j ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (j + 1) * (((n - j).choose (j + 1) : ℝ)) * (2 * t) ^ (n - 2 * j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : n + 2 - (j + 1) = (n - j) + 1 := by omega
    have hsub2 : n + 2 - 2 * (j + 1) = n - 2 * j := by omega
    rw [hsub1, hsub2, Nat.choose_succ_succ]
    push_cast
    ring
  have hsumA : (∑ j ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (j + 1) * (((n - j).choose j : ℝ)) * (2 * t) ^ (n - 2 * j)) =
      -chebU n t := by
    rw [chebU_eq_sum_of_le n (n + 1) (by omega), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [pow_succ]
    ring
  have hsumB : (∑ j ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (j + 1) * (((n - j).choose (j + 1) : ℝ)) * (2 * t) ^ (n - 2 * j)) +
      (2 * t) ^ (n + 2) = 2 * t * chebU (n + 1) t := by
    rw [chebU_eq_sum_of_le (n + 1) (n + 2) (by omega), Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    have h0 : 2 * t * ((-1 : ℝ) ^ 0 * (((n + 1 - 0).choose 0 : ℝ)) * (2 * t) ^ (n + 1 - 2 * 0)) =
        (2 * t) ^ (n + 2) := by
      simp [pow_succ']
    rw [h0]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : n + 1 - (j + 1) = n - j := by omega
    by_cases h2j : 2 * j + 1 ≤ n
    · have hp : n - 2 * j = (n + 1 - 2 * (j + 1)) + 1 := by omega
      rw [hsub, hp, pow_succ']
      ring
    · have hlt : n - j < j + 1 := by omega
      simp [hsub, Nat.choose_eq_zero_of_lt hlt]
  have hbase : (-1 : ℝ) ^ 0 * (((n + 2 - 0).choose 0 : ℝ)) * (2 * t) ^ (n + 2 - 2 * 0) =
      (2 * t) ^ (n + 2) := by
    simp
  rw [hbase, hsplit]
  linarith [hsumA, hsumB]

private lemma sin_succ_mul_eq_sin_mul_chebU (n : ℕ) (φ : ℝ) :
    Real.sin ((n + 1 : ℕ) * φ) = Real.sin φ * chebU n (Real.cos φ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [chebU_zero]
  | one =>
    rw [chebU_one, show ((1 + 1 : ℕ) : ℝ) * φ = 2 * φ by push_cast; ring, Real.sin_two_mul]
    ring
  | more n ih0 ih1 =>
    have hadd : Real.sin ((n + 3 : ℕ) * φ) =
        2 * Real.cos φ * Real.sin ((n + 2 : ℕ) * φ) - Real.sin ((n + 1 : ℕ) * φ) := by
      have h1 : ((n + 3 : ℕ) : ℝ) * φ = ((n + 2 : ℕ) : ℝ) * φ + φ := by push_cast; ring
      have h2 : ((n + 1 : ℕ) : ℝ) * φ = ((n + 2 : ℕ) : ℝ) * φ - φ := by push_cast; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    change Real.sin ((n + 3 : ℕ) * φ) = Real.sin φ * chebU (n + 2) (Real.cos φ)
    rw [hadd, ih1, ih0, chebU_add_two]
    ring

private lemma choose_eq_factorial_div {n k : ℕ} (hk : 2 * k ≤ n) :
    ((n - k).choose k : ℝ) =
      ((n - k).factorial : ℝ) / ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ)) := by
  have hk' : k ≤ n - k := by omega
  have hmul : (n - k).choose k * k.factorial * (n - 2 * k).factorial = (n - k).factorial := by
    simpa only [show n - k - k = n - 2 * k by omega] using
      Nat.choose_mul_factorial_mul_factorial hk'
  have hcast : ((n - k).choose k : ℝ) * (k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ) =
      ((n - k).factorial : ℝ) := by
    exact_mod_cast hmul
  have hden : (k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hden, ← mul_assoc]
  exact hcast

/-- Schaum's multiple-angle sine expansion:
`sin((n + 1) φ) = sin φ ∑_{k=0}^{⌊n/2⌋} (-1)^k ((n - k)! / (k! (n - 2k)!)) (2 cos φ)^(n - 2k)`. -/
theorem sin_succ_mul_eq_sum (n : ℕ) (φ : ℝ) :
    Real.sin ((n + 1 : ℕ) * φ) =
      Real.sin φ * ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : ℝ) ^ k * (((n - k).factorial : ℝ) /
          ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ))) *
          (2 * Real.cos φ) ^ (n - 2 * k) := by
  rw [sin_succ_mul_eq_sin_mul_chebU, chebU]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk2 : 2 * k ≤ n := by
    have := Finset.mem_range.mp hk
    omega
  rw [choose_eq_factorial_div hk2]

/-! ### Quadratic denominator and exact Faà di Bruno `iteratedDeriv` formula -/

/-- The quadratic denominator `y² + 2 y cos φ + 1` occurring in the inverted Cauchy density. -/
def cauchyDenom (φ y : ℝ) : ℝ :=
  y ^ 2 + 2 * y * Real.cos φ + 1

/-- Definitional unfolding of `cauchyDenom`. -/
theorem cauchyDenom_def (φ y : ℝ) :
    cauchyDenom φ y = y ^ 2 + 2 * y * Real.cos φ + 1 := by
  rw [cauchyDenom]

@[simp]
theorem cauchyDenom_zero (φ : ℝ) : cauchyDenom φ 0 = 1 := by
  simp [cauchyDenom]

/-- Sum-of-squares decomposition `cauchyDenom φ y = (y + cos φ)² + sin² φ`. -/
theorem cauchyDenom_eq_add_sq_add_sin_sq (φ y : ℝ) :
    cauchyDenom φ y = (y + Real.cos φ) ^ 2 + (Real.sin φ) ^ 2 := by
  rw [cauchyDenom_def]
  nlinarith [Real.sin_sq_add_cos_sq φ]

/-- `cauchyDenom φ y` is strictly positive whenever `0 < sin φ`. -/
theorem cauchyDenom_pos {φ : ℝ} (hφ : 0 < Real.sin φ) (y : ℝ) :
    0 < cauchyDenom φ y := by
  rw [cauchyDenom_eq_add_sq_add_sin_sq]
  positivity

/-- `cauchyDenom φ y` is strictly positive whenever `sin φ ≠ 0`. -/
theorem cauchyDenom_pos_of_sin_ne_zero {φ : ℝ} (hφ : Real.sin φ ≠ 0) (y : ℝ) :
    0 < cauchyDenom φ y := by
  rw [cauchyDenom_eq_add_sq_add_sin_sq]
  have hsq : 0 < (Real.sin φ) ^ 2 := sq_pos_of_ne_zero hφ
  linarith [sq_nonneg (y + Real.cos φ)]

private lemma sin_pi_div_two_mul_one_add_pos {θ : ℝ} (hθ : |θ| < 1) :
    0 < Real.sin (π / 2 * (1 + θ)) := by
  have hlt := abs_lt.mp hθ
  exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [pi_pos]) (by nlinarith [pi_pos])

private lemma hasDerivAt_cauchyDenom (φ y : ℝ) :
    HasDerivAt (cauchyDenom φ) (2 * y + 2 * Real.cos φ) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
    simpa [pow_one] using hasDerivAt_pow 2 y
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * Real.cos φ * t) (2 * Real.cos φ) y := by
    simpa using (hasDerivAt_id y).const_mul (2 * Real.cos φ)
  have hfn : cauchyDenom φ = fun t : ℝ ↦ t ^ 2 + 2 * Real.cos φ * t + 1 := by
    ext t
    rw [cauchyDenom_def]
    ring
  rw [hfn]
  simpa using (h1.fun_add h2).fun_add (hasDerivAt_const y (1 : ℝ))

private lemma choose_deriv_comb (n m : ℕ) (hm : 1 ≤ m) :
    (n + 1 - m).choose (m - 1) * (2 * (n + 2 - 2 * m)) + (n - m).choose m * (n - m + 1) =
      (n + 1 - m).choose m * (n + 1) := by
  by_cases h2m : 2 * m ≤ n + 1
  · have hm_sub : m - 1 + 1 = m := Nat.sub_add_cancel hm
    have h1 : (n + 1 - m).choose m * m = (n + 1 - m).choose (m - 1) * (n + 2 - 2 * m) := by
      have h := Nat.choose_succ_right_eq (n + 1 - m) (m - 1)
      rw [hm_sub, show n + 1 - m - (m - 1) = n + 2 - 2 * m by omega] at h
      exact h
    have h2 : (n - m).choose m * (n - m + 1) = (n + 1 - m).choose m * (n + 1 - 2 * m) := by
      by_cases h2mn : 2 * m ≤ n
      · have h := Nat.choose_mul_succ_eq (n - m) m
        have ha : n - m + 1 = n + 1 - m := by omega
        rw [ha, show n + 1 - m - m = n + 1 - 2 * m by omega] at h
        rw [ha]
        exact h
      · have hlt : n - m < m := by omega
        have heq : n + 1 - 2 * m = 0 := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, heq, Nat.zero_mul, Nat.mul_zero]
    rw [h2, show (n + 1 - m).choose (m - 1) * (2 * (n + 2 - 2 * m)) =
        2 * ((n + 1 - m).choose (m - 1) * (n + 2 - 2 * m)) by ring, ← h1]
    have hsum : 2 * ((n + 1 - m).choose m * m) + (n + 1 - m).choose m * (n + 1 - 2 * m) =
        (n + 1 - m).choose m * (2 * m + (n + 1 - 2 * m)) := by ring
    rw [hsum, show 2 * m + (n + 1 - 2 * m) = n + 1 by omega]
  · have hlt1 : n + 1 - m < m := by omega
    have hlt2 : n - m < m := by omega
    have hzero : n + 2 - 2 * m = 0 := by omega
    simp [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2, hzero]

private def invQuadDerivTerm (φ : ℝ) (n k : ℕ) (y : ℝ) : ℝ :=
  (-1 : ℝ) ^ (n - k) * (n.factorial : ℝ) * ((n - k).choose k : ℝ) *
    (2 * y + 2 * Real.cos φ) ^ (n - 2 * k) / (cauchyDenom φ y) ^ (n - k + 1)

private def invQuadDerivSum (φ : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n / 2 + 1), invQuadDerivTerm φ n k y

private lemma invQuadDerivTerm_eq_zero_of_gt {φ : ℝ} {n k : ℕ} (hk : n < 2 * k) (y : ℝ) :
    invQuadDerivTerm φ n k y = 0 := by
  have hlt : n - k < k := by omega
  simp [invQuadDerivTerm, Nat.choose_eq_zero_of_lt hlt]

private lemma hasDerivAt_inv_cauchyDenom_pow {φ y : ℝ} (hc : cauchyDenom φ y ≠ 0) (b : ℕ) :
    HasDerivAt (fun t : ℝ ↦ ((cauchyDenom φ t) ^ (b + 1))⁻¹)
      (-((b + 1 : ℕ) : ℝ) * (2 * y + 2 * Real.cos φ) / (cauchyDenom φ y) ^ (b + 2)) y := by
  have hpow : HasDerivAt (fun t : ℝ ↦ (cauchyDenom φ t) ^ (b + 1))
      (((b + 1 : ℕ) : ℝ) * (cauchyDenom φ y) ^ b * (2 * y + 2 * Real.cos φ)) y := by
    simpa [Nat.add_sub_cancel] using (hasDerivAt_cauchyDenom φ y).fun_pow (b + 1)
  have hinv := hpow.fun_inv (pow_ne_zero (b + 1) hc)
  convert hinv using 1
  field_simp [hc]
  ring

private lemma hasDerivAt_invQuadDerivTerm {φ y : ℝ} (hc : cauchyDenom φ y ≠ 0) (n k : ℕ) :
    HasDerivAt (invQuadDerivTerm φ n k)
      ((if 2 * (k + 1) ≤ n + 1 then
          (-1 : ℝ) ^ (n + 1 - (k + 1)) * (n.factorial : ℝ) *
            (((n - k).choose k * (2 * (n - 2 * k)) : ℕ) : ℝ) *
            (2 * y + 2 * Real.cos φ) ^ (n + 1 - 2 * (k + 1)) /
            (cauchyDenom φ y) ^ (n + 1 - (k + 1) + 1)
        else 0) +
        (-1 : ℝ) ^ (n + 1 - k) * (n.factorial : ℝ) *
          (((n - k).choose k * (n - k + 1) : ℕ) : ℝ) *
          (2 * y + 2 * Real.cos φ) ^ (n + 1 - 2 * k) /
          (cauchyDenom φ y) ^ (n + 1 - k + 1)) y := by
  by_cases h2k : 2 * k ≤ n
  · have hu : HasDerivAt (fun t : ℝ ↦ 2 * t + 2 * Real.cos φ) 2 y := by
      simpa using ((hasDerivAt_id y).const_mul (2 : ℝ)).fun_add
        (hasDerivAt_const y (2 * Real.cos φ))
    have hupow : HasDerivAt (fun t : ℝ ↦ (2 * t + 2 * Real.cos φ) ^ (n - 2 * k))
        (((n - 2 * k : ℕ) : ℝ) * (2 * y + 2 * Real.cos φ) ^ (n - 2 * k - 1) * 2) y :=
      hu.pow (n - 2 * k)
    have hvpow := hasDerivAt_inv_cauchyDenom_pow hc (n - k)
    have hprod := (hupow.fun_mul hvpow).const_mul
      ((-1 : ℝ) ^ (n - k) * (n.factorial : ℝ) * ((n - k).choose k : ℝ))
    have hfun : (fun t : ℝ ↦ (-1 : ℝ) ^ (n - k) * (n.factorial : ℝ) * ((n - k).choose k : ℝ) *
        ((2 * t + 2 * Real.cos φ) ^ (n - 2 * k) * ((cauchyDenom φ t) ^ (n - k + 1))⁻¹)) =
        invQuadDerivTerm φ n k := by
      ext t
      simp [invQuadDerivTerm, div_eq_mul_inv, mul_assoc]
    rw [hfun] at hprod
    convert hprod using 1
    have hsign : (-1 : ℝ) ^ (n + 1 - k) = -(-1 : ℝ) ^ (n - k) := by
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    by_cases h2k1 : 2 * (k + 1) ≤ n + 1
    · have hsub1 : n - 2 * k - 1 = n + 1 - 2 * (k + 1) := by omega
      have hsub2 : n - k = n + 1 - (k + 1) := by omega
      have hsub3 : n - 2 * k + 1 = n + 1 - 2 * k := by omega
      have hsub4 : n - k + 2 = n + 1 - k + 1 := by omega
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2k1 h), hsign, hsub1, hsub4, hsub2]
      push_cast
      rw [← hsub3, pow_succ]
      ring
    · have hsub3 : n - 2 * k = 0 := by omega
      have hsub3' : n + 1 - 2 * k = 1 := by omega
      have hsub4 : n - k + 2 = n + 1 - k + 1 := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2k1), hsign, hsub3, hsub3', hsub4]
      push_cast
      ring
  · have hlt : n - k < k := by omega
    have h2k1 : ¬ 2 * (k + 1) ≤ n + 1 := by omega
    have hzero : invQuadDerivTerm φ n k = fun _ ↦ 0 := by
      ext t
      exact invQuadDerivTerm_eq_zero_of_gt (by omega) t
    rw [hzero, ite_eq_right_iff.mpr (fun h ↦ absurd h h2k1), Nat.choose_eq_zero_of_lt hlt]
    simpa using hasDerivAt_const y (0 : ℝ)

private lemma hasDerivAt_invQuadDerivSum {φ y : ℝ} (hc : cauchyDenom φ y ≠ 0) (n : ℕ) :
    HasDerivAt (invQuadDerivSum φ n) (invQuadDerivSum φ (n + 1) y) y := by
  have hsum : HasDerivAt (invQuadDerivSum φ n)
      (∑ k ∈ Finset.range (n / 2 + 1),
        ((if 2 * (k + 1) ≤ n + 1 then
            (-1 : ℝ) ^ (n + 1 - (k + 1)) * (n.factorial : ℝ) *
              (((n - k).choose k * (2 * (n - 2 * k)) : ℕ) : ℝ) *
              (2 * y + 2 * Real.cos φ) ^ (n + 1 - 2 * (k + 1)) /
              (cauchyDenom φ y) ^ (n + 1 - (k + 1) + 1)
          else 0) +
          (-1 : ℝ) ^ (n + 1 - k) * (n.factorial : ℝ) *
            (((n - k).choose k * (n - k + 1) : ℕ) : ℝ) *
            (2 * y + 2 * Real.cos φ) ^ (n + 1 - 2 * k) /
            (cauchyDenom φ y) ^ (n + 1 - k + 1))) y := by
    exact HasDerivAt.fun_sum (u := Finset.range (n / 2 + 1))
      fun k _ ↦ hasDerivAt_invQuadDerivTerm hc n k
  refine hsum.congr_deriv ?_
  rw [Finset.sum_add_distrib]
  let fA : ℕ → ℝ := fun m ↦
    if m = 0 then 0
    else if 2 * m ≤ n + 1 then
      (-1 : ℝ) ^ (n + 1 - m) * (n.factorial : ℝ) *
        (((n + 1 - m).choose (m - 1) * (2 * (n + 2 - 2 * m)) : ℕ) : ℝ) *
        (2 * y + 2 * Real.cos φ) ^ (n + 1 - 2 * m) /
        (cauchyDenom φ y) ^ (n + 1 - m + 1)
    else 0
  let fB : ℕ → ℝ := fun m ↦
    (-1 : ℝ) ^ (n + 1 - m) * (n.factorial : ℝ) *
      (((n - m).choose m * (n - m + 1) : ℕ) : ℝ) *
      (2 * y + 2 * Real.cos φ) ^ (n + 1 - 2 * m) /
      (cauchyDenom φ y) ^ (n + 1 - m + 1)
  have hA1 : (∑ k ∈ Finset.range (n / 2 + 1),
      if 2 * (k + 1) ≤ n + 1 then
        (-1 : ℝ) ^ (n + 1 - (k + 1)) * (n.factorial : ℝ) *
          (((n - k).choose k * (2 * (n - 2 * k)) : ℕ) : ℝ) *
          (2 * y + 2 * Real.cos φ) ^ (n + 1 - 2 * (k + 1)) /
          (cauchyDenom φ y) ^ (n + 1 - (k + 1) + 1)
      else 0) = ∑ m ∈ Finset.range ((n + 1) / 2 + 1), fA m := by
    have hshift : (∑ m ∈ Finset.range ((n + 1) / 2 + 1), fA m) =
        ∑ k ∈ Finset.range ((n + 1) / 2), fA (k + 1) := by
      rw [Finset.sum_range_succ']
      simp [fA]
    rw [hshift]
    have hsub : Finset.range ((n + 1) / 2) ⊆ Finset.range (n / 2 + 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [fA, show n + 1 - (k + 1) = n - k by omega,
        show n + 2 - 2 * (k + 1) = n - 2 * k by omega]
    · intro k hk hk'
      simp only [Finset.mem_range, not_lt] at hk hk'
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  have hB1 : (∑ k ∈ Finset.range (n / 2 + 1), fB k) =
      ∑ m ∈ Finset.range ((n + 1) / 2 + 1), fB m := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun m _ hm ↦ ?_
    simp only [Finset.mem_range, not_lt] at hm
    have hlt : n - m < m := by omega
    simp [fB, Nat.choose_eq_zero_of_lt hlt]
  rw [hA1]
  change _ + ∑ k ∈ Finset.range (n / 2 + 1), fB k = _
  rw [hB1, ← Finset.sum_add_distrib, invQuadDerivSum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_lt : m < (n + 1) / 2 + 1 := Finset.mem_range.mp hm
  rcases m with _ | m
  · simp [fA, fB, invQuadDerivTerm, Nat.factorial_succ]
    ring
  · have h2m : 2 * (m + 1) ≤ n + 1 := by omega
    have hcombR : (((n + 1 - (m + 1)).choose m * (2 * (n + 2 - 2 * (m + 1))) : ℕ) : ℝ) +
        (((n - (m + 1)).choose (m + 1) * (n - (m + 1) + 1) : ℕ) : ℝ) =
        (((n + 1 - (m + 1)).choose (m + 1) * (n + 1) : ℕ) : ℝ) := by
      exact_mod_cast choose_deriv_comb n (m + 1) (by omega)
    simp only [fA, fB, invQuadDerivTerm, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      h2m, Nat.add_sub_cancel]
    calc
      (-1 : ℝ) ^ (n + 1 - (m + 1)) * (n.factorial : ℝ) *
          (((n + 1 - (m + 1)).choose m * (2 * (n + 2 - 2 * (m + 1))) : ℕ) : ℝ) *
          (2 * y + 2 * Real.cos φ) ^ (n + 1 - 2 * (m + 1)) /
          (cauchyDenom φ y) ^ (n + 1 - (m + 1) + 1) +
        (-1 : ℝ) ^ (n + 1 - (m + 1)) * (n.factorial : ℝ) *
          (((n - (m + 1)).choose (m + 1) * (n - (m + 1) + 1) : ℕ) : ℝ) *
          (2 * y + 2 * Real.cos φ) ^ (n + 1 - 2 * (m + 1)) /
          (cauchyDenom φ y) ^ (n + 1 - (m + 1) + 1)
        = (-1 : ℝ) ^ (n + 1 - (m + 1)) * (n.factorial : ℝ) *
            ((((n + 1 - (m + 1)).choose m * (2 * (n + 2 - 2 * (m + 1))) : ℕ) : ℝ) +
              (((n - (m + 1)).choose (m + 1) * (n - (m + 1) + 1) : ℕ) : ℝ)) *
            (2 * y + 2 * Real.cos φ) ^ (n + 1 - 2 * (m + 1)) /
            (cauchyDenom φ y) ^ (n + 1 - (m + 1) + 1) := by ring
      _ = (-1 : ℝ) ^ (n + 1 - (m + 1)) * ((n + 1).factorial : ℝ) *
            ((n + 1 - (m + 1)).choose (m + 1) : ℝ) *
            (2 * y + 2 * Real.cos φ) ^ (n + 1 - 2 * (m + 1)) /
            (cauchyDenom φ y) ^ (n + 1 - (m + 1) + 1) := by
          rw [hcombR, Nat.factorial_succ]; push_cast; ring

private lemma iteratedDeriv_inv_quad_aux (φ : ℝ) (n : ℕ) :
    ∀ y : ℝ, cauchyDenom φ y ≠ 0 →
      iteratedDeriv n (fun t ↦ (cauchyDenom φ t)⁻¹) y = invQuadDerivSum φ n y := by
  induction n with
  | zero =>
    intro y _
    simp [invQuadDerivSum, invQuadDerivTerm]
  | succ n ih =>
    intro y hy
    have hcont : Continuous (cauchyDenom φ) := by
      rw [show cauchyDenom φ = fun t ↦ t ^ 2 + 2 * t * Real.cos φ + 1 from
        funext (cauchyDenom_def φ)]
      fun_prop
    have hev : ∀ᶠ t in 𝓝 y, iteratedDeriv n (fun s ↦ (cauchyDenom φ s)⁻¹) t =
        invQuadDerivSum φ n t := by
      filter_upwards [hcont.continuousAt.eventually_ne hy] with t ht
      exact ih t ht
    rw [iteratedDeriv_succ, Filter.EventuallyEq.deriv_eq hev,
      (hasDerivAt_invQuadDerivSum hy n).deriv]

/-- Exact Faà di Bruno / Bell-polynomial `n`-th derivative formula: for any `φ, y : ℝ` with
`cauchyDenom φ y ≠ 0` (in particular whenever `0 < sin φ`),
`iteratedDeriv n (fun t ↦ (y² + 2 y cos φ + 1)⁻¹) y` equals the finite sum over
`k = 0, …, ⌊n/2⌋`. -/
theorem iteratedDeriv_inv_quad {φ y : ℝ} (hc : cauchyDenom φ y ≠ 0) (n : ℕ) :
    iteratedDeriv n (fun t ↦ (cauchyDenom φ t)⁻¹) y =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : ℝ) ^ (n - k) * (n.factorial : ℝ) * ((n - k).factorial : ℝ) /
          ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ)) *
          (2 * y + 2 * Real.cos φ) ^ (n - 2 * k) / (cauchyDenom φ y) ^ (n - k + 1) := by
  rw [iteratedDeriv_inv_quad_aux φ n y hc, invQuadDerivSum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk2 : 2 * k ≤ n := by
    have := Finset.mem_range.mp hk
    omega
  rw [invQuadDerivTerm, choose_eq_factorial_div hk2]
  ring

/-- Variant of `iteratedDeriv_inv_quad` assuming `0 < sin φ`. -/
theorem iteratedDeriv_inv_quad_of_sin_pos {φ : ℝ} (hφ : 0 < Real.sin φ) (n : ℕ) (y : ℝ) :
    iteratedDeriv n (fun t ↦ (cauchyDenom φ t)⁻¹) y =
      ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : ℝ) ^ (n - k) * (n.factorial : ℝ) * ((n - k).factorial : ℝ) /
          ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ)) *
          (2 * y + 2 * Real.cos φ) ^ (n - 2 * k) / (cauchyDenom φ y) ^ (n - k + 1) :=
  iteratedDeriv_inv_quad (cauchyDenom_pos hφ y).ne' n

/-- Exact `n`-th derivative of `(cauchyDenom φ t)⁻¹` at `t = 0`: for `sin φ ≠ 0`,
`iteratedDeriv n (fun t ↦ (cauchyDenom φ t)⁻¹) 0 = (-1)^n n! sin((n + 1) φ) / sin φ`. -/
theorem iteratedDeriv_inv_quad_zero {φ : ℝ} (hφ : Real.sin φ ≠ 0) (n : ℕ) :
    iteratedDeriv n (fun t ↦ (cauchyDenom φ t)⁻¹) 0 =
      (-1 : ℝ) ^ n * (n.factorial : ℝ) * Real.sin ((n + 1 : ℕ) * φ) / Real.sin φ := by
  rw [iteratedDeriv_inv_quad (by simp) n, sin_succ_mul_eq_sum]
  simp only [cauchyDenom_zero, one_pow, div_one, mul_zero, zero_add]
  have hsum : (∑ k ∈ Finset.range (n / 2 + 1),
      (-1 : ℝ) ^ (n - k) * (n.factorial : ℝ) * ((n - k).factorial : ℝ) /
        ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ)) * (2 * Real.cos φ) ^ (n - 2 * k)) =
      (-1 : ℝ) ^ n * (n.factorial : ℝ) * ∑ k ∈ Finset.range (n / 2 + 1),
        (-1 : ℝ) ^ k * (((n - k).factorial : ℝ) /
          ((k.factorial : ℝ) * ((n - 2 * k).factorial : ℝ))) *
          (2 * Real.cos φ) ^ (n - 2 * k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := by
      have := Finset.mem_range.mp hk
      omega
    have hsign : (-1 : ℝ) ^ (n - k) = (-1 : ℝ) ^ n * (-1 : ℝ) ^ k := by
      have h1 : (-1 : ℝ) ^ n = (-1 : ℝ) ^ (n - k) * (-1 : ℝ) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      rw [h1, mul_assoc, ← pow_two, ← pow_mul, mul_comm k 2, pow_mul]
      simp
    rw [hsign]
    ring
  rw [hsum]
  field_simp [hφ]

/-! ### Taylor expansion and Remark `\ref{remark:pdf_a1}` convergence (`|x| > 1`) -/

private lemma exp_mul_I_eq (α : ℝ) :
    Complex.exp (I * (α : ℂ)) = (Real.cos α : ℂ) + (Real.sin α : ℂ) * I := by
  rw [mul_comm, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma exp_neg_mul_I_eq (α : ℝ) :
    Complex.exp (-(I * (α : ℂ))) = (Real.cos α : ℂ) - (Real.sin α : ℂ) * I := by
  have h : -(I * (α : ℂ)) = ((-α : ℝ) : ℂ) * I := by push_cast; ring
  rw [h, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg]
  ring

/-- The Taylor series of `(y² + 2 y cos φ + 1)⁻¹` at `y = 0` converges to `(cauchyDenom φ y)⁻¹`
for every `|y| < 1` and `sin φ ≠ 0`. -/
theorem hasSum_taylor_inv_cauchyDenom {φ y : ℝ} (hφ : Real.sin φ ≠ 0) (hy : |y| < 1) :
    HasSum
      (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * iteratedDeriv n (fun t ↦ (cauchyDenom φ t)⁻¹) 0 * y ^ n)
      (cauchyDenom φ y)⁻¹ := by
  let wp : ℂ := Complex.exp (I * (φ : ℂ))
  let wm : ℂ := Complex.exp (-(I * (φ : ℂ)))
  have hwp_norm : ‖wp‖ = 1 := by
    rw [show wp = Complex.exp ((φ : ℂ) * I) by simp [wp, mul_comm],
      Complex.norm_exp_ofReal_mul_I]
  have hwm_norm : ‖wm‖ = 1 := by
    rw [show wm = Complex.exp (((-φ : ℝ) : ℂ) * I) by simp [wm]; ring_nf,
      Complex.norm_exp_ofReal_mul_I]
  have hz1 : ‖-((y : ℂ) * wp)‖ < 1 := by
    simpa [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, hwp_norm] using hy
  have hz2 : ‖-((y : ℂ) * wm)‖ < 1 := by
    simpa [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, hwm_norm] using hy
  have hdiv := ((hasSum_geometric_of_norm_lt_one hz1).mul_left wp).sub
    ((hasSum_geometric_of_norm_lt_one hz2).mul_left wm)
    |>.mul_left (2 * I * (Real.sin φ : ℂ))⁻¹
  have hc : (2 * I * (Real.sin φ : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (Complex.ofReal_ne_zero.mpr hφ)
  have hwpm : wp * wm = 1 := by simp [wp, wm, ← Complex.exp_add]
  have hwadd : wp + wm = 2 * (Real.cos φ : ℂ) := by
    simp only [wp, wm, exp_mul_I_eq, exp_neg_mul_I_eq]; ring
  have hwsub : wp - wm = 2 * I * (Real.sin φ : ℂ) := by
    simp only [wp, wm, exp_mul_I_eq, exp_neg_mul_I_eq]; ring
  have hd1 : (1 + (y : ℂ) * wp) ≠ 0 := by
    rw [← sub_neg_eq_add]
    intro heq
    rw [sub_eq_zero] at heq
    have hnorm : ‖-((y : ℂ) * wp)‖ = 1 := by rw [← heq]; simp
    linarith [hz1, hnorm]
  have hd2 : (1 + (y : ℂ) * wm) ≠ 0 := by
    rw [← sub_neg_eq_add]
    intro heq
    rw [sub_eq_zero] at heq
    have hnorm : ‖-((y : ℂ) * wm)‖ = 1 := by rw [← heq]; simp
    linarith [hz2, hnorm]
  have hden_eq : (1 + (y : ℂ) * wp) * (1 + (y : ℂ) * wm) = ((cauchyDenom φ y : ℝ) : ℂ) := by
    calc
      (1 + (y : ℂ) * wp) * (1 + (y : ℂ) * wm)
        = (y : ℂ) ^ 2 * (wp * wm) + (y : ℂ) * (wp + wm) + 1 := by ring
      _ = (y : ℂ) ^ 2 + 2 * (y : ℂ) * (Real.cos φ : ℂ) + 1 := by rw [hwpm, hwadd]; ring
      _ = ((cauchyDenom φ y : ℝ) : ℂ) := by rw [cauchyDenom_def]; push_cast; ring
  have hlim : (2 * I * (Real.sin φ : ℂ))⁻¹ *
      (wp * (1 - -((y : ℂ) * wp))⁻¹ - wm * (1 - -((y : ℂ) * wm))⁻¹) =
      (((cauchyDenom φ y)⁻¹ : ℝ) : ℂ) := by
    have hfrac : wp * (1 + (y : ℂ) * wp)⁻¹ - wm * (1 + (y : ℂ) * wm)⁻¹ =
        (wp - wm) / ((1 + (y : ℂ) * wp) * (1 + (y : ℂ) * wm)) := by
      rw [← div_eq_mul_inv, ← div_eq_mul_inv, div_sub_div _ _ hd1 hd2]
      congr 1; ring
    rw [sub_neg_eq_add, sub_neg_eq_add, hfrac, hwsub, hden_eq,
      div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hc, one_mul, Complex.ofReal_inv]
  have hterm : ∀ n : ℕ,
      (2 * I * (Real.sin φ : ℂ))⁻¹ *
          (wp * (-((y : ℂ) * wp)) ^ n - wm * (-((y : ℂ) * wm)) ^ n) =
        (((n.factorial : ℝ)⁻¹ * iteratedDeriv n (fun t ↦ (cauchyDenom φ t)⁻¹) 0 * y ^ n :
          ℝ) : ℂ) := by
    intro n
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    have hfacC : ((n.factorial : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hfac
    have hφC : (Real.sin φ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ
    rw [iteratedDeriv_inv_quad_zero hφ n]
    have hpowp : wp ^ (n + 1) = Complex.exp (I * (((n + 1 : ℕ) * φ : ℝ) : ℂ)) := by
      simp only [wp, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hpowm : wm ^ (n + 1) = Complex.exp (-(I * (((n + 1 : ℕ) * φ : ℝ) : ℂ))) := by
      simp only [wm, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hdiff : wp ^ (n + 1) - wm ^ (n + 1) =
        2 * I * (Real.sin ((n + 1 : ℕ) * φ) : ℂ) := by
      rw [hpowp, hpowm, exp_mul_I_eq, exp_neg_mul_I_eq]; ring
    have halg : wp * (-((y : ℂ) * wp)) ^ n - wm * (-((y : ℂ) * wm)) ^ n =
        (-1 : ℂ) ^ n * (wp ^ (n + 1) - wm ^ (n + 1)) * (y : ℂ) ^ n := by
      rw [neg_eq_neg_one_mul ((y : ℂ) * wp), neg_eq_neg_one_mul ((y : ℂ) * wm),
        mul_pow, mul_pow, mul_pow, mul_pow]
      simp only [pow_succ']
      ring
    rw [halg, hdiff]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
      Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one]
    field_simp [hfacC, hφC, hc]
  have hcast : HasSum (fun n : ℕ ↦ (((n.factorial : ℝ)⁻¹ *
      iteratedDeriv n (fun t ↦ (cauchyDenom φ t)⁻¹) 0 * y ^ n : ℝ) : ℂ))
      (((cauchyDenom φ y)⁻¹ : ℝ) : ℂ) := by
    simpa only [hterm, hlim] using hdiv
  simpa only [Complex.reCLM_apply, Complex.ofReal_re] using Complex.reCLM.hasSum hcast

private lemma inv_cauchyDenom_term_eq_stableSeriesTerm {θ x : ℝ} (hθ : |θ| < 1) (hx : 0 < x)
    (n : ℕ) :
    (Real.sin (π / 2 * (1 + θ)) / π) * x ^ (-2 : ℤ) *
        ((n.factorial : ℝ)⁻¹ *
          iteratedDeriv n (fun t ↦ (cauchyDenom (π / 2 * (1 + θ)) t)⁻¹) 0 * (x⁻¹) ^ n) =
      π⁻¹ * stableSeriesTerm 1 θ x (n + 1) := by
  have hsin := sin_pi_div_two_mul_one_add_pos hθ
  have hfac : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
  rw [iteratedDeriv_inv_quad_zero hsin.ne' n, stableSeriesTerm_def]
  have hγ : Real.Gamma (1 * ((n + 1 : ℕ) : ℝ) + 1) = ((n + 1).factorial : ℝ) := by
    rw [one_mul]; exact Real.Gamma_nat_eq_factorial (n + 1)
  have hpow : x ^ (-(1 * ((n + 1 : ℕ) : ℝ) + 1)) = x ^ (-2 : ℤ) * (x⁻¹) ^ n := by
    rw [show -(1 * ((n + 1 : ℕ) : ℝ) + 1) = -((n + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg hx.le, Real.rpow_natCast, ← inv_pow,
      show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, ← inv_pow,
      show n + 2 = 2 + n by omega, pow_add]
  have hsin_eq : Real.sin (π / 2 * 1 * ((n + 1 : ℕ) : ℝ) * (1 + θ)) =
      Real.sin ((n + 1 : ℕ) * (π / 2 * (1 + θ))) := by congr 1; ring
  have hneg : (-1 : ℝ) ^ (n + 1 + 1) = (-1 : ℝ) ^ n := by rw [pow_succ, pow_succ]; ring
  rw [hγ, hpow, hsin_eq, hneg]
  generalize π / 2 * (1 + θ) = φ at hsin ⊢
  field_simp [hsin.ne', hfac]

/-- The `(N - 1)`-st Taylor partial sum of `(cauchyDenom φ y)⁻¹` at `y = 0` evaluated at
`y = x⁻¹` matches `stableSeriesPartial 1 θ x (N + 1)`. -/
theorem taylorPartial_inv_cauchyDenom_eq_stableSeriesPartial_succ
    {θ x : ℝ} (hθ : |θ| < 1) (hx : 0 < x) (N : ℕ) :
    (Real.sin (π / 2 * (1 + θ)) / π) * x ^ (-2 : ℤ) *
      ∑ n ∈ Finset.range N, (n.factorial : ℝ)⁻¹ *
        iteratedDeriv n (fun t ↦ (cauchyDenom (π / 2 * (1 + θ)) t)⁻¹) 0 * (x⁻¹) ^ n =
      stableSeriesPartial 1 θ x (N + 1) := by
  rw [Finset.mul_sum, stableSeriesPartial_def, Finset.mul_sum, Finset.sum_range_succ',
    stableSeriesTerm_zero, mul_zero, add_zero]
  exact Finset.sum_congr rfl fun n _ ↦ inv_cauchyDenom_term_eq_stableSeriesTerm hθ hx n

/-- Matching the `y = x⁻¹` Taylor partial sum at `0` with `stableSeriesPartial 1 θ x N` for
every `N : ℕ`. -/
theorem taylorPartial_inv_cauchyDenom_eq_stableSeriesPartial
    {θ x : ℝ} (hθ : |θ| < 1) (hx : 0 < x) (N : ℕ) :
    (Real.sin (π / 2 * (1 + θ)) / π) * x ^ (-2 : ℤ) *
      ∑ n ∈ Finset.range (N - 1), (n.factorial : ℝ)⁻¹ *
        iteratedDeriv n (fun t ↦ (cauchyDenom (π / 2 * (1 + θ)) t)⁻¹) 0 * (x⁻¹) ^ n =
      stableSeriesPartial 1 θ x N := by
  cases N with
  | zero => simp
  | succ N =>
    simpa only [Nat.add_sub_cancel] using
      taylorPartial_inv_cauchyDenom_eq_stableSeriesPartial_succ hθ hx N

private lemma hasSum_stableSeriesTerm_one_pos {θ x : ℝ} (hθ : |θ| < 1) (hx : 1 < x) :
    HasSum (fun n ↦ π⁻¹ * stableSeriesTerm 1 θ x n) (stdStableDensity 1 θ x) := by
  have hxpos : 0 < x := zero_lt_one.trans hx
  have hy : |x⁻¹| < 1 := by rw [abs_of_pos (inv_pos.mpr hxpos)]; exact inv_lt_one_of_one_lt₀ hx
  have hsin := sin_pi_div_two_mul_one_add_pos hθ
  have hs := (hasSum_taylor_inv_cauchyDenom hsin.ne' hy).mul_left
    ((Real.sin (π / 2 * (1 + θ)) / π) * x ^ (-2 : ℤ))
  have hlim : (Real.sin (π / 2 * (1 + θ)) / π) * x ^ (-2 : ℤ) *
      (cauchyDenom (π / 2 * (1 + θ)) x⁻¹)⁻¹ = stdStableDensity 1 θ x := by
    rw [stdStableDensity_one_eq_sin_cos hθ x, cauchyDenom_def,
      show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
    field_simp [hxpos.ne']
    ring
  rw [hlim] at hs
  have hs' : HasSum (fun n ↦ π⁻¹ * stableSeriesTerm 1 θ x (n + 1)) (stdStableDensity 1 θ x) :=
    hs.congr_fun fun n ↦ (inv_cauchyDenom_term_eq_stableSeriesTerm hθ hxpos n).symm
  rw [← hasSum_nat_add_iff' (k := 1)]
  simpa [stableSeriesTerm_zero] using hs'

/-- Infinite series representation of the generalized Cauchy density on `|x| > 1`: for any
`|θ| < 1` and `|x| > 1`, `π⁻¹ * stableSeriesTerm 1 (thetaStar θ x) |x| n` is summable to
`stdStableDensity 1 θ x`. -/
theorem hasSum_stableSeriesTerm_one {θ x : ℝ} (hθ : |θ| < 1) (hx : 1 < |x|) :
    HasSum (fun n ↦ π⁻¹ * stableSeriesTerm 1 (thetaStar θ x) |x| n) (stdStableDensity 1 θ x) := by
  have hxne : x ≠ 0 := by intro h; rw [h, abs_zero] at hx; linarith
  rcases lt_or_gt_of_ne hxne with hxneg | hxpos
  · have hadm : IsAdmissible 1 θ :=
      (isAdmissible_iff 1 θ).mpr ⟨by norm_num, by norm_num, by norm_num; exact hθ.le⟩
    have hθ' : |-θ| < 1 := by simpa only [abs_neg] using hθ
    have hx' : 1 < -x := by simpa only [abs_of_neg hxneg] using hx
    have hs := hasSum_stableSeriesTerm_one_pos hθ' hx'
    have hdens : stdStableDensity 1 (-θ) (-x) = stdStableDensity 1 θ x := by
      rw [stdStableDensity_neg_arg hadm.neg_theta x, neg_neg]
    simpa only [thetaStar_of_neg hxneg, abs_of_neg hxneg, hdens] using hs
  · simpa only [thetaStar_of_pos hxpos, abs_of_pos hxpos] using
      hasSum_stableSeriesTerm_one_pos hθ (by simpa only [abs_of_pos hxpos] using hx)

/-- Partial-sum convergence of the large-`x` series for `α = 1` on `|x| > 1`: for `|θ| < 1`
and `|x| > 1`, `stableSeriesPartial 1 (thetaStar θ x) |x| N` converges to
`stdStableDensity 1 θ x` as `N → ∞`. -/
theorem tendsto_stableSeriesPartial_one {θ x : ℝ} (hθ : |θ| < 1) (hx : 1 < |x|) :
    Tendsto (fun N ↦ stableSeriesPartial 1 (thetaStar θ x) |x| N) atTop
      (𝓝 (stdStableDensity 1 θ x)) := by
  have h := (hasSum_stableSeriesTerm_one hθ hx).tendsto_sum_nat
  simpa only [stableSeriesPartial_def, Finset.mul_sum] using h

end Papers.arxiv_2303_03016

end
