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
public import TauCeti.Probability.Distributions.Gamma.Quantile

import PaperLib.Probability.Distributions.GammaMedian.ChenRubin
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# Iterative Recursions, Bracketing, Gamma Median Comparison, and Asymptotic Convergence

This module formalizes the iterative evaluation schemes for Owen's $T$ function and the bivariate
normal integral, their exact loop invariants, positivity, monotonicity, and $\varepsilon$-accuracy
guarantees, the two-sided bracketing approximations $\tilde{\Phi}_\varrho^2(h, 0)$ and
$\hat{\Phi}_\varrho^2(h, 0)$, the incomplete-gamma median comparison via the Chen–Rubin bounds,
Gautschi's gamma-ratio inequality and explicit asymptotic convergence bounds, and numerical
underflow and near-singular density limits under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2312.00011».recursionP`, `Papers.«arxiv-2312.00011».recursion2G`,
  `Papers.«arxiv-2312.00011».recursionA`, `Papers.«arxiv-2312.00011».recursionB`,
  `Papers.«arxiv-2312.00011».recursionD`, `Papers.«arxiv-2312.00011».recursion1S`,
  `Papers.«arxiv-2312.00011».recursion1E`, `Papers.«arxiv-2312.00011».recursion2S`,
  `Papers.«arxiv-2312.00011».recursion2SMod`, `Papers.«arxiv-2312.00011».recursion2E`:
  step-by-step iterative sequences and closed-form loop invariants.
* `Papers.«arxiv-2312.00011».recursion1StopIdx`, `Papers.«arxiv-2312.00011».recursion2StopIdx`,
  `Papers.«arxiv-2312.00011».abs_sgn_mul_recursion1S_stop_sub_owensT_lt`,
  `Papers.«arxiv-2312.00011».abs_arctan_sub_sgn_mul_recursion2S_stop_sub_owensT_lt`:
  stopping indices and unconditional $\varepsilon$-accuracy bounds for all $h, r \in \mathbb{R}$.
* `Papers.«arxiv-2312.00011».tildePhiApprox`, `Papers.«arxiv-2312.00011».hatPhiApprox`,
  `Papers.«arxiv-2312.00011».min_approx_le_bivariateNormalCDF_le_max_approx`,
  `Papers.«arxiv-2312.00011».abs_bivariateNormalCDF_sub_tildePhiApprox_le`:
  upper and lower bracketing approximations to $\Phi_\varrho^2(h, 0)$ without explicit remainder
  bounds.
* `Papers.«arxiv-2312.00011».gammaShapeMedian`,
  `Papers.«arxiv-2312.00011».gammaShapeMedian_bounds`,
  `Papers.«arxiv-2312.00011».le_gammaShapeMedian_iff`:
  gamma distribution median $\nu_k \in (k + 2 / 3, k + 1)$ and comparison $P(k + 1, q) \le
  Q(k + 1, q)$.
* `Papers.«arxiv-2312.00011».gautschi_gamma_bounds`,
  `Papers.«arxiv-2312.00011».accelerated_lowerGamma_asymptotic_bounds`,
  `Papers.«arxiv-2312.00011».accelerated_upperGamma_asymptotic_bounds`,
  `Papers.«arxiv-2312.00011».underflowHMax`,
  `Papers.«arxiv-2312.00011».tendsto_bivariateNormalPDF_nhdsLT_one`:
  Gautschi's inequality, explicit two-sided eventual convergence-rate bounds, underflow
  thresholds, and near-singular bivariate normal PDF limits.

## Source correspondence

* `OwenTjk.tex` (`arXiv:2312.00011v2`):
  - Section 5, lines 570–630 (Recursion 1 `\label{Recurs1}`, Recursion 2 `\label{Recurs2}`, and
    modified Recursion 2, referencing Theorem 3 `\label{Theorem2}` Eqs. `(29)`–`(31)` and
    Theorem 4 `\label{Theorem3}` Eqs. `(34)`–`(36)`): `recursionA_eq` through `recursion2E_eq`,
    monotonicity, limits, and stopping accuracy theorems.
  - Section 5, lines 634–635 (bracketing via Eqs. `(30)`, `(35)`, `(38)`, `(39)`):
    `tildePhiApprox`, `hatPhiApprox`, `tildePhiApprox_le_bivariateNormalCDF_le_hatPhiApprox`,
    `hatPhiApprox_le_bivariateNormalCDF_le_tildePhiApprox`,
    `min_approx_le_bivariateNormalCDF_le_max_approx`.
  - Section 5, line 637 (gamma median $\nu \in (k + 2 / 3, k + 1)$): `gammaShapeMedian_bounds`,
    `le_gammaShapeMedian_iff`, `lowerGammaSeriesCoeff_le_upperGammaSeriesCoeff_iff`.
  - Section 5, line 640 (Gautschi's inequality and asymptotic convergence rates of accelerated
    Theorem 3 / Theorem 4 series via Theorem 5 `\label{Theorem4}` Eqs. `(40a)`–`(40d)`):
    `gautschi_gamma_bounds`, `wallis_bounds_of_gautschi`, `min_corr_sq_one_sub_sq_pow`,
    `accelerated_lowerGamma_asymptotic_bounds`, `accelerated_upperGamma_asymptotic_bounds`.
  - Section 6, lines 653–656 and 711: `underflowHMax_bounds`, `exp_neg_owensTQuad_ge_iff`,
    `tendsto_bivariateNormalPDF_nhdsLT_one`, `tendsto_bivariateNormalPDF_nhdsGT_neg_one`.
-/

public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped Nat Topology Interval NNReal Real

namespace Papers.arxiv_2312_00011

/-! ### 1. Recursions 1, 2, Modified Recursion 2, and Exact Loop Invariants -/

/-- Squared-slope ratio $p(r) = r^2 / (1 + r^2)$ driving the Euler arctangent recurrence. -/
def recursionP (r : ℝ) : ℝ := r ^ 2 / (1 + r ^ 2)

theorem recursionP_def (r : ℝ) : recursionP r = r ^ 2 / (1 + r ^ 2) := by rfl
@[simp, grind =] theorem recursionP_zero : recursionP 0 = 0 := by simp [recursionP]
@[simp, grind =] theorem recursionP_neg (r : ℝ) : recursionP (-r) = recursionP r := by
  simp [recursionP]
@[simp, grind =] theorem recursionP_abs (r : ℝ) : recursionP |r| = recursionP r := by
  simp [recursionP]
theorem recursionP_nonneg (r : ℝ) : 0 ≤ recursionP r := by rw [recursionP_def]; positivity
theorem recursionP_pos {r : ℝ} (hr : r ≠ 0) : 0 < recursionP r := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr; rw [recursionP_def]; positivity
theorem recursionP_lt_one (r : ℝ) : recursionP r < 1 := by
  rw [recursionP_def, div_lt_one (by positivity)]; linarith

/-- Damped error-bound multiplier $g(h, r) = (1 - e^{-q(h, r)})\,p(r)$ in the lower-gamma
recursion. -/
def recursion2G (h r : ℝ) : ℝ := (1 - Real.exp (-owensTQuad h r)) * recursionP r

theorem recursion2G_def (h r : ℝ) :
    recursion2G h r = (1 - Real.exp (-owensTQuad h r)) * recursionP r := by rfl
@[simp, grind =] theorem recursion2G_zero_left (r : ℝ) : recursion2G 0 r = 0 := by
  simp [recursion2G]
@[simp, grind =] theorem recursion2G_zero_right (h : ℝ) : recursion2G h 0 = 0 := by
  simp [recursion2G]
@[simp, grind =] theorem recursion2G_neg_left (h r : ℝ) :
    recursion2G (-h) r = recursion2G h r := by simp [recursion2G]
@[simp, grind =] theorem recursion2G_neg_right (h r : ℝ) :
    recursion2G h (-r) = recursion2G h r := by simp [recursion2G]
theorem recursion2G_nonneg (h r : ℝ) : 0 ≤ recursion2G h r :=
  mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
    (neg_nonpos.mpr (owensTQuad_nonneg h r)))) (recursionP_nonneg r)
theorem recursion2G_pos {h r : ℝ} (hh : h ≠ 0) (hr : r ≠ 0) : 0 < recursion2G h r :=
  mul_pos (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (owensTQuad_pos hh r))))
    (recursionP_pos hr)
theorem recursion2G_lt_one (h r : ℝ) : recursion2G h r < 1 :=
  (mul_le_of_le_one_left (recursionP_nonneg r)
    (by linarith [Real.exp_pos (-owensTQuad h r)])).trans_lt (recursionP_lt_one r)

/-- Euler arctangent term sequence $a_k(r)$ shared by both recursions. -/
def recursionA (r : ℝ) : ℕ → ℝ
  | 0 => |r| / (2 * Real.pi * (1 + r ^ 2))
  | k + 1 => (2 * (k : ℝ) + 2) * recursionP r * recursionA r k / (2 * (k : ℝ) + 3)

@[simp, grind =] theorem recursionA_zero (r : ℝ) :
    recursionA r 0 = |r| / (2 * Real.pi * (1 + r ^ 2)) := by rfl
@[simp, grind =] theorem recursionA_succ (r : ℝ) (k : ℕ) :
    recursionA r (k + 1) =
      (2 * (k : ℝ) + 2) * recursionP r * recursionA r k / (2 * (k : ℝ) + 3) := by rfl

/-- Poisson weight sequence $b_k(h, r) = q^k e^{-q} / k!$ shared by both recursions. -/
def recursionB (h r : ℝ) : ℕ → ℝ
  | 0 => Real.exp (-owensTQuad h r)
  | k + 1 => owensTQuad h r * recursionB h r k / ((k : ℝ) + 1)

@[simp, grind =] theorem recursionB_zero (h r : ℝ) :
    recursionB h r 0 = Real.exp (-owensTQuad h r) := by rfl
@[simp, grind =] theorem recursionB_succ (h r : ℝ) (k : ℕ) :
    recursionB h r (k + 1) = owensTQuad h r * recursionB h r k / ((k : ℝ) + 1) := by rfl

/-- Cumulative Poisson sum $d_k(h, r) = \sum_{j=0}^k b_j(h, r) = Q(k + 1, q)$. -/
def recursionD (h r : ℝ) : ℕ → ℝ
  | 0 => recursionB h r 0
  | k + 1 => recursionD h r k + recursionB h r (k + 1)

@[simp, grind =] theorem recursionD_zero (h r : ℝ) : recursionD h r 0 = recursionB h r 0 := by rfl
@[simp, grind =] theorem recursionD_succ (h r : ℝ) (k : ℕ) :
    recursionD h r (k + 1) = recursionD h r k + recursionB h r (k + 1) := by rfl

/-- Unsigned partial sum sequence $S_k$ of the upper incomplete gamma recursion. -/
def recursion1S (h r : ℝ) : ℕ → ℝ
  | 0 => recursionA r 0 * recursionD h r 0
  | k + 1 => recursion1S h r k + recursionA r (k + 1) * recursionD h r (k + 1)

@[simp, grind =] theorem recursion1S_zero (h r : ℝ) :
    recursion1S h r 0 = recursionA r 0 * recursionD h r 0 := by rfl
@[simp, grind =] theorem recursion1S_succ (h r : ℝ) (k : ℕ) :
    recursion1S h r (k + 1) =
      recursion1S h r k + recursionA r (k + 1) * recursionD h r (k + 1) := by rfl

/-- Truncation error-bound sequence $e_k$ of the upper incomplete gamma recursion. -/
def recursion1E (r : ℝ) : ℕ → ℝ
  | 0 => |r| * recursionP r / (3 * Real.pi)
  | k + 1 => (2 * (k : ℝ) + 4) * recursionP r * recursion1E r k / (2 * (k : ℝ) + 5)

@[simp, grind =] theorem recursion1E_zero (r : ℝ) :
    recursion1E r 0 = |r| * recursionP r / (3 * Real.pi) := by rfl
@[simp, grind =] theorem recursion1E_succ (r : ℝ) (k : ℕ) :
    recursion1E r (k + 1) =
      (2 * (k : ℝ) + 4) * recursionP r * recursion1E r k / (2 * (k : ℝ) + 5) := by rfl

/-- Unsigned partial sum sequence $S_k$ of the lower incomplete gamma recursion. -/
def recursion2S (h r : ℝ) : ℕ → ℝ
  | 0 => recursionA r 0 * (1 - recursionD h r 0)
  | k + 1 => recursion2S h r k + recursionA r (k + 1) * (1 - recursionD h r (k + 1))

@[simp, grind =] theorem recursion2S_zero (h r : ℝ) :
    recursion2S h r 0 = recursionA r 0 * (1 - recursionD h r 0) := by rfl
@[simp, grind =] theorem recursion2S_succ (h r : ℝ) (k : ℕ) :
    recursion2S h r (k + 1) =
      recursion2S h r k + recursionA r (k + 1) * (1 - recursionD h r (k + 1)) := by rfl

/-- Shifted partial sum sequence $S_k^{\mathrm{mod}}$ of the modified lower incomplete gamma
recursion, initialized by subtracting $\arctan |r| / (2\pi)$. -/
def recursion2SMod (h r : ℝ) : ℕ → ℝ
  | 0 => recursionA r 0 * (1 - recursionD h r 0) - Real.arctan |r| / (2 * Real.pi)
  | k + 1 => recursion2SMod h r k + recursionA r (k + 1) * (1 - recursionD h r (k + 1))

@[simp, grind =] theorem recursion2SMod_zero (h r : ℝ) :
    recursion2SMod h r 0 =
      recursionA r 0 * (1 - recursionD h r 0) - Real.arctan |r| / (2 * Real.pi) := by rfl
@[simp, grind =] theorem recursion2SMod_succ (h r : ℝ) (k : ℕ) :
    recursion2SMod h r (k + 1) =
      recursion2SMod h r k + recursionA r (k + 1) * (1 - recursionD h r (k + 1)) := by rfl

/-- Truncation error-bound sequence $e_k$ of the lower incomplete gamma recursion. -/
def recursion2E (h r : ℝ) : ℕ → ℝ
  | 0 => |r| * (1 - recursionD h r 0) * recursion2G h r / (3 * Real.pi)
  | k + 1 => (2 * (k : ℝ) + 4) * recursion2G h r * recursion2E h r k / (2 * (k : ℝ) + 5)

@[simp, grind =] theorem recursion2E_zero (h r : ℝ) :
    recursion2E h r 0 = |r| * (1 - recursionD h r 0) * recursion2G h r / (3 * Real.pi) := by rfl
@[simp, grind =] theorem recursion2E_succ (h r : ℝ) (k : ℕ) :
    recursion2E h r (k + 1) =
      (2 * (k : ℝ) + 4) * recursion2G h r * recursion2E h r k / (2 * (k : ℝ) + 5) := by rfl

/-- Closed-form loop invariant for `recursionA r k`. -/
theorem recursionA_eq (r : ℝ) (k : ℕ) :
    recursionA r k =
      |r| / (2 * Real.pi * (1 + r ^ 2)) *
        (evenOddDoubleFactorialRatio k * (r ^ 2 / (1 + r ^ 2)) ^ k) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [recursionA_succ, ih, evenOddDoubleFactorialRatio_succ, ← recursionP_def, pow_succ]
    have hd : 2 * (m : ℝ) + 3 ≠ 0 := by positivity
    have hd2 : 2 * Real.pi * (1 + r ^ 2) ≠ 0 := by positivity
    field_simp [hd, hd2]; ring

/-- Closed-form Poisson weight loop invariant for `recursionB h r k`. -/
theorem recursionB_eq (h r : ℝ) (k : ℕ) :
    recursionB h r k = owensTQuad h r ^ k * Real.exp (-owensTQuad h r) / (k ! : ℝ) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [recursionB_succ, ih, Nat.factorial_succ, pow_succ']; push_cast
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm1, hf]

/-- Closed-form regularized upper incomplete gamma loop invariant for `recursionD h r k`. -/
theorem recursionD_eq (h r : ℝ) (k : ℕ) :
    recursionD h r k = Real.regularizedUpperGamma ((k : ℝ) + 1) (owensTQuad h r) := by
  induction k with
  | zero =>
    rw [recursionD_zero, recursionB_zero, Nat.cast_zero, zero_add,
      regularizedUpperGamma_one_eq (owensTQuad_nonneg h r)]
  | succ m ih =>
    rw [recursionD_succ, ih, recursionB_eq, Nat.cast_succ,
      show (m : ℝ) + 1 + 1 = (m : ℝ) + 2 by ring,
      regularizedUpperGamma_nat_succ_succ m (owensTQuad_nonneg h r)]

theorem one_sub_recursionD_eq (h r : ℝ) (k : ℕ) :
    1 - recursionD h r k = regularizedGamma ((k : ℝ) + 1) (owensTQuad h r) := by
  rw [recursionD_eq]
  linarith [Real.regularizedGamma_add_regularizedUpperGamma
    (by positivity : (0 : ℝ) < (k : ℝ) + 1) (owensTQuad h r)]

/-- Closed-form partial-sum loop invariant for `recursion1S h r k`. -/
theorem recursion1S_eq (h r : ℝ) (k : ℕ) :
    recursion1S h r k = |r| * upperGammaPartialSum h r k / (2 * Real.pi * (1 + r ^ 2)) := by
  induction k with
  | zero =>
    rw [recursion1S_zero, recursionA_zero, recursionD_eq, upperGammaPartialSum_natCast,
      sum_range_one, pow_zero, mul_one, upperGammaSeriesCoeff_def,
      evenOddDoubleFactorialRatio_zero, one_mul]; ring
  | succ m ih =>
    rw [recursion1S_succ, ih, recursionA_eq, recursionD_eq, upperGammaPartialSum_natCast,
      upperGammaPartialSum_natCast, sum_range_succ (n := m + 1), upperGammaSeriesCoeff_def]
    have hd : 2 * Real.pi * (1 + r ^ 2) ≠ 0 := by positivity
    field_simp [hd]

theorem sgn_mul_recursion1S_eq (h r : ℝ) (k : ℕ) :
    sgn r * recursion1S h r k = r * upperGammaPartialSum h r k / (2 * Real.pi * (1 + r ^ 2)) := by
  rw [recursion1S_eq, ← mul_div_assoc, ← mul_assoc, sgn_mul_abs]

/-- Closed-form partial-sum loop invariant for `recursion2S h r k`. -/
theorem recursion2S_eq (h r : ℝ) (k : ℕ) :
    recursion2S h r k = |r| * lowerGammaPartialSum h r k / (2 * Real.pi * (1 + r ^ 2)) := by
  induction k with
  | zero =>
    rw [recursion2S_zero, recursionA_zero, one_sub_recursionD_eq, lowerGammaPartialSum_natCast,
      sum_range_one, pow_zero, mul_one, lowerGammaSeriesCoeff_def,
      evenOddDoubleFactorialRatio_zero, one_mul]; ring
  | succ m ih =>
    rw [recursion2S_succ, ih, recursionA_eq, one_sub_recursionD_eq, lowerGammaPartialSum_natCast,
      lowerGammaPartialSum_natCast, sum_range_succ (n := m + 1), lowerGammaSeriesCoeff_def]
    have hd : 2 * Real.pi * (1 + r ^ 2) ≠ 0 := by positivity
    field_simp [hd]

theorem sgn_mul_recursion2S_eq (h r : ℝ) (k : ℕ) :
    sgn r * recursion2S h r k = r * lowerGammaPartialSum h r k / (2 * Real.pi * (1 + r ^ 2)) := by
  rw [recursion2S_eq, ← mul_div_assoc, ← mul_assoc, sgn_mul_abs]

theorem recursion2SMod_eq (h r : ℝ) (k : ℕ) :
    recursion2SMod h r k = recursion2S h r k - Real.arctan |r| / (2 * Real.pi) := by
  induction k with
  | zero => rw [recursion2SMod_zero, recursion2S_zero]
  | succ m ih => rw [recursion2SMod_succ, recursion2S_succ, ih]; ring

private lemma sgn_mul_arctan_abs (r : ℝ) : sgn r * Real.arctan |r| = Real.arctan r := by
  rcases le_or_gt 0 r with hr | hr
  · rw [sgn_of_nonneg hr, abs_of_nonneg hr, one_mul]
  · rw [sgn_of_neg hr, abs_of_neg hr, Real.arctan_neg]; ring

/-- Signed output identity for `recursion2SMod`, valid for all `r : ℝ` (including `r = 0`). -/
theorem sgn_mul_recursion2SMod_eq (h r : ℝ) (k : ℕ) :
    sgn r * recursion2SMod h r k =
      r * lowerGammaPartialSum h r k / (2 * Real.pi * (1 + r ^ 2)) -
        Real.arctan r / (2 * Real.pi) := by
  rw [recursion2SMod_eq, mul_sub, sgn_mul_recursion2S_eq, ← mul_div_assoc, sgn_mul_arctan_abs]

/-- Exact error-bound loop invariant `recursion1E r k = upperGammaBound r k`. -/
theorem recursion1E_eq (r : ℝ) (k : ℕ) : recursion1E r k = upperGammaBound r k := by
  induction k with
  | zero =>
    rw [recursion1E_zero, upperGammaBound_natCast, ← recursionP_def, zero_add,
      evenOddDoubleFactorialRatio_one, pow_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]
  | succ m ih =>
    rw [recursion1E_succ, ih, upperGammaBound_natCast, upperGammaBound_natCast, ← recursionP_def,
      evenOddDoubleFactorialRatio_succ (m + 1), pow_succ,
      show 2 * ((m + 1 : ℕ) : ℝ) + 2 = 2 * (m : ℝ) + 4 by push_cast; ring,
      show 2 * ((m + 1 : ℕ) : ℝ) + 3 = 2 * (m : ℝ) + 5 by push_cast; ring]
    have hd : 2 * (m : ℝ) + 5 ≠ 0 := by positivity
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hd, hpi]; ring

/-- Exact error-bound loop invariant `recursion2E h r k = lowerGammaBound h r k`. -/
theorem recursion2E_eq (h r : ℝ) (k : ℕ) : recursion2E h r k = lowerGammaBound h r k := by
  induction k with
  | zero =>
    rw [recursion2E_zero, lowerGammaBound_natCast, recursionD_zero, recursionB_zero,
      recursion2G_def, ← recursionP_def, zero_add, evenOddDoubleFactorialRatio_one, pow_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero; field_simp [hpi]; ring
  | succ m ih =>
    rw [recursion2E_succ, ih, lowerGammaBound_natCast, lowerGammaBound_natCast, recursion2G_def,
      ← recursionP_def, evenOddDoubleFactorialRatio_succ (m + 1),
      show 2 * ((m + 1 : ℕ) : ℝ) + 2 = 2 * (m : ℝ) + 4 by push_cast; ring,
      show 2 * ((m + 1 : ℕ) : ℝ) + 3 = 2 * (m : ℝ) + 5 by push_cast; ring]
    have hd : 2 * (m : ℝ) + 5 ≠ 0 := by positivity
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    set α : ℝ := 1 - Real.exp (-owensTQuad h r)
    rw [pow_succ α (m + 1 + 1), pow_succ (recursionP r) (m + 1)]
    field_simp [hd, hpi]

@[simp, grind =] theorem recursionA_zero_left (k : ℕ) : recursionA 0 k = 0 := by
  rw [recursionA_eq]; simp
@[simp, grind =] theorem recursion1S_zero_right (h : ℝ) (k : ℕ) : recursion1S h 0 k = 0 := by
  rw [recursion1S_eq]; simp
@[simp, grind =] theorem recursion1E_zero_left (k : ℕ) : recursion1E 0 k = 0 := by
  rw [recursion1E_eq]; simp
@[simp, grind =] theorem recursion2S_zero_right (h : ℝ) (k : ℕ) : recursion2S h 0 k = 0 := by
  rw [recursion2S_eq]; simp
@[simp, grind =] theorem recursion2S_zero_left (r : ℝ) (k : ℕ) : recursion2S 0 r k = 0 := by
  induction k with
  | zero => simp [recursion2S_zero, recursionD_zero, recursionB_zero]
  | succ m ih =>
    rw [recursion2S_succ, ih, one_sub_recursionD_eq, owensTQuad_zero_left,
      regularizedGamma_eq_zero_of_nonpos_right _ le_rfl, mul_zero, add_zero]
@[simp, grind =] theorem recursion2E_zero_right (h : ℝ) (k : ℕ) : recursion2E h 0 k = 0 := by
  rw [recursion2E_eq]; simp
@[simp, grind =] theorem recursion2E_zero_left (r : ℝ) (k : ℕ) : recursion2E 0 r k = 0 := by
  rw [recursion2E_eq, lowerGammaBound_natCast, owensTQuad_zero_left, neg_zero, Real.exp_zero,
    sub_self, zero_pow (Nat.succ_ne_zero _)]; ring

/-! ### 2. Positivity, Upward Bounds, Monotonicity, Counterexample, and Stopping Accuracy -/

theorem recursionA_nonneg (r : ℝ) (k : ℕ) : 0 ≤ recursionA r k := by
  rw [recursionA_eq]
  exact mul_nonneg (by positivity) (mul_nonneg (evenOddDoubleFactorialRatio_nonneg k)
    (pow_nonneg (by positivity) k))
theorem recursionA_pos {r : ℝ} (hr : r ≠ 0) (k : ℕ) : 0 < recursionA r k := by
  rw [recursionA_eq]
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have habs : 0 < |r| := abs_pos.mpr hr
  exact mul_pos (by positivity) (mul_pos (evenOddDoubleFactorialRatio_pos k)
    (pow_pos (by positivity) k))
theorem recursionB_nonneg (h r : ℝ) (k : ℕ) : 0 ≤ recursionB h r k := by
  rw [recursionB_eq]
  exact div_nonneg (mul_nonneg (pow_nonneg (owensTQuad_nonneg h r) k) (Real.exp_nonneg _))
    (Nat.cast_nonneg _)
theorem recursionB_pos {h : ℝ} (hh : h ≠ 0) (r : ℝ) (k : ℕ) : 0 < recursionB h r k := by
  rw [recursionB_eq]
  exact div_pos (mul_pos (pow_pos (owensTQuad_pos hh r) k) (Real.exp_pos _))
    (Nat.cast_pos.mpr (Nat.factorial_pos k))
theorem recursionD_pos (h r : ℝ) (k : ℕ) : 0 < recursionD h r k := by
  induction k with
  | zero => rw [recursionD_zero, recursionB_zero]; exact Real.exp_pos _
  | succ m ih => rw [recursionD_succ]; linarith [recursionB_nonneg h r (m + 1)]
theorem recursionD_nonneg (h r : ℝ) (k : ℕ) : 0 ≤ recursionD h r k := (recursionD_pos h r k).le
theorem recursionD_le_one (h r : ℝ) (k : ℕ) : recursionD h r k ≤ 1 := by
  rw [recursionD_eq]; exact Real.regularizedUpperGamma_le_one _ _
theorem one_sub_recursionD_nonneg (h r : ℝ) (k : ℕ) : 0 ≤ 1 - recursionD h r k :=
  sub_nonneg.mpr (recursionD_le_one h r k)
theorem one_sub_recursionD_pos {h : ℝ} (hh : h ≠ 0) (r : ℝ) (k : ℕ) :
    0 < 1 - recursionD h r k := by
  rw [one_sub_recursionD_eq]
  have hq : 0 < owensTQuad h r := owensTQuad_pos hh r
  have hexp : Real.exp (-alzerSeq k * owensTQuad h r) < 1 := by
    rw [Real.exp_lt_one_iff, neg_mul, neg_lt_zero, alzerSeq_def]
    exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) _) hq
  exact lt_of_lt_of_le (pow_pos (sub_pos.mpr hexp) (k + 1))
    (regularizedGamma_alzer_nat_bounds k hq.le).1
theorem recursionD_lt_one {h : ℝ} (hh : h ≠ 0) (r : ℝ) (k : ℕ) : recursionD h r k < 1 :=
  sub_pos.mp (one_sub_recursionD_pos hh r k)

theorem recursion1S_nonneg (h r : ℝ) (k : ℕ) : 0 ≤ recursion1S h r k := by
  induction k with
  | zero => exact mul_nonneg (recursionA_nonneg r 0) (recursionD_nonneg h r 0)
  | succ m ih =>
    exact add_nonneg ih (mul_nonneg (recursionA_nonneg r (m + 1)) (recursionD_nonneg h r (m + 1)))
theorem recursion1S_pos (h : ℝ) {r : ℝ} (hr : r ≠ 0) (k : ℕ) : 0 < recursion1S h r k := by
  induction k with
  | zero => exact mul_pos (recursionA_pos hr 0) (recursionD_pos h r 0)
  | succ m ih =>
    exact add_pos ih (mul_pos (recursionA_pos hr (m + 1)) (recursionD_pos h r (m + 1)))
theorem recursion1E_nonneg (r : ℝ) (k : ℕ) : 0 ≤ recursion1E r k := by
  rw [recursion1E_eq, upperGammaBound_natCast]
  exact mul_nonneg (mul_nonneg (evenOddDoubleFactorialRatio_nonneg _) (by positivity))
    (pow_nonneg (by positivity) _)
theorem recursion1E_pos {r : ℝ} (hr : r ≠ 0) (k : ℕ) : 0 < recursion1E r k := by
  rw [recursion1E_eq, upperGammaBound_natCast]
  have habs : 0 < |r| := abs_pos.mpr hr
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  exact mul_pos (mul_pos (evenOddDoubleFactorialRatio_pos _) (by positivity))
    (pow_pos (by positivity) _)

theorem recursion2S_nonneg (h r : ℝ) (k : ℕ) : 0 ≤ recursion2S h r k := by
  induction k with
  | zero => exact mul_nonneg (recursionA_nonneg r 0) (one_sub_recursionD_nonneg h r 0)
  | succ m ih =>
    exact add_nonneg ih (mul_nonneg (recursionA_nonneg r (m + 1))
      (one_sub_recursionD_nonneg h r (m + 1)))
theorem recursion2S_pos {h r : ℝ} (hh : h ≠ 0) (hr : r ≠ 0) (k : ℕ) : 0 < recursion2S h r k := by
  induction k with
  | zero => exact mul_pos (recursionA_pos hr 0) (one_sub_recursionD_pos hh r 0)
  | succ m ih =>
    exact add_pos ih (mul_pos (recursionA_pos hr (m + 1)) (one_sub_recursionD_pos hh r (m + 1)))
theorem recursion2E_nonneg (h r : ℝ) (k : ℕ) : 0 ≤ recursion2E h r k := by
  rw [recursion2E_eq]
  have hb := lowerGammaRemainder_bounds h r (by omega : (-1 : ℤ) ≤ (k : ℤ))
  exact hb.1.trans (hb.2.1.trans hb.2.2)
theorem recursion2E_pos {h r : ℝ} (hh : h ≠ 0) (hr : r ≠ 0) (k : ℕ) : 0 < recursion2E h r k := by
  rw [recursion2E_eq, lowerGammaBound_natCast]
  have habs : 0 < |r| := abs_pos.mpr hr
  have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
  have hexp : 0 < 1 - Real.exp (-owensTQuad h r) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (owensTQuad_pos hh r)))
  exact mul_pos (mul_pos (mul_pos (evenOddDoubleFactorialRatio_pos _) (by positivity))
    (pow_pos hexp _)) (pow_pos (by positivity) _)

private lemma hasSum_recursionA (r : ℝ) :
    HasSum (recursionA r) (Real.arctan |r| / (2 * Real.pi)) := by
  refine ((hasSum_euler_arctan |r|).div_const (2 * Real.pi)).congr_fun fun k ↦ ?_
  rw [recursionA_eq, sq_abs]
  have hd : 1 + r ^ 2 ≠ 0 := by positivity
  have hpi : 2 * Real.pi ≠ 0 := by positivity
  field_simp [hd, hpi]

private lemma sum_recursionA_le (r : ℝ) (k : ℕ) :
    (∑ i ∈ range (k + 1), recursionA r i) ≤ Real.arctan |r| / (2 * Real.pi) :=
  sum_le_hasSum (range (k + 1)) (fun i _ ↦ recursionA_nonneg r i) (hasSum_recursionA r)

private lemma recursion2S_le_sum_recursionA (h r : ℝ) (k : ℕ) :
    recursion2S h r k ≤ ∑ i ∈ range (k + 1), recursionA r i := by
  induction k with
  | zero =>
    rw [recursion2S_zero, sum_range_one]
    exact mul_le_of_le_one_right (recursionA_nonneg r 0) (by linarith [recursionD_nonneg h r 0])
  | succ m ih =>
    rw [recursion2S_succ, sum_range_succ]
    exact add_le_add ih (mul_le_of_le_one_right (recursionA_nonneg r (m + 1))
      (by linarith [recursionD_nonneg h r (m + 1)]))

/-- Upward bound `recursion1S h r k ≤ arctan |r| / (2 * π)` for all `h, r : ℝ` and `k : ℕ`. -/
theorem recursion1S_le_arctan_abs (h r : ℝ) (k : ℕ) :
    recursion1S h r k ≤ Real.arctan |r| / (2 * Real.pi) := by
  have hle : recursion1S h r k ≤ ∑ i ∈ range (k + 1), recursionA r i := by
    induction k with
    | zero =>
      rw [recursion1S_zero, sum_range_one]
      exact mul_le_of_le_one_right (recursionA_nonneg r 0) (recursionD_le_one h r 0)
    | succ m ih =>
      rw [recursion1S_succ, sum_range_succ]
      exact add_le_add ih
        (mul_le_of_le_one_right (recursionA_nonneg r (m + 1)) (recursionD_le_one h r (m + 1)))
  exact hle.trans (sum_recursionA_le r k)

theorem recursion2S_le_arctan_abs (h r : ℝ) (k : ℕ) :
    recursion2S h r k ≤ Real.arctan |r| / (2 * Real.pi) :=
  (recursion2S_le_sum_recursionA h r k).trans (sum_recursionA_le r k)

theorem recursion2S_lt_arctan_abs (h : ℝ) {r : ℝ} (hr : r ≠ 0) (k : ℕ) :
    recursion2S h r k < Real.arctan |r| / (2 * Real.pi) := by
  have hle :=
    sum_le_hasSum (range (k + 2)) (fun i _ ↦ recursionA_nonneg r i) (hasSum_recursionA r)
  rw [sum_range_succ] at hle
  linarith [recursion2S_le_sum_recursionA h r k, recursionA_pos hr (k + 1)]

theorem recursion2SMod_nonpos (h r : ℝ) (k : ℕ) : recursion2SMod h r k ≤ 0 := by
  rw [recursion2SMod_eq]; linarith [recursion2S_le_arctan_abs h r k]
theorem recursion2SMod_neg (h : ℝ) {r : ℝ} (hr : r ≠ 0) (k : ℕ) : recursion2SMod h r k < 0 := by
  rw [recursion2SMod_eq]; linarith [recursion2S_lt_arctan_abs h hr k]
theorem owensTQuad_ne_zero_iff (h r : ℝ) : owensTQuad h r ≠ 0 ↔ h ≠ 0 :=
  ⟨fun hq hh ↦ hq (hh ▸ owensTQuad_zero_left r), fun hh ↦ (owensTQuad_pos hh r).ne'⟩

/-- Strict monotonicity of `recursionD h r` whenever `owensTQuad h r ≠ 0` (`h ≠ 0`). -/
theorem strictMono_recursionD {h r : ℝ} (hq : owensTQuad h r ≠ 0) :
    StrictMono (recursionD h r) := by
  have hh : h ≠ 0 := (owensTQuad_ne_zero_iff h r).mp hq
  exact strictMono_nat_of_lt_succ fun k ↦ by
    rw [recursionD_succ]; linarith [recursionB_pos hh r (k + 1)]

/-- Shape limit `lim_{k → ∞} recursionD h r k = 1` for all `h, r : ℝ`. -/
theorem tendsto_recursionD_atTop (h r : ℝ) : Tendsto (recursionD h r) atTop (𝓝 1) :=
  (tendsto_regularizedUpperGamma_nat_add_one (owensTQuad h r)).congr fun k ↦
    (recursionD_eq h r k).symm

/-- Strict monotonicity of `recursion1S h r` whenever `r ≠ 0` (for all `h : ℝ`). -/
theorem strictMono_recursion1S (h : ℝ) {r : ℝ} (hr : r ≠ 0) : StrictMono (recursion1S h r) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [recursion1S_succ]
    linarith [mul_pos (recursionA_pos hr (k + 1)) (recursionD_pos h r (k + 1))]

/-- Strict monotonicity of `recursion2S h r` whenever `h ≠ 0` and `r ≠ 0`. -/
theorem strictMono_recursion2S {h r : ℝ} (hh : h ≠ 0) (hr : r ≠ 0) :
    StrictMono (recursion2S h r) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [recursion2S_succ]
    linarith [mul_pos (recursionA_pos hr (k + 1)) (one_sub_recursionD_pos hh r (k + 1))]

theorem strictMono_recursion2SMod {h r : ℝ} (hh : h ≠ 0) (hr : r ≠ 0) :
    StrictMono (recursion2SMod h r) :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [recursion2SMod_succ]
    linarith [mul_pos (recursionA_pos hr (k + 1)) (one_sub_recursionD_pos hh r (k + 1))]

/-- Genuine-carrier counterexample at `(h, r) = (0, 1)` showing that `r ≠ 0` alone does not imply
strict monotonicity of `recursion2S h r` when `h = 0`. -/
theorem not_strictMono_recursion2S_zero_one :
    (1 : ℝ) ≠ 0 ∧ (∀ k : ℕ, recursion2S 0 1 k = 0) ∧ ¬ StrictMono (recursion2S 0 1) := by
  refine ⟨one_ne_zero, fun k ↦ recursion2S_zero_left 1 k, fun hsm ↦ ?_⟩
  have hlt := hsm Nat.zero_lt_one
  rw [recursion2S_zero_left, recursion2S_zero_left] at hlt
  exact lt_irrefl 0 hlt

/-- Error bound `recursion1E r k → 0` as `k → ∞` for every `r : ℝ`. -/
theorem tendsto_recursion1E_atTop (r : ℝ) : Tendsto (recursion1E r) atTop (𝓝 0) := by
  have hpow :
      Tendsto (fun k : ℕ ↦ (|r| / (2 * Real.pi)) * recursionP r ^ (k + 1)) atTop (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (recursionP_nonneg r) (recursionP_lt_one r)).comp
        (tendsto_add_atTop_nat 1)).const_mul (|r| / (2 * Real.pi))
  refine squeeze_zero (fun k ↦ recursion1E_nonneg r k) (fun k ↦ ?_) hpow
  rw [recursion1E_eq, upperGammaBound_natCast, ← recursionP_def]
  simpa [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right
    (evenOddDoubleFactorialRatio_le_one (k + 1))
    (mul_nonneg (by positivity) (pow_nonneg (recursionP_nonneg r) _))

/-- Error bound `recursion2E h r k → 0` as `k → ∞` for all `h, r : ℝ`. -/
theorem tendsto_recursion2E_atTop (h r : ℝ) : Tendsto (recursion2E h r) atTop (𝓝 0) := by
  refine squeeze_zero (fun k ↦ recursion2E_nonneg h r k) (fun k ↦ ?_)
    (tendsto_recursion1E_atTop r)
  rw [recursion2E_eq, recursion1E_eq, lowerGammaBound_natCast, upperGammaBound_natCast]
  have hα0 : 0 ≤ 1 - Real.exp (-owensTQuad h r) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (owensTQuad_nonneg h r)))
  have hα1 : 1 - Real.exp (-owensTQuad h r) ≤ 1 := by linarith [Real.exp_pos (-owensTQuad h r)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (mul_nonneg (evenOddDoubleFactorialRatio_nonneg _) (by positivity))
      (pow_le_one₀ hα0 hα1)) (pow_nonneg (by positivity) _)

private lemma abs_sgn_mul_recursion1S_sub_owensT_le (h r : ℝ) (k : ℕ) :
    |sgn r * recursion1S h r k - Real.owensT h r| ≤ recursion1E r k := by
  have hdec := owensT_eq_upperGammaPartialSum_add_remainder h r (by omega : (-1 : ℤ) ≤ (k : ℤ))
  rw [← sgn_mul_recursion1S_eq] at hdec
  have hb := upperGammaRemainder_bounds h r (by omega : (-1 : ℤ) ≤ (k : ℤ))
  rw [show sgn r * recursion1S h r k - Real.owensT h r =
    -(sgn r * upperGammaRemainder h r k) by linarith,
    abs_neg, abs_mul, abs_sgn, one_mul, abs_of_nonneg hb.1, recursion1E_eq]
  exact hb.2

private lemma abs_arctan_sub_sgn_mul_recursion2S_sub_owensT_le (h r : ℝ) (k : ℕ) :
    |Real.arctan r / (2 * Real.pi) - sgn r * recursion2S h r k - Real.owensT h r| ≤
      recursion2E h r k := by
  have hdec := owensT_eq_lowerGammaPartialSum_sub_remainder h r (by omega : (-1 : ℤ) ≤ (k : ℤ))
  rw [← sgn_mul_recursion2S_eq] at hdec
  have hb := lowerGammaRemainder_bounds h r (by omega : (-1 : ℤ) ≤ (k : ℤ))
  rw [show Real.arctan r / (2 * Real.pi) - sgn r * recursion2S h r k - Real.owensT h r =
    sgn r * lowerGammaRemainder h r k by linarith,
    abs_mul, abs_sgn, one_mul, abs_of_nonneg hb.1, recursion2E_eq]
  exact hb.2.1.trans hb.2.2

/-- Convergence of `sgn r * recursion1S h r k` to `Real.owensT h r`. -/
theorem tendsto_sgn_mul_recursion1S (h r : ℝ) :
    Tendsto (fun k : ℕ ↦ sgn r * recursion1S h r k) atTop (𝓝 (Real.owensT h r)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ by simpa [Real.norm_eq_abs] using abs_sgn_mul_recursion1S_sub_owensT_le h r k)
    (tendsto_recursion1E_atTop r)

/-- Convergence of `sgn r * recursion2S h r k` to `arctan r / (2 * π) - Real.owensT h r`. -/
theorem tendsto_sgn_mul_recursion2S (h r : ℝ) :
    Tendsto (fun k : ℕ ↦ sgn r * recursion2S h r k) atTop
      (𝓝 (Real.arctan r / (2 * Real.pi) - Real.owensT h r)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (tendsto_recursion2E_atTop h r)
  rw [Real.norm_eq_abs, ← abs_neg,
    show -(sgn r * recursion2S h r k - (Real.arctan r / (2 * Real.pi) - Real.owensT h r)) =
      Real.arctan r / (2 * Real.pi) - sgn r * recursion2S h r k - Real.owensT h r by ring]
  exact abs_arctan_sub_sgn_mul_recursion2S_sub_owensT_le h r k

theorem tendsto_sgn_mul_recursion2SMod (h r : ℝ) :
    Tendsto (fun k : ℕ ↦ sgn r * recursion2SMod h r k) atTop (𝓝 (-Real.owensT h r)) := by
  have htd := (tendsto_sgn_mul_recursion2S h r).sub_const (Real.arctan r / (2 * Real.pi))
  rw [show Real.arctan r / (2 * Real.pi) - Real.owensT h r -
    Real.arctan r / (2 * Real.pi) = -Real.owensT h r by ring] at htd
  exact htd.congr fun k ↦ by rw [sgn_mul_recursion2SMod_eq, sgn_mul_recursion2S_eq]

theorem exists_recursion1Stop (h r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ (recursion1E r k < ε ∨ recursion1S h r k ≤ recursion1S h r (k - 1)) := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_recursion1E_atTop r)) ε hε
  refine ⟨max N 1, le_max_right N 1, Or.inl ?_⟩
  have hd := hN (max N 1) (le_max_left N 1)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (recursion1E_nonneg r _)] at hd

theorem exists_recursion2Stop (h r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, 1 ≤ k ∧ (recursion2E h r k < ε ∨ recursion2S h r k ≤ recursion2S h r (k - 1)) := by
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp (tendsto_recursion2E_atTop h r)) ε hε
  refine ⟨max N 1, le_max_right N 1, Or.inl ?_⟩
  have hd := hN (max N 1) (le_max_left N 1)
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (recursion2E_nonneg h r _)] at hd

/-- First iteration index `k ≥ 1` at which `e_k < ε` or `S_k ≤ S_{k-1}` holds in the upper-gamma
recursion (defaulting to `1` if neither occurs for `ε ≤ 0`). -/
def recursion1StopIdx (h r ε : ℝ) : ℕ :=
  @dite ℕ (∃ k : ℕ, 1 ≤ k ∧ (recursion1E r k < ε ∨ recursion1S h r k ≤ recursion1S h r (k - 1)))
    (Classical.dec _) (fun hex ↦ Nat.find hex) (fun _ ↦ 1)

theorem recursion1StopIdx_eq_find {h r ε : ℝ}
    (hex : ∃ k : ℕ,
      1 ≤ k ∧ (recursion1E r k < ε ∨ recursion1S h r k ≤ recursion1S h r (k - 1))) :
    recursion1StopIdx h r ε = Nat.find hex := by
  unfold recursion1StopIdx; simp [hex]

theorem recursion1StopIdx_eq_one {h r ε : ℝ}
    (hnot : ¬ ∃ k : ℕ,
      1 ≤ k ∧ (recursion1E r k < ε ∨ recursion1S h r k ≤ recursion1S h r (k - 1))) :
    recursion1StopIdx h r ε = 1 := by
  unfold recursion1StopIdx; simp [hnot]

/-- First iteration index `k ≥ 1` at which `e_k < ε` or `S_k ≤ S_{k-1}` holds in the lower-gamma
recursion (defaulting to `1` if neither occurs for `ε ≤ 0`). -/
def recursion2StopIdx (h r ε : ℝ) : ℕ :=
  @dite ℕ (∃ k : ℕ,
      1 ≤ k ∧ (recursion2E h r k < ε ∨ recursion2S h r k ≤ recursion2S h r (k - 1)))
    (Classical.dec _) (fun hex ↦ Nat.find hex) (fun _ ↦ 1)

theorem recursion2StopIdx_eq_find {h r ε : ℝ}
    (hex : ∃ k : ℕ,
      1 ≤ k ∧ (recursion2E h r k < ε ∨ recursion2S h r k ≤ recursion2S h r (k - 1))) :
    recursion2StopIdx h r ε = Nat.find hex := by
  unfold recursion2StopIdx; simp [hex]

theorem recursion2StopIdx_eq_one {h r ε : ℝ}
    (hnot : ¬ ∃ k : ℕ,
      1 ≤ k ∧ (recursion2E h r k < ε ∨ recursion2S h r k ≤ recursion2S h r (k - 1))) :
    recursion2StopIdx h r ε = 1 := by
  unfold recursion2StopIdx; simp [hnot]

theorem one_le_recursion1StopIdx (h r ε : ℝ) : 1 ≤ recursion1StopIdx h r ε := by
  by_cases hex : ∃ k : ℕ,
      1 ≤ k ∧ (recursion1E r k < ε ∨ recursion1S h r k ≤ recursion1S h r (k - 1))
  · rw [recursion1StopIdx_eq_find hex]; exact (Nat.find_spec hex).1
  · rw [recursion1StopIdx_eq_one hex]

theorem one_le_recursion2StopIdx (h r ε : ℝ) : 1 ≤ recursion2StopIdx h r ε := by
  by_cases hex : ∃ k : ℕ,
      1 ≤ k ∧ (recursion2E h r k < ε ∨ recursion2S h r k ≤ recursion2S h r (k - 1))
  · rw [recursion2StopIdx_eq_find hex]; exact (Nat.find_spec hex).1
  · rw [recursion2StopIdx_eq_one hex]

@[simp, grind =] theorem recursion1StopIdx_zero_right (h ε : ℝ) :
    recursion1StopIdx h 0 ε = 1 := by
  have hex : ∃ k : ℕ,
      1 ≤ k ∧ (recursion1E 0 k < ε ∨ recursion1S h 0 k ≤ recursion1S h 0 (k - 1)) :=
    ⟨1, le_rfl, Or.inr (by simp)⟩
  rw [recursion1StopIdx_eq_find hex]
  exact le_antisymm (Nat.find_min' hex ⟨le_rfl, Or.inr (by simp)⟩) (Nat.find_spec hex).1

@[simp, grind =] theorem recursion2StopIdx_zero_right (h ε : ℝ) :
    recursion2StopIdx h 0 ε = 1 := by
  have hex : ∃ k : ℕ,
      1 ≤ k ∧ (recursion2E h 0 k < ε ∨ recursion2S h 0 k ≤ recursion2S h 0 (k - 1)) :=
    ⟨1, le_rfl, Or.inr (by simp)⟩
  rw [recursion2StopIdx_eq_find hex]
  exact le_antisymm (Nat.find_min' hex ⟨le_rfl, Or.inr (by simp)⟩) (Nat.find_spec hex).1

@[simp, grind =] theorem recursion2StopIdx_zero_left (r ε : ℝ) :
    recursion2StopIdx 0 r ε = 1 := by
  have hex : ∃ k : ℕ,
      1 ≤ k ∧ (recursion2E 0 r k < ε ∨ recursion2S 0 r k ≤ recursion2S 0 r (k - 1)) :=
    ⟨1, le_rfl, Or.inr (by simp)⟩
  rw [recursion2StopIdx_eq_find hex]
  exact le_antisymm (Nat.find_min' hex ⟨le_rfl, Or.inr (by simp)⟩) (Nat.find_spec hex).1

/-- For `0 < ε`, `recursion1StopIdx h r ε` satisfies the stopping condition and is minimal among
all `k ≥ 1`. -/
theorem recursion1StopIdx_spec {ε : ℝ} (hε : 0 < ε) (h r : ℝ) :
    1 ≤ recursion1StopIdx h r ε ∧
      (recursion1E r (recursion1StopIdx h r ε) < ε ∨
        recursion1S h r (recursion1StopIdx h r ε) ≤
          recursion1S h r (recursion1StopIdx h r ε - 1)) := by
  have hex := exists_recursion1Stop h r hε
  rw [recursion1StopIdx_eq_find hex]
  exact Nat.find_spec hex

theorem recursion1StopIdx_min {ε : ℝ} (hε : 0 < ε) (h r : ℝ) {m : ℕ}
    (hm1 : 1 ≤ m) (hmlt : m < recursion1StopIdx h r ε) :
    ε ≤ recursion1E r m ∧ recursion1S h r (m - 1) < recursion1S h r m := by
  have hex := exists_recursion1Stop h r hε
  rw [recursion1StopIdx_eq_find hex] at hmlt
  have hnot := Nat.find_min hex hmlt
  exact ⟨le_of_not_gt fun hlt ↦ hnot ⟨hm1, Or.inl hlt⟩,
    lt_of_not_ge fun hle ↦ hnot ⟨hm1, Or.inr hle⟩⟩

/-- For `0 < ε`, `recursion2StopIdx h r ε` satisfies the stopping condition and is minimal among
all `k ≥ 1`. -/
theorem recursion2StopIdx_spec {ε : ℝ} (hε : 0 < ε) (h r : ℝ) :
    1 ≤ recursion2StopIdx h r ε ∧
      (recursion2E h r (recursion2StopIdx h r ε) < ε ∨
        recursion2S h r (recursion2StopIdx h r ε) ≤
          recursion2S h r (recursion2StopIdx h r ε - 1)) := by
  have hex := exists_recursion2Stop h r hε
  rw [recursion2StopIdx_eq_find hex]
  exact Nat.find_spec hex

theorem recursion2StopIdx_min {ε : ℝ} (hε : 0 < ε) (h r : ℝ) {m : ℕ}
    (hm1 : 1 ≤ m) (hmlt : m < recursion2StopIdx h r ε) :
    ε ≤ recursion2E h r m ∧ recursion2S h r (m - 1) < recursion2S h r m := by
  have hex := exists_recursion2Stop h r hε
  rw [recursion2StopIdx_eq_find hex] at hmlt
  have hnot := Nat.find_min hex hmlt
  exact ⟨le_of_not_gt fun hlt ↦ hnot ⟨hm1, Or.inl hlt⟩,
    lt_of_not_ge fun hle ↦ hnot ⟨hm1, Or.inr hle⟩⟩

/-- Unconditional `ε`-accuracy guarantee for the upper-gamma recursion at `recursion1StopIdx`. -/
theorem abs_sgn_mul_recursion1S_stop_sub_owensT_lt {ε : ℝ} (hε : 0 < ε) (h r : ℝ) :
    |sgn r * recursion1S h r (recursion1StopIdx h r ε) - Real.owensT h r| < ε := by
  obtain ⟨hk1, hk_or⟩ := recursion1StopIdx_spec hε h r
  rcases eq_or_ne r 0 with rfl | hr
  · simpa using hε
  · have he_lt : recursion1E r (recursion1StopIdx h r ε) < ε :=
      hk_or.resolve_right (not_le.mpr (strictMono_recursion1S h hr (by omega)))
    exact (abs_sgn_mul_recursion1S_sub_owensT_le h r _).trans_lt he_lt

/-- Unconditional `ε`-accuracy guarantee for the lower-gamma recursion at `recursion2StopIdx`. -/
theorem abs_arctan_sub_sgn_mul_recursion2S_stop_sub_owensT_lt {ε : ℝ} (hε : 0 < ε) (h r : ℝ) :
    |Real.arctan r / (2 * Real.pi) - sgn r * recursion2S h r (recursion2StopIdx h r ε) -
        Real.owensT h r| < ε := by
  obtain ⟨hk1, hk_or⟩ := recursion2StopIdx_spec hε h r
  rcases eq_or_ne r 0 with rfl | hr
  · simpa using hε
  · rcases eq_or_ne h 0 with rfl | hh
    · simpa [Real.owensT_zero_left] using hε
    · have he_lt : recursion2E h r (recursion2StopIdx h r ε) < ε :=
        hk_or.resolve_right (not_le.mpr (strictMono_recursion2S hh hr (by omega)))
      exact (abs_arctan_sub_sgn_mul_recursion2S_sub_owensT_le h r _).trans_lt he_lt

theorem abs_neg_sgn_mul_recursion2SMod_stop_sub_owensT_lt {ε : ℝ} (hε : 0 < ε) (h r : ℝ) :
    |-(sgn r * recursion2SMod h r (recursion2StopIdx h r ε)) - Real.owensT h r| < ε := by
  convert abs_arctan_sub_sgn_mul_recursion2S_stop_sub_owensT_lt hε h r using 2
  rw [sgn_mul_recursion2SMod_eq, sgn_mul_recursion2S_eq]; ring

/-! ### 3. Bracketing Approximations $\tilde{\Phi}_\varrho^2(h, 0)$ and
$\hat{\Phi}_\varrho^2(h, 0)$ -/

/-- Upper-gamma series approximation $\tilde{\Phi}_\varrho^2(h, 0)$ obtained by omitting the
remainder in the direct representation when $|r| \le 1$ and in the reciprocal-slope representation
when $|r| > 1$ ($r = \varrho / \sqrt{1 - \varrho^2}$). -/
def tildePhiApprox (ρ h : ℝ) (n : ℤ) : ℝ :=
  let r := corrToSlope ρ
  if |r| ≤ 1 then
    1 / 2 * cdf (gaussianReal 0 1) h +
      r * upperGammaPartialSum h r n / (2 * Real.pi * (1 + r ^ 2))
  else
    1 / 2 * cdf (gaussianReal 0 1) (r * h) +
      cdf (gaussianReal 0 1) h * (1 - cdf (gaussianReal 0 1) (r * h)) -
      r * upperGammaPartialSum (r * h) (1 / r) n / (2 * Real.pi * (1 + r ^ 2)) - signBeta r

theorem tildePhiApprox_def (ρ h : ℝ) (n : ℤ) :
    tildePhiApprox ρ h n =
      let r := corrToSlope ρ
      if |r| ≤ 1 then
        1 / 2 * cdf (gaussianReal 0 1) h +
          r * upperGammaPartialSum h r n / (2 * Real.pi * (1 + r ^ 2))
      else
        1 / 2 * cdf (gaussianReal 0 1) (r * h) +
          cdf (gaussianReal 0 1) h * (1 - cdf (gaussianReal 0 1) (r * h)) -
          r * upperGammaPartialSum (r * h) (1 / r) n / (2 * Real.pi * (1 + r ^ 2)) -
          signBeta r := by rfl

/-- Lower-gamma series approximation $\hat{\Phi}_\varrho^2(h, 0)$ obtained by omitting the
remainder in the direct representation when $|r| \le 1$ and in the reciprocal-slope representation
when $|r| > 1$ ($r = \varrho / \sqrt{1 - \varrho^2}$). -/
def hatPhiApprox (ρ h : ℝ) (n : ℤ) : ℝ :=
  let r := corrToSlope ρ
  if |r| ≤ 1 then
    1 / 2 * cdf (gaussianReal 0 1) h + Real.arctan r / (2 * Real.pi) -
      r * lowerGammaPartialSum h r n / (2 * Real.pi * (1 + r ^ 2))
  else
    1 / 2 * cdf (gaussianReal 0 1) (r * h) +
      cdf (gaussianReal 0 1) h * (1 - cdf (gaussianReal 0 1) (r * h)) -
      Real.arctan (1 / r) / (2 * Real.pi) +
      r * lowerGammaPartialSum (r * h) (1 / r) n / (2 * Real.pi * (1 + r ^ 2)) - signBeta r

theorem hatPhiApprox_def (ρ h : ℝ) (n : ℤ) :
    hatPhiApprox ρ h n =
      let r := corrToSlope ρ
      if |r| ≤ 1 then
        1 / 2 * cdf (gaussianReal 0 1) h + Real.arctan r / (2 * Real.pi) -
          r * lowerGammaPartialSum h r n / (2 * Real.pi * (1 + r ^ 2))
      else
        1 / 2 * cdf (gaussianReal 0 1) (r * h) +
          cdf (gaussianReal 0 1) h * (1 - cdf (gaussianReal 0 1) (r * h)) -
          Real.arctan (1 / r) / (2 * Real.pi) +
          r * lowerGammaPartialSum (r * h) (1 / r) n / (2 * Real.pi * (1 + r ^ 2)) -
          signBeta r := by rfl

private lemma sgn_one_div_of_ne_zero {r : ℝ} (hr : r ≠ 0) : sgn (1 / r) = sgn r := by
  rcases lt_or_gt_of_ne hr with hlt | hgt
  · rw [sgn_of_neg hlt, sgn_of_neg (one_div_neg.mpr hlt)]
  · rw [sgn_of_pos hgt, sgn_of_pos (one_div_pos.mpr hgt)]

private lemma inv_mul_div_two_pi_one_add_sq {r : ℝ} (hr : r ≠ 0) (s : ℝ) :
    (1 / r) * s / (2 * Real.pi * (1 + (1 / r) ^ 2)) = r * s / (2 * Real.pi * (1 + r ^ 2)) := by
  have hd : 1 + r ^ 2 ≠ 0 := by positivity
  field_simp [hr, hd]; ring

/-- On nonnegative integer truncations `n = (k : ℤ)`, `tildePhiApprox` and `hatPhiApprox` coincide
with the formulas driven by `recursion1S` and `recursion2SMod`. -/
theorem approx_natCast_eq_recursion (ρ h : ℝ) (k : ℕ) :
    (tildePhiApprox ρ h k =
      let r := corrToSlope ρ
      if |r| ≤ 1 then 1 / 2 * cdf (gaussianReal 0 1) h + sgn r * recursion1S h r k
      else 1 / 2 * cdf (gaussianReal 0 1) (r * h) +
        cdf (gaussianReal 0 1) h * (1 - cdf (gaussianReal 0 1) (r * h)) -
        sgn (1 / r) * recursion1S (r * h) (1 / r) k - signBeta r) ∧
    (hatPhiApprox ρ h k =
      let r := corrToSlope ρ
      if |r| ≤ 1 then 1 / 2 * cdf (gaussianReal 0 1) h - sgn r * recursion2SMod h r k
      else 1 / 2 * cdf (gaussianReal 0 1) (r * h) +
        cdf (gaussianReal 0 1) h * (1 - cdf (gaussianReal 0 1) (r * h)) +
        sgn (1 / r) * recursion2SMod (r * h) (1 / r) k - signBeta r) := by
  constructor
  · rw [tildePhiApprox_def]; dsimp only; split_ifs with hr1
    · rw [sgn_mul_recursion1S_eq]
    · have hr : corrToSlope ρ ≠ 0 := fun h0 ↦ hr1 (by rw [h0, abs_zero]; exact zero_le_one)
      rw [sgn_mul_recursion1S_eq, inv_mul_div_two_pi_one_add_sq hr]
  · rw [hatPhiApprox_def]; dsimp only; split_ifs with hr1
    · rw [sgn_mul_recursion2SMod_eq]; ring
    · have hr : corrToSlope ρ ≠ 0 := fun h0 ↦ hr1 (by rw [h0, abs_zero]; exact zero_le_one)
      rw [sgn_mul_recursion2SMod_eq, inv_mul_div_two_pi_one_add_sq hr]; ring

private lemma bivariateNormalCDF_eq_tilde_and_hat_of_le_one {ρ : ℝ} (hρ : |ρ| < 1)
    (hr1 : |corrToSlope ρ| ≤ 1) (h : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    bivariateNormalCDF ρ h 0 =
      tildePhiApprox ρ h n + sgn (corrToSlope ρ) * upperGammaRemainder h (corrToSlope ρ) n ∧
    bivariateNormalCDF ρ h 0 =
      hatPhiApprox ρ h n - sgn (corrToSlope ρ) * lowerGammaRemainder h (corrToSlope ρ) n := by
  rw [bivariateNormalCDF_zero_right_eq_owensT hρ, tildePhiApprox_def, hatPhiApprox_def]
  dsimp only
  rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hr1 hnot,
    ite_eq_left_iff.mpr fun hnot ↦ absurd hr1 hnot]
  exact ⟨by linarith [owensT_eq_upperGammaPartialSum_add_remainder h (corrToSlope ρ) hn],
    by linarith [owensT_eq_lowerGammaPartialSum_sub_remainder h (corrToSlope ρ) hn]⟩

private lemma bivariateNormalCDF_eq_tilde_and_hat_of_one_lt {ρ : ℝ} (hρ : |ρ| < 1)
    (hr1 : 1 < |corrToSlope ρ|) (h : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    bivariateNormalCDF ρ h 0 = tildePhiApprox ρ h n -
      sgn (corrToSlope ρ) * upperGammaRemainder (corrToSlope ρ * h) (1 / corrToSlope ρ) n ∧
    bivariateNormalCDF ρ h 0 = hatPhiApprox ρ h n +
      sgn (corrToSlope ρ) * lowerGammaRemainder (corrToSlope ρ * h) (1 / corrToSlope ρ) n := by
  set r := corrToSlope ρ
  have hr : r ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hr1; linarith
  have hshift := owensT_add_owensT_inv h hr
  have hup := owensT_eq_upperGammaPartialSum_add_remainder (r * h) (1 / r) hn
  have hlow := owensT_eq_lowerGammaPartialSum_sub_remainder (r * h) (1 / r) hn
  rw [sgn_one_div_of_ne_zero hr, inv_mul_div_two_pi_one_add_sq hr] at hup hlow
  rw [bivariateNormalCDF_zero_right_eq_owensT hρ, tildePhiApprox_def, hatPhiApprox_def]
  dsimp only
  rw [ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hr1),
    ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hr1)]
  exact ⟨by linarith, by linarith⟩

/-- Ordered bracketing when `|corrToSlope ρ| ≤ 1` and `0 ≤ corrToSlope ρ`. -/
theorem tildePhiApprox_le_bivariateNormalCDF_le_hatPhiApprox {ρ : ℝ} (hρ : |ρ| < 1)
    (hr1 : |corrToSlope ρ| ≤ 1) (hr0 : 0 ≤ corrToSlope ρ) (h : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    tildePhiApprox ρ h n ≤ bivariateNormalCDF ρ h 0 ∧
      bivariateNormalCDF ρ h 0 ≤ hatPhiApprox ρ h n := by
  obtain ⟨ht, hh⟩ := bivariateNormalCDF_eq_tilde_and_hat_of_le_one hρ hr1 h hn
  rw [sgn_of_nonneg hr0, one_mul] at ht hh
  exact ⟨by linarith [(upperGammaRemainder_bounds h (corrToSlope ρ) hn).1],
    by linarith [(lowerGammaRemainder_bounds h (corrToSlope ρ) hn).1]⟩

/-- Ordered bracketing when `|corrToSlope ρ| ≤ 1` and `corrToSlope ρ < 0`. -/
theorem hatPhiApprox_le_bivariateNormalCDF_le_tildePhiApprox {ρ : ℝ} (hρ : |ρ| < 1)
    (hr1 : |corrToSlope ρ| ≤ 1) (hr0 : corrToSlope ρ < 0) (h : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    hatPhiApprox ρ h n ≤ bivariateNormalCDF ρ h 0 ∧
      bivariateNormalCDF ρ h 0 ≤ tildePhiApprox ρ h n := by
  obtain ⟨ht, hh⟩ := bivariateNormalCDF_eq_tilde_and_hat_of_le_one hρ hr1 h hn
  rw [sgn_of_neg hr0, neg_one_mul] at ht hh
  exact ⟨by linarith [(lowerGammaRemainder_bounds h (corrToSlope ρ) hn).1],
    by linarith [(upperGammaRemainder_bounds h (corrToSlope ρ) hn).1]⟩

/-- Ordered bracketing in the transformed regime `1 < |corrToSlope ρ|`. -/
theorem transformed_approx_bracketing {ρ : ℝ} (hρ : |ρ| < 1)
    (hr1 : 1 < |corrToSlope ρ|) (h : ℝ) {n : ℤ} (hn : -1 ≤ n) :
    (0 < corrToSlope ρ →
      hatPhiApprox ρ h n ≤ bivariateNormalCDF ρ h 0 ∧
        bivariateNormalCDF ρ h 0 ≤ tildePhiApprox ρ h n) ∧
    (corrToSlope ρ < 0 →
      tildePhiApprox ρ h n ≤ bivariateNormalCDF ρ h 0 ∧
        bivariateNormalCDF ρ h 0 ≤ hatPhiApprox ρ h n) := by
  obtain ⟨ht, hh⟩ := bivariateNormalCDF_eq_tilde_and_hat_of_one_lt hρ hr1 h hn
  set r := corrToSlope ρ
  have hu0 := (upperGammaRemainder_bounds (r * h) (1 / r) hn).1
  have hl0 := (lowerGammaRemainder_bounds (r * h) (1 / r) hn).1
  exact ⟨fun hpos ↦ by rw [sgn_of_pos hpos, one_mul] at ht hh; exact ⟨by linarith, by linarith⟩,
    fun hneg ↦ by rw [sgn_of_neg hneg, neg_one_mul] at ht hh; exact ⟨by linarith, by linarith⟩⟩

/-- Universal two-sided bracketing across all `|ρ| < 1`, `h : ℝ`, and `-1 ≤ n`. -/
theorem min_approx_le_bivariateNormalCDF_le_max_approx {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ)
    {n : ℤ} (hn : -1 ≤ n) :
    min (tildePhiApprox ρ h n) (hatPhiApprox ρ h n) ≤ bivariateNormalCDF ρ h 0 ∧
      bivariateNormalCDF ρ h 0 ≤ max (tildePhiApprox ρ h n) (hatPhiApprox ρ h n) := by
  rcases le_or_gt |corrToSlope ρ| 1 with hr1 | hr1
  · rcases le_or_gt 0 (corrToSlope ρ) with hr0 | hr0
    · obtain ⟨h1, h2⟩ := tildePhiApprox_le_bivariateNormalCDF_le_hatPhiApprox hρ hr1 hr0 h hn
      exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
    · obtain ⟨h1, h2⟩ := hatPhiApprox_le_bivariateNormalCDF_le_tildePhiApprox hρ hr1 hr0 h hn
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩
  · obtain ⟨hpos_br, hneg_br⟩ := transformed_approx_bracketing hρ hr1 h hn
    have hr_ne : corrToSlope ρ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hr1; linarith
    rcases lt_or_gt_of_ne hr_ne with hneg | hpos
    · obtain ⟨h1, h2⟩ := hneg_br hneg
      exact ⟨(min_le_left _ _).trans h1, h2.trans (le_max_right _ _)⟩
    · obtain ⟨h1, h2⟩ := hpos_br hpos
      exact ⟨(min_le_right _ _).trans h1, h2.trans (le_max_left _ _)⟩

/-- A posteriori bracketing error bound for `tildePhiApprox` without explicit remainder bounds. -/
theorem abs_bivariateNormalCDF_sub_tildePhiApprox_le {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ)
    {n : ℤ} (hn : -1 ≤ n) :
    |bivariateNormalCDF ρ h 0 - tildePhiApprox ρ h n| ≤
      |hatPhiApprox ρ h n - tildePhiApprox ρ h n| := by
  obtain ⟨hmin, hmax⟩ := min_approx_le_bivariateNormalCDF_le_max_approx hρ h hn
  rcases le_total (tildePhiApprox ρ h n) (hatPhiApprox ρ h n) with hle | hge
  · rw [min_eq_left hle] at hmin; rw [max_eq_right hle] at hmax
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_right hge] at hmin; rw [max_eq_left hge] at hmax
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

theorem abs_bivariateNormalCDF_sub_hatPhiApprox_le {ρ : ℝ} (hρ : |ρ| < 1) (h : ℝ)
    {n : ℤ} (hn : -1 ≤ n) :
    |bivariateNormalCDF ρ h 0 - hatPhiApprox ρ h n| ≤
      |hatPhiApprox ρ h n - tildePhiApprox ρ h n| := by
  obtain ⟨hmin, hmax⟩ := min_approx_le_bivariateNormalCDF_le_max_approx hρ h hn
  rcases le_total (tildePhiApprox ρ h n) (hatPhiApprox ρ h n) with hle | hge
  · rw [min_eq_left hle] at hmin; rw [max_eq_right hle] at hmax
    rw [abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_right hge] at hmin; rw [max_eq_left hge] at hmax
    rw [abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; linarith

/-! ### 4. Gamma Median Bounds and Series Speed Comparison -/

/-- Median $\nu_k$ of the gamma distribution with shape $k + 1$ and unit rate. -/
def gammaShapeMedian (k : ℕ) : ℝ := (gammaMeasure ((k : ℝ) + 1) 1).quantile (1 / 2)

theorem gammaShapeMedian_def (k : ℕ) :
    gammaShapeMedian k = (gammaMeasure ((k : ℝ) + 1) 1).quantile (1 / 2) := by rfl
theorem gammaShapeMedian_eq_inverseRegularizedGamma (k : ℕ) :
    gammaShapeMedian k = inverseRegularizedGamma ((k : ℝ) + 1) (1 / 2) := by
  rw [gammaShapeMedian_def, ← inverseRegularizedGamma_eq_quantile (by positivity)]
theorem cdf_gammaMeasure_nat_add_one (k : ℕ) (x : ℝ) :
    cdf (gammaMeasure ((k : ℝ) + 1) 1) x = regularizedGamma ((k : ℝ) + 1) x := by
  rw [cdf_gammaMeasure_eq (by positivity) zero_lt_one x, one_mul]

/-- Sharp Chen–Rubin bounds `k + 2 / 3 < gammaShapeMedian k < k + 1` for every `k : ℕ`. -/
theorem gammaShapeMedian_bounds (k : ℕ) :
    (k : ℝ) + 2 / 3 < gammaShapeMedian k ∧ gammaShapeMedian k < (k : ℝ) + 1 := by
  rw [gammaShapeMedian_def]
  have hlow := ProbabilityTheory.sub_one_third_lt_quantile_gammaMeasure_one_one_half
    (α := (k : ℝ) + 1) (by positivity)
  exact ⟨by linarith,
    ProbabilityTheory.quantile_gammaMeasure_one_one_half_lt_self (by positivity)⟩

@[simp, grind =] theorem regularizedGamma_gammaShapeMedian (k : ℕ) :
    regularizedGamma ((k : ℝ) + 1) (gammaShapeMedian k) = 1 / 2 := by
  rw [gammaShapeMedian_eq_inverseRegularizedGamma]
  exact regularizedGamma_inverseRegularizedGamma (by positivity) (by norm_num)

/-- Exact median comparison: `q ≤ gammaShapeMedian k` iff `P(k + 1, q) ≤ Q(k + 1, q)`. -/
theorem le_gammaShapeMedian_iff (k : ℕ) (q : ℝ) :
    q ≤ gammaShapeMedian k ↔
      regularizedGamma ((k : ℝ) + 1) q ≤ Real.regularizedUpperGamma ((k : ℝ) + 1) q := by
  have hlt : gammaShapeMedian k < q ↔ (1 / 2 : ℝ) < regularizedGamma ((k : ℝ) + 1) q := by
    rw [gammaShapeMedian_eq_inverseRegularizedGamma]
    exact inverseRegularizedGamma_lt_iff (by positivity) (by norm_num)
  have hhalf : q ≤ gammaShapeMedian k ↔ regularizedGamma ((k : ℝ) + 1) q ≤ 1 / 2 := by
    rw [← not_lt, hlt, not_lt]
  have hsum := Real.regularizedGamma_add_regularizedUpperGamma
    (by positivity : (0 : ℝ) < (k : ℝ) + 1) q
  rw [hhalf]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

theorem lowerGammaSeriesCoeff_le_upperGammaSeriesCoeff_iff (k : ℕ) (q : ℝ) :
    lowerGammaSeriesCoeff q k ≤ upperGammaSeriesCoeff q k ↔ q ≤ gammaShapeMedian k := by
  rw [lowerGammaSeriesCoeff_def, upperGammaSeriesCoeff_def,
    mul_le_mul_iff_right₀ (evenOddDoubleFactorialRatio_pos k), ← le_gammaShapeMedian_iff]

theorem lowerGammaSeriesCoeff_le_upperGammaSeriesCoeff_of_le_median {k : ℕ} {q : ℝ}
    (hq : q ≤ gammaShapeMedian k) :
    lowerGammaSeriesCoeff q k ≤ upperGammaSeriesCoeff q k :=
  (lowerGammaSeriesCoeff_le_upperGammaSeriesCoeff_iff k q).mpr hq

/-! ### 5. Gautschi's Inequality, Asymptotic Convergence Rates, and Section 6 Thresholds -/

private lemma strict_jensen_log {x y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y)
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    a * Real.log x + b * Real.log y < Real.log (a * x + b * y) := by
  set z : ℝ := a * x + b * y
  have hz : 0 < z := by positivity
  have hxz_ne : x / z ≠ 1 := by
    intro h1
    have hxz : x = a * x + b * y := (div_eq_one_iff_eq hz.ne').mp h1
    apply hxy
    have h0 : b * (y - x) = 0 := calc
      b * (y - x) = (a * x + b * y) - (a + b) * x := by ring
      _ = x - 1 * x := by rw [← hxz, hab]
      _ = 0 := by ring
    exact (sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hb.ne')).symm
  have hlog_ne : Real.log (x / z) ≠ 0 := fun hl0 ↦
    hxz_ne (by rw [← Real.exp_log (div_pos hx hz), hl0, Real.exp_zero])
  have h1 : Real.log (x / z) + 1 < x / z := by
    simpa [Real.exp_log (div_pos hx hz)] using Real.add_one_lt_exp hlog_ne
  have h2 : Real.log (y / z) + 1 ≤ y / z := by
    simpa [Real.exp_log (div_pos hy hz)] using Real.add_one_le_exp (Real.log (y / z))
  have hcomb : a * (Real.log (x / z) + 1) + b * (Real.log (y / z) + 1) <
      a * (x / z) + b * (y / z) :=
    add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb.le)
  have hrhs : a * (x / z) + b * (y / z) = 1 := by
    dsimp [z] at hz ⊢; field_simp [hz.ne']
  rw [hrhs, Real.log_div hx.ne' hz.ne', Real.log_div hy.ne' hz.ne'] at hcomb
  linear_combination hcomb - (1 - Real.log z) * hab

/-- Strict logarithmic convexity of `Real.Gamma` on `(0, ∞)`. -/
theorem strictConvexOn_log_Gamma : StrictConvexOn ℝ (Set.Ioi 0) (Real.log ∘ Real.Gamma) := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simp only [Set.mem_Ioi] at hx hy
  simp only [Function.comp_apply, smul_eq_mul]
  set z : ℝ := a * x + b * y
  have hz : 0 < z := by positivity
  have hconv := Real.convexOn_log_Gamma.2 (Set.mem_Ioi.mpr (by linarith : 0 < x + 1))
    (Set.mem_Ioi.mpr (by linarith : 0 < y + 1)) ha.le hb.le hab
  simp only [Function.comp_apply, smul_eq_mul,
    show a * (x + 1) + b * (y + 1) = z + 1 by dsimp [z]; linear_combination hab] at hconv
  have hstep : ∀ u : ℝ, 0 < u →
      Real.log (Real.Gamma (u + 1)) = Real.log u + Real.log (Real.Gamma u) := fun u hu ↦ by
    rw [Real.Gamma_add_one hu.ne', Real.log_mul hu.ne' (Real.Gamma_pos_of_pos hu).ne']
  rw [hstep x hx, hstep y hy, hstep z hz] at hconv
  linarith [strict_jensen_log hx hy hxy ha hb hab]

/-- Gautschi's strict gamma-ratio inequality for `0 < x` and `0 < s < 1`:
`x ^ (1 - s) < Γ(x + 1) / Γ(x + s) < (x + 1) ^ (1 - s)`. -/
theorem gautschi_gamma_bounds {x s : ℝ} (hx : 0 < x) (hs0 : 0 < s) (hs1 : s < 1) :
    x ^ (1 - s) < Real.Gamma (x + 1) / Real.Gamma (x + s) ∧
      Real.Gamma (x + 1) / Real.Gamma (x + s) < (x + 1) ^ (1 - s) := by
  have hxs : 0 < x + s := by linarith
  have hx1 : 0 < x + 1 := by linarith
  have h1s : 0 < 1 - s := sub_pos.mpr hs1
  have hdiv_pos : 0 < Real.Gamma (x + 1) / Real.Gamma (x + s) :=
    div_pos (Real.Gamma_pos_of_pos hx1) (Real.Gamma_pos_of_pos hxs)
  constructor
  · have hc := strictConvexOn_log_Gamma.2 (Set.mem_Ioi.mpr hx) (Set.mem_Ioi.mpr hx1) (by linarith)
      h1s hs0 (by ring)
    simp only [Function.comp_apply, smul_eq_mul,
      show (1 - s) * x + s * (x + 1) = x + s by ring] at hc
    rw [Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne'] at hc
    have hlog : Real.log (x ^ (1 - s)) < Real.log (Real.Gamma (x + 1) / Real.Gamma (x + s)) := by
      rw [Real.log_rpow hx,
        Real.log_div (Real.Gamma_pos_of_pos hx1).ne' (Real.Gamma_pos_of_pos hxs).ne',
        Real.Gamma_add_one hx.ne', Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne']
      linarith
    exact (Real.log_lt_log_iff (Real.rpow_pos_of_pos hx _) hdiv_pos).mp hlog
  · have hc := strictConvexOn_log_Gamma.2 (Set.mem_Ioi.mpr hxs)
      (Set.mem_Ioi.mpr (by linarith : 0 < x + s + 1)) (by linarith) hs0 h1s (by ring)
    simp only [Function.comp_apply, smul_eq_mul,
      show s * (x + s) + (1 - s) * (x + s + 1) = x + 1 by ring] at hc
    rw [Real.Gamma_add_one hxs.ne', Real.log_mul hxs.ne' (Real.Gamma_pos_of_pos hxs).ne'] at hc
    have hlt_log : Real.log (x + s) < Real.log (x + 1) := Real.log_lt_log hxs (by linarith)
    have hlog :
        Real.log (Real.Gamma (x + 1) / Real.Gamma (x + s)) < Real.log ((x + 1) ^ (1 - s)) := by
      rw [Real.log_rpow hx1,
        Real.log_div (Real.Gamma_pos_of_pos hx1).ne' (Real.Gamma_pos_of_pos hxs).ne']
      nlinarith
    exact (Real.log_lt_log_iff hdiv_pos (Real.rpow_pos_of_pos hx1 _)).mp hlog

/-- Specialization of `gautschi_gamma_bounds` at `s = 1 / 2` and `x = k` recovering the strict
Wallis–Gautschi bounds on `evenOddDoubleFactorialRatio k`. -/
theorem wallis_bounds_of_gautschi (k : ℕ) :
    √((k : ℝ) * Real.pi) / (2 * (k : ℝ) + 1) < evenOddDoubleFactorialRatio k ∧
      evenOddDoubleFactorialRatio k < √(((k : ℝ) + 1) * Real.pi) / (2 * (k : ℝ) + 1) := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, Real.sqrt_zero, mul_zero, zero_add, one_mul, div_one,
      evenOddDoubleFactorialRatio_zero]
    exact ⟨zero_lt_one, by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])⟩
  | succ m =>
    set k := m + 1
    have hk : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
    obtain ⟨hlow, hhigh⟩ := gautschi_gamma_bounds hk (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hlow hhigh
    have hfac : Real.Gamma ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) + 1 / 2) *
        (√Real.pi / (2 * (k : ℝ) + 1)) = evenOddDoubleFactorialRatio k := by
      rw [Real.Gamma_nat_eq_factorial k, gamma_nat_add_one_half_eq_doubleFactorial k,
        evenOddDoubleFactorialRatio_eq_two_pow_mul_factorial_div k]
      have hodd : ((2 * k + 1)‼ : ℝ) = (2 * (k : ℝ) + 1) * ((2 * k - 1)‼ : ℝ) := by
        dsimp [k]
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, Nat.doubleFactorial_add_two,
          show 2 * (m + 1) - 1 = 2 * m + 1 by omega]
        push_cast; ring
      have hsqpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have h2pow : (2 : ℝ) ^ k ≠ 0 := by positivity
      have hd1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
      have hd2 : ((2 * k - 1)‼ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos _).ne'
      rw [hodd]; field_simp [hsqpi, h2pow, hd1, hd2]
    have hmul_pos : 0 < √Real.pi / (2 * (k : ℝ) + 1) := by positivity
    refine ⟨?_, ?_⟩
    · rw [Real.sqrt_mul hk.le, mul_div_assoc, ← hfac]
      exact mul_lt_mul_of_pos_right hlow hmul_pos
    · rw [Real.sqrt_mul (by positivity), mul_div_assoc, ← hfac]
      exact mul_lt_mul_of_pos_right hhigh hmul_pos

private lemma min_sq_div_pow_eq (r : ℝ) (k : ℕ) :
    (min (r ^ 2) 1 / (1 + r ^ 2)) ^ k = min (r ^ (2 * k)) 1 / (1 + r ^ 2) ^ k := by
  rw [div_pow]; congr 1
  rcases le_total (r ^ 2) 1 with hle | hge
  · rw [min_eq_left hle, ← pow_mul]
    exact (min_eq_left (by rw [pow_mul]; exact pow_le_one₀ (sq_nonneg r) hle)).symm
  · rw [min_eq_right hge, one_pow]
    exact (min_eq_right (by rw [pow_mul]; exact one_le_pow₀ hge)).symm

/-- Accelerated squared-correlation identity `min (ρ^2) (1 - ρ^2) = min (r^2) 1 / (1 + r^2)`. -/
theorem min_corr_sq_one_sub_sq {ρ : ℝ} (hρ : |ρ| < 1) :
    min (ρ ^ 2) (1 - ρ ^ 2) = min (corrToSlope ρ ^ 2) 1 / (1 + corrToSlope ρ ^ 2) := by
  set r := corrToSlope ρ
  have hr2 : ρ ^ 2 = r ^ 2 / (1 + r ^ 2) := (corrToSlope_sq_div_one_add_sq hρ).symm
  have h1r2 : 1 - r ^ 2 / (1 + r ^ 2) = 1 / (1 + r ^ 2) := by
    have hd : 1 + r ^ 2 ≠ 0 := by positivity
    field_simp [hd]; ring
  rw [hr2, h1r2]
  rcases le_total (r ^ 2) 1 with hle | hge
  · rw [min_eq_left hle, min_eq_left (div_le_div_of_nonneg_right hle (by positivity))]
  · rw [min_eq_right hge, min_eq_right (div_le_div_of_nonneg_right hge (by positivity))]

theorem min_corr_sq_one_sub_sq_pow {ρ : ℝ} (hρ : |ρ| < 1) (k : ℕ) :
    (min (ρ ^ 2) (1 - ρ ^ 2)) ^ k =
      min (corrToSlope ρ ^ (2 * k)) 1 / (1 + corrToSlope ρ ^ 2) ^ k := by
  rw [min_corr_sq_one_sub_sq hρ, min_sq_div_pow_eq]

theorem min_sq_one_div_one_add_sq_le_half (r : ℝ) :
    min (r ^ 2) 1 / (1 + r ^ 2) ≤ 1 / 2 := by
  rw [div_le_iff₀ (by positivity)]
  rcases le_total (r ^ 2) 1 with hle | hge
  · rw [min_eq_left hle]; linarith
  · rw [min_eq_right hge]; linarith

theorem evenOddDoubleFactorialRatio_sqrt_bounds (k : ℕ) :
    1 / (2 * √((k : ℝ) + 1)) < evenOddDoubleFactorialRatio k ∧
      evenOddDoubleFactorialRatio k < √Real.pi / √((k : ℝ) + 1) := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, zero_add, Real.sqrt_one, mul_one, div_one,
      evenOddDoubleFactorialRatio_zero]
    exact ⟨by norm_num, by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith [Real.pi_gt_three])⟩
  | succ m =>
    set k := m + 1
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := mod_cast Nat.succ_pos m
    obtain ⟨hw1, hw2⟩ := evenOddDoubleFactorialRatio_wallis_bounds k
    constructor
    · refine lt_trans ?_ hw1
      rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
      have hsq : (2 * (k : ℝ) + 1) ^ 2 < (√((k : ℝ) * Real.pi) * (2 * √((k : ℝ) + 1))) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have h3 : 3 * ((k : ℝ) * ((k : ℝ) + 1)) < Real.pi * ((k : ℝ) * ((k : ℝ) + 1)) :=
          mul_lt_mul_of_pos_right Real.pi_gt_three (by positivity)
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
    · refine hw2.trans ?_
      rw [Real.sqrt_mul (by positivity), div_lt_div_iff₀ (by positivity) (by positivity)]
      have hsqpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
      have hksq : √((k : ℝ) + 1) * √((k : ℝ) + 1) = (k : ℝ) + 1 :=
        Real.mul_self_sqrt (by positivity)
      nlinarith

/-- Explicit two-sided eventual bounds on the accelerated lower-gamma series term for
`0 ≤ q` and `2 * q ≤ k + 2`. -/
theorem accelerated_lowerGamma_asymptotic_bounds (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q)
    (hqk : 2 * q ≤ (k : ℝ) + 2) (r : ℝ) :
    1 / 2 * ((q ^ (k + 1) * Real.exp (-q) / ((k + 1)! : ℝ)) *
        (min (r ^ (2 * k)) 1 / (√((k : ℝ) + 1) * (1 + r ^ 2) ^ k))) ≤
      lowerGammaSeriesCoeff q k * (min (r ^ 2) 1 / (1 + r ^ 2)) ^ k ∧
    lowerGammaSeriesCoeff q k * (min (r ^ 2) 1 / (1 + r ^ 2)) ^ k ≤
      2 * √Real.pi * ((q ^ (k + 1) * Real.exp (-q) / ((k + 1)! : ℝ)) *
        (min (r ^ (2 * k)) 1 / (√((k : ℝ) + 1) * (1 + r ^ 2) ^ k))) := by
  obtain ⟨hm1, hm2⟩ := regularizedGamma_mitrinovic_bounds k hq0 (by linarith)
  obtain ⟨hr1, hr2⟩ := evenOddDoubleFactorialRatio_sqrt_bounds k
  have hmin0 : 0 ≤ min (r ^ (2 * k)) 1 := le_min (by rw [pow_mul]; positivity) zero_le_one
  have hp0 : 0 ≤ min (r ^ (2 * k)) 1 / (1 + r ^ 2) ^ k := div_nonneg hmin0 (by positivity)
  have hqfac0 : 0 ≤ q ^ (k + 1) * Real.exp (-q) / ((k + 1)! : ℝ) :=
    div_nonneg (mul_nonneg (pow_nonneg hq0 _) (Real.exp_nonneg _)) (Nat.cast_nonneg _)
  rw [lowerGammaSeriesCoeff_def, min_sq_div_pow_eq]
  refine ⟨?_, ?_⟩
  · refine (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hr1.le hm1 hqfac0 (evenOddDoubleFactorialRatio_nonneg k)) hp0)
  · have hprod := mul_le_mul hr2.le hm2 (regularizedGamma_nonneg _ _) (by positivity)
    exact (mul_le_mul_of_nonneg_right hprod hp0).trans_eq (by ring)

/-- Explicit two-sided eventual bounds on the accelerated upper-gamma series term for
`0 ≤ q` and `2 * q ≤ k + 2`. -/
theorem accelerated_upperGamma_asymptotic_bounds (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q)
    (hqk : 2 * q ≤ (k : ℝ) + 2) (r : ℝ) :
    Real.exp (-1) / 2 * (min (r ^ (2 * k)) 1 / (√((k : ℝ) + 1) * (1 + r ^ 2) ^ k)) ≤
      upperGammaSeriesCoeff q k * (min (r ^ 2) 1 / (1 + r ^ 2)) ^ k ∧
    upperGammaSeriesCoeff q k * (min (r ^ 2) 1 / (1 + r ^ 2)) ^ k ≤
      √Real.pi * (min (r ^ (2 * k)) 1 / (√((k : ℝ) + 1) * (1 + r ^ 2) ^ k)) := by
  obtain ⟨hr1, hr2⟩ := evenOddDoubleFactorialRatio_sqrt_bounds k
  have hmin0 : 0 ≤ min (r ^ (2 * k)) 1 := le_min (by rw [pow_mul]; positivity) zero_le_one
  have hp0 : 0 ≤ min (r ^ (2 * k)) 1 / (1 + r ^ 2) ^ k := div_nonneg hmin0 (by positivity)
  have hQ_ge : Real.exp (-1) ≤ Real.regularizedUpperGamma ((k : ℝ) + 1) q := by
    cases k with
    | zero =>
      rw [Nat.cast_zero, zero_add] at hqk ⊢
      rw [regularizedUpperGamma_one_eq hq0]; exact Real.exp_le_exp.mpr (by linarith)
    | succ m =>
      have hmed : q ≤ gammaShapeMedian (m + 1) := by
        have hb := (gammaShapeMedian_bounds (m + 1)).1; push_cast at hqk hb ⊢; linarith
      have hPQ := (le_gammaShapeMedian_iff (m + 1) q).mp hmed
      have hsum := Real.regularizedGamma_add_regularizedUpperGamma
        (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) + 1) q
      have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ two_pos (by linarith [Real.add_one_le_exp (1 : ℝ)])
      exact hexp1.trans (by linarith)
  rw [upperGammaSeriesCoeff_def, min_sq_div_pow_eq]
  refine ⟨?_, ?_⟩
  · refine (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul hr1.le hQ_ge (Real.exp_nonneg _) (evenOddDoubleFactorialRatio_nonneg k)) hp0)
  · refine (mul_le_mul_of_nonneg_right (mul_le_mul hr2.le (Real.regularizedUpperGamma_le_one _ _)
      (Real.regularizedUpperGamma_nonneg _ _) (by positivity)) hp0).trans_eq (by ring)

theorem min_pow_div_sqrt_one_add_sq_le_worstCase (r : ℝ) (k : ℕ) :
    min (r ^ (2 * k)) 1 / (√((k : ℝ) + 1) * (1 + r ^ 2) ^ k) ≤
      1 / ((2 : ℝ) ^ k * √((k : ℝ) + 1)) := by
  have hp : min (r ^ (2 * k)) 1 / (1 + r ^ 2) ^ k ≤ (1 / 2 : ℝ) ^ k := by
    rw [← min_sq_div_pow_eq]
    exact pow_le_pow_left₀ (div_nonneg (le_min (sq_nonneg r) zero_le_one) (by positivity))
      (min_sq_one_div_one_add_sq_le_half r) k
  calc min (r ^ (2 * k)) 1 / (√((k : ℝ) + 1) * (1 + r ^ 2) ^ k)
      = (min (r ^ (2 * k)) 1 / (1 + r ^ 2) ^ k) / √((k : ℝ) + 1) := by ring
    _ ≤ (1 / 2 : ℝ) ^ k / √((k : ℝ) + 1) := div_le_div_of_nonneg_right hp (by positivity)
    _ = 1 / ((2 : ℝ) ^ k * √((k : ℝ) + 1)) := by rw [one_div_pow]; ring

/-- Summability of the worst-case accelerated upper-gamma majorant `∑ 1 / (2^k * √(k + 1))`. -/
theorem summable_worstCase_upperGamma_rate :
    Summable (fun k : ℕ ↦ 1 / ((2 : ℝ) ^ k * √((k : ℝ) + 1))) := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  rw [one_div_pow]
  have hsq1 : (1 : ℝ) ≤ √((k : ℝ) + 1) :=
    Real.one_le_sqrt.mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
  exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_right (by positivity) hsq1)

/-- Underflow threshold $h_{\max}(\eta, r) = \sqrt{-2 \log\eta / (1 + r^2)}$ for $e^{-q}$. -/
def underflowHMax (η r : ℝ) : ℝ := √(-2 * Real.log η / (1 + r ^ 2))

theorem underflowHMax_def (η r : ℝ) :
    underflowHMax η r = √(-2 * Real.log η / (1 + r ^ 2)) := by rfl
theorem underflowHMax_nonneg (η r : ℝ) : 0 ≤ underflowHMax η r := Real.sqrt_nonneg _
@[simp, grind =] theorem underflowHMax_one_left (r : ℝ) : underflowHMax 1 r = 0 := by
  simp [underflowHMax]
@[simp, grind =] theorem underflowHMax_neg_right (η r : ℝ) :
    underflowHMax η (-r) = underflowHMax η r := by simp [underflowHMax]

/-- For `0 < η < 1` and `|r| ≤ 1`, `underflowHMax η 1 ≤ underflowHMax η r ≤ underflowHMax η 0`. -/
theorem underflowHMax_bounds {η r : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (hr : |r| ≤ 1) :
    underflowHMax η 1 ≤ underflowHMax η r ∧ underflowHMax η r ≤ underflowHMax η 0 := by
  have hlog : 0 ≤ -2 * Real.log η := by linarith [Real.log_neg hη0 hη1]
  have hr2 : r ^ 2 ≤ 1 := by nlinarith [sq_abs r, abs_nonneg r]
  rw [underflowHMax_def, underflowHMax_def, underflowHMax_def]
  exact ⟨Real.sqrt_le_sqrt
      (div_le_div_of_nonneg_left hlog (by positivity) (by norm_num; linarith)),
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hlog (by norm_num) (by norm_num; positivity))⟩

/-- Exact characterization `η ≤ exp (-owensTQuad h r) ↔ |h| ≤ underflowHMax η r` (`0 < η ≤ 1`). -/
theorem exp_neg_owensTQuad_ge_iff {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) (h r : ℝ) :
    η ≤ Real.exp (-owensTQuad h r) ↔ |h| ≤ underflowHMax η r := by
  have hlog0 : 0 ≤ -2 * Real.log η / (1 + r ^ 2) :=
    div_nonneg (by linarith [Real.log_nonpos hη0.le hη1]) (by positivity)
  set M := underflowHMax η r
  have hM0 : 0 ≤ M := underflowHMax_nonneg η r
  have hM2 : M ^ 2 = -2 * Real.log η / (1 + r ^ 2) := by
    dsimp [M]; rw [underflowHMax_def, Real.sq_sqrt hlog0]
  rw [← Real.log_le_iff_le_exp hη0, owensTQuad_def]
  have h1 : Real.log η ≤ -(1 / 2 * (1 + r ^ 2) * h ^ 2) ↔
      h ^ 2 ≤ -2 * Real.log η / (1 + r ^ 2) := by
    rw [le_div_iff₀ (by positivity)]; constructor <;> intro hle <;> linarith
  rw [h1, ← sq_abs h, ← hM2]
  exact ⟨fun hsq ↦ le_of_pow_le_pow_left₀ two_ne_zero hM0 hsq,
    fun habs ↦ pow_le_pow_left₀ (abs_nonneg h) habs 2⟩

/-- Near-singular limit `lim_{ρ → 1⁻} φ_ρ^2(x, y) = 0` whenever `x ≠ y`. -/
theorem tendsto_bivariateNormalPDF_nhdsLT_one {x y : ℝ} (hxy : x ≠ y) :
    Tendsto (fun ρ ↦ bivariateNormalPDF ρ x y) (𝓝[<] 1) (𝓝 0) := by
  set c : ℝ := (x - y) ^ 2 / 2
  have hc : 0 < c := div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)) two_pos
  have hquad_cont : ContinuousAt (fun ρ : ℝ ↦ x ^ 2 - 2 * ρ * x * y + y ^ 2) 1 := by fun_prop
  have hquad_ev : ∀ᶠ ρ : ℝ in 𝓝 1, c ≤ x ^ 2 - 2 * ρ * x * y + y ^ 2 := by
    have hlim : x ^ 2 - 2 * (1 : ℝ) * x * y + y ^ 2 = 2 * c := by dsimp [c]; ring
    exact hquad_cont.tendsto.eventually
      (Ici_mem_nhds (by rw [hlim]; linarith : c < x ^ 2 - 2 * (1 : ℝ) * x * y + y ^ 2))
  have hdom : Tendsto (fun ρ : ℝ ↦ √(1 - ρ ^ 2) / (Real.pi * c)) (𝓝[<] 1) (𝓝 0) := by
    have h0 : Continuous (fun ρ : ℝ ↦ √(1 - ρ ^ 2) / (Real.pi * c)) := by fun_prop
    simpa using (h0.tendsto 1).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun ρ ↦ bivariateNormalPDF_nonneg ρ x y) ?_
  filter_upwards [nhdsWithin_le_nhds hquad_ev, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Ioi_mem_nhds (by norm_num : (-1 : ℝ) < 1))] with ρ hqc hlt1 hgt1
  simp only [Set.mem_Iio, Set.mem_Ioi] at hlt1 hgt1
  have h1ρ : 0 < 1 - ρ ^ 2 := by nlinarith
  set t : ℝ := √(1 - ρ ^ 2)
  have ht : 0 < t := Real.sqrt_pos.mpr h1ρ
  have ht2 : t ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1ρ.le
  set u : ℝ := c / (2 * (1 - ρ ^ 2))
  have hu : 0 < u := div_pos hc (by positivity)
  have hexp_u : Real.exp (-(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2))) ≤
      2 * t ^ 2 / c := by
    have hle_u : -(x ^ 2 - 2 * ρ * x * y + y ^ 2) / (2 * (1 - ρ ^ 2)) ≤ -u := by
      dsimp [u]; rw [neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_right hqc (by positivity)
    have hinv : Real.exp (-u) ≤ u⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ hu (by linarith [Real.add_one_le_exp u])
    have hu_inv : u⁻¹ = 2 * t ^ 2 / c := by dsimp [u]; rw [← ht2, inv_div]
    exact (Real.exp_le_exp.mpr hle_u).trans (hu_inv ▸ hinv)
  rw [bivariateNormalPDF_def, ← show t = √(1 - ρ ^ 2) from rfl]
  exact (mul_le_mul_of_nonneg_left hexp_u (by positivity)).trans_eq
    (by field_simp [Real.pi_ne_zero, ht.ne', hc.ne'])

/-- Near-singular limit `lim_{ρ → (-1)⁺} φ_ρ^2(x, y) = 0` whenever `x + y ≠ 0`. -/
theorem tendsto_bivariateNormalPDF_nhdsGT_neg_one {x y : ℝ} (hxy : x + y ≠ 0) :
    Tendsto (fun ρ ↦ bivariateNormalPDF ρ x y) (𝓝[>] (-1)) (𝓝 0) := by
  have hxny : x ≠ -y := fun h ↦ hxy (by linarith)
  have hneg_map : Tendsto (fun ρ : ℝ ↦ -ρ) (𝓝[>] (-1)) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.tendsto (-1 : ℝ)).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    simp only [Set.mem_Ioi, Set.mem_Iio] at hρ ⊢; linarith
  refine ((tendsto_bivariateNormalPDF_nhdsLT_one hxny).comp hneg_map).congr fun ρ ↦ ?_
  simp only [Function.comp_apply, bivariateNormalPDF_def, even_two, Even.neg_pow]
  congr 3; ring

/-- Concrete non-degenerate intended-domain sanity witness at `(ρ, h) = (4 / 5, 2)`. -/
theorem intendedDomain_recursion_sanity :
    |(4 / 5 : ℝ)| < 1 ∧
    corrToSlope (4 / 5) = 4 / 3 ∧
    1 < |corrToSlope (4 / 5)| ∧
    |dualCorr (4 / 5)| < √2 / 2 ∧
    StrictMono (recursionD 2 (4 / 3)) ∧
    StrictMono (recursion1S 2 (4 / 3)) ∧
    StrictMono (recursion2S 2 (4 / 3)) ∧
    StrictMono (recursion2SMod 2 (4 / 3)) ∧
    (∀ n : ℤ, -1 ≤ n →
      hatPhiApprox (4 / 5) 2 n ≤ bivariateNormalCDF (4 / 5) 2 0 ∧
        bivariateNormalCDF (4 / 5) 2 0 ≤ tildePhiApprox (4 / 5) 2 n) ∧
    (∀ ε : ℝ, 0 < ε →
      |sgn (4 / 3) * recursion1S 2 (4 / 3) (recursion1StopIdx 2 (4 / 3) ε) -
          Real.owensT 2 (4 / 3)| < ε ∧
      |Real.arctan (4 / 3) / (2 * Real.pi) -
          sgn (4 / 3) * recursion2S 2 (4 / 3) (recursion2StopIdx 2 (4 / 3) ε) -
          Real.owensT 2 (4 / 3)| < ε) := by
  have hρ : |(4 / 5 : ℝ)| < 1 := by norm_num
  have hsq : √(1 - (4 / 5 : ℝ) ^ 2) = 3 / 5 := by
    rw [show 1 - (4 / 5 : ℝ) ^ 2 = (3 / 5 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hr : corrToSlope (4 / 5) = 4 / 3 := by rw [corrToSlope_def, hsq]; norm_num
  have hr1 : 1 < |corrToSlope (4 / 5)| := by rw [hr]; norm_num
  have hd : |dualCorr (4 / 5)| < √2 / 2 := by
    rw [dualCorr_def, sgn_of_nonneg (by norm_num), one_mul, hsq, abs_of_nonneg (by norm_num)]
    have hlt : (3 / 5 : ℝ) ^ 2 < (√2 / 2) ^ 2 := by
      rw [div_pow √2 2 2, Real.sq_sqrt zero_le_two]; norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hlt
  refine ⟨hρ, hr, hr1, hd, strictMono_recursionD ((owensTQuad_ne_zero_iff 2 (4 / 3)).mpr
      two_ne_zero),
    strictMono_recursion1S 2 (by norm_num),
    strictMono_recursion2S two_ne_zero (by norm_num),
    strictMono_recursion2SMod two_ne_zero (by norm_num),
    fun n hn ↦ (transformed_approx_bracketing hρ hr1 2 hn).1 (by rw [hr]; norm_num),
    fun ε hε ↦ ⟨abs_sgn_mul_recursion1S_stop_sub_owensT_lt hε 2 (4 / 3),
      abs_arctan_sub_sgn_mul_recursion2S_stop_sub_owensT_lt hε 2 (4 / 3)⟩⟩

end Papers.arxiv_2312_00011

end
