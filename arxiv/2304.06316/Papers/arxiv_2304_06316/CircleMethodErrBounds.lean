module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helen W.J. Zhang, Ying Zhong, "Asymptotics
   for k-crank of k-colored partitions", arXiv:2304.06316, https://arxiv.org/abs/2304.06316,
   DOI: https://doi.org/10.1016/j.jmaa.2025.129447. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06316.CircleMethodExpansion

import Papers.arxiv_2304_06316.Transformation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Explicit Remainder Integrand Bound for Non-Principal Farey Arcs (`c ∤ p`)

This module proves the pointwise bound `norm_sigmaTwoErrIntegrand_le` on the non-principal
remainder integrand `sigmaTwoErrIntegrand` (`c ∤ p`) of Lemma 4.2 (`L1008–1048`) of
`main.tex` (`arXiv:2304.06316v1`) for `2 ≤ k ≤ 12` under standard
Lean axioms, along with shared numerical and exponential prefactor bounds used by
`CircleMethodExplicitBounds`.

## Main declarations

- `Papers.«arxiv-2304.06316».one_sub_pi_sq_div_24_pos`,
  `Papers.«arxiv-2304.06316».one_add_log_half_sub_nonneg`,
  `Papers.«arxiv-2304.06316».errFuncGen_nonneg`
- `Papers.«arxiv-2304.06316».norm_sigmaOnePrefactor_le`
- `Papers.«arxiv-2304.06316».inv_qPochhammerInf_pow_sub_one_eq_mul_tsum`,
  `Papers.«arxiv-2304.06316».norm_tsum_coloredPartitionCount_mul_pow_le`
- `Papers.«arxiv-2304.06316».norm_sigmaTwoErrIntegrand_le`

## Source correspondence

- `main.tex` (`arXiv:2304.06316v1`):
  - Remainder integrand bound (`L1008–1044`): `norm_sigmaTwoErrIntegrand_le`.
  - Supporting prefactor/series estimates (`L965–991`, `L1018–1044`):
    `norm_sigmaOnePrefactor_le`, `inv_qPochhammerInf_pow_sub_one_eq_mul_tsum`,
    `norm_tsum_coloredPartitionCount_mul_pow_le`.

-/

public section

namespace Papers.arxiv_2304_06316

open Combinatorics Complex Filter Finset MeasureTheory
open scoped BigOperators Real Topology

/-! ### 1. Numerical Slack and Local Parameter Helpers -/

/-- Positivity $0 < 1 - \pi^2 / 24$ for Ciolan's sine sum constant. -/
theorem one_sub_pi_sq_div_24_pos : 0 < 1 - Real.pi ^ 2 / 24 := by
  have hpi := Real.pi_lt_d4
  nlinarith only [hpi, Real.pi_pos]

/-- Nonnegativity $0 \le 1 + \log((c - 1) / 2)$ for $c \ge 3$. -/
theorem one_add_log_half_sub_nonneg {c : ℕ} (hc3 : 3 ≤ c) :
    0 ≤ 1 + Real.log (((c : ℝ) - 1) / 2) := by
  have hcR : (3 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc3
  have : 0 ≤ Real.log (((c : ℝ) - 1) / 2) := Real.log_nonneg (by linarith)
  linarith

private lemma one_sub_exp_neg_pi_div_pos {c : ℕ} (hc : 0 < c) :
    0 < 1 - Real.exp (-Real.pi / (c : ℝ)) := by
  have hc_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have : Real.exp (-Real.pi / (c : ℝ)) < 1 :=
    Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hc_pos)
  linarith

private lemma exp_le_tail3 {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + x + x ^ 2 / 2 + 2 * x ^ 3 / 9 := by
  have habs : |x| ≤ 1 := by rwa [abs_of_nonneg hx0]
  have h := (abs_sub_le_iff.mp (Real.exp_bound habs (n := 3) (by decide))).1
  have hsum : (∑ m ∈ Finset.range 3, x ^ m / (Nat.factorial m : ℝ)) = 1 + x + x ^ 2 / 2 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]; ring
  have herr : |x| ^ 3 * ((Nat.succ 3 : ℝ) / ((Nat.factorial 3 : ℝ) * (3 : ℝ))) = 2 * x ^ 3 / 9 := by
    rw [abs_of_nonneg hx0]; norm_num [Nat.factorial]; ring
  linarith

private lemma exp_half_pi_lt_five : Real.exp (Real.pi / 2) < 5 := by
  have hpi := Real.pi_lt_d4
  have h08 : Real.exp (0.8 : ℝ) < 2.234 := by
    have h := exp_le_tail3 (x := (0.8 : ℝ)) (by norm_num) (by norm_num)
    linarith
  have hle : Real.exp (Real.pi / 2) ≤ Real.exp (1.6 : ℝ) :=
    Real.exp_le_exp.mpr (by linarith)
  have hsq : Real.exp (1.6 : ℝ) = (Real.exp (0.8 : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hsq_lt : (Real.exp (0.8 : ℝ)) ^ 2 < 2.234 ^ 2 :=
    pow_lt_pow_left₀ h08 (Real.exp_pos _).le (by decide)
  linarith

private lemma exp_pi_lt_twentyFour : Real.exp Real.pi < 24 := by
  have hpi := Real.pi_lt_d4
  have h079 : Real.exp (0.79 : ℝ) < 2.212 := by
    have h := exp_le_tail3 (x := (0.79 : ℝ)) (by norm_num) (by norm_num)
    linarith
  have hle : Real.exp Real.pi ≤ Real.exp (3.16 : ℝ) :=
    Real.exp_le_exp.mpr (by linarith)
  have hpow : Real.exp (3.16 : ℝ) = (Real.exp (0.79 : ℝ)) ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hpow_lt : (Real.exp (0.79 : ℝ)) ^ 4 < 2.212 ^ 4 :=
    pow_lt_pow_left₀ h079 (Real.exp_pos _).le (by decide)
  linarith

private lemma deltaZero_le_k_div {c k : ℕ} (hc : 1 ≤ c) :
    deltaZero c k ≤ (k : ℝ) / 24 := by
  rw [deltaZero_def]
  have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
  have hcpos : (0 : ℝ) < (c : ℝ) := by linarith
  have hneg : 1 / (2 * (c : ℝ) ^ 2) - 1 / (2 * (c : ℝ)) ≤ 0 := by
    rw [sub_nonpos]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
  linarith

/-- Nonnegativity $0 \le \mathrm{errFuncGen}(k, c)$ for positive $c$. -/
theorem errFuncGen_nonneg {k c : ℕ} (hc : 0 < c) : 0 ≤ errFuncGen k c := by
  rw [errFuncGen_def]
  have hden := one_sub_exp_neg_pi_div_pos hc
  have hc1 := constC1_nonneg k
  have hc2 := constC2_nonneg
  have hc3 := constC3_nonneg
  positivity

private lemma quad_add_half_sub_one_le {a : ℤ} {c p : ℕ}
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ))
    (hc1_gt : 1 < reducedC1 p c) (hc1_le : reducedC1 p c ≤ c) :
    (paramL a p c : ℝ) ^ 2 / (2 * (reducedC1 p c : ℝ) ^ 2) +
        (paramL a p c : ℝ) / (2 * (reducedC1 p c : ℝ)) - 1 ≤
      1 / (2 * (c : ℝ) ^ 2) - 1 / (2 * (c : ℝ)) := by
  have hc1R : (1 : ℝ) < (reducedC1 p c : ℝ) := by exact_mod_cast hc1_gt
  have hcR : (reducedC1 p c : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1_le
  have hl1 : (1 : ℝ) ≤ (paramL a p c : ℝ) := by exact_mod_cast hl_pos
  have hlc : (paramL a p c : ℝ) ≤ (reducedC1 p c : ℝ) - 1 := by exact_mod_cast (by omega :
    paramL a p c ≤ (reducedC1 p c : ℤ) - 1)
  set c1 : ℝ := (reducedC1 p c : ℝ)
  set x : ℝ := (paramL a p c : ℝ) / c1
  have hx0 : 0 ≤ x := by positivity
  have hx_le : x ≤ 1 - 1 / c1 := by
    dsimp only [x]
    rw [div_le_iff₀ (by linarith)]
    have : (1 - 1 / c1) * c1 = c1 - 1 := by field_simp [(by linarith : c1 ≠ 0)]
    linarith
  have hx_poly : x ^ 2 / 2 + x / 2 - 1 ≤ (1 - 1 / c1) ^ 2 / 2 + (1 - 1 / c1) / 2 - 1 := by
    nlinarith
  have hpoly_eq : (1 - 1 / c1) ^ 2 / 2 + (1 - 1 / c1) / 2 - 1 =
      1 / (2 * c1 ^ 2) - 3 / (2 * c1) := by
    field_simp [(by linarith : c1 ≠ 0)]; ring
  have hstep1 : 1 / (2 * c1 ^ 2) - 3 / (2 * c1) ≤ -(1 / c1) := by
    have hdiff : -(1 / c1) - (1 / (2 * c1 ^ 2) - 3 / (2 * c1)) = (c1 - 1) / (2 * c1 ^ 2) := by
      field_simp [(by linarith : c1 ≠ 0)]; ring
    have hnn : 0 ≤ (c1 - 1) / (2 * c1 ^ 2) := div_nonneg (by linarith) (by positivity)
    linarith
  have hstep2 : -(1 / c1) ≤ -(1 / (c : ℝ)) :=
    neg_le_neg (one_div_le_one_div_of_le (by linarith) hcR)
  have hstep3 : -(1 / (c : ℝ)) ≤ 1 / (2 * (c : ℝ) ^ 2) - 1 / (2 * (c : ℝ)) := by
    have hdiff : 1 / (2 * (c : ℝ) ^ 2) - 1 / (2 * (c : ℝ)) - -(1 / (c : ℝ)) =
        (1 + (c : ℝ)) / (2 * (c : ℝ) ^ 2) := by
      field_simp [(by linarith : (c : ℝ) ≠ 0)]; ring
    have hnn : 0 ≤ (1 + (c : ℝ)) / (2 * (c : ℝ) ^ 2) := div_nonneg (by linarith) (by positivity)
    linarith
  have hrew : (paramL a p c : ℝ) ^ 2 / (2 * c1 ^ 2) + (paramL a p c : ℝ) / (2 * c1) - 1 =
      x ^ 2 / 2 + x / 2 - 1 := by
    dsimp only [x]; ring
  linarith

private lemma piece12_add_piece6_le {k c : ℕ} (hk2 : 2 ≤ k) (hk12 : k ≤ 12) (hc : 1 ≤ c) :
    1 / (1 - Real.exp (-Real.pi / (c : ℝ))) +
        (1 / 2) * Real.exp (Real.pi * deltaZero c k + Real.pi) * (1 + constC1 k) * constC3 ≤
      Real.exp ((k : ℝ) * Real.pi / 24) / (1 - Real.exp (-Real.pi / (c : ℝ))) +
        (1 / 2) * Real.exp (Real.pi * deltaZero c k + (k : ℝ) * Real.pi / 24) *
          (1 + constC1 k) * constC3 := by
  have hden := one_sub_exp_neg_pi_div_pos hc
  have hden_le1 : 1 - Real.exp (-Real.pi / (c : ℝ)) < 1 := by
    linarith [Real.exp_pos (-Real.pi / (c : ℝ))]
  have hpi := Real.pi_gt_d4
  have hk2R : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hexp_k_ge : 1 + Real.pi / 12 ≤ Real.exp ((k : ℝ) * Real.pi / 24) := by
    have h1 : 1 + Real.pi / 12 ≤ Real.exp (Real.pi / 12) := by
      linarith [Real.add_one_le_exp (Real.pi / 12)]
    have h2 : Real.exp (Real.pi / 12) ≤ Real.exp ((k : ℝ) * Real.pi / 24) :=
      Real.exp_le_exp.mpr (by nlinarith)
    linarith
  have hrhs_ge : 0.26 < (Real.exp ((k : ℝ) * Real.pi / 24) - 1) /
      (1 - Real.exp (-Real.pi / (c : ℝ))) := by
    have hnum : 0.26 < Real.exp ((k : ℝ) * Real.pi / 24) - 1 := by linarith
    have hge : Real.exp ((k : ℝ) * Real.pi / 24) - 1 ≤
        (Real.exp ((k : ℝ) * Real.pi / 24) - 1) / (1 - Real.exp (-Real.pi / (c : ℝ))) :=
      (le_div_iff₀ hden).mpr (mul_le_of_le_one_right (by linarith) hden_le1.le)
    linarith
  have hd0 : deltaZero c k ≤ 1 / 2 := by
    have hk12R : (k : ℝ) ≤ 12 := by exact_mod_cast hk12
    linarith [deltaZero_le_k_div (k := k) hc]
  have hexp_d : Real.exp (Real.pi * deltaZero c k) < 5 := by
    have h1 : Real.exp (Real.pi * deltaZero c k) ≤ Real.exp (Real.pi / 2) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    linarith [exp_half_pi_lt_five]
  have hc1_nn : 0 ≤ constC1 k := constC1_nonneg k
  have hc1_ub : constC1 k < 1 := constC1_lt_one_of_le hk12
  have hc3_nn : 0 ≤ constC3 := constC3_nonneg
  have hc3_ub : constC3 < 0.0001 := constC3_lt
  have hexp_diff_lt : Real.exp Real.pi - Real.exp ((k : ℝ) * Real.pi / 24) < 24 := by
    linarith [exp_pi_lt_twentyFour, Real.exp_pos ((k : ℝ) * Real.pi / 24)]
  have hexp_diff_nn : 0 ≤ Real.exp Real.pi - Real.exp ((k : ℝ) * Real.pi / 24) := by
    have hk12R : (k : ℝ) ≤ 12 := by exact_mod_cast hk12
    have hle : (k : ℝ) * Real.pi / 24 ≤ Real.pi := by nlinarith [Real.pi_pos]
    linarith [Real.exp_le_exp.mpr hle]
  have hlhs_lt : (1 / 2) * Real.exp (Real.pi * deltaZero c k) *
      (Real.exp Real.pi - Real.exp ((k : ℝ) * Real.pi / 24)) *
      (1 + constC1 k) * constC3 < 0.012 := by
    have h1 : Real.exp (Real.pi * deltaZero c k) *
        (Real.exp Real.pi - Real.exp ((k : ℝ) * Real.pi / 24)) < 5 * 24 := by
      nlinarith [Real.exp_pos (Real.pi * deltaZero c k)]
    have h2 : (1 / 2) * Real.exp (Real.pi * deltaZero c k) *
        (Real.exp Real.pi - Real.exp ((k : ℝ) * Real.pi / 24)) *
        (1 + constC1 k) < 120 := by
      nlinarith
    have h3 : (1 / 2) * Real.exp (Real.pi * deltaZero c k) *
        (Real.exp Real.pi - Real.exp ((k : ℝ) * Real.pi / 24)) *
        (1 + constC1 k) * constC3 < 120 * 0.0001 := by
      nlinarith
    linarith
  have hid1 : (1 / 2) * Real.exp (Real.pi * deltaZero c k + Real.pi) * (1 + constC1 k) * constC3 -
      (1 / 2) * Real.exp (Real.pi * deltaZero c k + (k : ℝ) * Real.pi / 24) *
        (1 + constC1 k) * constC3 =
      (1 / 2) * Real.exp (Real.pi * deltaZero c k) *
        (Real.exp Real.pi - Real.exp ((k : ℝ) * Real.pi / 24)) * (1 + constC1 k) * constC3 := by
    rw [Real.exp_add, Real.exp_add]; ring
  have hid2 : Real.exp ((k : ℝ) * Real.pi / 24) / (1 - Real.exp (-Real.pi / (c : ℝ))) -
      1 / (1 - Real.exp (-Real.pi / (c : ℝ))) =
      (Real.exp ((k : ℝ) * Real.pi / 24) - 1) / (1 - Real.exp (-Real.pi / (c : ℝ))) := by
    ring
  linarith

/-! ### 2. Pointwise Bound on `sigmaTwoErrIntegrand` (`c ∤ p`) -/

private lemma norm_exp_two_pi_I_div_mul (p : ℕ) (x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I / (p : ℂ) * (x : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I / (p : ℂ) * (x : ℂ) =
      ((2 * Real.pi / (p : ℝ) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- Norm bound on the principal Farey arc prefactor `sigmaOnePrefactor`. -/
theorem norm_sigmaOnePrefactor_le (k a c p h n : ℕ) :
    ‖sigmaOnePrefactor k a c p h n‖ ≤
      (|Real.sin (Real.pi * (a : ℝ) * (modNegInv (h : ℤ) p : ℝ) / (c : ℝ))|)⁻¹ := by
  rw [sigmaOnePrefactor_def]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, norm_zpow, norm_neg, norm_one, one_zpow, mul_one,
    norm_div, norm_pow, norm_dedekindOmega, one_pow, Complex.norm_real, Real.norm_eq_abs,
    one_div,
    show (-Real.pi * Complex.I * (a : ℂ) ^ 2 * (reducedP1 p c : ℂ) *
        (modNegInv (h : ℤ) p : ℂ) / (c : ℂ)) =
      (((-Real.pi * (a : ℝ) ^ 2 * (reducedP1 p c : ℝ) * (modNegInv (h : ℤ) p : ℝ) /
        (c : ℝ) : ℝ) : ℂ)) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one,
    show ((-(n : ℤ) : ℂ) * (h : ℂ)) =
      (((-(n : ℝ) * (h : ℝ) : ℝ) : ℂ)) by push_cast; ring,
    norm_exp_two_pi_I_div_mul, mul_one]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (abs_nonneg _)) (Real.abs_sin_le_one _)

private lemma norm_sigmaTwoBranchKernel_le (k a c p h n : ℕ) (m : ℤ) :
    ‖sigmaTwoBranchKernel k a c p h n m‖ ≤ 2 := by
  rw [sigmaTwoBranchKernel_def, norm_mul, norm_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs, norm_zpow, norm_neg, norm_one,
    one_zpow, mul_one, norm_pow, norm_dedekindOmega, one_pow, mul_one,
    show ((-(n : ℤ) : ℂ) * (h : ℂ) + (m : ℂ) * (modNegInv (h : ℤ) p : ℂ)) =
      (((-(n : ℝ) * (h : ℝ) + (m : ℝ) * (modNegInv (h : ℤ) p : ℝ)) : ℝ) : ℂ) by
        push_cast; ring,
    norm_exp_two_pi_I_div_mul, mul_one]
  linarith [Real.abs_sin_le_one (Real.pi * (a : ℝ) / (c : ℝ))]

/-- Power-series identity factoring $q$ out of $(q; q)_\infty^{-k} - 1$. -/
theorem inv_qPochhammerInf_pow_sub_one_eq_mul_tsum (k : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    (TauCeti.qPochhammerInf q q)⁻¹ ^ k - 1 =
      q * ∑' j : ℕ, (coloredPartitionCount k (j + 1) : ℂ) * q ^ j := by
  have hs : Summable fun j : ℕ ↦ (coloredPartitionCount k j : ℂ) * q ^ j := by
    simp_rw [coloredPartitionCount_eq_weightedPartitionCount]
    exact summable_complex_weightedPartitionCount_mul_pow (hasPolyWeightGrowth_const k) hq
  rw [inv_qPochhammerInf_pow_eq_tsum k hq, hs.tsum_eq_zero_add]
  simp only [coloredPartitionCount_zero_right, Nat.cast_one, pow_zero, mul_one,
    add_sub_cancel_left]
  rw [← tsum_mul_left]
  refine tsum_congr fun j ↦ ?_
  rw [pow_succ']; ring

/-- Norm bound on $\sum_{j=0}^\infty p_k(j + 1) q^j$ for $\|q\| \le e^{-\pi}$. -/
theorem norm_tsum_coloredPartitionCount_mul_pow_le (k : ℕ) {q : ℂ}
    (hq : ‖q‖ ≤ Real.exp (-Real.pi)) :
    ‖∑' j : ℕ, (coloredPartitionCount k (j + 1) : ℂ) * q ^ j‖ ≤
      Real.exp Real.pi * constC1 k := by
  have hdom : Summable fun j : ℕ ↦
      Real.exp Real.pi * ((coloredPartitionCount k (j + 1) : ℝ) *
        Real.exp (-Real.pi * ((j : ℝ) + 1))) :=
    (summable_constC1 k).mul_left (Real.exp Real.pi)
  have hle : ∀ j : ℕ, ‖(coloredPartitionCount k (j + 1) : ℂ) * q ^ j‖ ≤
      Real.exp Real.pi * ((coloredPartitionCount k (j + 1) : ℝ) *
        Real.exp (-Real.pi * ((j : ℝ) + 1))) := fun j ↦ by
    rw [norm_mul, norm_pow, Complex.norm_natCast]
    have hpow : ‖q‖ ^ j ≤ Real.exp Real.pi * Real.exp (-Real.pi * ((j : ℝ) + 1)) := by
      have hexp : Real.exp Real.pi * Real.exp (-Real.pi * ((j : ℝ) + 1)) =
          (Real.exp (-Real.pi)) ^ j := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring
      rw [hexp]
      exact pow_le_pow_left₀ (norm_nonneg q) hq j
    calc (coloredPartitionCount k (j + 1) : ℝ) * ‖q‖ ^ j
        ≤ (coloredPartitionCount k (j + 1) : ℝ) *
            (Real.exp Real.pi * Real.exp (-Real.pi * ((j : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
      _ = Real.exp Real.pi * ((coloredPartitionCount k (j + 1) : ℝ) *
            Real.exp (-Real.pi * ((j : ℝ) + 1))) := by ring
  have hs : Summable fun j : ℕ ↦ ‖(coloredPartitionCount k (j + 1) : ℂ) * q ^ j‖ :=
    hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  calc ∑' j : ℕ, ‖(coloredPartitionCount k (j + 1) : ℂ) * q ^ j‖
      ≤ ∑' j : ℕ, Real.exp Real.pi * ((coloredPartitionCount k (j + 1) : ℝ) *
          Real.exp (-Real.pi * ((j : ℝ) + 1))) :=
        Summable.tsum_le_tsum hle hs hdom
    _ = Real.exp Real.pi * constC1 k := by rw [tsum_mul_left, constC1_def]

private lemma norm_exp_unit_mul_tauTwo {u : ℂ} (hu : ‖u‖ = 1) (h' : ℤ) (p : ℕ) (α : ℝ)
    (z : ℂ) :
    ‖u * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) * tauTwo h' p z)‖ =
      Real.exp (-(2 * Real.pi / (p : ℝ) * α * ((1 : ℂ) / z).re)) := by
  rw [norm_mul, hu, one_mul, Complex.norm_exp]
  congr 1
  have hsplit : 2 * Real.pi * Complex.I * (α : ℂ) * tauTwo h' p z =
      ((2 * Real.pi * α * (h' : ℝ) / (p : ℝ) : ℝ) : ℂ) * Complex.I -
        ((2 * Real.pi / (p : ℝ) * α : ℝ) : ℂ) * ((1 : ℂ) / z) := by
    rw [tauTwo_def]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hsplit, sub_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, zero_sub,
    Complex.re_ofReal_mul]

private noncomputable def sigmaTwoPhase (k a c p h n : ℕ) (Φ : ℝ) : ℂ :=
  let h' : ℤ := modNegInv (h : ℤ) p
  let z : ℂ := chordZ p n Φ
  let l : ℤ := paramL (a : ℤ) p c
  let c₁ : ℕ := reducedC1 p c
  let p₁ : ℕ := reducedP1 p c
  Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ) -
    Real.pi * Complex.I * (a : ℂ) ^ 2 * (p₁ : ℂ) * (h' : ℂ) / ((c : ℂ) * (c₁ : ℂ)) +
    2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) * (h' : ℂ) / ((c : ℂ) * (c₁ : ℂ)) -
    2 * Real.pi * Complex.I * ((l : ℂ) ^ 2 / (2 * (c₁ : ℂ) ^ 2)) * ((h' : ℂ) / (p : ℂ)) +
    2 * Real.pi / ((p : ℂ) * z) * ((l : ℂ) ^ 2 / (2 * (c₁ : ℂ) ^ 2) + (k : ℂ) / 24))

private lemma norm_sigmaTwoPhase_eq (k a c p h n : ℕ) (Φ : ℝ) :
    let z : ℂ := chordZ p n Φ
    let l : ℤ := paramL (a : ℤ) p c
    let c₁ : ℕ := reducedC1 p c
    ‖sigmaTwoPhase k a c p h n Φ‖ =
      Real.exp (2 * Real.pi / (p : ℝ) *
        ((l : ℝ) ^ 2 / (2 * (c₁ : ℝ) ^ 2) + (k : ℝ) / 24) * ((1 : ℂ) / z).re) := by
  intro z l c₁
  rw [sigmaTwoPhase, Complex.norm_exp]
  congr 1
  set h' : ℤ := modNegInv (h : ℤ) p
  set p₁ : ℕ := reducedP1 p c
  set θ : ℝ := -2 * Real.pi * (n : ℝ) * (h : ℝ) / (p : ℝ) -
    Real.pi * (a : ℝ) ^ 2 * (p₁ : ℝ) * (h' : ℝ) / ((c : ℝ) * (c₁ : ℝ)) +
    2 * Real.pi * (a : ℝ) * (l : ℝ) * (h' : ℝ) / ((c : ℝ) * (c₁ : ℝ)) -
    2 * Real.pi * ((l : ℝ) ^ 2 / (2 * (c₁ : ℝ) ^ 2)) * ((h' : ℝ) / (p : ℝ))
  have hsplit : -2 * Real.pi * Complex.I * (n : ℂ) * (h : ℂ) / (p : ℂ) -
      Real.pi * Complex.I * (a : ℂ) ^ 2 * (p₁ : ℂ) * (h' : ℂ) / ((c : ℂ) * (c₁ : ℂ)) +
      2 * Real.pi * Complex.I * (a : ℂ) * (l : ℂ) * (h' : ℂ) / ((c : ℂ) * (c₁ : ℂ)) -
      2 * Real.pi * Complex.I * ((l : ℂ) ^ 2 / (2 * (c₁ : ℂ) ^ 2)) * ((h' : ℂ) / (p : ℂ)) +
      2 * Real.pi / ((p : ℂ) * z) * ((l : ℂ) ^ 2 / (2 * (c₁ : ℂ) ^ 2) + (k : ℂ) / 24) =
      (θ : ℂ) * Complex.I +
        (((2 * Real.pi / (p : ℝ) *
          ((l : ℝ) ^ 2 / (2 * (c₁ : ℝ) ^ 2) + (k : ℝ) / 24) : ℝ) : ℂ)) * ((1 : ℂ) / z) := by
    dsimp only [θ]; push_cast; ring
  rw [hsplit, add_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, zero_add,
    Complex.re_ofReal_mul]

private noncomputable def sigmaTwoPreBase (k a c p h n : ℕ) (Φ : ℝ) : ℂ :=
  2 * (Real.sin (Real.pi * (a : ℝ) / (c : ℝ)) : ℂ) *
    (-1 : ℂ) ^ ((a : ℤ) * (p : ℤ) + paramL (a : ℤ) p c) * dedekindOmega (h : ℤ) p ^ k *
    chordZ p n Φ ^ ((k : ℂ) / 2 - 1) *
    Complex.exp (2 * Real.pi / (p : ℂ) * (chordZ p n Φ * ((n : ℂ) - (k : ℂ) / 24)))

private lemma exp_two_pi_div_mul_re_inv_le {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (hpN : p ≤ Nat.sqrt n) {Φ : ℝ} (hΦ : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)))
    {δ : ℝ} (hδ : δ ≤ 0) :
    Real.exp (2 * Real.pi / (p : ℝ) * δ * ((1 : ℂ) / chordZ p n Φ).re) ≤
      Real.exp (Real.pi * δ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  refine Real.exp_le_exp.mpr ?_
  have hfac : 2 * Real.pi / (p : ℝ) * δ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (by positivity) hp_pos.le) hδ
  have hge := re_inv_chordZ_ge_half_mul hp hn hpN hΦ
  calc 2 * Real.pi / (p : ℝ) * δ * ((1 : ℂ) / chordZ p n Φ).re
      ≤ 2 * Real.pi / (p : ℝ) * δ * ((p : ℝ) / 2) := mul_le_mul_of_nonpos_left hge hfac
    _ = Real.pi * δ := by field_simp [hp_pos.ne']

private lemma deltaPlus_tail_le {a : ℤ} {c p k : ℕ} (hc : 0 < c)
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ))
    (hc1_le : reducedC1 p c ≤ c) (s : ℕ) :
    deltaPlus a c p
      (((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus a c p r k)).card + s) k ≤
      -(s : ℝ) / (c : ℝ) := by
  set r₀ := ((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus a c p r k)).card
  have hc1_pos : 0 < reducedC1 p c := by exact_mod_cast lt_trans hl_pos hl_lt
  have hclosed : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → 0 < deltaPlus a c p r₂ k → 0 < deltaPlus a c p r₁ k :=
    fun _ _ hle hpos ↦ lt_of_lt_of_le hpos (deltaPlus_antitone_r hl_pos hc1_pos hle)
  have hr0_nonpos : deltaPlus a c p r₀ k ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hr0_lt : (r₀ : ℝ) < (k : ℝ) * (reducedC1 p c : ℝ) / 24 :=
      lt_kc_div_of_deltaPlus_pos hl_pos hl_lt hpos
    have hc1R : (reducedC1 p c : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1_le
    have h24 : (k : ℝ) * (reducedC1 p c : ℝ) / 24 ≤ (k : ℝ) * (c : ℝ) := by
      have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hcR0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      nlinarith
    have hr0_mem : r₀ ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus a c p r k) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hpos⟩
      have : (r₀ : ℝ) < ((k * c + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hsub : Finset.range (r₀ + 1) ⊆
        (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus a c p r k) :=
      fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by have := Finset.mem_range.mp hr; have := (Finset.mem_filter.mp hr0_mem).1;
            rw [Finset.mem_range] at this; omega),
        hclosed r r₀ (by have := Finset.mem_range.mp hr; omega) hpos⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    change r₀ + 1 ≤ r₀ at hcard
    omega
  have hstep : deltaPlus a c p (r₀ + s) k =
      deltaPlus a c p r₀ k - (s : ℝ) * ((paramL a p c : ℝ) / (reducedC1 p c : ℝ)) := by
    rw [deltaPlus_def, deltaPlus_def]; push_cast; ring
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hc1R : (0 : ℝ) < (reducedC1 p c : ℝ) := by exact_mod_cast hc1_pos
  have hratio : 1 / (c : ℝ) ≤ (paramL a p c : ℝ) / (reducedC1 p c : ℝ) := by
    have hl1 : (1 : ℝ) ≤ (paramL a p c : ℝ) := by exact_mod_cast hl_pos
    have hc1c : (reducedC1 p c : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1_le
    rw [div_le_div_iff₀ hcR hc1R]; nlinarith
  have hmul := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg s)
  rw [mul_one_div] at hmul
  rw [neg_div]
  linarith

private lemma deltaMinus_tail_le {a : ℤ} {c p k : ℕ} (hc : 0 < c)
    (hl_pos : 0 < paramL a p c) (hl_lt : paramL a p c < (reducedC1 p c : ℤ))
    (hc1_le : reducedC1 p c ≤ c) (s : ℕ) :
    deltaMinus a c p
      (((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus a c p r k)).card + s) k ≤
      -(s : ℝ) / (c : ℝ) := by
  set r₀ := ((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus a c p r k)).card
  have hc1_pos : 0 < reducedC1 p c := by exact_mod_cast lt_trans hl_pos hl_lt
  have hclosed : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → 0 < deltaMinus a c p r₂ k → 0 < deltaMinus a c p r₁ k :=
    fun _ _ hle hpos ↦ lt_of_lt_of_le hpos (deltaMinus_antitone_r hl_lt hc1_pos hle)
  have hr0_nonpos : deltaMinus a c p r₀ k ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hr0_lt : (r₀ : ℝ) < (k : ℝ) * (reducedC1 p c : ℝ) / 24 :=
      lt_kc_div_of_deltaMinus_pos hl_pos hl_lt hpos
    have hc1R : (reducedC1 p c : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1_le
    have h24 : (k : ℝ) * (reducedC1 p c : ℝ) / 24 ≤ (k : ℝ) * (c : ℝ) := by
      have hkR : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hcR0 : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
      nlinarith
    have hr0_mem : r₀ ∈ (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus a c p r k) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hpos⟩
      have : (r₀ : ℝ) < ((k * c + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    have hsub : Finset.range (r₀ + 1) ⊆
        (Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus a c p r k) :=
      fun r hr ↦ Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (by have := Finset.mem_range.mp hr; have := (Finset.mem_filter.mp hr0_mem).1;
            rw [Finset.mem_range] at this; omega),
        hclosed r r₀ (by have := Finset.mem_range.mp hr; omega) hpos⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    change r₀ + 1 ≤ r₀ at hcard
    omega
  have hstep : deltaMinus a c p (r₀ + s) k =
      deltaMinus a c p r₀ k - (s : ℝ) * (1 - (paramL a p c : ℝ) / (reducedC1 p c : ℝ)) := by
    rw [deltaMinus_def, deltaMinus_def]; push_cast; ring
  have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hc
  have hc1R : (0 : ℝ) < (reducedC1 p c : ℝ) := by exact_mod_cast hc1_pos
  have hratio : 1 / (c : ℝ) ≤ 1 - (paramL a p c : ℝ) / (reducedC1 p c : ℝ) := by
    have hdiff : (1 : ℝ) ≤ (reducedC1 p c : ℝ) - (paramL a p c : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ (reducedC1 p c : ℤ) - paramL a p c)
    have hc1c : (reducedC1 p c : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1_le
    rw [one_sub_div hc1R.ne', div_le_div_iff₀ hcR hc1R]; nlinarith
  have hmul := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg s)
  rw [mul_one_div] at hmul
  rw [neg_div]
  linarith

private lemma norm_exp_neg_pi_mul_I_div (a : ℕ) (h' : ℤ) (c : ℕ) :
    ‖Complex.exp (-Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ))‖ = 1 := by
  rw [show -Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ) =
      (((-Real.pi * ((a : ℝ) * (h' : ℝ)) / (c : ℝ) : ℝ) : ℂ)) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_pi_mul_I_div (a : ℕ) (h' : ℤ) (c : ℕ) :
    ‖Complex.exp (Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ))‖ = 1 := by
  rw [show Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ) =
      (((Real.pi * ((a : ℝ) * (h' : ℝ)) / (c : ℝ) : ℝ) : ℂ)) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_neg_two_pi_mul_I_div (a : ℕ) (h' : ℤ) (c : ℕ) :
    ‖Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ))‖ = 1 := by
  rw [show -2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ) =
      (((-2 * Real.pi * ((a : ℝ) * (h' : ℝ)) / (c : ℝ) : ℝ) : ℂ)) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_exp_two_pi_mul_I_div (a : ℕ) (h' : ℤ) (c : ℕ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ))‖ = 1 := by
  rw [show 2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ) =
      (((2 * Real.pi * ((a : ℝ) * (h' : ℝ)) / (c : ℝ) : ℝ) : ℂ)) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_sigmaTwoPreBase_le {k a c p h n : ℕ} (hk2 : 2 ≤ k) (hp1 : 1 ≤ p)
    (hn : 1 ≤ n) (hpN : p ≤ Nat.sqrt n) {Φ : ℝ}
    (hΦ : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1))) :
    ‖sigmaTwoPreBase k a c p h n Φ‖ ≤
      2 * (2 / (n : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) * Real.exp (2 * Real.pi) := by
  rw [sigmaTwoPreBase, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs, norm_zpow, norm_neg, norm_one, one_zpow, mul_one,
    norm_pow, norm_dedekindOmega, one_pow, mul_one]
  have hsin : 2 * |Real.sin (Real.pi * (a : ℝ) / (c : ℝ))| ≤ 2 := by
    linarith [Real.abs_sin_le_one (Real.pi * (a : ℝ) / (c : ℝ))]
  have h12 : 2 * |Real.sin (Real.pi * (a : ℝ) / (c : ℝ))| *
        ‖chordZ p n Φ ^ ((k : ℂ) / 2 - 1)‖ ≤
      2 * (2 / (n : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) :=
    mul_le_mul hsin (norm_chordZ_cpow_le hk2 hp1 hn hpN hΦ) (norm_nonneg _) zero_le_two
  exact mul_le_mul h12 (norm_exp_chord_main_mul_le k hp1 hn Φ) (norm_nonneg _) (by positivity)

private lemma norm_sigmaTwoPhase_mul_unit_tauTwo_le {k a c p h n : ℕ} (hp1 : 1 ≤ p) (hn : 1 ≤ n)
    (hpN : p ≤ Nat.sqrt n) {Φ : ℝ} (hΦ : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)))
    {u : ℂ} (hu : ‖u‖ = 1) {α : ℝ}
    (hle : (paramL (a : ℤ) p c : ℝ) ^ 2 / (2 * (reducedC1 p c : ℝ) ^ 2) +
      (k : ℝ) / 24 - α ≤ 0) :
    ‖sigmaTwoPhase k a c p h n Φ *
        (u * Complex.exp (2 * Real.pi * Complex.I * (α : ℂ) *
          tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ)))‖ ≤
      Real.exp (Real.pi * ((paramL (a : ℤ) p c : ℝ) ^ 2 /
        (2 * (reducedC1 p c : ℝ) ^ 2) + (k : ℝ) / 24 - α)) := by
  rw [norm_mul, norm_sigmaTwoPhase_eq, norm_exp_unit_mul_tauTwo hu, ← Real.exp_add]
  have hcomb : 2 * Real.pi / (p : ℝ) *
        ((paramL (a : ℤ) p c : ℝ) ^ 2 / (2 * (reducedC1 p c : ℝ) ^ 2) + (k : ℝ) / 24) *
          ((1 : ℂ) / chordZ p n Φ).re +
        -(2 * Real.pi / (p : ℝ) * α * ((1 : ℂ) / chordZ p n Φ).re) =
      2 * Real.pi / (p : ℝ) *
        ((paramL (a : ℤ) p c : ℝ) ^ 2 / (2 * (reducedC1 p c : ℝ) ^ 2) + (k : ℝ) / 24 - α) *
          ((1 : ℂ) / chordZ p n Φ).re := by ring
  rw [hcomb]
  exact exp_two_pi_div_mul_re_inv_le hp1 hn hpN hΦ hle

private lemma norm_chordMainIntegrand_nonpos_le {k p n : ℕ} (hk2 : 2 ≤ k) (hp1 : 1 ≤ p)
    (hn : 1 ≤ n) (hpN : p ≤ Nat.sqrt n) {Φ : ℝ}
    (hΦ : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1))) {δ : ℝ} (hδ : δ ≤ 0) :
    ‖chordMainIntegrand k p n δ Φ‖ ≤
      (2 / (n : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) * Real.exp (2 * Real.pi) * Real.exp (Real.pi * δ) := by
  rw [chordMainIntegrand_def]
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hz0 : chordZ p n Φ ≠ 0 := chordZ_ne_zero hp1 hn Φ
  have hsplit : 2 * Real.pi / (p : ℂ) *
      (chordZ p n Φ * ((n : ℂ) - (k : ℂ) / 24) + (δ : ℂ) / chordZ p n Φ) =
      2 * Real.pi / (p : ℂ) * (chordZ p n Φ * ((n : ℂ) - (k : ℂ) / 24)) +
      2 * Real.pi / ((p : ℂ) * chordZ p n Φ) * (δ : ℂ) := by
    field_simp [hp0, hz0]
  rw [hsplit, Complex.exp_add, norm_mul, norm_mul, ← mul_assoc]
  have hδ_exp : ‖Complex.exp (2 * Real.pi / ((p : ℂ) * chordZ p n Φ) * (δ : ℂ))‖ ≤
      Real.exp (Real.pi * δ) := by
    rw [Complex.norm_exp,
      show 2 * Real.pi / ((p : ℂ) * chordZ p n Φ) * (δ : ℂ) =
        ((2 * Real.pi / (p : ℝ) * δ : ℝ) : ℂ) * ((1 : ℂ) / chordZ p n Φ) by push_cast; ring,
      Complex.re_ofReal_mul]
    exact exp_two_pi_div_mul_re_inv_le hp1 hn hpN hΦ hδ
  have h12 := mul_le_mul (norm_chordZ_cpow_le hk2 hp1 hn hpN hΦ)
    (norm_exp_chord_main_mul_le k hp1 hn Φ) (norm_nonneg _) (by positivity)
  exact mul_le_mul h12 hδ_exp (norm_nonneg _) (by positivity)

private lemma norm_sigmaTwoPiece1_le {k a c p h n : ℕ} (hk2 : 2 ≤ k) (hc : 0 < c)
    (hcop : Nat.Coprime a c) (hn : 1 ≤ n) (hp1 : 1 ≤ p) (hpN : p ≤ Nat.sqrt n) (hndvd : ¬ c ∣ p)
    {Φ : ℝ} (hΦ : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1))) :
    let r₀Plus : ℕ :=
      ((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k)).card
    let A : ℝ := 2 * (2 / (n : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) * Real.exp (2 * Real.pi)
    let q : ℝ := Real.exp (-Real.pi / (c : ℝ))
    ‖∑' s : ℕ, sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p (r₀Plus + s)) *
        chordMainIntegrand k p n (deltaPlus (a : ℤ) c p (r₀Plus + s) k) Φ‖ ≤
      A / (1 - q) := by
  intro r₀Plus A q
  have hcopZ : Int.gcd (a : ℤ) c = 1 := by simpa using hcop.gcd_eq_one
  have hl_bounds := paramL_pos_and_lt hc hndvd hcopZ
  have ⟨_, hc1_le⟩ := reducedC1_pos_and_le (p := p) hc
  have hcR_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hcR_pos)
  have hterm : ∀ s : ℕ,
      ‖sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p (r₀Plus + s)) *
          chordMainIntegrand k p n (deltaPlus (a : ℤ) c p (r₀Plus + s) k) Φ‖ ≤
        A * q ^ s := fun s ↦ by
    have hδ : deltaPlus (a : ℤ) c p (r₀Plus + s) k ≤ -(s : ℝ) / (c : ℝ) :=
      deltaPlus_tail_le (a := (a : ℤ)) (k := k) hc hl_bounds.1 hl_bounds.2 hc1_le s
    have hδ0 : deltaPlus (a : ℤ) c p (r₀Plus + s) k ≤ 0 :=
      hδ.trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg s)) hcR_pos.le)
    have h2 := mul_le_mul
      (norm_sigmaTwoBranchKernel_le k a c p h n (mPlus (a : ℤ) c p (r₀Plus + s)))
      (norm_chordMainIntegrand_nonpos_le hk2 hp1 hn hpN hΦ hδ0) (norm_nonneg _) zero_le_two
    have hexp_s : Real.exp (Real.pi * deltaPlus (a : ℤ) c p (r₀Plus + s) k) ≤ q ^ s := by
      dsimp only [q]; rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by
        have h1 := mul_le_mul_of_nonneg_left hδ Real.pi_pos.le
        have h2' : Real.pi * (-(s : ℝ) / (c : ℝ)) = (s : ℝ) * (-Real.pi / (c : ℝ)) := by ring
        linarith)
    rw [norm_mul]
    calc ‖sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p (r₀Plus + s))‖ *
          ‖chordMainIntegrand k p n (deltaPlus (a : ℤ) c p (r₀Plus + s) k) Φ‖
        ≤ 2 * ((2 / (n : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) * Real.exp (2 * Real.pi) *
            Real.exp (Real.pi * deltaPlus (a : ℤ) c p (r₀Plus + s) k)) := h2
      _ = A * Real.exp (Real.pi * deltaPlus (a : ℤ) c p (r₀Plus + s) k) := by dsimp [A]; ring
      _ ≤ A * q ^ s := mul_le_mul_of_nonneg_left hexp_s hA_nn
  have hdom : Summable (fun s : ℕ ↦ A * q ^ s) := (summable_geometric_of_lt_one hq0 hq1).mul_left A
  have hsn : Summable (fun s : ℕ ↦
      ‖sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p (r₀Plus + s)) *
        chordMainIntegrand k p n (deltaPlus (a : ℤ) c p (r₀Plus + s) k) Φ‖) :=
    hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  calc ∑' s : ℕ, ‖sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p (r₀Plus + s)) *
          chordMainIntegrand k p n (deltaPlus (a : ℤ) c p (r₀Plus + s) k) Φ‖
      ≤ ∑' s : ℕ, A * q ^ s := Summable.tsum_le_tsum hterm hsn hdom
    _ = A / (1 - q) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

private lemma norm_sigmaTwoPiece2_le {k a c p h n : ℕ} (hk2 : 2 ≤ k) (hc : 0 < c)
    (hcop : Nat.Coprime a c) (hn : 1 ≤ n) (hp1 : 1 ≤ p) (hpN : p ≤ Nat.sqrt n) (hndvd : ¬ c ∣ p)
    {Φ : ℝ} (hΦ : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1))) :
    let r₀Minus : ℕ :=
      ((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k)).card
    let A : ℝ := 2 * (2 / (n : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) * Real.exp (2 * Real.pi)
    let q : ℝ := Real.exp (-Real.pi / (c : ℝ))
    ‖∑' s : ℕ, sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p (r₀Minus + s)) *
        chordMainIntegrand k p n (deltaMinus (a : ℤ) c p (r₀Minus + s) k) Φ‖ ≤
      A / (1 - q) := by
  intro r₀Minus A q
  have hcopZ : Int.gcd (a : ℤ) c = 1 := by simpa using hcop.gcd_eq_one
  have hl_bounds := paramL_pos_and_lt hc hndvd hcopZ
  have ⟨_, hc1_le⟩ := reducedC1_pos_and_le (p := p) hc
  have hcR_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hA_nn : 0 ≤ A := by dsimp [A]; positivity
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hcR_pos)
  have hterm : ∀ s : ℕ,
      ‖sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p (r₀Minus + s)) *
          chordMainIntegrand k p n (deltaMinus (a : ℤ) c p (r₀Minus + s) k) Φ‖ ≤
        A * q ^ s := fun s ↦ by
    have hδ : deltaMinus (a : ℤ) c p (r₀Minus + s) k ≤ -(s : ℝ) / (c : ℝ) :=
      deltaMinus_tail_le (a := (a : ℤ)) (k := k) hc hl_bounds.1 hl_bounds.2 hc1_le s
    have hδ0 : deltaMinus (a : ℤ) c p (r₀Minus + s) k ≤ 0 :=
      hδ.trans (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg s)) hcR_pos.le)
    have h2 := mul_le_mul
      (norm_sigmaTwoBranchKernel_le k a c p h n (mMinus (a : ℤ) c p (r₀Minus + s)))
      (norm_chordMainIntegrand_nonpos_le hk2 hp1 hn hpN hΦ hδ0) (norm_nonneg _) zero_le_two
    have hexp_s : Real.exp (Real.pi * deltaMinus (a : ℤ) c p (r₀Minus + s) k) ≤ q ^ s := by
      dsimp only [q]; rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by
        have h1 := mul_le_mul_of_nonneg_left hδ Real.pi_pos.le
        have h2' : Real.pi * (-(s : ℝ) / (c : ℝ)) = (s : ℝ) * (-Real.pi / (c : ℝ)) := by ring
        linarith)
    rw [norm_mul]
    calc ‖sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p (r₀Minus + s))‖ *
          ‖chordMainIntegrand k p n (deltaMinus (a : ℤ) c p (r₀Minus + s) k) Φ‖
        ≤ 2 * ((2 / (n : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) * Real.exp (2 * Real.pi) *
            Real.exp (Real.pi * deltaMinus (a : ℤ) c p (r₀Minus + s) k)) := h2
      _ = A * Real.exp (Real.pi * deltaMinus (a : ℤ) c p (r₀Minus + s) k) := by dsimp [A]; ring
      _ ≤ A * q ^ s := mul_le_mul_of_nonneg_left hexp_s hA_nn
  have hdom : Summable (fun s : ℕ ↦ A * q ^ s) := (summable_geometric_of_lt_one hq0 hq1).mul_left A
  have hsn : Summable (fun s : ℕ ↦
      ‖sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p (r₀Minus + s)) *
        chordMainIntegrand k p n (deltaMinus (a : ℤ) c p (r₀Minus + s) k) Φ‖) :=
    hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  refine (norm_tsum_le_tsum_norm hsn).trans ?_
  calc ∑' s : ℕ, ‖sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p (r₀Minus + s)) *
          chordMainIntegrand k p n (deltaMinus (a : ℤ) c p (r₀Minus + s) k) Φ‖
      ≤ ∑' s : ℕ, A * q ^ s := Summable.tsum_le_tsum hterm hsn hdom
    _ = A / (1 - q) := by rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]

private lemma norm_one_sub_unit_mul_exp_tauTwo_inv_le {p h n : ℕ} (hp1 : 1 ≤ p) (hn : 1 ≤ n)
    (hpN : p ≤ Nat.sqrt n) {Φ : ℝ} (hΦ : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)))
    {u : ℂ} (hu : ‖u‖ = 1) {β γ : ℝ} (hγ : 0 < γ) (hβγ : γ ≤ β) :
    ‖1 - u * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
      tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ))‖⁻¹ ≤
      (1 - Real.exp (-Real.pi * γ))⁻¹ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hden_pos : 0 < 1 - Real.exp (-Real.pi * γ) := by
    have : Real.exp (-Real.pi * γ) < 1 :=
      Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) hγ)
    linarith
  have hw_bd : ‖u * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
      tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ))‖ ≤ Real.exp (-Real.pi * γ) := by
    rw [norm_exp_unit_mul_tauTwo hu]
    refine Real.exp_le_exp.mpr ?_
    have hβ : 0 ≤ β := (hγ.trans_le hβγ).le
    have hge := re_inv_chordZ_ge_half_mul hp1 hn hpN hΦ
    have h1 : 2 * Real.pi / (p : ℝ) * γ * ((p : ℝ) / 2) ≤
        2 * Real.pi / (p : ℝ) * β * ((1 : ℂ) / chordZ p n Φ).re :=
      calc 2 * Real.pi / (p : ℝ) * γ * ((p : ℝ) / 2)
          ≤ 2 * Real.pi / (p : ℝ) * β * ((p : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hβγ (by positivity))
              (by positivity)
        _ ≤ 2 * Real.pi / (p : ℝ) * β * ((1 : ℂ) / chordZ p n Φ).re :=
            mul_le_mul_of_nonneg_left hge (by positivity)
    have h2 : 2 * Real.pi / (p : ℝ) * γ * ((p : ℝ) / 2) = Real.pi * γ := by
      field_simp [hp_pos.ne']
    linarith
  have h1 : 1 - Real.exp (-Real.pi * γ) ≤
      1 - ‖u * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
        tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ))‖ := by linarith
  have h2 : 1 - ‖u * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
        tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ))‖ ≤
      ‖1 - u * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
        tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ))‖ := by
    have := norm_sub_norm_le (1 : ℂ) (u * Complex.exp (2 * Real.pi * Complex.I * (β : ℂ) *
      tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ)))
    rwa [norm_one] at this
  exact inv_anti₀ hden_pos (h1.trans h2)

private lemma norm_sigmaTwoPiece34_le {k a c p h n : ℕ} (hk2 : 2 ≤ k) (hc : 0 < c)
    (hn : 1 ≤ n) (hp1 : 1 ≤ p) (hpN : p ≤ Nat.sqrt n)
    {Φ : ℝ} (hΦ : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)))
    {u w : ℂ} (hu : ‖u‖ = 1) (hw : ‖1 - w‖⁻¹ ≤ (1 - Real.exp (-Real.pi / (c : ℝ)))⁻¹)
    {α₀ : ℝ}
    (hδ : (paramL (a : ℤ) p c : ℝ) ^ 2 / (2 * (reducedC1 p c : ℝ) ^ 2) +
      (k : ℝ) / 24 - (α₀ + 1) ≤ deltaZero c k - 1)
    (hδ0 : (paramL (a : ℤ) p c : ℝ) ^ 2 / (2 * (reducedC1 p c : ℝ) ^ 2) +
      (k : ℝ) / 24 - (α₀ + 1) ≤ 0) :
    ‖sigmaTwoPreBase k a c p h n Φ * sigmaTwoPhase k a c p h n Φ *
        (((TauCeti.qPochhammerInf
            (Complex.exp (2 * Real.pi * Complex.I *
              tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ)))
            (Complex.exp (2 * Real.pi * Complex.I *
              tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ))))⁻¹ ^ k - 1) *
          (u * Complex.exp (2 * Real.pi * Complex.I * (α₀ : ℂ) *
            tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ)) / (1 - w)))‖ ≤
      2 * (2 / (n : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) * Real.exp (2 * Real.pi) * constC1 k *
        Real.exp (Real.pi * deltaZero c k) / (1 - Real.exp (-Real.pi / (c : ℝ))) := by
  set τ₂ : ℂ := tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ)
  set q₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ₂)
  have hq1_le : ‖q₁‖ ≤ Real.exp (-Real.pi) := by
    dsimp only [q₁, τ₂]; rw [tauTwo_def]; exact norm_q1_le_exp_neg_pi _ hp1 hn hpN hΦ
  have hq1_lt : ‖q₁‖ < 1 :=
    lt_of_le_of_lt hq1_le (Real.exp_lt_one_iff.mpr (by linarith [Real.pi_pos]))
  set S : ℂ := ∑' j : ℕ, (coloredPartitionCount k (j + 1) : ℂ) * q₁ ^ j
  set e₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (α₀ : ℂ) * τ₂)
  set e₂ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((α₀ + 1 : ℝ)) : ℂ) * τ₂)
  have hq_mul : e₁ * q₁ = e₂ := by
    dsimp only [e₁, q₁, e₂]; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hrew : sigmaTwoPreBase k a c p h n Φ * sigmaTwoPhase k a c p h n Φ *
        (((TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k - 1) * (u * e₁ / (1 - w))) =
      sigmaTwoPreBase k a c p h n Φ * S * (sigmaTwoPhase k a c p h n Φ * (u * e₂)) /
        (1 - w) := by
    rw [inv_qPochhammerInf_pow_sub_one_eq_mul_tsum k hq1_lt]
    change sigmaTwoPreBase k a c p h n Φ * sigmaTwoPhase k a c p h n Φ *
        (q₁ * S * (u * e₁ / (1 - w))) = _
    calc sigmaTwoPreBase k a c p h n Φ * sigmaTwoPhase k a c p h n Φ *
          (q₁ * S * (u * e₁ / (1 - w)))
        = sigmaTwoPreBase k a c p h n Φ * S *
            (sigmaTwoPhase k a c p h n Φ * (u * (e₁ * q₁))) / (1 - w) := by ring
      _ = _ := by rw [hq_mul]
  have hph := norm_sigmaTwoPhase_mul_unit_tauTwo_le (h := h) hp1 hn hpN hΦ hu hδ0
  have hph' : Real.exp (Real.pi * ((paramL (a : ℤ) p c : ℝ) ^ 2 /
        (2 * (reducedC1 p c : ℝ) ^ 2) + (k : ℝ) / 24 - (α₀ + 1))) ≤
      Real.exp (Real.pi * deltaZero c k) * Real.exp (-Real.pi) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
  change ‖sigmaTwoPreBase k a c p h n Φ * sigmaTwoPhase k a c p h n Φ *
      (((TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k - 1) * (u * e₁ / (1 - w)))‖ ≤ _
  rw [hrew, norm_div, norm_mul, norm_mul, div_eq_mul_inv]
  have hden_pos := one_sub_exp_neg_pi_div_pos hc
  have hc1_nn : 0 ≤ constC1 k := constC1_nonneg k
  have h12 := mul_le_mul (norm_sigmaTwoPreBase_le (a := a) (c := c) (h := h) hk2 hp1 hn hpN hΦ)
    (norm_tsum_coloredPartitionCount_mul_pow_le k hq1_le) (norm_nonneg _) (by positivity)
  have h123 := mul_le_mul h12 (hph.trans hph') (norm_nonneg _) (by positivity)
  have h1234 := mul_le_mul h123 hw (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
  refine h1234.trans_eq ?_
  have hexp_cancel : Real.exp Real.pi * Real.exp (-Real.pi) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc 2 * (2 / (n : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) * Real.exp (2 * Real.pi) *
        (Real.exp Real.pi * constC1 k) *
        (Real.exp (Real.pi * deltaZero c k) * Real.exp (-Real.pi)) *
        (1 - Real.exp (-Real.pi / (c : ℝ)))⁻¹
      = 2 * (2 / (n : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) * Real.exp (2 * Real.pi) *
          constC1 k * Real.exp (Real.pi * deltaZero c k) *
          (Real.exp Real.pi * Real.exp (-Real.pi)) /
          (1 - Real.exp (-Real.pi / (c : ℝ))) := by ring
    _ = _ := by rw [hexp_cancel, mul_one]

private lemma norm_sigmaTwoPiece56_le {k a c p h n : ℕ} (hk2 : 2 ≤ k) (hn : 1 ≤ n)
    (hp1 : 1 ≤ p) (hpN : p ≤ Nat.sqrt n)
    {Φ : ℝ} (hΦ : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1)))
    {u wBase : ℂ} (hu : ‖u‖ = 1) (hw : ‖wBase‖ = 1)
    {α β t : ℕ → ℝ} {D C : ℝ}
    (hα : ∀ s : ℕ, (paramL (a : ℤ) p c : ℝ) ^ 2 / (2 * (reducedC1 p c : ℝ) ^ 2) +
      (k : ℝ) / 24 - α s ≤ D - t s)
    (hα0 : ∀ s : ℕ, (paramL (a : ℤ) p c : ℝ) ^ 2 / (2 * (reducedC1 p c : ℝ) ^ 2) +
      (k : ℝ) / 24 - α s ≤ 0)
    (hβ : ∀ s : ℕ, (s : ℝ) + 1 ≤ β s)
    (hdom : Summable fun s : ℕ ↦
      Real.exp (Real.pi * D) *
        (Real.exp (-Real.pi * t s) / (1 - Real.exp (-Real.pi * ((s : ℝ) + 1)))))
    (hC_eq : ∑' s : ℕ, Real.exp (-Real.pi * t s) / (1 - Real.exp (-Real.pi * ((s : ℝ) + 1))) = C) :
    let τ₂ : ℂ := tauTwo (modNegInv (h : ℤ) p) p (chordZ p n Φ)
    let q₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ₂)
    let f : ℕ → ℂ := fun s ↦ (-1 : ℂ) ^ (s + 1) * u *
      Complex.exp (2 * Real.pi * Complex.I * (α s : ℂ) * τ₂) /
      (1 - wBase * Complex.exp (2 * Real.pi * Complex.I * (β s : ℂ) * τ₂))
    ‖sigmaTwoPreBase k a c p h n Φ * sigmaTwoPhase k a c p h n Φ *
        ((TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k * ∑' s : ℕ, f s)‖ ≤
      2 * (2 / (n : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) * Real.exp (2 * Real.pi) *
        Real.exp (Real.pi * D) * (1 + constC1 k) * C := by
  intro τ₂ q₁ f
  have hq1_le : ‖q₁‖ ≤ Real.exp (-Real.pi) := by
    dsimp only [q₁, τ₂]; rw [tauTwo_def]; exact norm_q1_le_exp_neg_pi _ hp1 hn hpN hΦ
  have hP_le : ‖(TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k‖ ≤ 1 + constC1 k := by
    have h1 := norm_qPochhammerInf_inv_pow_sub_one_le_constC1 k hq1_le
    calc ‖(TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k‖
        = ‖((TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k - 1) + 1‖ := by ring_nf
      _ ≤ ‖(TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
      _ ≤ constC1 k + 1 := by rw [norm_one]; linarith
      _ = 1 + constC1 k := add_comm _ _
  have hrew : sigmaTwoPreBase k a c p h n Φ * sigmaTwoPhase k a c p h n Φ *
        ((TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k * ∑' s : ℕ, f s) =
      sigmaTwoPreBase k a c p h n Φ * (TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k *
        ∑' s : ℕ, sigmaTwoPhase k a c p h n Φ * f s := by
    calc sigmaTwoPreBase k a c p h n Φ * sigmaTwoPhase k a c p h n Φ *
          ((TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k * ∑' s : ℕ, f s)
        = sigmaTwoPreBase k a c p h n Φ * (TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k *
            (sigmaTwoPhase k a c p h n Φ * ∑' s : ℕ, f s) := by ring
      _ = _ := by rw [tsum_mul_left]
  have hterm : ∀ s : ℕ, ‖sigmaTwoPhase k a c p h n Φ * f s‖ ≤
      Real.exp (Real.pi * D) *
        (Real.exp (-Real.pi * t s) / (1 - Real.exp (-Real.pi * ((s : ℝ) + 1)))) := fun s ↦ by
    set u_s : ℂ := wBase * Complex.exp (2 * Real.pi * Complex.I * (β s : ℂ) * τ₂)
    have hterm_eq : sigmaTwoPhase k a c p h n Φ * f s =
        (-1 : ℂ) ^ (s + 1) * (sigmaTwoPhase k a c p h n Φ *
          (u * Complex.exp (2 * Real.pi * Complex.I * (α s : ℂ) * τ₂))) / (1 - u_s) := by
      dsimp only [f, u_s]; ring
    have hnum := norm_sigmaTwoPhase_mul_unit_tauTwo_le (h := h) hp1 hn hpN hΦ hu (hα0 s)
    have hden_pos : 0 < 1 - Real.exp (-Real.pi * ((s : ℝ) + 1)) := by
      have : Real.exp (-Real.pi * ((s : ℝ) + 1)) < 1 := Real.exp_lt_one_iff.mpr
        (mul_neg_of_neg_of_pos (neg_neg_of_pos Real.pi_pos) (by positivity))
      linarith
    have h1u_bd : ‖1 - u_s‖⁻¹ ≤ (1 - Real.exp (-Real.pi * ((s : ℝ) + 1)))⁻¹ :=
      norm_one_sub_unit_mul_exp_tauTwo_inv_le hp1 hn hpN hΦ hw (by positivity) (hβ s)
    rw [hterm_eq, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      div_eq_mul_inv]
    have hprod := mul_le_mul hnum h1u_bd (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
    have hexp' : Real.exp (Real.pi * ((paramL (a : ℤ) p c : ℝ) ^ 2 /
          (2 * (reducedC1 p c : ℝ) ^ 2) + (k : ℝ) / 24 - α s)) ≤
        Real.exp (Real.pi * D) * Real.exp (-Real.pi * t s) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hα s])
    refine hprod.trans ?_
    rw [← div_eq_mul_inv, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hexp' hden_pos.le
  have hsn : Summable fun s : ℕ ↦ ‖sigmaTwoPhase k a c p h n Φ * f s‖ :=
    hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  have htsum : ‖∑' s : ℕ, sigmaTwoPhase k a c p h n Φ * f s‖ ≤ Real.exp (Real.pi * D) * C := by
    refine (norm_tsum_le_tsum_norm hsn).trans ?_
    calc ∑' s : ℕ, ‖sigmaTwoPhase k a c p h n Φ * f s‖
        ≤ ∑' s : ℕ, Real.exp (Real.pi * D) *
            (Real.exp (-Real.pi * t s) / (1 - Real.exp (-Real.pi * ((s : ℝ) + 1)))) :=
          Summable.tsum_le_tsum hterm hsn hdom
      _ = Real.exp (Real.pi * D) * C := by rw [tsum_mul_left, hC_eq]
  rw [hrew, norm_mul, norm_mul]
  have h12 := mul_le_mul (norm_sigmaTwoPreBase_le (a := a) (c := c) (h := h) hk2 hp1 hn hpN hΦ)
    hP_le (norm_nonneg _) (by positivity)
  have hc1_nn := constC1_nonneg k
  exact (mul_le_mul h12 htsum (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Pointwise norm bound on the non-principal remainder integrand `sigmaTwoErrIntegrand` (`c ∤ p`)
on the Farey arc `|Φ| ≤ 1 / (p * (Nat.sqrt n + 1))` for `2 ≤ k ≤ 12` (`L1008–1048`). -/
theorem norm_sigmaTwoErrIntegrand_le {k a c p h n : ℕ}
    (hk2 : 2 ≤ k) (hk12 : k ≤ 12) (hc_odd : Odd c) (_ha0 : 0 < a) (_hac : a < c)
    (hcop : Nat.Coprime a c) (hn : 1 ≤ n) (hp1 : 1 ≤ p) (hpN : p ≤ Nat.sqrt n)
    (hndvd : ¬ c ∣ p) (hh : h ∈ coprimeResidues p)
    {Φ : ℝ} (hΦ : |Φ| ≤ 1 / ((p : ℝ) * ((Nat.sqrt n : ℝ) + 1))) :
    ‖sigmaTwoErrIntegrand k a c p h n Φ‖ ≤
      4 * (2 / (n : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) * Real.exp (2 * Real.pi) * errFuncGen k c := by
  have hc : 0 < c := hc_odd.pos
  have hcR_pos : (0 : ℝ) < (c : ℝ) := by positivity
  have hcopZ : Int.gcd (a : ℤ) c = 1 := by simpa using hcop.gcd_eq_one
  have hl_bounds := paramL_pos_and_lt hc hndvd hcopZ
  have hc1_gt : 1 < reducedC1 p c := one_lt_reducedC1 hc hndvd
  have ⟨hc1_pos, hc1_le⟩ := reducedC1_pos_and_le (p := p) hc
  have hc1_posR : (0 : ℝ) < (reducedC1 p c : ℝ) := by exact_mod_cast hc1_pos
  have hk12R : (k : ℝ) ≤ 12 := by exact_mod_cast hk12
  set z : ℂ := chordZ p n Φ
  set h' : ℤ := modNegInv (h : ℤ) p
  set τ₂ : ℂ := tauTwo h' p z
  set q₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * τ₂)
  set l : ℤ := paramL (a : ℤ) p c
  set c₁ : ℕ := reducedC1 p c
  set A : ℝ := 2 * (2 / (n : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) * Real.exp (2 * Real.pi)
  set q : ℝ := Real.exp (-Real.pi / (c : ℝ))
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hq1 : q < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by linarith [Real.pi_pos]) hcR_pos)
  have hden_pos : 0 < 1 - q := by linarith
  let phase : ℂ := sigmaTwoPhase k a c p h n Φ
  let preBase : ℂ := sigmaTwoPreBase k a c p h n Φ
  set r₀Plus : ℕ :=
    ((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaPlus (a : ℤ) c p r k)).card
  set r₀Minus : ℕ :=
    ((Finset.range (k * c + 1)).filter (fun r ↦ 0 < deltaMinus (a : ℤ) c p r k)).card
  set w₀ : ℂ := Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * ((l : ℂ) / (c₁ : ℂ)) * τ₂)
  set w₁ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I * (1 - (l : ℂ) / (c₁ : ℂ)) * τ₂)
  let f₅ : ℕ → ℂ := fun s ↦ (-1 : ℂ) ^ (s + 1) *
    Complex.exp (-Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I *
      (((s : ℂ) + 1) * ((s : ℂ) + 2) / 2 + (l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) /
    (1 - Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((s : ℂ) + 1 + (l : ℂ) / (c₁ : ℂ)) * τ₂))
  let f₆ : ℕ → ℂ := fun s ↦ (-1 : ℂ) ^ (s + 1) *
    Complex.exp (Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
    Complex.exp (2 * Real.pi * Complex.I *
      (((s : ℂ) + 2) * ((s : ℂ) + 3) / 2 - (l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) /
    (1 - Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((s : ℂ) + 2 - (l : ℂ) / (c₁ : ℂ)) * τ₂))
  have hp1_bd := norm_sigmaTwoPiece1_le (h := h) hk2 hc hcop hn hp1 hpN hndvd hΦ
  have hp2_bd := norm_sigmaTwoPiece2_le (h := h) hk2 hc hcop hn hp1 hpN hndvd hΦ
  have hd_p0 : (l : ℝ) ^ 2 / (2 * (c₁ : ℝ) ^ 2) + (k : ℝ) / 24 - (l : ℝ) / (2 * (c₁ : ℝ)) ≤
      deltaZero c k := by
    have hd := deltaPlus_le_deltaZero (a := (a : ℤ)) (c := c) (p := p) (r := 0) (k := k)
      hl_bounds.1 hl_bounds.2 hc1_le
    rw [deltaPlus_def] at hd; simp only [Nat.cast_zero, zero_add] at hd
    calc (l : ℝ) ^ 2 / (2 * (c₁ : ℝ) ^ 2) + (k : ℝ) / 24 - (l : ℝ) / (2 * (c₁ : ℝ))
        = (paramL (a : ℤ) p c : ℝ) ^ 2 / (2 * (reducedC1 p c : ℝ) ^ 2) + (k : ℝ) / 24 -
            1 / 2 * ((paramL (a : ℤ) p c : ℝ) / (reducedC1 p c : ℝ)) := by
          dsimp only [l, c₁]; ring
      _ ≤ deltaZero c k := hd
  have hquad := quad_add_half_sub_one_le hl_bounds.1 hl_bounds.2 hc1_gt hc1_le
  have hd_m0 : (l : ℝ) ^ 2 / (2 * (c₁ : ℝ) ^ 2) + (k : ℝ) / 24 -
      (1 - (l : ℝ) / (2 * (c₁ : ℝ))) ≤ deltaZero c k := by
    rw [deltaZero_def]; dsimp only [l, c₁] at *; linarith
  have hd0_le := deltaZero_le_k_div (k := k) hc
  have hw0_inv : ‖1 - w₀‖⁻¹ ≤ (1 - q)⁻¹ := by
    have hl1 : 1 / (c : ℝ) ≤ (l : ℝ) / (c₁ : ℝ) := by
      have hl_ge : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_bounds.1
      have hc1c : (c₁ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1_le
      rw [div_le_div_iff₀ hcR_pos hc1_posR]; nlinarith
    have hw0_eq : w₀ = Complex.exp (-2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((((l : ℝ) / (c₁ : ℝ) : ℝ)) : ℂ) * τ₂) := by
      dsimp only [w₀]; push_cast; rfl
    dsimp only [q]
    rw [hw0_eq, show -Real.pi / (c : ℝ) = -Real.pi * (1 / (c : ℝ)) by ring]
    exact norm_one_sub_unit_mul_exp_tauTwo_inv_le hp1 hn hpN hΦ
      (norm_exp_neg_two_pi_mul_I_div a h' c) (by positivity) hl1
  have hw1_inv : ‖1 - w₁‖⁻¹ ≤ (1 - q)⁻¹ := by
    have hl1 : 1 / (c : ℝ) ≤ 1 - (l : ℝ) / (c₁ : ℝ) := by
      have hdiff : (1 : ℝ) ≤ (c₁ : ℝ) - (l : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ (c₁ : ℤ) - l)
      have hc1c : (c₁ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1_le
      rw [one_sub_div hc1_posR.ne', div_le_div_iff₀ hcR_pos hc1_posR]; nlinarith
    have hw1_eq : w₁ = Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (((1 - (l : ℝ) / (c₁ : ℝ) : ℝ)) : ℂ) * τ₂) := by
      dsimp only [w₁]; push_cast; rfl
    dsimp only [q]
    rw [hw1_eq, show -Real.pi / (c : ℝ) = -Real.pi * (1 / (c : ℝ)) by ring]
    exact norm_one_sub_unit_mul_exp_tauTwo_inv_le hp1 hn hpN hΦ
      (norm_exp_two_pi_mul_I_div a h' c) (by positivity) hl1
  have hp3_bd : ‖preBase * phase * (((TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k - 1) *
        (Complex.exp (-Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) /
          (1 - w₀)))‖ ≤
      A * constC1 k * Real.exp (Real.pi * deltaZero c k) / (1 - q) := by
    have h0 := norm_sigmaTwoPiece34_le (k := k) (a := a) (c := c) (p := p) (h := h) (n := n)
      hk2 hc hn hp1 hpN hΦ (norm_exp_neg_pi_mul_I_div a h' c) hw0_inv
      (α₀ := (l : ℝ) / (2 * (c₁ : ℝ))) (by dsimp only [l, c₁] at *; linarith)
      (by dsimp only [l, c₁] at *; linarith)
    refine h0.trans_eq' (congrArg norm ?_)
    dsimp only [preBase, phase, q₁, τ₂]; push_cast; ring
  have hp4_bd : ‖preBase * phase * (((TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k - 1) *
        (Complex.exp (Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (1 - (l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) /
          (1 - w₁)))‖ ≤
      A * constC1 k * Real.exp (Real.pi * deltaZero c k) / (1 - q) := by
    have h0 := norm_sigmaTwoPiece34_le (k := k) (a := a) (c := c) (p := p) (h := h) (n := n)
      hk2 hc hn hp1 hpN hΦ (norm_exp_pi_mul_I_div a h' c) hw1_inv
      (α₀ := 1 - (l : ℝ) / (2 * (c₁ : ℝ))) (by dsimp only [l, c₁] at *; linarith)
      (by dsimp only [l, c₁] at *; linarith)
    refine h0.trans_eq' (congrArg norm ?_)
    dsimp only [preBase, phase, q₁, τ₂]; push_cast; ring
  have hp5_bd : ‖preBase * phase * ((TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k * ∑' s : ℕ, f₅ s)‖ ≤
      A * Real.exp (Real.pi * deltaZero c k) * (1 + constC1 k) * constC2 := by
    let α₅ : ℕ → ℝ := fun s ↦ ((s : ℝ) + 1) * ((s : ℝ) + 2) / 2 + (l : ℝ) / (2 * (c₁ : ℝ))
    let β₅ : ℕ → ℝ := fun s ↦ (s : ℝ) + 1 + (l : ℝ) / (c₁ : ℝ)
    let t₅ : ℕ → ℝ := fun s ↦ ((s : ℝ) + 1) * ((s : ℝ) + 2) / 2
    have h0 := norm_sigmaTwoPiece56_le (k := k) (a := a) (c := c) (p := p) (h := h) (n := n)
      hk2 hn hp1 hpN hΦ (norm_exp_neg_pi_mul_I_div a h' c) (norm_exp_neg_two_pi_mul_I_div a h' c)
      (α := α₅) (β := β₅) (t := t₅) (D := deltaZero c k) (C := constC2)
      (fun s ↦ by dsimp only [α₅, t₅, l, c₁] at *; linarith)
      (fun s ↦ by
        have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        have : 1 ≤ t₅ s := by dsimp only [t₅]; nlinarith
        dsimp only [α₅, t₅, l, c₁] at *; linarith)
      (fun s ↦ by
        have : 0 ≤ (l : ℝ) / (c₁ : ℝ) := div_nonneg (by exact_mod_cast hl_bounds.1.le)
          hc1_posR.le
        dsimp only [β₅]; linarith)
      (summable_constC2.mul_left _) constC2_def.symm
    refine h0.trans_eq' (congrArg norm ?_)
    dsimp only [preBase, phase, q₁, τ₂]
    refine congr_arg (_ * ·) (congr_arg (_ * ·) (tsum_congr fun s ↦ ?_))
    dsimp only [f₅, α₅, β₅]; push_cast; ring
  have hp6_bd : ‖preBase * phase * ((TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k * ∑' s : ℕ, f₆ s)‖ ≤
      A * Real.exp (Real.pi * deltaZero c k + Real.pi) * (1 + constC1 k) * constC3 := by
    let α₆ : ℕ → ℝ := fun s ↦ ((s : ℝ) + 2) * ((s : ℝ) + 3) / 2 - (l : ℝ) / (2 * (c₁ : ℝ))
    let β₆ : ℕ → ℝ := fun s ↦ (s : ℝ) + 2 - (l : ℝ) / (c₁ : ℝ)
    let t₆ : ℕ → ℝ := fun s ↦ ((s : ℝ) + 2) * ((s : ℝ) + 3) / 2
    have h0 := norm_sigmaTwoPiece56_le (k := k) (a := a) (c := c) (p := p) (h := h) (n := n)
      hk2 hn hp1 hpN hΦ (norm_exp_pi_mul_I_div a h' c) (norm_exp_two_pi_mul_I_div a h' c)
      (α := α₆) (β := β₆) (t := t₆) (D := deltaZero c k + 1) (C := constC3)
      (fun s ↦ by dsimp only [α₆, t₆, l, c₁] at *; linarith)
      (fun s ↦ by
        have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
        have : 3 ≤ t₆ s := by dsimp only [t₆]; nlinarith
        dsimp only [α₆, t₆, l, c₁] at *; linarith)
      (fun s ↦ by
        have : (l : ℝ) / (c₁ : ℝ) ≤ 1 :=
          (div_le_one hc1_posR).mpr (by exact_mod_cast hl_bounds.2.le)
        dsimp only [β₆]; linarith)
      (summable_constC3.mul_left _) constC3_def.symm
    rw [show Real.pi * (deltaZero c k + 1) = Real.pi * deltaZero c k + Real.pi by ring] at h0
    refine h0.trans_eq' (congrArg norm ?_)
    dsimp only [preBase, phase, q₁, τ₂]
    refine congr_arg (_ * ·) (congr_arg (_ * ·) (tsum_congr fun s ↦ ?_))
    dsimp only [f₆, α₆, β₆]; push_cast; ring
  dsimp only at hp1_bd hp2_bd
  rw [sigmaTwoErrIntegrand_eq_expansion k hc_odd hcop hp1 hndvd hn hh Φ,
    sigmaTwoErrIntegrandExpansion_def]
  have htri : ∀ x₁ x₂ x₃ x₄ x₅ x₆ : ℂ,
      ‖x₁ + x₂ + x₃ + x₄ + x₅ + x₆‖ ≤
        ‖x₁‖ + ‖x₂‖ + ‖x₃‖ + ‖x₄‖ + ‖x₅‖ + ‖x₆‖ := fun x₁ x₂ x₃ x₄ x₅ x₆ ↦
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
        (norm_add_le _ _) le_rfl)) le_rfl)) le_rfl)) le_rfl)
  change ‖(∑' s : ℕ, sigmaTwoBranchKernel k a c p h n (mPlus (a : ℤ) c p (r₀Plus + s)) *
        chordMainIntegrand k p n (deltaPlus (a : ℤ) c p (r₀Plus + s) k) Φ) +
      (∑' s : ℕ, sigmaTwoBranchKernel k a c p h n (mMinus (a : ℤ) c p (r₀Minus + s)) *
        chordMainIntegrand k p n (deltaMinus (a : ℤ) c p (r₀Minus + s) k) Φ) +
      (preBase * phase * (((TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k - 1) *
        (Complex.exp (-Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * ((l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) /
          (1 - w₀)))) +
      (preBase * phase * (((TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k - 1) *
        (Complex.exp (Real.pi * Complex.I * ((a : ℂ) * (h' : ℂ)) / (c : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * (1 - (l : ℂ) / (2 * (c₁ : ℂ))) * τ₂) /
          (1 - w₁)))) +
      (preBase * phase * ((TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k * ∑' s : ℕ, f₅ s)) +
      (preBase * phase * ((TauCeti.qPochhammerInf q₁ q₁)⁻¹ ^ k * ∑' s : ℕ, f₆ s))‖ ≤ _
  refine (htri _ _ _ _ _ _).trans ?_
  have hsum_le :
      A / (1 - q) + A / (1 - q) +
        A * constC1 k * Real.exp (Real.pi * deltaZero c k) / (1 - q) +
        A * constC1 k * Real.exp (Real.pi * deltaZero c k) / (1 - q) +
        A * Real.exp (Real.pi * deltaZero c k) * (1 + constC1 k) * constC2 +
        A * Real.exp (Real.pi * deltaZero c k + Real.pi) * (1 + constC1 k) * constC3 ≤
      2 * A * errFuncGen k c := by
    rw [errFuncGen_def]
    have hk_nn : 0 ≤ (k : ℝ) * Real.pi / 24 := by positivity
    have h1_le_ek : 1 ≤ Real.exp ((k : ℝ) * Real.pi / 24) :=
      Real.one_le_exp hk_nn
    have h5_le : Real.exp (Real.pi * deltaZero c k) ≤
        Real.exp (Real.pi * deltaZero c k + (k : ℝ) * Real.pi / 24) :=
      Real.exp_le_exp.mpr (by linarith)
    have hc1_nn : 0 ≤ constC1 k := constC1_nonneg k
    have hc2_nn : 0 ≤ constC2 := constC2_nonneg
    have hp34 : constC1 k * Real.exp (Real.pi * deltaZero c k) / (1 - q) ≤
        Real.exp ((k : ℝ) * Real.pi / 24) *
          (constC1 k * Real.exp (Real.pi * deltaZero c k)) / (1 - q) :=
      div_le_div_of_nonneg_right
        (le_mul_of_one_le_left (by positivity) h1_le_ek) hden_pos.le
    have hp5 : (1 / 2) * Real.exp (Real.pi * deltaZero c k) * (1 + constC1 k) * constC2 ≤
        (1 / 2) * Real.exp (Real.pi * deltaZero c k + (k : ℝ) * Real.pi / 24) *
          (1 + constC1 k) * constC2 := by gcongr
    have h16 := piece12_add_piece6_le hk2 hk12 hc
    change 1 / (1 - q) + (1 / 2) * Real.exp (Real.pi * deltaZero c k + Real.pi) *
          (1 + constC1 k) * constC3 ≤
        Real.exp ((k : ℝ) * Real.pi / 24) / (1 - q) +
          (1 / 2) * Real.exp (Real.pi * deltaZero c k + (k : ℝ) * Real.pi / 24) *
            (1 + constC1 k) * constC3 at h16
    have hcomb : 1 / (1 - q) + constC1 k * Real.exp (Real.pi * deltaZero c k) / (1 - q) +
          (1 / 2) * Real.exp (Real.pi * deltaZero c k) * (1 + constC1 k) * constC2 +
          (1 / 2) * Real.exp (Real.pi * deltaZero c k + Real.pi) * (1 + constC1 k) * constC3 ≤
        Real.exp ((k : ℝ) * Real.pi / 24) * (1 + constC1 k * Real.exp (Real.pi * deltaZero c k)) /
            (1 - q) +
          (1 / 2) * Real.exp (Real.pi * deltaZero c k + (k : ℝ) * Real.pi / 24) *
            (1 + constC1 k) * constC2 +
          (1 / 2) * Real.exp (Real.pi * deltaZero c k + (k : ℝ) * Real.pi / 24) *
            (1 + constC1 k) * constC3 := by
      have hid : Real.exp ((k : ℝ) * Real.pi / 24) *
            (1 + constC1 k * Real.exp (Real.pi * deltaZero c k)) / (1 - q) =
          Real.exp ((k : ℝ) * Real.pi / 24) / (1 - q) +
            Real.exp ((k : ℝ) * Real.pi / 24) *
              (constC1 k * Real.exp (Real.pi * deltaZero c k)) / (1 - q) := by ring
      linarith
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * A)
    calc A / (1 - q) + A / (1 - q) +
          A * constC1 k * Real.exp (Real.pi * deltaZero c k) / (1 - q) +
          A * constC1 k * Real.exp (Real.pi * deltaZero c k) / (1 - q) +
          A * Real.exp (Real.pi * deltaZero c k) * (1 + constC1 k) * constC2 +
          A * Real.exp (Real.pi * deltaZero c k + Real.pi) * (1 + constC1 k) * constC3
        = 2 * A * (1 / (1 - q) + constC1 k * Real.exp (Real.pi * deltaZero c k) / (1 - q) +
            (1 / 2) * Real.exp (Real.pi * deltaZero c k) * (1 + constC1 k) * constC2 +
            (1 / 2) * Real.exp (Real.pi * deltaZero c k + Real.pi) * (1 + constC1 k) * constC3) :=
          by ring
      _ ≤ 2 * A * (Real.exp ((k : ℝ) * Real.pi / 24) *
            (1 + constC1 k * Real.exp (Real.pi * deltaZero c k)) /
              (1 - Real.exp (-Real.pi / (c : ℝ))) +
            1 / 2 * Real.exp (Real.pi * deltaZero c k + (k : ℝ) * Real.pi / 24) *
              (1 + constC1 k) * constC2 +
            1 / 2 * Real.exp (Real.pi * deltaZero c k + (k : ℝ) * Real.pi / 24) *
              (1 + constC1 k) * constC3) := by dsimp only [q]; exact hmul
  calc ‖_‖ + ‖_‖ + ‖_‖ + ‖_‖ + ‖_‖ + ‖_‖
      ≤ A / (1 - q) + A / (1 - q) +
          A * constC1 k * Real.exp (Real.pi * deltaZero c k) / (1 - q) +
          A * constC1 k * Real.exp (Real.pi * deltaZero c k) / (1 - q) +
          A * Real.exp (Real.pi * deltaZero c k) * (1 + constC1 k) * constC2 +
          A * Real.exp (Real.pi * deltaZero c k + Real.pi) * (1 + constC1 k) * constC3 :=
        add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hp1_bd hp2_bd) hp3_bd)
          hp4_bd) hp5_bd) hp6_bd
    _ ≤ 2 * A * errFuncGen k c := hsum_le
    _ = 4 * (2 / (n : ℝ)) ^ ((k : ℝ) / 4 - 1 / 2) * Real.exp (2 * Real.pi) * errFuncGen k c := by
        dsimp only [A]; ring

end Papers.arxiv_2304_06316
