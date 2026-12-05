module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng-Yan Guo, Ze-Yu Tao, Ze-Chun Hu, "A
   study on the negative binomial distribution motivated by Chv\'atal's theorem",
   arXiv:2311.06877, https://arxiv.org/abs/2311.06877. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zheng-Yan Guo, Ze-Yu Tao, and Ze-Chun Hu,
"A study on the negative binomial distribution motivated by Chvátal's theorem",
arXiv:2311.06877 (v1), https://arxiv.org/abs/2311.06877.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2311.06877/README.md.
-/

public import Mathlib.Probability.Distributions.Beta
public import Mathlib.RingTheory.Binomial
import TauCeti.Probability.Distributions.NegativeBinomial.Cdf

/-!
# Beta-Integral Identities and Bounds for Negative-Binomial Tail Cutoffs

This file formalizes the generalized binomial, incomplete-beta, and improper-integral identities
and strict integral bounds used to analyze the cumulative mass of the negative binomial
distribution at its expectation cutoff.

## Main declarations

* `Papers.arxiv_2311_06877.choose_add_sub_one_eq_gamma_div`: Gamma-quotient expression for the
  generalized binomial coefficient `Ring.choose (n + r - 1) n` when `0 < r`.
* `Papers.arxiv_2311_06877.one_div_beta_succ_left_mul_self`: reciprocal Beta identity
  `1 / (beta (n + 1) r * r) = Ring.choose (n + r) n` for `0 < r`.
* `Papers.arxiv_2311_06877.sum_Icc_choose_add_sub_one_mul_choose`: telescoping binomial-Beta sum
  identity over `Finset.Icc m n` for `m ≤ n` and `0 < r`.
* `Papers.arxiv_2311_06877.integral_rpow_sub_one_mul_one_sub_pow`: alternating binomial expansion of
  the incomplete Beta integral `∫ x in 0..lam, x ^ (r - 1) * (1 - x) ^ n` for `0 < r` and
  `0 ≤ lam`.
* `Papers.arxiv_2311_06877.rpow_mul_sum_choose_one_sub_pow_eq_one_div_beta_mul_integral`:
  representation of the truncated negative-binomial partial sum on `[0, 1]` as a normalized
  incomplete Beta integral.
* `Papers.arxiv_2311_06877.negBinomBoundary_sum_eq_one_div_beta_mul_integral`: incomplete-Beta
  integral formula for the boundary negative-binomial sum at `r / (n + r + 1)`.
* `Papers.arxiv_2311_06877.integrableOn_Ioi_sub_one_pow_mul_rpow_mul_div_sub_one`: integrability on
  `((n + 1 + r) / r, ∞)` of `(u - 1) ^ n * u ^ (-n - r - 2) * (r * u / (n + 1 + r) - 1)`.
* `Papers.arxiv_2311_06877.integral_Ioi_sub_one_pow_mul_rpow_mul_div_sub_one`: exact evaluation of
  the improper integral of `(u - 1) ^ n * u ^ (-n - r - 2) * (r * u / (n + 1 + r) - 1)` on
  `((n + 1 + r) / r, ∞)`.
* `Papers.arxiv_2311_06877.sum_alternating_div_sub_div_choose_pow_eq`: closed form of the
  difference of two alternating binomial rational sums at `r / (n + r + 1)`.
* `Papers.arxiv_2311_06877.integrableOn_Ioi_sub_one_pow_mul_rpow_neg`: integrability on
  `(1 / c, ∞)` of `(u - 1) ^ n * u ^ (-n - r - 1)` for `0 < r` and `0 < c ≤ 1`.
* `Papers.arxiv_2311_06877.integral_rpow_sub_one_mul_one_sub_pow_eq_integral_Ioi`: reciprocal change
  of variables `u = 1 / x` turning `∫ x in 0..c, x ^ (r - 1) * (1 - x) ^ n` into an improper
  integral over `(1 / c, ∞)`.
* `Papers.arxiv_2311_06877.strictAntiOn_sub_one_pow_succ_mul_rpow`: strict decrease of
  `(u - 1) ^ (n + 1) * u ^ (-n - r - 2)` on `[(n + 1 + r) / r, (n + 2 + r) / r]`.
* `integral_sub_one_pow_succ_mul_rpow_lt`: strict upper bound on the integral
  of `(u - 1) ^ (n + 1) * u ^ (-n - r - 2)` over `[(n + 1 + r) / r, (n + 2 + r) / r]`.

## Source correspondence

* `arXiv:2311.06877v1`, Section 2, equations `\label{2.0}`, `\label{2.0-b}`, `\label{2.0-c}`,
  Step 1 of `\label{lem-2.1}`, and `\label{2.6}`:
  `choose_add_sub_one_eq_gamma_div`, `one_div_beta_succ_left_mul_self`, and
  `sum_Icc_choose_add_sub_one_mul_choose`.
* `arXiv:2311.06877v1`, Section 2, Lemma 2.1 (`\label{lem-2.1}`) and equations `\label{2.1}`,
  `\label{2.2}`, `\label{2.4}`:
  `integral_rpow_sub_one_mul_one_sub_pow`,
  `rpow_mul_sum_choose_one_sub_pow_eq_one_div_beta_mul_integral`, and
  `negBinomBoundary_sum_eq_one_div_beta_mul_integral`.
* `arXiv:2311.06877v1`, Section 2, Lemma 2.2 (`\label{lem-2.2}`) and equations `\label{2.8}`,
  `\label{2.9}`, `\label{2.11}`:
  `integrableOn_Ioi_sub_one_pow_mul_rpow_mul_div_sub_one`,
  `integral_Ioi_sub_one_pow_mul_rpow_mul_div_sub_one`, and
  `sum_alternating_div_sub_div_choose_pow_eq`.
* `arXiv:2311.06877v1`, Section 2, reciprocal substitution `u = 1 / x` (lines 387–391) and strict
  monotonicity bound `\label{2.22}` (lines 404–420):
  `integrableOn_Ioi_sub_one_pow_mul_rpow_neg`,
  `integral_rpow_sub_one_mul_one_sub_pow_eq_integral_Ioi`,
  `strictAntiOn_sub_one_pow_succ_mul_rpow`, and `integral_sub_one_pow_succ_mul_rpow_lt`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped Topology

namespace Papers.arxiv_2311_06877

/-! ### Generalized binomial and Beta preliminaries -/

/-- For a natural number `n` and positive real parameter `r`, the generalized binomial coefficient
`Ring.choose (n + r - 1) n` equals `Γ(n + r) / (n! * Γ(r))`. -/
theorem choose_add_sub_one_eq_gamma_div (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Ring.choose ((n : ℝ) + r - 1) n =
      Real.Gamma ((n : ℝ) + r) / ((n.factorial : ℝ) * Real.Gamma r) := by
  have h1 := negativeBinomialWeightReal_eq_gamma (p := 1 / 2) hr.ne' n
  have h2 := negativeBinomialWeightReal_eq_coeff (p := 1 / 2) hr.le n
  have hpow : (1 - (1 / 2 : ℝ)) ^ n ≠ 0 := by positivity
  have hrpow : Real.rpow (1 / 2) r ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) r).ne'
  have hmc : (Ring.multichoose r n : ℝ) =
      Real.Gamma ((n : ℝ) + r) / ((n.factorial : ℝ) * Real.Gamma r) :=
    mul_right_cancel₀ hrpow (mul_right_cancel₀ hpow (h2.symm.trans h1))
  rw [Ring.multichoose_eq, add_comm r (n : ℝ)] at hmc
  exact hmc

/-- For a natural number `n` and positive real parameter `r`, the reciprocal of
`beta (n + 1) r * r` equals the generalized binomial coefficient `Ring.choose (n + r) n`. -/
theorem one_div_beta_succ_left_mul_self (n : ℕ) {r : ℝ} (hr : 0 < r) :
    1 / (beta ((n : ℝ) + 1) r * r) = Ring.choose ((n : ℝ) + r) n := by
  have hr1 : 0 < r + 1 := by linarith
  have hchoose := choose_add_sub_one_eq_gamma_div n hr1
  have hsub : (n : ℝ) + (r + 1) - 1 = (n : ℝ) + r := by ring
  rw [hsub] at hchoose
  rw [hchoose, ProbabilityTheory.beta]
  have hgn : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := Real.Gamma_nat_eq_factorial n
  have hgr : Real.Gamma (r + 1) = r * Real.Gamma r := Real.Gamma_add_one hr.ne'
  have hsum : (n : ℝ) + 1 + r = (n : ℝ) + (r + 1) := by ring
  have hgsum : Real.Gamma ((n : ℝ) + (r + 1)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
  have hgr0 : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
  rw [hgn, hsum, hgr]
  field_simp [hgsum, hfac, hgr0, hr.ne']

private lemma one_div_beta_nat_add_one (i : ℕ) {r : ℝ} (hr : 0 < r) :
    1 / beta ((i : ℝ) + 1) r =
      Real.Gamma ((i : ℝ) + 1 + r) / ((i.factorial : ℝ) * Real.Gamma r) := by
  rw [ProbabilityTheory.beta, Real.Gamma_nat_eq_factorial i]
  have hg : Real.Gamma ((i : ℝ) + 1 + r) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hf : (i.factorial : ℝ) ≠ 0 := by positivity
  have hgr : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
  field_simp [hg, hf, hgr]

private lemma choose_mul_one_div_beta_step {m i : ℕ} (hmi : m ≤ i) {r : ℝ} (hr : 0 < r) :
    1 / (r + (m : ℝ)) *
        ((((i + 1).choose m : ℝ) * (1 / beta (((i + 1 : ℕ) : ℝ) + 1) r)) -
          ((i.choose m : ℝ) * (1 / beta ((i : ℝ) + 1) r))) =
      Ring.choose (((i + 1 : ℕ) : ℝ) + r - 1) (i + 1) * ((i + 1).choose m : ℝ) := by
  rw [one_div_beta_nat_add_one (i + 1) hr, one_div_beta_nat_add_one i hr,
    choose_add_sub_one_eq_gamma_div (i + 1) hr]
  have hfac_i : (i.choose m : ℝ) * (m.factorial : ℝ) * ((i - m).factorial : ℝ) =
      (i.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hmi
  have hfac_succ :
      ((i + 1).choose m : ℝ) * (m.factorial : ℝ) * (((i + 1 - m).factorial : ℝ)) =
        ((i + 1).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_succ_of_le hmi)
  have hsub_succ : i + 1 - m = (i - m) + 1 := Nat.succ_sub hmi
  rw [hsub_succ, Nat.factorial_succ, Nat.cast_mul] at hfac_succ
  have hgamma_step :
      Real.Gamma (((i + 1 : ℕ) : ℝ) + 1 + r) =
        (((i : ℝ) + 1 + r) * Real.Gamma ((i : ℝ) + 1 + r)) := by
    have hshift : ((i + 1 : ℕ) : ℝ) + 1 + r = ((i : ℝ) + 1 + r) + 1 := by
      push_cast
      ring
    rw [hshift, Real.Gamma_add_one (by positivity)]
  have hgamma_same : ((i + 1 : ℕ) : ℝ) + r = (i : ℝ) + 1 + r := by
    push_cast
    ring
  rw [hgamma_step, hgamma_same]
  have hrm : r + (m : ℝ) ≠ 0 := by positivity
  have hfi : (i.factorial : ℝ) ≠ 0 := by positivity
  have hfi1 : ((i + 1).factorial : ℝ) ≠ 0 := by positivity
  have hfm : (m.factorial : ℝ) ≠ 0 := by positivity
  have hfim : ((i - m).factorial : ℝ) ≠ 0 := by positivity
  have hfim1 : (((i - m + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hgr : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
  have hci : (i.choose m : ℝ) =
      (i.factorial : ℝ) / ((m.factorial : ℝ) * ((i - m).factorial : ℝ)) := by
    field_simp [hfm, hfim]
    linarith [hfac_i]
  have hci1 : ((i + 1).choose m : ℝ) =
      ((i + 1).factorial : ℝ) /
        ((m.factorial : ℝ) * (((i - m + 1 : ℕ) : ℝ) * ((i - m).factorial : ℝ))) := by
    field_simp [hfm, hfim, hfim1]
    linarith [hfac_succ]
  rw [hci, hci1]
  field_simp [hrm, hfi, hfi1, hfm, hfim, hfim1, hgr]
  rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hmi]
  ring

/-- For natural numbers `m ≤ n` and a positive real parameter `r`, the sum of
`Ring.choose (i + r - 1) i * i.choose m` over `i ∈ Finset.Icc m n` telescopes to
`(1 / (r + m)) * n.choose m * (1 / beta (n + 1) r)`. -/
theorem sum_Icc_choose_add_sub_one_mul_choose {m n : ℕ} (hmn : m ≤ n) {r : ℝ} (hr : 0 < r) :
    (∑ i ∈ Finset.Icc m n, Ring.choose ((i : ℝ) + r - 1) i * (i.choose m : ℝ)) =
      1 / (r + (m : ℝ)) * (n.choose m : ℝ) * (1 / beta ((n : ℝ) + 1) r) := by
  induction n, hmn using Nat.le_induction with
  | base =>
      rw [Finset.Icc_self, Finset.sum_singleton, Nat.choose_self, Nat.cast_one, mul_one, mul_one,
        choose_add_sub_one_eq_gamma_div m hr, one_div_beta_nat_add_one m hr]
      have hshift : (m : ℝ) + 1 + r = ((m : ℝ) + r) + 1 := by ring
      rw [hshift, Real.Gamma_add_one (by positivity)]
      have hrm : r + (m : ℝ) ≠ 0 := by positivity
      have hfm : (m.factorial : ℝ) ≠ 0 := by positivity
      have hgr : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
      field_simp [hrm, hfm, hgr]
      ring
  | succ k hmk ih =>
      rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hmk), ih]
      have hstep := choose_mul_one_div_beta_step hmk hr
      linarith

/-! ### Incomplete Beta integral expansion and boundary sum formula -/

private lemma integral_rpow_sub_one_mul_one_sub_mul_pow (n : ℕ) {s μ lam : ℝ} (hs : 0 < s)
    (hlam0 : 0 ≤ lam) :
    ∫ x in (0 : ℝ)..lam, x ^ (s - 1) * (1 - μ * x) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k / (s + (k : ℝ)) * (n.choose k : ℝ) * μ ^ k * lam ^ (s + (k : ℝ)) := by
  have hae : EqOn (fun x : ℝ ↦ x ^ (s - 1) * (1 - μ * x) ^ n)
      (fun x : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℝ) ^ k * (n.choose k : ℝ) * μ ^ k) * x ^ (s + (k : ℝ) - 1)) (uIoc 0 lam) := by
    intro x hx
    dsimp only
    rw [uIoc_of_le hlam0] at hx
    have hx0 : 0 < x := hx.1
    have hbin : (1 - μ * x) ^ n =
        ∑ k ∈ Finset.range (n + 1), ((-1 : ℝ) ^ k * (n.choose k : ℝ) * μ ^ k) * x ^ k := by
      rw [show (1 : ℝ) - μ * x = -(μ * x) + 1 by ring, add_pow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, mul_pow]
      ring
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Real.rpow_natCast x k,
      show ((-1 : ℝ) ^ k * (n.choose k : ℝ) * μ ^ k) * x ^ (k : ℝ) =
        x ^ (k : ℝ) * ((-1 : ℝ) ^ k * (n.choose k : ℝ) * μ ^ k) by ring,
      ← mul_assoc, ← Real.rpow_add hx0]
    have hexp : s - 1 + (k : ℝ) = s + (k : ℝ) - 1 := by ring
    rw [hexp]
    ring
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ hae hx),
    intervalIntegral.integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk_gt : -1 < s + (k : ℝ) - 1 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    have hpos : 0 < s + (k : ℝ) := by positivity
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl hk_gt), sub_add_cancel,
      Real.zero_rpow hpos.ne', sub_zero]
    ring
  · intro k _
    have hk_gt : -1 < s + (k : ℝ) - 1 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      linarith
    exact (intervalIntegral.intervalIntegrable_rpow' hk_gt).const_mul _

/-- For any natural number `n`, positive real `r`, and `0 ≤ lam`, expanding `(1 - x) ^ n` by the
binomial theorem evaluates the incomplete Beta integral `∫ x in 0..lam, x ^ (r - 1) * (1 - x) ^ n`
as a finite alternating sum in powers `lam ^ (r + k)`. -/
theorem integral_rpow_sub_one_mul_one_sub_pow (n : ℕ) {r lam : ℝ} (hr : 0 < r)
    (hlam0 : 0 ≤ lam) :
    ∫ x in (0 : ℝ)..lam, x ^ (r - 1) * (1 - x) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ k / (r + (k : ℝ)) * (n.choose k : ℝ) * lam ^ (r + (k : ℝ)) := by
  simpa only [one_mul, one_pow, mul_one] using
    integral_rpow_sub_one_mul_one_sub_mul_pow n (μ := 1) hr hlam0

/-- For `0 < r` and `0 ≤ lam ≤ 1`, the partial sum of negative-binomial weights up to `n` at
success probability `lam` equals `(1 / beta (n + 1) r)` times the incomplete Beta integral
`∫ x in 0..lam, x ^ (r - 1) * (1 - x) ^ n`. -/
theorem rpow_mul_sum_choose_one_sub_pow_eq_one_div_beta_mul_integral (n : ℕ) {r lam : ℝ}
    (hr : 0 < r) (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    lam ^ r * ∑ k ∈ Finset.range (n + 1), Ring.choose ((k : ℝ) + r - 1) k * (1 - lam) ^ k =
      1 / beta ((n : ℝ) + 1) r * ∫ x in (0 : ℝ)..lam, x ^ (r - 1) * (1 - x) ^ n := by
  rcases hlam0.eq_or_lt with rfl | hlam_pos
  · rw [Real.zero_rpow hr.ne', zero_mul, intervalIntegral.integral_same, mul_zero]
  · let _ := isProbabilityMeasure_negativeBinomialMeasure hr.le hlam_pos hlam1
    have hcdf := negativeBinomialMeasure_real_Iic hr hlam_pos hlam1 n
    have hset : (Iic n : Set ℕ) = ↑(Finset.range (n + 1)) := by
      ext k
      simp
    have hlhs : (negativeBinomialMeasure r lam).real (Iic n) =
        lam ^ r * ∑ k ∈ Finset.range (n + 1),
          Ring.choose ((k : ℝ) + r - 1) k * (1 - lam) ^ k := by
      rw [hset, ← sum_measureReal_singleton, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [negativeBinomialMeasure_real_singleton hr.le hlam_pos hlam1 k,
        negativeBinomialWeightReal_eq_coeff hr.le k, Ring.multichoose_eq, add_comm r (k : ℝ),
        Real.rpow_eq_pow]
      ring
    have hrhs : regularizedIncompleteBeta r ((n : ℝ) + 1) lam =
        1 / beta ((n : ℝ) + 1) r * ∫ x in (0 : ℝ)..lam, x ^ (r - 1) * (1 - x) ^ n := by
      rw [regularizedIncompleteBeta_def_of_mem_Icc hr (by positivity) ⟨hlam0, hlam1⟩,
        add_sub_cancel_right, beta_comm r ((n : ℝ) + 1)]
      have hcongr : ∫ t in (0 : ℝ)..lam, t ^ (r - 1) * (1 - t) ^ (n : ℝ) =
          ∫ x in (0 : ℝ)..lam, x ^ (r - 1) * (1 - x) ^ n := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [Real.rpow_natCast]
      rw [hcongr]
      ring
    exact hlhs.symm.trans (hcdf.trans hrhs)

/-- At the expectation-cutoff boundary `lam = r / (n + r + 1)`, the partial negative-binomial mass
through `n` equals `(1 / beta (n + 1) r)` times the incomplete Beta integral over
`[0, r / (n + 1 + r)]`. -/
theorem negBinomBoundary_sum_eq_one_div_beta_mul_integral (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (r / ((n : ℝ) + r + 1)) ^ r *
        ∑ k ∈ Finset.range (n + 1),
          Ring.choose ((k : ℝ) + r - 1) k * (1 - r / ((n : ℝ) + r + 1)) ^ k =
      1 / beta ((n : ℝ) + 1) r *
        ∫ x in (0 : ℝ)..(r / ((n : ℝ) + 1 + r)), x ^ (r - 1) * (1 - x) ^ n := by
  have hlam0 : 0 ≤ r / ((n : ℝ) + r + 1) := by positivity
  have hlam1 : r / ((n : ℝ) + r + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [rpow_mul_sum_choose_one_sub_pow_eq_one_div_beta_mul_integral n hr hlam0 hlam1,
    show (n : ℝ) + 1 + r = (n : ℝ) + r + 1 by ring]

/-! ### Improper Beta-tail integral evaluation and alternating rational sum -/

private lemma hasDerivAt_neg_inv_mul_sub_one_pow_succ_mul_rpow (n : ℕ) {r u : ℝ} (hr : 0 < r)
    (hu : 0 < u) :
    HasDerivAt
      (fun t : ℝ ↦ -(1 / ((n : ℝ) + r + 1)) * (t - 1) ^ (n + 1) * t ^ (-((n : ℝ) + r + 1)))
      ((u - 1) ^ n * u ^ (-(n : ℝ) - r - 2) * (r * u / ((n : ℝ) + 1 + r) - 1)) u := by
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * (u - 1) ^ n * 1) u := by
    simpa only [Nat.add_sub_cancel] using ((hasDerivAt_id' u).sub_const 1).fun_pow (n + 1)
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (-((n : ℝ) + r + 1)))
      (-((n : ℝ) + r + 1) * u ^ (-((n : ℝ) + r + 1) - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu.ne')
  have hprod := ((h1.const_mul (-(1 / ((n : ℝ) + r + 1)))).mul h2)
  refine hprod.congr_deriv ?_
  have hexp1 : -((n : ℝ) + r + 1) - 1 = -(n : ℝ) - r - 2 := by ring
  have hexp2 : -((n : ℝ) + r + 1) = (-(n : ℝ) - r - 2) + 1 := by ring
  rw [hexp1, hexp2, Real.rpow_add_one hu.ne']
  have hden1 : (n : ℝ) + r + 1 ≠ 0 := by positivity
  have hden2 : (n : ℝ) + 1 + r ≠ 0 := by positivity
  push_cast
  field_simp [hden1, hden2]
  ring

private lemma tendsto_neg_inv_mul_sub_one_pow_succ_mul_rpow_atTop (n : ℕ) {r : ℝ} (hr : 0 < r) :
    Tendsto
      (fun t : ℝ ↦ -(1 / ((n : ℝ) + r + 1)) * (t - 1) ^ (n + 1) * t ^ (-((n : ℝ) + r + 1)))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ ((1 : ℝ) - t⁻¹) ^ (n + 1)) atTop (𝓝 1) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_inv_atTop_zero).pow (n + 1))
  have h2 : Tendsto (fun t : ℝ ↦ t ^ (-r)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop hr
  have hlim : Tendsto
      (fun t : ℝ ↦ -(1 / ((n : ℝ) + r + 1)) * ((1 : ℝ) - t⁻¹) ^ (n + 1) * t ^ (-r))
      atTop (𝓝 0) := by
    simpa using ((h1.const_mul (-(1 / ((n : ℝ) + r + 1)))).mul h2)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  have hexp : -((n : ℝ) + r + 1) = -(((n + 1 : ℕ) : ℝ)) + (-r) := by
    push_cast
    ring
  have hpow_inv : t ^ (-(((n + 1 : ℕ) : ℝ))) = (t⁻¹) ^ (n + 1) := by
    rw [Real.rpow_neg ht.le, Real.rpow_natCast, inv_pow]
  have hsub : (t - 1) * t⁻¹ = (1 : ℝ) - t⁻¹ := by
    field_simp [ht.ne']
  rw [hexp, Real.rpow_add ht, hpow_inv]
  calc
    -(1 / ((n : ℝ) + r + 1)) * ((1 : ℝ) - t⁻¹) ^ (n + 1) * t ^ (-r) =
        -(1 / ((n : ℝ) + r + 1)) * ((t - 1) * t⁻¹) ^ (n + 1) * t ^ (-r) := by rw [hsub]
    _ = -(1 / ((n : ℝ) + r + 1)) * (t - 1) ^ (n + 1) * ((t⁻¹) ^ (n + 1) * t ^ (-r)) := by
        rw [mul_pow]
        ring

private lemma nonneg_sub_one_pow_mul_rpow_mul_div_sub_one (n : ℕ) {r u : ℝ} (hr : 0 < r)
    (hu : u ∈ Ioi (((n : ℝ) + 1 + r) / r)) :
    0 ≤ (u - 1) ^ n * u ^ (-(n : ℝ) - r - 2) * (r * u / ((n : ℝ) + 1 + r) - 1) := by
  have hu_gt : ((n : ℝ) + 1 + r) / r < u := hu
  have ha_gt_one : 1 < ((n : ℝ) + 1 + r) / r := by
    rw [one_lt_div hr]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hu1 : 0 < u - 1 := by linarith
  have hu0 : 0 < u := by linarith
  have hfac : 0 < r * u / ((n : ℝ) + 1 + r) - 1 := by
    rw [sub_pos, one_lt_div (by positivity)]
    exact (div_lt_iff₀' hr).mp hu_gt
  positivity

private lemma boundary_rpow_simplification (n : ℕ) {r : ℝ} (hr : 0 < r) :
    1 / r * (((n : ℝ) + 1 + r) / r - 1) ^ (n + 1) *
        (((n : ℝ) + 1 + r) / r) ^ (-(n : ℝ) - r - 2) =
      r ^ r * ((n : ℝ) + 1) ^ (n + 1) / ((n : ℝ) + r + 1) ^ ((n : ℝ) + r + 2) := by
  have hnum_pos : 0 < (n : ℝ) + r + 1 := by positivity
  have hsub : ((n : ℝ) + 1 + r) / r - 1 = ((n : ℝ) + 1) / r := by
    field_simp [hr.ne']
    ring
  have hquot : (((n : ℝ) + 1 + r) / r) ^ (-(n : ℝ) - r - 2) =
      (r / ((n : ℝ) + r + 1)) ^ ((n : ℝ) + r + 2) := by
    have h1 : ((n : ℝ) + 1 + r) / r = (((n : ℝ) + r + 1) / r) := by ring
    have hexp : -(n : ℝ) - r - 2 = -((n : ℝ) + r + 2) := by ring
    rw [h1, hexp, Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
  rw [hsub, div_pow, hquot, Real.div_rpow hr.le hnum_pos.le]
  have hr_split : r ^ ((n : ℝ) + r + 2) = r * r ^ (n + 1) * r ^ r := by
    have hexp : (n : ℝ) + r + 2 = (1 + ((n + 1 : ℕ) : ℝ)) + r := by
      push_cast
      ring
    rw [hexp, Real.rpow_add hr, Real.rpow_add hr, Real.rpow_one, Real.rpow_natCast]
  rw [hr_split]
  have hr_pow_ne : r ^ (n + 1) ≠ 0 := by positivity
  have hden_ne : ((n : ℝ) + r + 1) ^ ((n : ℝ) + r + 2) ≠ 0 := by positivity
  field_simp [hr.ne', hr_pow_ne, hden_ne]

/-- For any natural number `n` and positive real parameter `r`, the improper integrand
`(u - 1) ^ n * u ^ (-n - r - 2) * (r * u / (n + 1 + r) - 1)` is integrable on
`((n + 1 + r) / r, ∞)`. -/
theorem integrableOn_Ioi_sub_one_pow_mul_rpow_mul_div_sub_one (n : ℕ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn
      (fun u : ℝ ↦ (u - 1) ^ n * u ^ (-(n : ℝ) - r - 2) * (r * u / ((n : ℝ) + 1 + r) - 1))
      (Ioi (((n : ℝ) + 1 + r) / r)) := by
  refine integrableOn_Ioi_deriv_of_nonneg'
    (fun u hu ↦ hasDerivAt_neg_inv_mul_sub_one_pow_succ_mul_rpow n hr ?_)
    (fun u hu ↦ nonneg_sub_one_pow_mul_rpow_mul_div_sub_one n hr hu)
    (tendsto_neg_inv_mul_sub_one_pow_succ_mul_rpow_atTop n hr)
  have ha_pos : 0 < ((n : ℝ) + 1 + r) / r := by positivity
  exact lt_of_lt_of_le ha_pos hu

/-- For any natural number `n` and positive real parameter `r`, the improper integral of
`(u - 1) ^ n * u ^ (-n - r - 2) * (r * u / (n + 1 + r) - 1)` over `((n + 1 + r) / r, ∞)` equals
`r ^ r * (n + 1) ^ (n + 1) / (n + r + 1) ^ (n + r + 2)`. -/
theorem integral_Ioi_sub_one_pow_mul_rpow_mul_div_sub_one (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ u in Ioi (((n : ℝ) + 1 + r) / r),
        (u - 1) ^ n * u ^ (-(n : ℝ) - r - 2) * (r * u / ((n : ℝ) + 1 + r) - 1) =
      r ^ r * ((n : ℝ) + 1) ^ (n + 1) / ((n : ℝ) + r + 1) ^ ((n : ℝ) + r + 2) := by
  have ha_pos : 0 < ((n : ℝ) + 1 + r) / r := by positivity
  rw [integral_Ioi_of_hasDerivAt_of_nonneg'
    (fun u hu ↦ hasDerivAt_neg_inv_mul_sub_one_pow_succ_mul_rpow n hr (lt_of_lt_of_le ha_pos hu))
    (fun u hu ↦ nonneg_sub_one_pow_mul_rpow_mul_div_sub_one n hr hu)
    (tendsto_neg_inv_mul_sub_one_pow_succ_mul_rpow_atTop n hr), zero_sub]
  rw [← boundary_rpow_simplification n hr]
  have hexp : -((n : ℝ) + r + 1) = (-(n : ℝ) - r - 2) + 1 := by ring
  rw [hexp, Real.rpow_add_one ha_pos.ne']
  have hden : (n : ℝ) + r + 1 ≠ 0 := by positivity
  field_simp [hr.ne', hden]
  ring

/-- For any natural number `n` and positive real parameter `r`, the difference between the two
alternating binomial rational sums with denominators `r + k` and `r + k + 1` at
`r / (n + r + 1)` equals `(1 / r) * (1 - r / (n + r + 1)) ^ (n + 1)`. -/
theorem sum_alternating_div_sub_div_choose_pow_eq (n : ℕ) {r : ℝ} (hr : 0 < r) :
    (∑ k ∈ Finset.range (n + 1),
        1 / (r + (k : ℝ)) * (-1 : ℝ) ^ k * (n.choose k : ℝ) * (r / ((n : ℝ) + r + 1)) ^ k) -
      (∑ k ∈ Finset.range (n + 1),
        1 / (r + (k : ℝ) + 1) * (-1 : ℝ) ^ k * (n.choose k : ℝ) *
          (r / ((n : ℝ) + r + 1)) ^ k) =
      1 / r * (1 - r / ((n : ℝ) + r + 1)) ^ (n + 1) := by
  let μ : ℝ := r / ((n : ℝ) + r + 1)
  have hsum1 :
      (∑ k ∈ Finset.range (n + 1),
          1 / (r + (k : ℝ)) * (-1 : ℝ) ^ k * (n.choose k : ℝ) * μ ^ k) =
        ∫ x in (0 : ℝ)..1, x ^ (r - 1) * (1 - μ * x) ^ n := by
    rw [integral_rpow_sub_one_mul_one_sub_mul_pow n (μ := μ) hr zero_le_one]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.one_rpow]
    ring
  have hsum2 :
      (∑ k ∈ Finset.range (n + 1),
          1 / (r + (k : ℝ) + 1) * (-1 : ℝ) ^ k * (n.choose k : ℝ) * μ ^ k) =
        ∫ x in (0 : ℝ)..1, x ^ r * (1 - μ * x) ^ n := by
    have hr1 : 0 < r + 1 := by linarith
    have h2 := integral_rpow_sub_one_mul_one_sub_mul_pow n (s := r + 1) (μ := μ) hr1 zero_le_one
    rw [add_sub_cancel_right] at h2
    rw [h2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.one_rpow, mul_one, show r + 1 + (k : ℝ) = r + (k : ℝ) + 1 by ring]
    ring
  change (∑ k ∈ Finset.range (n + 1),
      1 / (r + (k : ℝ)) * (-1 : ℝ) ^ k * (n.choose k : ℝ) * μ ^ k) -
    (∑ k ∈ Finset.range (n + 1),
      1 / (r + (k : ℝ) + 1) * (-1 : ℝ) ^ k * (n.choose k : ℝ) * μ ^ k) =
    1 / r * (1 - μ) ^ (n + 1)
  rw [hsum1, hsum2]
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (r - 1) * (1 - μ * x) ^ n) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn (by fun_prop)
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ x ^ r * (1 - μ * x) ^ n) volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by linarith)).mul_continuousOn (by fun_prop)
  rw [← intervalIntegral.integral_sub hint1 hint2]
  have hcombine : EqOn
      (fun x : ℝ ↦ x ^ (r - 1) * (1 - μ * x) ^ n - x ^ r * (1 - μ * x) ^ n)
      (fun x : ℝ ↦ x ^ (r - 1) * (1 - x) * (1 - μ * x) ^ n) (uIoc 0 1) := by
    intro x hx
    dsimp only
    rw [uIoc_of_le zero_le_one] at hx
    have hx0 : 0 < x := hx.1
    have hxr : x ^ r = x ^ (r - 1) * x := by
      rw [← Real.rpow_add_one hx0.ne', sub_add_cancel]
    rw [hxr]
    ring
  rw [intervalIntegral.integral_congr_ae (ae_of_all _ fun x hx ↦ hcombine hx)]
  let F : ℝ → ℝ := fun x ↦ x ^ r / r * (1 - μ * x) ^ (n + 1)
  have hcontF : ContinuousOn F (Icc 0 1) :=
    (((Real.continuous_rpow_const hr.le).div_const r).mul (by fun_prop)).continuousOn
  have hderivF : ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivWithinAt F (x ^ (r - 1) * (1 - x) * (1 - μ * x) ^ n) (Ioi x) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ r / r) (r * x ^ (r - 1) / r) x :=
      (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).div_const r
    have h2 : HasDerivAt (fun t : ℝ ↦ (1 - μ * t) ^ (n + 1))
        (((n + 1 : ℕ) : ℝ) * (1 - μ * x) ^ n * -(μ * 1)) x := by
      simpa only [Nat.add_sub_cancel] using
        (((hasDerivAt_id' x).const_mul μ).const_sub 1).fun_pow (n + 1)
    refine ((h1.mul h2).congr_deriv ?_).hasDerivWithinAt
    have hxr : x ^ r = x ^ (r - 1) * x := by
      rw [← Real.rpow_add_one hx.1.ne', sub_add_cancel]
    have hmu_lin : 1 - μ * x - (((n + 1 : ℕ) : ℝ) / r) * (μ * x) = 1 - x := by
      have hden : (n : ℝ) + r + 1 ≠ 0 := by positivity
      dsimp [μ]
      push_cast
      field_simp [hr.ne', hden]
      ring
    rw [hxr]
    calc
      r * x ^ (r - 1) / r * (1 - μ * x) ^ (n + 1) +
          (x ^ (r - 1) * x) / r * (((n + 1 : ℕ) : ℝ) * (1 - μ * x) ^ n * -(μ * 1)) =
        x ^ (r - 1) * (1 - μ * x) ^ n *
          (1 - μ * x - (((n + 1 : ℕ) : ℝ) / r) * (μ * x)) := by
          field_simp [hr.ne']
          ring
      _ = x ^ (r - 1) * (1 - x) * (1 - μ * x) ^ n := by
          rw [hmu_lin]
          ring
  have hintF : IntervalIntegrable (fun x : ℝ ↦ x ^ (r - 1) * (1 - x) * (1 - μ * x) ^ n)
      volume 0 1 := by
    have hbase : IntervalIntegrable (fun x : ℝ ↦ x ^ (r - 1) * ((1 - x) * (1 - μ * x) ^ n))
        volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (r := r - 1) (by linarith)).mul_continuousOn
        (by fun_prop)
    exact hbase.congr fun x _ ↦ by ring
  rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hcontF hderivF hintF]
  simp only [F, Real.one_rpow, Real.zero_rpow hr.ne', zero_div, zero_mul, sub_zero, mul_one]

/-! ### Reciprocal change of variables and strict integral bound -/

/-- For any natural number `n`, `0 < r`, and `0 < c ≤ 1`, the reciprocal-substituted Beta integrand
`(u - 1) ^ n * u ^ (-n - r - 1)` is integrable on `(1 / c, ∞)`. -/
theorem integrableOn_Ioi_sub_one_pow_mul_rpow_neg (n : ℕ) {r c : ℝ} (hr : 0 < r) (hc0 : 0 < c)
    (hc1 : c ≤ 1) :
    IntegrableOn (fun u : ℝ ↦ (u - 1) ^ n * u ^ (-(n : ℝ) - r - 1)) (Ioi (1 / c)) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc_ge : 0 ≤ 1 / c - 1 := sub_nonneg.mpr (one_le_one_div hc0 hc1)
  have htail : IntegrableOn
      (fun w : ℝ ↦ w ^ (((n : ℝ) + 1) - 1) * (1 + w) ^ (-(((n : ℝ) + 1) + r)))
      (Ioi (1 / c - 1)) :=
    (integrableOn_rpow_mul_one_add_rpow hn1 hr).mono_set (Ioi_subset_Ioi hc_ge)
  have hpull := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
    (fun u _ ↦ ((hasDerivAt_id' u).sub_const 1).hasDerivWithinAt)
    (sub_left_injective (b := (1 : ℝ))).injOn
    (fun w : ℝ ↦ w ^ (((n : ℝ) + 1) - 1) * (1 + w) ^ (-(((n : ℝ) + 1) + r)))).mp
    (by rwa [image_sub_const_Ioi])
  refine hpull.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [abs_one, one_smul, add_sub_cancel_right, Real.rpow_natCast]
  congr 1
  ring_nf

/-- For any natural number `n`, `0 < r`, and `0 < c ≤ 1`, substituting `u = 1 / x` rewrites the
incomplete Beta integral `∫ x in 0..c, x ^ (r - 1) * (1 - x) ^ n` as the improper integral
`∫ u in Ioi (1 / c), (u - 1) ^ n * u ^ (-n - r - 1)`. -/
theorem integral_rpow_sub_one_mul_one_sub_pow_eq_integral_Ioi (n : ℕ) {r c : ℝ} (hr : 0 < r)
    (hc0 : 0 < c) (hc1 : c ≤ 1) :
    ∫ x in (0 : ℝ)..c, x ^ (r - 1) * (1 - x) ^ n =
      ∫ u in Ioi (1 / c), (u - 1) ^ n * u ^ (-(n : ℝ) - r - 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hu00 : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  have hu01 : 1 - c < 1 := sub_lt_self 1 hc0
  have hshift := integral_image_eq_integral_abs_deriv_smul (s := Ioi (1 / c)) measurableSet_Ioi
    (fun u _ ↦ ((hasDerivAt_id' u).sub_const 1).hasDerivWithinAt)
    (sub_left_injective (b := (1 : ℝ))).injOn
    (fun w : ℝ ↦ w ^ (((n : ℝ) + 1) - 1) * (1 + w) ^ (-(((n : ℝ) + 1) + r)))
  have himg : (fun u : ℝ ↦ u - 1) '' Ioi (1 / c) = Ioi ((1 - c) / (1 - (1 - c))) := by
    rw [image_sub_const_Ioi]
    congr 1
    field_simp [hc0.ne']
    ring
  rw [himg, integral_Ioi_rpow_one_add_rpow_tail_eq hn1 hr hu00 hu01,
    ← regularizedIncompleteBeta_symm hr hn1 c,
    regularizedIncompleteBeta_def_of_mem_Icc hr hn1 ⟨hc0.le, hc1⟩,
    beta_comm ((n : ℝ) + 1) r, mul_div_cancel₀ _ (beta_pos hr hn1).ne'] at hshift
  refine (intervalIntegral.integral_congr fun x _ ↦ ?_).symm.trans (hshift.trans ?_)
  · rw [add_sub_cancel_right, Real.rpow_natCast]
  · refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [abs_one, one_smul, add_sub_cancel_right, Real.rpow_natCast]
    congr 1
    ring_nf

/-- For any natural number `n` and positive real parameter `r`, the function
`u ↦ (u - 1) ^ (n + 1) * u ^ (-n - r - 2)` is strictly decreasing on
`[(n + 1 + r) / r, (n + 2 + r) / r]`. -/
theorem strictAntiOn_sub_one_pow_succ_mul_rpow (n : ℕ) {r : ℝ} (hr : 0 < r) :
    StrictAntiOn (fun u : ℝ ↦ (u - 1) ^ (n + 1) * u ^ (-(n : ℝ) - r - 2))
      (Icc (((n : ℝ) + 1 + r) / r) (((n : ℝ) + 2 + r) / r)) := by
  let a := ((n : ℝ) + 1 + r) / r
  let b := ((n : ℝ) + 2 + r) / r
  have ha1 : 1 < a := by
    dsimp [a]
    rw [one_lt_div hr]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcont : ContinuousOn (fun u : ℝ ↦ (u - 1) ^ (n + 1) * u ^ (-(n : ℝ) - r - 2)) (Icc a b) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    exact continuousOn_id.rpow_const fun u hu ↦ Or.inl (by change u ≠ 0; linarith [hu.1, ha1])
  refine strictAntiOn_of_deriv_neg (convex_Icc a b) hcont fun u hu ↦ ?_
  rw [interior_Icc] at hu
  have hu1 : 0 < u - 1 := by linarith [hu.1, ha1]
  have hu0 : 0 < u := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * (u - 1) ^ n * 1) u := by
    simpa only [Nat.add_sub_cancel] using ((hasDerivAt_id' u).sub_const 1).fun_pow (n + 1)
  have h2 : HasDerivAt (fun t : ℝ ↦ t ^ (-(n : ℝ) - r - 2))
      ((-(n : ℝ) - r - 2) * u ^ (-(n : ℝ) - r - 2 - 1)) u :=
    Real.hasDerivAt_rpow_const (Or.inl hu0.ne')
  have hderiv : HasDerivAt (fun t : ℝ ↦ (t - 1) ^ (n + 1) * t ^ (-(n : ℝ) - r - 2))
      ((u - 1) ^ n * u ^ (-(n : ℝ) - r - 3) * ((n : ℝ) + r + 2 - (r + 1) * u)) u := by
    refine (h1.mul h2).congr_deriv ?_
    have hexp1 : -(n : ℝ) - r - 2 - 1 = -(n : ℝ) - r - 3 := by ring
    have hexp2 : -(n : ℝ) - r - 2 = (-(n : ℝ) - r - 3) + 1 := by ring
    rw [hexp1, hexp2, Real.rpow_add_one hu0.ne']
    push_cast
    ring
  rw [hderiv.deriv]
  have hpos_fac : 0 < (u - 1) ^ n * u ^ (-(n : ℝ) - r - 3) := by positivity
  have hneg_lin : (n : ℝ) + r + 2 - (r + 1) * u < 0 := by
    have hmul : (n : ℝ) + 1 + r < r * u := (div_lt_iff₀' hr).mp hu.1
    have hu_gt_one : 1 < u := lt_trans ha1 hu.1
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact mul_neg_of_pos_of_neg hpos_fac hneg_lin

/-- For any natural number `n` and positive real parameter `r`, the interval integral of
`(u - 1) ^ (n + 1) * u ^ (-n - r - 2)` from `(n + 1 + r) / r` to `(n + 2 + r) / r` is strictly
bounded above by `r ^ r * (n + 1) ^ (n + 1) / (n + r + 1) ^ (n + r + 2)`. -/
theorem integral_sub_one_pow_succ_mul_rpow_lt (n : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ u in (((n : ℝ) + 1 + r) / r)..(((n : ℝ) + 2 + r) / r),
        (u - 1) ^ (n + 1) * u ^ (-(n : ℝ) - r - 2) <
      r ^ r * ((n : ℝ) + 1) ^ (n + 1) / ((n : ℝ) + r + 1) ^ ((n : ℝ) + r + 2) := by
  let a := ((n : ℝ) + 1 + r) / r
  let b := ((n : ℝ) + 2 + r) / r
  let g : ℝ → ℝ := fun u ↦ (u - 1) ^ (n + 1) * u ^ (-(n : ℝ) - r - 2)
  have hab : a < b := by
    dsimp [a, b]
    exact div_lt_div_of_pos_right (by linarith) hr
  have ha1 : 1 < a := by
    dsimp [a]
    rw [one_lt_div hr]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hcont : ContinuousOn g (Icc a b) := by
    refine ContinuousOn.mul (by fun_prop) ?_
    exact continuousOn_id.rpow_const fun u hu ↦ Or.inl (by change u ≠ 0; linarith [hu.1, ha1])
  have hanti := strictAntiOn_sub_one_pow_succ_mul_rpow n hr
  have hlt : ∫ u in a..b, g u < ∫ _ in a..b, g a := by
    refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hab hcont continuousOn_const (fun u hu ↦ ?_) ⟨b, right_mem_Icc.mpr hab.le, ?_⟩
    · exact (hanti (left_mem_Icc.mpr hab.le) ⟨hu.1.le, hu.2⟩ hu.1).le
    · exact hanti (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  have hconst : ∫ _ in a..b, g a =
      1 / r * (((n : ℝ) + 1 + r) / r - 1) ^ (n + 1) *
        (((n : ℝ) + 1 + r) / r) ^ (-(n : ℝ) - r - 2) := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hsub : b - a = 1 / r := by
      dsimp [a, b]
      field_simp [hr.ne']
      ring
    rw [hsub]
    dsimp [g, a]
    ring
  rw [hconst] at hlt
  exact hlt.trans_eq (boundary_rpow_simplification n hr)

end Papers.arxiv_2311_06877
