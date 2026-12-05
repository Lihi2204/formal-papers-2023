module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shalosh B. Ekhad, Doron Zeilberger,
   "Experimenting with the Dym-Luks Ball and Cell Game (almost) Sixty Years Later",
   arXiv:2301.05633, https://arxiv.org/abs/2301.05633. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05633.Moments
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dym–Luks Expectation and Variance Approximations and Error Bounds (`n = 2, 3`)

Formalizes the Dym–Luks expectation approximation, error `E_n(r)`, formal variance approximation,
general one-step difference identity and upper bound (`n ≥ 2`), exact identity `E_2(r) = 0`, and
global bound `|E_3(r)| ≤ 1 / 4` under standard Lean axioms.

## Main declarations

* `dymLuksMeanApprox`, `dymLuksError`, `dymLuksVarianceApprox`: expectation approximation, error
  `E_n(r) = M_n(r) - dymLuksMeanApprox n r`, and variance approximation (`n = 3, r = 2` gives
  `-3 / 16 < 0` in `dymLuksVarianceApprox_three_two_eq`, `_lt_zero`).
* `dymLuksMean_sub_pred_mul_one_sub`, `dymLuksMean_le_sum_inv_one_sub`: one-step mean difference
  identity and harmonic-type upper bound (`n ≥ 2`).
* `dymLuksMean_two_cells`, `dymLuksError_two`: exact identity `E_2(r) = 0`.
* `dymLuksProbReal_three_cells_of_three_le`, `dymLuksProbReal_three_cells_two_of_four_le`,
  `dymLuksProbReal_three_cells_one_of_four_le`,
  `one_sub_dymLuksProbReal_three_cells_zero_of_four_le`: closed-form transition probabilities for
  `n = 3`, `r ≥ 4`.
* `dymLuksError_three_mono_of_two_le`, `abs_dymLuksError_three_le`: monotonicity for `r ≥ 2` and
  uniform bound `|E_3(r)| ≤ 1 / 4`.

## Source correspondence

* Expectation approximation, `E_n(r)`, `E_2(r) = 0`, and `|E_3(r)| ≤ 0.25` (`arXiv:2301.05633v1`,
  `main.tex` lines 94, 310–316); variance approximation (`main.tex` lines 336–337).
-/

public section

namespace Papers.arxiv_2301_05633

open scoped BigOperators

private lemma sum_Icc_one_succ {M : Type*} [AddCommMonoid M] (r : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.Icc 1 (r + 1), f j = (∑ j ∈ Finset.Icc 1 r, f j) + f (r + 1) := by
  rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), add_comm]

private lemma sum_range_succ_eq_zero_add_Icc {M : Type*} [AddCommMonoid M] (r : ℕ) (f : ℕ → M) :
    ∑ t ∈ Finset.range (r + 1), f t = f 0 + ∑ t ∈ Finset.Icc 1 r, f t := by
  induction r with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ, ih, add_assoc, ← sum_Icc_one_succ]

private lemma sum_Icc_split_left {M : Type*} [AddCommMonoid M] {a r : ℕ} (h : a ≤ r)
    (f : ℕ → M) :
    ∑ t ∈ Finset.Icc a r, f t = f a + ∑ t ∈ Finset.Icc (a + 1) r, f t := by
  rw [show Finset.Icc a r = insert a (Finset.Icc (a + 1) r) by
    ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega, Finset.sum_insert (by simp)]

private lemma pow_eq_mul_pred {α : Type*} [Monoid α] (x : α) {k : ℕ} (hk : 1 ≤ k) :
    x ^ k = x * x ^ (k - 1) := by
  conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]

/-! ### Section 1: Expectation approximation, error `E_n(r)`, and variance approximation -/

/-- Dym–Luks asymptotic expectation approximation `∑_{j = 1}^r j⁻¹ (n / (n - 1))^{j - 1}`. -/
noncomputable def dymLuksMeanApprox (n r : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 r, (j : ℝ)⁻¹ * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (j - 1)

theorem dymLuksMeanApprox_def : dymLuksMeanApprox = fun (n r : ℕ) ↦
    ∑ j ∈ Finset.Icc 1 r, (j : ℝ)⁻¹ * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (j - 1) := by rfl

theorem dymLuksMeanApprox_apply (n r : ℕ) : dymLuksMeanApprox n r =
    ∑ j ∈ Finset.Icc 1 r, (j : ℝ)⁻¹ * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (j - 1) := by rfl

/-- At `r = 0` balls, `dymLuksMeanApprox n 0 = 0`. -/
@[simp] theorem dymLuksMeanApprox_zero (n : ℕ) : dymLuksMeanApprox n 0 = 0 := by
  simp [dymLuksMeanApprox_apply]

/-- Step recurrence for `dymLuksMeanApprox` when incrementing `r` by `1`. -/
theorem dymLuksMeanApprox_succ (n r : ℕ) : dymLuksMeanApprox n (r + 1) =
    dymLuksMeanApprox n r + ((r + 1 : ℕ) : ℝ)⁻¹ * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ r := by
  simp [dymLuksMeanApprox_apply, sum_Icc_one_succ]

/-- Rewrite of `dymLuksMeanApprox n r` replacing `(n - 1 : ℕ)` by `(n : ℝ) - 1` for `n ≥ 2`. -/
theorem dymLuksMeanApprox_eq_of_two_le {n : ℕ} (hn : 2 ≤ n) (r : ℕ) : dymLuksMeanApprox n r =
    ∑ j ∈ Finset.Icc 1 r, (j : ℝ)⁻¹ * ((n : ℝ) / ((n : ℝ) - 1)) ^ (j - 1) := by
  rw [dymLuksMeanApprox_apply, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

/-- Nonnegativity of `dymLuksMeanApprox n r` for all `n, r : ℕ`. -/
theorem dymLuksMeanApprox_nonneg (n r : ℕ) : 0 ≤ dymLuksMeanApprox n r :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Strict positivity of `dymLuksMeanApprox n r` for `n ≥ 2` and `r ≥ 1`. -/
theorem dymLuksMeanApprox_pos {n r : ℕ} (hn : 2 ≤ n) (hr : 1 ≤ r) :
    0 < dymLuksMeanApprox n r := by
  rw [dymLuksMeanApprox_eq_of_two_le hn r, sum_Icc_split_left hr]
  have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have htail : 0 ≤ ∑ j ∈ Finset.Icc 2 r, (j : ℝ)⁻¹ * ((n : ℝ) / ((n : ℝ) - 1)) ^ (j - 1) :=
    Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by positivity) (pow_nonneg (div_nonneg (by positivity) (by linarith)) _)
  norm_num; linarith

/-- Dym–Luks expectation error `E_n(r) = M_n(r) - dymLuksMeanApprox n r`. -/
noncomputable def dymLuksError (n r : ℕ) : ℝ := dymLuksMean n r - dymLuksMeanApprox n r

theorem dymLuksError_def :
    dymLuksError = fun (n r : ℕ) ↦ dymLuksMean n r - dymLuksMeanApprox n r := by rfl

theorem dymLuksError_apply (n r : ℕ) :
    dymLuksError n r = dymLuksMean n r - dymLuksMeanApprox n r := by rfl

/-- At `r = 0` balls, `E_n(0) = 0`. -/
@[simp] theorem dymLuksError_zero (n : ℕ) : dymLuksError n 0 = 0 := by simp [dymLuksError_apply]

/-- At `r = 1` ball with `n ≥ 1` cells, `E_n(1) = 0`. -/
@[simp] theorem dymLuksError_one_balls {n : ℕ} (hn : 1 ≤ n) : dymLuksError n 1 = 0 := by
  rw [dymLuksError_apply, dymLuksMean_one hn, dymLuksMeanApprox_succ]; simp

/-- Formal Dym–Luks variance approximation
`∑_{j = 1}^r j⁻² (n / (n - 1))^{2 j - 2} - dymLuksMeanApprox n r`. -/
noncomputable def dymLuksVarianceApprox (n r : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 r, ((j : ℝ)⁻¹) ^ 2 * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * j - 2)) -
    dymLuksMeanApprox n r

theorem dymLuksVarianceApprox_def : dymLuksVarianceApprox = fun (n r : ℕ) ↦
    (∑ j ∈ Finset.Icc 1 r, ((j : ℝ)⁻¹) ^ 2 * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * j - 2)) -
      dymLuksMeanApprox n r := by rfl

theorem dymLuksVarianceApprox_apply (n r : ℕ) : dymLuksVarianceApprox n r =
    (∑ j ∈ Finset.Icc 1 r, ((j : ℝ)⁻¹) ^ 2 * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * j - 2)) -
      dymLuksMeanApprox n r := by rfl

/-- At `r = 0` balls, `dymLuksVarianceApprox n 0 = 0`. -/
@[simp] theorem dymLuksVarianceApprox_zero (n : ℕ) : dymLuksVarianceApprox n 0 = 0 := by
  simp [dymLuksVarianceApprox_apply]

/-- Step recurrence for `dymLuksVarianceApprox` when incrementing `r` by `1`. -/
theorem dymLuksVarianceApprox_succ (n r : ℕ) : dymLuksVarianceApprox n (r + 1) =
    dymLuksVarianceApprox n r +
      (((r + 1 : ℕ) : ℝ)⁻¹) ^ 2 * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (2 * r) -
      ((r + 1 : ℕ) : ℝ)⁻¹ * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ r := by
  rw [dymLuksVarianceApprox_apply, dymLuksVarianceApprox_apply, sum_Icc_one_succ,
    dymLuksMeanApprox_succ, show 2 * (r + 1) - 2 = 2 * r by omega]; ring

/-- Rewrite of `dymLuksVarianceApprox n r` replacing `(n - 1 : ℕ)` by `(n : ℝ) - 1` (`n ≥ 2`). -/
theorem dymLuksVarianceApprox_eq_of_two_le {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    dymLuksVarianceApprox n r =
      (∑ j ∈ Finset.Icc 1 r, ((j : ℝ)⁻¹) ^ 2 * ((n : ℝ) / ((n : ℝ) - 1)) ^ (2 * j - 2)) -
        ∑ j ∈ Finset.Icc 1 r, (j : ℝ)⁻¹ * ((n : ℝ) / ((n : ℝ) - 1)) ^ (j - 1) := by
  rw [dymLuksVarianceApprox_apply, ← dymLuksMeanApprox_eq_of_two_le hn r,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

/-- Exact negative value `dymLuksVarianceApprox 3 2 = -3 / 16`. -/
theorem dymLuksVarianceApprox_three_two_eq : dymLuksVarianceApprox 3 2 = -3 / 16 := by
  rw [dymLuksVarianceApprox_succ, dymLuksVarianceApprox_succ, dymLuksVarianceApprox_zero]; norm_num

/-- Counterexample showing `dymLuksVarianceApprox 3 2 < 0`. -/
theorem dymLuksVarianceApprox_three_two_lt_zero : dymLuksVarianceApprox 3 2 < 0 := by
  rw [dymLuksVarianceApprox_three_two_eq]; norm_num

/-! ### Section 2: General one-step difference identity and coarse upper bound (`n ≥ 2`) -/

/-- Nonnegativity of `dymLuksMean n r` for all `n ≥ 2` and `r : ℕ`. -/
theorem dymLuksMean_nonneg {n : ℕ} (hn : 2 ≤ n) (r : ℕ) : 0 ≤ dymLuksMean n r := by
  induction r using Nat.strong_induction_on with | ind r ih =>
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · rw [dymLuksMean_pos n hr]
    exact div_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun t ht ↦
      mul_nonneg (dymLuksProbReal_nonneg n r t)
        (ih (r - t) (by have := (Finset.mem_Icc.mp ht).1; omega))))
      (sub_pos.mpr (dymLuksProbReal_zero_lt_one hn hr)).le

/-- One-step difference identity for `dymLuksMean n r` (`n ≥ 2`, `r ≥ 1`). -/
theorem dymLuksMean_sub_pred_mul_one_sub {n : ℕ} (hn : 2 ≤ n) {r : ℕ} (hr : 1 ≤ r) :
    (1 - dymLuksProbReal n r 0) * (dymLuksMean n r - dymLuksMean n (r - 1)) =
      1 - ∑ t ∈ Finset.Icc 2 r,
        dymLuksProbReal n r t * (dymLuksMean n (r - 1) - dymLuksMean n (r - t)) := by
  have hne := (sub_pos.mpr (dymLuksProbReal_zero_lt_one hn hr)).ne'
  have htot := sum_dymLuksProbReal (by omega : 1 ≤ n) r
  rw [sum_range_succ_eq_zero_add_Icc] at htot
  have hdiff : ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksMean n (r - t) -
      (∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t) * dymLuksMean n (r - 1) =
    -∑ t ∈ Finset.Icc 2 r,
      dymLuksProbReal n r t * (dymLuksMean n (r - 1) - dymLuksMean n (r - t)) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
      sum_Icc_split_left hr, sub_self, zero_add]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [mul_sub, dymLuksMean_mul_one_sub n hr hne,
    show 1 - dymLuksProbReal n r 0 = ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t by linarith]
  linarith

/-- Coarse harmonic-type upper bound `M_n(r) ≤ ∑_{k = 1}^r 1 / (1 - P_{k, k}(n))` (`n ≥ 2`). -/
theorem dymLuksMean_le_sum_inv_one_sub {n : ℕ} (hn : 2 ≤ n) (r : ℕ) :
    dymLuksMean n r ≤ ∑ k ∈ Finset.Icc 1 r, 1 / (1 - dymLuksProbReal n k 0) := by
  induction r using Nat.strong_induction_on with | ind r ih =>
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · let S m := ∑ k ∈ Finset.Icc 1 m, 1 / (1 - dymLuksProbReal n k 0)
    have hden : 0 < 1 - dymLuksProbReal n r 0 := sub_pos.mpr (dymLuksProbReal_zero_lt_one hn hr)
    have hrec := dymLuksMean_mul_one_sub n hr hden.ne'
    have htot := sum_dymLuksProbReal (by omega : 1 ≤ n) r
    rw [sum_range_succ_eq_zero_add_Icc] at htot
    have hsum_le : ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t * dymLuksMean n (r - t) ≤
        (1 - dymLuksProbReal n r 0) * S (r - 1) := by
      rw [show 1 - dymLuksProbReal n r 0 = ∑ t ∈ Finset.Icc 1 r, dymLuksProbReal n r t by linarith,
        Finset.sum_mul]
      refine Finset.sum_le_sum fun t ht ↦ ?_
      have ht1 := (Finset.mem_Icc.mp ht).1
      exact mul_le_mul_of_nonneg_left ((ih (r - t) (by omega)).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega))
          fun k hk _ ↦ div_nonneg zero_le_one
            (sub_nonneg.mpr (dymLuksProbReal_zero_lt_one hn (Finset.mem_Icc.mp hk).1).le)))
        (dymLuksProbReal_nonneg n r t)
    have hmul : (1 - dymLuksProbReal n r 0) * dymLuksMean n r ≤
        (1 - dymLuksProbReal n r 0) * (1 / (1 - dymLuksProbReal n r 0) + S (r - 1)) := by
      rw [mul_add, mul_one_div_cancel hden.ne']; linarith
    refine (le_of_mul_le_mul_left hmul hden).trans_eq ?_
    dsimp [S]; rw [show r = (r - 1) + 1 by omega, sum_Icc_one_succ, Nat.sub_add_cancel hr, add_comm]

/-! ### Section 3: Exact two-cell identity `E_2(r) = 0` -/

/-- Exact expectation formula for two cells: `M_2(r) = ∑_{j = 1}^r j⁻¹ 2^{j - 1}`. -/
theorem dymLuksMean_two_cells (r : ℕ) : dymLuksMean 2 r = dymLuksMeanApprox 2 r := by
  induction r using Nat.strong_induction_on with | ind r ih =>
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ 3 ≤ r) with rfl | rfl | rfl | hr
  · simp
  · rw [dymLuksMean_one (by decide)]; simp [dymLuksMeanApprox_succ]
  · rw [dymLuksMean_two (by decide)]; simp [dymLuksMeanApprox_succ]; norm_num
  · have h0 : 1 - dymLuksProbReal 2 r 0 = (r : ℝ) / (2 : ℝ) ^ (r - 1) := by
      rw [dymLuksProbReal_two_zero_of_three_le hr]; ring
    have hpos : 0 < (r : ℝ) / (2 : ℝ) ^ (r - 1) := by positivity
    have hrec := dymLuksMean_mul_one_sub 2 (by omega : 1 ≤ r) (h0 ▸ hpos.ne')
    have htail : ∑ t ∈ Finset.Icc 2 r, dymLuksProbReal 2 r t * dymLuksMean 2 (r - t) = 0 :=
      Finset.sum_eq_zero fun t ht ↦ by
        rw [dymLuksProbReal_two_of_two_le hr (Finset.mem_Icc.mp ht).1, zero_mul]
    rw [sum_Icc_split_left (by omega : 1 ≤ r), htail, add_zero, h0,
      dymLuksProbReal_two_one_of_three_le hr] at hrec
    have hmean : dymLuksMean 2 r = dymLuksMean 2 (r - 1) + (r : ℝ)⁻¹ * (2 : ℝ) ^ (r - 1) :=
      mul_left_cancel₀ hpos.ne' (by rw [hrec]; field_simp [show (r : ℝ) ≠ 0 by positivity,
        show (2 : ℝ) ^ (r - 1) ≠ 0 by positivity]; ring)
    rw [hmean, ih (r - 1) (by omega), show r = (r - 1) + 1 by omega, dymLuksMeanApprox_succ]; simp

/-- Exact vanishing of the Dym–Luks error `E_2(r) = 0` for all `r : ℕ`. -/
theorem dymLuksError_two (r : ℕ) : dymLuksError 2 r = 0 := by
  rw [dymLuksError_apply, dymLuksMean_two_cells, sub_self]

/-! ### Section 4: Exact three-cell transition formulas and global bound `|E_3(r)| ≤ 1 / 4` -/

private lemma choose_two_rat (r : ℕ) (hr : 1 ≤ r) :
    (r.choose 2 : ℚ) = (r : ℚ) * ((r : ℚ) - 1) / 2 := by
  have hnat : r.choose 2 * 2 = r * (r - 1) := by
    have hd := Nat.descFactorial_eq_factorial_mul_choose r 2
    simp [Nat.descFactorial_succ, Nat.descFactorial_zero] at hd; linarith
  have hcast := congrArg (Nat.cast (R := ℚ)) hnat; push_cast [Nat.cast_sub hr] at hcast; linarith

/-- For `n = 3` cells and `r ≥ 4` balls, at most `2` balls can be captured in one round. -/
theorem dymLuksProbReal_three_cells_of_three_le {r t : ℕ} (hr : 4 ≤ r) (ht : 3 ≤ t) :
    dymLuksProbReal 3 r t = 0 := by
  rw [dymLuksProbReal_apply]; rcases eq_or_lt_of_le ht with rfl | ht3
  · rw [dymLuksProb_def, Finset.Icc_self, Finset.sum_singleton]
    simp [zero_pow (by omega : r - 3 ≠ 0)]
  · rw [dymLuksProb_eq_zero_of_cells_lt ht3, Rat.cast_zero]

/-- Closed-form transition probability `P_{r, r - 2}(3)` for `r ≥ 4`. -/
theorem dymLuksProbReal_three_cells_two_of_four_le {r : ℕ} (hr : 4 ≤ r) :
    dymLuksProbReal 3 r 2 = (r : ℝ) * ((r : ℝ) - 1) / (3 : ℝ) ^ (r - 1) := by
  have hq : dymLuksProb 3 r 2 = (r : ℚ) * ((r : ℚ) - 1) / (3 : ℚ) ^ (r - 1) := by
    have hz : ((3 - 3 : ℕ) : ℚ) ^ (r - 3) = 0 := by simp [zero_pow (by omega : r - 3 ≠ 0)]
    rw [dymLuksProb_def, show Finset.Icc 2 3 = {2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_singleton, hz, mul_zero, zero_div, add_zero, choose_two_rat r (by omega),
      pow_eq_mul_pred ((3 : ℕ) : ℚ) (by omega)]
    norm_num [Nat.choose]; field_simp [show (3 : ℚ) ^ (r - 1) ≠ 0 by positivity]
  rw [dymLuksProbReal_apply, hq]; push_cast; rfl

/-- Closed-form transition probability `P_{r, r - 1}(3)` for `r ≥ 4`. -/
theorem dymLuksProbReal_three_cells_one_of_four_le {r : ℕ} (hr : 4 ≤ r) :
    dymLuksProbReal 3 r 1 =
      (r : ℝ) * ((2 : ℝ) ^ (r - 1) - 2 * ((r : ℝ) - 1)) / (3 : ℝ) ^ (r - 1) := by
  have hq : dymLuksProb 3 r 1 =
      (r : ℚ) * ((2 : ℚ) ^ (r - 1) - 2 * ((r : ℚ) - 1)) / (3 : ℚ) ^ (r - 1) := by
    have hz : ((3 - 3 : ℕ) : ℚ) ^ (r - 3) = 0 := by simp [zero_pow (by omega : r - 3 ≠ 0)]
    rw [dymLuksProb_def, show Finset.Icc 1 3 = {1, 2, 3} by decide, Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton, hz, mul_zero, zero_div, add_zero,
      choose_two_rat r (by omega), pow_eq_mul_pred ((3 : ℕ) : ℚ) (by omega)]
    norm_num [Nat.choose]; field_simp [show (3 : ℚ) ^ (r - 1) ≠ 0 by positivity]; ring
  rw [dymLuksProbReal_apply, hq]; push_cast; rfl

/-- Closed-form escape probability `1 - P_{r, r}(3)` for `r ≥ 4`. -/
theorem one_sub_dymLuksProbReal_three_cells_zero_of_four_le {r : ℕ} (hr : 4 ≤ r) :
    1 - dymLuksProbReal 3 r 0 =
      (r : ℝ) * ((2 : ℝ) ^ (r - 1) - ((r : ℝ) - 1)) / (3 : ℝ) ^ (r - 1) := by
  have htot := sum_dymLuksProbReal (by decide : 1 ≤ 3) r
  have htail : ∑ t ∈ Finset.Icc 3 r, dymLuksProbReal 3 r t = 0 :=
    Finset.sum_eq_zero fun _ ht ↦
      dymLuksProbReal_three_cells_of_three_le hr (Finset.mem_Icc.mp ht).1
  rw [sum_range_succ_eq_zero_add_Icc, sum_Icc_split_left (by omega : 1 ≤ r),
    sum_Icc_split_left (by omega : 2 ≤ r), htail, add_zero] at htot
  rw [show 1 - dymLuksProbReal 3 r 0 = dymLuksProbReal 3 r 1 + dymLuksProbReal 3 r 2 by linarith,
    dymLuksProbReal_three_cells_one_of_four_le hr,
    dymLuksProbReal_three_cells_two_of_four_le hr]; ring

/-- Exact error `E_3(2) = -1 / 4`. -/
theorem dymLuksError_three_two : dymLuksError 3 2 = -1 / 4 := by
  rw [dymLuksError_apply, dymLuksMean_two (by decide)]; simp [dymLuksMeanApprox_succ]; norm_num

/-- Exact error `E_3(3) = -1 / 4`. -/
theorem dymLuksError_three_three : dymLuksError 3 3 = -1 / 4 := by
  rw [dymLuksError_apply, dymLuksMean_three (by decide)]; simp [dymLuksMeanApprox_succ]; norm_num

/-- Exact error `E_3(4) = -31 / 160`. -/
theorem dymLuksError_three_four : dymLuksError 3 4 = -31 / 160 := by
  rw [dymLuksError_apply, dymLuksMean_four (by decide)]; simp [dymLuksMeanApprox_succ]; norm_num

/-- Exact error `E_3(5) = -5 / 32`. -/
theorem dymLuksError_three_five : dymLuksError 3 5 = -5 / 32 := by
  rw [dymLuksError_apply, dymLuksMean_five (by decide)]; simp [dymLuksMeanApprox_succ]; norm_num

/-- Exact error `E_3(6) = -67 / 576`. -/
theorem dymLuksError_three_six : dymLuksError 3 6 = -67 / 576 := by
  have hp0 : 1 - dymLuksProbReal 3 6 0 = 2 / 3 := by
    rw [one_sub_dymLuksProbReal_three_cells_zero_of_four_le (r := 6) (by decide)]; norm_num
  have hrec := dymLuksMean_mul_one_sub 3 (by decide : 1 ≤ 6) (by rw [hp0]; norm_num)
  have htail : ∑ t ∈ Finset.Icc 3 6, dymLuksProbReal 3 6 t * dymLuksMean 3 (6 - t) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      rw [dymLuksProbReal_three_cells_of_three_le (by decide) (Finset.mem_Icc.mp ht).1, zero_mul]
  rw [sum_Icc_split_left (by decide : 1 ≤ 6), sum_Icc_split_left (by decide : 2 ≤ 6), htail,
    add_zero, hp0, dymLuksProbReal_three_cells_one_of_four_le (by decide),
    dymLuksProbReal_three_cells_two_of_four_le (by decide), dymLuksMean_four (by decide),
    dymLuksMean_five (by decide)] at hrec
  norm_num at hrec; rw [dymLuksError_apply]; simp [dymLuksMeanApprox_succ]; linarith

private lemma two_pow_sub_pred_pos {r : ℕ} : (0 : ℝ) < (2 : ℝ) ^ (r - 1) - ((r : ℝ) - 1) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · norm_num
  · have hcast : ((r - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (r - 1) := by exact_mod_cast Nat.lt_two_pow_self
    rw [Nat.cast_sub hr, Nat.cast_one] at hcast; linarith

private lemma dymLuksMeanApprox_three_sub_pred {m : ℕ} (hm : 1 ≤ m) :
    dymLuksMeanApprox 3 m - dymLuksMeanApprox 3 (m - 1) =
      (3 : ℝ) ^ (m - 1) / ((m : ℝ) * (2 : ℝ) ^ (m - 1)) := by
  conv_lhs => rw [show m = (m - 1) + 1 by omega, dymLuksMeanApprox_succ]
  rw [show ((m - 1 + 1 : ℕ) : ℝ) = (m : ℝ) by exact_mod_cast (by omega : m - 1 + 1 = m)]
  norm_num [div_pow]; field_simp [show (m : ℝ) ≠ 0 by positivity,
    show (2 : ℝ) ^ (m - 1) ≠ 0 by positivity]

private lemma dymLuksMean_three_step_rec {r : ℕ} (hr : 4 ≤ r) :
    (1 - dymLuksProbReal 3 r 0) * (dymLuksMean 3 r - dymLuksMean 3 (r - 1)) =
      1 - dymLuksProbReal 3 r 2 * (dymLuksMean 3 (r - 1) - dymLuksMean 3 (r - 2)) := by
  have hrec := dymLuksMean_sub_pred_mul_one_sub (by decide : 2 ≤ 3) (by omega : 1 ≤ r)
  have htail : ∑ t ∈ Finset.Icc 3 r,
      dymLuksProbReal 3 r t * (dymLuksMean 3 (r - 1) - dymLuksMean 3 (r - t)) = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      rw [dymLuksProbReal_three_cells_of_three_le hr (Finset.mem_Icc.mp ht).1, zero_mul]
  rwa [sum_Icc_split_left (by omega : 2 ≤ r), htail, add_zero] at hrec

/-- Exact one-step difference identity for `E_3(r)` when `r ≥ 4`. -/
theorem dymLuksError_three_sub_pred_of_four_le {r : ℕ} (hr : 4 ≤ r) :
    dymLuksError 3 r - dymLuksError 3 (r - 1) =
      (((r : ℝ) - 1) / ((2 : ℝ) ^ (r - 1) - ((r : ℝ) - 1))) *
        ((3 : ℝ) ^ (r - 1) / ((r : ℝ) * (2 : ℝ) ^ (r - 1)) -
          (dymLuksMean 3 (r - 1) - dymLuksMean 3 (r - 2))) := by
  have hrec := dymLuksMean_three_step_rec hr
  rw [one_sub_dymLuksProbReal_three_cells_zero_of_four_le hr,
    dymLuksProbReal_three_cells_two_of_four_le hr] at hrec
  have hd_pos : 0 < (2 : ℝ) ^ (r - 1) - ((r : ℝ) - 1) := two_pow_sub_pred_pos
  have hscaled := congrArg ((3 : ℝ) ^ (r - 1) * ·) hrec
  field_simp [show (3 : ℝ) ^ (r - 1) ≠ 0 by positivity] at hscaled
  rw [show dymLuksError 3 r - dymLuksError 3 (r - 1) = (dymLuksMean 3 r - dymLuksMean 3 (r - 1)) -
    (dymLuksMeanApprox 3 r - dymLuksMeanApprox 3 (r - 1)) by simp [dymLuksError_apply]; ring,
    dymLuksMeanApprox_three_sub_pred (by omega)]
  field_simp [hd_pos.ne', show (r : ℝ) ≠ 0 by positivity, show (2 : ℝ) ^ (r - 1) ≠ 0 by positivity]
  linear_combination hscaled * (2 : ℝ) ^ (r - 1)

private lemma four_mul_le_three_pow {k : ℕ} (hk : 4 ≤ k) : 4 * k ≤ 3 * 2 ^ (k - 1) + 2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih => rw [Nat.add_sub_cancel, pow_eq_mul_pred (2 : ℕ) (by omega)]; omega

private lemma dymLuksMean_three_step_bounds {s : ℕ} (hs : 4 ≤ s) :
    0 ≤ dymLuksMean 3 s - dymLuksMean 3 (s - 1) ∧
      dymLuksMean 3 s - dymLuksMean 3 (s - 1) ≤ 1 / (1 - dymLuksProbReal 3 s 0) := by
  induction s, hs using Nat.le_induction with
  | base =>
    rw [dymLuksMean_four (by decide), dymLuksMean_three (by decide),
      one_sub_dymLuksProbReal_three_cells_zero_of_four_le (by decide)]; norm_num
  | succ k hk ih =>
    have hrec := dymLuksMean_three_step_rec (by omega : 4 ≤ k + 1)
    rw [Nat.add_sub_cancel, show k + 1 - 2 = k - 1 by omega] at hrec
    have hden {m : ℕ} (hm : 1 ≤ m) : 0 < 1 - dymLuksProbReal 3 m 0 :=
      sub_pos.mpr (dymLuksProbReal_zero_lt_one (by decide) hm)
    have hden_pos := hden (by omega : 1 ≤ k + 1)
    have hden_k := hden (by omega : 1 ≤ k)
    have hp2_le : dymLuksProbReal 3 (k + 1) 2 ≤ 1 - dymLuksProbReal 3 k 0 := by
      rw [dymLuksProbReal_three_cells_two_of_four_le (by omega),
        one_sub_dymLuksProbReal_three_cells_zero_of_four_le hk, Nat.add_sub_cancel,
        show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring,
        pow_eq_mul_pred (3 : ℝ) (by omega), div_le_div_iff₀ (by positivity) (by positivity)]
      have hcast : 4 * (k : ℝ) ≤ 3 * (2 : ℝ) ^ (k - 1) + 2 := by
        exact_mod_cast four_mul_le_three_pow hk
      nlinarith [show (0 : ℝ) ≤ (k : ℝ) * (3 : ℝ) ^ (k - 1) by positivity,
        show ((k : ℝ) + 1) * ((k : ℝ) + 1 - 1) = ((k : ℝ) + 1) * (k : ℝ) by ring]
    have hprod_le : dymLuksProbReal 3 (k + 1) 2 * (dymLuksMean 3 k - dymLuksMean 3 (k - 1)) ≤ 1 :=
      (mul_le_mul hp2_le ih.2 (by simpa using ih.1) hden_k.le).trans_eq
        (mul_one_div_cancel hden_k.ne')
    refine ⟨?_, ?_⟩ <;> rw [Nat.add_sub_cancel]
    · exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ (1 - dymLuksProbReal 3 (k + 1) 0) * _)
        hden_pos
    · rw [le_div_iff₀' hden_pos, hrec]
      linarith [mul_nonneg (dymLuksProbReal_nonneg 3 (k + 1) 2) ih.1]

private lemma poly_le_sub_three_mul_two_pow {r : ℕ} (hr : 7 ≤ r) :
    3 * (r - 1) * (r - 2) ≤ (r - 3) * 2 ^ (r - 2) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Nat.add_sub_cancel, pow_eq_mul_pred (2 : ℕ) (by omega), show k + 1 - 2 - 1 = k - 2 by omega]
    zify [show 1 ≤ k by omega, show 2 ≤ k by omega, show 3 ≤ k by omega,
      show 2 ≤ k + 1 by omega, show 3 ≤ k + 1 by omega] at ih ⊢
    nlinarith [show (7 : ℤ) ≤ k by exact_mod_cast hk, show (0 : ℤ) ≤ 2 ^ (k - 2) by positivity]

private lemma inv_one_sub_dymLuksProbReal_three_le {r : ℕ} (hr : 7 ≤ r) :
    1 / (1 - dymLuksProbReal 3 (r - 1) 0) ≤
      (3 : ℝ) ^ (r - 1) / ((r : ℝ) * (2 : ℝ) ^ (r - 1)) := by
  rw [one_sub_dymLuksProbReal_three_cells_zero_of_four_le (by omega : 4 ≤ r - 1)]
  have hd_pos : 0 < (2 : ℝ) ^ (r - 2) - ((r : ℝ) - 2) := by
    have h := two_pow_sub_pred_pos (r := r - 1)
    rw [Nat.cast_sub (by omega), Nat.cast_one, show r - 1 - 1 = r - 2 by omega] at h; linarith
  have hcast := Nat.cast_le (α := ℝ).mpr (poly_le_sub_three_mul_two_pow hr)
  push_cast [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_sub (by omega : 2 ≤ r),
    Nat.cast_sub (by omega : 3 ≤ r)] at hcast
  have hr_ge7 : (7 : ℝ) ≤ r := by exact_mod_cast hr
  rw [Nat.cast_sub (by omega), Nat.cast_one, show ((r : ℝ) - 1 - 1) = (r : ℝ) - 2 by ring,
    one_div_div, pow_eq_mul_pred (3 : ℝ) (k := r - 1) (by omega),
    pow_eq_mul_pred (2 : ℝ) (k := r - 1) (by omega), show r - 1 - 1 = r - 2 by omega,
    div_le_div_iff₀ (mul_pos (by linarith) hd_pos) (by positivity)]
  nlinarith [show (0 : ℝ) < (3 : ℝ) ^ (r - 2) by positivity]

/-- Monotonicity of `E_3(r)` for `r ≥ 2`: `E_3(r) ≤ E_3(r + 1)`. -/
theorem dymLuksError_three_mono_of_two_le {r : ℕ} (hr : 2 ≤ r) :
    dymLuksError 3 r ≤ dymLuksError 3 (r + 1) := by
  rcases lt_or_ge r 6 with hr6 | hr6
  · rcases (by omega : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with rfl | rfl | rfl | rfl <;>
      simp [dymLuksError_three_two, dymLuksError_three_three, dymLuksError_three_four,
        dymLuksError_three_five, dymLuksError_three_six] <;> norm_num
  · have hstep := dymLuksError_three_sub_pred_of_four_le (r := r + 1) (by omega)
    rw [Nat.add_sub_cancel, show r + 1 - 2 = r - 1 by omega] at hstep
    have hd_pos : 0 < (2 : ℝ) ^ r - (r : ℝ) := by simpa using two_pow_sub_pred_pos (r := r + 1)
    have hcoeff : 0 ≤ (((r + 1 : ℕ) : ℝ) - 1) / ((2 : ℝ) ^ r - (((r + 1 : ℕ) : ℝ) - 1)) :=
      div_nonneg (by push_cast; linarith) (by push_cast at hd_pos ⊢; linarith)
    have hb := (dymLuksMean_three_step_bounds (by omega : 4 ≤ r)).2
    have hi := inv_one_sub_dymLuksProbReal_three_le (r := r + 1) (by omega)
    rw [Nat.add_sub_cancel] at hi
    linarith [mul_nonneg hcoeff (by linarith : 0 ≤ (3 : ℝ) ^ r / (((r + 1 : ℕ) : ℝ) * (2 : ℝ) ^ r) -
      (dymLuksMean 3 r - dymLuksMean 3 (r - 1)))]

private lemma thirtyTwo_mul_sub_le {r : ℕ} (hr : 7 ≤ r) : 32 * (r - 1) ≤ 3 * 2 ^ (r - 1) := by
  induction r, hr using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [Nat.add_sub_cancel, pow_eq_mul_pred (2 : ℕ) (by omega)]
    zify [show 1 ≤ k by omega] at ih ⊢; linarith

private lemma dymLuksError_three_step_le_of_seven_le {r : ℕ} (hr : 7 ≤ r) :
    dymLuksError 3 r - dymLuksError 3 (r - 1) ≤ (8 / 29 : ℝ) * (3 / 4 : ℝ) ^ (r - 2) := by
  have hmono : dymLuksError 3 (r - 2) ≤ dymLuksError 3 (r - 1) := by
    simpa [show r - 2 + 1 = r - 1 by omega] using
      dymLuksError_three_mono_of_two_le (r := r - 2) (by omega)
  have hr_ge7 : (7 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : (0 : ℝ) < (r : ℝ) - 1 := by linarith
  have h2_pos : (0 : ℝ) < (2 : ℝ) ^ (r - 2) := by positivity
  have hdm_ge : (3 : ℝ) ^ (r - 2) / (((r : ℝ) - 1) * (2 : ℝ) ^ (r - 2)) ≤
      dymLuksMean 3 (r - 1) - dymLuksMean 3 (r - 2) := by
    have hda := dymLuksMeanApprox_three_sub_pred (by omega : 1 ≤ r - 1)
    rw [Nat.cast_sub (by omega), Nat.cast_one, show r - 1 - 1 = r - 2 by omega] at hda
    simp only [dymLuksError_apply] at hmono; linarith
  have hd_pos : 0 < (2 : ℝ) ^ (r - 1) - ((r : ℝ) - 1) := two_pow_sub_pred_pos
  have hden29 : (29 / 32 : ℝ) * (2 : ℝ) ^ (r - 1) ≤ (2 : ℝ) ^ (r - 1) - ((r : ℝ) - 1) := by
    have hcast := Nat.cast_le (α := ℝ).mpr (thirtyTwo_mul_sub_le hr)
    push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at hcast; linarith
  calc dymLuksError 3 r - dymLuksError 3 (r - 1)
      ≤ (((r : ℝ) - 1) / ((2 : ℝ) ^ (r - 1) - ((r : ℝ) - 1))) *
          ((3 : ℝ) ^ (r - 1) / ((r : ℝ) * (2 : ℝ) ^ (r - 1)) -
            (3 : ℝ) ^ (r - 2) / (((r : ℝ) - 1) * (2 : ℝ) ^ (r - 2))) := by
        rw [dymLuksError_three_sub_pred_of_four_le (by omega)]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_left hdm_ge _) (div_nonneg hr1.le hd_pos.le)
    _ = ((3 : ℝ) ^ (r - 2) / (2 : ℝ) ^ (r - 2)) * ((r : ℝ) - 3) /
          (2 * (r : ℝ) * ((2 : ℝ) ^ (r - 1) - ((r : ℝ) - 1))) := by
        rw [pow_eq_mul_pred (3 : ℝ) (by omega), pow_eq_mul_pred (2 : ℝ) (by omega),
          show r - 1 - 1 = r - 2 by omega]; field_simp [hd_pos.ne', hr1.ne', h2_pos.ne']; ring
    _ ≤ ((3 : ℝ) ^ (r - 2) / (2 : ℝ) ^ (r - 2)) * (r : ℝ) /
          (2 * (r : ℝ) * ((29 / 32 : ℝ) * (2 : ℝ) ^ (r - 1))) :=
        div_le_div₀ (by positivity) (by gcongr; linarith) (by positivity)
          (mul_le_mul_of_nonneg_left hden29 (by positivity))
    _ = (8 / 29 : ℝ) * (3 / 4 : ℝ) ^ (r - 2) := by
        rw [pow_eq_mul_pred (2 : ℝ) (k := r - 1) (by omega), show r - 1 - 1 = r - 2 by omega,
          div_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
        field_simp [h2_pos.ne']; rw [show 2 * (r - 2) = (r - 2) * 2 by ring, pow_mul]; ring

/-- Global uniform error bound `|E_3(r)| ≤ 1 / 4` for all `r : ℕ`. -/
theorem abs_dymLuksError_three_le (r : ℕ) : |dymLuksError 3 r| ≤ 1 / 4 := by
  have hlower : -1 / 4 ≤ dymLuksError 3 r := by
    rcases (by omega : r = 0 ∨ r = 1 ∨ 2 ≤ r) with rfl | rfl | hr
    · simp; norm_num
    · rw [dymLuksError_one_balls (by decide)]; norm_num
    · induction r, hr using Nat.le_induction with
      | base => rw [dymLuksError_three_two]
      | succ k hk ih => exact ih.trans (dymLuksError_three_mono_of_two_le hk)
  have hupper : dymLuksError 3 r ≤ 1 / 4 := by
    rcases lt_or_ge r 6 with hr | hr
    · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5) with
        rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dymLuksError_three_two,
        dymLuksError_three_three, dymLuksError_three_four, dymLuksError_three_five] <;> norm_num
    · have hb : dymLuksError 3 r ≤ dymLuksError 3 6 +
          (8 / 29 : ℝ) * (3 / 4 : ℝ) ^ 5 * ∑ j ∈ Finset.range (r - 6), (3 / 4 : ℝ) ^ j := by
        clear hlower; induction r, hr using Nat.le_induction with
        | base => simp
        | succ k hk ih =>
          have hs := dymLuksError_three_step_le_of_seven_le (r := k + 1) (by omega)
          rw [Nat.add_sub_cancel, show k + 1 - 2 = 5 + (k - 6) by omega, pow_add,
            ← mul_assoc] at hs
          rw [show k + 1 - 6 = (k - 6) + 1 by omega, Finset.sum_range_succ, mul_add]; linarith
      have hgeom : ∑ j ∈ Finset.range (r - 6), (3 / 4 : ℝ) ^ j ≤ 4 := by
        rw [geom_sum_eq (by norm_num),
          show ((3 / 4 : ℝ) ^ (r - 6) - 1) / (3 / 4 - 1) = 4 * (1 - (3 / 4 : ℝ) ^ (r - 6)) by ring]
        linarith [show 0 ≤ (3 / 4 : ℝ) ^ (r - 6) by positivity]
      nlinarith [dymLuksError_three_six, show 0 ≤ (8 / 29 : ℝ) * (3 / 4 : ℝ) ^ 5 by positivity,
        show (-67 / 576 : ℝ) + (8 / 29 : ℝ) * (3 / 4 : ℝ) ^ 5 * 4 ≤ 1 / 4 by norm_num]
  exact abs_le.mpr ⟨by linarith, hupper⟩

end Papers.arxiv_2301_05633
