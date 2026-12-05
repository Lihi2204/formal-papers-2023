module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Lasjaunias, Jean-Paul Tran, "A note
   on the equality $\pi^2/6= \sum_{n\geq 1} 1/n^2$", arXiv:2312.02245 (v1),
   https://arxiv.org/abs/2312.02245v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2312_02245/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.CentralBinom
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Core Definitions and Sequence API for `arXiv:2312.02245v1`

This module introduces the power-series coefficients, functions, and rational product factors
appearing in Alain Lasjaunias and Jean-Paul Tran,
*A note on the equality $\pi^2/6 = \sum_{n=1}^{\infty} 1/n^2$* (`arXiv:2312.02245v1`),
together with their basic algebraic and positivity APIs.

## Main declarations

* `Papers.arxiv_2312_02245.u`: Maclaurin coefficients $u_n = \frac{2^{-2n}}{2n+1}\binom{2n}{n}$
  of $\arcsin(x)$ for $n \ge 0$, with `u_def`, `u_eq_centralBinomHalf_div`, `u_zero`, `u_pos`,
  and `u_le_inv_two_mul_add_one`.
* `Papers.arxiv_2312_02245.f`: the squared arcsine function $f(x) = (\arcsin(x))^2$, with
  `f_def`, `f_zero`, and `f_neg`.
* `Papers.arxiv_2312_02245.v`: Cauchy-product power-series coefficients of $f(x)$ indexed so
  that $v_0 = 0$ and $v_{n+1} = \sum_{i=0}^n u_i u_{n-i}$ for $n \ge 0$, with `v_zero`, `v_succ`,
  `v_one`, `v_nonneg`, `v_pos`, and `v_le_natCast`.
* `Papers.arxiv_2312_02245.w`: rational product factors $w_i = \frac{4i^2}{(2i+2)(2i+1)}$ for
  $i \ge 1$, with `w_def` and `w_pos`.

## Source correspondence

* `main.tex` (lines 33–43, Equations `(1)`, `(2)`, and `(6)`):
  - Equation `(1)`: `u`, `u_def`, `u_eq_centralBinomHalf_div`, `u_zero`, `u_pos`.
  - Equation `(2)`: `f`, `f_def`, `f_zero`, `f_neg`, `v`, `v_zero`, `v_succ`, `v_one`.
  - Equation `(6)`: `w`, `w_def`, `w_pos`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset

namespace Papers.arxiv_2312_02245

/-- The $n$-th odd-index Maclaurin coefficient $u_n = \frac{2^{-2n}}{2n+1}\binom{2n}{n}$ of
$\arcsin(x)$ for $n \ge 0$. -/
def u (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (-(2 * (n : ℤ))) / (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ)

/-- Defining formula for `u`. -/
theorem u_def (n : ℕ) :
    u n = (2 : ℝ) ^ (-(2 * (n : ℤ))) / (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
  dsimp [u]

/-- Bridge expressing `u n` in terms of `Real.centralBinomHalf n = Nat.centralBinom n / 4 ^ n`. -/
theorem u_eq_centralBinomHalf_div (n : ℕ) :
    u n = Real.centralBinomHalf n / (2 * (n : ℝ) + 1) := by
  rw [u_def, Real.centralBinomHalf_def]
  have hpow : (2 : ℝ) ^ (-(2 * (n : ℤ))) = ((4 : ℝ) ^ n)⁻¹ := by
    rw [zpow_neg, show (2 : ℤ) * (n : ℤ) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
      pow_mul]
    norm_num
  rw [hpow]
  ring

/-- Initial coefficient $u_0 = 1$. -/
@[simp]
theorem u_zero : u 0 = 1 := by
  simp [u_eq_centralBinomHalf_div]

/-- Every coefficient `u n` is strictly positive. -/
theorem u_pos (n : ℕ) : 0 < u n := by
  rw [u_eq_centralBinomHalf_div]
  exact div_pos (Real.centralBinomHalf_pos n) (by positivity)

/-- Upper bound `u n ≤ 1 / (2 * n + 1)`. -/
theorem u_le_inv_two_mul_add_one (n : ℕ) : u n ≤ 1 / (2 * (n : ℝ) + 1) := by
  rw [u_eq_centralBinomHalf_div]
  have hnonneg : 0 ≤ 2 * (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact div_le_div_of_nonneg_right (Real.centralBinomHalf_le_one n) hnonneg

/-- Uniform upper bound `u n ≤ 1` for all `n : ℕ`. -/
theorem u_le_one (n : ℕ) : u n ≤ 1 := by
  refine (u_le_inv_two_mul_add_one n).trans ?_
  rw [div_le_one (by positivity)]
  linarith [Nat.cast_nonneg (α := ℝ) n]

/-- The squared arcsine function $f(x) = (\arcsin(x))^2$. -/
def f (x : ℝ) : ℝ :=
  (Real.arcsin x) ^ 2

/-- Defining formula for `f`. -/
theorem f_def (x : ℝ) : f x = (Real.arcsin x) ^ 2 := by
  dsimp [f]

/-- Value at the origin `f 0 = 0`. -/
@[simp]
theorem f_zero : f 0 = 0 := by
  simp [f]

/-- Evenness `f (-x) = f x`. -/
@[simp]
theorem f_neg (x : ℝ) : f (-x) = f x := by
  simp [f, Real.arcsin_neg]

/-- Cauchy-product coefficients of $f(x) = \sum_{n=1}^{\infty} v_n x^{2n}$, with $v_0 = 0$ and
$v_{n+1} = \sum_{i=0}^n u_i u_{n-i}$ for $n \ge 0$. -/
def v : ℕ → ℝ
  | 0 => 0
  | n + 1 => ∑ i ∈ range (n + 1), u i * u (n - i)

/-- Zero-index value `v 0 = 0`. -/
@[simp]
theorem v_zero : v 0 = 0 := by
  dsimp [v]

/-- Convolution formula $v_{n+1} = \sum_{i=0}^n u_i u_{n-i}$ for $n \ge 0$. -/
theorem v_succ (n : ℕ) : v (n + 1) = ∑ i ∈ range (n + 1), u i * u (n - i) := by
  dsimp [v]

/-- Leading coefficient `v 1 = 1`. -/
@[simp]
theorem v_one : v 1 = 1 := by
  simp [v_succ]

/-- Every coefficient `v n` is non-negative. -/
theorem v_nonneg (n : ℕ) : 0 ≤ v n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [v_succ]
    exact sum_nonneg fun i _ ↦ mul_nonneg (u_pos i).le (u_pos (m - i)).le

/-- Every positive-index coefficient `v n` ($n \ge 1$) is strictly positive. -/
theorem v_pos {n : ℕ} (hn : 1 ≤ n) : 0 < v n := by
  cases n with
  | zero => omega
  | succ m =>
    rw [v_succ]
    exact sum_pos (fun i _ ↦ mul_pos (u_pos i) (u_pos (m - i))) nonempty_range_add_one

/-- Crude linear growth bound `v n ≤ n` for all `n : ℕ`. -/
theorem v_le_natCast (n : ℕ) : v n ≤ n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [v_succ]
    calc
      ∑ i ∈ range (m + 1), u i * u (m - i)
        ≤ ∑ _i ∈ range (m + 1), (1 : ℝ) := by
          refine sum_le_sum fun i _ ↦ ?_
          simpa only [mul_one] using
            mul_le_mul (u_le_one i) (u_le_one (m - i)) (u_pos (m - i)).le zero_le_one
      _ = ((m + 1 : ℕ) : ℝ) := by simp

/-- Rational product factor $w_i = \frac{4i^2}{(2i+2)(2i+1)}$ for $i \ge 1$. -/
def w (i : ℕ) : ℝ :=
  4 * (i : ℝ) ^ 2 / ((2 * (i : ℝ) + 2) * (2 * (i : ℝ) + 1))

/-- Defining formula for `w`. -/
theorem w_def (i : ℕ) :
    w i = 4 * (i : ℝ) ^ 2 / ((2 * (i : ℝ) + 2) * (2 * (i : ℝ) + 1)) := by
  dsimp [w]

/-- Positivity `0 < w i` for `1 ≤ i`. -/
theorem w_pos {i : ℕ} (hi : 1 ≤ i) : 0 < w i := by
  rw [w_def]
  have hi' : (0 : ℝ) < i := Nat.cast_pos.mpr hi
  positivity

end Papers.arxiv_2312_02245

end
