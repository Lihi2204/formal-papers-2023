module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Walter Van Assche, "Unique special solution for
discrete Painlevé II", arXiv:2308.07011 (v1), https://arxiv.org/abs/2308.07011 (DOI:
10.1080/10236198.2023.2294919). Original paper copyright (c) 2023 Walter Van Assche, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv-2308.07011/README.md.
-/

public import PaperLib.Data.Nat.DoubleFactorial
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2308_07011.DerivativeRecurrence

import Mathlib.Analysis.SpecialFunctions.Stirling

/-!
# Successive-Approximation Upper Bounds and Stirling Asymptotics for Discrete Painlevé II

This module formalizes Section 4 of `arXiv:2308.07011v1`, establishing explicit factorial and
double-factorial upper bounds for bounded solutions of the discrete Painlevé II equation together
with their Stirling asymptotic equivalence and faster-than-exponential decay:

* **Double-factorial upper-bound identities**: reusing `Int.doubleFactorial` (`(-1)!! = 1`) and
  `Nat.factorial_two_mul_eq_intDoubleFactorial` from `PaperLib.Data.Nat.DoubleFactorial`, we
  establish the algebraic upper-bound equality
  $\frac{2^n}{|\alpha|^n} \frac{1}{(2n - 1)!!} = \frac{4^n}{|\alpha|^n} \frac{n!}{(2n)!}$.
* **Successive-approximation bounds $b_{n, k}$**: `painleveApproxBound` defines
  $b_{n, 0} = 1$ and $b_{n, k+1} = \frac{b_{n+1, k} + b_{n-1, k}}{|\alpha| n}$, evaluates
  explicitly to $b_{n, k} = \frac{2^k}{|\alpha|^k} \frac{(n - k - 1)!!}{(n + k - 1)!!}$ for
  $\alpha \ne 0$ and $k \le n$, and dominates $|x_n|$ for every solution of
  `IsDiscretePainleveIISol` with $|x_0| \le 1$ and $x_m \in (-1, 1)$ for
  $m \ge 1$.
* **Diagonal upper bounds and shifted-recurrence corollaries**: setting $k = n$ yields the
  double-factorial and factorial upper bounds on $|x_n|$ for $x_0 = 1$, $x_0 = -1$, $|x_0| \le 1$,
  and for the shifted Verblunsky-coefficient recurrence `IsShiftedPainleveIISol`
  with $a_{-1} = -1$ and $a_n \in (-1, 1)$.
* **Stirling asymptotic equivalence and super-exponential decay**: Stirling's formula yields
  $\frac{4^n}{|\alpha|^n} \frac{n!}{(2n)!} \sim
  \frac{1}{\sqrt{2}} \left(\frac{e}{|\alpha| n}\right)^n$ as $n \to \infty$, from which
  $C^n |x_n| \to 0$ for every $C \in \mathbb{R}$ and in particular $x_n \to 0$.

## Main declarations

* `painleveUpperBound_doubleFactorial_eq_factorial`,
  `painleveUpperBound_natDoubleFactorial_eq_factorial`.
* `painleveApproxBound`, `painleveApproxBound_one`,
  `painleveApproxBound_eq_intDoubleFactorial`,
  `painleveApproxBound_self`, `painleveApproxBound_pos`,
  `abs_le_div_of_isDiscretePainleveIISol`,
  `abs_le_two_div_of_isDiscretePainleveIISol`,
  `abs_le_painleveApproxBound`,
  `abs_le_intDoubleFactorial_approx_of_isDiscretePainleveIISol`.
* `abs_le_of_isDiscretePainleveIISol_abs_le_one`,
  `abs_le_of_isDiscretePainleveIISol_one`,
  `abs_le_factorial_bound_of_isDiscretePainleveIISol_one`,
  `abs_le_doubleFactorial_bound_of_isDiscretePainleveIISol_one`,
  `abs_le_of_isDiscretePainleveIISol_neg_one`,
  `abs_le_of_isShiftedPainleveIISol`.
* `isEquivalent_painleveUpperBound`,
  `isEquivalent_painleveDoubleFactorialBound`,
  `tendsto_pow_mul_painleveUpperBound`,
  `tendsto_pow_mul_abs_of_isDiscretePainleveIISol`,
  `tendsto_pow_mul_of_isDiscretePainleveIISol`,
  `tendsto_zero_of_isDiscretePainleveIISol`,
  `tendsto_pow_mul_abs_of_isShiftedPainleveIISol`,
  `tendsto_zero_of_isShiftedPainleveIISol`.

## Source correspondence

`main.tex` (`arXiv:2308.07011v1`):
* Section 4 (`\label{sec4}`, `\label{thm2}`, `\eqref{bound}`, `main.tex:264-274, 302-304`):
  `painleveUpperBound_doubleFactorial_eq_factorial`,
  `painleveUpperBound_natDoubleFactorial_eq_factorial`,
  `abs_le_of_isDiscretePainleveIISol_one`,
  `abs_le_factorial_bound_of_isDiscretePainleveIISol_one`,
  `abs_le_doubleFactorial_bound_of_isDiscretePainleveIISol_one`,
  `abs_le_of_isDiscretePainleveIISol_neg_one`,
  `abs_le_of_isDiscretePainleveIISol_abs_le_one`,
  `abs_le_of_isShiftedPainleveIISol`.
* Proof of `\label{thm2}` (`\eqref{b0}`, `\eqref{upbound}`, `\eqref{b1}`, `\eqref{bk}`,
  `\eqref{bnk}`, `main.tex:276-318`):
  `painleveApproxBound`,
  `painleveApproxBound_zero`,
  `painleveApproxBound_succ`,
  `painleveApproxBound_one`,
  `painleveApproxBound_eq_intDoubleFactorial`,
  `painleveApproxBound_self`,
  `abs_le_div_of_isDiscretePainleveIISol`,
  `abs_le_two_div_of_isDiscretePainleveIISol`,
  `abs_le_painleveApproxBound`,
  `abs_le_intDoubleFactorial_approx_of_isDiscretePainleveIISol`.
* Stirling asymptotic formula and super-exponential decay (`main.tex:320-322`):
  `isEquivalent_painleveUpperBound`,
  `isEquivalent_painleveDoubleFactorialBound`,
  `tendsto_pow_mul_painleveUpperBound`,
  `tendsto_pow_mul_abs_of_isDiscretePainleveIISol`,
  `tendsto_pow_mul_of_isDiscretePainleveIISol`,
  `tendsto_zero_of_isDiscretePainleveIISol`,
  `tendsto_pow_mul_abs_of_isShiftedPainleveIISol`,
  `tendsto_zero_of_isShiftedPainleveIISol`.
-/

public section
noncomputable section

namespace Papers.arxiv_2308_07011

/-! ### 1. Double-factorial and factorial upper-bound identities -/

section UpperBoundIdentities

/-- Algebraic equality $\frac{2^n}{|\alpha|^n} \frac{1}{(2n - 1)!!} =
\frac{4^n}{|\alpha|^n} \frac{n!}{(2n)!}$ using `Int.doubleFactorial` for all $\alpha \in \mathbb{R}$
and $n \in \mathbb{N}$. -/
theorem painleveUpperBound_doubleFactorial_eq_factorial (α : ℝ) (n : ℕ) :
    (2 : ℝ) ^ n / |α| ^ n * (1 / (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ)) =
      (4 : ℝ) ^ n / |α| ^ n * ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) := by
  have hfac : ((2 * n).factorial : ℝ) =
      (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) * (2 : ℝ) ^ n * (n.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_two_mul_eq_intDoubleFactorial n
  have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [← mul_pow]; norm_num
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hd : (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Int.doubleFactorial_ne_zero _)
  rw [hfac, h4]
  have hratio :
      (n.factorial : ℝ) /
          ((Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) * (2 : ℝ) ^ n * (n.factorial : ℝ)) =
        1 / ((2 : ℝ) ^ n * (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ)) := by
    field_simp [h2, hn, hd]
  rw [hratio, div_eq_mul_inv ((2 : ℝ) ^ n), div_eq_mul_inv ((2 : ℝ) ^ n * (2 : ℝ) ^ n)]
  field_simp [h2, hd]

/-- Algebraic equality $\frac{2^n}{|\alpha|^n} \frac{1}{(2n - 1)!!} =
\frac{4^n}{|\alpha|^n} \frac{n!}{(2n)!}$ using `Nat.doubleFactorial` for all
$\alpha \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem painleveUpperBound_natDoubleFactorial_eq_factorial (α : ℝ) (n : ℕ) :
    (2 : ℝ) ^ n / |α| ^ n * (1 / ((2 * n - 1).doubleFactorial : ℝ)) =
      (4 : ℝ) ^ n / |α| ^ n * ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) := by
  rw [← Nat.intDoubleFactorial_two_mul_sub_one, painleveUpperBound_doubleFactorial_eq_factorial]

end UpperBoundIdentities

/-! ### 2. Successive-approximation sequence $b_{n, k}$ and closed-form evaluation -/

section ApproxBounds

/-- Successive-approximation upper bounds $b_{n, k}$ for the discrete Painlevé II equation with
parameter `α`, defined recursively on `k` by $b_{n, 0} = 1$ and
$b_{n, k+1} = \frac{b_{n+1, k} + b_{n-1, k}}{|\alpha| n}$. -/
def painleveApproxBound (α : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | n, k + 1 =>
      (painleveApproxBound α (n + 1) k + painleveApproxBound α (n - 1) k) / (|α| * (n : ℝ))
theorem painleveApproxBound_def (α : ℝ) (n k : ℕ) :
    painleveApproxBound α n k =
      match k with
      | 0 => 1
      | m + 1 =>
        (painleveApproxBound α (n + 1) m + painleveApproxBound α (n - 1) m) /
          (|α| * (n : ℝ)) := by
  cases k <;> rfl
@[simp, grind =] theorem painleveApproxBound_zero (α : ℝ) (n : ℕ) :
    painleveApproxBound α n 0 = 1 := by rfl
@[simp, grind =] theorem painleveApproxBound_succ (α : ℝ) (n k : ℕ) :
    painleveApproxBound α n (k + 1) =
      (painleveApproxBound α (n + 1) k + painleveApproxBound α (n - 1) k) / (|α| * (n : ℝ)) := by
  rfl

/-- Evaluation of the first successive-approximation bound $b_{n, 1} = \frac{2}{|\alpha| n}$
for $\alpha \ne 0$ and $n \ge 1$. -/
theorem painleveApproxBound_one {α : ℝ} (hα : α ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    painleveApproxBound α n 1 = 2 / (|α| * (n : ℝ)) := by
  have hden : |α| * (n : ℝ) ≠ 0 :=
    mul_ne_zero (abs_ne_zero.mpr hα) (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn))
  rw [painleveApproxBound_succ, painleveApproxBound_zero, painleveApproxBound_zero,
    eq_div_iff hden, div_mul_cancel₀ _ hden]
  norm_num

/-- Closed-form double-factorial formula
$b_{n, k} = \frac{2^k}{|\alpha|^k} \frac{(n - k - 1)!!}{(n + k - 1)!!}$ for all $\alpha \ne 0$
and $k \le n$. -/
theorem painleveApproxBound_eq_intDoubleFactorial {α : ℝ} (hα : α ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    painleveApproxBound α n k =
      (2 : ℝ) ^ k / |α| ^ k *
        ((Int.doubleFactorial ((n : ℤ) - (k : ℤ) - 1) : ℝ) /
          (Int.doubleFactorial ((n : ℤ) + (k : ℤ) - 1) : ℝ)) := by
  induction k generalizing n with
  | zero =>
    have hd : (Int.doubleFactorial ((n : ℤ) - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Int.doubleFactorial_ne_zero _)
    simp [hd]
  | succ k ih =>
    have hn1 : 1 ≤ n := by omega
    have hk_add : k ≤ n + 1 := by omega
    have hk_sub : k ≤ n - 1 := by omega
    rw [painleveApproxBound_succ, ih hk_add, ih hk_sub]
    set m₁ : ℤ := (n : ℤ) - (k : ℤ) - 2
    set m₂ : ℤ := (n : ℤ) + (k : ℤ) - 2
    have hm₁ : -1 ≤ m₁ := by omega
    have hm₂ : -1 ≤ m₂ := by omega
    have hidx_add_num : ((n + 1 : ℕ) : ℤ) - (k : ℤ) - 1 = m₁ + 2 := by omega
    have hidx_add_den : ((n + 1 : ℕ) : ℤ) + (k : ℤ) - 1 = m₂ + 2 := by omega
    have hidx_sub_num : ((n - 1 : ℕ) : ℤ) - (k : ℤ) - 1 = m₁ := by omega
    have hidx_sub_den : ((n - 1 : ℕ) : ℤ) + (k : ℤ) - 1 = m₂ := by omega
    have hidx_cur_num : (n : ℤ) - ((k + 1 : ℕ) : ℤ) - 1 = m₁ := by omega
    have hidx_cur_den : (n : ℤ) + ((k + 1 : ℕ) : ℤ) - 1 = m₂ + 2 := by omega
    rw [hidx_add_num, hidx_add_den, hidx_sub_num, hidx_sub_den, hidx_cur_num, hidx_cur_den,
      Int.cast_doubleFactorial_add_two (R := ℝ) hm₁,
      Int.cast_doubleFactorial_add_two (R := ℝ) hm₂]
    have hm₁_cast : (m₁ : ℝ) + 2 = (n : ℝ) - (k : ℝ) := by
      simp only [m₁]; push_cast; ring
    have hm₂_cast : (m₂ : ℝ) + 2 = (n : ℝ) + (k : ℝ) := by
      simp only [m₂]; push_cast; ring
    rw [hm₁_cast, hm₂_cast]
    have hα_ne : |α| ≠ 0 := abs_ne_zero.mpr hα
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hnk_ne : (n : ℝ) + (k : ℝ) ≠ 0 := by positivity
    have hB_ne : (Int.doubleFactorial m₂ : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Int.doubleFactorial_ne_zero m₂)
    rw [pow_succ, pow_succ]
    field_simp [hα_ne, hn_ne, hnk_ne, hB_ne]
    ring

/-- Diagonal specialization $b_{n, n} = \frac{2^n}{|\alpha|^n} \frac{1}{(2n - 1)!!}$ for all
$\alpha \ne 0$ and $n \in \mathbb{N}$. -/
theorem painleveApproxBound_self {α : ℝ} (hα : α ≠ 0) (n : ℕ) :
    painleveApproxBound α n n =
      (2 : ℝ) ^ n / |α| ^ n * (1 / (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ)) := by
  rw [painleveApproxBound_eq_intDoubleFactorial hα (le_refl n)]
  have hnum : (n : ℤ) - (n : ℤ) - 1 = -1 := by omega
  have hden : (n : ℤ) + (n : ℤ) - 1 = 2 * (n : ℤ) - 1 := by omega
  rw [hnum, hden, Int.doubleFactorial_neg_one, Nat.cast_one]

/-- Strict positivity $0 < b_{n, k}$ for $\alpha \ne 0$ and $k \le n$. -/
theorem painleveApproxBound_pos {α : ℝ} (hα : α ≠ 0) {n k : ℕ} (hk : k ≤ n) :
    0 < painleveApproxBound α n k := by
  rw [painleveApproxBound_eq_intDoubleFactorial hα hk]
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hnum_pos : (0 : ℝ) < (Int.doubleFactorial ((n : ℤ) - (k : ℤ) - 1) : ℝ) :=
    Nat.cast_pos.mpr (Int.doubleFactorial_pos _)
  have hden_pos : (0 : ℝ) < (Int.doubleFactorial ((n : ℤ) + (k : ℤ) - 1) : ℝ) :=
    Nat.cast_pos.mpr (Int.doubleFactorial_pos _)
  positivity

/-- Single-step absolute-value recurrence inequality
$|x_n| \le \frac{|x_{n+1}| + |x_{n-1}|}{|\alpha| n}$ for $n \ge 1$ when $\alpha \ne 0$, `x` solves
`IsDiscretePainleveIISol α x`, and $x_m \in (-1, 1)$ for all $m \ge 1$. -/
theorem abs_le_div_of_isDiscretePainleveIISol {α : ℝ} (hα : α ≠ 0) {x : ℕ → ℝ}
    (hrec : IsDiscretePainleveIISol α x)
    (hb : ∀ m : ℕ, 1 ≤ m → -1 < x m ∧ x m < 1) {n : ℕ} (hn : 1 ≤ n) :
    |x n| ≤ (|x (n + 1)| + |x (n - 1)|) / (|α| * (n : ℝ)) := by
  have heq := (isDiscretePainleveIISol_iff α x).mp hrec n hn
  obtain ⟨hlo, hhi⟩ := hb n hn
  have h1_pos : 0 < 1 - x n ^ 2 := by nlinarith
  have h1_le : 1 - x n ^ 2 ≤ 1 := by nlinarith
  have hclear : (1 - x n ^ 2) * (x (n + 1) + x (n - 1)) = α * (n : ℝ) * x n := by
    rw [heq, mul_div_cancel₀ _ h1_pos.ne']
  have hden_pos : 0 < |α| * (n : ℝ) :=
    mul_pos (abs_pos.mpr hα) (Nat.cast_pos.mpr hn)
  rw [le_div_iff₀ hden_pos]
  calc
    |x n| * (|α| * (n : ℝ)) = |α| * |(n : ℝ)| * |x n| := by
      have hn_abs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (Nat.cast_nonneg n)
      rw [hn_abs]; ring
    _ = |α * (n : ℝ) * x n| := by rw [← abs_mul, ← abs_mul]
    _ = |(1 - x n ^ 2) * (x (n + 1) + x (n - 1))| := by rw [hclear]
    _ = (1 - x n ^ 2) * |x (n + 1) + x (n - 1)| := by
      rw [abs_mul, abs_of_pos h1_pos]
    _ ≤ 1 * |x (n + 1) + x (n - 1)| := by
      exact mul_le_mul_of_nonneg_right h1_le (abs_nonneg _)
    _ ≤ |x (n + 1)| + |x (n - 1)| := by
      rw [one_mul]; exact abs_add_le _ _

/-- Successive-approximation upper bound $|x_n| \le b_{n, k}$ for all $k \le n$ whenever
$\alpha \ne 0$, `x` solves `IsDiscretePainleveIISol α x`, $|x_0| \le 1$, and $x_m \in (-1, 1)$
for all $m \ge 1$. -/
theorem abs_le_painleveApproxBound {α : ℝ} (hα : α ≠ 0) {x : ℕ → ℝ}
    (hrec : IsDiscretePainleveIISol α x) (hx0 : |x 0| ≤ 1)
    (hb : ∀ m : ℕ, 1 ≤ m → -1 < x m ∧ x m < 1) {n k : ℕ} (hk : k ≤ n) :
    |x n| ≤ painleveApproxBound α n k := by
  have hx_le_one : ∀ m : ℕ, |x m| ≤ 1 := by
    intro m
    rcases m with _ | m
    · exact hx0
    · obtain ⟨hlo, hhi⟩ := hb (m + 1) (by omega)
      exact abs_le.mpr ⟨hlo.le, hhi.le⟩
  induction k generalizing n with
  | zero =>
    simpa [painleveApproxBound_zero] using hx_le_one n
  | succ k ih =>
    have hn1 : 1 ≤ n := by omega
    have hk_add : k ≤ n + 1 := by omega
    have hk_sub : k ≤ n - 1 := by omega
    rw [painleveApproxBound_succ]
    refine (abs_le_div_of_isDiscretePainleveIISol hα hrec hb hn1).trans ?_
    exact div_le_div_of_nonneg_right (add_le_add (ih hk_add) (ih hk_sub)) (by positivity)

/-- First-step upper bound $|x_n| \le \frac{2}{|\alpha| n}$ for $n \ge 1$ whenever $\alpha \ne 0$,
`x` solves `IsDiscretePainleveIISol α x`, $|x_0| \le 1$, and $x_m \in (-1, 1)$ for all $m \ge 1$. -/
theorem abs_le_two_div_of_isDiscretePainleveIISol {α : ℝ} (hα : α ≠ 0) {x : ℕ → ℝ}
    (hrec : IsDiscretePainleveIISol α x) (hx0 : |x 0| ≤ 1)
    (hb : ∀ m : ℕ, 1 ≤ m → -1 < x m ∧ x m < 1) {n : ℕ} (hn : 1 ≤ n) :
    |x n| ≤ 2 / (|α| * (n : ℝ)) := by
  rw [← painleveApproxBound_one hα hn]
  exact abs_le_painleveApproxBound hα hrec hx0 hb hn

/-- Closed-form $k$-th approximation upper bound
$|x_n| \le \frac{2^k}{|\alpha|^k} \frac{(n - k - 1)!!}{(n + k - 1)!!}$ for all $k \le n$ whenever
$\alpha \ne 0$, `x` solves `IsDiscretePainleveIISol α x`, $|x_0| \le 1$, and $x_m \in (-1, 1)$
for all $m \ge 1$. -/
theorem abs_le_intDoubleFactorial_approx_of_isDiscretePainleveIISol {α : ℝ} (hα : α ≠ 0)
    {x : ℕ → ℝ} (hrec : IsDiscretePainleveIISol α x) (hx0 : |x 0| ≤ 1)
    (hb : ∀ m : ℕ, 1 ≤ m → -1 < x m ∧ x m < 1) {n k : ℕ} (hk : k ≤ n) :
    |x n| ≤
      (2 : ℝ) ^ k / |α| ^ k *
        ((Int.doubleFactorial ((n : ℤ) - (k : ℤ) - 1) : ℝ) /
          (Int.doubleFactorial ((n : ℤ) + (k : ℤ) - 1) : ℝ)) := by
  rw [← painleveApproxBound_eq_intDoubleFactorial hα hk]
  exact abs_le_painleveApproxBound hα hrec hx0 hb hk

end ApproxBounds

/-! ### 3. Diagonal upper bounds on discrete Painlevé II solutions -/

section MainBounds

/-- For $\alpha \ne 0$, every solution `x` of `IsDiscretePainleveIISol α x` satisfying $|x_0| \le 1$
and $-1 < x_n < 1$ for $n \ge 1$ obeys both
$|x_n| \le \frac{2^n}{|\alpha|^n} \frac{1}{(2n - 1)!!}$ and
$|x_n| \le \frac{4^n}{|\alpha|^n} \frac{n!}{(2n)!}$ for every $n \in \mathbb{N}$. -/
theorem abs_le_of_isDiscretePainleveIISol_abs_le_one {α : ℝ} (hα : α ≠ 0) {x : ℕ → ℝ}
    (hrec : IsDiscretePainleveIISol α x) (hx0 : |x 0| ≤ 1)
    (hb : ∀ n : ℕ, 1 ≤ n → -1 < x n ∧ x n < 1) (n : ℕ) :
    |x n| ≤ (2 : ℝ) ^ n / |α| ^ n * (1 / (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ)) ∧
      |x n| ≤ (4 : ℝ) ^ n / |α| ^ n * ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) := by
  have h1 : |x n| ≤ (2 : ℝ) ^ n / |α| ^ n * (1 / (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ)) := by
    rw [← painleveApproxBound_self hα n]
    exact abs_le_painleveApproxBound hα hrec hx0 hb (le_refl n)
  refine ⟨h1, ?_⟩
  rwa [← painleveUpperBound_doubleFactorial_eq_factorial]

/-- For $\alpha \ne 0$, every solution `x` of `IsDiscretePainleveIISol α x` with $x_0 = 1$ and
$-1 < x_n < 1$ for $n \ge 1$ satisfies
$|x_n| \le \frac{2^n}{|\alpha|^n} \frac{1}{(2n - 1)!!} = \frac{4^n}{|\alpha|^n} \frac{n!}{(2n)!}$
for all $n \in \mathbb{N}$. -/
theorem abs_le_of_isDiscretePainleveIISol_one {α : ℝ} (hα : α ≠ 0) {x : ℕ → ℝ}
    (hrec : IsDiscretePainleveIISol α x) (hx0 : x 0 = 1)
    (hb : ∀ n : ℕ, 1 ≤ n → -1 < x n ∧ x n < 1) (n : ℕ) :
    |x n| ≤ (2 : ℝ) ^ n / |α| ^ n * (1 / (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ)) ∧
      |x n| ≤ (4 : ℝ) ^ n / |α| ^ n * ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) :=
  abs_le_of_isDiscretePainleveIISol_abs_le_one hα hrec (by simp [hx0]) hb n

/-- Factorial upper bound $|x_n| \le \frac{4^n}{|\alpha|^n} \frac{n!}{(2n)!}$ for any solution of
`IsDiscretePainleveIISol α x` with $\alpha \ne 0$, $x_0 = 1$, and $x_n \in (-1, 1)$ for
$n \ge 1$. -/
theorem abs_le_factorial_bound_of_isDiscretePainleveIISol_one {α : ℝ} (hα : α ≠ 0) {x : ℕ → ℝ}
    (hrec : IsDiscretePainleveIISol α x) (hx0 : x 0 = 1)
    (hb : ∀ n : ℕ, 1 ≤ n → -1 < x n ∧ x n < 1) (n : ℕ) :
    |x n| ≤ (4 : ℝ) ^ n / |α| ^ n * ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) :=
  (abs_le_of_isDiscretePainleveIISol_one hα hrec hx0 hb n).2

/-- `Nat.doubleFactorial` upper bound $|x_n| \le \frac{2^n}{|\alpha|^n} \frac{1}{(2n - 1)!!}$ for
any solution of `IsDiscretePainleveIISol α x` with $\alpha \ne 0$, $x_0 = 1$, and $x_n \in (-1, 1)$
for $n \ge 1$. -/
theorem abs_le_doubleFactorial_bound_of_isDiscretePainleveIISol_one {α : ℝ} (hα : α ≠ 0)
    {x : ℕ → ℝ} (hrec : IsDiscretePainleveIISol α x) (hx0 : x 0 = 1)
    (hb : ∀ n : ℕ, 1 ≤ n → -1 < x n ∧ x n < 1) (n : ℕ) :
    |x n| ≤ (2 : ℝ) ^ n / |α| ^ n * (1 / ((2 * n - 1).doubleFactorial : ℝ)) := by
  rw [← Nat.intDoubleFactorial_two_mul_sub_one]
  exact (abs_le_of_isDiscretePainleveIISol_one hα hrec hx0 hb n).1

/-- Sign-reversed corollary: for $\alpha \ne 0$, every solution `x` of
`IsDiscretePainleveIISol α x` with $x_0 = -1$ and $-1 < x_n < 1$ for $n \ge 1$ satisfies the same
double-factorial and factorial upper bounds for all $n \in \mathbb{N}$. -/
theorem abs_le_of_isDiscretePainleveIISol_neg_one {α : ℝ} (hα : α ≠ 0) {x : ℕ → ℝ}
    (hrec : IsDiscretePainleveIISol α x) (hx0 : x 0 = -1)
    (hb : ∀ n : ℕ, 1 ≤ n → -1 < x n ∧ x n < 1) (n : ℕ) :
    |x n| ≤ (2 : ℝ) ^ n / |α| ^ n * (1 / (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ)) ∧
      |x n| ≤ (4 : ℝ) ^ n / |α| ^ n * ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) := by
  have hb_neg : ∀ m : ℕ, 1 ≤ m → -1 < -x m ∧ -x m < 1 := by
    intro m hm
    obtain ⟨hlo, hhi⟩ := hb m hm
    exact ⟨by linarith, by linarith⟩
  simpa only [abs_neg] using
    abs_le_of_isDiscretePainleveIISol_one hα hrec.neg (by linarith) hb_neg n

/-- Shifted-recurrence upper bound: for $t \ne 0$, every solution `a` of
`IsShiftedPainleveIISol t a` with $a_{-1} = -1$ and $a_n \in (-1, 1)$ for all $n \in \mathbb{N}$
satisfies $|a_n| \le \frac{|t|^{n+1}}{(2n + 1)!!} =
\frac{2^{n+1} |t|^{n+1} (n + 1)!}{(2n + 2)!}$ for all $n \in \mathbb{N}$. -/
theorem abs_le_of_isShiftedPainleveIISol {t : ℝ} (ht : t ≠ 0) {a : ℤ → ℝ}
    (hrec : IsShiftedPainleveIISol t a) (ha_init : a (-1) = -1)
    (ha : ∀ n : ℕ, -1 < a n ∧ a n < 1) (n : ℕ) :
    |a n| ≤ |t| ^ (n + 1) / ((2 * n + 1).doubleFactorial : ℝ) ∧
      |a n| ≤ (2 : ℝ) ^ (n + 1) * |t| ^ (n + 1) *
        (((n + 1).factorial : ℝ) / ((2 * n + 2).factorial : ℝ)) := by
  have hα : -2 / t ≠ 0 := div_ne_zero (by norm_num) ht
  have hx_rec : IsDiscretePainleveIISol (-2 / t) (unshiftToNat a) :=
    (isDiscretePainleveIISol_unshiftToNat_iff ht a).mpr hrec
  have hx0 : unshiftToNat a 0 = -1 := by rw [unshiftToNat_zero, ha_init]
  have hb : ∀ m : ℕ, 1 ≤ m → -1 < unshiftToNat a m ∧ unshiftToNat a m < 1 := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    simpa [unshiftToNat_succ] using ha k
  obtain ⟨h1, h2⟩ := abs_le_of_isDiscretePainleveIISol_neg_one hα hx_rec hx0 hb (n + 1)
  rw [unshiftToNat_succ] at h1 h2
  have ht_abs : |t| ≠ 0 := abs_ne_zero.mpr ht
  have hpow2 : (2 : ℝ) ^ (n + 1) / |-2 / t| ^ (n + 1) = |t| ^ (n + 1) := by
    rw [abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), div_pow]
    field_simp [ht_abs]
  have hpow4 : (4 : ℝ) ^ (n + 1) / |-2 / t| ^ (n + 1) = (2 : ℝ) ^ (n + 1) * |t| ^ (n + 1) := by
    have h4 : (4 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ (n + 1) := by
      rw [← mul_pow]; norm_num
    rw [h4, mul_div_assoc, hpow2]
  have hint : Int.doubleFactorial (2 * ((n + 1 : ℕ) : ℤ) - 1) = (2 * n + 1).doubleFactorial := by
    rw [Nat.intDoubleFactorial_two_mul_sub_one]
    rfl
  refine ⟨?_, ?_⟩
  · rw [hpow2, hint, mul_one_div] at h1
    exact h1
  · rw [hpow4, show 2 * (n + 1) = 2 * n + 2 by omega] at h2
    exact h2

end MainBounds

/-! ### 4. Stirling asymptotic equivalence and faster-than-exponential decay -/

section StirlingAsymptotics

private lemma cast_factorial_eq_stirlingSeq_mul {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) =
      Stirling.stirlingSeq m * (Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hden : Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
  rw [Stirling.stirlingSeq, div_mul_cancel₀ _ hden]

private lemma painleveUpperBound_div_stirlingRhs {α : ℝ} (hα : α ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ((4 : ℝ) ^ n / |α| ^ n * ((n.factorial : ℝ) / ((2 * n).factorial : ℝ))) /
        ((1 / Real.sqrt 2) * (Real.exp 1 / (|α| * (n : ℝ))) ^ n) =
      Stirling.stirlingSeq n / Stirling.stirlingSeq (2 * n) := by
  have hn2 : 1 ≤ 2 * n := by omega
  rw [cast_factorial_eq_stirlingSeq_mul hn, cast_factorial_eq_stirlingSeq_mul hn2]
  have hcast2 : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
  rw [hcast2]
  have hsqrt : Real.sqrt (2 * (2 * (n : ℝ))) = Real.sqrt 2 * Real.sqrt (2 * (n : ℝ)) :=
    Real.sqrt_mul (by positivity) (2 * (n : ℝ))
  have hpow2n :
      (2 * (n : ℝ) / Real.exp 1) ^ (2 * n) =
        (4 : ℝ) ^ n * ((n : ℝ) / Real.exp 1) ^ n * ((n : ℝ) / Real.exp 1) ^ n := by
    have hadd : 2 * n = n + n := by omega
    have hmul : 2 * (n : ℝ) / Real.exp 1 = 2 * ((n : ℝ) / Real.exp 1) := mul_div_assoc _ _ _
    have h4 : (2 : ℝ) ^ n * (2 : ℝ) ^ n = (4 : ℝ) ^ n := by rw [← mul_pow]; norm_num
    rw [hadd, pow_add, hmul, mul_pow, ← h4]
    ring
  rw [hsqrt, hpow2n, div_pow, div_pow, mul_pow]
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hst2_pos : 0 < Stirling.stirlingSeq (2 * n) := by
    have hk : 2 * n = (2 * n - 1) + 1 := by omega
    rw [hk]
    exact Stirling.stirlingSeq'_pos (2 * n - 1)
  have hα_ne : |α| ^ n ≠ 0 := by positivity
  have hn_ne : (n : ℝ) ^ n ≠ 0 := by positivity
  have hexp_ne : Real.exp 1 ^ n ≠ 0 := by positivity
  have h4_ne : (4 : ℝ) ^ n ≠ 0 := by positivity
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hsqrt2n_ne : Real.sqrt (2 * (n : ℝ)) ≠ 0 := by positivity
  have hst2_ne : Stirling.stirlingSeq (2 * n) ≠ 0 := hst2_pos.ne'
  field_simp [hα_ne, hn_ne, hexp_ne, h4_ne, hsqrt2_ne, hsqrt2n_ne, hst2_ne]

/-- Stirling asymptotic equivalence for the discrete Painlevé II factorial upper bound: for every
$\alpha \ne 0$, $\frac{4^n}{|\alpha|^n} \frac{n!}{(2n)!} \sim
\frac{1}{\sqrt{2}} \left(\frac{e}{|\alpha| n}\right)^n$ as $n \to \infty$. -/
theorem isEquivalent_painleveUpperBound {α : ℝ} (hα : α ≠ 0) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (4 : ℝ) ^ n / |α| ^ n * ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)))
      (fun n : ℕ ↦ (1 / Real.sqrt 2) * (Real.exp 1 / (|α| * (n : ℝ))) ^ n) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := by positivity
  have hst_one : Filter.Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq n) Filter.atTop
      (nhds (Real.sqrt Real.pi)) := Stirling.tendsto_stirlingSeq_sqrt_pi
  have hst_two : Filter.Tendsto (fun n : ℕ ↦ Stirling.stirlingSeq (2 * n)) Filter.atTop
      (nhds (Real.sqrt Real.pi)) :=
    Stirling.tendsto_stirlingSeq_sqrt_pi.comp (Filter.tendsto_id.const_mul_atTop' zero_lt_two)
  have hdiv : Filter.Tendsto
      (fun n : ℕ ↦ Stirling.stirlingSeq n / Stirling.stirlingSeq (2 * n))
      Filter.atTop (nhds 1) := by
    rw [← div_self hpi_ne]
    exact hst_one.div hst_two hpi_ne
  refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  exact (painleveUpperBound_div_stirlingRhs hα hn).symm

/-- Stirling asymptotic equivalence for the double-factorial form of the discrete Painlevé II upper
bound: for every $\alpha \ne 0$,
$\frac{2^n}{|\alpha|^n} \frac{1}{(2n - 1)!!} \sim
\frac{1}{\sqrt{2}} \left(\frac{e}{|\alpha| n}\right)^n$ as $n \to \infty$. -/
theorem isEquivalent_painleveDoubleFactorialBound {α : ℝ} (hα : α ≠ 0) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (2 : ℝ) ^ n / |α| ^ n * (1 / (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ)))
      (fun n : ℕ ↦ (1 / Real.sqrt 2) * (Real.exp 1 / (|α| * (n : ℝ))) ^ n) := by
  refine (isEquivalent_painleveUpperBound hα).congr_left ?_
  exact Filter.Eventually.of_forall fun n ↦
    (painleveUpperBound_doubleFactorial_eq_factorial α n).symm

private lemma tendsto_nonneg_pow_mul_stirlingRhs {α : ℝ} (hα : α ≠ 0) {R : ℝ} (hR : 0 ≤ R) :
    Filter.Tendsto
      (fun n : ℕ ↦ R ^ n * ((1 / Real.sqrt 2) * (Real.exp 1 / (|α| * (n : ℝ))) ^ n))
      Filter.atTop (nhds 0) := by
  have hα_pos : 0 < |α| := abs_pos.mpr hα
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (R * Real.exp 1) / |α|)
  have hhalf : Filter.Tendsto (fun n : ℕ ↦ (1 / Real.sqrt 2) * (1 / 2 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
    simpa only [mul_zero] using hpow.const_mul (1 / Real.sqrt 2)
  refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩)
    (Filter.eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩) hhalf
  · positivity
  · have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hrew : R ^ n * ((1 / Real.sqrt 2) * (Real.exp 1 / (|α| * (n : ℝ))) ^ n) =
        (1 / Real.sqrt 2) * ((R * Real.exp 1) / (|α| * (n : ℝ))) ^ n := by
      rw [← mul_left_comm (1 / Real.sqrt 2), ← mul_pow, mul_div_assoc]
    rw [hrew]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ n) (by positivity)
    rw [div_le_iff₀ (mul_pos hα_pos hn_pos)]
    have hle_n : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnN
    have hlt : 2 * (R * Real.exp 1) < (N : ℝ) * |α| := (div_lt_iff₀ hα_pos).mp hN
    have hle_mul : |α| * (N : ℝ) ≤ |α| * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hle_n hα_pos.le
    linarith

/-- Super-exponential decay of the factorial upper bound: for every $\alpha \ne 0$ and
$C \in \mathbb{R}$, $C^n \cdot \frac{4^n}{|\alpha|^n} \frac{n!}{(2n)!} \to 0$ as $n \to \infty$. -/
theorem tendsto_pow_mul_painleveUpperBound {α : ℝ} (hα : α ≠ 0) (C : ℝ) :
    Filter.Tendsto
      (fun n : ℕ ↦ C ^ n * ((4 : ℝ) ^ n / |α| ^ n * ((n.factorial : ℝ) / ((2 * n).factorial : ℝ))))
      Filter.atTop (nhds 0) := by
  have heq : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ |C| ^ n *
        ((4 : ℝ) ^ n / |α| ^ n * ((n.factorial : ℝ) / ((2 * n).factorial : ℝ))))
      (fun n : ℕ ↦ |C| ^ n * ((1 / Real.sqrt 2) * (Real.exp 1 / (|α| * (n : ℝ))) ^ n)) :=
    Asymptotics.IsEquivalent.refl.mul (isEquivalent_painleveUpperBound hα)
  have habs_tendsto : Filter.Tendsto
      (fun n : ℕ ↦ |C| ^ n *
        ((4 : ℝ) ^ n / |α| ^ n * ((n.factorial : ℝ) / ((2 * n).factorial : ℝ))))
      Filter.atTop (nhds 0) :=
    heq.symm.tendsto_nhds (tendsto_nonneg_pow_mul_stirlingRhs hα (abs_nonneg C))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) habs_tendsto
  have hu_nonneg : 0 ≤ (4 : ℝ) ^ n / |α| ^ n * ((n.factorial : ℝ) / ((2 * n).factorial : ℝ)) := by
    positivity
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hu_nonneg]

/-- Faster-than-exponential decay of bounded discrete Painlevé II solutions: for $\alpha \ne 0$,
every solution `x` of `IsDiscretePainleveIISol α x` with $x_0 = 1$ and $x_n \in (-1, 1)$ for
$n \ge 1$ satisfies $C^n |x_n| \to 0$ as $n \to \infty$ for every $C \in \mathbb{R}$. -/
theorem tendsto_pow_mul_abs_of_isDiscretePainleveIISol {α : ℝ} (hα : α ≠ 0) {x : ℕ → ℝ}
    (hrec : IsDiscretePainleveIISol α x) (hx0 : x 0 = 1)
    (hb : ∀ n : ℕ, 1 ≤ n → -1 < x n ∧ x n < 1) (C : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ C ^ n * |x n|) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_pow_mul_painleveUpperBound hα |C|)
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs]
  exact mul_le_mul_of_nonneg_left
    (abs_le_factorial_bound_of_isDiscretePainleveIISol_one hα hrec hx0 hb n) (by positivity)

/-- Signed faster-than-exponential decay: for $\alpha \ne 0$, every solution `x` of
`IsDiscretePainleveIISol α x` with $x_0 = 1$ and $x_n \in (-1, 1)$ for $n \ge 1$ satisfies
$C^n x_n \to 0$ as $n \to \infty$ for every $C \in \mathbb{R}$. -/
theorem tendsto_pow_mul_of_isDiscretePainleveIISol {α : ℝ} (hα : α ≠ 0) {x : ℕ → ℝ}
    (hrec : IsDiscretePainleveIISol α x) (hx0 : x 0 = 1)
    (hb : ∀ n : ℕ, 1 ≤ n → -1 < x n ∧ x n < 1) (C : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ C ^ n * x n) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (tendsto_pow_mul_abs_of_isDiscretePainleveIISol hα hrec hx0 hb |C|)
  rw [Real.norm_eq_abs, abs_mul, abs_pow]

/-- Convergence to zero: for $\alpha \ne 0$, every solution `x` of `IsDiscretePainleveIISol α x`
with $x_0 = 1$ and $x_n \in (-1, 1)$ for $n \ge 1$ satisfies $x_n \to 0$ as $n \to \infty$. -/
theorem tendsto_zero_of_isDiscretePainleveIISol {α : ℝ} (hα : α ≠ 0) {x : ℕ → ℝ}
    (hrec : IsDiscretePainleveIISol α x) (hx0 : x 0 = 1)
    (hb : ∀ n : ℕ, 1 ≤ n → -1 < x n ∧ x n < 1) :
    Filter.Tendsto x Filter.atTop (nhds 0) := by
  simpa only [one_pow, one_mul] using
    tendsto_pow_mul_of_isDiscretePainleveIISol hα hrec hx0 hb 1

/-- Faster-than-exponential decay for solutions of the shifted discrete Painlevé II equation:
for $t \ne 0$, every solution `a` of `IsShiftedPainleveIISol t a` with $a_{-1} = -1$ and
$a_n \in (-1, 1)$ for all $n \in \mathbb{N}$ satisfies $C^n |a_n| \to 0$ as $n \to \infty$ for
every $C \in \mathbb{R}$. -/
theorem tendsto_pow_mul_abs_of_isShiftedPainleveIISol {t : ℝ} (ht : t ≠ 0) {a : ℤ → ℝ}
    (hrec : IsShiftedPainleveIISol t a) (ha_init : a (-1) = -1)
    (ha : ∀ n : ℕ, -1 < a n ∧ a n < 1) (C : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ C ^ n * |a n|) Filter.atTop (nhds 0) := by
  have hα : -2 / t ≠ 0 := div_ne_zero (by norm_num) ht
  have hx_rec : IsDiscretePainleveIISol (-2 / t) (fun n ↦ -a ((n : ℤ) - 1)) :=
    (isDiscretePainleveIISol_neg_unshiftToNat_iff ht a).mpr hrec
  have hx0 : -(a (((0 : ℕ) : ℤ) - 1)) = 1 := by simp [ha_init]
  have hb : ∀ m : ℕ, 1 ≤ m → -1 < -a ((m : ℤ) - 1) ∧ -a ((m : ℤ) - 1) < 1 := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    obtain ⟨hlo, hhi⟩ := ha k
    have hsub : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hsub]
    exact ⟨by linarith, by linarith⟩
  have hdom : Filter.Tendsto
      (fun n : ℕ ↦ (|C| + 1) ^ (n + 1) * |-a ((((n + 1 : ℕ) : ℤ) - 1))|)
      Filter.atTop (nhds 0) :=
    (tendsto_pow_mul_abs_of_isDiscretePainleveIISol hα hx_rec hx0 hb (|C| + 1)).comp
      (Filter.tendsto_add_atTop_nat 1)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
  have hsub : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by omega
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_abs, hsub, abs_neg]
  have hpow : |C| ^ n ≤ (|C| + 1) ^ (n + 1) :=
    (pow_le_pow_left₀ (abs_nonneg C) (by linarith) n).trans
      (pow_le_pow_right₀ (by linarith [abs_nonneg C]) (Nat.le_succ n))
  exact mul_le_mul_of_nonneg_right hpow (abs_nonneg _)

/-- Convergence to zero for solutions of `IsShiftedPainleveIISol t a` with $t \ne 0$,
$a_{-1} = -1$, and $a_n \in (-1, 1)$ for all $n \in \mathbb{N}$. -/
theorem tendsto_zero_of_isShiftedPainleveIISol {t : ℝ} (ht : t ≠ 0) {a : ℤ → ℝ}
    (hrec : IsShiftedPainleveIISol t a) (ha_init : a (-1) = -1)
    (ha : ∀ n : ℕ, -1 < a n ∧ a n < 1) :
    Filter.Tendsto (fun n : ℕ ↦ a n) Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [Real.norm_eq_abs, one_pow, one_mul] using
    tendsto_pow_mul_abs_of_isShiftedPainleveIISol ht hrec ha_init ha 1

end StirlingAsymptotics

end Papers.arxiv_2308_07011
