module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Smolík, "An elementary proof of
   Stirling's formula", arXiv:2310.04872, https://arxiv.org/abs/2310.04872. Original paper
   copyright (c) 2023–2026 Jakub Smolík, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Papers.arxiv_2310_04872.Convergence

import Papers.arxiv_2310_04872.WallisLimit

/-!
# Evaluation of the Stirling Constant and Stirling's Asymptotic Formula

This module formalizes under standard Lean axioms the evaluation of the Stirling limit
$$A = \lim_{n \to \infty} \frac{n!}{\sqrt{n}\,n^n e^{-n}} = \sqrt{2\pi}$$
and Stirling's asymptotic formula
$$n! \sim \sqrt{2\pi n}\left(\frac{n}{e}\right)^n,$$
completing the elementary proof of Jakub Smolík (`arXiv:2310.04872`) by combining the convergence
of the normalized factorial sequence (`Papers.arxiv_2310_04872.Convergence`) with the Wallis
factorial-ratio limit (`Papers.arxiv_2310_04872.WallisLimit`), without importing Stirling's
formula from Mathlib.

## Main declarations

* `Papers.arxiv_2310_04872.four_pow_mul_sq_factorial_div_eq_stirlingRatio`: algebraic identity
  $\frac{4^n (n!)^2}{\sqrt{n}\,(2n)!} = \frac{a_n^2}{\sqrt{2}\,a_{2n}}$ for $n \ge 1$.
* `Papers.arxiv_2310_04872.tendsto_stirlingRatio_sq_div_sqrt_two_mul`: convergence
  $\lim_{n \to \infty} \frac{a_n^2}{\sqrt{2}\,a_{2n}} = \frac{A}{\sqrt{2}}$.
* `Papers.arxiv_2310_04872.stirlingLimit_div_sqrt_two_eq_sqrt_pi`: identification
  $\frac{A}{\sqrt{2}} = \sqrt{\pi}$.
* `Papers.arxiv_2310_04872.stirlingLimit_eq_sqrt_two_pi`: evaluation of the Stirling constant
  $A = \sqrt{2\pi}$.
* `Papers.arxiv_2310_04872.tendsto_stirlingRatio_sqrt_two_pi` and
  `Papers.arxiv_2310_04872.tendsto_factorial_div_sqrt_mul_pow_mul_exp_neg`: convergence
  $\lim_{n \to \infty} \frac{n!}{\sqrt{n}\,n^n e^{-n}} = \sqrt{2\pi}$.
* `Papers.arxiv_2310_04872.tendsto_factorial_div_stirling_one` and
  `Papers.arxiv_2310_04872.factorial_isEquivalent_stirling`: Stirling's asymptotic equivalence
  $n! \sim \sqrt{2\pi n}\bigl(\frac{n}{e}\bigr)^n$ as $n \to \infty$.
* `Papers.arxiv_2310_04872.sqrt_two_pi_lt_stirlingRatio` and
  `Papers.arxiv_2310_04872.sqrt_two_pi_mul_le_factorial`: sharp lower bounds $\sqrt{2\pi} < a_n$
  for $n \ge 1$ and $\sqrt{2\pi n}\bigl(\frac{n}{e}\bigr)^n \le n!$ for all $n \in \mathbb{N}$.
* `Papers.arxiv_2310_04872.stirlingFormula_benchmark_witness`: non-degenerate evaluation of the
  central factorial-ratio rewrite and strict lower bound at $n = 3$.

## Source correspondence

* Theorem 3 and its proof (`stirling.tex`, lines 86–100):
  `four_pow_mul_sq_factorial_div_eq_stirlingRatio`,
  `tendsto_stirlingRatio_sq_div_sqrt_two_mul`,
  `stirlingLimit_div_sqrt_two_eq_sqrt_pi`,
  `stirlingLimit_eq_sqrt_two_pi`,
  `tendsto_stirlingRatio_sqrt_two_pi`, and
  `tendsto_factorial_div_sqrt_mul_pow_mul_exp_neg`.
* Corollary (`stirling.tex`, lines 102–103):
  `tendsto_factorial_div_stirling_one` and `factorial_isEquivalent_stirling`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04872

open Filter Asymptotics
open scoped Topology Nat

/-! ### Identification of the Stirling constant via the Wallis factorial ratio -/

/-- For every positive integer $n \ge 1$, the central factorial ratio
$\frac{4^n (n!)^2}{\sqrt{n}\,(2n)!}$ equals $\frac{a_n^2}{\sqrt{2}\,a_{2n}}$, where
$a_m = \frac{m!}{\sqrt{m}\,m^m e^{-m}}$ is `stirlingRatio m`. -/
theorem four_pow_mul_sq_factorial_div_eq_stirlingRatio {n : ℕ} (hn : 1 ≤ n) :
    (4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 / (Real.sqrt n * ((2 * n).factorial : ℝ)) =
      stirlingRatio n ^ 2 / (Real.sqrt 2 * stirlingRatio (2 * n)) := by
  rw [stirlingRatio_def n, stirlingRatio_def (2 * n)]
  push_cast
  have hn_pos : (0 : ℝ) < n := by positivity
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpow_pos : 0 < (n : ℝ) ^ n := pow_pos hn_pos n
  have hexp_pos : 0 < Real.exp (-(n : ℝ)) := Real.exp_pos _
  have hfac2_pos : 0 < ((2 * n).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (2 * n))
  have hsqrt_mul : Real.sqrt (2 * (n : ℝ)) = Real.sqrt 2 * Real.sqrt n :=
    Real.sqrt_mul (by norm_num) (n : ℝ)
  have hpow_mul : (2 * (n : ℝ)) ^ (2 * n) = (4 : ℝ) ^ n * ((n : ℝ) ^ n) ^ 2 := by
    rw [mul_pow, pow_mul, (by norm_num : (2 : ℝ) ^ 2 = 4), mul_comm 2 n, pow_mul]
  have hexp_mul : Real.exp (-(2 * (n : ℝ))) = Real.exp (-(n : ℝ)) ^ 2 := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  rw [hsqrt_mul, hpow_mul, hexp_mul]
  field_simp

/-- As $n \to \infty$, the ratio $\frac{a_n^2}{\sqrt{2}\,a_{2n}}$ converges to
$\frac{A}{\sqrt{2}}$, where $A$ is `stirlingLimit`. -/
theorem tendsto_stirlingRatio_sq_div_sqrt_two_mul :
    Tendsto (fun n : ℕ ↦ stirlingRatio n ^ 2 / (Real.sqrt 2 * stirlingRatio (2 * n))) atTop
      (𝓝 (stirlingLimit / Real.sqrt 2)) := by
  have h2n : Tendsto (fun n : ℕ ↦ 2 * n) atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨b, fun n hn ↦ by omega⟩
  have hnum : Tendsto (fun n : ℕ ↦ stirlingRatio n ^ 2) atTop (𝓝 (stirlingLimit ^ 2)) :=
    tendsto_stirlingRatio_stirlingLimit.pow 2
  have hden :
      Tendsto (fun n : ℕ ↦ Real.sqrt 2 * stirlingRatio (2 * n)) atTop
        (𝓝 (Real.sqrt 2 * stirlingLimit)) :=
    tendsto_const_nhds.mul (tendsto_stirlingRatio_stirlingLimit.comp h2n)
  have hlim_pos : 0 < stirlingLimit := stirlingLimit_pos
  have hden_ne : Real.sqrt 2 * stirlingLimit ≠ 0 := by positivity
  have hlim_eq : stirlingLimit ^ 2 / (Real.sqrt 2 * stirlingLimit) = stirlingLimit / Real.sqrt 2 :=
    by field_simp
  rw [← hlim_eq]
  exact hnum.div hden hden_ne

/-- Dividing `stirlingLimit` by $\sqrt{2}$ yields $\sqrt{\pi}$. -/
theorem stirlingLimit_div_sqrt_two_eq_sqrt_pi :
    stirlingLimit / Real.sqrt 2 = Real.sqrt Real.pi := by
  have h_eq :
      (fun n : ℕ ↦ stirlingRatio n ^ 2 / (Real.sqrt 2 * stirlingRatio (2 * n))) =ᶠ[atTop]
        fun n : ℕ ↦
          (4 : ℝ) ^ n * (n.factorial : ℝ) ^ 2 / (Real.sqrt n * ((2 * n).factorial : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact (four_pow_mul_sq_factorial_div_eq_stirlingRatio hn).symm
  exact tendsto_nhds_unique (tendsto_stirlingRatio_sq_div_sqrt_two_mul.congr' h_eq)
    tendsto_four_pow_mul_sq_factorial_div

/-- The limit `stirlingLimit` of the normalized factorial sequence equals $\sqrt{2\pi}$. -/
theorem stirlingLimit_eq_sqrt_two_pi : stirlingLimit = Real.sqrt (2 * Real.pi) := by
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := by positivity
  have hmul : stirlingLimit = Real.sqrt Real.pi * Real.sqrt 2 :=
    (div_eq_iff hsqrt2_ne).mp stirlingLimit_div_sqrt_two_eq_sqrt_pi
  rw [hmul, mul_comm, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi]

/-- The normalized factorial sequence `stirlingRatio` converges to $\sqrt{2\pi}$ as
$n \to \infty$. -/
theorem tendsto_stirlingRatio_sqrt_two_pi :
    Tendsto stirlingRatio atTop (𝓝 (Real.sqrt (2 * Real.pi))) := by
  rw [← stirlingLimit_eq_sqrt_two_pi]
  exact tendsto_stirlingRatio_stirlingLimit

/-- As $n \to \infty$, the ratio $\frac{n!}{\sqrt{n}\,n^n e^{-n}}$ converges to $\sqrt{2\pi}$. -/
theorem tendsto_factorial_div_sqrt_mul_pow_mul_exp_neg :
    Tendsto (fun n : ℕ ↦ (n.factorial : ℝ) / (Real.sqrt n * (n : ℝ) ^ n * Real.exp (-(n : ℝ))))
      atTop (𝓝 (Real.sqrt (2 * Real.pi))) :=
  tendsto_stirlingRatio_sqrt_two_pi.congr stirlingRatio_def

/-! ### Stirling's asymptotic formula -/

private theorem stirling_approximant_eq (n : ℕ) :
    Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n =
      Real.sqrt (2 * Real.pi) * (Real.sqrt n * (n : ℝ) ^ n * Real.exp (-(n : ℝ))) := by
  have hsqrt : Real.sqrt (2 * Real.pi * n) = Real.sqrt (2 * Real.pi) * Real.sqrt n :=
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (n : ℝ)
  have hpow : ((n : ℝ) / Real.exp 1) ^ n = (n : ℝ) ^ n * Real.exp (-(n : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.exp_neg 1, mul_pow, ← Real.exp_nat_mul]
    congr 2
    ring
  rw [hsqrt, hpow]
  ring

private theorem factorial_div_stirling_eq_stirlingRatio_div (n : ℕ) :
    (n.factorial : ℝ) / (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n) =
      stirlingRatio n / Real.sqrt (2 * Real.pi) := by
  rw [stirling_approximant_eq, stirlingRatio_def, div_div, mul_comm (Real.sqrt (2 * Real.pi))]

/-- The ratio of $n!$ to its Stirling approximation $\sqrt{2\pi n}\bigl(\frac{n}{e}\bigr)^n$
converges to $1$ as $n \to \infty$. -/
theorem tendsto_factorial_div_stirling_one :
    Tendsto
      (fun n : ℕ ↦
        (n.factorial : ℝ) / (Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n))
      atTop (𝓝 1) := by
  have h2pi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hdiv :
      Tendsto (fun n : ℕ ↦ stirlingRatio n / Real.sqrt (2 * Real.pi)) atTop (𝓝 1) := by
    rw [← div_self h2pi_pos.ne']
    exact tendsto_stirlingRatio_sqrt_two_pi.div_const (Real.sqrt (2 * Real.pi))
  exact hdiv.congr fun n ↦ (factorial_div_stirling_eq_stirlingRatio_div n).symm

/-- Stirling's asymptotic formula: $n!$ is asymptotically equivalent to
$\sqrt{2\pi n}\bigl(\frac{n}{e}\bigr)^n$ as $n \to \infty$. -/
theorem factorial_isEquivalent_stirling :
    (fun n : ℕ ↦ (n.factorial : ℝ)) ~[atTop]
      fun n : ℕ ↦ Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n :=
  isEquivalent_of_tendsto_one tendsto_factorial_div_stirling_one

/-! ### Sharp lower bounds and non-degenerate benchmark witness -/

/-- For every positive integer $n \ge 1$, the normalized factorial ratio $a_n$ strictly exceeds its
limit $\sqrt{2\pi}$. -/
theorem sqrt_two_pi_lt_stirlingRatio {n : ℕ} (hn : 1 ≤ n) :
    Real.sqrt (2 * Real.pi) < stirlingRatio n :=
  calc
    Real.sqrt (2 * Real.pi) = stirlingLimit := stirlingLimit_eq_sqrt_two_pi.symm
    _ ≤ stirlingRatio (n + 1) := stirlingLimit_le_stirlingRatio (by omega)
    _ < stirlingRatio n :=
      strictAntiOn_stirlingRatio (Set.mem_Ici.mpr hn) (Set.mem_Ici.mpr (by omega))
        (Nat.lt_succ_self n)

/-- For every natural number $n$, Stirling's approximation $\sqrt{2\pi n}\bigl(\frac{n}{e}\bigr)^n$
is bounded above by $n!$. -/
theorem sqrt_two_pi_mul_le_factorial (n : ℕ) :
    Real.sqrt (2 * Real.pi * n) * ((n : ℝ) / Real.exp 1) ^ n ≤ (n.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [stirling_approximant_eq]
    have hn_pos : (0 : ℝ) < n := by positivity
    have hden_pos : 0 < Real.sqrt n * (n : ℝ) ^ n * Real.exp (-(n : ℝ)) := by positivity
    have hle : Real.sqrt (2 * Real.pi) ≤ stirlingRatio n := (sqrt_two_pi_lt_stirlingRatio hn).le
    rw [stirlingRatio_def] at hle
    exact (le_div_iff₀ hden_pos).mp hle

/-- Non-degenerate evaluation at $n = 3$ witnessing both the central factorial-ratio identity
$\frac{4^3 (3!)^2}{\sqrt{3}\,6!} = \frac{a_3^2}{\sqrt{2}\,a_6}$ and the strict lower bound
$\sqrt{2\pi} < a_3$. -/
theorem stirlingFormula_benchmark_witness :
    (4 : ℝ) ^ 3 * ((3 : ℕ).factorial : ℝ) ^ 2 / (Real.sqrt 3 * ((2 * 3).factorial : ℝ)) =
        stirlingRatio 3 ^ 2 / (Real.sqrt 2 * stirlingRatio 6) ∧
      Real.sqrt (2 * Real.pi) < stirlingRatio 3 := by
  refine ⟨?_, sqrt_two_pi_lt_stirlingRatio (by decide)⟩
  simpa using four_pow_mul_sq_factorial_div_eq_stirlingRatio (n := 3) (by decide)

end Papers.arxiv_2310_04872
