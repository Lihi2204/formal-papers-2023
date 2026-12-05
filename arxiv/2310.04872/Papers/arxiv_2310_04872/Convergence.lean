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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Convergence of the Normalized Factorial Sequence

This module formalizes under standard Lean axioms the convergence of the normalized Stirling
sequence
$$a_n = \frac{n!}{\sqrt{n}\,n^n e^{-n}}$$
to a strictly positive real constant, following Jakub Smolík's elementary proof via logarithmic
Taylor series, geometric majorization, telescoping partial fractions, and monotone convergence.

## Main declarations

* `Papers.arxiv_2310_04872.stirlingRatio`: the normalized factorial ratio
  $a_n = \frac{n!}{\sqrt{n}\,n^n e^{-n}}$.
* `Papers.arxiv_2310_04872.stirlingRatio_div_succ`: the consecutive quotient identity
  $\frac{a_n}{a_{n+1}} = \frac{1}{e}\bigl(\frac{n+1}{n}\bigr)^{(2n+1)/2}$ for $n \ge 1$.
* `Papers.arxiv_2310_04872.logStirlingRatio`: the logarithmic sequence $b_n = \ln(a_n)$.
* `Papers.arxiv_2310_04872.taylorParam`: the Cayley substitution parameter
  $k_n = \frac{1}{2n+1}$ satisfying $\frac{1+k_n}{1-k_n} = \frac{n+1}{n}$.
* `Papers.arxiv_2310_04872.hasSum_logStirlingRatio_sub_succ`: the odd-power Taylor expansion
  $b_n - b_{n+1} = \sum_{i=0}^{\infty} \frac{k_n^{2(i+1)}}{2(i+1)+1}$ for $n \ge 1$.
* `Papers.arxiv_2310_04872.strictAntiOn_stirlingRatio`: strict decrease of $a_n$ on $[1, \infty)$.
* `Papers.arxiv_2310_04872.shiftedLogRatio`: the shifted sequence $b_n - \frac{1}{4n}$, strictly
  increasing on $[1, \infty)$ with lower bound $\frac{3}{4}$.
* `Papers.arxiv_2310_04872.exp_three_quarters_lt_stirlingRatio`: the explicit positive lower
  bound $e^{3/4} < a_n$ for all $n \ge 1$.
* `Papers.arxiv_2310_04872.exists_pos_tendsto_stirlingRatio`: convergence of $(a_n)$ to a
  strictly positive real number.
* `Papers.arxiv_2310_04872.stirlingLimit`: the canonical positive limit
  $A = \lim_{n \to \infty} a_n$.

## Source correspondence

* Proposition 1 and its proof (`stirling.tex`, lines 4–56):
  `stirlingRatio`, `stirlingRatio_div_succ`, `logStirlingRatio`, `logStirlingRatio_sub_succ`,
  `taylorParam`, `one_add_div_one_sub_taylorParam`, `hasSum_log_one_add_div_one_sub`,
  `hasSum_logStirlingRatio_sub_succ`, `strictAntiOn_logStirlingRatio`,
  `strictAntiOn_stirlingRatio`, `logStirlingRatio_sub_succ_lt_div_sq`,
  `taylorParam_sq_div_one_sub_sq`, `logStirlingRatio_sub_succ_lt`, `shiftedLogRatio`,
  `strictMonoOn_shiftedLogRatio`, `exp_three_quarters_lt_stirlingRatio`, and
  `exists_pos_tendsto_stirlingRatio`.
* Canonical limit $A = \lim_{n \to \infty} a_n$ (`stirling.tex`, line 87):
  `stirlingLimit`, `tendsto_stirlingRatio_stirlingLimit`, `exp_three_quarters_le_stirlingLimit`,
  and `stirlingLimit_pos`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_04872

open Filter
open scoped Topology Nat

/-! ### Normalized Stirling sequence -/

/-- The normalized factorial ratio $a_n = \frac{n!}{\sqrt{n}\,n^n e^{-n}}$. -/
noncomputable def stirlingRatio (n : ℕ) : ℝ :=
  (n.factorial : ℝ) / (Real.sqrt n * (n : ℝ) ^ n * Real.exp (-(n : ℝ)))

/-- Definitional unfolding of `stirlingRatio`. -/
theorem stirlingRatio_def (n : ℕ) :
    stirlingRatio n = (n.factorial : ℝ) / (Real.sqrt n * (n : ℝ) ^ n * Real.exp (-(n : ℝ))) := by
  rfl

/-- At $n = 0$, the normalized factorial ratio vanishes under real division totalization because
$\sqrt{0} = 0$. -/
@[simp, grind =]
theorem stirlingRatio_zero : stirlingRatio 0 = 0 := by
  simp [stirlingRatio]

/-- At $n = 1$, the normalized factorial ratio equals $e$. -/
@[simp, grind =]
theorem stirlingRatio_one : stirlingRatio 1 = Real.exp 1 := by
  rw [stirlingRatio]
  simp [Real.exp_neg]

/-- For every positive integer $n \ge 1$, the normalized factorial ratio $a_n$ is strictly
positive. -/
theorem stirlingRatio_pos {n : ℕ} (hn : 1 ≤ n) : 0 < stirlingRatio n := by
  rw [stirlingRatio]
  have hn_pos : (0 : ℝ) < n := by positivity
  positivity

/-- For every positive integer $n \ge 1$, the normalized factorial ratio $a_n$ is nonzero. -/
theorem stirlingRatio_ne_zero {n : ℕ} (hn : 1 ≤ n) : stirlingRatio n ≠ 0 :=
  (stirlingRatio_pos hn).ne'

/-- Consecutive ratio identity for the normalized factorial sequence: for $n \ge 1$,
$\frac{a_n}{a_{n+1}} = \frac{1}{e}\bigl(\frac{n+1}{n}\bigr)^{(2n+1)/2}$. -/
theorem stirlingRatio_div_succ {n : ℕ} (hn : 1 ≤ n) :
    stirlingRatio n / stirlingRatio (n + 1) =
      (1 / Real.exp 1) * (((n : ℝ) + 1) / n) ^ ((2 * (n : ℝ) + 1) / 2) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hratio_pos : 0 < ((n : ℝ) + 1) / n := div_pos hn1_pos hn_pos
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hrpow : (((n : ℝ) + 1) / n) ^ ((2 * (n : ℝ) + 1) / 2) =
      (((n : ℝ) + 1) / n) ^ n * (Real.sqrt ((n : ℝ) + 1) / Real.sqrt n) := by
    have hexp : (2 * (n : ℝ) + 1) / 2 = (n : ℝ) + 1 / 2 := by ring
    rw [hexp, Real.rpow_add hratio_pos, Real.rpow_natCast, ← Real.sqrt_eq_rpow,
      Real.sqrt_div hn1_pos.le]
  rw [hrpow, stirlingRatio, stirlingRatio, Nat.factorial_succ]
  push_cast
  have hexp_succ : Real.exp (-((n : ℝ) + 1)) = Real.exp (-(n : ℝ)) * (Real.exp 1)⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  rw [hexp_succ, div_pow, pow_succ]
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have hsqrt1_pos : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr hn1_pos
  have hexpn_pos : 0 < Real.exp (-(n : ℝ)) := Real.exp_pos _
  have hexp1_pos : 0 < Real.exp 1 := Real.exp_pos 1
  field_simp

/-! ### Logarithmic sequence -/

/-- The logarithmic Stirling sequence $b_n = \ln(a_n)$. -/
noncomputable def logStirlingRatio (n : ℕ) : ℝ :=
  Real.log (stirlingRatio n)

/-- Definitional unfolding of `logStirlingRatio`. -/
theorem logStirlingRatio_def (n : ℕ) : logStirlingRatio n = Real.log (stirlingRatio n) := by
  rfl

/-- At $n = 0$, the logarithmic Stirling sequence vanishes since $a_0 = 0$ and $\ln(0) = 0$. -/
@[simp, grind =]
theorem logStirlingRatio_zero : logStirlingRatio 0 = 0 := by
  simp [logStirlingRatio]

/-- At $n = 1$, the logarithmic Stirling sequence equals $1$ since $a_1 = e$. -/
@[simp, grind =]
theorem logStirlingRatio_one : logStirlingRatio 1 = 1 := by
  simp [logStirlingRatio]

/-- Exponentiating $b_n$ recovers $a_n$ for every $n \ge 1$. -/
theorem exp_logStirlingRatio {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (logStirlingRatio n) = stirlingRatio n :=
  Real.exp_log (stirlingRatio_pos hn)

/-- Consecutive difference identity for the logarithmic Stirling sequence: for $n \ge 1$,
$b_n - b_{n+1} = \frac{2n+1}{2}\ln\bigl(\frac{n+1}{n}\bigr) - 1$. -/
theorem logStirlingRatio_sub_succ {n : ℕ} (hn : 1 ≤ n) :
    logStirlingRatio n - logStirlingRatio (n + 1) =
      ((2 * (n : ℝ) + 1) / 2) * Real.log (((n : ℝ) + 1) / n) - 1 := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hratio_pos : 0 < ((n : ℝ) + 1) / n := by positivity
  have hrpow_pos : 0 < (((n : ℝ) + 1) / n) ^ ((2 * (n : ℝ) + 1) / 2) :=
    Real.rpow_pos_of_pos hratio_pos _
  rw [logStirlingRatio, logStirlingRatio,
    ← Real.log_div (stirlingRatio_ne_zero hn) (stirlingRatio_ne_zero (by omega)),
    stirlingRatio_div_succ hn,
    Real.log_mul (by positivity) hrpow_pos.ne',
    Real.log_rpow hratio_pos, one_div, Real.log_inv, Real.log_exp]
  ring

/-! ### Cayley substitution and logarithmic Taylor series -/

/-- The Cayley substitution parameter $k_n = \frac{1}{2n+1}$. -/
noncomputable def taylorParam (n : ℕ) : ℝ :=
  1 / (2 * (n : ℝ) + 1)

/-- Definitional unfolding of `taylorParam`. -/
theorem taylorParam_def (n : ℕ) : taylorParam n = 1 / (2 * (n : ℝ) + 1) := by
  rfl

/-- For every natural number $n$, the parameter $k_n = \frac{1}{2n+1}$ is strictly positive. -/
theorem taylorParam_pos (n : ℕ) : 0 < taylorParam n := by
  rw [taylorParam]
  positivity

/-- For every $n \ge 1$, the parameter $k_n = \frac{1}{2n+1}$ is strictly less than $1$. -/
theorem taylorParam_lt_one {n : ℕ} (hn : 1 ≤ n) : taylorParam n < 1 := by
  rw [taylorParam, div_lt_one (by positivity)]
  have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  linarith

/-- Cayley fractional linear identity: for $n \ge 1$,
$\frac{1 + k_n}{1 - k_n} = \frac{n + 1}{n}$. -/
theorem one_add_div_one_sub_taylorParam {n : ℕ} (hn : 1 ≤ n) :
    (1 + taylorParam n) / (1 - taylorParam n) = ((n : ℝ) + 1) / n := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hden : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hsub : 1 - 1 / (2 * (n : ℝ) + 1) ≠ 0 := by
    have := taylorParam_lt_one hn
    rw [taylorParam] at this
    linarith
  rw [taylorParam]
  field_simp
  ring

/-- Expression of the consecutive logarithmic difference $b_n - b_{n+1}$ in terms of $k_n$:
for $n \ge 1$, $b_n - b_{n+1} = \frac{1}{2k_n}\ln\bigl(\frac{1+k_n}{1-k_n}\bigr) - 1$. -/
theorem logStirlingRatio_sub_succ_eq_taylorParam {n : ℕ} (hn : 1 ≤ n) :
    logStirlingRatio n - logStirlingRatio (n + 1) =
      (1 / (2 * taylorParam n)) * Real.log ((1 + taylorParam n) / (1 - taylorParam n)) - 1 := by
  rw [logStirlingRatio_sub_succ hn, ← one_add_div_one_sub_taylorParam hn, taylorParam]
  have hden : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  congr 2
  field_simp

/-- Odd-power Taylor series expansion $\ln\bigl(\frac{1+k}{1-k}\bigr) =
\sum_{i=0}^{\infty} 2\,\frac{k^{2i+1}}{2i+1}$ valid for $-1 < k < 1$. -/
theorem hasSum_log_one_add_div_one_sub {k : ℝ} (hk0 : -1 < k) (hk1 : k < 1) :
    HasSum (fun i : ℕ ↦ 2 * (k ^ (2 * i + 1) / (2 * (i : ℝ) + 1)))
      (Real.log ((1 + k) / (1 - k))) := by
  have habs : |k| < 1 := abs_lt.mpr ⟨hk0, hk1⟩
  have h1 : 0 < 1 + k := by linarith
  have h2 : 0 < 1 - k := by linarith
  rw [Real.log_div h1.ne' h2.ne']
  refine (Real.hasSum_log_sub_log_of_abs_lt_one habs).congr_fun fun i ↦ ?_
  ring

/-- Series representation of the consecutive logarithmic difference: for $n \ge 1$,
$b_n - b_{n+1} = \sum_{i=0}^{\infty} \frac{k_n^{2(i+1)}}{2(i+1)+1}$. -/
theorem hasSum_logStirlingRatio_sub_succ {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fun i : ℕ ↦ taylorParam n ^ (2 * (i + 1)) / (2 * ((i + 1 : ℕ) : ℝ) + 1))
      (logStirlingRatio n - logStirlingRatio (n + 1)) := by
  set k := taylorParam n
  have hk_pos : 0 < k := taylorParam_pos n
  have hk_lt_one : k < 1 := taylorParam_lt_one hn
  have hlog := hasSum_log_one_add_div_one_sub (by linarith) hk_lt_one
  have hmul := hlog.mul_left (1 / (2 * k))
  have hk_ne : k ≠ 0 := hk_pos.ne'
  let f : ℕ → ℝ := fun i ↦ k ^ (2 * i) / (2 * (i : ℝ) + 1)
  have hf_eq : (fun i : ℕ ↦ 1 / (2 * k) * (2 * (k ^ (2 * i + 1) / (2 * (i : ℝ) + 1)))) = f := by
    ext i
    dsimp [f]
    rw [pow_succ]
    field_simp
  rw [hf_eq] at hmul
  have hf0 : ∑ i ∈ Finset.range 1, f i = 1 := by simp [f]
  have hshift : HasSum (fun i : ℕ ↦ f (i + 1))
      (1 / (2 * k) * Real.log ((1 + k) / (1 - k)) - 1) := by
    rw [hasSum_nat_add_iff 1, hf0, sub_add_cancel]
    exact hmul
  rw [logStirlingRatio_sub_succ_eq_taylorParam hn]
  exact hshift

/-- For every $n \ge 1$, $b_{n+1} < b_n$. -/
theorem logStirlingRatio_succ_lt {n : ℕ} (hn : 1 ≤ n) :
    logStirlingRatio (n + 1) < logStirlingRatio n := by
  suffices 0 < logStirlingRatio n - logStirlingRatio (n + 1) by linarith
  have hsum := hasSum_logStirlingRatio_sub_succ hn
  have hk_pos : 0 < taylorParam n := taylorParam_pos n
  have hterm0 : 0 < taylorParam n ^ (2 * (0 + 1)) / (2 * ((0 + 1 : ℕ) : ℝ) + 1) := by positivity
  have hnonneg : ∀ j : ℕ, j ≠ 0 →
      0 ≤ taylorParam n ^ (2 * (j + 1)) / (2 * ((j + 1 : ℕ) : ℝ) + 1) := fun j _ ↦ by positivity
  exact lt_of_lt_of_le hterm0 (le_hasSum hsum 0 hnonneg)

/-- The logarithmic sequence $b_n = \ln(a_n)$ is strictly decreasing on $[1, \infty)$. -/
theorem strictAntiOn_logStirlingRatio : StrictAntiOn logStirlingRatio (Set.Ici 1) := by
  refine strictAntiOn_of_succ_lt Set.ordConnected_Ici ?_
  intro n _ hn _
  exact logStirlingRatio_succ_lt hn

/-- For every $n \ge 1$, $a_{n+1} < a_n$. -/
theorem stirlingRatio_succ_lt {n : ℕ} (hn : 1 ≤ n) :
    stirlingRatio (n + 1) < stirlingRatio n := by
  rw [← exp_logStirlingRatio (by omega : 1 ≤ n + 1), ← exp_logStirlingRatio hn]
  exact Real.exp_lt_exp.mpr (logStirlingRatio_succ_lt hn)

/-- The normalized factorial sequence $a_n$ is strictly decreasing on $[1, \infty)$. -/
theorem strictAntiOn_stirlingRatio : StrictAntiOn stirlingRatio (Set.Ici 1) := by
  refine strictAntiOn_of_succ_lt Set.ordConnected_Ici ?_
  intro n _ hn _
  exact stirlingRatio_succ_lt hn

/-! ### Geometric majorization, shifted sequence, and explicit positive lower bound -/

/-- Geometric series upper bound on the consecutive logarithmic difference: for $n \ge 1$,
$b_n - b_{n+1} < \frac{k_n^2}{1 - k_n^2}$. -/
theorem logStirlingRatio_sub_succ_lt_div_sq {n : ℕ} (hn : 1 ≤ n) :
    logStirlingRatio n - logStirlingRatio (n + 1) <
      taylorParam n ^ 2 / (1 - taylorParam n ^ 2) := by
  set k := taylorParam n
  have hk_pos : 0 < k := taylorParam_pos n
  have hk_lt_one : k < 1 := taylorParam_lt_one hn
  have hksq_nonneg : 0 ≤ k ^ 2 := sq_nonneg k
  have hksq_lt_one : k ^ 2 < 1 := by nlinarith
  have hgeom : HasSum (fun i : ℕ ↦ k ^ (2 * (i + 1))) (k ^ 2 / (1 - k ^ 2)) := by
    have hg := (hasSum_geometric_of_lt_one hksq_nonneg hksq_lt_one).mul_left (k ^ 2)
    rw [← div_eq_mul_inv] at hg
    refine hg.congr_fun fun i ↦ ?_
    rw [← pow_mul, mul_add, mul_one, pow_add]
    ring
  have hle : ∀ i : ℕ, k ^ (2 * (i + 1)) / (2 * ((i + 1 : ℕ) : ℝ) + 1) ≤ k ^ (2 * (i + 1)) := by
    intro i
    have hnum_pos : 0 ≤ k ^ (2 * (i + 1)) := by positivity
    have hi_nonneg : (0 : ℝ) ≤ ((i + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hden_ge : (1 : ℝ) ≤ 2 * ((i + 1 : ℕ) : ℝ) + 1 := by linarith
    exact div_le_self hnum_pos hden_ge
  have hlt0 : k ^ (2 * (0 + 1)) / (2 * ((0 + 1 : ℕ) : ℝ) + 1) < k ^ (2 * (0 + 1)) := by
    have hk2_pos : 0 < k ^ 2 := sq_pos_of_pos hk_pos
    norm_num
    linarith
  exact hasSum_lt hle hlt0 (hasSum_logStirlingRatio_sub_succ hn) hgeom

/-- Partial-fraction telescoping identity for $\frac{k_n^2}{1 - k_n^2}$: for $n \ge 1$,
$\frac{k_n^2}{1 - k_n^2} = \frac{1}{4n} - \frac{1}{4(n+1)}$. -/
theorem taylorParam_sq_div_one_sub_sq {n : ℕ} (hn : 1 ≤ n) :
    taylorParam n ^ 2 / (1 - taylorParam n ^ 2) =
      1 / (4 * (n : ℝ)) - 1 / (4 * ((n : ℝ) + 1)) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hden : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hprod : 4 * (n : ℝ) * ((n : ℝ) + 1) ≠ 0 := by positivity
  have hsub_eq : 1 - taylorParam n ^ 2 =
      4 * (n : ℝ) * ((n : ℝ) + 1) / (2 * (n : ℝ) + 1) ^ 2 := by
    rw [taylorParam]
    field_simp
    ring
  rw [hsub_eq, taylorParam]
  field_simp
  ring

/-- Telescoping upper bound on the consecutive logarithmic difference: for $n \ge 1$,
$b_n - b_{n+1} < \frac{1}{4n} - \frac{1}{4(n+1)}$. -/
theorem logStirlingRatio_sub_succ_lt {n : ℕ} (hn : 1 ≤ n) :
    logStirlingRatio n - logStirlingRatio (n + 1) <
      1 / (4 * (n : ℝ)) - 1 / (4 * ((n : ℝ) + 1)) := by
  rw [← taylorParam_sq_div_one_sub_sq hn]
  exact logStirlingRatio_sub_succ_lt_div_sq hn

/-- The shifted logarithmic sequence $b_n - \frac{1}{4n}$. -/
noncomputable def shiftedLogRatio (n : ℕ) : ℝ :=
  logStirlingRatio n - 1 / (4 * (n : ℝ))

/-- Definitional unfolding of `shiftedLogRatio`. -/
theorem shiftedLogRatio_def (n : ℕ) :
    shiftedLogRatio n = logStirlingRatio n - 1 / (4 * (n : ℝ)) := by
  rfl

/-- At $n = 1$, the shifted logarithmic sequence equals $\frac{3}{4}$. -/
@[simp, grind =]
theorem shiftedLogRatio_one : shiftedLogRatio 1 = 3 / 4 := by
  rw [shiftedLogRatio, logStirlingRatio_one]
  norm_num

/-- For every $n \ge 1$, $b_n - \frac{1}{4n} < b_{n+1} - \frac{1}{4(n+1)}$. -/
theorem shiftedLogRatio_lt_succ {n : ℕ} (hn : 1 ≤ n) :
    shiftedLogRatio n < shiftedLogRatio (n + 1) := by
  have h := logStirlingRatio_sub_succ_lt hn
  rw [shiftedLogRatio, shiftedLogRatio]
  push_cast
  linarith

/-- The shifted logarithmic sequence $b_n - \frac{1}{4n}$ is strictly increasing on
$[1, \infty)$. -/
theorem strictMonoOn_shiftedLogRatio : StrictMonoOn shiftedLogRatio (Set.Ici 1) := by
  refine strictMonoOn_of_lt_succ Set.ordConnected_Ici ?_
  intro n _ hn _
  exact shiftedLogRatio_lt_succ hn

/-- For every integer $n \ge 2$, $\frac{3}{4} < b_n - \frac{1}{4n}$. -/
theorem three_quarters_lt_shiftedLogRatio {n : ℕ} (hn : 2 ≤ n) :
    (3 : ℝ) / 4 < shiftedLogRatio n := by
  rw [← shiftedLogRatio_one]
  exact strictMonoOn_shiftedLogRatio (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (by omega))
    (by omega)

/-- For every positive integer $n \ge 1$, $\frac{3}{4} \le b_n - \frac{1}{4n}$. -/
theorem three_quarters_le_shiftedLogRatio {n : ℕ} (hn : 1 ≤ n) :
    (3 : ℝ) / 4 ≤ shiftedLogRatio n := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simp
  · exact (three_quarters_lt_shiftedLogRatio hlt).le

/-- For every positive integer $n \ge 1$, $\frac{3}{4} < b_n$. -/
theorem three_quarters_lt_logStirlingRatio {n : ℕ} (hn : 1 ≤ n) :
    (3 : ℝ) / 4 < logStirlingRatio n := by
  have hle := three_quarters_le_shiftedLogRatio hn
  have hquarter_pos : (0 : ℝ) < 1 / (4 * (n : ℝ)) := by positivity
  rw [shiftedLogRatio] at hle
  linarith

/-- Explicit positive lower bound on the normalized factorial sequence: for every $n \ge 1$,
$e^{3/4} < a_n$. -/
theorem exp_three_quarters_lt_stirlingRatio {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (3 / 4) < stirlingRatio n := by
  rw [← exp_logStirlingRatio hn]
  exact Real.exp_lt_exp.mpr (three_quarters_lt_logStirlingRatio hn)

/-! ### Convergence of the normalized factorial sequence and canonical limit -/

/-- Auxiliary shifted sequence $a_{n+1}$, which is antitone on all of $\mathbb{N}$ and bounded
below by $e^{3/4}$. -/
private theorem antitone_stirlingRatio_add_one : Antitone (fun n : ℕ ↦ stirlingRatio (n + 1)) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  exact (stirlingRatio_succ_lt (Nat.succ_pos n)).le

/-- Auxiliary lower-boundedness of the shifted sequence $n \mapsto a_{n+1}$. -/
private theorem bddBelow_range_stirlingRatio_add_one :
    BddBelow (Set.range fun n : ℕ ↦ stirlingRatio (n + 1)) := by
  refine ⟨Real.exp (3 / 4), ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (exp_three_quarters_lt_stirlingRatio (Nat.succ_pos n)).le

/-- The normalized factorial sequence $a_n = \frac{n!}{\sqrt{n}\,n^n e^{-n}}$ converges to a
strictly positive real number. -/
theorem exists_pos_tendsto_stirlingRatio :
    ∃ L : ℝ, 0 < L ∧ Tendsto stirlingRatio atTop (𝓝 L) := by
  let f : ℕ → ℝ := fun n ↦ stirlingRatio (n + 1)
  have h_tendsto_shift : Tendsto f atTop (𝓝 (⨅ n : ℕ, f n)) :=
    tendsto_atTop_ciInf antitone_stirlingRatio_add_one bddBelow_range_stirlingRatio_add_one
  have h_tendsto : Tendsto stirlingRatio atTop (𝓝 (⨅ n : ℕ, f n)) :=
    (tendsto_add_atTop_iff_nat 1).mp h_tendsto_shift
  have h_le : Real.exp (3 / 4) ≤ ⨅ n : ℕ, f n :=
    le_ciInf fun n ↦ (exp_three_quarters_lt_stirlingRatio (Nat.succ_pos n)).le
  exact ⟨⨅ n : ℕ, f n, lt_of_lt_of_le (Real.exp_pos _) h_le, h_tendsto⟩

/-- The canonical limit $A = \lim_{n \to \infty} a_n$ of the normalized factorial sequence. -/
noncomputable def stirlingLimit : ℝ :=
  limUnder atTop stirlingRatio

/-- Definitional unfolding of `stirlingLimit`. -/
theorem stirlingLimit_def : stirlingLimit = limUnder atTop stirlingRatio := by
  rfl

/-- The normalized factorial sequence $a_n$ converges to `stirlingLimit` as $n \to \infty$. -/
theorem tendsto_stirlingRatio_stirlingLimit :
    Tendsto stirlingRatio atTop (𝓝 stirlingLimit) := by
  obtain ⟨L, _, hL⟩ := exists_pos_tendsto_stirlingRatio
  exact tendsto_nhds_limUnder ⟨L, hL⟩

/-- If the normalized factorial sequence converges to $L$, then `stirlingLimit` equals $L$. -/
theorem stirlingLimit_eq_of_tendsto {L : ℝ} (h : Tendsto stirlingRatio atTop (𝓝 L)) :
    stirlingLimit = L :=
  tendsto_nhds_unique tendsto_stirlingRatio_stirlingLimit h

/-- The limit of the normalized factorial sequence is bounded below by $e^{3/4}$. -/
theorem exp_three_quarters_le_stirlingLimit : Real.exp (3 / 4) ≤ stirlingLimit := by
  refine ge_of_tendsto tendsto_stirlingRatio_stirlingLimit ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact (exp_three_quarters_lt_stirlingRatio hn).le

/-- The canonical limit `stirlingLimit` is strictly positive. -/
theorem stirlingLimit_pos : 0 < stirlingLimit :=
  lt_of_lt_of_le (Real.exp_pos (3 / 4)) exp_three_quarters_le_stirlingLimit

/-- Every term $a_n$ with $n \ge 1$ is greater than or equal to the limit `stirlingLimit`. -/
theorem stirlingLimit_le_stirlingRatio {n : ℕ} (hn : 1 ≤ n) :
    stirlingLimit ≤ stirlingRatio n := by
  refine le_of_tendsto tendsto_stirlingRatio_stirlingLimit ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  rcases eq_or_lt_of_le hm with rfl | hlt
  · exact le_rfl
  · exact (strictAntiOn_stirlingRatio (Set.mem_Ici.mpr hn)
      (Set.mem_Ici.mpr (hn.trans hm)) hlt).le

/-! ### Non-degenerate intended-domain benchmark witness -/

/-- Concrete evaluation and strict monotonicity/lower-bound chain for $a_n$ at $n = 1, 2, 3$:
$a_2 = \frac{\sqrt{2}\,e^2}{4}$ and $e^{3/4} < a_3 < a_2 < a_1$. -/
theorem stirlingRatio_benchmark_witness :
    stirlingRatio 2 = Real.sqrt 2 * Real.exp 2 / 4 ∧
      Real.exp (3 / 4) < stirlingRatio 3 ∧
      stirlingRatio 3 < stirlingRatio 2 ∧
      stirlingRatio 2 < stirlingRatio 1 := by
  refine ⟨?_, exp_three_quarters_lt_stirlingRatio (by decide),
    stirlingRatio_succ_lt (by decide), stirlingRatio_succ_lt (by decide)⟩
  rw [stirlingRatio]
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hexp : Real.exp (-(2 : ℝ)) = (Real.exp 2)⁻¹ := Real.exp_neg 2
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  norm_num [Nat.factorial, hexp]
  field_simp
  rw [hsq]

end Papers.arxiv_2310_04872
