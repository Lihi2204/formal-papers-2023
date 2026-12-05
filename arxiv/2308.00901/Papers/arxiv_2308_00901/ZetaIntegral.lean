module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Higher-order
   degenerate harmonic numbers related to degenerate Riemann zeta function", arXiv:2308.00901,
   https://arxiv.org/abs/2308.00901v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2308_00901.Defs

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Degenerate Riemann Zeta Function, Generating Series, and Integral Representations

This module formalizes the analytic theory of the degenerate Riemann zeta function
$\zeta_\lambda(s)$, the generating series of the degenerate harmonic numbers, and the integral
representations of $\zeta_\lambda(2)$ and $\zeta_{-\lambda}(2)$ from Section 2 of Taekyun Kim and
Dae San Kim, *Higher-order degenerate harmonic numbers related to degenerate Riemann zeta function*
(`arXiv:2308.00901v1`), under standard Lean axioms:

- Complex and real degenerate Riemann zeta functions `degRiemannZeta` ($\zeta_\lambda(s)$) and
  `degRiemannZetaReal`, defined across all $\lambda \in \mathbb{R}$ via `degPolylogKernel`, together
  with exact $1/\lambda$ falling-factorial series formulas for $\lambda \neq 0$, complex-real cast
  compatibility, sharp convergence on the shifted half-plane $\mathrm{Re}(s) + \lambda > 1$ (plus
  polynomial termination at positive integer $\lambda$), classical specialization
  $\zeta_0(s) = \zeta(s)$, and the dominated-convergence limit
  $\lim_{\lambda \to 0} \zeta_\lambda(s) = \zeta(s)$ for $\mathrm{Re}(s) > 1$.
- Generating series of the degenerate harmonic numbers $H_{n,\lambda}$ and kernel-over-factorial
  quotients on the open unit interval $|t| < 1$.
- Lebesgue integrability and term-by-term series integration on $(0, 1)$ establishing
  $-\int_0^1 \frac{\log_\lambda(1 - x)}{x}\,dx = \mathrm{Li}_{2,\lambda}(1) = \zeta_\lambda(2)$ for
  all $\lambda > -1$, together with divergence for $\lambda \le -1$.
- Diffeomorphic change of variables $u = x / (1 + x)$ from $(0, \infty)$ onto $(0, 1)$ establishing
  $\int_0^\infty \frac{\log_\lambda(1 + x)}{x(1 + x)}\,dx = \mathrm{Li}_{2,-\lambda}(1) =
  \zeta_{-\lambda}(2)$ for all $\lambda < 1$, classical Basel specialization at $\lambda = 0$, a
  closed-form rational evaluation witness at $\lambda = -2$, and divergence counterexamples for
  $\lambda \ge 1$.

## Main declarations

- `Papers.arxiv_2308_00901.degRiemannZeta`, `Papers.arxiv_2308_00901.degRiemannZetaReal`:
  complex and real degenerate Riemann zeta functions $\zeta_\lambda(s)$.
- `Papers.arxiv_2308_00901.summable_degRiemannZeta`,
  `Papers.arxiv_2308_00901.summable_degRiemannZeta_of_pos_nat`,
  `Papers.arxiv_2308_00901.degRiemannZeta_zero_left`,
  `Papers.arxiv_2308_00901.tendsto_degRiemannZeta_zero`: convergence half-plane
  $\mathrm{Re}(s) + \lambda > 1$, positive-integer termination, and $\lambda \to 0$ limit to
  `riemannZeta`.
- `Papers.arxiv_2308_00901.hasSum_degHarmonic_mul_pow`,
  `Papers.arxiv_2308_00901.hasSum_degPolylogKernel_div_factorial_mul_pow`,
  `Papers.arxiv_2308_00901.hasSum_degHarmonic_mul_neg_pow`: generating series of $H_{n,\lambda}$
  and $\log_\lambda$.
- `Papers.arxiv_2308_00901.integrableOn_neg_degLogOneAdd_div_Ioo`,
  `Papers.arxiv_2308_00901.integral_neg_degLogOneAdd_div_Ioo`,
  `Papers.arxiv_2308_00901.intervalIntegral_neg_degLogOneAdd_div`,
  `Papers.arxiv_2308_00901.degPolylog_two_one_eq_degRiemannZetaReal_of_gt`: unit-interval
  integral representation of $\zeta_\lambda(2)$ for $\lambda > -1$.
- `Papers.arxiv_2308_00901.integrableOn_degLogOneAdd_div_Ioi`,
  `Papers.arxiv_2308_00901.integral_degLogOneAdd_div_Ioi_eq_degPolylog`,
  `Papers.arxiv_2308_00901.degPolylog_two_neg_one_eq_degRiemannZetaReal`,
  `Papers.arxiv_2308_00901.integral_degLogOneAdd_div_Ioi_eq_degRiemannZetaReal`,
  `Papers.arxiv_2308_00901.ofReal_integral_degLogOneAdd_div_Ioi_eq_degRiemannZeta`: half-line
  integral representation of $\zeta_{-\lambda}(2)$ for $\lambda < 1$.
- `Papers.arxiv_2308_00901.not_summable_degRiemannZetaReal_two_of_le`,
  `Papers.arxiv_2308_00901.degRiemannZeta_counterexample_neg_one_two`,
  `Papers.arxiv_2308_00901.not_integrableOn_degLogOneAdd_div_Ioi_of_le`,
  `Papers.arxiv_2308_00901.not_summable_degRiemannZetaReal_two_neg_of_le`,
  `Papers.arxiv_2308_00901.theorem3_counterexample_one`: sharp boundary divergence witnesses.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.00901v1`):

- Equation (12) and line 144 ($\zeta_\lambda(s)$ and $\lim_{\lambda \to 0} \zeta_\lambda(s) =
  \zeta(s)$): `degRiemannZeta`, `degRiemannZetaReal`, `degRiemannZeta_eq_tsum_of_ne_zero`,
  `degRiemannZetaReal_eq_tsum_of_ne_zero`, `ofReal_degRiemannZetaReal`, `summable_degRiemannZeta`,
  `summable_degRiemannZeta_of_pos_nat`, `summable_degRiemannZetaReal`, `degRiemannZeta_zero_left`,
  `tendsto_degRiemannZeta_zero`.
- Equation (13) (line 149): `hasSum_degHarmonic_mul_pow`, `tsum_degHarmonic_mul_pow`.
- Equation (16), first identity (line 166): `hasSum_degPolylogKernel_div_factorial_mul_pow`,
  `tsum_degPolylogKernel_div_factorial_mul_pow`,
  `hasSum_degPolylogKernel_div_factorial_mul_pow_of_ne_zero`,
  `tsum_degPolylogKernel_div_factorial_mul_pow_of_ne_zero`.
- Equation (20) (lines 189--190): `hasSum_degHarmonic_mul_neg_pow`, `tsum_degHarmonic_mul_neg_pow`.
- Equation (21) and Theorem 3 (lines 193--209): `integrableOn_degLogOneAdd_div_Ioi`,
  `integral_degLogOneAdd_div_Ioi_eq_integral_Ioo_sub`,
  `integral_degLogOneAdd_div_Ioi_eq_degPolylog`, `degPolylog_two_neg_one_eq_degRiemannZetaReal`,
  `integral_degLogOneAdd_div_Ioi_eq_degRiemannZetaReal`,
  `ofReal_integral_degLogOneAdd_div_Ioi_eq_degRiemannZeta`.
- Equations (29)--(30) (lines 262--269): `integrableOn_neg_degLogOneAdd_div_Ioo`,
  `integral_neg_degLogOneAdd_div_Ioo`, `intervalIntegral_neg_degLogOneAdd_div`,
  `degPolylog_two_one_eq_degRiemannZetaReal_of_gt`.

## Formalization Notes

- Equation (12) (lines 138--141 of `arXiv:2308.00901v1`) defines $\zeta_\lambda(s)$ for
  $\mathrm{Re}(s) > 1$ without restricting $\lambda \in \mathbb{R}$. Because
  $\frac{(-\lambda)^{n-1}(1)_{n,1/\lambda}}{(n-1)!} = \binom{n - \lambda - 1}{n - 1}$ grows on the
  order of $n^{-\lambda}$ for $\lambda \notin \mathbb{Z}_{\ge 1}$, the series converges on the
  shifted half-plane $\mathrm{Re}(s) + \lambda > 1$ (`summable_degRiemannZeta`) and diverges, for
  instance, at $\lambda = -1 \neq 0$ and $s = 2$ where $\mathrm{Re}(2) = 2 > 1$ yet the $n$-th term
  equals $1/n$ (`degRiemannZeta_counterexample_neg_one_two`,
  `not_summable_degRiemannZetaReal_two_of_le`).
- Theorem 3 (lines 204--209 of `arXiv:2308.00901v1`) and Equation (30) (lines 267--269) state the
  identities $\int_0^\infty \frac{\log_\lambda(1+x)}{x(1+x)}\,dx = \mathrm{Li}_{2,-\lambda}(1) =
  \zeta_{-\lambda}(2)$ and $-\int_0^1 \frac{\log_\lambda(1-x)}{x}\,dx = \zeta_\lambda(2)$ without a
  parameter bound on $\lambda$. In Theorem 3, the integral and series converge if and only if
  $\lambda < 1$: at $\lambda = 1 \neq 0$, the integrand equals $\frac{1}{1+x}$ on $(0, \infty)$ and
  the series for $\zeta_{-1}(2)$ is the harmonic series $\sum_{n=1}^\infty \frac{1}{n}$, so both
  diverge (`theorem3_counterexample_one`, `not_integrableOn_degLogOneAdd_div_Ioi_of_le`,
  `not_summable_degRiemannZetaReal_two_neg_of_le`). Symmetrically, Equation (30) holds for
  $\lambda > -1$ and diverges for $\lambda \le -1$
  (`not_integrableOn_neg_degLogOneAdd_div_Ioo_of_le`).
-/

public section

open Filter Finset MeasureTheory
open scoped Topology Interval ENNReal

namespace Papers.arxiv_2308_00901

/-! ### 1. Degenerate Riemann Zeta Function, Convergence Half-Plane, and `λ → 0` Limit -/

/-- The complex degenerate Riemann zeta function
$\zeta_\lambda(s) = \sum_{n=0}^\infty \frac{\mathrm{degPolylogKernel}(\lambda, n + 1)}{(n + 1)^s\,
n!}$, extending $\sum_{n=1}^\infty \frac{(-\lambda)^{n-1}(1)_{n,1/\lambda}}{n^s (n-1)!}$ across all
$\lambda \in \mathbb{R}$. -/
noncomputable def degRiemannZeta (lam : ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, (degPolylogKernel lam (n + 1) : ℂ) / (((n + 1 : ℂ) ^ s) * (n.factorial : ℂ))

/-- The real degenerate Riemann zeta function
$\zeta_\lambda(s) = \sum_{n=0}^\infty \frac{\mathrm{degPolylogKernel}(\lambda, n + 1)}{(n + 1)^s\,
n!}$ for real arguments $\lambda, s \in \mathbb{R}$. -/
noncomputable def degRiemannZetaReal (lam s : ℝ) : ℝ :=
  ∑' n : ℕ, degPolylogKernel lam (n + 1) / (((n + 1 : ℝ) ^ s) * (n.factorial : ℝ))

/-- Unfolding identity for `degRiemannZeta`. -/
theorem degRiemannZeta_def (lam : ℝ) (s : ℂ) :
    degRiemannZeta lam s =
      ∑' n : ℕ, (degPolylogKernel lam (n + 1) : ℂ) / (((n + 1 : ℂ) ^ s) * (n.factorial : ℂ)) := by
  rfl

/-- Unfolding identity for `degRiemannZetaReal`. -/
theorem degRiemannZetaReal_def (lam s : ℝ) :
    degRiemannZetaReal lam s =
      ∑' n : ℕ, degPolylogKernel lam (n + 1) / (((n + 1 : ℝ) ^ s) * (n.factorial : ℝ)) := by
  rfl

private lemma ofReal_degenerateDescFactorial (c x : ℝ) :
    ∀ k : ℕ, ((degenerateDescFactorial c x k : ℝ) : ℂ) =
      degenerateDescFactorial (c : ℂ) (x : ℂ) k
  | 0 => by simp
  | k + 1 => by
    rw [degenerateDescFactorial_succ, degenerateDescFactorial_succ]
    push_cast
    rw [ofReal_degenerateDescFactorial c x k]

/-- Exact $1/\lambda$ falling-factorial series representation of $\zeta_\lambda(s)$ when
$\lambda \neq 0$. -/
theorem degRiemannZeta_eq_tsum_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (s : ℂ) :
    degRiemannZeta lam s =
      ∑' n : ℕ, ((-lam : ℂ) ^ n * (degenerateDescFactorial (1 / lam) 1 (n + 1) : ℂ)) /
        (((n + 1 : ℂ) ^ s) * (n.factorial : ℂ)) := by
  rw [degRiemannZeta_def]
  refine tsum_congr fun n ↦ ?_
  rw [degPolylogKernel_eq_of_ne_zero hlam (by omega : 1 ≤ n + 1), Nat.add_sub_cancel]
  push_cast
  rw [ofReal_degenerateDescFactorial]
  push_cast
  rfl

/-- Exact $1/\lambda$ falling-factorial series representation of `degRiemannZetaReal` when
$\lambda \neq 0$. -/
theorem degRiemannZetaReal_eq_tsum_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (s : ℝ) :
    degRiemannZetaReal lam s =
      ∑' n : ℕ, ((-lam) ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1)) /
        (((n + 1 : ℝ) ^ s) * (n.factorial : ℝ)) := by
  rw [degRiemannZetaReal_def]
  refine tsum_congr fun n ↦ ?_
  rw [degPolylogKernel_eq_of_ne_zero hlam (by omega : 1 ≤ n + 1), Nat.add_sub_cancel]

/-- Casting `degRiemannZetaReal lam s` to $\mathbb{C}$ agrees with `degRiemannZeta lam s`. -/
@[simp, grind =] theorem ofReal_degRiemannZetaReal (lam s : ℝ) :
    ((degRiemannZetaReal lam s : ℝ) : ℂ) = degRiemannZeta lam (s : ℂ) := by
  rw [degRiemannZetaReal_def, degRiemannZeta_def, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cpow hpos]
  push_cast
  rfl

private lemma degPolylogKernel_div_factorial_succ (lam : ℝ) (n : ℕ) :
    degPolylogKernel lam (n + 2) / ((n + 1).factorial : ℝ) =
      (degPolylogKernel lam (n + 1) / (n.factorial : ℝ)) * (1 - lam / ((n : ℝ) + 1)) := by
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [degPolylogKernel_succ_succ, Nat.factorial_succ]
  push_cast
  field_simp [hn, hn1]

private lemma sum_range_inv_add_one_le (n : ℕ) :
    (∑ j ∈ Finset.range n, (1 / ((j : ℝ) + 1))) ≤ 1 + Real.log ((n : ℝ) + 1) := by
  cases n with
  | zero => simp
  | succ m =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
    have hgh := Harmonic.genHarmonic_one_le_one_add_log hm1
    rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      Harmonic.genHarmonic_natCast_eq_sum_range] at hgh
    simp only [pow_one] at hgh
    have hlog : Real.log ((m + 1 : ℕ) : ℝ) ≤ Real.log (((m + 1 : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    push_cast at hgh hlog ⊢
    linarith

private lemma log_div_le_sum_range_inv_shift (N d : ℕ) :
    Real.log ((N + d : ℝ) + 1) - Real.log ((N : ℝ) + 1) ≤
      ∑ i ∈ Finset.range d, (1 / ((N + i : ℝ) + 1)) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have hpos1 : (0 : ℝ) < (N + d : ℝ) + 1 := by positivity
    have hpos2 : (0 : ℝ) < (N + d : ℝ) + 2 := by positivity
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
    have hfrac : ((N + d : ℝ) + 2) / ((N + d : ℝ) + 1) - 1 = 1 / ((N + d : ℝ) + 1) := by
      field_simp [hpos1.ne']; ring
    rw [Real.log_div hpos2.ne' hpos1.ne', hfrac] at hlog
    push_cast at ih ⊢
    have harg : (N : ℝ) + ((d : ℝ) + 1) + 1 = (N + d : ℝ) + 2 := by ring
    rw [harg]
    linarith

private lemma sum_range_inv_shift_le_log {N : ℕ} (hN : 1 ≤ N) (d : ℕ) :
    (∑ i ∈ Finset.range d, (1 / ((N + i : ℝ) + 1))) ≤
      Real.log ((N + d : ℝ) + 1) - Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have htight : (∑ i ∈ Finset.range d, (1 / ((N + i : ℝ) + 1))) ≤
      Real.log (N + d : ℝ) - Real.log (N : ℝ) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ]
      have hpos1 : (0 : ℝ) < (N + d : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
      have hpos2 : (0 : ℝ) < (N + d : ℝ) + 1 := by positivity
      have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
      have hfrac : (N + d : ℝ) / ((N + d : ℝ) + 1) - 1 = -(1 / ((N + d : ℝ) + 1)) := by
        field_simp [hpos2.ne']; ring
      rw [Real.log_div hpos1.ne' hpos2.ne', hfrac] at hlog
      push_cast at ih ⊢
      have harg : (N : ℝ) + ((d : ℝ) + 1) = (N + d : ℝ) + 1 := by ring
      rw [harg]
      linarith
  have hmono : Real.log (N + d : ℝ) ≤ Real.log ((N + d : ℝ) + 1) :=
    Real.log_le_log (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by linarith)
  linarith

/-- Uniform multichoose-kernel growth bound on compact neighborhoods $|\lambda| \le \delta < 1$:
for all $n \in \mathbb{N}$,
$|\mathrm{degPolylogKernel}(\lambda, n + 1) / n!| \le e^\delta (n + 1)^\delta$. -/
private lemma abs_degPolylogKernel_div_factorial_le_of_abs_le {lam δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) (hlam : |lam| ≤ δ) (n : ℕ) :
    |degPolylogKernel lam (n + 1) / (n.factorial : ℝ)| ≤
      Real.exp δ * (((n + 1 : ℕ) : ℝ) ^ δ) := by
  have hprod : |degPolylogKernel lam (n + 1) / (n.factorial : ℝ)| ≤
      Real.exp (δ * ∑ j ∈ Finset.range n, (1 / ((j : ℝ) + 1))) := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [degPolylogKernel_div_factorial_succ, abs_mul, Finset.sum_range_succ, mul_add,
        Real.exp_add]
      have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hdiv_abs : |lam| / ((m : ℝ) + 1) ≤ δ / ((m : ℝ) + 1) :=
        div_le_div_of_nonneg_right hlam (by positivity)
      have hlt1 : lam / ((m : ℝ) + 1) ≤ |lam| / ((m : ℝ) + 1) :=
        div_le_div_of_nonneg_right (le_abs_self lam) (by positivity)
      have hgt_neg1 : -(lam / ((m : ℝ) + 1)) ≤ δ / ((m : ℝ) + 1) := by
        rw [← neg_div]
        exact (div_le_div_of_nonneg_right (neg_le_abs lam) (by positivity)).trans hdiv_abs
      have hpos_fac : 0 ≤ 1 - lam / ((m : ℝ) + 1) := by
        have hself : δ / ((m : ℝ) + 1) ≤ δ := div_le_self hδ0 hm1
        linarith
      have hstep : |1 - lam / ((m : ℝ) + 1)| ≤ Real.exp (δ * (1 / ((m : ℝ) + 1))) := by
        rw [abs_of_nonneg hpos_fac]
        calc
          1 - lam / ((m : ℝ) + 1) ≤ 1 + δ / ((m : ℝ) + 1) := by linarith
          _ = δ * (1 / ((m : ℝ) + 1)) + 1 := by ring
          _ ≤ Real.exp (δ * (1 / ((m : ℝ) + 1))) := Real.add_one_le_exp _
      exact mul_le_mul ih hstep (abs_nonneg _) (Real.exp_pos _).le
  have hexp_le : Real.exp (δ * ∑ j ∈ Finset.range n, (1 / ((j : ℝ) + 1))) ≤
      Real.exp (δ + δ * Real.log ((n : ℝ) + 1)) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left (sum_range_inv_add_one_le n) hδ0
    linarith
  have hrhs : Real.exp (δ + δ * Real.log ((n : ℝ) + 1)) =
      Real.exp δ * (((n + 1 : ℕ) : ℝ) ^ δ) := by
    rw [Real.exp_add, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
    push_cast
    rw [mul_comm (Real.log ((n : ℝ) + 1)) δ]
  exact hprod.trans (hrhs ▸ hexp_le)

/-- Pointwise polynomial growth bound for every $\lambda \in \mathbb{R}$: there exists $C > 0$
such that $|\mathrm{degPolylogKernel}(\lambda, n + 1) / n!| \le C (n + 1)^{-\lambda}$ for all
$n \in \mathbb{N}$. -/
private lemma exists_abs_degPolylogKernel_div_factorial_le (lam : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      |degPolylogKernel lam (n + 1) / (n.factorial : ℝ)| ≤
        C * (((n + 1 : ℕ) : ℝ) ^ (-lam)) := by
  let N : ℕ := Nat.floor |lam| + 1
  have hN1 : 1 ≤ N := Nat.le_add_left 1 _
  have hlam_lt : |lam| < (N : ℝ) := by
    dsimp [N]; push_cast; exact Nat.lt_floor_add_one |lam|
  let a : ℕ → ℝ := fun n ↦ degPolylogKernel lam (n + 1) / (n.factorial : ℝ)
  have htail : ∀ d : ℕ, |a (N + d)| ≤
      |a N| * Real.exp ((-lam) * ∑ i ∈ Finset.range d, (1 / ((N + i : ℝ) + 1))) := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      rw [show N + (d + 1) = (N + d) + 1 by omega, Finset.sum_range_succ, mul_add, Real.exp_add,
        ← mul_assoc]
      have hstep_eq : a ((N + d) + 1) = a (N + d) * (1 - lam / (((N + d : ℕ) : ℝ) + 1)) :=
        degPolylogKernel_div_factorial_succ lam (N + d)
      rw [hstep_eq, abs_mul]
      have hden : (N : ℝ) < ((N + d : ℕ) : ℝ) + 1 := by
        push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]
      have hlam_le : lam ≤ |lam| := le_abs_self lam
      have hdiv_lt : lam / (((N + d : ℕ) : ℝ) + 1) < 1 := by
        rw [div_lt_one (by linarith [abs_nonneg lam])]
        linarith
      have hfac : |1 - lam / (((N + d : ℕ) : ℝ) + 1)| ≤
          Real.exp ((-lam) * (1 / ((N + d : ℝ) + 1))) := by
        rw [abs_of_pos (sub_pos.mpr hdiv_lt)]
        push_cast
        have h1 : 1 - lam / ((N + d : ℝ) + 1) = (-lam) * (1 / ((N + d : ℝ) + 1)) + 1 := by ring
        rw [h1]
        exact Real.add_one_le_exp _
      exact mul_le_mul ih hfac (abs_nonneg _) (by positivity)
  let C_tail : ℝ := (|a N| + 1) * Real.exp (|lam| * Real.log ((N : ℝ) + 1))
  let C_init : ℝ := ∑ k ∈ Finset.range (N + 1), |a k| / (((k + 1 : ℕ) : ℝ) ^ (-lam)) + 1
  refine ⟨max C_init C_tail, ?_, fun n ↦ ?_⟩
  · have hpos : 0 < C_tail := by dsimp [C_tail]; positivity
    exact lt_of_lt_of_le hpos (le_max_right _ _)
  · by_cases hn : n ≤ N
    · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
      have hrpow_pos : 0 < (((n + 1 : ℕ) : ℝ) ^ (-lam)) := by positivity
      have hterm_le : |a n| / (((n + 1 : ℕ) : ℝ) ^ (-lam)) ≤ C_init := by
        have hsum := Finset.single_le_sum (fun k _ ↦ by positivity) hmem
          (f := fun k : ℕ ↦ |a k| / (((k + 1 : ℕ) : ℝ) ^ (-lam)))
        dsimp [C_init]; linarith
      have h1 : |a n| ≤ C_init * (((n + 1 : ℕ) : ℝ) ^ (-lam)) :=
        (div_le_iff₀ hrpow_pos).mp hterm_le
      exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hrpow_pos.le)
    · push Not at hn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn.le
      have hexp_bound : (-lam) * (∑ i ∈ Finset.range d, (1 / ((N + i : ℝ) + 1))) ≤
          |lam| * Real.log ((N : ℝ) + 1) + (-lam) * Real.log (((N + d + 1 : ℕ) : ℝ)) := by
        have hlogN_nonneg : 0 ≤ Real.log (N : ℝ) :=
          Real.log_nonneg (by exact_mod_cast hN1)
        have hlogN1_ge : Real.log (N : ℝ) ≤ Real.log ((N : ℝ) + 1) :=
          Real.log_le_log (Nat.cast_pos.mpr hN1) (by linarith)
        have hlogN1_nonneg : 0 ≤ Real.log ((N : ℝ) + 1) := hlogN_nonneg.trans hlogN1_ge
        have hcast_nd : ((N + d + 1 : ℕ) : ℝ) = (N + d : ℝ) + 1 := by push_cast; ring
        rw [hcast_nd]
        by_cases hneg : 0 ≤ -lam
        · have hup := mul_le_mul_of_nonneg_left (sum_range_inv_shift_le_log hN1 d) hneg
          have hlam_abs : lam * Real.log (N : ℝ) ≤ |lam| * Real.log ((N : ℝ) + 1) := by
            calc
              lam * Real.log (N : ℝ) ≤ |lam| * Real.log (N : ℝ) :=
                mul_le_mul_of_nonneg_right (le_abs_self lam) hlogN_nonneg
              _ ≤ |lam| * Real.log ((N : ℝ) + 1) :=
                mul_le_mul_of_nonneg_left hlogN1_ge (abs_nonneg lam)
          linarith
        · push Not at hneg
          have hlow := mul_le_mul_of_nonpos_left (log_div_le_sum_range_inv_shift N d) hneg.le
          have hlam_abs : lam * Real.log ((N : ℝ) + 1) ≤ |lam| * Real.log ((N : ℝ) + 1) :=
            mul_le_mul_of_nonneg_right (le_abs_self lam) hlogN1_nonneg
          linarith
      have hrpow_eq : Real.exp ((-lam) * Real.log (((N + d + 1 : ℕ) : ℝ))) =
          (((N + d + 1 : ℕ) : ℝ) ^ (-lam)) := by
        rw [Real.rpow_def_of_pos (by positivity : (0 : ℝ) < ((N + d + 1 : ℕ) : ℝ)), mul_comm]
      calc
        |a (N + d)|
          ≤ |a N| * Real.exp ((-lam) * ∑ i ∈ Finset.range d, (1 / ((N + i : ℝ) + 1))) := htail d
        _ ≤ (|a N| + 1) * Real.exp (|lam| * Real.log ((N : ℝ) + 1) +
              (-lam) * Real.log (((N + d + 1 : ℕ) : ℝ))) := by
            refine mul_le_mul (by linarith) (Real.exp_le_exp.mpr hexp_bound)
              (Real.exp_pos _).le (by positivity)
        _ = C_tail * (((N + d + 1 : ℕ) : ℝ) ^ (-lam)) := by
            rw [Real.exp_add, hrpow_eq]; dsimp [C_tail]; ring
        _ ≤ max C_init C_tail * (((N + d + 1 : ℕ) : ℝ) ^ (-lam)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

private lemma norm_degRiemannZeta_term (lam : ℝ) (s : ℂ) (n : ℕ) :
    ‖(degPolylogKernel lam (n + 1) : ℂ) / (((n + 1 : ℂ) ^ s) * (n.factorial : ℂ))‖ =
      |degPolylogKernel lam (n + 1) / (n.factorial : ℝ)| / (((n + 1 : ℕ) : ℝ) ^ s.re) := by
  have hcpow : ‖(n + 1 : ℂ) ^ s‖ = (((n + 1 : ℕ) : ℝ) ^ s.re) := by
    simpa using Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n) s
  have hfac : (0 : ℝ) ≤ (n.factorial : ℝ) := Nat.cast_nonneg n.factorial
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, hcpow, Complex.norm_natCast,
    abs_div, abs_of_nonneg hfac, div_mul_eq_div_div, div_right_comm]

/-- The defining series of `degRiemannZeta lam s` is summable whenever $\mathrm{Re}(s) + \lambda >
1$. -/
theorem summable_degRiemannZeta {lam : ℝ} {s : ℂ} (hs : 1 < s.re + lam) :
    Summable (fun n : ℕ ↦
      (degPolylogKernel lam (n + 1) : ℂ) / (((n + 1 : ℂ) ^ s) * (n.factorial : ℂ))) := by
  obtain ⟨C, _, hC⟩ := exists_abs_degPolylogKernel_div_factorial_le lam
  have hp : Summable (fun n : ℕ ↦ C * ((((n + 1 : ℕ) : ℝ) ^ (s.re + lam))⁻¹)) :=
    ((Real.summable_nat_rpow_inv.mpr hs).comp_injective (add_left_injective 1)).mul_left C
  refine Summable.of_norm_bounded hp fun n ↦ ?_
  have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [norm_degRiemannZeta_term]
  calc
    |degPolylogKernel lam (n + 1) / (n.factorial : ℝ)| / (((n + 1 : ℕ) : ℝ) ^ s.re)
      ≤ (C * (((n + 1 : ℕ) : ℝ) ^ (-lam))) / (((n + 1 : ℕ) : ℝ) ^ s.re) :=
        div_le_div_of_nonneg_right (hC n) (by positivity)
    _ = C * ((((n + 1 : ℕ) : ℝ) ^ (s.re + lam))⁻¹) := by
        rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg hn1_pos.le,
          ← Real.rpow_add hn1_pos, ← Real.rpow_neg hn1_pos.le]
        congr 2; ring

/-- At every positive integer $\lambda = m \ge 1$, the kernel $\mathrm{degPolylogKernel}(m, n + 1)$
vanishes for all $n \ge m$, so the series of `degRiemannZeta m s` terminates and is summable for all
$s \in \mathbb{C}$. -/
theorem summable_degRiemannZeta_of_pos_nat {m : ℕ} (hm : 1 ≤ m) (s : ℂ) :
    Summable (fun n : ℕ ↦
      (degPolylogKernel (m : ℝ) (n + 1) : ℂ) / (((n + 1 : ℂ) ^ s) * (n.factorial : ℂ))) := by
  have hvanish : ∀ d : ℕ, degPolylogKernel (m : ℝ) (m + d + 1) = 0 := by
    intro d
    induction d with
    | zero =>
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
      rw [Nat.add_zero, show k + 1 + 1 = k + 2 from rfl, degPolylogKernel_succ_succ]
      push_cast; ring
    | succ d ih =>
      rw [show m + (d + 1) + 1 = (m + d) + 2 by omega, degPolylogKernel_succ_succ, ih, zero_mul]
  refine summable_of_ne_finset_zero (s := Finset.range m) fun n hn ↦ ?_
  have hmn : m ≤ n := not_lt.mp (mt Finset.mem_range.mpr hn)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  simp [hvanish d]

/-- The defining series of `degRiemannZetaReal lam s` is summable whenever $s + \lambda > 1$. -/
theorem summable_degRiemannZetaReal {lam s : ℝ} (hs : 1 < s + lam) :
    Summable (fun n : ℕ ↦ degPolylogKernel lam (n + 1) / (((n + 1 : ℝ) ^ s) * (n.factorial : ℝ))) :=
  by
  have hsC : 1 < (s : ℂ).re + lam := by simpa using hs
  refine Complex.summable_ofReal.mp ((summable_degRiemannZeta hsC).congr fun n ↦ ?_)
  have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cpow hpos]
  push_cast
  rfl

/-- At $\lambda = 0$ and $\mathrm{Re}(s) > 1$, `degRiemannZeta 0 s` equals the classical Riemann
zeta function `riemannZeta s`. -/
@[simp, grind =] theorem degRiemannZeta_zero_left {s : ℂ} (hs : 1 < s.re) :
    degRiemannZeta 0 s = riemannZeta s := by
  rw [degRiemannZeta_def, zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  refine tsum_congr fun n ↦ ?_
  have hnC : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [degPolylogKernel_zero_succ]
  push_cast
  rw [div_mul_eq_div_div, div_right_comm, div_self hnC]

/-- Classical limit $\lim_{\lambda \to 0} \zeta_\lambda(s) = \zeta(s)$ for all $s \in \mathbb{C}$
with $\mathrm{Re}(s) > 1$. -/
theorem tendsto_degRiemannZeta_zero {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun lam : ℝ ↦ degRiemannZeta lam s) (𝓝 0) (𝓝 (riemannZeta s)) := by
  let δ : ℝ := min (1 / 2) ((s.re - 1) / 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_lt1 : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hs_sub : 1 < s.re - δ := by
    have hle : δ ≤ (s.re - 1) / 2 := min_le_right _ _
    linarith
  let bound : ℕ → ℝ := fun n ↦ Real.exp δ * ((((n + 1 : ℕ) : ℝ) ^ (s.re - δ))⁻¹)
  have hbound_sum : Summable bound :=
    ((Real.summable_nat_rpow_inv.mpr hs_sub).comp_injective (add_left_injective 1)).mul_left _
  let F : ℝ → ℕ → ℂ := fun lam n ↦
    (degPolylogKernel lam (n + 1) : ℂ) / (((n + 1 : ℂ) ^ s) * (n.factorial : ℂ))
  have hlim_term : ∀ n : ℕ, Tendsto (fun lam : ℝ ↦ F lam n) (𝓝 0)
      (𝓝 (1 / (n + 1 : ℂ) ^ s)) := by
    intro n
    have hcont : Continuous fun lam : ℝ ↦ F lam n :=
      (Complex.continuous_ofReal.comp (continuous_degPolylogKernel (n + 1))).div_const _
    have hval : F 0 n = 1 / (n + 1 : ℂ) ^ s := by
      have hnC : (n.factorial : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      dsimp [F]
      rw [degPolylogKernel_zero_succ, Complex.ofReal_natCast, div_mul_eq_div_div, div_right_comm,
        div_self hnC]
    simpa only [hval] using hcont.tendsto 0
  have hdom : ∀ᶠ lam : ℝ in 𝓝 0, ∀ n : ℕ, ‖F lam n‖ ≤ bound n := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ_pos] with lam hlam n
    have hlam_abs : |lam| ≤ δ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hlam
    have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    dsimp [F, bound]
    rw [norm_degRiemannZeta_term]
    calc
      |degPolylogKernel lam (n + 1) / (n.factorial : ℝ)| / (((n + 1 : ℕ) : ℝ) ^ s.re)
        ≤ (Real.exp δ * (((n + 1 : ℕ) : ℝ) ^ δ)) / (((n + 1 : ℕ) : ℝ) ^ s.re) :=
          div_le_div_of_nonneg_right
            (abs_degPolylogKernel_div_factorial_le_of_abs_le hδ_pos.le hδ_lt1 hlam_abs n)
            (by positivity)
      _ = Real.exp δ * ((((n + 1 : ℕ) : ℝ) ^ (s.re - δ))⁻¹) := by
          rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg hn1_pos.le,
            ← Real.rpow_add hn1_pos, ← Real.rpow_neg hn1_pos.le]
          congr 2; ring
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  exact tendsto_tsum_of_dominated_convergence hbound_sum hlim_term hdom

private lemma nat_add_one_le_degPolylogKernel_div_factorial_of_le {lam : ℝ} (hlam : lam ≤ -1)
    (n : ℕ) : (n : ℝ) + 1 ≤ degPolylogKernel lam (n + 1) / (n.factorial : ℝ) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [degPolylogKernel_div_factorial_succ]
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hfac : (((m : ℝ) + 2) / ((m : ℝ) + 1)) ≤ 1 - lam / ((m : ℝ) + 1) := by
      have hsplit : ((m : ℝ) + 2) / ((m : ℝ) + 1) = 1 + 1 / ((m : ℝ) + 1) := by
        field_simp [hm1.ne']; ring
      rw [hsplit]
      have hdiv : 1 / ((m : ℝ) + 1) ≤ (-lam) / ((m : ℝ) + 1) :=
        div_le_div_of_nonneg_right (by linarith) hm1.le
      rw [neg_div] at hdiv
      linarith
    calc
      (((m + 1 : ℕ) : ℝ) + 1)
        = ((m : ℝ) + 1) * (((m : ℝ) + 2) / ((m : ℝ) + 1)) := by
            push_cast; field_simp [hm1.ne']; ring
      _ ≤ (degPolylogKernel lam (m + 1) / (m.factorial : ℝ)) *
            (1 - lam / ((m : ℝ) + 1)) :=
            mul_le_mul ih hfac (by positivity) (hm1.le.trans ih)

/-- For $\lambda \le -1$, the real series defining $\zeta_\lambda(2)$ diverges by comparison with
the harmonic series. -/
theorem not_summable_degRiemannZetaReal_two_of_le {lam : ℝ} (hlam : lam ≤ -1) :
    ¬ Summable (fun n : ℕ ↦
        degPolylogKernel lam (n + 1) / (((n + 1 : ℝ) ^ (2 : ℝ)) * (n.factorial : ℝ))) := by
  intro hs
  have hharm : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hs
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlow := nat_add_one_le_degPolylogKernel_div_factorial_of_le hlam n
    rw [Real.rpow_two, div_mul_eq_div_div, div_right_comm]
    calc
      1 / ((n : ℝ) + 1) = ((n : ℝ) + 1) / ((n : ℝ) + 1) ^ 2 := by
        field_simp [hn1.ne']
      _ ≤ (degPolylogKernel lam (n + 1) / (n.factorial : ℝ)) / ((n : ℝ) + 1) ^ 2 :=
        div_le_div_of_nonneg_right hlow (by positivity)
  have hshift : Summable (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    refine (summable_nat_add_iff 1).mp (hharm.congr fun n ↦ ?_)
    push_cast; rfl
  exact Real.not_summable_one_div_natCast hshift

/-- For $\lambda \le -1$, the complex series defining $\zeta_\lambda(2)$ diverges despite
$\mathrm{Re}(2) = 2 > 1$. -/
theorem not_summable_degRiemannZeta_two_of_le {lam : ℝ} (hlam : lam ≤ -1) :
    ¬ Summable (fun n : ℕ ↦
        (degPolylogKernel lam (n + 1) : ℂ) /
          (((n + 1 : ℂ) ^ (2 : ℂ)) * (n.factorial : ℂ))) := by
  intro hs
  apply not_summable_degRiemannZetaReal_two_of_le hlam
  refine Complex.summable_ofReal.mp (hs.congr fun n ↦ ?_)
  have hpos : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_cpow hpos]
  push_cast
  rfl

/-- Concrete divergence witness at $\lambda = -1 \neq 0$ and $s = 2$: $\mathrm{Re}(2) > 1$ holds,
yet the series defining $\zeta_{-1}(2)$ is not summable. -/
theorem degRiemannZeta_counterexample_neg_one_two :
    (-1 : ℝ) ≠ 0 ∧ 1 < (2 : ℂ).re ∧
    ¬ Summable (fun n : ℕ ↦
        (degPolylogKernel (-1) (n + 1) : ℂ) /
          (((n + 1 : ℂ) ^ (2 : ℂ)) * (n.factorial : ℂ))) :=
  ⟨by norm_num, by norm_num, not_summable_degRiemannZeta_two_of_le le_rfl⟩

/-! ### 2. Generating Series of Degenerate Harmonic Numbers and Degenerate Logarithm -/

/-- Generating series of the degenerate harmonic numbers:
$\sum_{n=0}^\infty H_{n+1,\lambda} t^{n+1} = -\frac{\log_\lambda(1 - t)}{1 - t}$ for all
$\lambda \in \mathbb{R}$ and $|t| < 1$. -/
theorem hasSum_degHarmonic_mul_pow (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ degHarmonic lam (n + 1) * t ^ (n + 1))
      (-degLogOneAdd lam (-t) / (1 - t)) := by
  have hli : HasSum (fun k : ℕ ↦
      (degPolylogKernel lam (k + 1) / ((k + 1).factorial : ℝ)) * t ^ (k + 1))
      (-degLogOneAdd lam (-t)) := by
    have h1 := hasSum_degPolylog 1 lam ht
    rw [degPolylog_one_left] at h1
    refine h1.congr_fun fun k ↦ ?_
    rw [pow_one, Nat.factorial_succ]
    push_cast; ring
  refine (hasSum_sum_Icc_mul_pow_of_hasSum
    (c := fun k : ℕ ↦ degPolylogKernel lam k / (k.factorial : ℝ)) ht hli).congr_fun fun n ↦ ?_
  rw [← degHarmonic_def]

/-- `tsum` form $-\frac{\log_\lambda(1 - t)}{1 - t} = \sum_{n=0}^\infty H_{n+1,\lambda} t^{n+1}$
for $|t| < 1$. -/
theorem tsum_degHarmonic_mul_pow (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    -degLogOneAdd lam (-t) / (1 - t) = ∑' n : ℕ, degHarmonic lam (n + 1) * t ^ (n + 1) :=
  (hasSum_degHarmonic_mul_pow lam ht).tsum_eq.symm

/-- Divided degenerate-logarithm generating series:
$\sum_{n=0}^\infty \frac{\mathrm{degPolylogKernel}(\lambda, n + 1)}{(n + 1)!} t^n =
-\frac{\log_\lambda(1 - t)}{t}$ for $|t| < 1$ and $t \neq 0$. -/
theorem hasSum_degPolylogKernel_div_factorial_mul_pow (lam : ℝ) {t : ℝ} (ht : |t| < 1)
    (ht0 : t ≠ 0) :
    HasSum (fun n : ℕ ↦ degPolylogKernel lam (n + 1) / ((n + 1).factorial : ℝ) * t ^ n)
      (-degLogOneAdd lam (-t) / t) := by
  have h1 := (hasSum_degPolylog 1 lam ht).div_const t
  rw [degPolylog_one_left] at h1
  refine h1.congr_fun fun n ↦ ?_
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  rw [pow_one, pow_succ, Nat.factorial_succ]
  push_cast
  field_simp [ht0, hn, hn1]

/-- `tsum` form $-\frac{\log_\lambda(1 - t)}{t} =
\sum_{n=0}^\infty \frac{\mathrm{degPolylogKernel}(\lambda, n + 1)}{(n + 1)!} t^n$ for $|t| < 1$ and
$t \neq 0$. -/
theorem tsum_degPolylogKernel_div_factorial_mul_pow (lam : ℝ) {t : ℝ} (ht : |t| < 1)
    (ht0 : t ≠ 0) :
    -degLogOneAdd lam (-t) / t =
      ∑' n : ℕ, degPolylogKernel lam (n + 1) / ((n + 1).factorial : ℝ) * t ^ n :=
  (hasSum_degPolylogKernel_div_factorial_mul_pow lam ht ht0).tsum_eq.symm

/-- Exact $1/\lambda$ falling-factorial form
$\sum_{n=0}^\infty \frac{(-\lambda)^n (1)_{n+1, 1/\lambda}}{(n + 1)!} t^n =
-\frac{\log_\lambda(1 - t)}{t}$ for $\lambda \neq 0$, $|t| < 1$, and $t \neq 0$. -/
theorem hasSum_degPolylogKernel_div_factorial_mul_pow_of_ne_zero {lam t : ℝ} (hlam : lam ≠ 0)
    (ht : |t| < 1) (ht0 : t ≠ 0) :
    HasSum
      (fun n : ℕ ↦
        (-lam) ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) / ((n + 1).factorial : ℝ) *
          t ^ n)
      (-degLogOneAdd lam (-t) / t) :=
  (hasSum_degPolylogKernel_div_factorial_mul_pow lam ht ht0).congr_fun fun n ↦ by
    rw [degPolylogKernel_eq_of_ne_zero hlam (by omega : 1 ≤ n + 1), Nat.add_sub_cancel]

/-- `tsum` form of the divided degenerate-logarithm series for $\lambda \neq 0$, $|t| < 1$, and
$t \neq 0$. -/
theorem tsum_degPolylogKernel_div_factorial_mul_pow_of_ne_zero {lam t : ℝ} (hlam : lam ≠ 0)
    (ht : |t| < 1) (ht0 : t ≠ 0) :
    -degLogOneAdd lam (-t) / t =
      ∑' n : ℕ,
        (-lam) ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) / ((n + 1).factorial : ℝ) *
          t ^ n :=
  (hasSum_degPolylogKernel_div_factorial_mul_pow_of_ne_zero hlam ht ht0).tsum_eq.symm

/-- Alternating generating series
$\sum_{n=0}^\infty H_{n+1,\lambda} (-x)^n = \frac{\log_\lambda(1 + x)}{x(1 + x)}$ for $|x| < 1$ and
$x \neq 0$. -/
theorem hasSum_degHarmonic_mul_neg_pow (lam : ℝ) {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0) :
    HasSum (fun n : ℕ ↦ degHarmonic lam (n + 1) * (-x) ^ n)
      (degLogOneAdd lam x / (x * (1 + x))) := by
  have h1x : 1 + x ≠ 0 := by linarith [(abs_lt.mp hx).1]
  have hnegx : -x ≠ 0 := neg_ne_zero.mpr hx0
  have h := (hasSum_degHarmonic_mul_pow lam (t := -x) (by simpa using hx)).div_const (-x)
  rw [neg_neg, sub_neg_eq_add] at h
  have hrhs : (-degLogOneAdd lam x / (1 + x)) / (-x) = degLogOneAdd lam x / (x * (1 + x)) := by
    field_simp [h1x, hx0]
  rw [hrhs] at h
  refine h.congr_fun fun n ↦ ?_
  rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hnegx]

/-- `tsum` form $\frac{\log_\lambda(1 + x)}{x(1 + x)} = \sum_{n=0}^\infty H_{n+1,\lambda} (-x)^n$
for $|x| < 1$ and $x \neq 0$. -/
theorem tsum_degHarmonic_mul_neg_pow (lam : ℝ) {x : ℝ} (hx : |x| < 1) (hx0 : x ≠ 0) :
    degLogOneAdd lam x / (x * (1 + x)) = ∑' n : ℕ, degHarmonic lam (n + 1) * (-x) ^ n :=
  (hasSum_degHarmonic_mul_neg_pow lam hx hx0).tsum_eq.symm

/-! ### 3. Unit-Interval and Half-Line Integral Representations of `ζ_λ(2)` and `ζ_{-λ}(2)` -/

private lemma integral_Ioo_zero_one_pow (n : ℕ) :
    (∫ x in Set.Ioo (0 : ℝ) 1, x ^ n) = 1 / ((n : ℝ) + 1) := by
  rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, one_pow]

private lemma integrableOn_Ioo_zero_one_const_mul_pow (c : ℝ) (n : ℕ) :
    IntegrableOn (fun x : ℝ ↦ c * x ^ n) (Set.Ioo 0 1) := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ c * x ^ n) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ c * x ^ n).intervalIntegrable 0 1
  rwa [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hint

private lemma integral_Ioo_norm_degLogTerm (lam : ℝ) (n : ℕ) :
    (∫ x in Set.Ioo (0 : ℝ) 1,
        ‖degPolylogKernel lam (n + 1) / ((n + 1).factorial : ℝ) * x ^ n‖) =
      ‖degPolylogKernel lam (n + 1) / (((n + 1 : ℝ) ^ (2 : ℝ)) * (n.factorial : ℝ))‖ := by
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ ‖degPolylogKernel lam (n + 1) / ((n + 1).factorial : ℝ) * x ^ n‖)
      (fun x : ℝ ↦ |degPolylogKernel lam (n + 1) / ((n + 1).factorial : ℝ)| * x ^ n)
      (Set.Ioo 0 1) := fun x hx ↦ by
    dsimp only
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hx.1]
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul,
    integral_Ioo_zero_one_pow, Real.norm_eq_abs, Real.rpow_two, Nat.factorial_succ]
  have hn : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  push_cast
  rw [abs_div, abs_div, abs_of_pos (mul_pos hn1 hn), abs_of_pos (mul_pos (sq_pos_of_pos hn1) hn)]
  field_simp [hn.ne', hn1.ne']

private lemma integral_Ioo_degLogTerm (lam : ℝ) (n : ℕ) :
    (∫ x in Set.Ioo (0 : ℝ) 1,
        (degPolylogKernel lam (n + 1) / ((n + 1).factorial : ℝ) * x ^ n)) =
      degPolylogKernel lam (n + 1) / (((n + 1 : ℝ) ^ (2 : ℝ)) * (n.factorial : ℝ)) := by
  rw [integral_const_mul, integral_Ioo_zero_one_pow, Real.rpow_two, Nat.factorial_succ]
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  push_cast
  field_simp [hn, hn1]

private lemma integrable_tsum_of_summable_integral_norm {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {F : ℕ → α → ℝ} (hF_int : ∀ n : ℕ, Integrable (F n) μ)
    (hF_sum : Summable fun n : ℕ ↦ ∫ a, ‖F n a‖ ∂μ) :
    Integrable (fun a ↦ ∑' n : ℕ, F n a) μ := by
  have hmeas : ∀ n : ℕ, AEStronglyMeasurable (F n) μ := fun n ↦ (hF_int n).1
  refine ⟨by fun_prop, ?_⟩
  dsimp [HasFiniteIntegral]
  have hterm (n : ℕ) : ∫⁻ a, ‖F n a‖ₑ ∂μ = ‖∫ a, ‖F n a‖ ∂μ‖ₑ := by
    have hnn : 0 ≤ ∫ a, ‖F n a‖ ∂μ := integral_nonneg fun a ↦ norm_nonneg (F n a)
    simp_rw [eNorm_eq_nnNorm]
    rw [lintegral_coe_eq_integral _ (hF_int n).norm]
    simp_rw [coe_nnNorm]
    rw [ENNReal.coe_nnreal_eq, coe_nnNorm, Real.norm_of_nonneg hnn]
  have hne_top : (∑' n : ℕ, ∫⁻ a, ‖F n a‖ₑ ∂μ) ≠ ⊤ := by
    simp_rw [hterm]
    exact ENNReal.tsum_coe_ne_top_iff_summable.2 <| NNReal.summable_coe.1 hF_sum.abs
  calc
    (∫⁻ a, ‖∑' n : ℕ, F n a‖ₑ ∂μ)
      ≤ ∫⁻ a, ∑' n : ℕ, ‖F n a‖ₑ ∂μ := lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm
    _ = ∑' n : ℕ, ∫⁻ a, ‖F n a‖ₑ ∂μ := lintegral_tsum fun n ↦ (hmeas n).eNorm
    _ < ⊤ := hne_top.lt_top

/-- For $\lambda > -1$, the quotient $x \mapsto -\log_\lambda(1 - x) / x$ is Lebesgue integrable on
$(0, 1)$. -/
theorem integrableOn_neg_degLogOneAdd_div_Ioo {lam : ℝ} (hlam : -1 < lam) :
    IntegrableOn (fun x : ℝ ↦ -degLogOneAdd lam (-x) / x) (Set.Ioo 0 1) := by
  let F : ℕ → ℝ → ℝ := fun n x ↦
    (degPolylogKernel lam (n + 1) / ((n + 1).factorial : ℝ)) * x ^ n
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioo 0 1)) := fun n ↦
    integrableOn_Ioo_zero_one_const_mul_pow _ n
  have hF_sum : Summable fun n : ℕ ↦ ∫ x in Set.Ioo (0 : ℝ) 1, ‖F n x‖ := by
    dsimp only [F]
    simp_rw [integral_Ioo_norm_degLogTerm]
    exact (summable_degRiemannZetaReal (s := 2) (by linarith)).norm
  have htsum_int : IntegrableOn (fun x : ℝ ↦ ∑' n : ℕ, F n x) (Set.Ioo 0 1) :=
    integrable_tsum_of_summable_integral_norm hF_int hF_sum
  refine htsum_int.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
  exact (tsum_degPolylogKernel_div_factorial_mul_pow lam
    (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩) hx.1.ne').symm

/-- For $\lambda > -1$, $-\int_0^1 \frac{\log_\lambda(1 - x)}{x}\,dx = \zeta_\lambda(2)$ over the
open unit interval $(0, 1)$. -/
theorem integral_neg_degLogOneAdd_div_Ioo {lam : ℝ} (hlam : -1 < lam) :
    -(∫ x in Set.Ioo (0 : ℝ) 1, degLogOneAdd lam (-x) / x) = degRiemannZetaReal lam 2 := by
  let F : ℕ → ℝ → ℝ := fun n x ↦
    (degPolylogKernel lam (n + 1) / ((n + 1).factorial : ℝ)) * x ^ n
  have hF_int : ∀ n : ℕ, Integrable (F n) (volume.restrict (Set.Ioo 0 1)) := fun n ↦
    integrableOn_Ioo_zero_one_const_mul_pow _ n
  have hF_sum : Summable fun n : ℕ ↦ ∫ x in Set.Ioo (0 : ℝ) 1, ‖F n x‖ := by
    dsimp only [F]
    simp_rw [integral_Ioo_norm_degLogTerm]
    exact (summable_degRiemannZetaReal (s := 2) (by linarith)).norm
  have hswap := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hint_eq : (∫ x in Set.Ioo (0 : ℝ) 1, ∑' n : ℕ, F n x) =
      ∫ x in Set.Ioo (0 : ℝ) 1, (-degLogOneAdd lam (-x) / x) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    exact (tsum_degPolylogKernel_div_factorial_mul_pow lam
      (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩) hx.1.ne').symm
  have hneg : -(∫ x in Set.Ioo (0 : ℝ) 1, degLogOneAdd lam (-x) / x) =
      ∫ x in Set.Ioo (0 : ℝ) 1, (-degLogOneAdd lam (-x) / x) := by
    rw [← integral_neg]; congr 1 with x; ring
  rw [hneg, ← hint_eq, ← hswap, degRiemannZetaReal_def]
  exact tsum_congr fun n ↦ integral_Ioo_degLogTerm lam n

/-- Interval-integral form $-\int_0^1 \frac{\log_\lambda(1 - x)}{x}\,dx = \zeta_\lambda(2)$ for
$\lambda > -1$. -/
theorem intervalIntegral_neg_degLogOneAdd_div {lam : ℝ} (hlam : -1 < lam) :
    -(∫ x in (0 : ℝ)..1, degLogOneAdd lam (-x) / x) = degRiemannZetaReal lam 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact integral_neg_degLogOneAdd_div_Ioo hlam

/-- For $\lambda > -1$, the weight-two degenerate polylogarithm at $x = 1$ evaluates to
$\mathrm{Li}_{2,\lambda}(1) = \zeta_\lambda(2)$. -/
theorem degPolylog_two_one_eq_degRiemannZetaReal_of_gt {lam : ℝ} (hlam : -1 < lam) :
    degPolylog 2 lam 1 = degRiemannZetaReal lam 2 := by
  rw [degPolylog_succ_succ 0 lam 1, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hneg : (∫ u in Set.Ioo (0 : ℝ) 1, degPolylog 1 lam u / u) =
      -(∫ u in Set.Ioo (0 : ℝ) 1, degLogOneAdd lam (-u) / u) := by
    simp_rw [degPolylog_one_left, neg_div]
    rw [integral_neg]
  rw [hneg]
  exact integral_neg_degLogOneAdd_div_Ioo hlam

/-- For $\lambda \le -1$, $x \mapsto -\log_\lambda(1 - x) / x$ is not Lebesgue integrable on
$(0, 1)$. -/
theorem not_integrableOn_neg_degLogOneAdd_div_Ioo_of_le {lam : ℝ} (hlam : lam ≤ -1) :
    ¬ IntegrableOn (fun x : ℝ ↦ -degLogOneAdd lam (-x) / x) (Set.Ioo 0 1) := by
  intro hg
  apply not_summable_degRiemannZetaReal_two_of_le hlam
  let c : ℕ → ℝ := fun n ↦ degPolylogKernel lam (n + 1) / ((n + 1).factorial : ℝ)
  have hc_nonneg : ∀ n : ℕ, 0 ≤ c n := fun n ↦ by
    have hlow := nat_add_one_le_degPolylogKernel_div_factorial_of_le hlam n
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    dsimp [c]
    rw [Nat.factorial_succ]; push_cast
    rw [mul_comm ((n : ℝ) + 1), ← div_div]
    exact div_nonneg (by linarith) hn1.le
  have hterm_nonneg : ∀ n : ℕ,
      0 ≤ degPolylogKernel lam (n + 1) / (((n + 1 : ℝ) ^ (2 : ℝ)) * (n.factorial : ℝ)) := by
    intro n
    rw [← integral_Ioo_degLogTerm]
    exact setIntegral_nonneg measurableSet_Ioo fun x hx ↦
      mul_nonneg (hc_nonneg n) (pow_nonneg hx.1.le n)
  refine summable_of_sum_range_le hterm_nonneg (c := ∫ x in Set.Ioo (0 : ℝ) 1,
    (-degLogOneAdd lam (-x) / x)) fun N ↦ ?_
  have hsum_int : (∑ n ∈ Finset.range N,
      degPolylogKernel lam (n + 1) / (((n + 1 : ℝ) ^ (2 : ℝ)) * (n.factorial : ℝ))) =
      ∫ x in Set.Ioo (0 : ℝ) 1, ∑ n ∈ Finset.range N, c n * x ^ n := by
    rw [integral_finsetSum _ fun n _ ↦ integrableOn_Ioo_zero_one_const_mul_pow (c n) n]
    exact Finset.sum_congr rfl fun n _ ↦ (integral_Ioo_degLogTerm lam n).symm
  rw [hsum_int]
  have hsum_int_on : IntegrableOn (fun x : ℝ ↦ ∑ n ∈ Finset.range N, c n * x ^ n)
      (Set.Ioo 0 1) :=
    integrable_finsetSum _ fun n _ ↦ integrableOn_Ioo_zero_one_const_mul_pow (c n) n
  refine setIntegral_mono_on hsum_int_on hg measurableSet_Ioo fun x hx ↦ ?_
  have hser := hasSum_degPolylogKernel_div_factorial_mul_pow lam
    (abs_lt.mpr ⟨by linarith [hx.1], hx.2⟩) hx.1.ne'
  rw [← hser.tsum_eq]
  exact hser.summable.sum_le_tsum (Finset.range N) fun n _ ↦
    mul_nonneg (hc_nonneg n) (pow_nonneg hx.1.le n)

/-- Sharp integrability characterization on $(0, 1)$:
$x \mapsto -\log_\lambda(1 - x) / x$ is Lebesgue integrable on $(0, 1)$ if and only if
$\lambda > -1$. -/
theorem integrableOn_neg_degLogOneAdd_div_Ioo_iff {lam : ℝ} :
    IntegrableOn (fun x : ℝ ↦ -degLogOneAdd lam (-x) / x) (Set.Ioo 0 1) ↔ -1 < lam :=
  ⟨fun h ↦ not_le.mp fun hle ↦ not_integrableOn_neg_degLogOneAdd_div_Ioo_of_le hle h,
   integrableOn_neg_degLogOneAdd_div_Ioo⟩

private noncomputable def halfLineToUnitInterval (x : ℝ) : ℝ := x / (1 + x)

private noncomputable def halfLineToUnitIntervalDeriv (x : ℝ) : ℝ := 1 / (1 + x) ^ 2

private lemma image_halfLineToUnitInterval :
    halfLineToUnitInterval '' Set.Ioi (0 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
  ext u
  simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, halfLineToUnitInterval]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨div_pos hx (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  · rintro ⟨hu0, hu1⟩
    have h1u : 0 < 1 - u := sub_pos.mpr hu1
    refine ⟨u / (1 - u), div_pos hu0 h1u, ?_⟩
    field_simp [h1u.ne']
    ring

private lemma injOn_halfLineToUnitInterval : Set.InjOn halfLineToUnitInterval (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [Set.mem_Ioi] at hx hy
  simp only [halfLineToUnitInterval] at hxy
  rw [div_eq_div_iff (by linarith) (by linarith)] at hxy
  linarith

private lemma hasDerivWithinAt_halfLineToUnitInterval {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    HasDerivWithinAt halfLineToUnitInterval (halfLineToUnitIntervalDeriv x) (Set.Ioi 0) x := by
  simp only [Set.mem_Ioi] at hx
  have h1x : (1 : ℝ) + x ≠ 0 := by linarith
  have hd : HasDerivAt (fun t : ℝ ↦ t / (1 + t)) (1 / (1 + x) ^ 2) x :=
    ((hasDerivAt_id' x).div ((hasDerivAt_id' x).const_add 1) h1x).congr_deriv (by ring)
  exact hd.hasDerivWithinAt

private lemma pullback_neg_degLogOneAdd_div_eq (lam : ℝ) {x : ℝ} (hx : x ∈ Set.Ioi (0 : ℝ)) :
    |halfLineToUnitIntervalDeriv x| •
        (-degLogOneAdd (-lam) (-halfLineToUnitInterval x) / halfLineToUnitInterval x) =
      degLogOneAdd lam x / (x * (1 + x)) := by
  simp only [Set.mem_Ioi] at hx
  have hx0 : x ≠ 0 := hx.ne'
  have h1x_pos : 0 < 1 + x := by linarith
  have hduality : -degLogOneAdd (-lam) (-halfLineToUnitInterval x) = degLogOneAdd lam x := by
    simp only [halfLineToUnitInterval, neg_div']
    exact (degLogOneAdd_eq_neg_degLogOneAdd_div (lam := lam) (x := x) (by linarith)).symm
  rw [hduality]
  simp only [halfLineToUnitIntervalDeriv, halfLineToUnitInterval, smul_eq_mul,
    abs_of_pos (div_pos zero_lt_one (sq_pos_of_pos h1x_pos))]
  field_simp [hx0, h1x_pos.ne']

private lemma integral_degLogOneAdd_div_Ioi_eq_integral_neg_Ioo (lam : ℝ) :
    (∫ x in Set.Ioi (0 : ℝ), degLogOneAdd lam x / (x * (1 + x))) =
      ∫ u in Set.Ioo (0 : ℝ) 1, (-degLogOneAdd (-lam) (-u) / u) := by
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi (fun _ hx ↦ hasDerivWithinAt_halfLineToUnitInterval hx)
    injOn_halfLineToUnitInterval (fun u : ℝ ↦ -degLogOneAdd (-lam) (-u) / u)
  rw [image_halfLineToUnitInterval] at hjac
  have hrhs : (∫ x in Set.Ioi (0 : ℝ), |halfLineToUnitIntervalDeriv x| •
        (-degLogOneAdd (-lam) (-halfLineToUnitInterval x) / halfLineToUnitInterval x)) =
      ∫ x in Set.Ioi (0 : ℝ), degLogOneAdd lam x / (x * (1 + x)) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ hx ↦ pullback_neg_degLogOneAdd_div_eq lam hx
  exact (hjac.trans hrhs).symm

/-- Sharp integrability characterization on $(0, \infty)$:
$x \mapsto \frac{\log_\lambda(1 + x)}{x(1 + x)}$ is Lebesgue integrable on $(0, \infty)$ if and
only if $\lambda < 1$. -/
theorem integrableOn_degLogOneAdd_div_Ioi_iff {lam : ℝ} :
    IntegrableOn (fun x : ℝ ↦ degLogOneAdd lam x / (x * (1 + x))) (Set.Ioi 0) ↔ lam < 1 := by
  have hjac := MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (fun _ hx ↦ hasDerivWithinAt_halfLineToUnitInterval hx)
    injOn_halfLineToUnitInterval (fun u : ℝ ↦ -degLogOneAdd (-lam) (-u) / u)
  rw [image_halfLineToUnitInterval, integrableOn_neg_degLogOneAdd_div_Ioo_iff] at hjac
  have hcongr : IntegrableOn
      (fun x : ℝ ↦ |halfLineToUnitIntervalDeriv x| •
        (-degLogOneAdd (-lam) (-halfLineToUnitInterval x) / halfLineToUnitInterval x))
      (Set.Ioi 0) ↔
      IntegrableOn (fun x : ℝ ↦ degLogOneAdd lam x / (x * (1 + x))) (Set.Ioi 0) :=
    integrableOn_congr_fun (fun _ hx ↦ pullback_neg_degLogOneAdd_div_eq lam hx) measurableSet_Ioi
  rw [← hcongr, ← hjac]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For $\lambda < 1$, $x \mapsto \frac{\log_\lambda(1 + x)}{x(1 + x)}$ is Lebesgue integrable on
$(0, \infty)$. -/
theorem integrableOn_degLogOneAdd_div_Ioi {lam : ℝ} (hlam : lam < 1) :
    IntegrableOn (fun x : ℝ ↦ degLogOneAdd lam x / (x * (1 + x))) (Set.Ioi 0) :=
  integrableOn_degLogOneAdd_div_Ioi_iff.mpr hlam

/-- Substitution identity $\int_0^\infty \frac{\log_\lambda(1 + x)}{x(1 + x)}\,dx =
\int_0^1 \frac{\log_\lambda(1 + \frac{u}{1 - u})}{\frac{u}{1 - u}(1 + \frac{u}{1 - u})}
\frac{1}{(1 - u)^2}\,du$ for $\lambda < 1$, with both integrals Lebesgue integrable. -/
theorem integral_degLogOneAdd_div_Ioi_eq_integral_Ioo_sub {lam : ℝ} (hlam : lam < 1) :
    IntegrableOn
      (fun u : ℝ ↦ (degLogOneAdd lam (u / (1 - u)) / ((u / (1 - u)) * (1 + u / (1 - u)))) *
        (1 / (1 - u) ^ 2))
      (Set.Ioo 0 1) ∧
    (∫ x in Set.Ioi (0 : ℝ), degLogOneAdd lam x / (x * (1 + x))) =
      ∫ u in Set.Ioo (0 : ℝ) 1,
        (degLogOneAdd lam (u / (1 - u)) / ((u / (1 - u)) * (1 + u / (1 - u)))) *
          (1 / (1 - u) ^ 2) := by
  have heq : Set.EqOn (fun u : ℝ ↦ -degLogOneAdd (-lam) (-u) / u)
      (fun u : ℝ ↦ (degLogOneAdd lam (u / (1 - u)) / ((u / (1 - u)) * (1 + u / (1 - u)))) *
        (1 / (1 - u) ^ 2))
      (Set.Ioo 0 1) := fun u hu ↦ by
    dsimp only
    have hu0 : u ≠ 0 := hu.1.ne'
    have h1u : 1 - u ≠ 0 := (sub_pos.mpr hu.2).ne'
    have hdual : -degLogOneAdd (-lam) (-u) = degLogOneAdd lam (u / (1 - u)) := by
      have h := degLogOneAdd_neg_eq (lam := -lam) (t := u) hu.2
      rw [neg_neg] at h
      linarith
    rw [hdual]
    field_simp [hu0, h1u]
    ring
  refine ⟨(integrableOn_neg_degLogOneAdd_div_Ioo (by linarith : -1 < -lam)).congr_fun heq
      measurableSet_Ioo, ?_⟩
  rw [integral_degLogOneAdd_div_Ioi_eq_integral_neg_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo heq

/-- For $\lambda < 1$, the weight-two degenerate polylogarithm at parameter $-\lambda$ and $x = 1$
evaluates to $\mathrm{Li}_{2,-\lambda}(1) = \zeta_{-\lambda}(2)$. -/
theorem degPolylog_two_neg_one_eq_degRiemannZetaReal {lam : ℝ} (hlam : lam < 1) :
    degPolylog 2 (-lam) 1 = degRiemannZetaReal (-lam) 2 :=
  degPolylog_two_one_eq_degRiemannZetaReal_of_gt (by linarith)

/-- Half-line integral representation of $\zeta_{-\lambda}(2)$: for $\lambda < 1$,
$\int_0^\infty \frac{\log_\lambda(1 + x)}{x(1 + x)}\,dx = \zeta_{-\lambda}(2)$. -/
theorem integral_degLogOneAdd_div_Ioi_eq_degRiemannZetaReal {lam : ℝ} (hlam : lam < 1) :
    (∫ x in Set.Ioi (0 : ℝ), degLogOneAdd lam x / (x * (1 + x))) = degRiemannZetaReal (-lam) 2 := by
  rw [integral_degLogOneAdd_div_Ioi_eq_integral_neg_Ioo]
  have hneg : (∫ u in Set.Ioo (0 : ℝ) 1, (-degLogOneAdd (-lam) (-u) / u)) =
      -(∫ u in Set.Ioo (0 : ℝ) 1, degLogOneAdd (-lam) (-u) / u) := by
    simp_rw [neg_div]; rw [integral_neg]
  rw [hneg]
  exact integral_neg_degLogOneAdd_div_Ioo (by linarith)

/-- Half-line integral to degenerate dilogarithm identity: for $\lambda < 1$,
$\int_0^\infty \frac{\log_\lambda(1 + x)}{x(1 + x)}\,dx = \mathrm{Li}_{2,-\lambda}(1)$. -/
theorem integral_degLogOneAdd_div_Ioi_eq_degPolylog {lam : ℝ} (hlam : lam < 1) :
    (∫ x in Set.Ioi (0 : ℝ), degLogOneAdd lam x / (x * (1 + x))) = degPolylog 2 (-lam) 1 :=
  (integral_degLogOneAdd_div_Ioi_eq_degRiemannZetaReal hlam).trans
    (degPolylog_two_neg_one_eq_degRiemannZetaReal hlam).symm

/-- Complex-valued half-line integral representation of $\zeta_{-\lambda}(2)$ for $\lambda < 1$. -/
theorem ofReal_integral_degLogOneAdd_div_Ioi_eq_degRiemannZeta {lam : ℝ} (hlam : lam < 1) :
    ((∫ x in Set.Ioi (0 : ℝ), degLogOneAdd lam x / (x * (1 + x)) : ℝ) : ℂ) =
      degRiemannZeta (-lam) 2 := by
  rw [integral_degLogOneAdd_div_Ioi_eq_degRiemannZetaReal hlam, ofReal_degRiemannZetaReal]
  norm_num

/-- Classical Basel specialization at $\lambda = 0$:
$\int_0^\infty \frac{\log(1 + x)}{x(1 + x)}\,dx = \frac{\pi^2}{6}$. -/
theorem integral_log_one_add_div_Ioi :
    (∫ x in Set.Ioi (0 : ℝ), Real.log (1 + x) / (x * (1 + x))) = Real.pi ^ 2 / 6 := by
  have hC := ofReal_integral_degLogOneAdd_div_Ioi_eq_degRiemannZeta (lam := 0) zero_lt_one
  simp only [degLogOneAdd_zero_left, neg_zero] at hC
  rw [degRiemannZeta_zero_left (by norm_num : 1 < (2 : ℂ).re), riemannZeta_two] at hC
  have hpi : ((Real.pi : ℂ) ^ 2 / 6) = (((Real.pi ^ 2 / 6 : ℝ) : ℂ)) := by push_cast; rfl
  rw [hpi] at hC
  exact Complex.ofReal_injective hC

/-- For $\lambda \ge 1$, $x \mapsto \frac{\log_\lambda(1 + x)}{x(1 + x)}$ is not Lebesgue
integrable on $(0, \infty)$. -/
theorem not_integrableOn_degLogOneAdd_div_Ioi_of_le {lam : ℝ} (hlam : 1 ≤ lam) :
    ¬ IntegrableOn (fun x : ℝ ↦ degLogOneAdd lam x / (x * (1 + x))) (Set.Ioi 0) := by
  rw [integrableOn_degLogOneAdd_div_Ioi_iff]
  linarith

/-- For $\lambda \ge 1$, the series defining $\zeta_{-\lambda}(2)$ is not summable. -/
theorem not_summable_degRiemannZetaReal_two_neg_of_le {lam : ℝ} (hlam : 1 ≤ lam) :
    ¬ Summable (fun n : ℕ ↦
        degPolylogKernel (-lam) (n + 1) / (((n + 1 : ℝ) ^ (2 : ℝ)) * (n.factorial : ℝ))) :=
  not_summable_degRiemannZetaReal_two_of_le (by linarith)

/-- Concrete divergence counterexample at $\lambda = 1$: $\lambda \neq 0$, the half-line integrand
reduces to $\frac{1}{1 + x}$ for all $x > 0$, and both the improper integral on $(0, \infty)$ and
the series for $\zeta_{-1}(2)$ diverge. -/
theorem theorem3_counterexample_one :
    (1 : ℝ) ≠ 0 ∧
    (∀ x > (0 : ℝ), degLogOneAdd 1 x / (x * (1 + x)) = 1 / (1 + x)) ∧
    ¬ IntegrableOn (fun x : ℝ ↦ degLogOneAdd 1 x / (x * (1 + x))) (Set.Ioi 0) ∧
    ¬ Summable (fun n : ℕ ↦
        degPolylogKernel (-1) (n + 1) / (((n + 1 : ℝ) ^ (2 : ℝ)) * (n.factorial : ℝ))) := by
  refine ⟨one_ne_zero, fun x hx ↦ ?_, not_integrableOn_degLogOneAdd_div_Ioi_of_le le_rfl,
    not_summable_degRiemannZetaReal_two_neg_of_le le_rfl⟩
  have hx0 : x ≠ 0 := hx.ne'
  have h1x : 1 + x ≠ 0 := by linarith
  rw [degLogOneAdd_of_ne_zero one_ne_zero x, Real.rpow_one]
  field_simp [hx0, h1x]
  ring

/-- Non-degenerate intended-domain witness at $\lambda = -2$: $\lambda \neq 0$, $\lambda < 1$,
the half-line integrand is Lebesgue integrable on $(0, \infty)$, and both
$\int_0^\infty \frac{\log_{-2}(1 + x)}{x(1 + x)}\,dx$ and $\zeta_2(2)$ evaluate to $3 / 4$. -/
theorem degRiemannZeta_witness_neg_two :
    (-2 : ℝ) ≠ 0 ∧ (-2 : ℝ) < 1 ∧
    IntegrableOn (fun x : ℝ ↦ degLogOneAdd (-2) x / (x * (1 + x))) (Set.Ioi 0) ∧
    degRiemannZetaReal 2 2 = 3 / 4 ∧
    (∫ x in Set.Ioi (0 : ℝ), degLogOneAdd (-2) x / (x * (1 + x))) = 3 / 4 := by
  have hlt : (-2 : ℝ) < 1 := by norm_num
  have hzeta : degRiemannZetaReal 2 2 = 3 / 4 := by
    rw [degRiemannZetaReal_def]
    have hvan : ∀ d : ℕ, degPolylogKernel (2 : ℝ) (d + 3) = 0 := by
      intro d
      induction d with
      | zero =>
        rw [show (0 : ℕ) + 3 = 1 + 2 by rfl, degPolylogKernel_succ_succ]
        norm_num
      | succ d ih =>
        rw [show d + 1 + 3 = (d + 2) + 2 by omega, degPolylogKernel_succ_succ, ih, zero_mul]
    have hfin : (∑' n : ℕ,
          degPolylogKernel 2 (n + 1) / (((n + 1 : ℝ) ^ (2 : ℝ)) * (n.factorial : ℝ))) =
        ∑ n ∈ Finset.range 2,
          degPolylogKernel 2 (n + 1) / (((n + 1 : ℝ) ^ (2 : ℝ)) * (n.factorial : ℝ)) :=
      tsum_eq_sum (s := Finset.range 2) fun n hn ↦ by
        have h2 : 2 ≤ n := not_lt.mp (mt Finset.mem_range.mpr hn)
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h2
        have hk : 2 + d + 1 = d + 3 := by omega
        simp [hk, hvan d]
    rw [hfin, Finset.sum_range_succ, Finset.sum_range_one]
    have hk2 : degPolylogKernel 2 2 = -1 := by
      rw [degPolylogKernel_succ_succ 2 0, degPolylogKernel_one]; norm_num
    simp only [Nat.zero_add, degPolylogKernel_one, Nat.factorial_zero, Nat.reduceAdd, hk2,
      Nat.factorial_one, Real.rpow_two]
    norm_num
  refine ⟨by norm_num, hlt, integrableOn_degLogOneAdd_div_Ioi hlt, hzeta, ?_⟩
  rw [integral_degLogOneAdd_div_Ioi_eq_degRiemannZetaReal hlt, neg_neg, hzeta]

end Papers.arxiv_2308_00901

end
