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

public import PaperLib.Analysis.SpecialFunctions.ComplexPolylog
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.NumberTheory.Harmonic.Defs
public import PaperLib.NumberTheory.Bernoulli.QHyperharmonic.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.Analytic.Binomial

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Foundational Definitions, Degenerate Special Functions, and Binomial Inversion

This module develops the foundational analytic and combinatorial objects of Taekyun Kim and
Dae San Kim, *Higher-order degenerate harmonic numbers related to degenerate Riemann zeta function*
(`arXiv:2308.00901v1`), under standard Lean axioms:

- Division-free polynomial kernels `degLogKernel` and `degPolylogKernel` representing
  $(1)_{n, 1/\lambda}\, \lambda^{n-1}$ and $(-\lambda)^{n-1} (1)_{n, 1/\lambda}$ across all real
  parameters $\lambda \in \mathbb{R}$ without division-by-zero singularities at $\lambda = 0$,
  together with exact $1/\lambda$ falling-factorial identities for $\lambda \neq 0$, binomial and
  multichoose bridges, sign symmetries, continuity, and classical $\lambda = 0$ evaluations.
- Unit-exponent degenerate exponential bridges on `Real.degenerateExp` and the compositional-inverse
  degenerate logarithm `degLogOneAdd` ($\log_\lambda(1 + t)$), its reciprocal duality, Taylor
  expansion on $|t| < 1$, and classical limit $\lim_{\lambda \to 0} \log_\lambda(1+t) = \log(1+t)$.
- The real degenerate polylogarithm `degPolylog` ($\mathrm{Li}_{k,\lambda}(x)$) for all integer
  weights $k \in \mathbb{N}$, defined at $k = 0, 1$ in closed form and recursively by iterated
  integration $\int_0^x \mathrm{Li}_{k+1,\lambda}(u)/u\,du$ for $k + 2$, with full continuity,
  interval integrability, and differentiation API on $(-\infty, 1)$, convergent power series on
  $|x| < 1$, and classical $\lambda = 0$ bridge to `Complex.polylog`.
- Degenerate harmonic numbers `degHarmonic` ($H_{n,\lambda}$), higher-order degenerate harmonic
  numbers `degHarmonicOrder` ($H_{n,\lambda}(\alpha)$), alternating higher-order degenerate and
  classical harmonic numbers `altDegHarmonicOrder` ($\overline{H}_{n,\lambda}(\alpha)$) and
  `altHarmonicOrder` ($\overline{H}_n(\alpha)$), and higher-order degenerate hyperharmonic numbers
  `degHyperharmonicOrder` ($H_{n,\lambda}^{(r)}(\alpha)$) and `degHyperharmonic`
  ($H_{n,\lambda}^{(r)}$), with step recurrences, exact $1/\lambda$ formulas, $\lambda = 0$
  specializations, and $\lambda \to 0$ limit theorems.
- Classical harmonic generating series, the discrepancy witness between $H_0 = 1$ and the
  Conway--Guy hyperharmonic formula, and binomial inversion over arbitrary additive commutative
  groups and commutative rings.

## Main declarations

- `Papers.arxiv_2308_00901.degLogKernel`, `Papers.arxiv_2308_00901.degPolylogKernel`:
  division-free degenerate logarithm and polylogarithm kernels.
- `Papers.arxiv_2308_00901.degLogOneAdd`: degenerate logarithm $\log_\lambda(1 + t)$.
- `Papers.arxiv_2308_00901.degPolylog`: degenerate polylogarithm $\mathrm{Li}_{k,\lambda}(x)$.
- `Papers.arxiv_2308_00901.degHarmonic`, `Papers.arxiv_2308_00901.degHarmonicOrder`,
  `Papers.arxiv_2308_00901.altDegHarmonicOrder`, `Papers.arxiv_2308_00901.altHarmonicOrder`,
  `Papers.arxiv_2308_00901.degHyperharmonicOrder`, `Papers.arxiv_2308_00901.degHyperharmonic`:
  degenerate and higher-order harmonic and hyperharmonic sequences.
- `Papers.arxiv_2308_00901.hasSum_harmonic_mul_pow`: generating series
  $\sum_{n=1}^\infty H_n t^n = -\log(1 - t)/(1 - t)$ on $|t| < 1$.
- `Papers.arxiv_2308_00901.binomial_inversion_le_iff`,
  `Papers.arxiv_2308_00901.binomial_inversion_iff`,
  `Papers.arxiv_2308_00901.binomial_inversion_ring_le_iff`,
  `Papers.arxiv_2308_00901.binomial_inversion_ring_iff`: binomial inversion theorem.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.00901v1`):

- Equations (1)--(2) and line 89 ($e_\lambda^x(t)$, $(x)_{n,\lambda}$, $\lim_{\lambda \to 0}
  e_\lambda(t) = e^t$): `hasSum_degenerateExp_one`, `tsum_degenerateExp_one`,
  `tendsto_degenerateExp_one_zero` (built on `Real.degenerateExp` and `degenerateDescFactorial`).
- Equation (3), line 85, and line 89 ($\log_\lambda(1 + t)$, compositional inverse of $e_\lambda$,
  and $\lim_{\lambda \to 0} \log_\lambda(1 + t) = \log(1 + t)$): `degLogKernel`, `degLogOneAdd`,
  `degLogOneAdd_degenerateExp_sub_one`, `degenerateExp_degLogOneAdd`, `degLogOneAdd_neg_eq`,
  `degLogOneAdd_eq_neg_degLogOneAdd_div`, `hasSum_degLogOneAdd`, `hasSum_degLogOneAdd_of_ne_zero`,
  `degLogOneAdd_eq_tsum`, `degLogOneAdd_eq_tsum_of_ne_zero`, `tendsto_degLogOneAdd_zero`.
- Equations (4)--(5) and (8)--(9) (classical harmonic and hyperharmonic recalls):
  `hasSum_harmonic_mul_pow`, `tsum_harmonic_mul_pow`,
  `hyperharmonic_eq_choose_self_mul_sub_harmonic`, `harmonic_zero_one_contradicts_hyperharmonic`.
- Equations (6)--(7) and line 106 ($\mathrm{Li}_s(z)$, $\mathrm{Li}_{k,\lambda}(x)$, and
  $\mathrm{Li}_{1,\lambda}(x) = -\log_\lambda(1 - x)$): `degPolylogKernel`, `degPolylog`,
  `degPolylog_one_left`, `hasSum_degPolylog`, `hasSum_degPolylog_of_ne_zero`,
  `degPolylog_eq_tsum`, `degPolylog_eq_tsum_of_ne_zero`, `continuousOn_degPolylog`,
  `continuousOn_degPolylog_div`, `intervalIntegrable_degPolylog_div`,
  `hasDerivAt_degPolylog_succ`, `hasDerivAt_degPolylog_succ_succ`, `degPolylog_zero_eq_re_polylog`.
- Equations (10)--(11), (22), (31), (37), and lines 119, 214, 289: `degHarmonic`,
  `degHarmonicOrder`, `altDegHarmonicOrder`, `altHarmonicOrder`, `degHyperharmonicOrder`,
  `degHyperharmonic`, and their `_eq_of_ne_zero`, $\lambda = 0$, and `tendsto_*_zero` theorems.
- Theorem 1 (lines 129--134, binomial inversion): `binomial_inversion_le_iff`,
  `binomial_inversion_iff`, `binomial_inversion_ring_le_iff`, `binomial_inversion_ring_iff`.

## Formalization Notes

- Equation (4) (line 92) states $H_0 = 1$, whereas Equation (9) (line 113) states
  $H_n^{(r)} = \binom{n + r - 1}{n}(H_{n + r - 1} - H_{r - 1})$ for $r \ge 1$. At $r = 1$, $n = 1$,
  $H_1^{(1)} = 1$ contradicts $\binom{1}{1}(H_1 - H_0) = 0$ if $H_0 = 1$
  (`harmonic_zero_one_contradicts_hyperharmonic`), while the standard convention $H_0 = 0$
  (`harmonic 0 = 0`, matching $H_{0,\lambda} = 0$ in Equations (10), (22), (31), (37)) makes
  Equation (9) hold unconditionally (`hyperharmonic_eq_choose_self_mul_sub_harmonic`).
-/

public section

open Filter Finset MeasureTheory
open scoped Topology Interval

namespace Harmonic
export PaperLib.Harmonic (hyperharmonic)
end Harmonic

namespace Papers.arxiv_2308_00901

/-! ### 1. Division-Free Degenerate Kernels and Exact `1 / λ` Bridges -/

/-- The division-free degenerate logarithm kernel
$(\lambda - 1)_{n - 1, 1} = \prod_{j = 0}^{n - 2} (\lambda - 1 - j)$, which equals
$(1)_{n, 1/\lambda}\, \lambda^{n - 1}$ for all $\lambda \neq 0$ and $n \ge 1$ and extends
polynomially across $\lambda = 0$. -/
def degLogKernel (lam : ℝ) (n : ℕ) : ℝ :=
  degenerateDescFactorial 1 (lam - 1) (n - 1)

/-- The division-free degenerate polylogarithm kernel
$(1 - \lambda)_{n - 1, -1} = \prod_{j = 0}^{n - 2} (1 - \lambda + j)$, which equals
$(-\lambda)^{n - 1} (1)_{n, 1/\lambda}$ for all $\lambda \neq 0$ and $n \ge 1$ and extends
polynomially across $\lambda = 0$. -/
def degPolylogKernel (lam : ℝ) (n : ℕ) : ℝ :=
  degenerateDescFactorial (-1) (1 - lam) (n - 1)

/-- Unfolding identity for `degLogKernel`. -/
theorem degLogKernel_def (lam : ℝ) (n : ℕ) :
    degLogKernel lam n = degenerateDescFactorial 1 (lam - 1) (n - 1) := by rfl

/-- Unfolding identity for `degPolylogKernel`. -/
theorem degPolylogKernel_def (lam : ℝ) (n : ℕ) :
    degPolylogKernel lam n = degenerateDescFactorial (-1) (1 - lam) (n - 1) := by rfl

/-- Evaluation of `degLogKernel` at $n = 1$. -/
@[simp, grind =] theorem degLogKernel_one (lam : ℝ) : degLogKernel lam 1 = 1 := by
  simp [degLogKernel_def]

/-- Evaluation of `degPolylogKernel` at $n = 1$. -/
@[simp, grind =] theorem degPolylogKernel_one (lam : ℝ) : degPolylogKernel lam 1 = 1 := by
  simp [degPolylogKernel_def]

/-- Step recurrence `degLogKernel lam (n + 2) = degLogKernel lam (n + 1) * (lam - (n + 1))`. -/
theorem degLogKernel_succ_succ (lam : ℝ) (n : ℕ) :
    degLogKernel lam (n + 2) = degLogKernel lam (n + 1) * (lam - (n + 1 : ℝ)) := by
  change degenerateDescFactorial 1 (lam - 1) (n + 1) =
    degenerateDescFactorial 1 (lam - 1) n * (lam - (n + 1 : ℝ))
  rw [degenerateDescFactorial_succ]; ring

/-- Step recurrence for `degPolylogKernel`:
`degPolylogKernel lam (n + 2) = degPolylogKernel lam (n + 1) * ((n + 1) - lam)`. -/
theorem degPolylogKernel_succ_succ (lam : ℝ) (n : ℕ) :
    degPolylogKernel lam (n + 2) = degPolylogKernel lam (n + 1) * ((n + 1 : ℝ) - lam) := by
  change degenerateDescFactorial (-1) (1 - lam) (n + 1) =
    degenerateDescFactorial (-1) (1 - lam) n * ((n + 1 : ℝ) - lam)
  rw [degenerateDescFactorial_succ]; ring

/-- For $\lambda \neq 0$ and $n \ge 1$, `degLogKernel lam n` coincides with
$(1)_{n, 1/\lambda}\, \lambda^{n - 1}$. -/
theorem degLogKernel_eq_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    degLogKernel lam n = degenerateDescFactorial (1 / lam) 1 n * lam ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 1 = m + 2 from rfl, degLogKernel_succ_succ, ih, Nat.add_sub_cancel,
      show m + 2 - 1 = m + 1 from rfl, degenerateDescFactorial_succ (1 / lam) 1 (m + 1), pow_succ]
    have hstep : (1 - ((m + 1 : ℕ) : ℝ) * (1 / lam)) * lam = lam - (m + 1 : ℝ) := by
      push_cast; field_simp [hlam]
    linear_combination -degenerateDescFactorial (1 / lam) 1 (m + 1) * lam ^ m * hstep

/-- For $\lambda \neq 0$ and $n \ge 1$, `degPolylogKernel lam n` coincides with
$(-\lambda)^{n - 1} (1)_{n, 1/\lambda}$. -/
theorem degPolylogKernel_eq_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    degPolylogKernel lam n = (-lam) ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show m + 1 + 1 = m + 2 from rfl, degPolylogKernel_succ_succ, ih, Nat.add_sub_cancel,
      show m + 2 - 1 = m + 1 from rfl, degenerateDescFactorial_succ (1 / lam) 1 (m + 1), pow_succ]
    have hstep : (-lam) * (1 - ((m + 1 : ℕ) : ℝ) * (1 / lam)) = (m + 1 : ℝ) - lam := by
      push_cast; field_simp [hlam]; ring
    linear_combination -(-lam) ^ m * degenerateDescFactorial (1 / lam) 1 (m + 1) * hstep

/-- For $\lambda \neq 0$ and $n \ge 1$, `degLogKernel (-lam) n` equals
$(1)_{n, -1/\lambda}\, (-\lambda)^{n - 1}$. -/
theorem degLogKernel_neg_eq_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    degLogKernel (-lam) n = degenerateDescFactorial (-1 / lam) 1 n * (-lam) ^ (n - 1) := by
  simpa [neg_div] using degLogKernel_eq_of_ne_zero (neg_ne_zero.mpr hlam) hn

/-- For $\lambda \neq 0$ and $n \ge 1$, `degPolylogKernel (-lam) n` equals
$\lambda^{n - 1} (1)_{n, -1/\lambda}$. -/
theorem degPolylogKernel_neg_eq_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    degPolylogKernel (-lam) n = lam ^ (n - 1) * degenerateDescFactorial (-1 / lam) 1 n := by
  simpa [neg_div] using degPolylogKernel_eq_of_ne_zero (neg_ne_zero.mpr hlam) hn

/-- Sign reflection relating `degLogKernel` and `degPolylogKernel`: for all $\lambda \in \mathbb{R}$
and $n \ge 1$, `degLogKernel lam n = (-1) ^ (n - 1) * degPolylogKernel lam n`. -/
theorem degLogKernel_eq_neg_one_pow_mul_degPolylogKernel (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    degLogKernel lam n = (-1 : ℝ) ^ (n - 1) * degPolylogKernel lam n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [degLogKernel_def, degPolylogKernel_def, Nat.add_sub_cancel]
  rw [pow_mul_degenerateDescFactorial]; congr 1 <;> ring

/-- Sign reflection relating `degPolylogKernel` and `degLogKernel`: for all $\lambda \in \mathbb{R}$
and $n \ge 1$, `degPolylogKernel lam n = (-1) ^ (n - 1) * degLogKernel lam n`. -/
theorem degPolylogKernel_eq_neg_one_pow_mul_degLogKernel (lam : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    degPolylogKernel lam n = (-1 : ℝ) ^ (n - 1) * degLogKernel lam n := by
  rw [degLogKernel_eq_neg_one_pow_mul_degPolylogKernel lam hn, ← mul_assoc, ← mul_pow]; norm_num

private lemma eval_ascPochhammer_eq_degenerateDescFactorial (x : ℝ) (n : ℕ) :
    (ascPochhammer ℝ n).eval x = degenerateDescFactorial (-1) x n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, ih, degenerateDescFactorial_succ,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]; ring

/-- Multichoose bridge: `degPolylogKernel lam (n + 1) / n! = Ring.multichoose (1 - lam) n`. -/
theorem degPolylogKernel_div_factorial_eq_multichoose (lam : ℝ) (n : ℕ) :
    degPolylogKernel lam (n + 1) / (n.factorial : ℝ) = Ring.multichoose (1 - lam) n := by
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [div_eq_iff hn, mul_comm]
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 - lam) n
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval,
    eval_ascPochhammer_eq_degenerateDescFactorial] at h
  exact h.symm

/-- Polynomial identity $\lambda \cdot \mathrm{degLogKernel}(\lambda, n + 1) = (\lambda)_{n + 1, 1}$
valid for all $\lambda \in \mathbb{R}$. -/
theorem mul_degLogKernel_succ (lam : ℝ) (n : ℕ) :
    lam * degLogKernel lam (n + 1) = degenerateDescFactorial 1 lam (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degLogKernel_succ_succ, ← mul_assoc, ih, degenerateDescFactorial_succ 1 lam (n + 1)]
    push_cast; ring

/-- Generalized binomial bridge: for $\lambda \neq 0$,
`degLogKernel lam (n + 1) / (n + 1)! = Ring.choose lam (n + 1) / lam`. -/
theorem degLogKernel_div_factorial_eq_choose {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    degLogKernel lam (n + 1) / ((n + 1).factorial : ℝ) = Ring.choose lam (n + 1) / lam := by
  have hn : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have hch : ((n + 1).factorial : ℝ) * Ring.choose lam (n + 1) =
      degenerateDescFactorial 1 lam (n + 1) := by
    rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose,
      degenerateDescFactorial_one_left]
    have hsm : ∀ k : ℕ, (descPochhammer ℤ k).smeval lam = (descPochhammer ℝ k).eval lam :=
      fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
          Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
          Polynomial.smeval_natCast]; simp
    exact hsm (n + 1)
  rw [div_eq_div_iff hn hlam, mul_comm (degLogKernel lam (n + 1)) lam, mul_degLogKernel_succ,
    mul_comm (Ring.choose lam (n + 1)), hch]

/-- At $\lambda = 0$, `degPolylogKernel 0 (n + 1) = n!`. -/
@[simp, grind =] theorem degPolylogKernel_zero_succ (n : ℕ) :
    degPolylogKernel 0 (n + 1) = (n.factorial : ℝ) := by
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h := degPolylogKernel_div_factorial_eq_multichoose 0 n
  rwa [sub_zero, Ring.multichoose_one, div_eq_iff hn, one_mul] at h

/-- At $\lambda = 0$, `degLogKernel 0 (n + 1) = (-1)^n * n!`. -/
@[simp, grind =] theorem degLogKernel_zero_succ (n : ℕ) :
    degLogKernel 0 (n + 1) = (-1 : ℝ) ^ n * (n.factorial : ℝ) := by
  rw [degLogKernel_eq_neg_one_pow_mul_degPolylogKernel 0 (by omega : 1 ≤ n + 1),
    Nat.add_sub_cancel, degPolylogKernel_zero_succ]

private lemma continuous_degenerateDescFactorial_arg (c : ℝ) {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ m : ℕ, Continuous fun lam : ℝ ↦ degenerateDescFactorial c (f lam) m
  | 0 => by simp [continuous_const]
  | m + 1 => by
    simp_rw [degenerateDescFactorial_succ]
    exact (continuous_degenerateDescFactorial_arg c hf m).mul (hf.sub continuous_const)

/-- Continuity of $\lambda \mapsto \mathrm{degLogKernel}(\lambda, n)$ on $\mathbb{R}$. -/
theorem continuous_degLogKernel (n : ℕ) : Continuous fun lam : ℝ ↦ degLogKernel lam n :=
  continuous_degenerateDescFactorial_arg 1 (by fun_prop) (n - 1)

/-- Continuity of $\lambda \mapsto \mathrm{degPolylogKernel}(\lambda, n)$ on $\mathbb{R}$. -/
theorem continuous_degPolylogKernel (n : ℕ) : Continuous fun lam : ℝ ↦ degPolylogKernel lam n :=
  continuous_degenerateDescFactorial_arg (-1) (by fun_prop) (n - 1)

/-! ### 2. Degenerate Exponential Recalls and Degenerate Logarithm `degLogOneAdd` -/

/-- Taylor series of the unit-exponent degenerate exponential
$e_\lambda(t) = e_\lambda^1(t) = \sum_{n=0}^\infty (1)_{n,\lambda} \frac{t^n}{n!}$ on
$|\lambda t| < 1$. -/
theorem hasSum_degenerateExp_one {lam t : ℝ} (h : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ degenerateDescFactorial lam 1 n * (t ^ n / (n.factorial : ℝ)))
      (Real.degenerateExp lam 1 t) := Real.hasSum_degenerateExp h

/-- Series identity $e_\lambda(t) = \sum_{n=0}^\infty (1)_{n,\lambda} \frac{t^n}{n!}$ on
$|\lambda t| < 1$. -/
theorem tsum_degenerateExp_one {lam t : ℝ} (h : |lam * t| < 1) :
    Real.degenerateExp lam 1 t =
      ∑' n : ℕ, degenerateDescFactorial lam 1 n * (t ^ n / (n.factorial : ℝ)) :=
  Real.tsum_degenerateExp h

/-- Classical limit $\lim_{\lambda \to 0} e_\lambda(t) = e^t$ for all $t \in \mathbb{R}$. -/
theorem tendsto_degenerateExp_one_zero (t : ℝ) :
    Tendsto (fun lam : ℝ ↦ Real.degenerateExp lam 1 t) (𝓝 0) (𝓝 (Real.exp t)) := by
  simpa only [one_mul] using Real.tendsto_degenerateExp_zero 1 t

/-- The degenerate logarithm $\log_\lambda(1 + t)$, defined by $((1 + t)^\lambda - 1) / \lambda$
for $\lambda \neq 0$ and continuously extended by $\log(1 + t)$ at $\lambda = 0$. -/
noncomputable def degLogOneAdd (lam t : ℝ) : ℝ :=
  if lam = 0 then Real.log (1 + t) else ((1 + t) ^ lam - 1) / lam

/-- Unfolding identity for `degLogOneAdd`. -/
theorem degLogOneAdd_def (lam t : ℝ) :
    degLogOneAdd lam t = if lam = 0 then Real.log (1 + t) else ((1 + t) ^ lam - 1) / lam := by rfl

/-- At $\lambda = 0$, $\log_0(1 + t) = \log(1 + t)$. -/
@[simp, grind =] theorem degLogOneAdd_zero_left (t : ℝ) : degLogOneAdd 0 t = Real.log (1 + t) := by
  simp [degLogOneAdd_def]

/-- At $t = 0$, $\log_\lambda(1 + 0) = 0$ for all $\lambda \in \mathbb{R}$. -/
@[simp, grind =] theorem degLogOneAdd_zero_right (lam : ℝ) : degLogOneAdd lam 0 = 0 := by
  by_cases h : lam = 0 <;> simp [degLogOneAdd_def, h]

/-- Closed form $\log_\lambda(1 + t) = ((1 + t)^\lambda - 1) / \lambda$ when $\lambda \neq 0$. -/
theorem degLogOneAdd_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    degLogOneAdd lam t = ((1 + t) ^ lam - 1) / lam := by simp [degLogOneAdd_def, hlam]

/-- Left compositional-inverse identity $\log_\lambda(e_\lambda(t) - 1) = t$ on
$1 + \lambda t > 0$. -/
theorem degLogOneAdd_degenerateExp_sub_one (lam t : ℝ) (ht : 0 < 1 + lam * t) :
    degLogOneAdd lam (Real.degenerateExp lam 1 t - 1) = t := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  · rw [degLogOneAdd_of_ne_zero hlam, Real.degenerateExp_of_ne_zero hlam, add_sub_cancel,
      ← Real.rpow_mul ht.le, one_div_mul_cancel hlam, Real.rpow_one]
    field_simp [hlam]; ring

/-- Right compositional-inverse identity $e_\lambda(\log_\lambda(1 + t)) = 1 + t$ on $t > -1$. -/
theorem degenerateExp_degLogOneAdd (lam : ℝ) {t : ℝ} (ht : -1 < t) :
    Real.degenerateExp lam 1 (degLogOneAdd lam t) = 1 + t := by
  have hpos : 0 < 1 + t := by linarith
  by_cases hlam : lam = 0
  · subst hlam; simp [Real.exp_log hpos]
  · rw [degLogOneAdd_of_ne_zero hlam, Real.degenerateExp_of_ne_zero hlam,
      mul_div_cancel₀ _ hlam, add_sub_cancel, ← Real.rpow_mul hpos.le,
      mul_one_div_cancel hlam, Real.rpow_one]

/-- Reciprocal duality $\log_\lambda(1 - t) = -\log_{-\lambda}(t / (1 - t))$ for $t < 1$. -/
theorem degLogOneAdd_neg_eq {lam t : ℝ} (ht : t < 1) :
    degLogOneAdd lam (-t) = -degLogOneAdd (-lam) (t / (1 - t)) := by
  have hpos : 0 < 1 - t := sub_pos.mpr ht
  have h1 : 1 + t / (1 - t) = (1 - t)⁻¹ := by field_simp [hpos.ne']; ring
  by_cases hlam : lam = 0
  · subst hlam; simp [← sub_eq_add_neg, h1, Real.log_inv]
  · rw [degLogOneAdd_of_ne_zero hlam, degLogOneAdd_of_ne_zero (neg_ne_zero.mpr hlam),
      ← sub_eq_add_neg, h1, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le, neg_neg]
    ring

/-- Reciprocal duality $\log_\lambda(1 + x) = -\log_{-\lambda}(-x / (1 + x))$ for $x > -1$. -/
theorem degLogOneAdd_eq_neg_degLogOneAdd_div {lam x : ℝ} (hx : -1 < x) :
    degLogOneAdd lam x = -degLogOneAdd (-lam) (-x / (1 + x)) := by
  simpa [sub_neg_eq_add] using degLogOneAdd_neg_eq (lam := lam) (t := -x) (by linarith)

/-- Convergent power series
$\sum_{n=0}^\infty \frac{\mathrm{degLogKernel}(\lambda, n + 1)}{(n + 1)!} t^{n + 1}
= \log_\lambda(1 + t)$ for $|t| < 1$ and all $\lambda \in \mathbb{R}$. -/
theorem hasSum_degLogOneAdd (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ degLogKernel lam (n + 1) / ((n + 1).factorial : ℝ) * t ^ (n + 1))
      (degLogOneAdd lam t) := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [degLogOneAdd_zero_left]
    have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one (x := -t) (by simpa using ht)).neg
    rw [neg_neg, sub_neg_eq_add] at hlog
    refine hlog.congr_fun fun n ↦ ?_
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    have hpow : (-t) ^ (n + 1) = -((-1 : ℝ) ^ n * t ^ (n + 1)) := by
      rw [neg_eq_neg_one_mul t, mul_pow, pow_succ]; ring
    have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    rw [degLogKernel_zero_succ, Nat.factorial_succ, hpow]
    push_cast
    calc
      (-1 : ℝ) ^ n * (n.factorial : ℝ) / (((n : ℝ) + 1) * (n.factorial : ℝ)) * t ^ (n + 1)
        = (-1 : ℝ) ^ n * t ^ (n + 1) / ((n : ℝ) + 1) := by field_simp [hn, hn1]
      _ = (-1 : ℝ) ^ n * ((-1 : ℝ) ^ n * (t ^ (n + 1) / ((n : ℝ) + 1))) * (-1 : ℝ) ^ n := by
          linear_combination -((-1 : ℝ) ^ n * t ^ (n + 1) / ((n : ℝ) + 1)) * h1
      _ = -(-((-1 : ℝ) ^ n * t ^ (n + 1)) / ((n : ℝ) + 1)) := by
          linear_combination ((-1 : ℝ) ^ n * (t ^ (n + 1) / ((n : ℝ) + 1))) * h1
  · rw [degLogOneAdd_of_ne_zero hlam]
    have hmem : t ∈ Metric.eball (0 : ℝ) 1 := by
      rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one,
        Real.norm_eq_abs]
    have hbin : HasSum (fun n : ℕ ↦ Ring.choose lam n * t ^ n) ((1 + t) ^ lam) := by
      simpa [binomialSeries, FormalMultilinearSeries.coeff_ofScalars, mul_comm] using
        (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := lam)).hasSum hmem
    have hshift : HasSum (fun n : ℕ ↦ Ring.choose lam (n + 1) * t ^ (n + 1))
        ((1 + t) ^ lam - 1) := by
      simpa [Finset.sum_range_one, Ring.choose_zero_right] using (hasSum_nat_add_iff' 1).mpr hbin
    refine (hshift.div_const lam).congr_fun fun n ↦ ?_
    rw [degLogKernel_div_factorial_eq_choose hlam n]; ring

/-- Convergent power series
$\sum_{n=0}^\infty \frac{(1)_{n+1, 1/\lambda} \lambda^n}{(n + 1)!} t^{n + 1} = \log_\lambda(1 + t)$
for $\lambda \neq 0$ and $|t| < 1$. -/
theorem hasSum_degLogOneAdd_of_ne_zero {lam t : ℝ} (hlam : lam ≠ 0) (ht : |t| < 1) :
    HasSum
      (fun n : ℕ ↦
        degenerateDescFactorial (1 / lam) 1 (n + 1) * lam ^ n / ((n + 1).factorial : ℝ) *
          t ^ (n + 1))
      (degLogOneAdd lam t) :=
  (hasSum_degLogOneAdd lam ht).congr_fun fun n ↦ by
    have h1 : 1 ≤ n + 1 := by omega
    rw [degLogKernel_eq_of_ne_zero hlam h1, Nat.add_sub_cancel]

/-- `tsum` expansion of $\log_\lambda(1 + t)$ on $|t| < 1$ using `degLogKernel`. -/
theorem degLogOneAdd_eq_tsum (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    degLogOneAdd lam t =
      ∑' n : ℕ, degLogKernel lam (n + 1) / ((n + 1).factorial : ℝ) * t ^ (n + 1) :=
  (hasSum_degLogOneAdd lam ht).tsum_eq.symm

/-- `tsum` expansion of $\log_\lambda(1 + t)$ on $|t| < 1$ for $\lambda \neq 0$. -/
theorem degLogOneAdd_eq_tsum_of_ne_zero {lam t : ℝ} (hlam : lam ≠ 0) (ht : |t| < 1) :
    degLogOneAdd lam t =
      ∑' n : ℕ,
        degenerateDescFactorial (1 / lam) 1 (n + 1) * lam ^ n / ((n + 1).factorial : ℝ) *
          t ^ (n + 1) :=
  (hasSum_degLogOneAdd_of_ne_zero hlam ht).tsum_eq.symm

/-- Classical limit $\lim_{\lambda \to 0} \log_\lambda(1 + t) = \log(1 + t)$ for all $t > -1$. -/
theorem tendsto_degLogOneAdd_zero {t : ℝ} (ht : -1 < t) :
    Tendsto (fun lam : ℝ ↦ degLogOneAdd lam t) (𝓝 0) (𝓝 (Real.log (1 + t))) := by
  have hpos : 0 < 1 + t := by linarith
  have hderiv : HasDerivAt (fun lam : ℝ ↦ (1 + t) ^ lam) (Real.log (1 + t)) 0 := by
    simpa using (Real.hasStrictDerivAt_const_rpow hpos 0).hasDerivAt
  have hwithin :
      Tendsto (fun lam : ℝ ↦ degLogOneAdd lam t) (𝓝[≠] 0) (𝓝 (Real.log (1 + t))) := by
    refine hderiv.tendsto_slope_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hne
    simp [degLogOneAdd_of_ne_zero hne, div_eq_inv_mul]
  rw [← nhdsNE_sup_pure (0 : ℝ)]
  exact hwithin.sup (by
    simpa [degLogOneAdd_zero_left] using tendsto_pure_nhds (fun lam : ℝ ↦ degLogOneAdd lam t) 0)

/-! ### 3. Degenerate Polylogarithm `degPolylog` -/

/-- The real degenerate polylogarithm $\mathrm{Li}_{k,\lambda}(x)$ for integer weights
$k \in \mathbb{N}$, defined in closed form at weights $k = 0$ and $k = 1$ and recursively by
$\mathrm{Li}_{k + 2, \lambda}(x) = \int_0^x \frac{\mathrm{Li}_{k + 1, \lambda}(u)}{u}\,du$. -/
noncomputable def degPolylog : ℕ → ℝ → ℝ → ℝ
  | 0, lam, x => if lam = 0 then x / (1 - x) else x * (1 - x) ^ (lam - 1)
  | 1, lam, x => -degLogOneAdd lam (-x)
  | k + 2, lam, x => ∫ u in (0 : ℝ)..x, degPolylog (k + 1) lam u / u

/-- Structural unfolding identity for `degPolylog`. -/
theorem degPolylog_def (k : ℕ) (lam x : ℝ) :
    degPolylog k lam x =
      match k with
      | 0 => if lam = 0 then x / (1 - x) else x * (1 - x) ^ (lam - 1)
      | 1 => -degLogOneAdd lam (-x)
      | k + 2 => ∫ u in (0 : ℝ)..x, degPolylog (k + 1) lam u / u := by
  rcases k with _ | _ | k <;> rfl

/-- Weight-zero evaluation of `degPolylog`. -/
theorem degPolylog_zero_left (lam x : ℝ) :
    degPolylog 0 lam x = if lam = 0 then x / (1 - x) else x * (1 - x) ^ (lam - 1) := by rfl

/-- Weight-one identity $\mathrm{Li}_{1,\lambda}(x) = -\log_\lambda(1 - x)$. -/
@[simp, grind =] theorem degPolylog_one_left (lam x : ℝ) :
    degPolylog 1 lam x = -degLogOneAdd lam (-x) := by rfl

/-- Recursive integral step
$\mathrm{Li}_{k + 2, \lambda}(x) = \int_0^x \frac{\mathrm{Li}_{k + 1, \lambda}(u)}{u}\,du$. -/
theorem degPolylog_succ_succ (k : ℕ) (lam x : ℝ) :
    degPolylog (k + 2) lam x = ∫ u in (0 : ℝ)..x, degPolylog (k + 1) lam u / u := by rfl

/-- Every degenerate polylogarithm vanishes at $x = 0$. -/
@[simp, grind =] theorem degPolylog_zero_right (k : ℕ) (lam : ℝ) : degPolylog k lam 0 = 0 := by
  rcases k with _ | _ | k
  · by_cases h : lam = 0 <;> simp [degPolylog_zero_left, h]
  · simp
  · simp [degPolylog_succ_succ]

private lemma continuousOn_div_removable_of_hasDerivAt {F G : ℝ → ℝ} (hF0 : F 0 = 0)
    (hderiv : ∀ x < 1, HasDerivAt F (G x) x) :
    ContinuousOn F (Set.Iio 1) ∧
      ContinuousOn (fun u : ℝ ↦ if u = 0 then G 0 else F u / u) (Set.Iio 1) := by
  refine ⟨fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt,
    fun x hx ↦ ContinuousAt.continuousWithinAt ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    change Tendsto (fun u : ℝ ↦ if u = 0 then G 0 else F u / u) (𝓝 0)
      (𝓝 (if (0 : ℝ) = 0 then G 0 else F 0 / 0))
    rw [← nhdsNE_sup_pure (0 : ℝ)]
    refine Tendsto.sup ?_ (tendsto_pure_nhds _ 0)
    simp only [↓reduceIte]
    refine (hderiv 0 zero_lt_one).tendsto_slope_zero.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u (hu0 : u ≠ 0)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu0]; simp [hF0, div_eq_inv_mul]
  · refine (((hderiv x hx).continuousAt.div continuousAt_id hx0).congr ?_)
    filter_upwards [isOpen_compl_singleton.mem_nhds hx0] with u (hu0 : u ≠ 0)
    exact (ite_eq_right_iff.mpr fun h ↦ absurd h hu0).symm

private lemma intervalIntegrable_and_hasDerivAt_of_continuousOn_div (f : ℝ → ℝ) {G : ℝ → ℝ}
    (hG : ContinuousOn G (Set.Iio 1)) (hEq : ∀ u ≠ 0, G u = f u / u) :
    (∀ {a b : ℝ}, a < 1 → b < 1 → IntervalIntegrable (fun u ↦ f u / u) volume a b) ∧
    (∀ {x : ℝ}, x < 1 → HasDerivAt (fun x ↦ ∫ u in (0 : ℝ)..x, f u / u) (G x) x) := by
  have hae : G =ᵐ[volume] fun u ↦ f u / u := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu using hEq u hu
  have hintG : ∀ {a b : ℝ}, a < 1 → b < 1 → IntervalIntegrable G volume a b := fun {a b} ha hb ↦
    (hG.mono fun (_ : ℝ) (hu : _ ∈ Set.uIcc a b) ↦
      lt_of_le_of_lt hu.2 (max_lt ha hb)).intervalIntegrable
  have hint_eq : (fun x ↦ ∫ u in (0 : ℝ)..x, f u / u) = fun x ↦ ∫ u in (0 : ℝ)..x, G u :=
    funext fun _ ↦ intervalIntegral.integral_congr_ae (hae.symm.mono fun _ hu _ ↦ hu)
  refine ⟨fun ha hb ↦ (hintG ha hb).congr_ae (ae_restrict_of_ae hae), fun {x} hx ↦ ?_⟩
  rw [hint_eq]
  exact intervalIntegral.integral_hasDerivAt_right (hintG zero_lt_one hx)
    (hG.stronglyMeasurableAtFilter isOpen_Iio x hx) (hG.continuousAt (isOpen_Iio.mem_nhds hx))

private lemma degPolylog_zero_regularity (lam : ℝ) :
    ContinuousOn (degPolylog 0 lam) (Set.Iio 1) ∧
    ContinuousOn (fun u : ℝ ↦ if u = 0 then (1 : ℝ) else degPolylog 0 lam u / u) (Set.Iio 1) ∧
    (∀ {x : ℝ}, x < 1 →
      HasDerivAt (degPolylog 1 lam) (if x = 0 then (1 : ℝ) else degPolylog 0 lam x / x) x) := by
  by_cases hlam : lam = 0
  · subst hlam
    have h0_eq : degPolylog 0 0 = fun u : ℝ ↦ u / (1 - u) := funext fun _ ↦ by
      simp [degPolylog_zero_left]
    have h0 : ContinuousOn (degPolylog 0 0) (Set.Iio 1) := h0_eq ▸
      continuousOn_id.div (continuousOn_const.sub continuousOn_id)
        fun _ hu ↦ sub_ne_zero.mpr (ne_of_gt hu)
    have hdiv_eq : (fun u : ℝ ↦ if u = 0 then (1 : ℝ) else degPolylog 0 0 u / u) =
        fun u : ℝ ↦ 1 / (1 - u) := funext fun u ↦ by
      by_cases hu : u = 0
      · subst hu; simp
      · simp only [degPolylog_zero_left, ↓reduceIte, hu]; rw [div_right_comm, div_self hu]
    have hdiv : ContinuousOn (fun u : ℝ ↦ if u = 0 then (1 : ℝ) else degPolylog 0 0 u / u)
        (Set.Iio 1) := hdiv_eq ▸
      continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        fun _ hu ↦ sub_ne_zero.mpr (ne_of_gt hu)
    refine ⟨h0, hdiv, fun {x} hx ↦ ?_⟩
    have hd : HasDerivAt (fun u : ℝ ↦ -Real.log (1 + (-u))) (1 / (1 - x)) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) + (-u)) (-1) x := by
        simpa using (hasDerivAt_id x).neg.const_add (1 : ℝ)
      exact (h1.log (by linarith)).neg.congr_deriv (by ring)
    have hfun : degPolylog 1 0 = fun u : ℝ ↦ -Real.log (1 + (-u)) := funext fun _ ↦ by
      simp [degPolylog_one_left]
    rw [congrFun hdiv_eq x, hfun]; exact hd
  · have hrpow_cont : ContinuousOn (fun u : ℝ ↦ (1 - u) ^ (lam - 1)) (Set.Iio 1) :=
      (continuousOn_const.sub continuousOn_id).rpow_const fun _ hu ↦
        Or.inl (sub_ne_zero.mpr (ne_of_gt hu))
    have h0_eq : degPolylog 0 lam = fun u : ℝ ↦ u * (1 - u) ^ (lam - 1) := funext fun _ ↦ by
      simp [degPolylog_zero_left, hlam]
    have hdiv_eq : (fun u : ℝ ↦ if u = 0 then (1 : ℝ) else degPolylog 0 lam u / u) =
        fun u : ℝ ↦ (1 - u) ^ (lam - 1) := funext fun u ↦ by
      by_cases hu : u = 0
      · subst hu; simp
      · simp [degPolylog_zero_left, hlam, hu, mul_div_cancel_left₀]
    refine ⟨h0_eq ▸ continuousOn_id.mul hrpow_cont, hdiv_eq ▸ hrpow_cont, fun {x} hx ↦ ?_⟩
    have hd : HasDerivAt (fun u : ℝ ↦ -(((1 + (-u)) ^ lam - 1) / lam))
        ((1 - x) ^ (lam - 1)) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (1 : ℝ) + (-u)) (-1) x := by
        simpa using (hasDerivAt_id x).neg.const_add (1 : ℝ)
      have h2 : HasDerivAt (fun u : ℝ ↦ (1 + (-u)) ^ lam)
          ((lam * (1 + (-x)) ^ (lam - 1)) * (-1)) x := by
        simpa only [Function.comp_def] using
          (Real.hasStrictDerivAt_rpow_const_of_ne (by linarith) lam).hasDerivAt.comp x h1
      exact (((h2.sub_const 1).div_const lam).neg).congr_deriv (by
        rw [← sub_eq_add_neg]; field_simp [hlam])
    have hfun : degPolylog 1 lam = fun u : ℝ ↦ -(((1 + (-u)) ^ lam - 1) / lam) := funext fun _ ↦ by
      simp [degPolylog_one_left, degLogOneAdd_of_ne_zero hlam]
    rw [congrFun hdiv_eq x, hfun]; exact hd

private lemma degPolylog_regularity_all (k : ℕ) (lam : ℝ) :
    ContinuousOn (degPolylog k lam) (Set.Iio 1) ∧
    ContinuousOn (fun u : ℝ ↦ if u = 0 then (1 : ℝ) else degPolylog k lam u / u) (Set.Iio 1) ∧
    (∀ {x : ℝ}, x < 1 →
      HasDerivAt (degPolylog (k + 1) lam)
        (if x = 0 then (1 : ℝ) else degPolylog k lam x / x) x) := by
  induction k with
  | zero => exact degPolylog_zero_regularity lam
  | succ k ih =>
    obtain ⟨_, _, hderiv_k⟩ := ih
    have hcont_succ := continuousOn_div_removable_of_hasDerivAt (degPolylog_zero_right (k + 1) lam)
      fun _ hx ↦ hderiv_k hx
    simp only [↓reduceIte] at hcont_succ
    obtain ⟨_, hderiv_succ⟩ := intervalIntegrable_and_hasDerivAt_of_continuousOn_div
      (degPolylog (k + 1) lam) hcont_succ.2 fun _ hu ↦ by simp [hu]
    exact ⟨hcont_succ.1, hcont_succ.2, fun {_} hx ↦ hderiv_succ hx⟩

/-- Every degenerate polylogarithm $x \mapsto \mathrm{Li}_{k,\lambda}(x)$ is continuous on
$(-\infty, 1)$. -/
theorem continuousOn_degPolylog (k : ℕ) (lam : ℝ) : ContinuousOn (degPolylog k lam) (Set.Iio 1) :=
  (degPolylog_regularity_all k lam).1

/-- For every weight $k \in \mathbb{N}$ and parameter $\lambda \in \mathbb{R}$, the removable
quotient $u \mapsto \mathrm{Li}_{k,\lambda}(u) / u$ (with value $1$ at $u = 0$) is continuous on
$(-\infty, 1)$. -/
theorem continuousOn_degPolylog_div (k : ℕ) (lam : ℝ) :
    ContinuousOn (fun u : ℝ ↦ if u = 0 then (1 : ℝ) else degPolylog k lam u / u) (Set.Iio 1) :=
  (degPolylog_regularity_all k lam).2.1

/-- For every $k \in \mathbb{N}$, $\lambda \in \mathbb{R}$, and endpoints $a < 1$, $b < 1$,
$u \mapsto \mathrm{Li}_{k,\lambda}(u) / u$ is interval-integrable on $a..b$. -/
theorem intervalIntegrable_degPolylog_div (k : ℕ) (lam : ℝ) {a b : ℝ} (ha : a < 1) (hb : b < 1) :
    IntervalIntegrable (fun u ↦ degPolylog k lam u / u) volume a b :=
  (intervalIntegrable_and_hasDerivAt_of_continuousOn_div (degPolylog k lam)
    (continuousOn_degPolylog_div k lam) fun _ hu ↦ by simp [hu]).1 ha hb

/-- Differentiation recurrence $\frac{d}{dx} \mathrm{Li}_{k + 1, \lambda}(x) =
\mathrm{Li}_{k,\lambda}(x) / x$ (with value $1$ at $x = 0$) for all $k \in \mathbb{N}$ and
$x < 1$. -/
theorem hasDerivAt_degPolylog_succ (k : ℕ) (lam : ℝ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (degPolylog (k + 1) lam) (if x = 0 then (1 : ℝ) else degPolylog k lam x / x) x :=
  (degPolylog_regularity_all k lam).2.2 hx

/-- Differentiation of the integral-defined weights $k + 2$ on $(-\infty, 1)$. -/
theorem hasDerivAt_degPolylog_succ_succ (k : ℕ) (lam : ℝ) {x : ℝ} (hx : x < 1) :
    HasDerivAt (degPolylog (k + 2) lam)
      (if x = 0 then (1 : ℝ) else degPolylog (k + 1) lam x / x) x :=
  hasDerivAt_degPolylog_succ (k + 1) lam hx

/-- Convergent power series
$\sum_{n=0}^\infty \frac{\mathrm{degPolylogKernel}(\lambda, n + 1)\, x^{n + 1}}{n!\, (n + 1)^k}
= \mathrm{Li}_{k,\lambda}(x)$ for all $k \in \mathbb{N}$, $\lambda \in \mathbb{R}$, and
$|x| < 1$. -/
theorem hasSum_degPolylog (k : ℕ) (lam : ℝ) {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ degPolylogKernel lam (n + 1) * x ^ (n + 1) /
        ((n.factorial : ℝ) * ((n + 1 : ℝ) ^ k)))
      (degPolylog k lam x) := by
  induction k generalizing x with
  | zero =>
    have hpos : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
    have hmc :=
      (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := 1 - lam) hx).mul_left x
    have hval : x * (1 / (1 - x) ^ (1 - lam)) = degPolylog 0 lam x := by
      by_cases hlam : lam = 0
      · subst hlam; simp [degPolylog_zero_left, div_eq_mul_inv]
      · simp only [degPolylog_zero_left, hlam, ↓reduceIte, one_div, ← Real.rpow_neg hpos.le,
          neg_sub]
    rw [← hval]
    refine hmc.congr_fun fun n ↦ ?_
    rw [← degPolylogKernel_div_factorial_eq_multichoose, pow_zero, mul_one, pow_succ]; ring
  | succ k ih =>
    cases k with
    | zero =>
      rw [degPolylog_one_left]
      have hlog := (hasSum_degLogOneAdd lam (t := -x) (by simpa using hx)).neg
      refine hlog.congr_fun fun n ↦ ?_
      have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hpow : (-x) ^ (n + 1) = -((-1 : ℝ) ^ n * x ^ (n + 1)) := by
        rw [neg_eq_neg_one_mul x, mul_pow, pow_succ]; ring
      have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      rw [degLogKernel_eq_neg_one_pow_mul_degPolylogKernel lam (by omega : 1 ≤ n + 1),
        Nat.add_sub_cancel, Nat.factorial_succ, pow_one, hpow]
      push_cast
      exact (calc
        -( (-1 : ℝ) ^ n * degPolylogKernel lam (n + 1) / (((n : ℝ) + 1) * (n.factorial : ℝ)) *
            -((-1 : ℝ) ^ n * x ^ (n + 1)) )
          = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (degPolylogKernel lam (n + 1) * x ^ (n + 1) /
              ((n.factorial : ℝ) * ((n : ℝ) + 1))) := by field_simp [hn, hn1]
        _ = degPolylogKernel lam (n + 1) * x ^ (n + 1) /
              ((n.factorial : ℝ) * ((n : ℝ) + 1)) := by rw [h1, one_mul]).symm
    | succ k =>
      by_cases hx0 : x = 0
      · subst hx0; simp [hasSum_zero]
      · rw [degPolylog_succ_succ]
        let c : ℕ → ℝ := fun n ↦
          degPolylogKernel lam (n + 1) / ((n.factorial : ℝ) * ((n + 1 : ℝ) ^ (k + 1)))
        let F : ℕ → ℝ → ℝ := fun n u ↦ c n * u ^ n
        let f : ℝ → ℝ := fun u ↦ if u = 0 then (1 : ℝ) else degPolylog (k + 1) lam u / u
        have hsum_x : Summable fun n : ℕ ↦ |c n| * |x| ^ n := by
          have hs : Summable fun n : ℕ ↦ c n * x ^ (n + 1) :=
            (ih hx).summable.congr fun n ↦ by dsimp [c]; ring
          refine (hs.norm.mul_right |x|⁻¹).congr fun n ↦ ?_
          rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ, mul_assoc,
            mul_inv_cancel_right₀ (abs_ne_zero.mpr hx0)]
        have hu_abs : ∀ u ∈ Ι (0 : ℝ) x, |u| ≤ |x| := fun u hu ↦ by
          have hcc := Set.uIoc_subset_uIcc hu
          rcases le_total 0 x with h0x | hx0'
          · rw [Set.uIcc_of_le h0x] at hcc
            rw [abs_of_nonneg hcc.1, abs_of_nonneg h0x]; exact hcc.2
          · rw [Set.uIcc_of_ge hx0'] at hcc
            rw [abs_of_nonpos hcc.2, abs_of_nonpos hx0']; linarith [hcc.1]
        have hdct := intervalIntegral.hasSum_integral_of_dominated_convergence
          (μ := volume) (a := (0 : ℝ)) (b := x) (f := f) (fun n _ ↦ |c n| * |x| ^ n)
          (fun n ↦ (by fun_prop : Continuous (F n)).aestronglyMeasurable)
          (fun n ↦ ae_of_all _ fun u hu ↦ by
            change |c n * u ^ n| ≤ |c n| * |x| ^ n; rw [abs_mul, abs_pow]
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (abs_nonneg u) (hu_abs u hu) n) (abs_nonneg (c n)))
          (ae_of_all _ fun _ _ ↦ hsum_x) intervalIntegrable_const
          (ae_of_all _ fun u hu ↦ by
            by_cases hu0 : u = 0
            · subst hu0
              simpa [f, F, c] using
                (hasSum_single 0 fun n hn ↦ by dsimp [F]; simp [zero_pow hn] :
                  HasSum (fun n : ℕ ↦ F n 0) (F 0 0))
            · dsimp [f]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu0]
              refine ((ih ((hu_abs u hu).trans_lt hx)).div_const u).congr_fun fun n ↦ ?_
              dsimp [F, c]; rw [pow_succ]; field_simp [hu0]; ring)
        have hf_int : ∫ u in (0 : ℝ)..x, f u = ∫ u in (0 : ℝ)..x, degPolylog (k + 1) lam u / u := by
          refine intervalIntegral.integral_congr_ae ?_
          filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u (hu0 : u ≠ 0) _
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hu0
        rw [← hf_int]
        refine hdct.congr_fun fun n ↦ ?_
        dsimp [F, c]; rw [intervalIntegral.integral_const_mul, integral_pow]
        have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        rw [zero_pow (Nat.succ_ne_zero n), sub_zero, pow_succ _ (k + 1)]; field_simp [hn, hn1]

/-- Convergent power series
$\sum_{n=0}^\infty \frac{(-\lambda)^n (1)_{n+1, 1/\lambda} x^{n+1}}{n!\, (n+1)^k}
= \mathrm{Li}_{k,\lambda}(x)$ for $\lambda \neq 0$ and $|x| < 1$. -/
theorem hasSum_degPolylog_of_ne_zero (k : ℕ) {lam x : ℝ} (hlam : lam ≠ 0) (hx : |x| < 1) :
    HasSum
      (fun n : ℕ ↦ (-lam) ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) * x ^ (n + 1) /
        ((n.factorial : ℝ) * ((n + 1 : ℝ) ^ k)))
      (degPolylog k lam x) :=
  (hasSum_degPolylog k lam hx).congr_fun fun n ↦ by
    rw [degPolylogKernel_eq_of_ne_zero hlam (by omega : 1 ≤ n + 1), Nat.add_sub_cancel]

/-- `tsum` expansion of $\mathrm{Li}_{k,\lambda}(x)$ on $|x| < 1$ using `degPolylogKernel`. -/
theorem degPolylog_eq_tsum (k : ℕ) (lam : ℝ) {x : ℝ} (hx : |x| < 1) :
    degPolylog k lam x =
      ∑' n : ℕ, degPolylogKernel lam (n + 1) * x ^ (n + 1) /
        ((n.factorial : ℝ) * ((n + 1 : ℝ) ^ k)) := (hasSum_degPolylog k lam hx).tsum_eq.symm

/-- `tsum` expansion of $\mathrm{Li}_{k,\lambda}(x)$ on $|x| < 1$ for $\lambda \neq 0$. -/
theorem degPolylog_eq_tsum_of_ne_zero (k : ℕ) {lam x : ℝ} (hlam : lam ≠ 0) (hx : |x| < 1) :
    degPolylog k lam x =
      ∑' n : ℕ, (-lam) ^ n * degenerateDescFactorial (1 / lam) 1 (n + 1) * x ^ (n + 1) /
        ((n.factorial : ℝ) * ((n + 1 : ℝ) ^ k)) :=
  (hasSum_degPolylog_of_ne_zero k hlam hx).tsum_eq.symm

/-- Classical $\lambda = 0$ series $\sum_{n=0}^\infty \frac{x^{n + 1}}{(n + 1)^k} =
\mathrm{Li}_{k,0}(x)$ on $|x| < 1$. -/
theorem hasSum_degPolylog_zero (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℝ) ^ k)) (degPolylog k 0 x) := by
  refine (hasSum_degPolylog k 0 hx).congr_fun fun n ↦ ?_
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [degPolylogKernel_zero_succ]; field_simp [hn]

/-- Complex cast bridge: at $\lambda = 0$ and $|x| < 1$, `degPolylog k 0 x` casts to
`Complex.polylog k x`. -/
theorem ofReal_degPolylog_zero_eq_polylog (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    (degPolylog k 0 x : ℂ) = Complex.polylog (k : ℂ) (x : ℂ) := by
  have hw : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real] using hx
  have hreal : HasSum (fun n : ℕ ↦ ((x ^ (n + 1) / ((n + 1 : ℝ) ^ k) : ℝ) : ℂ))
      (degPolylog k 0 x : ℂ) := Complex.hasSum_ofReal.mpr (hasSum_degPolylog_zero k hx)
  refine hreal.unique ((Complex.hasSum_polylog (k : ℂ) hw).congr_fun fun n ↦ ?_)
  rw [Complex.cpow_natCast]; push_cast; rfl

/-- Classical specialization at $\lambda = 0$: for all $k \in \mathbb{N}$ and $|x| < 1$,
$\mathrm{Li}_{k,0}(x) = \mathrm{Re}\,\mathrm{Li}_k(x)$. -/
theorem degPolylog_zero_eq_re_polylog (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    degPolylog k 0 x = (Complex.polylog (k : ℂ) (x : ℂ)).re := by
  rw [← ofReal_degPolylog_zero_eq_polylog k hx, Complex.ofReal_re]

/-! ### 4. Degenerate Harmonic, Alternating Harmonic, and Hyperharmonic Sequences -/

/-- The degenerate harmonic number $H_{n,\lambda} = \sum_{k=1}^n \frac{\mathrm{degPolylogKernel}
(\lambda, k)}{k!}$ for $\lambda \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
noncomputable def degHarmonic (lam : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, degPolylogKernel lam k / (k.factorial : ℝ)

/-- Unfolding identity for `degHarmonic`. -/
theorem degHarmonic_def (lam : ℝ) (n : ℕ) :
    degHarmonic lam n = ∑ k ∈ Finset.Icc 1 n, degPolylogKernel lam k / (k.factorial : ℝ) := by rfl

/-- Base case $H_{0,\lambda} = 0$. -/
@[simp, grind =] theorem degHarmonic_zero (lam : ℝ) : degHarmonic lam 0 = 0 := by
  simp [degHarmonic_def]

/-- Step recurrence $H_{n + 1, \lambda} = H_{n,\lambda} +
\frac{\mathrm{degPolylogKernel}(\lambda, n + 1)}{(n + 1)!}$. -/
theorem degHarmonic_succ (lam : ℝ) (n : ℕ) :
    degHarmonic lam (n + 1) =
      degHarmonic lam n + degPolylogKernel lam (n + 1) / ((n + 1).factorial : ℝ) := by
  rw [degHarmonic_def, Finset.sum_Icc_succ_top (Nat.succ_pos n), ← degHarmonic_def]

/-- Evaluation $H_{1,\lambda} = 1$. -/
@[simp, grind =] theorem degHarmonic_one (lam : ℝ) : degHarmonic lam 1 = 1 := by
  rw [degHarmonic_succ lam 0, degHarmonic_zero]; simp

/-- Exact $1 / \lambda$ summation formula for $H_{n,\lambda}$ when $\lambda \neq 0$. -/
theorem degHarmonic_eq_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (n : ℕ) :
    degHarmonic lam n =
      ∑ k ∈ Finset.Icc 1 n,
        (-lam) ^ (k - 1) * degenerateDescFactorial (1 / lam) 1 k / (k.factorial : ℝ) := by
  rw [degHarmonic_def]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [degPolylogKernel_eq_of_ne_zero hlam (Finset.mem_Icc.mp hk).1]

/-- Classical specialization $H_{n,0} = H_n$. -/
@[simp, grind =] theorem degHarmonic_zero_left (n : ℕ) : degHarmonic 0 n = (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [degHarmonic_succ, ih, degPolylogKernel_zero_succ, Nat.factorial_succ, harmonic_succ]
    push_cast; field_simp [hn]

private lemma continuous_sum_Icc_real (n : ℕ) {g : ℕ → ℝ → ℝ} (hg : ∀ k, Continuous (g k)) :
    Continuous fun lam : ℝ ↦ ∑ k ∈ Finset.Icc 1 n, g k lam := by
  induction n with
  | zero => simp [continuous_const]
  | succ n ih => simp_rw [Finset.sum_Icc_succ_top (Nat.succ_pos n)]; exact ih.add (hg (n + 1))

/-- Continuity of $\lambda \mapsto H_{n,\lambda}$ on $\mathbb{R}$. -/
theorem continuous_degHarmonic (n : ℕ) : Continuous fun lam : ℝ ↦ degHarmonic lam n := by
  simp_rw [degHarmonic_def]
  exact continuous_sum_Icc_real n fun k ↦ (continuous_degPolylogKernel k).div_const _

/-- Classical limit $\lim_{\lambda \to 0} H_{n,\lambda} = H_n$. -/
theorem tendsto_degHarmonic_zero (n : ℕ) :
    Tendsto (fun lam : ℝ ↦ degHarmonic lam n) (𝓝 0) (𝓝 (harmonic n : ℝ)) := by
  simpa only [degHarmonic_zero_left] using (continuous_degHarmonic n).tendsto 0

/-- The degenerate harmonic number of order $\alpha$,
$H_{n,\lambda}(\alpha) = \sum_{k=1}^n \frac{\mathrm{degPolylogKernel}(\lambda, k)}{k^\alpha
(k - 1)!}$. -/
noncomputable def degHarmonicOrder (lam : ℝ) (α n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, degPolylogKernel lam k / (((k : ℝ) ^ α) * ((k - 1).factorial : ℝ))

/-- Unfolding identity for `degHarmonicOrder`. -/
theorem degHarmonicOrder_def (lam : ℝ) (α n : ℕ) :
    degHarmonicOrder lam α n =
      ∑ k ∈ Finset.Icc 1 n,
        degPolylogKernel lam k / (((k : ℝ) ^ α) * ((k - 1).factorial : ℝ)) := by rfl

/-- Base case $H_{0,\lambda}(\alpha) = 0$. -/
@[simp, grind =] theorem degHarmonicOrder_zero (lam : ℝ) (α : ℕ) :
    degHarmonicOrder lam α 0 = 0 := by simp [degHarmonicOrder_def]

/-- Step recurrence for `degHarmonicOrder`. -/
theorem degHarmonicOrder_succ (lam : ℝ) (α n : ℕ) :
    degHarmonicOrder lam α (n + 1) =
      degHarmonicOrder lam α n +
        degPolylogKernel lam (n + 1) / ((((n + 1 : ℕ) : ℝ) ^ α) * (n.factorial : ℝ)) := by
  rw [degHarmonicOrder_def, Finset.sum_Icc_succ_top (Nat.succ_pos n), ← degHarmonicOrder_def,
    Nat.add_sub_cancel]

/-- Order $\alpha = 1$ recovers the degenerate harmonic numbers:
$H_{n,\lambda}(1) = H_{n,\lambda}$. -/
@[simp, grind =] theorem degHarmonicOrder_one_left (lam : ℝ) (n : ℕ) :
    degHarmonicOrder lam 1 n = degHarmonic lam n := by
  rw [degHarmonicOrder_def, degHarmonic_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
  rw [pow_one, Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul]

/-- Evaluation $H_{1,\lambda}(\alpha) = 1$. -/
@[simp, grind =] theorem degHarmonicOrder_one_right (lam : ℝ) (α : ℕ) :
    degHarmonicOrder lam α 1 = 1 := by
  rw [degHarmonicOrder_succ lam α 0, degHarmonicOrder_zero]; simp

/-- Exact $1 / \lambda$ summation formula for $H_{n,\lambda}(\alpha)$ when $\lambda \neq 0$. -/
theorem degHarmonicOrder_eq_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (α n : ℕ) :
    degHarmonicOrder lam α n =
      ∑ k ∈ Finset.Icc 1 n, (-lam) ^ (k - 1) * degenerateDescFactorial (1 / lam) 1 k /
        (((k : ℝ) ^ α) * ((k - 1).factorial : ℝ)) := by
  rw [degHarmonicOrder_def]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [degPolylogKernel_eq_of_ne_zero hlam (Finset.mem_Icc.mp hk).1]

/-- Classical specialization $H_{n,0}(\alpha) = H_{n,\alpha}$ (`Harmonic.genHarmonic n α`). -/
@[simp, grind =] theorem degHarmonicOrder_zero_left (α n : ℕ) :
    degHarmonicOrder 0 α n = Harmonic.genHarmonic n (α : ℝ) := by
  rw [degHarmonicOrder_def, Harmonic.genHarmonic_natCast]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [Nat.add_sub_cancel, degPolylogKernel_zero_succ]; field_simp [hm]

/-- Continuity of $\lambda \mapsto H_{n,\lambda}(\alpha)$ on $\mathbb{R}$. -/
theorem continuous_degHarmonicOrder (α n : ℕ) :
    Continuous fun lam : ℝ ↦ degHarmonicOrder lam α n := by
  simp_rw [degHarmonicOrder_def]
  exact continuous_sum_Icc_real n fun k ↦ (continuous_degPolylogKernel k).div_const _

/-- Classical limit $\lim_{\lambda \to 0} H_{n,\lambda}(\alpha) = H_{n,\alpha}$. -/
theorem tendsto_degHarmonicOrder_zero (α n : ℕ) :
    Tendsto (fun lam : ℝ ↦ degHarmonicOrder lam α n) (𝓝 0)
      (𝓝 (Harmonic.genHarmonic n (α : ℝ))) := by
  simpa only [degHarmonicOrder_zero_left] using (continuous_degHarmonicOrder α n).tendsto 0

/-- The alternating degenerate harmonic number of order $\alpha$,
$\overline{H}_{n,\lambda}(\alpha) = \sum_{k=1}^n \binom{n}{k}
\frac{\mathrm{degLogKernel}(\lambda, k)}{k^\alpha (k - 1)!}$. -/
noncomputable def altDegHarmonicOrder (lam : ℝ) (α n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n,
    (n.choose k : ℝ) * (degLogKernel lam k / (((k : ℝ) ^ α) * ((k - 1).factorial : ℝ)))

/-- The classical alternating harmonic number of order $\alpha$,
$\overline{H}_n(\alpha) = \sum_{k=1}^n \binom{n}{k} \frac{(-1)^{k - 1}}{k^\alpha}$. -/
noncomputable def altHarmonicOrder (α n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (-1 : ℝ) ^ (k - 1) / ((k : ℝ) ^ α)

/-- Unfolding identity for `altDegHarmonicOrder`. -/
theorem altDegHarmonicOrder_def (lam : ℝ) (α n : ℕ) :
    altDegHarmonicOrder lam α n =
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) *
        (degLogKernel lam k / (((k : ℝ) ^ α) * ((k - 1).factorial : ℝ))) := by rfl

/-- Unfolding identity for `altHarmonicOrder`. -/
theorem altHarmonicOrder_def (α n : ℕ) :
    altHarmonicOrder α n =
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) * (-1 : ℝ) ^ (k - 1) / ((k : ℝ) ^ α) := by rfl

/-- Base case $\overline{H}_{0,\lambda}(\alpha) = 0$. -/
@[simp, grind =] theorem altDegHarmonicOrder_zero (lam : ℝ) (α : ℕ) :
    altDegHarmonicOrder lam α 0 = 0 := by simp [altDegHarmonicOrder_def]

/-- Base case $\overline{H}_0(\alpha) = 0$. -/
@[simp, grind =] theorem altHarmonicOrder_zero (α : ℕ) : altHarmonicOrder α 0 = 0 := by
  simp [altHarmonicOrder_def]

/-- Exact $1 / \lambda$ summation formula for $\overline{H}_{n,\lambda}(\alpha)$ when
$\lambda \neq 0$. -/
theorem altDegHarmonicOrder_eq_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (α n : ℕ) :
    altDegHarmonicOrder lam α n =
      ∑ k ∈ Finset.Icc 1 n, (n.choose k : ℝ) *
        (degenerateDescFactorial (1 / lam) 1 k * lam ^ (k - 1) /
          (((k : ℝ) ^ α) * ((k - 1).factorial : ℝ))) := by
  rw [altDegHarmonicOrder_def]
  exact Finset.sum_congr rfl fun k hk ↦ by
    rw [degLogKernel_eq_of_ne_zero hlam (Finset.mem_Icc.mp hk).1]

/-- Classical specialization $\overline{H}_{n,0}(\alpha) = \overline{H}_n(\alpha)$. -/
@[simp, grind =] theorem altDegHarmonicOrder_zero_left (α n : ℕ) :
    altDegHarmonicOrder 0 α n = altHarmonicOrder α n := by
  rw [altDegHarmonicOrder_def, altHarmonicOrder_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
  have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [Nat.add_sub_cancel, degLogKernel_zero_succ]; field_simp [hm]

/-- Continuity of $\lambda \mapsto \overline{H}_{n,\lambda}(\alpha)$ on $\mathbb{R}$. -/
theorem continuous_altDegHarmonicOrder (α n : ℕ) :
    Continuous fun lam : ℝ ↦ altDegHarmonicOrder lam α n := by
  simp_rw [altDegHarmonicOrder_def]
  exact continuous_sum_Icc_real n fun k ↦
    continuous_const.mul ((continuous_degLogKernel k).div_const _)

/-- Classical limit $\lim_{\lambda \to 0} \overline{H}_{n,\lambda}(\alpha) =
\overline{H}_n(\alpha)$. -/
theorem tendsto_altDegHarmonicOrder_zero (α n : ℕ) :
    Tendsto (fun lam : ℝ ↦ altDegHarmonicOrder lam α n) (𝓝 0) (𝓝 (altHarmonicOrder α n)) := by
  simpa only [altDegHarmonicOrder_zero_left] using (continuous_altDegHarmonicOrder α n).tendsto 0

private lemma Icc_eq_map_range {j n : ℕ} (hjn : j ≤ n) :
    Finset.Icc j n = (Finset.range (n - j + 1)).map (addRightEmbedding j) := by
  ext k
  simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addRightEmbedding_apply]
  exact ⟨fun hk ↦ ⟨k - j, by omega, by omega⟩, by rintro ⟨i, hi, rfl⟩; omega⟩

/-- At order $\alpha = 1$, $\overline{H}_n(1) = H_n$ for all $n \in \mathbb{N}$. -/
@[simp, grind =] theorem altHarmonicOrder_one_left (n : ℕ) :
    altHarmonicOrder 1 n = (harmonic n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit : altHarmonicOrder 1 (n + 1) - altHarmonicOrder 1 n = ((n + 1 : ℕ) : ℝ)⁻¹ := by
      have hpad : altHarmonicOrder 1 n =
          ∑ k ∈ Finset.Icc 1 (n + 1), (n.choose k : ℝ) * (-1 : ℝ) ^ (k - 1) / (k : ℝ) := by
        rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), Nat.choose_succ_self, Nat.cast_zero,
          zero_mul, zero_div, add_zero, altHarmonicOrder_def]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [pow_one]
      rw [altHarmonicOrder_def, hpad, ← Finset.sum_sub_distrib]
      have hterm : ∀ k ∈ Finset.Icc 1 (n + 1),
          (((n + 1).choose k : ℝ) * (-1 : ℝ) ^ (k - 1) / ((k : ℝ) ^ 1) -
              (n.choose k : ℝ) * (-1 : ℝ) ^ (k - 1) / (k : ℝ)) =
            ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1).choose k : ℝ) * (-1 : ℝ) ^ (k - 1)) := by
        intro k hk
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Finset.mem_Icc.mp hk).1
        have hj1 : ((j + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hsub_ch : ((n + 1).choose (j + 1) : ℝ) - (n.choose (j + 1) : ℝ) =
            (n.choose j : ℝ) := by rw [Nat.choose_succ_succ n j, Nat.cast_add]; ring
        have hch : ((n + 1 : ℕ) : ℝ) * (n.choose j : ℝ) =
            ((n + 1).choose (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.add_one_mul_choose_eq n j
        rw [pow_one, Nat.add_sub_cancel]
        calc
          ((n + 1).choose (j + 1) : ℝ) * (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) -
              (n.choose (j + 1) : ℝ) * (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)
            = (((n + 1).choose (j + 1) : ℝ) - (n.choose (j + 1) : ℝ)) *
                (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) := by ring
          _ = (n.choose j : ℝ) * (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ) := by rw [hsub_ch]
          _ = ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1).choose (j + 1) : ℝ) * (-1 : ℝ) ^ j) := by
                field_simp [hj1, hn1]; linear_combination hch
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have halt : ∑ k ∈ Finset.Icc 1 (n + 1), ((n + 1).choose k : ℝ) * (-1 : ℝ) ^ (k - 1) = 1 := by
        have hcast : (∑ m ∈ Finset.range (n + 2), (-1 : ℝ) ^ m * ((n + 1).choose m : ℝ)) = 0 := by
          exact_mod_cast Int.alternating_sum_range_choose_of_ne (Nat.succ_ne_zero n)
        rw [Finset.sum_range_succ'] at hcast
        simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hcast
        rw [Icc_eq_map_range (by omega : 1 ≤ n + 1), Nat.add_sub_cancel, Finset.sum_map]
        simp only [addRightEmbedding_apply, Nat.add_sub_cancel]
        have hneg : ∑ j ∈ Finset.range (n + 1), ((n + 1).choose (j + 1) : ℝ) * (-1 : ℝ) ^ j =
            -(∑ j ∈ Finset.range (n + 1), (-1 : ℝ) ^ (j + 1) * ((n + 1).choose (j + 1) : ℝ)) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ]; ring
        linarith
      rw [halt, mul_one]
    rw [harmonic_succ]; push_cast at hsplit ⊢; linarith

/-- The $r$-th degenerate hyperharmonic number of order $\alpha$, $H_{n,\lambda}^{(r)}(\alpha)$,
defined recursively by $H_{0,\lambda}^{(0)}(\alpha) = 0$,
$H_{n,\lambda}^{(0)}(\alpha) = \frac{\mathrm{degPolylogKernel}(\lambda, n)}{n^\alpha (n - 1)!}$
for $n \ge 1$, and $H_{n,\lambda}^{(r + 1)}(\alpha) = \sum_{k=1}^n H_{k,\lambda}^{(r)}(\alpha)$. -/
noncomputable def degHyperharmonicOrder : ℕ → ℝ → ℕ → ℕ → ℝ
  | 0, lam, α, n =>
      if n = 0 then 0 else degPolylogKernel lam n / (((n : ℝ) ^ α) * ((n - 1).factorial : ℝ))
  | r + 1, lam, α, n => ∑ k ∈ Finset.Icc 1 n, degHyperharmonicOrder r lam α k

/-- The $r$-th degenerate hyperharmonic number $H_{n,\lambda}^{(r)} = H_{n,\lambda}^{(r)}(1)$. -/
noncomputable def degHyperharmonic (r : ℕ) (lam : ℝ) (n : ℕ) : ℝ := degHyperharmonicOrder r lam 1 n

/-- Structural unfolding identity for `degHyperharmonicOrder`. -/
theorem degHyperharmonicOrder_def (r : ℕ) (lam : ℝ) (α n : ℕ) :
    degHyperharmonicOrder r lam α n =
      match r with
      | 0 => if n = 0 then 0
             else degPolylogKernel lam n / (((n : ℝ) ^ α) * ((n - 1).factorial : ℝ))
      | r + 1 => ∑ k ∈ Finset.Icc 1 n, degHyperharmonicOrder r lam α k := by cases r <;> rfl

/-- Unfolding identity for `degHyperharmonic`. -/
theorem degHyperharmonic_def (r : ℕ) (lam : ℝ) (n : ℕ) :
    degHyperharmonic r lam n = degHyperharmonicOrder r lam 1 n := by rfl

/-- Base order $r = 0$ formula for `degHyperharmonicOrder`. -/
theorem degHyperharmonicOrder_zero_left (lam : ℝ) (α n : ℕ) :
    degHyperharmonicOrder 0 lam α n =
      if n = 0 then 0 else degPolylogKernel lam n / (((n : ℝ) ^ α) * ((n - 1).factorial : ℝ)) := by
  rfl

/-- Order-step summation $H_{n,\lambda}^{(r + 1)}(\alpha) =
\sum_{k=1}^n H_{k,\lambda}^{(r)}(\alpha)$. -/
theorem degHyperharmonicOrder_succ_left (r : ℕ) (lam : ℝ) (α n : ℕ) :
    degHyperharmonicOrder (r + 1) lam α n =
      ∑ k ∈ Finset.Icc 1 n, degHyperharmonicOrder r lam α k := by rfl

/-- Index-step recurrence $H_{n + 1, \lambda}^{(r + 1)}(\alpha) = H_{n,\lambda}^{(r + 1)}(\alpha) +
H_{n + 1, \lambda}^{(r)}(\alpha)$. -/
theorem degHyperharmonicOrder_succ_right (r : ℕ) (lam : ℝ) (α n : ℕ) :
    degHyperharmonicOrder (r + 1) lam α (n + 1) =
      degHyperharmonicOrder (r + 1) lam α n + degHyperharmonicOrder r lam α (n + 1) := by
  rw [degHyperharmonicOrder_succ_left, Finset.sum_Icc_succ_top (Nat.succ_pos n),
    ← degHyperharmonicOrder_succ_left]

/-- At index $n = 0$, $H_{0,\lambda}^{(r)}(\alpha) = 0$ for all $r, \alpha \in \mathbb{N}$. -/
@[simp, grind =] theorem degHyperharmonicOrder_zero_right (r : ℕ) (lam : ℝ) (α : ℕ) :
    degHyperharmonicOrder r lam α 0 = 0 := by
  cases r <;> simp [degHyperharmonicOrder_zero_left, degHyperharmonicOrder_succ_left]

/-- At order $r = 1$, $H_{n,\lambda}^{(1)}(\alpha) = H_{n,\lambda}(\alpha)$. -/
@[simp, grind =] theorem degHyperharmonicOrder_one_left (lam : ℝ) (α n : ℕ) :
    degHyperharmonicOrder 1 lam α n = degHarmonicOrder lam α n := by
  rw [degHyperharmonicOrder_succ_left, degHarmonicOrder_def]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  simp [degHyperharmonicOrder_zero_left, Nat.ne_of_gt (Finset.mem_Icc.mp hk).1]

/-- At index $n = 0$, $H_{0,\lambda}^{(r)} = 0$. -/
@[simp, grind =] theorem degHyperharmonic_zero_right (r : ℕ) (lam : ℝ) :
    degHyperharmonic r lam 0 = 0 := degHyperharmonicOrder_zero_right r lam 1

/-- At order $r = 1$, $H_{n,\lambda}^{(1)} = H_{n,\lambda}$. -/
@[simp, grind =] theorem degHyperharmonic_one_left (lam : ℝ) (n : ℕ) :
    degHyperharmonic 1 lam n = degHarmonic lam n := by
  rw [degHyperharmonic_def, degHyperharmonicOrder_one_left, degHarmonicOrder_one_left]

/-- Order-step summation $H_{n,\lambda}^{(r + 1)} = \sum_{k=1}^n H_{k,\lambda}^{(r)}$. -/
theorem degHyperharmonic_succ_left (r : ℕ) (lam : ℝ) (n : ℕ) :
    degHyperharmonic (r + 1) lam n = ∑ k ∈ Finset.Icc 1 n, degHyperharmonic r lam k :=
  degHyperharmonicOrder_succ_left r lam 1 n

/-- Index-step recurrence
$H_{n + 1, \lambda}^{(r + 1)} = H_{n,\lambda}^{(r + 1)} + H_{n + 1, \lambda}^{(r)}$. -/
theorem degHyperharmonic_succ_right (r : ℕ) (lam : ℝ) (n : ℕ) :
    degHyperharmonic (r + 1) lam (n + 1) =
      degHyperharmonic (r + 1) lam n + degHyperharmonic r lam (n + 1) :=
  degHyperharmonicOrder_succ_right r lam 1 n

/-- Exact $1 / \lambda$ formula for $H_{n,\lambda}^{(0)}(\alpha)$ when $\lambda \neq 0$. -/
theorem degHyperharmonicOrder_zero_left_eq_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (α n : ℕ) :
    degHyperharmonicOrder 0 lam α n =
      if n = 0 then 0
      else (-lam) ^ (n - 1) * degenerateDescFactorial (1 / lam) 1 n /
        (((n : ℝ) ^ α) * ((n - 1).factorial : ℝ)) := by
  rw [degHyperharmonicOrder_zero_left]
  split_ifs with hn
  · rfl
  · rw [degPolylogKernel_eq_of_ne_zero hlam (Nat.one_le_iff_ne_zero.mpr hn)]

/-- Classical specialization $H_{n,0}^{(r)} = H_n^{(r)}$ (`Harmonic.hyperharmonic r n`). -/
@[simp, grind =] theorem degHyperharmonic_zero_param (r n : ℕ) :
    degHyperharmonic r 0 n = (Harmonic.hyperharmonic r n : ℝ) := by
  induction r generalizing n with
  | zero =>
    rw [degHyperharmonic_def, degHyperharmonicOrder_zero_left,
      PaperLib.Harmonic.hyperharmonic_zero_left]
    cases n with
    | zero => simp
    | succ n =>
      have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      simp only [Nat.succ_ne_zero, ↓reduceIte, pow_one, Nat.add_sub_cancel,
        degPolylogKernel_zero_succ, Rat.cast_inv, Rat.cast_natCast]
      field_simp [hn]
  | succ r ih =>
    rw [degHyperharmonic_succ_left, PaperLib.Harmonic.hyperharmonic_succ_left, Rat.cast_sum]
    exact Finset.sum_congr rfl fun k _ ↦ ih k

/-- Continuity of $\lambda \mapsto H_{n,\lambda}^{(r)}(\alpha)$ on $\mathbb{R}$. -/
theorem continuous_degHyperharmonicOrder (r α n : ℕ) :
    Continuous fun lam : ℝ ↦ degHyperharmonicOrder r lam α n := by
  induction r generalizing n with
  | zero =>
    simp_rw [degHyperharmonicOrder_zero_left]
    split_ifs
    · exact continuous_const
    · exact (continuous_degPolylogKernel n).div_const _
  | succ r ih =>
    simp_rw [degHyperharmonicOrder_succ_left]
    exact continuous_sum_Icc_real n fun k ↦ ih k

/-- Continuity of $\lambda \mapsto H_{n,\lambda}^{(r)}$ on $\mathbb{R}$. -/
theorem continuous_degHyperharmonic (r n : ℕ) : Continuous fun lam : ℝ ↦ degHyperharmonic r lam n :=
  continuous_degHyperharmonicOrder r 1 n

/-- Classical limit $\lim_{\lambda \to 0} H_{n,\lambda}^{(r)}(\alpha) = H_{n,0}^{(r)}(\alpha)$. -/
theorem tendsto_degHyperharmonicOrder_zero (r α n : ℕ) :
    Tendsto (fun lam : ℝ ↦ degHyperharmonicOrder r lam α n) (𝓝 0)
      (𝓝 (degHyperharmonicOrder r 0 α n)) := (continuous_degHyperharmonicOrder r α n).tendsto 0

/-- Classical limit $\lim_{\lambda \to 0} H_{n,\lambda}^{(r)} = H_n^{(r)}$. -/
theorem tendsto_degHyperharmonic_zero (r n : ℕ) :
    Tendsto (fun lam : ℝ ↦ degHyperharmonic r lam n) (𝓝 0)
      (𝓝 (Harmonic.hyperharmonic r n : ℝ)) := by
  simpa only [degHyperharmonic_zero_param] using (continuous_degHyperharmonic r n).tendsto 0

/-! ### 5. Classical Recalls, Discrepancy Witness, and Binomial Inversion -/

/-- Cauchy-product partial-sum generating-function identity: if
$\sum_{k=0}^\infty c_{k+1} t^{k+1} = S$ and $|t| < 1$, then
$\sum_{n=0}^\infty (\sum_{k=1}^{n+1} c_k) t^{n+1} = S / (1 - t)$. -/
theorem hasSum_sum_Icc_mul_pow_of_hasSum {c : ℕ → ℝ} {t S : ℝ} (ht : |t| < 1)
    (hc : HasSum (fun k : ℕ ↦ c (k + 1) * t ^ (k + 1)) S) :
    HasSum (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 (n + 1), c k) * t ^ (n + 1)) (S / (1 - t)) := by
  let f : ℕ → ℝ := fun k ↦ if k = 0 then 0 else c k * t ^ k
  let g : ℕ → ℝ := fun l ↦ t ^ l
  have hf : HasSum f S := (hasSum_nat_add_iff' 1).mp (by simpa [f, Finset.sum_range_one] using hc)
  have hg : HasSum g (1 - t)⁻¹ := hasSum_geometric_of_abs_lt_one ht
  have hprod : HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1), f k * g (n - k)) (S / (1 - t)) := by
    have h := hasSum_sum_range_mul_of_summable_norm hf.summable.norm hg.summable.norm
    rwa [hf.tsum_eq, hg.tsum_eq, ← div_eq_mul_inv] at h
  have hshift : HasSum (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 2), f k * g (n + 1 - k))
      (S / (1 - t)) := by simpa [f] using (hasSum_nat_add_iff' 1).mpr hprod
  refine hshift.congr_fun fun n ↦ ?_
  rw [Finset.sum_range_succ' _ (n + 1)]
  simp only [f, Nat.succ_ne_zero, ↓reduceIte, zero_mul, add_zero, g]
  rw [Icc_eq_map_range (by omega : 1 ≤ n + 1), Nat.add_sub_cancel, Finset.sum_map, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  simp only [addRightEmbedding_apply, mul_assoc]
  rw [← pow_add, show j + 1 + (n + 1 - (j + 1)) = n + 1 by have := Finset.mem_range.mp hj; omega]

/-- Generating series of the classical harmonic numbers:
$\sum_{n=0}^\infty H_{n+1} t^{n+1} = -\frac{\log(1 - t)}{1 - t}$ for $|t| < 1$. -/
theorem hasSum_harmonic_mul_pow {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (harmonic (n + 1) : ℝ) * t ^ (n + 1)) (-Real.log (1 - t) / (1 - t)) := by
  have hlog : HasSum (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ * t ^ (k + 1)) (-Real.log (1 - t)) :=
    (Real.hasSum_pow_div_log_of_abs_lt_one ht).congr_fun fun k ↦ by push_cast; ring
  refine (hasSum_sum_Icc_mul_pow_of_hasSum (c := fun k : ℕ ↦ (k : ℝ)⁻¹) ht hlog).congr_fun
    fun n ↦ ?_
  have hharm : (harmonic (n + 1) : ℝ) = ∑ k ∈ Finset.Icc 1 (n + 1), (k : ℝ)⁻¹ := by
    rw [← Harmonic.genHarmonic_one, show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num,
      Harmonic.genHarmonic_natCast]
    simp [one_div]
  rw [hharm]

/-- `tsum` form $-\frac{\log(1 - t)}{1 - t} = \sum_{n=0}^\infty H_{n+1} t^{n+1}$ on $|t| < 1$. -/
theorem tsum_harmonic_mul_pow {t : ℝ} (ht : |t| < 1) :
    -Real.log (1 - t) / (1 - t) = ∑' n : ℕ, (harmonic (n + 1) : ℝ) * t ^ (n + 1) :=
  (hasSum_harmonic_mul_pow ht).tsum_eq.symm

/-- Conway--Guy hyperharmonic formula written with $\binom{n + r - 1}{n}$ and $H_0 = 0$:
for $r \ge 1$ and $n \in \mathbb{N}$,
$H_n^{(r)} = \binom{n + r - 1}{n} (H_{n + r - 1} - H_{r - 1})$. -/
theorem hyperharmonic_eq_choose_self_mul_sub_harmonic {r : ℕ} (hr : 1 ≤ r) (n : ℕ) :
    Harmonic.hyperharmonic r n =
      ((n + r - 1).choose n : ℚ) * (harmonic (n + r - 1) - harmonic (r - 1)) := by
  rw [PaperLib.Harmonic.hyperharmonic_eq_choose_mul_sub_harmonic hr n,
    Nat.choose_symm_of_eq_add (by omega : n + r - 1 = (r - 1) + n)]

/-- Witness showing that modifying $H_0$ from $0$ to $1$ breaks the Conway--Guy formula
$H_n^{(r)} = \binom{n + r - 1}{n}(H_{n + r - 1} - H_{r - 1})$ at $r = 1$, $n = 1$. -/
theorem harmonic_zero_one_contradicts_hyperharmonic :
    let hAlt : ℕ → ℚ := fun n ↦ if n = 0 then 1 else harmonic n
    Harmonic.hyperharmonic 1 1 ≠
      (((1 + 1 - 1).choose 1 : ℚ) * (hAlt (1 + 1 - 1) - hAlt (1 - 1))) := by
  dsimp only; rw [PaperLib.Harmonic.hyperharmonic_one_left]; norm_num

private lemma sum_Icc_choose_mul_neg_one_pow_choose {j n : ℕ} (hjn : j ≤ n) :
    (∑ k ∈ Finset.Icc j n, (n.choose k : ℤ) * ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ))) =
      if j = n then 1 else 0 := by
  rw [Icc_eq_map_range hjn, Finset.sum_map]
  have hterm : ∀ i ∈ Finset.range (n - j + 1),
      (n.choose (addRightEmbedding j i) : ℤ) *
          ((-1 : ℤ) ^ (addRightEmbedding j i - j) * ((addRightEmbedding j i).choose j : ℤ)) =
        (n.choose j : ℤ) * ((-1 : ℤ) ^ i * ((n - j).choose i : ℤ)) := by
    intro i _
    simp only [addRightEmbedding_apply, Nat.add_sub_cancel]
    have hch : n.choose (i + j) * (i + j).choose j = n.choose j * (n - j).choose i := by
      simpa only [Nat.add_sub_cancel] using Nat.choose_mul (Nat.le_add_left j i)
    calc
      (n.choose (i + j) : ℤ) * ((-1 : ℤ) ^ i * ((i + j).choose j : ℤ))
        = (-1 : ℤ) ^ i * ((n.choose (i + j) * (i + j).choose j : ℕ) : ℤ) := by push_cast; ring
      _ = (-1 : ℤ) ^ i * ((n.choose j * (n - j).choose i : ℕ) : ℤ) := by rw [hch]
      _ = (n.choose j : ℤ) * ((-1 : ℤ) ^ i * ((n - j).choose i : ℤ)) := by push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Int.alternating_sum_range_choose]
  by_cases hEq : j = n
  · subst hEq; simp
  · simp [hEq, show n - j ≠ 0 by omega]

private lemma sum_Icc_neg_one_pow_choose_mul_choose {j n : ℕ} (hjn : j ≤ n) :
    (∑ k ∈ Finset.Icc j n, ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) * (k.choose j : ℤ)) =
      if j = n then 1 else 0 := by
  rw [Icc_eq_map_range hjn, Finset.sum_map]
  have hterm : ∀ i ∈ Finset.range (n - j + 1),
      ((-1 : ℤ) ^ (n - addRightEmbedding j i) * (n.choose (addRightEmbedding j i) : ℤ)) *
          ((addRightEmbedding j i).choose j : ℤ) =
        ((-1 : ℤ) ^ (n - j) * (n.choose j : ℤ)) * ((-1 : ℤ) ^ i * ((n - j).choose i : ℤ)) := by
    intro i hi
    simp only [addRightEmbedding_apply]
    have hi_le : i ≤ n - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hch : n.choose (i + j) * (i + j).choose j = n.choose j * (n - j).choose i := by
      simpa only [Nat.add_sub_cancel] using Nat.choose_mul (Nat.le_add_left j i)
    have hpow : (-1 : ℤ) ^ (n - (i + j)) = (-1 : ℤ) ^ (n - j) * (-1 : ℤ) ^ i := by
      have h1 : (-1 : ℤ) ^ (n - j) = (-1 : ℤ) ^ (n - (i + j)) * (-1 : ℤ) ^ i := by
        rw [← pow_add, show n - (i + j) + i = n - j by omega]
      calc
        (-1 : ℤ) ^ (n - (i + j))
          = (-1 : ℤ) ^ (n - (i + j)) * ((-1 : ℤ) ^ i * (-1 : ℤ) ^ i) := by
              rw [← mul_pow]; norm_num
        _ = ((-1 : ℤ) ^ (n - (i + j)) * (-1 : ℤ) ^ i) * (-1 : ℤ) ^ i := by ring
        _ = (-1 : ℤ) ^ (n - j) * (-1 : ℤ) ^ i := by rw [← h1]
    calc
      ((-1 : ℤ) ^ (n - (i + j)) * (n.choose (i + j) : ℤ)) * ((i + j).choose j : ℤ)
        = (-1 : ℤ) ^ (n - (i + j)) * ((n.choose (i + j) * (i + j).choose j : ℕ) : ℤ) := by
            push_cast; ring
      _ = ((-1 : ℤ) ^ (n - j) * (-1 : ℤ) ^ i) * ((n.choose j * (n - j).choose i : ℕ) : ℤ) := by
            rw [hpow, hch]
      _ = ((-1 : ℤ) ^ (n - j) * (n.choose j : ℤ)) *
            ((-1 : ℤ) ^ i * ((n - j).choose i : ℤ)) := by push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Int.alternating_sum_range_choose]
  by_cases hEq : j = n
  · subst hEq; simp
  · simp [hEq, show n - j ≠ 0 by omega]

private lemma sum_range_sum_range_swap {G : Type*} [AddCommMonoid G] (n : ℕ) (F : ℕ → ℕ → G) :
    (∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1), F k j) =
      ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.Icc j n, F k j := by
  have hL : ∀ k ∈ Finset.range (n + 1),
      (∑ j ∈ Finset.range (k + 1), F k j) =
        ∑ j ∈ Finset.range (n + 1), if j ≤ k then F k j else 0 := fun k hk ↦ by
    rw [Finset.mem_range] at hk; rw [← Finset.sum_filter]
    exact Finset.sum_congr (by ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega)
      fun _ _ ↦ rfl
  have hR : ∀ j ∈ Finset.range (n + 1),
      (∑ k ∈ Finset.Icc j n, F k j) =
        ∑ k ∈ Finset.range (n + 1), if j ≤ k then F k j else 0 := fun j hj ↦ by
    rw [Finset.mem_range] at hj; rw [← Finset.sum_filter]
    exact Finset.sum_congr
      (by ext k; simp only [Finset.mem_Icc, Finset.mem_range, Finset.mem_filter]; omega)
      fun _ _ ↦ rfl
  rw [Finset.sum_congr rfl hL, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j hj ↦ (hR j hj).symm

/-- Bounded binomial inversion over an additive commutative group $G$:
$a_n = \sum_{k=0}^n (-1)^{n-k} \binom{n}{k} b_k$ for all $n \le N$ if and only if
$b_n = \sum_{k=0}^n \binom{n}{k} a_k$ for all $n \le N$. -/
theorem binomial_inversion_le_iff {G : Type*} [AddCommGroup G] (a b : ℕ → G) (N : ℕ) :
    (∀ n ≤ N, a n = ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) • b k) ↔
      (∀ n ≤ N, b n = ∑ k ∈ Finset.range (n + 1), (n.choose k) • a k) := by
  constructor
  · intro ha n hn
    have hexp : ∑ k ∈ Finset.range (n + 1), (n.choose k) • a k =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
          ((n.choose k : ℤ) * ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ))) • b j := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [ha k ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hn), Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← natCast_zsmul, smul_smul]
    rw [hexp, sum_range_sum_range_swap]
    have hinner : ∀ j ∈ Finset.range (n + 1),
        (∑ k ∈ Finset.Icc j n,
            ((n.choose k : ℤ) * ((-1 : ℤ) ^ (k - j) * (k.choose j : ℤ))) • b j) =
          if j = n then b j else 0 := fun j hj ↦ by
      rw [← Finset.sum_smul,
        sum_Icc_choose_mul_neg_one_pow_choose (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner]; simp [Finset.sum_ite_eq']
  · intro hb n hn
    have hexp : ∑ k ∈ Finset.range (n + 1), ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) • b k =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1),
          (((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) * (k.choose j : ℤ)) • a j := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hb k ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hn), Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [← natCast_zsmul, smul_smul]
    rw [hexp, sum_range_sum_range_swap]
    have hinner : ∀ j ∈ Finset.range (n + 1),
        (∑ k ∈ Finset.Icc j n,
            (((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) * (k.choose j : ℤ)) • a j) =
          if j = n then a j else 0 := fun j hj ↦ by
      rw [← Finset.sum_smul,
        sum_Icc_neg_one_pow_choose_mul_choose (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl hinner]; simp [Finset.sum_ite_eq']

/-- Global binomial inversion over an additive commutative group $G$:
$a_n = \sum_{k=0}^n (-1)^{n-k} \binom{n}{k} b_k$ for all $n \in \mathbb{N}$ if and only if
$b_n = \sum_{k=0}^n \binom{n}{k} a_k$ for all $n \in \mathbb{N}$. -/
theorem binomial_inversion_iff {G : Type*} [AddCommGroup G] (a b : ℕ → G) :
    (∀ n, a n = ∑ k ∈ Finset.range (n + 1),
        ((-1 : ℤ) ^ (n - k) * (n.choose k : ℤ)) • b k) ↔
      (∀ n, b n = ∑ k ∈ Finset.range (n + 1), (n.choose k) • a k) :=
  ⟨fun h n ↦ (binomial_inversion_le_iff a b n).mp (fun k _ ↦ h k) n le_rfl,
   fun h n ↦ (binomial_inversion_le_iff a b n).mpr (fun k _ ↦ h k) n le_rfl⟩

/-- Bounded binomial inversion over a commutative ring $R$. -/
theorem binomial_inversion_ring_le_iff {R : Type*} [CommRing R] (a b : ℕ → R) (N : ℕ) :
    (∀ n ≤ N, a n = ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (n.choose k : R) * b k) ↔
      (∀ n ≤ N, b n = ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a k) := by
  simpa [zsmul_eq_mul, nsmul_eq_mul] using binomial_inversion_le_iff a b N

/-- Global binomial inversion over a commutative ring $R$:
$a_n = \sum_{k=0}^n (-1)^{n-k} \binom{n}{k} b_k$ for all $n \in \mathbb{N}$ if and only if
$b_n = \sum_{k=0}^n \binom{n}{k} a_k$ for all $n \in \mathbb{N}$. -/
theorem binomial_inversion_ring_iff {R : Type*} [CommRing R] (a b : ℕ → R) :
    (∀ n, a n = ∑ k ∈ Finset.range (n + 1), (-1 : R) ^ (n - k) * (n.choose k : R) * b k) ↔
      (∀ n, b n = ∑ k ∈ Finset.range (n + 1), (n.choose k : R) * a k) := by
  simpa [zsmul_eq_mul, nsmul_eq_mul] using binomial_inversion_iff a b

/-- Concrete non-vacuity and parameter-separation witness at $\lambda = 2$ versus $\lambda = 0$
across `degPolylog`, `degHarmonic`, `degHarmonicOrder`, `altDegHarmonicOrder`, and
`degHyperharmonic`. -/
theorem degSpecialFunctions_witness :
    degPolylog 1 2 (1 / 2) = 3 / 8 ∧
    degHarmonic 2 2 = 1 / 2 ∧ degHarmonic 0 2 = 3 / 2 ∧
    degHarmonicOrder 2 2 2 = 3 / 4 ∧ degHarmonicOrder 0 2 2 = 5 / 4 ∧
    altDegHarmonicOrder 2 1 2 = 5 / 2 ∧ altDegHarmonicOrder 0 1 2 = 3 / 2 ∧
    degHyperharmonic 2 2 2 = 3 / 2 ∧ degHyperharmonic 2 0 2 = 5 / 2 := by
  have hk2 : degPolylogKernel 2 2 = -1 := by
    rw [degPolylogKernel_succ_succ 2 0, degPolylogKernel_one]; norm_num
  have hl2 : degLogKernel 2 2 = 1 := by
    rw [degLogKernel_succ_succ 2 0, degLogKernel_one]; norm_num
  have hh2 : degHarmonic 2 2 = 1 / 2 := by
    rw [degHarmonic_succ 2 1, degHarmonic_one, hk2]; norm_num
  have hh0 : degHarmonic 0 2 = 3 / 2 := by rw [degHarmonic_zero_left]; norm_num
  refine ⟨?_, hh2, hh0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [degPolylog_one_left, degLogOneAdd_of_ne_zero (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num
  · rw [degHarmonicOrder_succ 2 2 1, degHarmonicOrder_one_right, hk2]; norm_num
  · rw [degHarmonicOrder_zero_left, Harmonic.genHarmonic_natCast,
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton]
    norm_num
  · rw [altDegHarmonicOrder_def, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self,
      Finset.sum_singleton, degLogKernel_one, hl2]
    norm_num
  · rw [altDegHarmonicOrder_zero_left, altHarmonicOrder_one_left]; norm_num
  · rw [degHyperharmonic_succ_left, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self,
      Finset.sum_singleton]
    simp only [degHyperharmonic_one_left, Nat.reduceAdd, degHarmonic_one, hh2]
    norm_num
  · rw [degHyperharmonic_zero_param, PaperLib.Harmonic.hyperharmonic_succ_left,
      Finset.sum_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.sum_singleton,
      PaperLib.Harmonic.hyperharmonic_one_left]
    norm_num

end Papers.arxiv_2308_00901

end
