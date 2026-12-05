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

public import Papers.arxiv_2308_00901.CombinatorialIdentities
public import Papers.arxiv_2308_00901.ZetaIntegral

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Generating Functions for Higher-Order Degenerate Harmonic and Hyperharmonic Numbers

This module formalizes the power-series generating functions and reciprocal-argument polylogarithm
expansions for higher-order degenerate harmonic numbers, alternating degenerate harmonic numbers,
and higher-order degenerate hyperharmonic numbers from Section 2 of Taekyun Kim and Dae San Kim,
*Higher-order degenerate harmonic numbers related to degenerate Riemann zeta function*
(`arXiv:2308.00901v1`), under standard Lean axioms:

- Full binomial-harmonic power-series expansion of $-\frac{1}{t}\log_\lambda(1 - t)$ on the
  punctured unit interval $0 < |t| < 1$.
- Generating function $\sum_{n=1}^\infty H_{n,\lambda}(\alpha) t^n =
  \frac{\mathrm{Li}_{\alpha,\lambda}(t)}{1 - t}$ of the higher-order degenerate harmonic numbers on
  $|t| < 1$, together with its classical $\lambda = 0$ specialization.
- Generating function $\sum_{n=1}^\infty H_{n,\lambda}^{(r)}(\alpha) t^n =
  \frac{\mathrm{Li}_{\alpha,\lambda}(t)}{(1 - t)^r}$ of the higher-order degenerate hyperharmonic
  numbers on $|t| < 1$ for all $r, \alpha \in \mathbb{N}$, and its weight-$1$ specialization to
  $H_{n,\lambda}^{(r)}$.
- Generating function $\sum_{n=1}^\infty \overline{H}_{n,\lambda}(\alpha) t^n =
  -\frac{\mathrm{Li}_{\alpha,\lambda}(-t / (1 - t))}{1 - t}$ of the alternating higher-order
  degenerate harmonic numbers across the entire open unit interval $|t| < 1$ (proved by term-by-term
  integration and the fundamental theorem of calculus across all weights $\alpha \in \mathbb{N}$),
  together with the outer geometric-polylogarithm expansion on $t < 1 / 2$ and the classical
  $\lambda = 0$ specialization.
- Reciprocal-argument polylogarithm expansions of $\mathrm{Li}_{\alpha,\lambda}(t / (1 + t))$ for
  $\alpha \ge 1$ and $\mathrm{Li}_{2,\lambda}(t / (1 + t))$ across the full open unit interval
  $|t| < 1$, both as single alternating harmonic series and as binomial convolution series.
- A joint non-vacuity benchmark at the non-integer parameter $\lambda = 1 / 2$ verifying that all
  series remain non-terminating and that all hypotheses and conclusions across Section 2 hold
  simultaneously (including at $t = 3 / 4$ where $|t| < 1$ while $|-t / (1 - t)| = 3 > 1$).

## Main declarations

- `Papers.arxiv_2308_00901.degPolylogKernel_succ_div_factorial_eq_mul_sum`,
  `Papers.arxiv_2308_00901.hasSum_mul_sum_degHarmonic_neg_mul_pow`,
  `Papers.arxiv_2308_00901.tsum_mul_sum_degHarmonic_neg_mul_pow`:
  full binomial-harmonic power series of $-\log_\lambda(1 - t) / t$.
- `Papers.arxiv_2308_00901.hasSum_degHarmonicOrder_mul_pow`,
  `Papers.arxiv_2308_00901.tsum_degHarmonicOrder_mul_pow`,
  `Papers.arxiv_2308_00901.hasSum_genHarmonic_mul_pow`,
  `Papers.arxiv_2308_00901.tsum_genHarmonic_mul_pow`:
  generating series of $H_{n,\lambda}(\alpha)$ and $H_n(\alpha)$ on $|t| < 1$.
- `Papers.arxiv_2308_00901.hasSum_degHyperharmonicOrder_mul_pow`,
  `Papers.arxiv_2308_00901.tsum_degHyperharmonicOrder_mul_pow`,
  `Papers.arxiv_2308_00901.hasSum_degHyperharmonic_mul_pow`,
  `Papers.arxiv_2308_00901.tsum_degHyperharmonic_mul_pow`:
  generating series of $H_{n,\lambda}^{(r)}(\alpha)$ and $H_{n,\lambda}^{(r)}$ on $|t| < 1$.
- `Papers.arxiv_2308_00901.altDegHarmonicOrder_one_right`,
  `Papers.arxiv_2308_00901.lt_one_and_abs_neg_div_one_sub_lt_one_iff`,
  `Papers.arxiv_2308_00901.hasSum_degLogKernel_mul_pow_div_one_sub_pow`,
  `Papers.arxiv_2308_00901.hasSum_degLogKernel_mul_pow_div_one_sub_pow_of_lt_half`,
  `Papers.arxiv_2308_00901.tsum_degLogKernel_mul_pow_div_one_sub_pow`,
  `Papers.arxiv_2308_00901.hasSum_altDegHarmonicOrder_div_mul_pow`,
  `Papers.arxiv_2308_00901.tsum_altDegHarmonicOrder_div_mul_pow`,
  `Papers.arxiv_2308_00901.hasSum_altDegHarmonicOrder_mul_pow`,
  `Papers.arxiv_2308_00901.tsum_altDegHarmonicOrder_mul_pow`,
  `Papers.arxiv_2308_00901.hasSum_altHarmonicOrder_mul_pow`,
  `Papers.arxiv_2308_00901.tsum_altHarmonicOrder_mul_pow`:
  generating series of $\overline{H}_{n,\lambda}(\alpha)$ and $\overline{H}_n(\alpha)$ on
  $|t| < 1$.
- `Papers.arxiv_2308_00901.hasSum_neg_one_pow_mul_altDegHarmonicOrder_pred_div_mul_pow`,
  `Papers.arxiv_2308_00901.tsum_neg_one_pow_mul_altDegHarmonicOrder_pred_div_mul_pow`,
  `Papers.arxiv_2308_00901.hasSum_sum_degHarmonicOrder_choose_mul_pow`,
  `Papers.arxiv_2308_00901.tsum_sum_degHarmonicOrder_choose_mul_pow`,
  `Papers.arxiv_2308_00901.hasSum_neg_one_pow_div_mul_degHarmonic_neg_mul_pow`,
  `Papers.arxiv_2308_00901.tsum_neg_one_pow_div_mul_degHarmonic_neg_mul_pow`,
  `Papers.arxiv_2308_00901.hasSum_sum_choose_degHarmonicOrder_two_mul_pow`,
  `Papers.arxiv_2308_00901.tsum_sum_choose_degHarmonicOrder_two_mul_pow`:
  power-series expansions of $\mathrm{Li}_{\alpha,\lambda}(t / (1 + t))$ and
  $\mathrm{Li}_{2,\lambda}(t / (1 + t))$ on $|t| < 1$.
- `Papers.arxiv_2308_00901.intended_domain_joint_witness`:
  joint intended-domain non-vacuity benchmark at $\lambda = 1 / 2$.

## Source correspondence

Source file: `main.tex` (`arXiv:2308.00901v1`):

- Equation (16), full display (lines 165--171):
  `degPolylogKernel_succ_div_factorial_eq_mul_sum`,
  `hasSum_mul_sum_degHarmonic_neg_mul_pow`,
  `tsum_mul_sum_degHarmonic_neg_mul_pow`.
- Equations (23)--(24) and Theorem 4 (lines 216--227):
  `hasSum_degHarmonicOrder_mul_pow`, `tsum_degHarmonicOrder_mul_pow`,
  `hasSum_genHarmonic_mul_pow`, `tsum_genHarmonic_mul_pow`.
- Equations (25)--(26) (lines 229--241):
  `hasSum_neg_one_pow_div_mul_degHarmonic_neg_mul_pow`,
  `tsum_neg_one_pow_div_mul_degHarmonic_neg_mul_pow`,
  `hasSum_sum_choose_degHarmonicOrder_two_mul_pow`,
  `tsum_sum_choose_degHarmonicOrder_two_mul_pow`.
- Equations (31)--(32-1) and Theorem 6 (lines 270--288):
  `altDegHarmonicOrder_one_right`,
  `lt_one_and_abs_neg_div_one_sub_lt_one_iff`,
  `hasSum_degLogKernel_mul_pow_div_one_sub_pow`,
  `hasSum_degLogKernel_mul_pow_div_one_sub_pow_of_lt_half`,
  `tsum_degLogKernel_mul_pow_div_one_sub_pow`,
  `hasSum_altDegHarmonicOrder_div_mul_pow`, `tsum_altDegHarmonicOrder_div_mul_pow`,
  `hasSum_altDegHarmonicOrder_mul_pow`, `tsum_altDegHarmonicOrder_mul_pow`,
  `hasSum_altHarmonicOrder_mul_pow`, `tsum_altHarmonicOrder_mul_pow`.
- Equations (33)--(34) (lines 291--302):
  `hasSum_neg_one_pow_mul_altDegHarmonicOrder_pred_div_mul_pow`,
  `tsum_neg_one_pow_mul_altDegHarmonicOrder_pred_div_mul_pow`,
  `hasSum_sum_degHarmonicOrder_choose_mul_pow`,
  `tsum_sum_degHarmonicOrder_choose_mul_pow`.
- Equations (37)--(38) and Theorem 8 (lines 326--338):
  `hasSum_degHyperharmonicOrder_mul_pow`, `tsum_degHyperharmonicOrder_mul_pow`,
  `hasSum_degHyperharmonic_mul_pow`, `tsum_degHyperharmonic_mul_pow`.
- Joint intended-domain benchmark across Theorems 1--8 and Equation (39):
  `intended_domain_joint_witness`.

## Formalization Notes

None.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology Interval

namespace Papers.arxiv_2308_00901

/-! ### 1. Binomial-Harmonic Power-Series Expansion of `-log_λ(1 - t) / t` -/

/-- Coefficient identity expressing $\frac{\mathrm{degPolylogKernel}(\lambda, n + 1)}{(n + 1)!}$
as $(n + 1) \sum_{m=0}^n (-1)^m \frac{H_{m+1,-\lambda}}{m + 1} \binom{n}{m}$ for all
$\lambda \in \mathbb{R}$ and $n \in \mathbb{N}$. -/
theorem degPolylogKernel_succ_div_factorial_eq_mul_sum (lam : ℝ) (n : ℕ) :
    degPolylogKernel lam (n + 1) / ((n + 1).factorial : ℝ) =
      (n + 1 : ℝ) *
        ∑ m ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ m * (degHarmonic (-lam) (m + 1) / (m + 1 : ℝ)) * (n.choose m : ℝ) := by
  have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hrewrite :
      degPolylogKernel lam (n + 1) / ((n + 1).factorial : ℝ) =
        (n + 1 : ℝ) * ((-1 : ℝ) ^ n *
          (degLogKernel lam (n + 1) / (((n + 1 : ℝ) ^ 2) * (n.factorial : ℝ)))) := by
    rw [degPolylogKernel_eq_neg_one_pow_mul_degLogKernel lam (by omega : 1 ≤ n + 1),
      Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp [hn1, hnf]
  rw [hrewrite, degLogKernel_succ_div_sq_mul_factorial_eq_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - m) = (-1 : ℝ) ^ m := by
    have hsplit : n = (n - m) + m := (Nat.sub_add_cancel hmn).symm
    have hsq : (-1 : ℝ) ^ (n - m) * (-1 : ℝ) ^ (n - m) = 1 := by rw [← mul_pow]; norm_num
    calc
      (-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - m)
        = (-1 : ℝ) ^ ((n - m) + m) * (-1 : ℝ) ^ (n - m) := by rw [← hsplit]
      _ = ((-1 : ℝ) ^ (n - m) * (-1 : ℝ) ^ (n - m)) * (-1 : ℝ) ^ m := by rw [pow_add]; ring
      _ = (-1 : ℝ) ^ m := by rw [hsq, one_mul]
  calc
    (-1 : ℝ) ^ n * ((-1 : ℝ) ^ (n - m) * (n.choose m : ℝ) *
        (degHarmonic (-lam) (m + 1) / (m + 1 : ℝ)))
      = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n - m)) *
          (degHarmonic (-lam) (m + 1) / (m + 1 : ℝ)) * (n.choose m : ℝ) := by ring
    _ = (-1 : ℝ) ^ m * (degHarmonic (-lam) (m + 1) / (m + 1 : ℝ)) * (n.choose m : ℝ) := by
          rw [hpow]

/-- Power-series expansion
$\sum_{n=0}^\infty (n + 1) \bigl(\sum_{m=0}^n (-1)^m \frac{H_{m+1,-\lambda}}{m + 1}
\binom{n}{m}\bigr) t^n = -\frac{\log_\lambda(1 - t)}{t}$ for all $\lambda \in \mathbb{R}$,
$|t| < 1$, and $t \neq 0$. -/
theorem hasSum_mul_sum_degHarmonic_neg_mul_pow (lam : ℝ) {t : ℝ} (ht : |t| < 1) (ht0 : t ≠ 0) :
    HasSum
      (fun n : ℕ ↦
        (n + 1 : ℝ) *
          (∑ m ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ m * (degHarmonic (-lam) (m + 1) / (m + 1 : ℝ)) * (n.choose m : ℝ)) *
          t ^ n)
      (-degLogOneAdd lam (-t) / t) :=
  (hasSum_degPolylogKernel_div_factorial_mul_pow lam ht ht0).congr_fun fun n ↦ by
    rw [degPolylogKernel_succ_div_factorial_eq_mul_sum]

/-- `tsum` form of the binomial-harmonic power-series expansion of $-\frac{\log_\lambda(1 - t)}{t}$
for $|t| < 1$ and $t \neq 0$. -/
theorem tsum_mul_sum_degHarmonic_neg_mul_pow (lam : ℝ) {t : ℝ} (ht : |t| < 1) (ht0 : t ≠ 0) :
    (∑' n : ℕ,
      (n + 1 : ℝ) *
        (∑ m ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ m * (degHarmonic (-lam) (m + 1) / (m + 1 : ℝ)) * (n.choose m : ℝ)) *
        t ^ n) =
      -degLogOneAdd lam (-t) / t :=
  (hasSum_mul_sum_degHarmonic_neg_mul_pow lam ht ht0).tsum_eq

/-! ### 2. Generating Function of Higher-Order Degenerate Harmonic Numbers -/

/-- Generating series of the higher-order degenerate harmonic numbers:
$\sum_{n=0}^\infty H_{n+1,\lambda}(\alpha) t^{n+1} = \frac{\mathrm{Li}_{\alpha,\lambda}(t)}{1 - t}$
for all $\lambda \in \mathbb{R}$, $\alpha \in \mathbb{N}$, and $|t| < 1$. -/
theorem hasSum_degHarmonicOrder_mul_pow (lam : ℝ) (α : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ degHarmonicOrder lam α (n + 1) * t ^ (n + 1))
      (degPolylog α lam t / (1 - t)) := by
  let c : ℕ → ℝ := fun k ↦ degPolylogKernel lam k / (((k : ℝ) ^ α) * ((k - 1).factorial : ℝ))
  have hc : HasSum (fun k : ℕ ↦ c (k + 1) * t ^ (k + 1)) (degPolylog α lam t) :=
    (hasSum_degPolylog α lam ht).congr_fun fun k ↦ by
      dsimp only [c]
      rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
  refine (hasSum_sum_Icc_mul_pow_of_hasSum ht hc).congr_fun fun n ↦ ?_
  rw [← degHarmonicOrder_def]

/-- `tsum` form $\sum_{n=0}^\infty H_{n+1,\lambda}(\alpha) t^{n+1} =
\frac{\mathrm{Li}_{\alpha,\lambda}(t)}{1 - t}$ for $|t| < 1$. -/
theorem tsum_degHarmonicOrder_mul_pow (lam : ℝ) (α : ℕ) {t : ℝ} (ht : |t| < 1) :
    (∑' n : ℕ, degHarmonicOrder lam α (n + 1) * t ^ (n + 1)) =
      degPolylog α lam t / (1 - t) :=
  (hasSum_degHarmonicOrder_mul_pow lam α ht).tsum_eq

/-- Classical $\lambda = 0$ specialization: generating series
$\sum_{n=0}^\infty H_{n+1}(\alpha) t^{n+1} = \frac{\mathrm{Li}_{\alpha,0}(t)}{1 - t}$ for
$\alpha \in \mathbb{N}$ and $|t| < 1$. -/
theorem hasSum_genHarmonic_mul_pow (α : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ Harmonic.genHarmonic (n + 1) (α : ℝ) * t ^ (n + 1))
      (degPolylog α 0 t / (1 - t)) := by
  simpa only [degHarmonicOrder_zero_left] using hasSum_degHarmonicOrder_mul_pow 0 α ht

/-- `tsum` form of the classical higher-order harmonic generating series on $|t| < 1$. -/
theorem tsum_genHarmonic_mul_pow (α : ℕ) {t : ℝ} (ht : |t| < 1) :
    (∑' n : ℕ, Harmonic.genHarmonic (n + 1) (α : ℝ) * t ^ (n + 1)) =
      degPolylog α 0 t / (1 - t) :=
  (hasSum_genHarmonic_mul_pow α ht).tsum_eq

/-! ### 3. Generating Function of Higher-Order Degenerate Hyperharmonic Numbers -/

/-- Generating series of the higher-order degenerate hyperharmonic numbers:
$\sum_{n=0}^\infty H_{n+1,\lambda}^{(r)}(\alpha) t^{n+1} =
\frac{\mathrm{Li}_{\alpha,\lambda}(t)}{(1 - t)^r}$ for all $r, \alpha \in \mathbb{N}$,
$\lambda \in \mathbb{R}$, and $|t| < 1$. -/
theorem hasSum_degHyperharmonicOrder_mul_pow (r : ℕ) (lam : ℝ) (α : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ degHyperharmonicOrder r lam α (n + 1) * t ^ (n + 1))
      (degPolylog α lam t / (1 - t) ^ r) := by
  induction r with
  | zero =>
    rw [pow_zero, div_one]
    refine (hasSum_degPolylog α lam ht).congr_fun fun n ↦ ?_
    rw [degHyperharmonicOrder_zero_left]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    ring
  | succ r ih =>
    have hstep := hasSum_sum_Icc_mul_pow_of_hasSum (c := degHyperharmonicOrder r lam α) ht ih
    rw [div_div, ← pow_succ] at hstep
    refine hstep.congr_fun fun n ↦ ?_
    rw [← degHyperharmonicOrder_succ_left]

/-- `tsum` form $\sum_{n=0}^\infty H_{n+1,\lambda}^{(r)}(\alpha) t^{n+1} =
\frac{\mathrm{Li}_{\alpha,\lambda}(t)}{(1 - t)^r}$ for $|t| < 1$. -/
theorem tsum_degHyperharmonicOrder_mul_pow (r : ℕ) (lam : ℝ) (α : ℕ) {t : ℝ} (ht : |t| < 1) :
    (∑' n : ℕ, degHyperharmonicOrder r lam α (n + 1) * t ^ (n + 1)) =
      degPolylog α lam t / (1 - t) ^ r :=
  (hasSum_degHyperharmonicOrder_mul_pow r lam α ht).tsum_eq

/-- Weight-$1$ specialization: generating series
$\sum_{n=0}^\infty H_{n+1,\lambda}^{(r)} t^{n+1} = -\frac{\log_\lambda(1 - t)}{(1 - t)^r}$ for all
$r \in \mathbb{N}$, $\lambda \in \mathbb{R}$, and $|t| < 1$. -/
theorem hasSum_degHyperharmonic_mul_pow (r : ℕ) (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ degHyperharmonic r lam (n + 1) * t ^ (n + 1))
      (-degLogOneAdd lam (-t) / (1 - t) ^ r) := by
  have h := hasSum_degHyperharmonicOrder_mul_pow r lam 1 ht
  rw [degPolylog_one_left] at h
  exact h.congr_fun fun n ↦ by rw [← degHyperharmonic_def]

/-- `tsum` form $\sum_{n=0}^\infty H_{n+1,\lambda}^{(r)} t^{n+1} =
-\frac{\log_\lambda(1 - t)}{(1 - t)^r}$ for $|t| < 1$. -/
theorem tsum_degHyperharmonic_mul_pow (r : ℕ) (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    (∑' n : ℕ, degHyperharmonic r lam (n + 1) * t ^ (n + 1)) =
      -degLogOneAdd lam (-t) / (1 - t) ^ r :=
  (hasSum_degHyperharmonic_mul_pow r lam ht).tsum_eq

/-! ### 4. Generating Functions of `altDegHarmonicOrder` and Reciprocal Polylogarithms -/

/-- Evaluation $\overline{H}_{1,\lambda}(\alpha) = 1$ for all $\lambda \in \mathbb{R}$ and
$\alpha \in \mathbb{N}$. -/
@[simp, grind =] theorem altDegHarmonicOrder_one_right (lam : ℝ) (α : ℕ) :
    altDegHarmonicOrder lam α 1 = 1 := by
  rw [altDegHarmonicOrder_def, Finset.Icc_self, Finset.sum_singleton]
  simp

/-- Equivalence characterizing the real convergence domain of the outer polylogarithm series in
$-t / (1 - t)$: $t < 1$ and $|-t / (1 - t)| < 1$ hold if and only if $t < 1 / 2$. -/
theorem lt_one_and_abs_neg_div_one_sub_lt_one_iff {t : ℝ} :
    (t < 1 ∧ |-t / (1 - t)| < 1) ↔ t < 1 / 2 := by
  constructor
  · rintro ⟨ht1, htu⟩
    have hpos : 0 < 1 - t := sub_pos.mpr ht1
    rw [abs_div, abs_neg, abs_of_pos hpos, div_lt_one hpos] at htu
    linarith [le_abs_self t]
  · intro ht
    have ht1 : t < 1 := by linarith
    have hpos : 0 < 1 - t := sub_pos.mpr ht1
    refine ⟨ht1, ?_⟩
    rw [abs_div, abs_neg, abs_of_pos hpos, div_lt_one hpos, abs_lt]
    constructor <;> linarith

/-- Outer polylogarithm expansion
$\sum_{k=0}^\infty \frac{\mathrm{degLogKernel}(\lambda, k + 1)}{k!\, (k + 1)^\alpha}
\frac{t^{k + 1}}{(1 - t)^{k + 2}} = -\frac{\mathrm{Li}_{\alpha,\lambda}(-t / (1 - t))}{1 - t}$
when $t < 1$ and $|-t / (1 - t)| < 1$. -/
theorem hasSum_degLogKernel_mul_pow_div_one_sub_pow (lam : ℝ) (α : ℕ) {t : ℝ} (ht1 : t < 1)
    (htu : |-t / (1 - t)| < 1) :
    HasSum
      (fun k : ℕ ↦
        degLogKernel lam (k + 1) / ((k.factorial : ℝ) * ((k + 1 : ℝ) ^ α)) *
          t ^ (k + 1) / (1 - t) ^ (k + 2))
      (-degPolylog α lam (-t / (1 - t)) / (1 - t)) := by
  have h1t : 1 - t ≠ 0 := (sub_pos.mpr ht1).ne'
  have h := ((hasSum_degPolylog α lam htu).neg).div_const (1 - t)
  refine h.congr_fun fun k ↦ ?_
  have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hk1 : ((k : ℝ) + 1) ^ α ≠ 0 := pow_ne_zero α (by positivity)
  have h1tk : (1 - t) ^ (k + 1) ≠ 0 := pow_ne_zero _ h1t
  have hpow : (-t / (1 - t)) ^ (k + 1) = -((-1 : ℝ) ^ k * t ^ (k + 1)) / (1 - t) ^ (k + 1) := by
    rw [div_pow, neg_eq_neg_one_mul t, mul_pow, pow_succ (-1 : ℝ) k]; ring
  rw [degLogKernel_eq_neg_one_pow_mul_degPolylogKernel lam (by omega : 1 ≤ k + 1),
    Nat.add_sub_cancel, hpow, pow_succ (1 - t) (k + 1)]
  field_simp [h1t, h1tk, hkf, hk1]

/-- Specialization of `hasSum_degLogKernel_mul_pow_div_one_sub_pow` to the explicit half-line
$t < 1 / 2$. -/
theorem hasSum_degLogKernel_mul_pow_div_one_sub_pow_of_lt_half (lam : ℝ) (α : ℕ) {t : ℝ}
    (ht : t < 1 / 2) :
    HasSum
      (fun k : ℕ ↦
        degLogKernel lam (k + 1) / ((k.factorial : ℝ) * ((k + 1 : ℝ) ^ α)) *
          t ^ (k + 1) / (1 - t) ^ (k + 2))
      (-degPolylog α lam (-t / (1 - t)) / (1 - t)) := by
  obtain ⟨ht1, htu⟩ := lt_one_and_abs_neg_div_one_sub_lt_one_iff.mpr ht
  exact hasSum_degLogKernel_mul_pow_div_one_sub_pow lam α ht1 htu

/-- `tsum` form of the outer polylogarithm expansion of
$-\frac{\mathrm{Li}_{\alpha,\lambda}(-t / (1 - t))}{1 - t}$ for $t < 1 / 2$. -/
theorem tsum_degLogKernel_mul_pow_div_one_sub_pow (lam : ℝ) (α : ℕ) {t : ℝ} (ht : t < 1 / 2) :
    (∑' k : ℕ,
      degLogKernel lam (k + 1) / ((k.factorial : ℝ) * ((k + 1 : ℝ) ^ α)) *
        t ^ (k + 1) / (1 - t) ^ (k + 2)) =
      -degPolylog α lam (-t / (1 - t)) / (1 - t) :=
  (hasSum_degLogKernel_mul_pow_div_one_sub_pow_of_lt_half lam α ht).tsum_eq

private lemma summable_abs_altDegHarmonicOrder_mul_pow_succ (lam : ℝ) (α : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ |altDegHarmonicOrder lam α (n + 1)| * r ^ (n + 1)) := by
  have hr_abs : |r| < 1 := by rwa [abs_of_nonneg hr0]
  induction α with
  | zero =>
    have hmc :=
      (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := lam + 1) hr_abs).summable.norm
    refine (hmc.mul_right r).congr fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hr0, mul_assoc, ← pow_succ,
      altDegHarmonicOrder_zero_order lam (by omega : 1 ≤ n + 1), Nat.add_sub_cancel]
  | succ α ih =>
    have hdom := (hasSum_sum_Icc_mul_pow_of_hasSum
      (c := fun m : ℕ ↦ |altDegHarmonicOrder lam α m|) hr_abs ih.hasSum).summable
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hdom
    have hle : |altDegHarmonicOrder lam (α + 1) (n + 1)| ≤
        ∑ m ∈ Finset.Icc 1 (n + 1), |altDegHarmonicOrder lam α m| := by
      rw [altDegHarmonicOrder_succ_eq_sum_div]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hm).1
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < (m : ℝ))]
      exact div_le_self (abs_nonneg _) hm1
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg hr0 (n + 1))

private lemma summable_abs_altDegHarmonicOrder_mul_pow (lam : ℝ) (α : ℕ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ |altDegHarmonicOrder lam α (n + 1)| * r ^ n) := by
  let r' : ℝ := (r + 1) / 2
  have hr'_pos : 0 < r' := by dsimp [r']; linarith
  have hr'_lt : r' < 1 := by dsimp [r']; linarith
  have hle : r ≤ r' := by dsimp [r']; linarith
  have hs := (summable_abs_altDegHarmonicOrder_mul_pow_succ lam α hr'_pos.le hr'_lt).mul_right r'⁻¹
  have hs' : Summable (fun n : ℕ ↦ |altDegHarmonicOrder lam α (n + 1)| * r' ^ n) :=
    hs.congr fun n ↦ by rw [pow_succ, mul_assoc, mul_inv_cancel_right₀ hr'_pos.ne']
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hs'
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 hle n) (abs_nonneg _)

private noncomputable def negDivOneSub (s : ℝ) : ℝ := -s / (1 - s)

private noncomputable def altDegPolylogDeriv (lam : ℝ) (α : ℕ) (s : ℝ) : ℝ :=
  (if negDivOneSub s = 0 then (1 : ℝ) else degPolylog α lam (negDivOneSub s) / negDivOneSub s) *
    (1 / (1 - s) ^ 2)

private lemma negDivOneSub_lt_one {s : ℝ} (hs : s < 1) : negDivOneSub s < 1 := by
  have hpos : 0 < 1 - s := sub_pos.mpr hs
  have hsub : 1 - negDivOneSub s = (1 - s)⁻¹ := by
    dsimp [negDivOneSub]; field_simp [hpos.ne']; ring
  exact sub_pos.mp (hsub ▸ inv_pos.mpr hpos)

private lemma continuousOn_altDegPolylogDeriv (lam : ℝ) (α : ℕ) :
    ContinuousOn (altDegPolylogDeriv lam α) (Set.Iio 1) := by
  have hφ_cont : ContinuousOn negDivOneSub (Set.Iio 1) :=
    continuousOn_id.neg.div (continuousOn_const.sub continuousOn_id)
      fun _ hs ↦ (sub_pos.mpr hs).ne'
  have hφ_maps : Set.MapsTo negDivOneSub (Set.Iio 1) (Set.Iio 1) :=
    fun _ hs ↦ negDivOneSub_lt_one hs
  have hcomp : ContinuousOn
      (fun s : ℝ ↦ if negDivOneSub s = 0 then (1 : ℝ)
        else degPolylog α lam (negDivOneSub s) / negDivOneSub s)
      (Set.Iio 1) := (continuousOn_degPolylog_div α lam).comp hφ_cont hφ_maps
  have hfac : ContinuousOn (fun s : ℝ ↦ 1 / (1 - s) ^ 2) (Set.Iio 1) :=
    continuousOn_const.div ((continuousOn_const.sub continuousOn_id).pow 2)
      fun _ hs ↦ pow_ne_zero 2 (sub_pos.mpr hs).ne'
  exact hcomp.mul hfac

private lemma hasDerivAt_neg_degPolylog_succ_negDivOneSub (lam : ℝ) (α : ℕ) {s : ℝ} (hs : s < 1) :
    HasDerivAt (fun u : ℝ ↦ -degPolylog (α + 1) lam (negDivOneSub u))
      (altDegPolylogDeriv lam α s) s := by
  have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs).ne'
  have hφ : HasDerivAt negDivOneSub (-1 / (1 - s) ^ 2) s :=
    (((hasDerivAt_id' s).neg).div ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s))
      h1s).congr_deriv (by dsimp; ring)
  have hli := hasDerivAt_degPolylog_succ α lam (negDivOneSub_lt_one hs)
  have hcomp : HasDerivAt (fun u : ℝ ↦ degPolylog (α + 1) lam (negDivOneSub u))
      ((if negDivOneSub s = 0 then (1 : ℝ)
          else degPolylog α lam (negDivOneSub s) / negDivOneSub s) *
        (-1 / (1 - s) ^ 2)) s := hli.comp s hφ
  exact hcomp.neg.congr_deriv (by dsimp [altDegPolylogDeriv]; ring)

private lemma abs_le_of_mem_uIcc_zero {t u : ℝ} (hu : u ∈ Set.uIcc (0 : ℝ) t) : |u| ≤ |t| := by
  rcases le_total 0 t with h0t | ht0
  · rw [Set.uIcc_of_le h0t] at hu
    rw [abs_of_nonneg hu.1, abs_of_nonneg h0t]
    exact hu.2
  · rw [Set.uIcc_of_ge ht0] at hu
    rw [abs_of_nonpos hu.2, abs_of_nonpos ht0]
    linarith [hu.1]

private lemma hasSum_altDegHarmonicOrder_zero_mul_pow (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ altDegHarmonicOrder lam 0 (n + 1) * t ^ (n + 1))
      (-degPolylog 0 lam (-t / (1 - t)) / (1 - t)) := by
  have ht1 : t < 1 := (abs_lt.mp ht).2
  have hpos : 0 < 1 - t := sub_pos.mpr ht1
  have h1t : 1 - t ≠ 0 := hpos.ne'
  have h1_sub : 1 - (-t / (1 - t)) = (1 - t)⁻¹ := by field_simp [h1t]; ring
  have hmc :=
    (TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := lam + 1) ht).mul_right t
  have hval : (1 / (1 - t) ^ (lam + 1)) * t = -degPolylog 0 lam (-t / (1 - t)) / (1 - t) := by
    by_cases hlam : lam = 0
    · subst hlam
      simp only [degPolylog_zero_left, ↓reduceIte, zero_add, Real.rpow_one]
      rw [h1_sub]
      field_simp [h1t]
    · simp only [degPolylog_zero_left, hlam, ↓reduceIte]
      rw [h1_sub, Real.inv_rpow hpos.le, ← Real.rpow_neg hpos.le]
      have hrpow_ne : (1 - t) ^ (lam + 1) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
      have hrpow_prod : (1 - t) ^ (lam + 1) * (1 - t) ^ (-(lam - 1)) = (1 - t) ^ 2 := by
        rw [← Real.rpow_add hpos, show (lam + 1) + -(lam - 1) = (2 : ℝ) by ring, Real.rpow_two]
      field_simp [h1t, hrpow_ne]
      linear_combination t * hrpow_prod.symm
  rw [← hval]
  refine hmc.congr_fun fun n ↦ ?_
  rw [altDegHarmonicOrder_zero_order lam (by omega : 1 ≤ n + 1), Nat.add_sub_cancel, pow_succ]
  ring

private lemma hasSum_altDegHarmonicOrder_step (lam : ℝ) (α : ℕ)
    (ih : ∀ {s : ℝ}, |s| < 1 →
      HasSum (fun n : ℕ ↦ altDegHarmonicOrder lam α (n + 1) * s ^ (n + 1))
        (-degPolylog α lam (-s / (1 - s)) / (1 - s)))
    {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ altDegHarmonicOrder lam α (n + 1) / (n + 1 : ℝ) * t ^ (n + 1))
      (-degPolylog (α + 1) lam (-t / (1 - t))) := by
  let F : ℕ → ℝ → ℝ := fun n s ↦ altDegHarmonicOrder lam α (n + 1) * s ^ n
  have hsum_dom : Summable fun n : ℕ ↦ |altDegHarmonicOrder lam α (n + 1)| * |t| ^ n :=
    summable_abs_altDegHarmonicOrder_mul_pow lam α (abs_nonneg t) ht
  have hu_abs : ∀ u ∈ Ι (0 : ℝ) t, |u| ≤ |t| :=
    fun _ hu ↦ abs_le_of_mem_uIcc_zero (Set.uIoc_subset_uIcc hu)
  have hdct := intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume) (a := (0 : ℝ)) (b := t) (f := altDegPolylogDeriv lam α)
    (fun n _ ↦ |altDegHarmonicOrder lam α (n + 1)| * |t| ^ n)
    (fun n ↦ (by fun_prop : Continuous (F n)).aestronglyMeasurable)
    (fun n ↦ ae_of_all _ fun u hu ↦ by
      change |altDegHarmonicOrder lam α (n + 1) * u ^ n| ≤
        |altDegHarmonicOrder lam α (n + 1)| * |t| ^ n
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg u) (hu_abs u hu) n) (abs_nonneg _))
    (ae_of_all _ fun _ _ ↦ hsum_dom) intervalIntegrable_const
    (ae_of_all _ fun u hu ↦ by
      have hu_lt : |u| < 1 := (hu_abs u hu).trans_lt ht
      by_cases hu0 : u = 0
      · subst hu0
        have hS0 : altDegPolylogDeriv lam α 0 = 1 := by simp [altDegPolylogDeriv, negDivOneSub]
        rw [hS0]
        simpa [F] using
          (hasSum_single 0 fun n hn ↦ by dsimp [F]; simp [zero_pow hn] :
            HasSum (fun n : ℕ ↦ F n 0) (F 0 0))
      · have h1u : 1 - u ≠ 0 := (sub_pos.mpr (abs_lt.mp hu_lt).2).ne'
        have hφ_ne : negDivOneSub u ≠ 0 :=
          div_ne_zero (neg_ne_zero.mpr hu0) h1u
        have hSu : altDegPolylogDeriv lam α u =
            (-degPolylog α lam (-u / (1 - u)) / (1 - u)) / u := by
          dsimp [altDegPolylogDeriv]
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hφ_ne]
          dsimp [negDivOneSub]
          field_simp [hu0, h1u]
        rw [hSu]
        refine ((ih hu_lt).div_const u).congr_fun fun n ↦ ?_
        dsimp [F]
        rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hu0])
  have huIcc_lt : ∀ s ∈ Set.uIcc (0 : ℝ) t, s < 1 := fun s hs ↦
    (abs_lt.mp ((abs_le_of_mem_uIcc_zero hs).trans_lt ht)).2
  have hint_S : IntervalIntegrable (altDegPolylogDeriv lam α) volume 0 t :=
    ((continuousOn_altDegPolylogDeriv lam α).mono fun _ hs ↦ huIcc_lt _ hs).intervalIntegrable
  have hftc : (∫ s in (0 : ℝ)..t, altDegPolylogDeriv lam α s) =
      -degPolylog (α + 1) lam (-t / (1 - t)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hasDerivAt_neg_degPolylog_succ_negDivOneSub lam α (huIcc_lt s hs)) hint_S]
    simp [negDivOneSub]
  rw [hftc] at hdct
  refine hdct.congr_fun fun n ↦ ?_
  dsimp [F]
  rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero]
  ring

/-- Generating series of the alternating higher-order degenerate harmonic numbers across the entire
open unit interval:
$\sum_{n=0}^\infty \overline{H}_{n+1,\lambda}(\alpha) t^{n+1} =
-\frac{\mathrm{Li}_{\alpha,\lambda}(-t / (1 - t))}{1 - t}$ for all $\lambda \in \mathbb{R}$,
$\alpha \in \mathbb{N}$, and $|t| < 1$. -/
theorem hasSum_altDegHarmonicOrder_mul_pow (lam : ℝ) (α : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ altDegHarmonicOrder lam α (n + 1) * t ^ (n + 1))
      (-degPolylog α lam (-t / (1 - t)) / (1 - t)) := by
  induction α generalizing t with
  | zero => exact hasSum_altDegHarmonicOrder_zero_mul_pow lam ht
  | succ α ih =>
    have hdiv : HasSum
        (fun m : ℕ ↦ (altDegHarmonicOrder lam α (m + 1) / ((m + 1 : ℕ) : ℝ)) * t ^ (m + 1))
        (-degPolylog (α + 1) lam (-t / (1 - t))) := by
      simpa only [Nat.cast_add, Nat.cast_one] using
        hasSum_altDegHarmonicOrder_step lam α (fun hs ↦ ih hs) ht
    refine (hasSum_sum_Icc_mul_pow_of_hasSum
      (c := fun m : ℕ ↦ altDegHarmonicOrder lam α m / (m : ℝ)) ht hdiv).congr_fun fun n ↦ ?_
    rw [← altDegHarmonicOrder_succ_eq_sum_div]

/-- `tsum` form $\sum_{n=0}^\infty \overline{H}_{n+1,\lambda}(\alpha) t^{n+1} =
-\frac{\mathrm{Li}_{\alpha,\lambda}(-t / (1 - t))}{1 - t}$ for all $\lambda \in \mathbb{R}$,
$\alpha \in \mathbb{N}$, and $|t| < 1$. -/
theorem tsum_altDegHarmonicOrder_mul_pow (lam : ℝ) (α : ℕ) {t : ℝ} (ht : |t| < 1) :
    (∑' n : ℕ, altDegHarmonicOrder lam α (n + 1) * t ^ (n + 1)) =
      -degPolylog α lam (-t / (1 - t)) / (1 - t) :=
  (hasSum_altDegHarmonicOrder_mul_pow lam α ht).tsum_eq

/-- Divided generating series
$\sum_{n=0}^\infty \frac{\overline{H}_{n+1,\lambda}(\alpha)}{n + 1} t^{n+1} =
-\mathrm{Li}_{\alpha + 1, \lambda}(-t / (1 - t))$ for all $\lambda \in \mathbb{R}$,
$\alpha \in \mathbb{N}$, and $|t| < 1$. -/
theorem hasSum_altDegHarmonicOrder_div_mul_pow (lam : ℝ) (α : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ altDegHarmonicOrder lam α (n + 1) / (n + 1 : ℝ) * t ^ (n + 1))
      (-degPolylog (α + 1) lam (-t / (1 - t))) :=
  hasSum_altDegHarmonicOrder_step lam α (fun hs ↦ hasSum_altDegHarmonicOrder_mul_pow lam α hs) ht

/-- `tsum` form $\sum_{n=0}^\infty \frac{\overline{H}_{n+1,\lambda}(\alpha)}{n + 1} t^{n+1} =
-\mathrm{Li}_{\alpha + 1, \lambda}(-t / (1 - t))$ for $|t| < 1$. -/
theorem tsum_altDegHarmonicOrder_div_mul_pow (lam : ℝ) (α : ℕ) {t : ℝ} (ht : |t| < 1) :
    (∑' n : ℕ, altDegHarmonicOrder lam α (n + 1) / (n + 1 : ℝ) * t ^ (n + 1)) =
      -degPolylog (α + 1) lam (-t / (1 - t)) :=
  (hasSum_altDegHarmonicOrder_div_mul_pow lam α ht).tsum_eq

/-- Classical $\lambda = 0$ specialization: generating series
$\sum_{n=0}^\infty \overline{H}_{n+1}(\alpha) t^{n+1} =
-\frac{\mathrm{Li}_{\alpha,0}(-t / (1 - t))}{1 - t}$ for $\alpha \in \mathbb{N}$ and $|t| < 1$. -/
theorem hasSum_altHarmonicOrder_mul_pow (α : ℕ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ altHarmonicOrder α (n + 1) * t ^ (n + 1))
      (-degPolylog α 0 (-t / (1 - t)) / (1 - t)) := by
  simpa only [altDegHarmonicOrder_zero_left] using hasSum_altDegHarmonicOrder_mul_pow 0 α ht

/-- `tsum` form of the classical alternating higher-order harmonic generating series on
$|t| < 1$. -/
theorem tsum_altHarmonicOrder_mul_pow (α : ℕ) {t : ℝ} (ht : |t| < 1) :
    (∑' n : ℕ, altHarmonicOrder α (n + 1) * t ^ (n + 1)) =
      -degPolylog α 0 (-t / (1 - t)) / (1 - t) :=
  (hasSum_altHarmonicOrder_mul_pow α ht).tsum_eq

/-- Reciprocal-argument polylogarithm expansion
$\sum_{n=0}^\infty (-1)^n \frac{\overline{H}_{n+1,\lambda}(\alpha - 1)}{n + 1} t^{n+1} =
\mathrm{Li}_{\alpha,\lambda}(t / (1 + t))$ for all $\lambda \in \mathbb{R}$, $\alpha \ge 1$, and
$|t| < 1$. -/
theorem hasSum_neg_one_pow_mul_altDegHarmonicOrder_pred_div_mul_pow (lam : ℝ) {α : ℕ}
    (hα : 1 ≤ α) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun n : ℕ ↦
        (-1 : ℝ) ^ n * (altDegHarmonicOrder lam (α - 1) (n + 1) / (n + 1 : ℝ)) * t ^ (n + 1))
      (degPolylog α lam (t / (1 + t))) := by
  have h := (hasSum_altDegHarmonicOrder_div_mul_pow lam (α - 1) (t := -t) (by simpa using ht)).neg
  rw [Nat.sub_add_cancel hα, neg_neg, neg_neg, sub_neg_eq_add] at h
  refine h.congr_fun fun n ↦ ?_
  have hpow : (-t) ^ (n + 1) = -((-1 : ℝ) ^ n * t ^ (n + 1)) := by
    rw [neg_eq_neg_one_mul t, mul_pow, pow_succ (-1 : ℝ) n]; ring
  rw [hpow]
  ring

/-- `tsum` form $\sum_{n=0}^\infty (-1)^n \frac{\overline{H}_{n+1,\lambda}(\alpha - 1)}{n + 1}
t^{n+1} = \mathrm{Li}_{\alpha,\lambda}(t / (1 + t))$ for $\alpha \ge 1$ and $|t| < 1$. -/
theorem tsum_neg_one_pow_mul_altDegHarmonicOrder_pred_div_mul_pow (lam : ℝ) {α : ℕ}
    (hα : 1 ≤ α) {t : ℝ} (ht : |t| < 1) :
    (∑' n : ℕ,
      (-1 : ℝ) ^ n * (altDegHarmonicOrder lam (α - 1) (n + 1) / (n + 1 : ℝ)) * t ^ (n + 1)) =
      degPolylog α lam (t / (1 + t)) :=
  (hasSum_neg_one_pow_mul_altDegHarmonicOrder_pred_div_mul_pow lam hα ht).tsum_eq

/-- Binomial-convolution power-series expansion
$\sum_{n=0}^\infty \bigl(\sum_{m=1}^{n+1} H_{m,\lambda}(\alpha) (-1)^{n+1-m} \binom{n+1}{m}\bigr)
t^{n+1} = \mathrm{Li}_{\alpha,\lambda}(t / (1 + t))$ for all $\lambda \in \mathbb{R}$,
$\alpha \ge 1$, and $|t| < 1$. -/
theorem hasSum_sum_degHarmonicOrder_choose_mul_pow (lam : ℝ) {α : ℕ} (hα : 1 ≤ α) {t : ℝ}
    (ht : |t| < 1) :
    HasSum
      (fun n : ℕ ↦
        (∑ m ∈ Finset.Icc 1 (n + 1),
          degHarmonicOrder lam α m * (-1 : ℝ) ^ (n + 1 - m) * ((n + 1).choose m : ℝ)) *
          t ^ (n + 1))
      (degPolylog α lam (t / (1 + t))) :=
  (hasSum_neg_one_pow_mul_altDegHarmonicOrder_pred_div_mul_pow lam hα ht).congr_fun fun n ↦ by
    have hcoeff := neg_one_pow_mul_altDegHarmonicOrder_div_eq_sum lam hα (by omega : 1 ≤ n + 1)
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hcoeff
    rw [← hcoeff]

/-- `tsum` form of the binomial-convolution expansion of $\mathrm{Li}_{\alpha,\lambda}(t / (1 + t))$
for $\alpha \ge 1$ and $|t| < 1$. -/
theorem tsum_sum_degHarmonicOrder_choose_mul_pow (lam : ℝ) {α : ℕ} (hα : 1 ≤ α) {t : ℝ}
    (ht : |t| < 1) :
    (∑' n : ℕ,
      (∑ m ∈ Finset.Icc 1 (n + 1),
        degHarmonicOrder lam α m * (-1 : ℝ) ^ (n + 1 - m) * ((n + 1).choose m : ℝ)) *
        t ^ (n + 1)) =
      degPolylog α lam (t / (1 + t)) :=
  (hasSum_sum_degHarmonicOrder_choose_mul_pow lam hα ht).tsum_eq

/-- Degenerate dilogarithm reciprocal expansion
$\sum_{n=0}^\infty \frac{(-1)^n}{n + 1} H_{n+1,-\lambda} t^{n+1} =
\mathrm{Li}_{2,\lambda}(t / (1 + t))$ for all $\lambda \in \mathbb{R}$ and $|t| < 1$. -/
theorem hasSum_neg_one_pow_div_mul_degHarmonic_neg_mul_pow (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n / (n + 1 : ℝ) * degHarmonic (-lam) (n + 1) * t ^ (n + 1))
      (degPolylog 2 lam (t / (1 + t))) := by
  refine (hasSum_neg_one_pow_mul_altDegHarmonicOrder_pred_div_mul_pow lam (by decide : 1 ≤ 2)
    ht).congr_fun fun n ↦ ?_
  simp only [Nat.reduceSub, altDegHarmonicOrder_one_left]
  ring

/-- `tsum` form $\sum_{n=0}^\infty \frac{(-1)^n}{n + 1} H_{n+1,-\lambda} t^{n+1} =
\mathrm{Li}_{2,\lambda}(t / (1 + t))$ for $|t| < 1$. -/
theorem tsum_neg_one_pow_div_mul_degHarmonic_neg_mul_pow (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    (∑' n : ℕ, (-1 : ℝ) ^ n / (n + 1 : ℝ) * degHarmonic (-lam) (n + 1) * t ^ (n + 1)) =
      degPolylog 2 lam (t / (1 + t)) :=
  (hasSum_neg_one_pow_div_mul_degHarmonic_neg_mul_pow lam ht).tsum_eq

/-- Binomial-convolution expansion of the degenerate dilogarithm:
$\sum_{n=0}^\infty \bigl(\sum_{m=1}^{n+1} (-1)^{n+1-m} \binom{n+1}{m} H_{m,\lambda}(2)\bigr) t^{n+1}
= \mathrm{Li}_{2,\lambda}(t / (1 + t))$ for all $\lambda \in \mathbb{R}$ and $|t| < 1$. -/
theorem hasSum_sum_choose_degHarmonicOrder_two_mul_pow (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum
      (fun n : ℕ ↦
        (∑ m ∈ Finset.Icc 1 (n + 1),
          (-1 : ℝ) ^ (n + 1 - m) * ((n + 1).choose m : ℝ) * degHarmonicOrder lam 2 m) *
          t ^ (n + 1))
      (degPolylog 2 lam (t / (1 + t))) :=
  (hasSum_neg_one_pow_div_mul_degHarmonic_neg_mul_pow lam ht).congr_fun fun n ↦ by
    have hcoeff := neg_one_pow_div_mul_degHarmonic_neg_eq_sum lam (by omega : 1 ≤ n + 1)
    rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hcoeff
    have hmul : (-1 : ℝ) ^ n / (n + 1 : ℝ) * degHarmonic (-lam) (n + 1) =
        (-1 : ℝ) ^ n * (1 / (n + 1 : ℝ)) * degHarmonic (-lam) (n + 1) := by ring
    rw [hmul, hcoeff]

/-- `tsum` form of the binomial-convolution expansion of $\mathrm{Li}_{2,\lambda}(t / (1 + t))$ for
$|t| < 1$. -/
theorem tsum_sum_choose_degHarmonicOrder_two_mul_pow (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    (∑' n : ℕ,
      (∑ m ∈ Finset.Icc 1 (n + 1),
        (-1 : ℝ) ^ (n + 1 - m) * ((n + 1).choose m : ℝ) * degHarmonicOrder lam 2 m) *
        t ^ (n + 1)) =
      degPolylog 2 lam (t / (1 + t)) :=
  (hasSum_sum_choose_degHarmonicOrder_two_mul_pow lam ht).tsum_eq

/-! ### 5. Intended-Domain Joint Non-Vacuity Benchmark -/

/-- Joint intended-domain non-vacuity witness at the non-integer parameter $\lambda = 1 / 2$
(where $\lambda \neq 0$, $-1 < \lambda < 1$, and $\lambda \notin \mathbb{Z}_{\ge 1}$, so every
degenerate kernel is nonzero and no power series terminates into a polynomial), instantiated at
$t = 1 / 3$ (and at $t = 3 / 4$, where $|3 / 4| < 1$ while $|-3 / 4 / (1 - 3 / 4)| = 3 > 1$),
$\alpha = 2$, $r = 2$, and $n = 2$. -/
theorem intended_domain_joint_witness :
    (1 / 2 : ℝ) ≠ 0 ∧ (1 / 2 : ℝ) < 1 ∧ -1 < (1 / 2 : ℝ) ∧
    (∀ j : ℕ, 1 ≤ j → (1 / 2 : ℝ) ≠ (j : ℝ)) ∧
    (∀ m : ℕ, degPolylogKernel (1 / 2) (m + 1) ≠ 0) ∧
    degHarmonic (1 / 2) 2 = 5 / 4 ∧
    degHarmonic (-1 / 2) 2 = 7 / 4 ∧
    degHarmonicOrder (1 / 2) 2 2 = 9 / 8 ∧
    altDegHarmonicOrder (1 / 2) 1 2 = 7 / 4 ∧
    degHyperharmonicOrder 2 (1 / 2) 2 2 = 17 / 8 ∧
    degHyperharmonic 2 (1 / 2) 2 = 9 / 4 ∧
    (degLogKernel (1 / 2) 2 / ((2 : ℕ).factorial : ℝ) =
      ∑ k ∈ Finset.Icc 1 2,
        (-1 : ℝ) ^ (2 - k) * (Nat.choose 2 k : ℝ) * degHarmonic (-(1 / 2 : ℝ)) k) ∧
    (degHarmonic (-(1 / 2 : ℝ)) 2 / (2 : ℝ) =
      ∑ m ∈ Finset.range 2, (Nat.choose 1 m : ℝ) *
        (degenerateDescFactorial (1 / (1 / 2 : ℝ)) 1 (m + 1) /
          (((m + 1 : ℝ) ^ 2) * (m.factorial : ℝ)) * (1 / 2 : ℝ) ^ m)) ∧
    IntegrableOn (fun x : ℝ ↦ degLogOneAdd (1 / 2) x / (x * (1 + x))) (Set.Ioi 0) ∧
    Summable (fun m : ℕ ↦
      degPolylogKernel (-1 / 2) (m + 1) / (((m + 1 : ℝ) ^ (2 : ℝ)) * (m.factorial : ℝ))) ∧
    (∫ x in Set.Ioi (0 : ℝ), degLogOneAdd (1 / 2) x / (x * (1 + x))) =
      degRiemannZetaReal (-1 / 2) 2 ∧
    0 < degRiemannZetaReal (-1 / 2) 2 ∧
    HasSum (fun m : ℕ ↦ degHarmonicOrder (1 / 2) 2 (m + 1) * (1 / 3 : ℝ) ^ (m + 1))
      (degPolylog 2 (1 / 2) (1 / 3) / (1 - 1 / 3)) ∧
    ((1 / (2 : ℝ)) * degHarmonic (-(1 / 2 : ℝ)) 2 =
      ∑ m ∈ Finset.Icc 1 2,
        (Nat.choose 2 m : ℝ) * (-1 : ℝ) ^ (m - 1) * degHarmonicOrder (1 / 2) 2 m) ∧
    HasSum (fun m : ℕ ↦ altDegHarmonicOrder (1 / 2) 2 (m + 1) * (1 / 3 : ℝ) ^ (m + 1))
      (-degPolylog 2 (1 / 2) (-(1 / 3) / (1 - 1 / 3)) / (1 - 1 / 3)) ∧
    (|(3 / 4 : ℝ)| < 1 ∧ 1 < |-(3 / 4 : ℝ) / (1 - 3 / 4)| ∧
      HasSum (fun m : ℕ ↦ altDegHarmonicOrder (1 / 2) 2 (m + 1) * (3 / 4 : ℝ) ^ (m + 1))
        (-degPolylog 2 (1 / 2) (-(3 / 4) / (1 - 3 / 4)) / (1 - 3 / 4))) ∧
    (degHarmonicOrder (1 / 2) 2 2 =
      ∑ m ∈ Finset.Icc 1 2,
        (altDegHarmonicOrder (1 / 2) 1 m / (m : ℝ)) * (Nat.choose 2 m : ℝ) * (-1 : ℝ) ^ (m - 1)) ∧
    HasSum (fun m : ℕ ↦ degHyperharmonicOrder 2 (1 / 2) 2 (m + 1) * (1 / 3 : ℝ) ^ (m + 1))
      (degPolylog 2 (1 / 2) (1 / 3) / (1 - 1 / 3) ^ 2) ∧
    (degHyperharmonic 2 (1 / 2) 2 =
      (-1 : ℝ) ^ 1 / Ring.choose ((1 / 2 : ℝ) - 1) 1 * (Nat.choose 3 1 : ℝ) *
        (degHarmonic (1 / 2) 3 - degHarmonic (1 / 2) 1)) := by
  have hlam_ne : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have hlam_lt : (1 / 2 : ℝ) < 1 := by norm_num
  have hlam_gt : -1 < (1 / 2 : ℝ) := by norm_num
  have hlam_not_nat : ∀ j : ℕ, 1 ≤ j → (1 / 2 : ℝ) ≠ (j : ℝ) := fun j hj ↦ by
    have hj_ge : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    linarith
  have hkern_pos_half : ∀ m : ℕ, 0 < degPolylogKernel (1 / 2) (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [degPolylogKernel_succ_succ]
      exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hkern_pos_neg_half : ∀ m : ℕ, 0 < degPolylogKernel (-1 / 2) (m + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [degPolylogKernel_succ_succ]
      exact mul_pos ih (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hp_half_2 : degPolylogKernel (1 / 2) 2 = 1 / 2 := by
    rw [degPolylogKernel_succ_succ (1 / 2) 0, degPolylogKernel_one]; norm_num
  have hp_neg_half_2 : degPolylogKernel (-1 / 2) 2 = 3 / 2 := by
    rw [degPolylogKernel_succ_succ (-1 / 2) 0, degPolylogKernel_one]; norm_num
  have hh_half : degHarmonic (1 / 2) 2 = 5 / 4 := by
    rw [degHarmonic_succ (1 / 2) 1, degHarmonic_one, hp_half_2]; norm_num
  have hh_neg_half : degHarmonic (-1 / 2) 2 = 7 / 4 := by
    rw [degHarmonic_succ (-1 / 2) 1, degHarmonic_one, hp_neg_half_2]; norm_num
  have hho_half : degHarmonicOrder (1 / 2) 2 2 = 9 / 8 := by
    rw [degHarmonicOrder_succ (1 / 2) 2 1, degHarmonicOrder_one_right, hp_half_2]; norm_num
  have halt_half : altDegHarmonicOrder (1 / 2) 1 2 = 7 / 4 := by
    rw [altDegHarmonicOrder_one_left, show -(1 / 2 : ℝ) = -1 / 2 by ring, hh_neg_half]
  have hhho_half : degHyperharmonicOrder 2 (1 / 2) 2 2 = 17 / 8 := by
    rw [degHyperharmonicOrder_succ_left, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton, degHyperharmonicOrder_one_left,
      degHyperharmonicOrder_one_left, degHarmonicOrder_one_right, hho_half]
    norm_num
  have hhh_half : degHyperharmonic 2 (1 / 2) 2 = 9 / 4 := by
    rw [degHyperharmonic_succ_left, Finset.sum_Icc_succ_top (by decide : 1 ≤ 2),
      Finset.Icc_self, Finset.sum_singleton, degHyperharmonic_one_left,
      degHyperharmonic_one_left, degHarmonic_one, hh_half]
    norm_num
  have hsum_zeta : Summable (fun m : ℕ ↦
      degPolylogKernel (-1 / 2) (m + 1) / (((m + 1 : ℝ) ^ (2 : ℝ)) * (m.factorial : ℝ))) :=
    summable_degRiemannZetaReal (lam := -1 / 2) (s := 2) (by norm_num)
  have hzeta_pos : 0 < degRiemannZetaReal (-1 / 2) 2 := by
    rw [degRiemannZetaReal_def]
    have hle := hsum_zeta.le_tsum 0 fun m _ ↦ by
      have hk := (hkern_pos_neg_half m).le
      have hden : 0 < ((m + 1 : ℝ) ^ (2 : ℝ)) * (m.factorial : ℝ) :=
        mul_pos (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos m))
      exact div_nonneg hk hden.le
    have h0 : (degPolylogKernel (-1 / 2) (0 + 1) /
        ((((0 : ℕ) + 1 : ℝ) ^ (2 : ℝ)) * ((0 : ℕ).factorial : ℝ))) = 1 := by simp
    linarith
  have ht_third : |(1 / 3 : ℝ)| < 1 := by norm_num
  have ht_three_fourths : |(3 / 4 : ℝ)| < 1 := by norm_num
  refine ⟨hlam_ne, hlam_lt, hlam_gt, hlam_not_nat, fun m ↦ (hkern_pos_half m).ne',
    hh_half, hh_neg_half, hho_half, halt_half, hhho_half, hhh_half,
    degLogKernel_div_factorial_eq_sum_degHarmonic_neg (1 / 2) (by decide : 1 ≤ 2), ?_,
    integrableOn_degLogOneAdd_div_Ioi hlam_lt, hsum_zeta, ?_, hzeta_pos,
    hasSum_degHarmonicOrder_mul_pow (1 / 2) 2 ht_third,
    one_div_mul_degHarmonic_neg_eq_sum_degHarmonicOrder_two (1 / 2) (by decide : 1 ≤ 2),
    hasSum_altDegHarmonicOrder_mul_pow (1 / 2) 2 ht_third,
    ⟨ht_three_fourths, by norm_num, hasSum_altDegHarmonicOrder_mul_pow (1 / 2) 2 ht_three_fourths⟩,
    degHarmonicOrder_eq_sum_altDegHarmonicOrder_pred_div (1 / 2) (by decide : 1 ≤ 2) 2,
    hasSum_degHyperharmonicOrder_mul_pow 2 (1 / 2) 2 ht_third, ?_⟩
  · simpa only [Nat.reduceAdd, Nat.cast_one, one_add_one_eq_two] using
      degHarmonic_neg_succ_div_eq_sum_descFactorial_of_ne_zero hlam_ne 1
  · rw [integral_degLogOneAdd_div_Ioi_eq_degRiemannZetaReal hlam_lt,
      show -(1 / 2 : ℝ) = -1 / 2 by ring]
  · refine degHyperharmonic_succ_eq_neg_one_pow_div_choose 1 (fun j hj ↦ ?_) 2
    exact hlam_not_nat j (Finset.mem_Icc.mp hj).1

end Papers.arxiv_2308_00901

end
