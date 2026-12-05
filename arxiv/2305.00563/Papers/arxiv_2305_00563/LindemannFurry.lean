module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Broadhurst, Stephan Ohlmeyer,
   "Dickman multiple polylogarithms and the Lindemann-Furry letters", arXiv:2305.00563,
   https://arxiv.org/abs/2305.00563. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2305_00563.FurryPolylog
public import Papers.arxiv_2305_00563.QuantitativeBounds

import PaperLib.NumberTheory.EulerProduct.MertensProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Mertens' Third Theorem, Furry's Evaluation, BM's Equation, Sum Rule, and Weight Tails

This module formalizes the Lindemann--Furry identities, the unidentified colleague BM's integral
equation, the Dickman sum rule, the Section 4.2 Mertens discrepancy zero and sign theorems, and
the Section 4.3 weight-tail bounds from David Broadhurst and Stephan Ohlmeyer, *Dickman multiple
polylogarithms and the Lindemann--Furry letters* (`arXiv:2305.00563`,
`whf19.tex`):

* Mertens' third theorem $\lim_{x \to \infty} \log(x) \prod_{p \le x} (1 - 1 / p) = e^{-\gamma}$
  (Eq. );
* Furry's $\pi^2$-free evaluation $P_2(3) = \log 2 \log(3 / 2) - \frac{1}{2} \mathrm{Li}_2(1 / 4)$
  via Landen's dilogarithm transformation, the duplication identity, and $\mathrm{Li}_2(1 / 2)$,
  together with $\Delta(3) = 4 e^{-\gamma} - 1 - \log 3 - P_2(3)$ and the quantitative bounds
  $0 < \Delta(3) < 5 \cdot 10^{-6}$ (Section 3.5, Eqs. , , );
* the exact evaluation and unique solution $K = \frac{2}{3}(1 + \log 2)$ of BM's integral equation
  $K - 1 = \int_{1/3}^{1/2} \frac{dt}{t} \left(\frac{1}{1 - t} - \frac{K}{2 t}\right)$
  (Section 3.6, Eq. );
* the finite integral identity $\sum_{n = 1}^N n \rho(n) = \int_0^N \rho(x)\,dx$, the Dickman sum
  rule $\sum_{n = 1}^\infty n \rho(n) = \sum_{n = 1}^\infty n \sum_{k = 0}^{n - 1} (-1)^k P_k(n) =
  e^\gamma$ in `HasSum` and `tsum` forms, and the residual tail-integral formula
  $\int_N^\infty \rho(x)\,dx = e^\gamma - \sum_{n = 1}^N n \sum_{k = 0}^{n - 1} (-1)^k P_k(n)$
  (Section 4.1, Eq. );
* the Section 4.2 Mertens discrepancy evaluations and sign/zero theorems: Lindemann's positivity
  $\Delta(1) = 2 e^{-\gamma} - 1 > 0$, Furry's negativity
  $\Delta(2) = 3 e^{-\gamma} - 1 - \log 2 < 0$, the $[2, 3]$ weight-filtered formula
  $\Delta(u) = (u + 1) e^{-\gamma} - 1 - \log u - P_2(u)$, the extremum characterization
  $\Delta'(z + 1) = 0 \iff \Delta(z) = 0$, and unique zeros $u_1 \in (1, 2)$ and $u_2 \in (2, 3)$;
* the Section 4.3 factorial-squared weight-tail bounds $P_k(k + y) < y^k / (k!)^2$ ($k > 0, y > 0$),
  $P_k(k + 1) < 1 / (k!)^2$, the lower product bound, the explicit harmonic error estimate
  $|(k!)^2 P_k(k + y) - y^k| \le H_k y^{k + 1}$ for all $y \ge 0$, and the small-$y$ asymptotic
  $(k!)^2 P_k(k + y) - y^k = O(y^{k + 1})$ as $y \to 0^+$.

## Main declarations

- `Papers.arxiv_2305_00563.mertens_third_theorem`: Mertens' third theorem (Eq. )
- `Papers.arxiv_2305_00563.furryP_two_three_eq_furry`,
  `Papers.arxiv_2305_00563.mertensDiscrepancy_three_eq_furryP`,
  `Papers.arxiv_2305_00563.furry_approx_mertensDiscrepancy_three`,
  `Papers.arxiv_2305_00563.furry_series_approx_bounds`: Furry's weight-$2$ evaluation and
  Mertens discrepancy bounds
- `Papers.arxiv_2305_00563.bm_integral_eval`,
  `Papers.arxiv_2305_00563.bm_integral_equation_iff`,
  `Papers.arxiv_2305_00563.bm_integral_equation_solution`: evaluation and unique solution of BM's
  integral equation (Eq. )
- `Papers.arxiv_2305_00563.sum_mul_dickmanRho_eq_integral`,
  `Papers.arxiv_2305_00563.hasSum_mul_dickmanRho`,
  `Papers.arxiv_2305_00563.tsum_mul_dickmanRho`,
  `Papers.arxiv_2305_00563.hasSum_mul_alternating_furryP`,
  `Papers.arxiv_2305_00563.tsum_mul_alternating_furryP`,
  `Papers.arxiv_2305_00563.residual_integral_eq_exp_sub_sum`: Dickman sum rule and residual
  tail integral (Eq. )
- `Papers.arxiv_2305_00563.mertensDiscrepancy_one`,
  `Papers.arxiv_2305_00563.mertensDiscrepancy_one_pos`,
  `Papers.arxiv_2305_00563.mertensDiscrepancy_two`,
  `Papers.arxiv_2305_00563.mertensDiscrepancy_two_neg`,
  `Papers.arxiv_2305_00563.mertensDiscrepancy_eq_of_mem_Icc_two_three`,
  `Papers.arxiv_2305_00563.deriv_mertensDiscrepancy_add_one_eq_zero_iff`,
  `Papers.arxiv_2305_00563.existsUnique_mertensDiscrepancy_zero_Ioo_one_two`,
  `Papers.arxiv_2305_00563.existsUnique_mertensDiscrepancy_zero_Ioo_two_three`: Section 4.2
  Mertens discrepancy evaluations, extremum characterization, and unique zeros in $(1, 2)$ and
  $(2, 3)$
- `Papers.arxiv_2305_00563.furryP_add_lt_pow_div_factorial_sq`,
  `Papers.arxiv_2305_00563.furryP_add_le_pow_div_factorial_sq`,
  `Papers.arxiv_2305_00563.furryP_add_one_lt_inv_factorial_sq`,
  `Papers.arxiv_2305_00563.furryP_add_ge_pow_div_factorial_sq_prod`,
  `Papers.arxiv_2305_00563.abs_factorial_sq_mul_furryP_sub_pow_le`,
  `Papers.arxiv_2305_00563.isBigO_factorial_sq_mul_furryP_sub_pow`: Section 4.3 weight-tail
  inequalities and small-$y$ asymptotics

## Source correspondence

Corresponds to `whf19.tex` (`arXiv:2305.00563`):
- Eq.  (line 118): `mertens_third_theorem`
- Section 3.5, Eqs. , ,  (lines 120--122, 616--622,
  773--775): `furryP_two_three_eq_furry`, `mertensDiscrepancy_three_eq_furryP`,
  `furry_approx_mertensDiscrepancy_three`, `furry_series_approx_bounds`
- Section 3.6, Eq.  (lines 642--644): `bm_integral_eval`, `bm_integral_equation_iff`,
  `bm_integral_equation_solution`
- Section 4.1, Eq.  (lines 754--762): `sum_mul_dickmanRho_eq_integral`,
  `hasSum_mul_dickmanRho`, `tsum_mul_dickmanRho`, `hasSum_mul_alternating_furryP`,
  `tsum_mul_alternating_furryP`, `residual_integral_eq_exp_sub_sum`
- Section 4.2 (lines 770--786): `mertensDiscrepancy_one`, `mertensDiscrepancy_one_pos`,
  `mertensDiscrepancy_two`, `mertensDiscrepancy_two_neg`,
  `mertensDiscrepancy_eq_of_mem_Icc_two_three`, `deriv_mertensDiscrepancy_add_one_eq_zero_iff`,
  `existsUnique_mertensDiscrepancy_zero_Ioo_one_two`,
  `existsUnique_mertensDiscrepancy_zero_Ioo_two_three`
- Section 4.3 (line 848): `furryP_add_lt_pow_div_factorial_sq`,
  `furryP_add_le_pow_div_factorial_sq`, `furryP_add_one_lt_inv_factorial_sq`,
  `furryP_add_ge_pow_div_factorial_sq_prod`, `abs_factorial_sq_mul_furryP_sub_pow_le`,
  `isBigO_factorial_sq_mul_furryP_sub_pow`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_00563

open Filter Finset MeasureTheory Set intervalIntegral
open scoped Topology

/-! ### Mertens' Third Theorem -/

section MertensThird

/-- **Mertens' third theorem**:
$\lim_{x \to \infty} \log(x) \prod_{p \le x} (1 - 1 / p) = e^{-\gamma}$. -/
theorem mertens_third_theorem :
    Tendsto
      (fun x : ℝ ↦
        Real.log x * ∏ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, (1 - 1 / (p : ℝ)))
      atTop (𝓝 (Real.exp (-Real.eulerMascheroniConstant))) := by
  simpa only [mul_comm (Real.log _)] using EulerProduct.tendsto_prod_prime_one_sub_one_div_mul_log

end MertensThird

/-! ### Furry's Dilogarithm Evaluation and Mertens Discrepancy at $u = 3$ -/

section FurryDilogarithm

/-- Furry's $\pi^2$-free weight-$2$ evaluation at $u = 3$:
$P_2(3) = \log 2 \log(3 / 2) - \frac{1}{2} \mathrm{Li}_2(1 / 4)$, derived by applying Landen's
transformation at $z = 1 / 3$, the duplication identity at $z = 1 / 2$, and Euler's evaluation
of $\mathrm{Li}_2(1 / 2)$ to `furryP_two_eq`. -/
theorem furryP_two_three_eq_furry :
    furryP 2 3 =
      Real.log 2 * Real.log (3 / 2) - (1 / 2 : ℝ) * MultipleZeta.polylog 2 (1 / 4) := by
  have hP2 := furryP_two_eq (u := (3 : ℝ)) (by norm_num)
  have hlanden := MultipleZeta.polylog_two_landen (z := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
  have hdup := MultipleZeta.polylog_add_polylog_neg (k := 2) (z := (1 / 2 : ℝ))
    (Or.inl ⟨le_rfl, by norm_num⟩)
  have hhalf := MultipleZeta.polylog_two_one_half
  have hzeta2 := MultipleZeta.polylog_two_one
  rw [show -(1 / 3 : ℝ) / (1 - 1 / 3) = -(1 / 2) by norm_num,
    show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num)] at hlanden
  rw [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at hdup
  norm_num at hdup
  rw [hP2, hzeta2, Real.log_div (by norm_num) (by norm_num)]
  linarith

/-- Weight-filtered formula for the Mertens discrepancy at $u = 3$:
$\Delta(3) = 4 e^{-\gamma} - 1 - \log 3 - P_2(3)$. -/
theorem mertensDiscrepancy_three_eq_furryP :
    mertensDiscrepancy 3 =
      4 * Real.exp (-Real.eulerMascheroniConstant) - 1 - Real.log 3 - furryP 2 3 := by
  rw [mertensDiscrepancy_three, furryP_two_three_eq_furry]
  ring

/-- Quantitative bounds on the Mertens discrepancy at $u = 3$:
$0 < \Delta(3) < 5 \cdot 10^{-6}$. -/
theorem furry_approx_mertensDiscrepancy_three :
    0 < mertensDiscrepancy 3 ∧ mertensDiscrepancy 3 < 5 / 10 ^ 6 := by
  rw [mertensDiscrepancy_three_eq_furryP, furryP_two_three_eq_furry]
  have h := furry_mertens_approx_bounds
  constructor <;> linarith

/-- Explicit infinite-series form of Furry's approximation:
$1 < 4 e^{-\gamma} - \log 3 - \log 2 \log(3 / 2) +
\frac{1}{2} \sum_{k = 1}^\infty \frac{1}{k^2 4^k} < 1 + 5 \cdot 10^{-6}$. -/
theorem furry_series_approx_bounds :
    1 < 4 * Real.exp (-Real.eulerMascheroniConstant) - Real.log 3 -
        Real.log 2 * Real.log (3 / 2) +
        (1 / 2 : ℝ) * ∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 * 4 ^ (k + 1)) ∧
      4 * Real.exp (-Real.eulerMascheroniConstant) - Real.log 3 -
        Real.log 2 * Real.log (3 / 2) +
        (1 / 2 : ℝ) * ∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 * 4 ^ (k + 1)) <
        1 + 5 / 10 ^ 6 := by
  have hli : MultipleZeta.polylog 2 (1 / 4) =
      ∑' k : ℕ, (1 : ℝ) / (((k + 1 : ℕ) : ℝ) ^ 2 * 4 ^ (k + 1)) := by
    rw [MultipleZeta.polylog_def]
    refine tsum_congr fun k ↦ ?_
    rw [one_div_pow, div_div, mul_comm ((4 : ℝ) ^ (k + 1))]
    push_cast
    rfl
  have h := furry_mertens_approx_bounds
  rw [hli] at h
  constructor <;> linarith

end FurryDilogarithm

/-! ### BM's Integral Equation -/

section BMIntegralEquation

/-- Exact evaluation of the integral appearing in BM's manuscript equation:
$\int_{1/3}^{1/2} \frac{dt}{t}\left(\frac{1}{1 - t} - \frac{K}{2 t}\right) = \log 2 - K / 2$. -/
theorem bm_integral_eval (K : ℝ) :
    ∫ t in (1 / 3 : ℝ)..(1 / 2 : ℝ), (1 / t) * (1 / (1 - t) - K / (2 * t)) =
      Real.log 2 - K / 2 := by
  let F : ℝ → ℝ := fun t ↦ Real.log t - Real.log (1 - t) + K / (2 * t)
  have hftc :
      ∫ t in (1 / 3 : ℝ)..(1 / 2 : ℝ), (1 / t) * (1 / (1 - t) - K / (2 * t)) =
        F (1 / 2) - F (1 / 3) := by
    refine integral_eq_sub_of_hasDerivAt (fun t ht ↦ ?_) ?_
    · rw [uIcc_of_le (by norm_num : (1 / 3 : ℝ) ≤ 1 / 2)] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h1t : 1 - t ≠ 0 := by linarith [ht.2]
      have h1 : HasDerivAt Real.log t⁻¹ t := Real.hasDerivAt_log ht0
      have h2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 - x)) (-1 / (1 - t)) t :=
        ((hasDerivAt_id' t).const_sub (1 : ℝ)).log h1t
      have h3 : HasDerivAt (fun x : ℝ ↦ K / (2 * x)) (-(K / (2 * t ^ 2))) t := by
        have hd := ((hasDerivAt_id' t).const_mul (2 : ℝ)).inv (mul_ne_zero two_ne_zero ht0)
        refine (hd.const_mul K).congr_deriv ?_
        field_simp [ht0]
      refine ((h1.fun_sub h2).fun_add h3).congr_deriv ?_
      field_simp [ht0, h1t]; ring
    · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)]
      have hcont : ContinuousOn (fun t : ℝ ↦ (1 / t) * (1 / (1 - t) - K / (2 * t)))
          (Icc (1 / 3) (1 / 2)) := by
        refine (continuousOn_const.div continuousOn_id fun t ht ↦ ?_).mul ?_
        · dsimp; linarith [ht.1]
        · refine (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
            fun t ht ↦ ?_).sub
            (continuousOn_const.div (continuousOn_const.mul continuousOn_id) fun t ht ↦ ?_)
          · dsimp; linarith [ht.2]
          · dsimp; linarith [ht.1]
      exact hcont.integrableOn_Icc
  rw [hftc]
  dsimp only [F]
  have hlog_half : Real.log (1 / 2 : ℝ) - Real.log (1 - 1 / 2 : ℝ) = 0 := by norm_num
  have hlog_third : Real.log (1 / 3 : ℝ) - Real.log (1 - 1 / 3 : ℝ) = -Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num,
      Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one]
    ring
  rw [hlog_half, hlog_third]
  ring

/-- Linear reduction of BM's integral equation:
$K - 1 = \int_{1/3}^{1/2} \frac{dt}{t}\left(\frac{1}{1 - t} - \frac{K}{2 t}\right)$ holds if and
only if $\frac{3}{2} K = 1 + \log 2$. -/
theorem bm_integral_equation_iff (K : ℝ) :
    (K - 1 = ∫ t in (1 / 3 : ℝ)..(1 / 2 : ℝ), (1 / t) * (1 / (1 - t) - K / (2 * t))) ↔
      (3 / 2 : ℝ) * K = 1 + Real.log 2 := by
  rw [bm_integral_eval]
  constructor <;> intro h <;> linarith

/-- Unique solution of BM's integral equation: $K = \frac{2}{3}(1 + \log 2)$. -/
theorem bm_integral_equation_solution (K : ℝ) :
    (K - 1 = ∫ t in (1 / 3 : ℝ)..(1 / 2 : ℝ), (1 / t) * (1 / (1 - t) - K / (2 * t))) ↔
      K = (2 / 3 : ℝ) * (1 + Real.log 2) := by
  rw [bm_integral_equation_iff]
  constructor <;> intro h <;> linarith

end BMIntegralEquation

/-! ### Dickman Sum Rule and Residual Tail Integral -/

section DickmanSumRule

/-- Finite partial-sum identity for the Dickman sum rule: for every $N \in \mathbb{N}$,
$\sum_{n = 1}^N n \rho(n) = \int_0^N \rho(x)\,dx$. -/
theorem sum_mul_dickmanRho_eq_integral (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * dickmanRho (n : ℝ) =
      ∫ x in (0 : ℝ)..(N : ℝ), dickmanRho x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le N)), ih]
    have h1 : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
    have hstep := mul_dickmanRho_eq_integral h1
    rw [show ((N + 1 : ℕ) : ℝ) - 1 = (N : ℝ) by push_cast; ring] at hstep
    rw [hstep, intervalIntegral.integral_add_adjacent_intervals
      (continuous_dickmanRho.intervalIntegrable _ _)
      (continuous_dickmanRho.intervalIntegrable _ _)]

/-- **Dickman sum rule (`HasSum` form)**:
$\sum_{n = 1}^\infty n \rho(n) = e^\gamma$. -/
theorem hasSum_mul_dickmanRho :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * dickmanRho ((n + 1 : ℕ) : ℝ))
      (Real.exp Real.eulerMascheroniConstant) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg fun n ↦
    mul_nonneg (Nat.cast_nonneg _) (dickmanRho_nonneg _)]
  have hsum_eq : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ((n + 1 : ℕ) : ℝ) * dickmanRho ((n + 1 : ℕ) : ℝ) =
        ∫ x in (0 : ℝ)..(N : ℝ), dickmanRho x := by
    intro N
    rw [← sum_mul_dickmanRho_eq_integral N]
    induction N with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le m)), ih]
  simp_rw [hsum_eq]
  have hlim := MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ))
    SmoothNumbers.integrableOn_dickmanRho_Ioi (tendsto_natCast_atTop_atTop (R := ℝ))
  rwa [SmoothNumbers.integral_dickmanRho_Ioi] at hlim

/-- **Dickman sum rule (`tsum` form)**:
$\sum_{n = 1}^\infty n \rho(n) = e^\gamma$. -/
theorem tsum_mul_dickmanRho :
    ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * dickmanRho ((n + 1 : ℕ) : ℝ) =
      Real.exp Real.eulerMascheroniConstant :=
  hasSum_mul_dickmanRho.tsum_eq

/-- **Dickman sum rule in Furry constants (`HasSum` form)**:
$\sum_{n = 1}^\infty n \sum_{k = 0}^{n - 1} (-1)^k P_k(n) = e^\gamma$. -/
theorem hasSum_mul_alternating_furryP :
    HasSum
      (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℝ) *
          ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * furryP k ((n + 1 : ℕ) : ℝ))
      (Real.exp Real.eulerMascheroniConstant) := by
  refine hasSum_mul_dickmanRho.congr_fun fun n ↦ ?_
  have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [dickmanRho_eq_alternating_sum_range_furryP hpos, Nat.ceil_natCast]

/-- **Dickman sum rule in Furry constants (`tsum` form)**:
$\sum_{n = 1}^\infty n \sum_{k = 0}^{n - 1} (-1)^k P_k(n) = e^\gamma$. -/
theorem tsum_mul_alternating_furryP :
    ∑' n : ℕ,
        ((n + 1 : ℕ) : ℝ) *
          ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * furryP k ((n + 1 : ℕ) : ℝ) =
      Real.exp Real.eulerMascheroniConstant :=
  hasSum_mul_alternating_furryP.tsum_eq

/-- Residual Dickman tail integral from Furry constants: for every $N \in \mathbb{N}$,
$\int_N^\infty \rho(x)\,dx = e^\gamma - \sum_{n = 1}^N n \sum_{k = 0}^{n - 1} (-1)^k P_k(n)$. -/
theorem residual_integral_eq_exp_sub_sum (N : ℕ) :
    ∫ x in Set.Ioi (N : ℝ), dickmanRho x =
      Real.exp Real.eulerMascheroniConstant -
        ∑ n ∈ Finset.Icc 1 N,
          (n : ℝ) * ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * furryP k (n : ℝ) := by
  have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  have hunion : ∫ x in Ioi (0 : ℝ), dickmanRho x =
      (∫ x in Ioc (0 : ℝ) (N : ℝ), dickmanRho x) + ∫ x in Ioi (N : ℝ), dickmanRho x := by
    rw [← Ioc_union_Ioi_eq_Ioi hN,
      setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (SmoothNumbers.integrableOn_dickmanRho_Ioi.mono_set Ioc_subset_Ioi_self)
        (SmoothNumbers.integrableOn_dickmanRho_Ioi.mono_set (Ioi_subset_Ioi hN))]
  rw [SmoothNumbers.integral_dickmanRho_Ioi, ← intervalIntegral.integral_of_le hN,
    ← sum_mul_dickmanRho_eq_integral N] at hunion
  have hsum : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) * dickmanRho (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 N,
        (n : ℝ) * ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * furryP k (n : ℝ) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
    rw [dickmanRho_eq_alternating_sum_range_furryP hn_pos, Nat.ceil_natCast]
  linarith

end DickmanSumRule

/-! ### Weight-Tail Bounds and Small-$y$ Asymptotics -/

section WeightTailBounds

private lemma furryP_succ_add_eq_integral (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    furryP (k + 1) (((k + 1 : ℕ) : ℝ) + y) =
      ∫ s in (0 : ℝ)..y, furryP k ((k : ℝ) + s) / ((k + 1 : ℝ) + s) := by
  rw [Nat.cast_add, Nat.cast_one, furryP_eq_integral k (by linarith)]
  have hshift := intervalIntegral.integral_comp_add_right
    (fun t : ℝ ↦ furryP k (t - 1) / t) (k + 1 : ℝ) (a := (0 : ℝ)) (b := y)
  rw [zero_add, add_comm y (k + 1 : ℝ)] at hshift
  rw [← hshift]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [show s + (k + 1 : ℝ) - 1 = (k : ℝ) + s by ring, add_comm s (k + 1 : ℝ)]

private lemma continuousOn_furryP_add_div (k : ℕ) :
    ContinuousOn (fun s : ℝ ↦ furryP k ((k : ℝ) + s) / ((k + 1 : ℝ) + s)) (Ici 0) := by
  cases k with
  | zero =>
    refine ((continuousOn_const (c := (1 : ℝ))).div
      ((continuousOn_const (c := ((0 : ℕ) + 1 : ℝ))).add continuousOn_id)
      fun s hs ↦ ?_).congr fun s hs ↦ ?_
    · have hs0 : (0 : ℝ) ≤ s := hs
      dsimp; linarith
    · dsimp; rw [Nat.cast_zero, zero_add, furryP_zero_of_nonneg hs]
  | succ m =>
    refine ((continuous_furryP (Nat.succ_pos m)).comp
      (continuous_const.add continuous_id)).continuousOn.div
      (continuousOn_const.add continuousOn_id) fun s hs ↦ ?_
    have hs0 : (0 : ℝ) ≤ s := hs
    dsimp; positivity

private lemma one_sub_prod_inv_one_add_le {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    1 - ∏ i ∈ s, (1 + a i)⁻¹ ≤ ∑ i ∈ s, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
    have has : ∀ j ∈ s, 0 ≤ a j := fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)
    have hih := ih has
    have hprod_le : ∏ j ∈ s, (1 + a j)⁻¹ ≤ 1 :=
      Finset.prod_le_one₀ (fun j hj ↦ inv_nonneg.mpr (by linarith [has j hj]))
        (fun j hj ↦ inv_le_one_of_one_le₀ (by linarith [has j hj]))
    have h1i : 1 - (1 + a i)⁻¹ ≤ a i := by
      have hpos : 0 < 1 + a i := by linarith
      have hfrac : 1 - (1 + a i)⁻¹ = a i / (1 + a i) := by field_simp [hpos.ne']; ring
      rw [hfrac]
      exact div_le_self hai (by linarith)
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hstep : 1 - (1 + a i)⁻¹ * ∏ j ∈ s, (1 + a j)⁻¹ =
        (1 - ∏ j ∈ s, (1 + a j)⁻¹) + (1 - (1 + a i)⁻¹) * ∏ j ∈ s, (1 + a j)⁻¹ := by ring
    have hmul : (1 - (1 + a i)⁻¹) * ∏ j ∈ s, (1 + a j)⁻¹ ≤ a i := by
      have hnn : 0 ≤ 1 - (1 + a i)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith))
      calc (1 - (1 + a i)⁻¹) * ∏ j ∈ s, (1 + a j)⁻¹
          ≤ (1 - (1 + a i)⁻¹) * 1 := mul_le_mul_of_nonneg_left hprod_le hnn
        _ = 1 - (1 + a i)⁻¹ := mul_one _
        _ ≤ a i := h1i
    linarith

private lemma harmonic_cast_eq_sum_Icc (k : ℕ) :
    (harmonic k : ℝ) = ∑ j ∈ Finset.Icc 1 k, (j : ℝ)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, ih,
      Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k))]

/-- Strict factorial-squared upper bound in the weight tail: for every $k > 0$ and $y > 0$,
$P_k(k + y) < y^k / (k!)^2$. -/
theorem furryP_add_lt_pow_div_factorial_sq {k : ℕ} (hk : 0 < k) {y : ℝ} (hy : 0 < y) :
    furryP k ((k : ℝ) + y) < y ^ k / (Nat.factorial k : ℝ) ^ 2 := by
  induction k, hk using Nat.le_induction generalizing y with
  | base =>
    simp only [Nat.cast_one, pow_one, Nat.factorial_one, one_pow, div_one]
    rw [furryP_one_eq_log (by linarith)]
    linarith [Real.log_lt_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + y) (by linarith : 1 + y ≠ 1)]
  | succ k hk ih =>
    rw [furryP_succ_add_eq_integral k hy.le]
    have hcont_f : ContinuousOn (fun s : ℝ ↦ furryP k ((k : ℝ) + s) / ((k + 1 : ℝ) + s))
        (Icc 0 y) :=
      (continuousOn_furryP_add_div k).mono fun _ hs ↦ hs.1
    have hcont_g : ContinuousOn
        (fun s : ℝ ↦ s ^ k / ((Nat.factorial k : ℝ) ^ 2 * (k + 1 : ℝ))) (Icc 0 y) :=
      ((continuous_pow k).div_const _).continuousOn
    have hle : ∀ s ∈ Ioc (0 : ℝ) y,
        furryP k ((k : ℝ) + s) / ((k + 1 : ℝ) + s) ≤
          s ^ k / ((Nat.factorial k : ℝ) ^ 2 * (k + 1 : ℝ)) := by
      intro s hs
      have hs_pos : 0 < s := hs.1
      have hih := ih hs_pos
      have h1 : furryP k ((k : ℝ) + s) / ((k + 1 : ℝ) + s) ≤
          (s ^ k / (Nat.factorial k : ℝ) ^ 2) / (k + 1 : ℝ) :=
        div_le_div₀ (by positivity) hih.le (by positivity) (by linarith)
      rwa [div_div] at h1
    have hlt_y : furryP k ((k : ℝ) + y) / ((k + 1 : ℝ) + y) <
        y ^ k / ((Nat.factorial k : ℝ) ^ 2 * (k + 1 : ℝ)) := by
      have hih := ih hy
      have h1 : furryP k ((k : ℝ) + y) / ((k + 1 : ℝ) + y) <
          (y ^ k / (Nat.factorial k : ℝ) ^ 2) / (k + 1 : ℝ) :=
        (div_lt_div_of_pos_right hih (by positivity)).trans
          (div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith))
      rwa [div_div] at h1
    have hint_lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hy hcont_f hcont_g hle ⟨y, ⟨hy.le, le_rfl⟩, hlt_y⟩
    have hint_g : ∫ s in (0 : ℝ)..y, s ^ k / ((Nat.factorial k : ℝ) ^ 2 * (k + 1 : ℝ)) =
        y ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) ^ 2 := by
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      have hkf : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hkf, hk1]
    exact hint_lt.trans_eq hint_g

/-- Non-strict factorial-squared upper bound in the weight tail: for every $k \in \mathbb{N}$ and
$y \ge 0$, $P_k(k + y) \le y^k / (k!)^2$. -/
theorem furryP_add_le_pow_div_factorial_sq (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    furryP k ((k : ℝ) + y) ≤ y ^ k / (Nat.factorial k : ℝ) ^ 2 := by
  cases k with
  | zero =>
    simp [furryP_zero_of_nonneg hy]
  | succ m =>
    rcases eq_or_lt_of_le hy with rfl | hy_pos
    · rw [add_zero, furryP_self (Nat.succ_pos m), zero_pow (Nat.succ_ne_zero m), zero_div]
    · exact (furryP_add_lt_pow_div_factorial_sq (Nat.succ_pos m) hy_pos).le

/-- Unit-step weight-tail bound: for every $k > 0$, $P_k(k + 1) < 1 / (k!)^2$. -/
theorem furryP_add_one_lt_inv_factorial_sq {k : ℕ} (hk : 0 < k) :
    furryP k ((k : ℝ) + 1) < 1 / (Nat.factorial k : ℝ) ^ 2 := by
  simpa using furryP_add_lt_pow_div_factorial_sq hk zero_lt_one

/-- Lower product bound in the weight tail: for every $k \in \mathbb{N}$ and $y \ge 0$,
$\frac{y^k}{(k!)^2} \prod_{j = 1}^k (1 + y / j)^{-1} \le P_k(k + y)$. -/
theorem furryP_add_ge_pow_div_factorial_sq_prod (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (y ^ k / (Nat.factorial k : ℝ) ^ 2) * (∏ j ∈ Finset.Icc 1 k, (1 + y / (j : ℝ))⁻¹) ≤
      furryP k ((k : ℝ) + y) := by
  induction k generalizing y with
  | zero =>
    simp [furryP_zero_of_nonneg hy]
  | succ k ih =>
    rw [furryP_succ_add_eq_integral k hy]
    set P : ℝ := ∏ j ∈ Finset.Icc 1 k, (1 + y / (j : ℝ))⁻¹
    have hP_nn : 0 ≤ P := Finset.prod_nonneg fun j _ ↦ inv_nonneg.mpr (by positivity)
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1y_pos : 0 < 1 + y / ((k + 1 : ℕ) : ℝ) := by positivity
    have hmono : ∀ s ∈ Icc (0 : ℝ) y,
        (s ^ k / ((Nat.factorial k : ℝ) ^ 2 * (k + 1 : ℝ))) *
            (P * (1 + y / ((k + 1 : ℕ) : ℝ))⁻¹) ≤
          furryP k ((k : ℝ) + s) / ((k + 1 : ℝ) + s) := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1
      have hprod_le : P ≤ ∏ j ∈ Finset.Icc 1 k, (1 + s / (j : ℝ))⁻¹ := by
        dsimp only [P]
        gcongr
        exact hs.2
      have hnum : (s ^ k / (Nat.factorial k : ℝ) ^ 2) * P ≤ furryP k ((k : ℝ) + s) :=
        (mul_le_mul_of_nonneg_left hprod_le (by positivity)).trans (ih hs0)
      have hden : (k + 1 : ℝ) + s ≤ (k + 1 : ℝ) * (1 + y / ((k + 1 : ℕ) : ℝ)) := by
        have heq : (k + 1 : ℝ) * (1 + y / ((k + 1 : ℕ) : ℝ)) = (k + 1 : ℝ) + y := by
          push_cast; field_simp [hk1_pos.ne']
        linarith [hs.2]
      have hdiv := div_le_div₀ (furryP_nonneg k ((k : ℝ) + s)) hnum (by positivity) hden
      have hkf : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hlhs : (s ^ k / ((Nat.factorial k : ℝ) ^ 2 * (k + 1 : ℝ))) *
            (P * (1 + y / ((k + 1 : ℕ) : ℝ))⁻¹) =
          (s ^ k / (Nat.factorial k : ℝ) ^ 2) * P /
            ((k + 1 : ℝ) * (1 + y / ((k + 1 : ℕ) : ℝ))) := by
        field_simp [hkf, hk1_pos.ne', h1y_pos.ne']
      exact hlhs.trans_le hdiv
    have hcont_f : ContinuousOn (fun s : ℝ ↦ furryP k ((k : ℝ) + s) / ((k + 1 : ℝ) + s))
        (Icc 0 y) :=
      (continuousOn_furryP_add_div k).mono fun _ hs ↦ hs.1
    have hint_le :
        (∫ s in (0 : ℝ)..y,
          (s ^ k / ((Nat.factorial k : ℝ) ^ 2 * (k + 1 : ℝ))) *
            (P * (1 + y / ((k + 1 : ℕ) : ℝ))⁻¹)) ≤
          ∫ s in (0 : ℝ)..y, furryP k ((k : ℝ) + s) / ((k + 1 : ℝ) + s) :=
      intervalIntegral.integral_mono_on hy
        ((((continuous_pow k).div_const _).mul continuous_const).intervalIntegrable _ _)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hy).mpr hcont_f.integrableOn_Icc)
        hmono
    refine le_trans ?_ hint_le
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_div, integral_pow,
      zero_pow (Nat.succ_ne_zero k), sub_zero,
      Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)),
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hkf : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    refine le_of_eq ?_
    dsimp only [P]
    simp only [Nat.succ_eq_add_one, zero_add]
    field_simp [hkf, hk1_pos.ne']

/-- Explicit harmonic-number error bound for the weight-tail leading term: for every
$k \in \mathbb{N}$ and $y \ge 0$, $|(k!)^2 P_k(k + y) - y^k| \le H_k y^{k + 1}$. -/
theorem abs_factorial_sq_mul_furryP_sub_pow_le (k : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    |(Nat.factorial k : ℝ) ^ 2 * furryP k ((k : ℝ) + y) - y ^ k| ≤
      (harmonic k : ℝ) * y ^ (k + 1) := by
  have hfac_pos : 0 < (Nat.factorial k : ℝ) ^ 2 := by positivity
  have hfac_ne : (Nat.factorial k : ℝ) ^ 2 ≠ 0 := hfac_pos.ne'
  have hub : (Nat.factorial k : ℝ) ^ 2 * furryP k ((k : ℝ) + y) ≤ y ^ k := by
    have h := mul_le_mul_of_nonneg_left (furryP_add_le_pow_div_factorial_sq k hy) hfac_pos.le
    rwa [mul_div_cancel₀ _ hfac_ne] at h
  have hlb : y ^ k * (∏ j ∈ Finset.Icc 1 k, (1 + y / (j : ℝ))⁻¹) ≤
      (Nat.factorial k : ℝ) ^ 2 * furryP k ((k : ℝ) + y) := by
    have h := mul_le_mul_of_nonneg_left (furryP_add_ge_pow_div_factorial_sq_prod k hy) hfac_pos.le
    rwa [← mul_assoc, mul_div_cancel₀ _ hfac_ne] at h
  rw [abs_of_nonpos (sub_nonpos.mpr hub), neg_sub]
  have hprod : 1 - ∏ j ∈ Finset.Icc 1 k, (1 + y / (j : ℝ))⁻¹ ≤ (harmonic k : ℝ) * y := by
    have h1 := one_sub_prod_inv_one_add_le (Finset.Icc 1 k) (fun j ↦ y / (j : ℝ))
      (fun j _ ↦ by positivity)
    have hsum : ∑ j ∈ Finset.Icc 1 k, y / (j : ℝ) = (harmonic k : ℝ) * y := by
      rw [harmonic_cast_eq_sum_Icc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [div_eq_mul_inv, mul_comm]
    rwa [hsum] at h1
  calc y ^ k - (Nat.factorial k : ℝ) ^ 2 * furryP k ((k : ℝ) + y)
      ≤ y ^ k * (1 - ∏ j ∈ Finset.Icc 1 k, (1 + y / (j : ℝ))⁻¹) := by linarith
    _ ≤ y ^ k * ((harmonic k : ℝ) * y) := mul_le_mul_of_nonneg_left hprod (pow_nonneg hy k)
    _ = (harmonic k : ℝ) * y ^ (k + 1) := by rw [pow_succ]; ring

/-- Small-$y$ weight-tail asymptotic: $(k!)^2 P_k(k + y) = y^k (1 + O(y))$ as $y \to 0^+$, stated
as $(k!)^2 P_k(k + y) - y^k = O(y^{k + 1})$. -/
theorem isBigO_factorial_sq_mul_furryP_sub_pow (k : ℕ) :
    (fun y : ℝ ↦ (Nat.factorial k : ℝ) ^ 2 * furryP k ((k : ℝ) + y) - y ^ k)
      =O[𝓝[>] 0] (fun y : ℝ ↦ y ^ (k + 1)) := by
  refine Asymptotics.IsBigO.of_bound (harmonic k : ℝ) ?_
  filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (pow_pos hy (k + 1))]
  exact abs_factorial_sq_mul_furryP_sub_pow_le k hy.le

end WeightTailBounds

/-! ### Oscillations and Zeros of the Mertens Discrepancy (Section 4.2) -/

section MertensDiscrepancyZeros

private lemma exp_neg_eulerMascheroni_bounds_coarse :
    (56 / 100 : ℝ) < Real.exp (-Real.eulerMascheroniConstant) ∧
      Real.exp (-Real.eulerMascheroniConstant) < 563 / 1000 := by
  have hf := abs_lt.mp furry_exp_neg_eulerMascheroni_approx
  have hlo := MultipleZeta.polylog_two_sub_sum_Icc_nonneg (x := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) 2
  have hhi := MultipleZeta.polylog_two_sub_sum_Icc_le (x := (1 / 4 : ℝ))
    (by norm_num) (by norm_num) (n := 2) (by decide)
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hIcc] at hlo hhi
  norm_num [Finset.sum_insert, Finset.sum_singleton] at hlo hhi
  rw [Real.log_div (by norm_num) (by norm_num)] at hf
  constructor <;> nlinarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9]

/-- Exact value of the Mertens discrepancy at $u = 1$:
$\Delta(1) = 2 e^{-\gamma} - 1$. -/
theorem mertensDiscrepancy_one :
    mertensDiscrepancy 1 = 2 * Real.exp (-Real.eulerMascheroniConstant) - 1 := by
  rw [mertensDiscrepancy_eq_of_mem_Icc le_rfl (by norm_num), Real.log_one]
  ring

/-- Lindemann's positivity observation: $\Delta(1) > 0$. -/
theorem mertensDiscrepancy_one_pos : 0 < mertensDiscrepancy 1 := by
  rw [mertensDiscrepancy_one]
  linarith [exp_neg_eulerMascheroni_bounds_coarse.1]

/-- Exact value of the Mertens discrepancy at $u = 2$:
$\Delta(2) = 3 e^{-\gamma} - 1 - \log 2$. -/
theorem mertensDiscrepancy_two :
    mertensDiscrepancy 2 = 3 * Real.exp (-Real.eulerMascheroniConstant) - 1 - Real.log 2 := by
  rw [mertensDiscrepancy_eq_of_mem_Icc (by norm_num) le_rfl]
  ring

/-- Furry's negativity observation for rough semiprimes: $\Delta(2) < 0$. -/
theorem mertensDiscrepancy_two_neg : mertensDiscrepancy 2 < 0 := by
  rw [mertensDiscrepancy_two]
  linarith [exp_neg_eulerMascheroni_bounds_coarse.2, Real.log_two_gt_d9]

/-- Weight-filtered closed form of the Mertens discrepancy on $[2, 3]$:
$\Delta(u) = (u + 1) e^{-\gamma} - 1 - \log u - P_2(u)$ for $2 \le u \le 3$. -/
theorem mertensDiscrepancy_eq_of_mem_Icc_two_three {u : ℝ} (hu2 : 2 ≤ u) (hu3 : u ≤ 3) :
    mertensDiscrepancy u =
      (u + 1) * Real.exp (-Real.eulerMascheroniConstant) - 1 - Real.log u - furryP 2 u := by
  rcases eq_or_lt_of_le hu2 with rfl | hu2_lt
  · rw [mertensDiscrepancy_two, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      furryP_self (by omega)]
    ring
  · have hceil : ⌈u⌉₊ = 3 := by
      rw [Nat.ceil_eq_iff (by norm_num)]
      exact ⟨by norm_num; exact hu2_lt, by norm_num; exact hu3⟩
    rw [mertensDiscrepancy_def, buchstabSigma_eq_sum_furryP (by linarith), hceil]
    have hIoo : Finset.Ioo 0 3 = {1, 2} := by decide
    rw [hIoo, Finset.sum_insert (by simp), Finset.sum_singleton,
      furryP_one_eq_log (by linarith)]
    ring

/-- Critical-point characterization of the Mertens discrepancy: for $z > 0$,
$\Delta'(z + 1) = 0 \iff \Delta(z) = 0$. -/
theorem deriv_mertensDiscrepancy_add_one_eq_zero_iff {z : ℝ} (hz : 0 < z) :
    deriv mertensDiscrepancy (z + 1) = 0 ↔ mertensDiscrepancy z = 0 := by
  have hmul := mul_deriv_mertensDiscrepancy (u := z + 1) (by linarith)
  rw [add_sub_cancel_right] at hmul
  rw [← hmul, mul_eq_zero, or_iff_right (by linarith)]

private lemma mertensDiscrepancy_one_two_strict_shape :
    1 < Real.exp Real.eulerMascheroniConstant ∧
      Real.exp Real.eulerMascheroniConstant < 2 ∧
      StrictAntiOn mertensDiscrepancy (Icc 1 (Real.exp Real.eulerMascheroniConstant)) ∧
      StrictMonoOn mertensDiscrepancy (Icc (Real.exp Real.eulerMascheroniConstant) 2) := by
  have hexp_inv : Real.exp Real.eulerMascheroniConstant =
      (Real.exp (-Real.eulerMascheroniConstant))⁻¹ := by
    rw [Real.exp_neg, inv_inv]
  have h1e : 1 < Real.exp Real.eulerMascheroniConstant := by
    rw [hexp_inv, one_lt_inv₀ (Real.exp_pos _)]
    linarith [exp_neg_eulerMascheroni_bounds_coarse.2]
  have he2 : Real.exp Real.eulerMascheroniConstant < 2 := by
    rw [hexp_inv, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith [exp_neg_eulerMascheroni_bounds_coarse.1]
  have hd : ∀ t ∈ Ioo (1 : ℝ) 2,
      HasDerivAt mertensDiscrepancy (Real.exp (-Real.eulerMascheroniConstant) - t⁻¹) t :=
    fun t ht ↦ (hasDerivAt_mertensDiscrepancy ht.1).congr_deriv (by
      rw [mertensDiscrepancy_def]
      rw [SmoothNumbers.buchstabSigma_of_le_one (by linarith [ht.2])]
      field_simp [(by linarith [ht.1] : t ≠ 0)]
      ring)
  refine ⟨h1e, he2,
    strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_mertensDiscrepancy.continuousOn
      fun t ht ↦ ?_,
    strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_mertensDiscrepancy.continuousOn
      fun t ht ↦ ?_⟩
  · rw [interior_Icc] at ht
    rw [(hd t ⟨ht.1, ht.2.trans he2⟩).deriv, sub_neg, Real.exp_neg]
    exact inv_strictAnti₀ (zero_lt_one.trans ht.1) ht.2
  · rw [interior_Icc] at ht
    rw [(hd t ⟨h1e.trans ht.1, ht.2⟩).deriv, sub_pos, Real.exp_neg]
    exact inv_strictAnti₀ (Real.exp_pos _) ht.1

/-- Unique zero $u_1 \in (1, 2)$ of the Mertens discrepancy $\Delta(u) = 0$. -/
theorem existsUnique_mertensDiscrepancy_zero_Ioo_one_two :
    ∃! u : ℝ, u ∈ Set.Ioo (1 : ℝ) 2 ∧ mertensDiscrepancy u = 0 := by
  rcases mertensDiscrepancy_one_two_strict_shape with ⟨h1e, he2, hanti, hmono⟩
  have he_lt2 : mertensDiscrepancy (Real.exp Real.eulerMascheroniConstant) <
      mertensDiscrepancy 2 :=
    hmono ⟨le_rfl, he2.le⟩ ⟨he2.le, le_rfl⟩ he2
  have he_neg : mertensDiscrepancy (Real.exp Real.eulerMascheroniConstant) < 0 :=
    he_lt2.trans mertensDiscrepancy_two_neg
  rcases intermediate_value_Icc' h1e.le continuous_mertensDiscrepancy.continuousOn
    ⟨he_neg.le, mertensDiscrepancy_one_pos.le⟩ with ⟨u₁, hu₁_icc, hu₁_zero⟩
  have hu₁_gt1 : 1 < u₁ := lt_of_le_of_ne hu₁_icc.1 fun h ↦ by
    linarith [h ▸ hu₁_zero, mertensDiscrepancy_one_pos]
  have hu₁_lte : u₁ < Real.exp Real.eulerMascheroniConstant := lt_of_le_of_ne hu₁_icc.2 fun h ↦ by
    linarith [h ▸ hu₁_zero]
  refine ⟨u₁, ⟨⟨hu₁_gt1, hu₁_lte.trans he2⟩, hu₁_zero⟩, fun u ⟨hu_ioo, hu_zero⟩ ↦ ?_⟩
  rcases le_total u (Real.exp Real.eulerMascheroniConstant) with hle | hge
  · exact hanti.injOn ⟨hu_ioo.1.le, hle⟩ hu₁_icc (hu_zero.trans hu₁_zero.symm)
  · have hle2 : mertensDiscrepancy u ≤ mertensDiscrepancy 2 :=
      hmono.monotoneOn ⟨hge, hu_ioo.2.le⟩ ⟨he2.le, le_rfl⟩ hu_ioo.2.le
    linarith [mertensDiscrepancy_two_neg]

/-- Unique zero $u_2 \in (2, 3)$ of the Mertens discrepancy $\Delta(u) = 0$. -/
theorem existsUnique_mertensDiscrepancy_zero_Ioo_two_three :
    ∃! u : ℝ, u ∈ Set.Ioo (2 : ℝ) 3 ∧ mertensDiscrepancy u = 0 := by
  rcases existsUnique_mertensDiscrepancy_zero_Ioo_one_two with ⟨u₁, ⟨hu₁_ioo, hu₁_zero⟩, hu₁_uniq⟩
  have hpos_on : ∀ s ∈ Ico (1 : ℝ) u₁, 0 < mertensDiscrepancy s := by
    intro s hs
    by_contra hle
    push Not at hle
    rcases intermediate_value_Icc' hs.1 continuous_mertensDiscrepancy.continuousOn
      ⟨hle, mertensDiscrepancy_one_pos.le⟩ with ⟨z, hz_icc, hz_zero⟩
    have hz_gt1 : 1 < z := lt_of_le_of_ne hz_icc.1 fun h ↦ by
      linarith [h ▸ hz_zero, mertensDiscrepancy_one_pos]
    have hz_eq : z = u₁ :=
      hu₁_uniq z ⟨⟨hz_gt1, hz_icc.2.trans_lt (hs.2.trans hu₁_ioo.2)⟩, hz_zero⟩
    linarith [hz_icc.2, hs.2]
  have hneg_on : ∀ s ∈ Ioc u₁ 2, mertensDiscrepancy s < 0 := by
    intro s hs
    by_contra hge
    push Not at hge
    rcases intermediate_value_Icc' hs.2 continuous_mertensDiscrepancy.continuousOn
      ⟨mertensDiscrepancy_two_neg.le, hge⟩ with ⟨z, hz_icc, hz_zero⟩
    have hz_lt2 : z < 2 := lt_of_le_of_ne hz_icc.2 fun h ↦ by
      linarith [h ▸ hz_zero, mertensDiscrepancy_two_neg]
    have hz_eq : z = u₁ :=
      hu₁_uniq z ⟨⟨(hu₁_ioo.1.trans hs.1).trans_le hz_icc.1, hz_lt2⟩, hz_zero⟩
    linarith [hz_icc.1, hs.1]
  have hmono : StrictMonoOn mertensDiscrepancy (Icc 2 (u₁ + 1)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) continuous_mertensDiscrepancy.continuousOn
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_mertensDiscrepancy (by linarith [hx.1])).deriv]
    exact div_pos (hpos_on (x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (by linarith [hx.1])
  have hanti : StrictAntiOn mertensDiscrepancy (Icc (u₁ + 1) 3) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _) continuous_mertensDiscrepancy.continuousOn
      fun x hx ↦ ?_
    rw [interior_Icc] at hx
    rw [(hasDerivAt_mertensDiscrepancy (by linarith [hx.1, hu₁_ioo.1])).deriv]
    exact div_neg_of_neg_of_pos (hneg_on (x - 1) ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (by linarith [hx.1, hu₁_ioo.1])
  have hu₁1_pos : 0 < mertensDiscrepancy (u₁ + 1) := by
    have hlt : mertensDiscrepancy 3 < mertensDiscrepancy (u₁ + 1) :=
      hanti ⟨le_rfl, by linarith [hu₁_ioo.2]⟩ ⟨by linarith [hu₁_ioo.2], le_rfl⟩
        (by linarith [hu₁_ioo.2])
    exact furry_approx_mertensDiscrepancy_three.1.trans hlt
  rcases intermediate_value_Icc (by linarith [hu₁_ioo.1] : (2 : ℝ) ≤ u₁ + 1)
    continuous_mertensDiscrepancy.continuousOn
    ⟨mertensDiscrepancy_two_neg.le, hu₁1_pos.le⟩ with ⟨u₂, hu₂_icc, hu₂_zero⟩
  have hu₂_gt2 : 2 < u₂ := lt_of_le_of_ne hu₂_icc.1 fun h ↦ by
    linarith [h ▸ hu₂_zero, mertensDiscrepancy_two_neg]
  have hu₂_lt_u11 : u₂ < u₁ + 1 := lt_of_le_of_ne hu₂_icc.2 fun h ↦ by
    linarith [h ▸ hu₂_zero]
  refine ⟨u₂, ⟨⟨hu₂_gt2, hu₂_lt_u11.trans (by linarith [hu₁_ioo.2])⟩, hu₂_zero⟩,
    fun u ⟨hu_ioo, hu_zero⟩ ↦ ?_⟩
  rcases le_total u (u₁ + 1) with hle | hge
  · exact hmono.injOn ⟨hu_ioo.1.le, hle⟩ hu₂_icc (hu_zero.trans hu₂_zero.symm)
  · have h3_le : mertensDiscrepancy 3 ≤ mertensDiscrepancy u :=
      hanti.antitoneOn ⟨hge, hu_ioo.2.le⟩ ⟨by linarith [hu₁_ioo.2], le_rfl⟩ hu_ioo.2.le
    linarith [furry_approx_mertensDiscrepancy_three.1]

end MertensDiscrepancyZeros

end Papers.arxiv_2305_00563
