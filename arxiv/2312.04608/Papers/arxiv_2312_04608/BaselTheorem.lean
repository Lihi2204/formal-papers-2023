module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. L. Freitas,
   "Solution of the Basel problem using the Feynman integral trick", arXiv:2312.04608 (v1),
   https://arxiv.org/abs/2312.04608. Original paper copyright (c) 2023 F. L. Freitas,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Papers.arxiv_2312_04608.ParametricIntegral
import Papers.arxiv_2312_04608.SeriesAndApostol

/-!
# Solution of the Basel Problem

This module combines the Feynman parametric integral evaluation of
$\int_0^\infty \ln(1 - e^{-x})\,\mathrm{d}x = -\pi^2 / 6$ from
`Papers.«arxiv-2312.04608».ParametricIntegral` with the power-series and unit-square integral
bridges from `Papers.«arxiv-2312.04608».SeriesAndApostol` to conclude F. L. Freitas's proof of
the Basel problem,
$$\sum_{n=1}^\infty \frac{1}{n^2} = \frac{\pi^2}{6},$$
together with Apostol's unit-square integral evaluation
$\int_0^1 \int_0^1 \frac{\mathrm{d}x\,\mathrm{d}y}{1 - xy} = \frac{\pi^2}{6}$. All proofs run in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), without importing any
pre-evaluated zeta or polylogarithm constants.

## Main declarations

* `Real.hasSum_one_div_nat_succ_sq_basel`: `HasSum` form of the Basel identity indexed by
  `n + 1` ($n \in \mathbb{N}$).
* `Real.tsum_one_div_nat_succ_sq_basel`: `tsum` evaluation
  $\sum_{n=0}^\infty \frac{1}{(n + 1)^2} = \frac{\pi^2}{6}$.
* `Real.hasSum_subtype_one_le_one_div_sq_basel`: `HasSum` form indexed by `{n : ℕ // 1 ≤ n}`.
* `Real.tsum_subtype_one_le_one_div_sq_basel`: `tsum` evaluation
  $\sum_{n \ge 1} \frac{1}{n^2} = \frac{\pi^2}{6}$.
* `Real.hasSum_one_div_nat_sq_basel`: `ℕ`-indexed `HasSum` form (with `1 / (0 : ℝ) ^ 2 = 0`).
* `Real.tsum_one_div_nat_sq_basel`: `ℕ`-indexed `tsum` evaluation
  $\sum_{n=0}^\infty \frac{1}{n^2} = \frac{\pi^2}{6}$.
* `Real.tendsto_sum_Icc_one_div_nat_sq_basel`: classical partial-sum limit
  $\lim_{N \to \infty} \sum_{n=1}^N \frac{1}{n^2} = \frac{\pi^2}{6}$.
* `Real.setIntegral_unitSquare_one_div_one_sub_mul_basel`: product-measure evaluation
  $\int_{(0,1)^2} \frac{1}{1 - xy} = \frac{\pi^2}{6}$.
* `Real.integral_unit_square_one_div_one_sub_mul_basel`: Apostol's iterated interval integral
  $\int_0^1 \int_0^1 \frac{1}{1 - xy}\,\mathrm{d}x\,\mathrm{d}y = \frac{\pi^2}{6}$.
* `Real.integral_unit_square_dx_dy_one_div_one_sub_mul_basel`: outer-$x$, inner-$y$ iterated
  interval integral evaluation $\int_0^1 \int_0^1 \frac{1}{1 - xy}\,\mathrm{d}y\,\mathrm{d}x =
  \frac{\pi^2}{6}$.

## Source correspondence

* Section 1, unlabelled display (line 23) and Section 2, unlabelled display (line 158):
  $\sum_{n=1}^\infty \frac{1}{n^2} = \frac{\pi^2}{6}$ is formalized by
  `Real.hasSum_one_div_nat_succ_sq_basel`, `Real.tsum_one_div_nat_succ_sq_basel`,
  `Real.hasSum_subtype_one_le_one_div_sq_basel`, `Real.tsum_subtype_one_le_one_div_sq_basel`,
  `Real.hasSum_one_div_nat_sq_basel`, `Real.tsum_one_div_nat_sq_basel`, and
  `Real.tendsto_sum_Icc_one_div_nat_sq_basel`.
* Section 1, unlabelled display (line 31): Apostol's identity
  $\sum_{n=1}^\infty \frac{1}{n^2} = \int_0^1 \int_0^1 \frac{\mathrm{d}x\,\mathrm{d}y}{1 - xy}$
  combined with the Basel evaluation is formalized by
  `Real.setIntegral_unitSquare_one_div_one_sub_mul_basel`,
  `Real.integral_unit_square_one_div_one_sub_mul_basel`, and
  `Real.integral_unit_square_dx_dy_one_div_one_sub_mul_basel`.

-/

public section

open scoped Real Topology

namespace Papers.arxiv_2312_04608

open Real

/-- `HasSum` solution to the Basel problem indexed by `n + 1`:
`HasSum (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ 2) (π ^ 2 / 6)`. -/
theorem hasSum_one_div_nat_succ_sq_basel :
    HasSum (fun n : ℕ ↦ 1 / (n + 1 : ℝ) ^ 2) (π ^ 2 / 6) := by
  have h := hasSum_one_div_nat_succ_sq_eq_neg_integral_log_one_sub_exp_neg
  rwa [integral_Ioi_log_one_sub_exp_neg, neg_neg] at h

/-- `tsum` solution to the Basel problem indexed by `n + 1`:
`∑' n : ℕ, 1 / (n + 1 : ℝ) ^ 2 = π ^ 2 / 6`. -/
theorem tsum_one_div_nat_succ_sq_basel :
    (∑' n : ℕ, 1 / (n + 1 : ℝ) ^ 2) = π ^ 2 / 6 :=
  hasSum_one_div_nat_succ_sq_basel.tsum_eq

/-- `1`-indexed `HasSum` solution to the Basel problem on `{n : ℕ // 1 ≤ n}`:
`HasSum (fun n : {n : ℕ // 1 ≤ n} ↦ 1 / (n : ℝ) ^ 2) (π ^ 2 / 6)`. -/
theorem hasSum_subtype_one_le_one_div_sq_basel :
    HasSum (fun n : {n : ℕ // 1 ≤ n} ↦ 1 / (n : ℝ) ^ 2) (π ^ 2 / 6) := by
  have h := hasSum_subtype_one_le_one_div_sq_eq_neg_integral_log_one_sub_exp_neg
  rwa [integral_Ioi_log_one_sub_exp_neg, neg_neg] at h

/-- `1`-indexed `tsum` solution to the Basel problem on `{n : ℕ // 1 ≤ n}`:
`∑' n : {n : ℕ // 1 ≤ n}, 1 / (n : ℝ) ^ 2 = π ^ 2 / 6`. -/
theorem tsum_subtype_one_le_one_div_sq_basel :
    (∑' n : {n : ℕ // 1 ≤ n}, 1 / (n : ℝ) ^ 2) = π ^ 2 / 6 :=
  hasSum_subtype_one_le_one_div_sq_basel.tsum_eq

/-- `ℕ`-indexed `HasSum` solution to the Basel problem (with `n = 0` contributing
`1 / 0 ^ 2 = 0`): `HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) (π ^ 2 / 6)`. -/
theorem hasSum_one_div_nat_sq_basel :
    HasSum (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) (π ^ 2 / 6) := by
  have h := hasSum_one_div_nat_sq_eq_neg_integral_log_one_sub_exp_neg
  rwa [integral_Ioi_log_one_sub_exp_neg, neg_neg] at h

/-- `ℕ`-indexed `tsum` solution to the Basel problem:
`∑' n : ℕ, 1 / (n : ℝ) ^ 2 = π ^ 2 / 6`. -/
theorem tsum_one_div_nat_sq_basel :
    (∑' n : ℕ, 1 / (n : ℝ) ^ 2) = π ^ 2 / 6 :=
  hasSum_one_div_nat_sq_basel.tsum_eq

/-- Classical partial-sum limit for the Basel series:
`∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ 2 → π ^ 2 / 6` as `N → ∞`. -/
theorem tendsto_sum_Icc_one_div_nat_sq_basel :
    Filter.Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, 1 / (n : ℝ) ^ 2)
      Filter.atTop (𝓝 (π ^ 2 / 6)) := by
  have h := hasSum_one_div_nat_succ_sq_basel.tendsto_sum_nat
  refine h.congr fun N ↦ ?_
  symm
  refine Finset.sum_nbij' (fun n ↦ n - 1) (fun k ↦ k + 1) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    rw [Finset.mem_Icc] at hn
    rw [Finset.mem_range]
    omega
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_Icc]
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    omega
  · intro k hk
    omega
  · intro n hn
    rw [Finset.mem_Icc] at hn
    have hsub : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      rw [← Nat.cast_add_one, Nat.sub_add_cancel hn.1]
    rw [hsub]

/-- Product-measure evaluation of Apostol's unit-square integral:
`∫ p in (0, 1) × (0, 1), 1 / (1 - p.1 * p.2) = π ^ 2 / 6`. -/
theorem setIntegral_unitSquare_one_div_one_sub_mul_basel :
    (∫ p : ℝ × ℝ in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (0 : ℝ) 1, 1 / (1 - p.1 * p.2)) = π ^ 2 / 6 := by
  rw [setIntegral_unitSquare_one_div_one_sub_mul_eq_tsum, tsum_one_div_nat_succ_sq_basel]

/-- Iterated interval-integral evaluation of Apostol's double integral:
`∫ y in 0..1, ∫ x in 0..1, 1 / (1 - x * y) = π ^ 2 / 6`. -/
theorem integral_unit_square_one_div_one_sub_mul_basel :
    (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, 1 / (1 - x * y)) = π ^ 2 / 6 := by
  rw [integral_unit_square_one_div_one_sub_mul_eq_tsum, tsum_one_div_nat_succ_sq_basel]

/-- Outer-`x`, inner-`y` iterated interval-integral evaluation of Apostol's double integral:
`∫ x in 0..1, ∫ y in 0..1, 1 / (1 - x * y) = π ^ 2 / 6`. -/
theorem integral_unit_square_dx_dy_one_div_one_sub_mul_basel :
    (∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, 1 / (1 - x * y)) = π ^ 2 / 6 := by
  rw [integral_unit_square_dx_dy_one_div_one_sub_mul_eq_tsum, tsum_one_div_nat_succ_sq_basel]

end Papers.arxiv_2312_04608

end
